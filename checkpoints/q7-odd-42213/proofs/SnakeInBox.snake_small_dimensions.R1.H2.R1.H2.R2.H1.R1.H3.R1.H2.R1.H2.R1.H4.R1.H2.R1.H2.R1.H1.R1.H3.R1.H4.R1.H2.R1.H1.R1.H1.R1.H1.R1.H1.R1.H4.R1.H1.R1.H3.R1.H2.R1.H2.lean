import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2695798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (lf 1318945) (lf 106115691405495) (lf 7315693637)) (node (node (lf 9731907717) (lf 13087473688) (lf 9731907717) (lf 9731907717)) (lf 30239321546759) (lf 114362498449544) (lf 2023603)) (node (node (lf 29139004497941) (lf 123157382692916) (lf 29139004497941) (lf 29139004497941)) (lf 11879702671) (lf 1728595) (lf 141304224751841)) (node (node (lf 10330320810210796666888) (lf 16913465468) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 855784546461073558) (lf 68725718556749) (lf 3375401))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (lf 10805780625) (lf 1441187618913386528) (lf 24160010280)) (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (lf 22542605918217) (lf 5436448837) (lf 16443547829)) (node (node (lf 117108525670547) (lf 12885450816) (lf 117108525670547) (lf 117108525670547)) (lf 35737416572945) (lf 1531270608053633044) (lf 3326211)) (node (lf 14698127515) (lf 12819325083) (lf 123709890863261) (lf 3359031))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (lf 319523) (lf 1728707) (lf 139104127590605)) (node (node (lf 97316511015053) (lf 14227767331) (lf 97316511015053) (lf 97316511015053)) (lf 1532077) (lf 15906480269) (lf 8389615707)) (node (node (lf 1237015) (lf 15301640259) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 12617996332616565440534) (lf 3440913)) (node (lf 121506572230805) (lf 68723570810925) (lf 6376087639) (lf 3506497))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (lf 99517413531813) (lf 1468216364241534982) (lf 663601)) (node (node (lf 10403094675) (lf 105564391079976) (lf 10403094675) (lf 10403094675)) (lf 11611185293) (lf 16040714383) (lf 141304224768221)) (node (node (lf 14429659287) (lf 15772336214) (lf 14429659287) (lf 14429659287)) (lf 11363464594523139899412) (lf 14967070931) (lf 3522841)) (node (lf 10403111055) (lf 139101174472861) (lf 1585320401457250336) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (lf 35736342732817) (lf 12953575599) (lf 1062975421309026468)) (node (node (lf 92919001391241) (lf 125354526933016) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 647245) (lf 1859795)) (node (node (lf 46732801155093) (lf 16644472884) (lf 46732801155093) (lf 46732801155093)) (lf 16040452263) (lf 6107619411) (lf 141304157634784)) (node (lf 1261025489527668744) (lf 1107989974220062870) (lf 105181121531399715726917660) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 15100813457) (lf 141300197630113) (lf 1007723)) (node (node (lf 113809185431687) (lf 16644276252) (lf 113809185431687) (lf 113809185431687)) (lf 97318121824421) (lf 6241755205) (lf 16712130743)) (node (node (lf 117108525703317) (lf 123158187999296) (lf 117108525703317) (lf 117108525703317)) (lf 91880723694654925561987088) (lf 121510330671253) (lf 3514795)) (node (lf 14698373275) (lf 35738222026805) (lf 139103053717661) (lf 3506487))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (lf 1368227) (lf 55531042021381) (lf 1135037413930401964)) (node (node (lf 6493974569610265067656) (lf 15033172003) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1053944579064430754) (lf 7449747535) (lf 16980599003)) (node (node (lf 47830433718279) (lf 16912449603) (lf 47830433718279) (lf 47830433718279)) (lf 12550840499) (lf 1108003719927611542) (lf 3522835)) (node (lf 103914386137229) (lf 95509714830349899919622172) (lf 123710025162959) (lf 3227973))) (node (node (node (lf 13745036271621) (lf 123154966773776) (lf 13745036271621) (lf 13745036271621)) (lf 125906229469349) (lf 1761479) (lf 1007667)) (node (node (lf 12013723795) (lf 117659019165736) (lf 12013723795) (lf 12013723795)) (lf 15906218125) (lf 53331750412305) (lf 9445872513900345131196)) (node (node (lf 12282159251) (lf 15033262176) (lf 12282159251) (lf 12282159251)) (lf 1098981675319574692) (lf 1810525) (lf 3277083)) (node (lf 14966546575) (lf 139100905906333) (lf 1013431976714698912) (lf 3490133)))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (lf 53328528744465) (lf 1581121) (lf 16040648871)) (node (node (lf 1155085) (lf 138548666662936) (lf 1155085) (lf 1155085)) (lf 12282306727) (lf 1695949) (lf 16980582645)) (node (node (lf 46732801122309) (lf 13087719478) (lf 46732801122309) (lf 46732801122309)) (lf 8781505959783715618958) (lf 14295916691) (lf 3162371)) (node (lf 84122707067016) (lf 8254890043) (lf 123709890977949) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 123705863938201) (lf 1153027620231053472) (lf 1941613)) (node (node (lf 11745222791) (lf 12080021539) (lf 11745222791) (lf 11745222791)) (lf 792726454291169416) (lf 14027432133) (lf 140754200477940)) (node (node (lf 99516339626117) (lf 16644571200) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766697) (lf 1098995421161226388) (lf 3211529)) (node (lf 33537050976269) (lf 68723570860085) (lf 9298167940976811344028) (lf 3309885))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (lf 29140078370853) (lf 13758931077) (lf 16040714415)) (node (node (lf 7674638256168252850312) (lf 1925155) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094009381) (lf 14027448519) (lf 68726792364093)) (node (node (lf 10256632912558071889926) (lf 125358553464916) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12550824083) (lf 6376104027) (lf 3211543)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 14967038159) (lf 3227975))) (node (node (node (lf 84122371432583) (lf 85772107743256) (lf 84122371432583) (lf 84122371432583)) (lf 125905692565637) (lf 118211393151111) (lf 2023669)) (node (node (lf 1220629) (lf 16644374568) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 15101206735) (lf 9445872510601273245884)) (node (node (lf 14429642887) (lf 15301697636) (lf 14429642887) (lf 14429642887)) (lf 1098981675319459988) (lf 68725718605909) (lf 3522845)) (node (lf 14966841495) (lf 35738356244535) (lf 1153045214430625952) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (lf 10805813401) (lf 1441187619047702576) (lf 135255098441894)) (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (lf 12282290311) (lf 1794255) (lf 16980549861)) (node (node (lf 86321931657363) (lf 125356540198966) (lf 86321931657363) (lf 86321931657363)) (lf 4362477615) (lf 8043744303020015894674) (lf 3252619)) (node (lf 1270064576834273307) (lf 12685107379) (lf 123709890928845) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (lf 123705863905425) (lf 680003) (lf 8389501005)) (node (node (lf 44531361882121) (lf 12885426211) (lf 44531361882121) (lf 44531361882121)) (lf 385069) (lf 15906480325) (lf 17181909238)) (node (node (lf 6641530511650192507012) (lf 14362001475) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 864788446912544936) (lf 1540282755446358086) (lf 3178765)) (node (lf 85837127537679366701088780) (lf 35738221912093) (lf 6510338139) (lf 3375425))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 55528894341157) (lf 125908377247941) (lf 7449976881)) (node (node (lf 1812127763) (lf 16912449571) (lf 1812127763) (lf 1812127763)) (lf 12685025453) (lf 14966972615) (lf 14020088513050138345532)) (node (node (lf 100615582834835) (lf 138552693194836) (lf 100615582834835) (lf 100615582834835)) (lf 11363464594523139899412) (lf 6376087579) (lf 3408153)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 53332690051105) (lf 3195211))) (node (node (node (lf 10268778631) (lf 98966247473176) (lf 10268778631) (lf 10268778631)) (lf 8412526037914533249156) (lf 13356277897) (lf 2007219)) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (lf 4228243471) (lf 14027432081) (lf 210014909087806)) (node (node (lf 1253401) (lf 2031723) (lf 1253401) (lf 1253401)) (lf 1396149973036711958) (lf 53332555767837) (lf 3309861)) (node (lf 999903581619568790) (lf 4362592303) (lf 1876069) (lf 3178845))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (lf 18143888220177) (lf 12953575611) (lf 6778560549)) (node (node (lf 92919001325701) (lf 116558433779736) (lf 92919001325701) (lf 92919001325701)) (lf 30239724199943) (lf 13289160840) (lf 2056419)) (node (node (lf 46731190542357) (lf 125356405981236) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 5839167571) (lf 141304224751809)) (node (lf 1261025489527685140) (lf 1107989974220161190) (lf 51132995575837) (lf 3457321))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (lf 12953329817) (lf 141300197744817) (lf 893035)) (node (node (lf 918828892453707908) (lf 117658213859356) (lf 918828892453707908) (lf 918828892453707908)) (lf 2751782949) (lf 6241787981) (lf 16443416757)) (node (node (lf 117110136283283) (lf 13087801408) (lf 117110136283283) (lf 117110136283283)) (lf 4362477609) (lf 12544200348022960848916) (lf 3350935)) (node (lf 120407060603027) (lf 16845889723) (lf 139103322218653) (lf 3408183))) (node (node (node (lf 1543577607) (lf 3506557) (lf 1543577607) (lf 1543577607)) (lf 417827) (lf 1859779) (lf 139104127590573)) (node (node (lf 97316510998665) (lf 14228414548) (lf 97316510998665) (lf 97316510998665)) (lf 1433763) (lf 8707854109071898083468) (lf 8389615675)) (node (node (lf 30238247673875) (lf 15302418532) (lf 30238247673875) (lf 30238247673875)) (lf 3959873587) (lf 1108007568553951430) (lf 3457297)) (node (lf 103914386186381) (lf 68723570810909) (lf 6376054863) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 95119098552453) (lf 14430101703) (lf 1657385143260282928)) (node (node (lf 12013707411) (lf 11274838056) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 8781650092566125265038) (lf 141304224653533)) (node (node (lf 100615582834823) (lf 16644751446) (lf 100615582834823) (lf 100615582834823)) (lf 1387141674136010772) (lf 14967070875) (lf 3162395)) (node (lf 12819062935) (lf 103915996946589) (lf 1585320401323032608) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (lf 53328528777233) (lf 12819325111) (lf 1099004218327990436)) (node (node (lf 10268844169) (lf 10201423896) (lf 10268844169) (lf 10268844169)) (lf 96218610196615) (lf 745549) (lf 1859763)) (node (node (lf 29139004465157) (lf 138550545711156) (lf 29139004465157) (lf 29139004465157)) (lf 12819226767) (lf 5839151123) (lf 141304157634752)) (node (lf 720660063086346376) (lf 9076653868811560468630) (lf 105181121517887267174711324) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (lf 15101075617) (lf 869299194305052832) (lf 1941739)) (node (node (lf 11745239183) (lf 138548935098396) (lf 11745239183) (lf 11745239183)) (lf 97318121824393) (lf 7315497029) (lf 2023639)) (node (node (lf 99516071190661) (lf 125357211287616) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 1098999269653364932) (lf 3547567)) (node (lf 981886983818403986) (lf 35738222026781) (lf 139103053652125) (lf 3522871))) (node (node (node (lf 4764917767) (lf 3408255) (lf 4764917767) (lf 4764917767)) (lf 1466531) (lf 11953940561512599404548) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 15033720928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1417261) (lf 6375989319) (lf 16980598971)) (node (node (lf 47832447000599) (lf 16913031292) (lf 47832447000599) (lf 47832447000599)) (lf 12148170899) (lf 1108007568553853078) (lf 3178773)) (node (lf 121506572181645) (lf 106115557187765) (lf 15101321431) (lf 3260741))) (node (node (node (lf 22541666164741) (lf 125353990062096) (lf 22541666164741) (lf 22541666164741)) (lf 125905424130181) (lf 14430036103) (lf 811091)) (node (node (lf 14161207443) (lf 123156577386536) (lf 14161207443) (lf 14161207443)) (lf 8707709976289488437388) (lf 6510223437) (lf 9445872513900345000124)) (node (node (lf 14429642899) (lf 15772418144) (lf 14429642899) (lf 14429642899)) (lf 1098981675319574676) (lf 53332555817045) (lf 3375389)) (node (lf 14966841499) (lf 7084401006900703232156) (lf 1153045214564941984) (lf 3539285)))) (node (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (lf 53330676293657) (lf 35738356260913) (lf 135255903977670)) (node (node (lf 42333143965709) (lf 10469269532) (lf 42333143965709) (lf 42333143965709)) (lf 11342766215) (lf 1679555) (lf 16712114405)) (node (node (lf 83417800140907063963435012) (lf 116560447045686) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450033) (lf 14698602707) (lf 3187075)) (node (lf 87971199107208) (lf 4228341787) (lf 139103053766869) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (lf 106113677893777) (lf 1153027620096835744) (lf 8389501029)) (node (node (lf 13892706439) (lf 12080930868) (lf 13892706439) (lf 13892706439)) (lf 92919873962120) (lf 14832771277) (lf 140754200477940)) (node (node (lf 117108525670533) (lf 138551351017536) (lf 117108525670533) (lf 117108525670533)) (lf 97318390276241) (lf 9003002017000365523092) (lf 3227913)) (node (lf 51129237020685) (lf 35738221977645) (lf 9298167940976408625308) (lf 3211583))) (node (node (node (lf 11208302727) (lf 83572547584016) (lf 11208302727) (lf 11208302727)) (lf 29139809902597) (lf 15369674949) (lf 131407344681134)) (node (node (lf 7674638256168252833928) (lf 1925283) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315234853) (lf 14966989007) (lf 1711436586065690716)) (node (node (lf 10256777027746147745798) (lf 14227955796) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1482805) (lf 6241869907) (lf 3277079)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 1008928926708973774) (lf 3293511))) (node (node (node (lf 92918464454791) (lf 10200834072) (lf 92918464454791) (lf 92918464454791)) (lf 125906229436549) (lf 13893165191) (lf 2056437)) (node (node (lf 15944596496403) (lf 138549740404776) (lf 15944596496403) (lf 15944596496403)) (lf 7449485359) (lf 14027448465) (lf 8255168575)) (node (node (lf 14429905047) (lf 15772450916) (lf 14429905047) (lf 14429905047)) (lf 1499191) (lf 68725718605853) (lf 3211553)) (node (lf 14966841487) (lf 4362592315) (lf 1859683) (lf 3490135)))) (node (node (node (node (lf 872488965) (lf 3228009) (lf 872488965) (lf 872488965)) (lf 10805813393) (lf 1441187619047702560) (lf 135255903748262)) (node (node (lf 112710479126669) (lf 100066027552796) (lf 112710479126669) (lf 112710479126669)) (lf 6715398561535624495238) (lf 1794243) (lf 16980549845)) (node (node (lf 99516071190675) (lf 15772074038) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605737) (lf 1744981) (lf 3260675)) (node (lf 1270064576834265106) (lf 12685107355) (lf 139103322218709) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (lf 123708011454617) (lf 811075) (lf 8389500973)) (node (node (lf 44533509398537) (lf 12886237248) (lf 44533509398537) (lf 44533509398537)) (lf 483373) (lf 13758931085) (lf 17181909236)) (node (node (lf 7822122132367603810436) (lf 14362894422) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1466419) (lf 1540282755446358038) (lf 3244301)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 53332690001999) (lf 3408193))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (lf 55528894275589) (lf 125908377182341) (lf 909393)) (node (node (lf 5570224147) (lf 16912769148) (lf 5570224147) (lf 5570224147)) (lf 11879686285) (lf 16040714439) (lf 14020088513050138345532)) (node (node (lf 118207768879251) (lf 123159664394326) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136125476) (lf 8255135771) (lf 3424537)) (node (lf 10805797015) (lf 139101174472885) (lf 1585320401457348688) (lf 3244363))) (node (node (node (lf 11342520455) (lf 100065759117336) (lf 11342520455) (lf 11342520455)) (lf 8412526040113556504708) (lf 14027366537) (lf 2056439)) (node (node (lf 46731190509587) (lf 13087703092) (lf 46731190509587) (lf 46731190509587)) (lf 7449600047) (lf 123709085556881) (lf 210014908956734)) (node (node (lf 18143619768341) (lf 2031851) (lf 18143619768341) (lf 18143619768341)) (lf 1396146124410372118) (lf 68725987057741) (lf 3211559)) (node (lf 999903581619568782) (lf 4228341815) (lf 7315693667) (lf 3277149))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (lf 35736342732825) (lf 106115691372719) (lf 1099008066820260036)) (node (node (lf 10268778629) (lf 117657945423896) (lf 10268778629) (lf 10268778629)) (lf 10846892702916925472774) (lf 13960265864) (lf 2056403)) (node (node (lf 29138736029701) (lf 12080472116) (lf 29138736029701) (lf 29138736029701)) (lf 12819226791) (lf 6107603027) (lf 141304224555201)) (node (lf 1261021641035644936) (lf 1107989974220161174) (lf 68725718556701) (lf 3506473))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 15100813465) (lf 141300197728433) (lf 909419)) (node (node (lf 1216014783430647814) (lf 123155772080156) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 26940786647049) (lf 7315529805) (lf 2040055)) (node (node (lf 86321931657349) (lf 116561118134336) (lf 86321931657349) (lf 86321931657349)) (lf 3288670225) (lf 1531274456545656852) (lf 3416479)) (node (lf 12550627475) (lf 9224227824150620029082) (lf 139103053717709) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (lf 811043) (lf 1613893) (lf 139104127393965)) (node (node (lf 114908697043081) (lf 14362001443) (lf 114908697043081) (lf 114908697043081)) (lf 1532079) (lf 1695823) (lf 1007707)) (node (node (lf 47830433718291) (lf 2031683) (lf 47830433718291) (lf 47830433718291)) (lf 3691405331) (lf 999917328870719638) (lf 3522833)) (node (lf 121506572230797) (lf 68723570745373) (lf 123710025195735) (lf 3547567))) (node (node (node (lf 1122313) (lf 116557896908816) (lf 1122313) (lf 1122313)) (lf 125905692598437) (lf 1695943) (lf 1007715)) (node (node (lf 14161191059) (lf 13087604776) (lf 14161191059) (lf 14161191059)) (lf 12684992653) (lf 1712209) (lf 141304224653501)) (node (node (lf 118207768879239) (lf 138552827412566) (lf 118207768879239) (lf 118207768879239)) (lf 103915996881045) (lf 14698569883) (lf 3195163)) (node (lf 14966546583) (lf 139100905971885) (lf 141302345474257) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (lf 53330676293661) (lf 12819292335) (lf 9003074083391570215076)) (node (node (lf 11342585993) (lf 15771828248) (lf 11342585993) (lf 11342585993)) (lf 11745435815) (lf 745551) (lf 1728691)) (node (node (lf 46731190509573) (lf 105565330604086) (lf 46731190509573) (lf 46731190509573)) (lf 16040583343) (lf 14430150867) (lf 141304157438144)) (node (lf 720660063086346376) (lf 4228358203) (lf 123709890978005) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (lf 88521223381137) (lf 1153027620231151776) (lf 1958123)) (node (node (lf 13892722831) (lf 11274616867) (lf 13892722831) (lf 13892722831)) (lf 792726454291169416) (lf 5167947789) (lf 2023607)) (node (node (lf 117108257235077) (lf 12885778496) (lf 117108257235077) (lf 117108257235077)) (lf 97318524493969) (lf 990909030104334484) (lf 3383707)) (node (lf 1286173) (lf 68723839311931) (lf 9298167940976811344076) (lf 3178813))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (lf 1859747) (lf 14295867589) (lf 909391)) (node (node (lf 7674638247921714299016) (lf 15301640227) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094042157) (lf 7449731143) (lf 16846119099)) (node (node (lf 47832446984211) (lf 117661971955796) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 9076798001593970114710) (lf 3227925)) (node (lf 121508719730837) (lf 106115557187741) (lf 15101321423) (lf 3293509))) (node (node (node (lf 22541666230281) (lf 16644177936) (lf 22541666230281) (lf 22541666230281)) (lf 99517413499013) (lf 1630343) (lf 679987)) (node (node (lf 14161240211) (lf 125355600674856) (lf 14161240211) (lf 14161240211)) (lf 1433647) (lf 53331750395921) (lf 9445872513899808129212)) (node (node (lf 118209782145171) (lf 16644833376) (lf 118209782145171) (lf 118209782145171)) (lf 1098977826827436180) (lf 68725987057755) (lf 3440925)) (node (lf 12819030159) (lf 9298023808194401697964) (lf 9445746397716005126304) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (lf 53330676293649) (lf 35738356260897) (lf 135255903977638)) (node (node (lf 9887797121270329483268) (lf 10940022812) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12282355879) (lf 1794253) (lf 16712114389)) (node (node (lf 83418980732527781374738436) (lf 117659958689846) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416622121) (lf 14430134419) (lf 3195139)) (node (lf 87971199090824) (lf 8254873627) (lf 121510733455517) (lf 3244337))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 123705863938193) (lf 565315) (lf 7315693645)) (node (node (lf 13892968591) (lf 12214255651) (lf 13892968591) (lf 13892968591)) (lf 96768366002312) (lf 15906513101) (lf 140754200477940)) (node (node (lf 117110136348821) (lf 14227767363) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 1098999269653250196) (lf 3293449)) (node (lf 51131384569877) (lf 35738221977629) (lf 1826911) (lf 3309887))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 55528894308389) (lf 14295801989) (lf 909421)) (node (node (lf 1204243) (lf 2031651) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 16040730831) (lf 1711436586065690684)) (node (node (lf 10256777044238822162438) (lf 15772319828) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 33538661834789) (lf 8255152219) (lf 3293463)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 1843297) (lf 3342663))) (node (node (node (lf 9731907719) (lf 10939990040) (lf 9731907719) (lf 9731907719)) (lf 6641602578041397330052) (lf 14430036103) (lf 2007267)) (node (node (lf 29138736029715) (lf 100067638165556) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 123709085573265) (lf 7449862207)) (node (node (lf 118209782145159) (lf 16644866148) (lf 118209782145159) (lf 118209782145159)) (lf 34638307680295) (lf 53332555767885) (lf 3178789)) (node (lf 855771900466610318) (lf 35738356211759) (lf 13060772240729089523746) (lf 3539287)))) (node (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (lf 12953329821) (lf 11806208975238779502624) (lf 1108016365385072806)) (node (node (lf 112710479093893) (lf 105563585773596) (lf 112710479093893) (lf 112710479093893)) (lf 1384489) (lf 1053962173398220994) (lf 16980549813)) (node (node (lf 117108257235091) (lf 16644489270) (lf 117108257235091) (lf 117108257235091)) (lf 3288703017) (lf 1531274456545771588) (lf 3293443)) (node (lf 10537361555) (lf 16845873339) (lf 123709890928797) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 1335331) (lf 1614019) (lf 68726792429645)) (node (node (lf 82209907429036952849072136) (lf 1597475) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 10994736881380318609442) (lf 15906611405) (lf 2056315)) (node (node (lf 7822230218758660702340) (lf 15033172035) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3691421747) (lf 1540278906820018198) (lf 3326221)) (node (lf 85837127663781805736230924) (lf 68723839311901) (lf 6510338135) (lf 3440961))) (node (node (node (lf 11208417415) (lf 98965710602256) (lf 11208417415) (lf 11208417415)) (lf 88255274378863047984037892) (lf 8412670172895966150788) (lf 909361)) (node (node (lf 82814444134824463330082835) (lf 98967321215016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906250925) (lf 16040845519) (lf 1711436585126035516)) (node (node (lf 10268893319) (lf 125358687682646) (lf 10268893319) (lf 10268893319)) (lf 1387141674136125460) (lf 104576584825608357357961242) (lf 3473689)) (node (lf 12819112091) (lf 106115557073053) (lf 12986944728738600452128) (lf 3260747))) (node (node (node (lf 84122371432581) (lf 105563317338136) (lf 84122371432581) (lf 84122371432581)) (lf 1368103) (lf 13960265924) (lf 2023651)) (node (node (lf 46732801122323) (lf 116560312827956) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 15101206673) (lf 210014103650366)) (node (node (lf 13745439023113) (lf 16912449643) (lf 13745439023113) (lf 13745439023113)) (lf 1396149973036613654) (lf 53332555702301) (lf 3309863)) (node (lf 999903581619536014) (lf 4228309039) (lf 6778806309) (lf 3293533))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440993) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528777241) (lf 12953575607) (lf 1099008066820260004)) (node (node (lf 11342520453) (lf 123155503644696) (lf 11342520453) (lf 11342520453)) (lf 10846928735012479320070) (lf 13960249480) (lf 2056371)) (node (node (lf 46730922074117) (lf 15772057652) (lf 46730922074117) (lf 46730922074117)) (lf 11745419407) (lf 5704933395) (lf 141303956119745)) (node (lf 1261025489527685128) (lf 1107986125593821334) (lf 105180088500219139439820828) (lf 3522857))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (lf 12953329809) (lf 141300197728417) (lf 876643)) (node (node (lf 9731956871) (lf 125354795368476) (lf 9731956871) (lf 9731956871)) (lf 10920688686960707141640) (lf 5436448781) (lf 16712130775)) (node (node (lf 99516339658901) (lf 117660629778496) (lf 99516339658901) (lf 99516339658901)) (lf 4362477585) (lf 121510330785941) (lf 3449251)) (node (lf 14698111123) (lf 1548349) (lf 121510330736797) (lf 3473719))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (lf 1351843) (lf 55531042086981) (lf 1067481769849749676)) (node (node (lf 114910844559501) (lf 14362632278) (lf 114910844559501) (lf 114910844559501)) (lf 1532067) (lf 5436465223) (lf 1007675)) (node (node (lf 30238247673863) (lf 2031811) (lf 30238247673863) (lf 30238247673863)) (lf 12282405043) (lf 1108007568553951382) (lf 3391763)) (node (lf 88521223348365) (lf 95507501207548606221221916) (lf 15101321435) (lf 3178821))) (node (node (node (lf 22541666164743) (lf 117657408552976) (lf 22541666164743) (lf 22541666164743)) (lf 99517145063557) (lf 13893165191) (lf 1007699)) (node (node (lf 10403111059) (lf 116559507521576) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 6510223439) (lf 9445872513900345131228)) (node (node (lf 118209782161559) (lf 125359358771296) (lf 118209782161559) (lf 118209782161559)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3244315)) (node (lf 12819062927) (lf 139100905971869) (lf 1153045214564942032) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (lf 35736342700049) (lf 864796144299327662) (lf 1099008066820014244)) (node (node (lf 11342651529) (lf 16644243480) (lf 11342651529) (lf 11342651529)) (lf 100616656707719) (lf 12175328519692063703106) (lf 9224480056518695862450)) (node (node (lf 46732801187861) (lf 12214362166) (lf 46732801187861) (lf 46732801187861)) (lf 16040452239) (lf 14698586323) (lf 141303889002688)) (node (lf 87971199107220) (lf 4094124083) (lf 139103322218715) (lf 3260715))) (node (node (node (lf 11074084997) (lf 3539315) (lf 11074084997) (lf 11074084997)) (lf 106113677893785) (lf 9445602264933595480224) (lf 1925347)) (node (node (lf 113811198713999) (lf 11275624488) (lf 113811198713999) (lf 113811198713999)) (lf 96768366002340) (lf 7315628109) (lf 16577650871)) (node (node (lf 117110136316053) (lf 15772155968) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783057) (lf 1098999269653364884) (lf 3178761)) (node (lf 33537319477269) (lf 33539064504349) (lf 8265136760400524181660) (lf 3277117))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (lf 1351717) (lf 15369609413) (lf 909359)) (node (node (lf 7674638256168252850316) (lf 15302156388) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315267629) (lf 7449862223) (lf 2072701)) (node (node (lf 47832446984199) (lf 123159530176596) (lf 47832446984199) (lf 47832446984199)) (lf 12282388627) (lf 1794139) (lf 3277077)) (node (lf 121508719730829) (lf 139101174472891) (lf 14967070935) (lf 3211591))) (node (node (node (lf 9740061023700435124228) (lf 138548129792016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125906229502117) (lf 14430101703) (lf 1666398938913718322)) (node (node (lf 7748434236364146507923) (lf 15771959336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719399) (lf 6510223377) (lf 9335178535360133824700)) (node (node (lf 12282159239) (lf 138553498501216) (lf 12282159239) (lf 12282159239)) (lf 9002857884217955877012) (lf 53332555816989) (lf 3490077)) (node (lf 14966513807) (lf 1564735) (lf 1153045214564843680) (lf 3408215)))) (node (node (node (node (lf 873787397950718084) (lf 3342691) (lf 873787397950718084) (lf 873787397950718084)) (lf 10625612834976674545680) (lf 11806208975238779502624) (lf 130857051930790)) (node (node (lf 86321394720901) (lf 92369446043676) (lf 86321394720901) (lf 86321394720901)) (lf 11745419399) (lf 1695939) (lf 16712114357)) (node (node (lf 83418980840616371454885892) (lf 123157516910646) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737416622097) (lf 14698569875) (lf 3227907)) (node (lf 1270046982634954770) (lf 12819341499) (lf 139103053766813) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 123708011454621) (lf 581699) (lf 7315693613)) (node (node (lf 927837190414786694) (lf 12215148598) (lf 927837190414786694) (lf 927837190414786694)) (lf 96768365985928) (lf 14832738501) (lf 16712122612)) (node (node (lf 117110136283269) (lf 14228676692) (lf 117110136283269) (lf 117110136283269)) (lf 106114751733905) (lf 1761367) (lf 3326217)) (node (lf 51131384569869) (lf 68723839311925) (lf 53332690034775) (lf 3350935))) (node (node (node (lf 10134610055) (lf 9663963152) (lf 10134610055) (lf 10134610055)) (lf 29140078338053) (lf 15369543813) (lf 7449976913)) (node (node (lf 1543675923) (lf 2031779) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 14027448463) (lf 1711436586065559612)) (node (node (lf 10268893331) (lf 16644735060) (lf 10268893331) (lf 10268893331)) (lf 33538661720085) (lf 6376087635) (lf 3375385)) (node (lf 8117414157133615939724) (lf 106115557138605) (lf 53332690051153) (lf 3162443))) (node (node (node (lf 92919001325703) (lf 92369177608216) (lf 92919001325703) (lf 92919001325703)) (lf 8412490009117514285188) (lf 14027382981) (lf 2007251)) (node (node (lf 46730922074131) (lf 105565196386356) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 15101206733) (lf 210014909087838)) (node (node (lf 7896026202252887867526) (lf 138553766936676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396149973036711974) (lf 68725987057749) (lf 3227941)) (node (lf 999887088542466190) (lf 4362592311) (lf 1876195) (lf 3359067)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (lf 15100813469) (lf 1441187619047604256) (lf 827433)) (node (node (lf 112711552966797) (lf 13087506460) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663461) (lf 1679437) (lf 16443547861)) (node (node (lf 99516339626131) (lf 138550679928886) (lf 99516339626131) (lf 99516339626131)) (lf 4362477613) (lf 1531274456545771540) (lf 3318163)) (node (lf 12550643867) (lf 12819325107) (lf 139103322218701) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 303139) (lf 1630403) (lf 110016824868412175078228012)) (node (node (lf 82209907429036952849055752) (lf 1597603) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1433773) (lf 14832738445) (lf 1024123)) (node (node (lf 7822230220957683957892) (lf 15033983072) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959857203) (lf 1540282755446259734) (lf 3211535)) (node (lf 86322065875085) (lf 33538661785629) (lf 6510338127) (lf 3473729))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 88255274414894044026257412) (lf 1630279) (lf 7449747505)) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 14966972559) (lf 141304224768237)) (node (node (lf 12282175639) (lf 14362173526) (lf 12282175639) (lf 12282175639)) (lf 1387137825643986964) (lf 14967087323) (lf 3490073)) (node (lf 14966841505) (lf 139101174472877) (lf 1585320401457348640) (lf 3293515))) (node (node (node (lf 92918464454789) (lf 10201096216) (lf 92918464454789) (lf 92918464454789)) (lf 30239724216359) (lf 114362498449544) (lf 2023635)) (node (node (lf 15944596496389) (lf 117659824472116) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 1008921229322190992) (lf 1720442135247568958)) (node (node (lf 18143619751945) (lf 16913358972) (lf 18143619751945) (lf 18143619751945)) (lf 11437260579116744491030) (lf 68725987057693) (lf 3326247)) (node (lf 999903581216882830) (lf 11732417495893935570990) (lf 55531981545509) (lf 3342685))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xed437785a91151 0x1a041c44983874e 0x20cc40343818702 0x19e41b843898eb6) (w 0x9b41f1836786ce 0xd1c1c2426d8262 0x4c41338366900f 0x261e35f86fa930b)) (q (w 0x1bea4c4c5030a75 0x17c271498b8cce 0xbfc18185cd03fa 0x1e40428016931b) (w 0x12ee25d80a0931f 0x1bb637886730dd9 0xcf4378c10906b9 0x264e1ec836a9323))) (q (q (w 0x1e824cac8490fd9 0x26663ab89979092 0x266e19e818306f2 0x20f441d499d8212) (w 0x1b4c4d0c805133f 0x18f42bd89a38bbe 0x182433a860e934b 0xff413f83768c13)) (q (w 0x1dd43c6825d057a 0x1c4438b87130e32 0x1a2c30a460f800e 0x52c0c149a78d02) (w 0x26ae4ca87569353 0x19a41bc49ad8a76 0x21343d489af8df6 0x1fc43f987270e52)))) (q (q (q (w 0x26ce336853a9363 0x14b629a86770a59 0x1b9c29ac6850a5d 0xcf41bc49b58d36) (w 0xd441a7840e936f 0x26ee281851e9373 0x20e44dec849108d 0x270636b86fb137f)) (q (w 0x270e0ce811f03a1 0x27160ab815d002d 0x15162a2867f0a95 0x14c22a5c5c908c6) (w 0x272609b89c788aa 0x26024e5c10106b9 0x24a24e6c6970d3a 0x24ca4e7c7030e02))) (q (q (w 0x273e4e7896f0e0e 0xb224e8c2250325 0x64a4e9c4030812 0x1a4435d49d58446) (w 0x1f8a4ecc70113af 0x24c24edc7ed1092 0x1db24eec96d0456 0x6f44efc79b1066)) (q (w 0x20f43dd435986b2 0x1aec33886b893c3 0x1aee42488028d73 0x27962f089e3908e) (w 0x20a639688290cdd 0x1e6a4f3c6950d61 0x275449449e99066 0x1f924f5c193044a))))) (q (q (q (q (w 0x27be40289ed907a 0x14e435dc6bb0fd9 0x27ce406880a93e3 0x27de2f089f58f82) (w 0x66a4fcc9e10f31 0xd7a1cac55b072a 0x15222adc7250f32 0x1afc37b49fb88d2)) (q (w 0x27fe41987e693fb 0x28060de85230eda 0x1fa4394879d06bd 0x28162e585469407) (w 0x178a503c6670ded 0x28263f28725100a 0x1be2505c44d0a55 0x1a9c35b4a0d8d7e))) (q (q (w 0x28462358544941f 0x1afc509c3f70df5 0x285e42487b8942b 0x107a3b2c8370ec9) (w 0x2866423872d0f72 0x1ee20a8c75102a1 0x8640fa4751932e 0x287619882c89437)) (q (w 0x107a50fc44d0a59 0x13043774a2187ee 0x289619e835e9447 0x242a513c6690ded) (w 0x1ada514c6970d22 0x28b65148a2b8d52 0x1d52517c6690df1 0x1ca43b7471f8e3e)))) (q (q (q (w 0x1a4434d89568eab 0x1e4440087de8edf 0x1ad2518c2bd091e 0x1a444844a338d4e) (w 0x1aa435a4a358d3a 0x28e61a5836a946f 0x11ac00b4a3b8246 0x28fe1308366947b)) (q (w 0x1baa520c7030d71 0x1e4a521c69d07b6 0x14ba3c9c2bd0e46 0x262c29c4a458a1a) (w 0x29261478380948f 0x292e1f3869d0dd5 0xb22526c45f0a71 0x1a6c2974a4f8d96))) (q (q (w 0x12c42424a518b52 0xb5c1644a538906 0x295e41e879894ab 0x251e46b8947002d) (w 0x1e7252cc6770dd5 0x148252dc7e9101a 0x152252ec33d1406 0xf9c1b54a5f88d6)) (q (w 0x298e144838094c3 0x1bf250bca17108d 0x27e42104a199432 0x2826504852494cb) (w 0x28f2533c80d0fd1 0x9241594a3d887e 0x18c43764a69848e 0x29b6118818c94d7)))))) (q (q (q (q (q (w 0xe1a537c6c50df5 0x1bea538c67f0d1a 0x1b242b34a738cd2 0x29de07081f494eb) (w 0xaf253cc66d0a41 0xa4c15a47918f22 0x29f633c86e694f7 0x68e28b81a30acd)) (q (w 0x1e6437d866906bd 0x1eec3968725108e 0x262c29d48478f72 0x231c49d89c494ff) (w 0x1abc1c349c582c2 0x92412588b71503 0xd1c34e8a609507 0x58c0ac801694c3))) (q (q (w 0x8bc1f08432950b 0x2a263a8841a950f 0xd74545c9e9107d 0x4042bf83c30dae) (w 0x2a3e19e86bf151b 0xd8a548ca8b0dad 0x2a4e12a832314ca 0x1eec54ac3f70835)) (q (w 0xcf41ae87990e4a 0x2a662bf86d6952f 0x1a9454dc6950d6d 0x2a7e2d38a1e953b) (w 0x1b5a550c08b0319 0x1e6c39386bf107e 0x2a9635f86d69547 0x1b52553c6bf0da9)))) (q (q (q (w 0x265c41c4aa9937e 0x2ab6370868e9557 0xdda4e0c6bf1381 0x1cb43d08aaf87ee) (w 0x15dc31989509563 0x10aa559c6d70daa 0x5a55ac30505fa 0xdda55bc1250232)) (q (w 0x20ea544c3f71512 0x2aee20d8ab993c2 0xf0c55a822f1141 0x4940ca4ab5874e) (w 0x564542898f157b 0x63c08c898e950b 0x174a4c7ca850326 0x7d426c85638ac6))) (q (q (w 0x2ac43dc4a8583fa 0x114c3054ab19442 0x15fc548835a957f 0x16f429c4ac18786) (w 0x2b1639687ed1587 0x1ada563c66d06b9 0x1fcc5234ac98d4a 0x1ea43938729109a)) (q (w 0xfdc2de83770f4a 0x2b2e41987f0948f 0x19b45098539109a 0x291e2de8a470cd2) (w 0x1e9642688330f49 0x1c5a566c6fb06ee 0x1c3c68acf9062 0x182c171864895a3))))) (q (q (q (q (w 0xb8c15b4ad38c0a 0xb2256ac64905ba 0x1f6a1e9c3d307ca 0x2b3e2478007159e) (w 0x2b5e392883b0dad 0x2b4a56cc9a10dad 0xcf41ad4adb88b6 0x2b7e41887da95bb)) (q (w 0xada562cac50fc5 0x165c2b3407f80fe 0x19043024ae18342 0x2b9619e837695c7) (w 0xf561ea83e90591 0x103a573c9e30df5 0xe860fe81f70742 0xb22390c7230e41))) (q (q (w 0xdb41b5840b05be 0x1a3a391c347100e 0x265441c4ae9869a 0x2bb62ea870c95d7) (w 0x1afc29c8aeb0da5 0x22242bb86330b7a 0x140c34886931122 0x1b4c32b86f695df)) (q (w 0x200c41c884d0bb6 0x1fb43f8872d0e4e 0x2bce40687f295e3 0x47c51c4af58f52) (w 0x2bde30f88889473 0x1ada57cc34d0591 0x220c234888515de 0x2bbe22f86a5153a)))) (q (q (q (w 0x177c36b8415130d 0x1c9c4018839109a 0x14e43f687f10e5a 0x1fc62bb86bf0a06) (w 0x2b9257dc6bf0da5 0x1a4435b4afd87ee 0x15e4087851e95ff 0x2c0e35286b09603)) (q (w 0x106a4d0c9a10bc5 0x177a582c5df13ea 0x27bc2ef49f193e2 0x2c2634986b0960f) (w 0x2462585c3a7085d 0x140c29c4b0d8c66 0x2c4655d86d6961f 0xd74589c9f90835))) (q (q (w 0x1cb43d08ae4962b 0x2b642ef4b179072 0x2c6635d85de95b3 0x108458dcab90da9) (w 0x2bd41bd4b1d876e 0x52c19e853f163f 0x1b52591c5bd1643 0x196436a4b258c76)) (q (w 0x1d863958760964f 0x10cc21883dd13a5 0x13bc2f04b29843a 0x2cb623489149657) (w 0x2262597c51f0a06 0x27fc41f4b318206 0x2cd636985251667 0x181c3058631088a))))))) (q (q (q (q (q (q (w 0x1b5c333851e966f 0x1c9c394883f0fd2 0x257a3f4c79b0f3a 0x1c643c682bd08d2) (w 0xff40a380070e2e 0xa45978b1706f6 0xd7c1e083b1047e 0x19b4281850706ba)) (q (w 0x1f9c292851f086a 0x1cb439387a10f36 0x1e6e0848839107e 0x1c5e38c8717000d) (w 0x19b439387e70a3d 0x1fa436b835d107e 0x257e34986048e33 0x2c5e2818ac50a3d))) (q (q (w 0x1b4a59cc19f03f1 0x1f8c41c851d0c02 0x140c56187ed0e5a 0x240c23486bf11fe) (w 0x15dc22f86970d26 0x2cee03681868c03 0x2cf608483b70e31 0xe12255c4ab0da5)) (q (w 0x2be6124829515f2 0xda259fc0f10a49 0x1cac3c34b41868e 0x1eae39587aa8f0f) (w 0x240a5a1c28d0591 0x67c0eb4b458c66 0x28960848a24968f 0x1b4a395c72b0f3d)))) (q (q (q (w 0x1f9c5868727107e 0x2b4415e4727965e 0x2b4631886d28f3f 0xd72597c26f1681) (w 0x2d2e3348b498fd2 0x2cf659e83b70212 0x147a3c6c78d0579 0x1b4a5a6c6d31666)) (q (w 0x1f8c41c851f0cce 0x19a43368b4c969f 0x1f6e3ed848e96a3 0xb225a9c3cb0591) (w 0x1b725aac3e307a2 0x199c36b4b579572 0x208e412882296b3 0xdaa5adc1a10acd))) (q (q (w 0x4241af4b5d85be 0x2cc60848b3096bf 0x107a5b0c6691425 0x190c3034b638f7a) (w 0x84c103889c96cb 0xdf44cc818696cf 0x2da64f687589333 0x1c463898711000d)) (q (w 0x147a389c4070855 0x2c5a5b5c7250fca 0x187c4bb4b6d8af2 0x2dc64ca879696df) (w 0x14f23c1c8250f05 0x2dce0a589a91356 0x140c5614b758a06 0x2de62bc85de96ef))))) (q (q (q (q (w 0xcf45bdcb1f0a79 0x187c4794b7d8296 0x25dc5be891f0522 0x140c56486931452) (w 0x2bbc13e845f12ca 0x42458b4b7d88d2 0x16f43f84b7f8aee 0x2e060a0853e8fe3)) (q (w 0x180622f8b7f0c01 0x2d44422872b16bd 0x95435f86330da6 0x23fc474895d0212) (w 0x1a5c2bb82910c02 0x1e6c36946018d26 0x23fc4ae86bf0c66 0x1a4c34b857704fa))) (q (q (w 0x2d14369479b8c02 0x20e43d4837b0cd2 0x1fb43f9872d0e52 0x2dfc47a814b0a7a) (w 0x1a4c300879b0a06 0x15dc13e845f0d2e 0x147c5b481828c03 0x8fc1218b5e8f37)) (q (w 0x2df43008ac8968b 0x2a92300caef08d2 0x2d463dd87251076 0x51c0c34b7d952a) (w 0x2e0e113842a96ff 0x1d6a5c2c65b0bb5 0x2e1e3de875b9066 0xd341d24b898306)))) (q (q (q (w 0x2e362de89f09717 0x18045c7c6a515fd 0x1f964f087e48c03 0x25324f0c61f1255) (w 0x197c2f04b9188d2 0x2e4e34b8ac88cbf 0x2e5629e866d06f5 0x14f25cbc45b0c15)) (q (w 0x1fb45ca4b998cda 0x2e1c0c34b958f42 0x16f42ef4b9b8842 0x1f04394880b173b) (w 0x1a5c35b47298842 0x2e7e34986b69017 0x187c4a84ba18d4a 0x244c14888e71742))) (q (q (w 0x2bbc5c988fd1646 0x2bbe300845f04fa 0xdea591c6790709 0x2e42396c72d0f42) (w 0x2a12300c60115de 0xddc1bd83ef0282 0x2bbe0ce81d48f43 0x1b5a5c8c099019d)) (q (w 0x20ec5d1c35d0cd2 0x106a392c7250f32 0x20d43b147998f76 0x14fc35d85e08ec7) (w 0x180654e8600974b 0x3ba5d3c45b0a59 0x2eae0908ba9833a 0x1b625d6c511069e)))))) (q (q (q (q (q (w 0x1e745d146d98d7e 0x27d42f14ba39086 0x2ec65148ac8975f 0x2dda5d9c10f16d9) (w 0x8644c74bb58fde 0x21243f18b011156 0x140c1248b770fda 0x1adc348895912ca)) (q (w 0x2ec421f845f08d2 0x263e35286011536 0x24ca5dbc1a103a9 0x2c0457e88ab045e) (w 0x212440687e30f52 0x140c5bb87ed0fe6 0x2eee11081929773 0x2adc0c7814106f5))) (q (q (w 0x1f8c3d48b011156 0x1fb43f98849101a 0x25942818b771772 0x247c4ac833d08d2) (w 0x263c56486910d2a 0x117c124827d1762 0x1fb63008061087e 0x2adc3f9c219031d)) (q (w 0xf0c0878b48931f 0x3c4100818e9693 0x2dec0a08b17171a 0x15dc19e845f04fa) (w 0x2144e24bb98a06 0x2adc10c898f032a 0x15dc5dc8b491146 0x1804030843f0492)))) (q (q (q (w 0xa6a4e2c33d0fda 0x50418389d5011e 0x21243d18b950f42 0x9f441d8839107a) (w 0x88c030845f0492 0x2adc15581948f43 0x2ad421588a10536 0x1e8455983a70786)) (q (w 0x2b3449283ef0446 0x117c124827d148e 0x1a4c2ea8061087e 0x25342de86bf067a) (w 0x3840fb42ab8d2a 0x18044e282aa8f43 0x2ed2155c4690fda 0x58441d8915107a))) (q (q (w 0x3c4586818f0da6 0x117c48687270446 0x1a5448985770d26 0x1fc459647278d7e) (w 0x117c15589130e4e 0xaae34a87ed0c02 0x262c0c780f10a3d 0x1c9e1f785b503be)) (q (w 0x151c451810f0e31 0x20cc42587e70e4e 0x1b5c41d883f107a 0x1c9e1db85770fe2) (w 0x22842bf820d1621 0xfbc4c78727076e 0x11a45b689268e4f 0x1c9c492889d021e))))) (q (q (q (q (w 0x1a5433b845f0d4a 0x101c35f843f131e 0x1c9e352815f1646 0x1b4a3f3cb1306b5) (w 0x1c9c15548338c66 0x1fb430080610492 0x2bc45bb42ab9592 0x151a300c5770d7e)) (q (w 0x16f430047278a1a 0x18ec1e086d48c03 0xe6e1cd83ec9077 0x6521f6c307016d) (w 0xc8421048a3811e 0x271657a853c931f 0x117c47f860111f9 0x2a6c23482ab0fda))) (q (q (w 0xf5c5a942ab8d4a 0x1a9440582aa8fdb 0x107c3a8837c8557 0x2ace2e585e8948f) (w 0x108255acb330a39 0x8142104ab79712 0x18c41754af1877a 0x2c360af838495eb)) (q (w 0x2c4e1e185850e31 0x1fb2591cb330dad 0x2cb6218842d065e 0x2d2608185851375) (w 0x1ba434382d706d1 0x2c8c28f4b5385ba 0x2db605580d09647 0x18625c4c5850a3d)))) (q (q (q (w 0x150a5cac6a50bee 0x15225dac5130b8a 0x2ee6357816d0a2a 0x2ef64c489db0a3d) (w 0x2efe1e683dd0591 0xb041a4827706d1 0x136e26d86529783 0x64a5e1c5f70c29)) (q (w 0x10145df4bc580a6 0x6aa5e3c4310866 0x17c25e4c1f50b8e 0x2f362cf8bcb89ee) (w 0x2cce2918b330db5 0x17ba31ec4470c7a 0x16442f54bcf8b96 0x21455e4bd18b8a))) (q (q (w 0x2f5631986d497a7 0x192c5ebc45f0c39 0x64c016818e97b3 0x274c17e843097b7) (w 0x274a5eec3d70fda 0x2f7e2168433066a 0xcbc5f0c0ab0621 0xf5c3f68bdd13a6)) (q (w 0x1a1c1b54bdd97be 0x2f9614a838297c7 0xe925f3c4010591 0xbc1b34be9833e) (w 0xb840694beb805a 0x295617f8a5497db 0x29525f7c0550c31 0x10cc1b583710692)))))))) (q (q (q (q (q (q (q (w 0x2fc6018860a86e3 0x2fce33a868b06d1 0x2fd633a868b06d9 0x28a5fbc3030861) (w 0x1c840034bf98982 0x17dc35586188e43 0x2ff616e860c97f7 0x3425ffc299070d)) (q (w 0x29c0684c0189fa 0x30162c286d69807 0x301e350827306d9 0xe1a604c3090705) (w 0x302e1a38807060a 0x201a606c6ad17c9 0x11b42424c0f8d5a 0x2d765ae836c9823))) (q (q (w 0x7f23e1c7c50f85 0xc1e2068381060e 0x762609c2fd0701 0xb5c19c4c15806a) (w 0x1c8e6058722982f 0x32260cc0ad09c5 0x14ba60dc05300b2 0xf3c1644c1d8b36)) (q (w 0x43c5c44c1f87be 0x101460984309713 0x2ef62818bbc9827 0x30863198b570839) (w 0x63a554caa9130d 0x2b7c3e44c2382be 0x1ba256fc44b091e 0xdac1b886870c56)))) (q (q (q (w 0x12ea1b8c3db085a 0x1641f644bb806e 0x1466220851887db 0xa6a22ec43d08b9) (w 0x18b4329429b8492 0x191e31586468ca7 0x9da324c62b0c91 0x91c13a4277848e)) (q (w 0x9e6123827884eb 0x2d0213dc24704f5 0x1aa44034c258d2e 0x30a63538a9a984f) (w 0x136a52ac24714a9 0x49c4c944db8c5a 0x18fe311863e9327 0xa12143c241050d))) (q (q (w 0x10d422542858482 0x118621b84608897 0x9722fac6270be9 0x8fc12f425d847e) (w 0x29ee03d8a7a84bf 0x2d9255fc69f157d 0x1aa45864b658d32 0x2e5e34f8b96961b)) (q (w 0x2be25a9c3e516a5 0x18ac56a4af98d5a 0x2b560878b128c57 0x2f7a163c2c71781) (w 0x160431e4b13844e 0x260e34d89828c7b 0x2f7256dc69f15b5 0xc044c64bc1844e))))) (q (q (q (q (w 0x183e11f860e8603 0x1a38ec71d000d 0x1c6c00347158e2a 0x1c6e3a380dc800f) (w 0xaf206ec74901b9 0x1e2c15e47478f12 0xaf63c782bc8e93 0x123a3c4c7d7091d)) (q (w 0x1f74247478b8fb2 0x1f5e3ef848e8f1f 0x1572247c7e1091d 0x204c2fa455d8fee) (w 0x1f7640b85f48fb3 0x17d23efc8110be9 0x20ac33745f5902a 0x1fde417866e8fc3))) (q (q (w 0x1572337c82d0cdd 0x20f438d455d9092 0x1f8641e87e08e37 0x1d7a3a1c8250e85) (w 0x1f143b8475f901a 0x1d163e287448ee3 0x1d1a06ec7c501b9 0x20d43c44747906a)) (q (w 0x1c5641b87148f13 0x1e2a3a4c8370e91 0x20dc3ef478b906e 0x1cce41887328f8b) (w 0x1dda3a6c8310e99 0x20c43e447779062 0x1f4641887d08f93 0x1f623efc8311035)))) (q (q (q (w 0x207c3e547d99062 0x1e40f80068f97 0x1e3a15ec81f0579 0x200439a478f903e) (w 0x1f3640087cc8e6b 0x1ff23e9c8010fa5 0x200438e47fd9002 0x1f5e40087d68e3b)) (q (w 0x1cda3bfc7b70efd 0x1edc39e47378f6e 0x125e24b80168e7b 0x5a220c441002d) (w 0x22f400b443d887a 0x10fe21f80168f6f 0x5a221c443002d 0x126c00b44938926))) (q (q (w 0x200647280168937 0x5a406c943002d 0x248c00b4811926e 0x20564a580169027) (w 0x5a40bc93b002d 0x220400b481b9222 0x209649f8016903f 0x5a415c8fb002d)) (q (w 0x227c00b482d90c6 0x5600a849c802f 0x1272417c8bf0939 0x4424e400d801a) (w 0x1276469882e8023 0x110a3dbc23d0f6d 0x9143ee4443849a 0x17d612285f48fbb)))))) (q (q (q (q (q (w 0x1f623e2c2450f89 0x22bc40047d9848a 0x2036467880c9003 0x204a408c8c31021) (w 0x236c40a48139176 0x205e4638816902b 0x207a40dc8b71035 0x232c412481f90ea)) (q (w 0x20ae459882a904b 0x5a416c8591059 0x1a745a94017912a 0x20c657c8380905f) (w 0x14b428884550881 0x20d634d859b0a5e 0x20de1da83b71155 0x1e7e1a0833f0f3d))) (q (q (w 0x9da41ec453090d 0x21261b68b5d005e 0x340088015128d 0x1c943dd485992f6) (w 0xed42c2842110c7 0x5644a34881821e 0x1ab430c489582c6 0x1eac1bc489f8522)) (q (w 0x1baa459c851115f 0x1a1445bc64705ce 0x14bc29688bd8972 0x22fe2cd89b50d36) (w 0x29ec15982d704f5 0xd2c1b648c78526 0x99c1b648d384d2 0x226247dc34711cb)))) (q (q (q (w 0x1b9a488c3b7077a 0x26c44c448b7916e 0x24de14886149247 0x10b4197833517cd) (w 0x1014218493b8866 0x250e01c8368927f 0xbfc16482c70692 0xdc4219842d105e)) (q (w 0x141c2828ace858f 0x15e40818a088a0f 0x26365b485249297 0xda425e82e30c8d) (w 0x19ec34086e90dd6 0x27b453c835c9413 0xb745274a7994ae 0x1c62527c6ed0dd6))) (q (q (w 0x1a7416347199696 0xb8c13b42c787b6 0x1a1c1b4836b0072 0xb22567c6ed0dd6) (w 0x1c5a57cc335065e 0x16ac0eb4b4b8286 0x29be2dc8a6e96a7 0x2f7627384eb091d)) (q (w 0x6225efc6850a91 0xc8c2104be781fe 0x173c2898ae09857 0x5ac0774ae18d92) (w 0x6741a58c2d8a2a 0x1d44a34c2f823e 0x25ec57c886c9863 0x1c3a94c3391ae))))) (q (q (q (q (w 0x278c2ef4c3582aa 0x15ac2dc8a6f186f 0x30ee1a283789873 0x101c1c24c3d8286) (w 0x2474357834702e6 0x310630f8974987f 0x15ac621c5b90bbd 0x311e25e8646988b)) (q (w 0x262c28f4c498dd2 0x201440189ed137a 0x1c3a74c4b8bbe 0x310e2b78c42989b) (w 0x11fa627c2d704ed 0x16945054c5188ce 0x17442e7885898a7 0x4400a881298ab))) (q (q (w 0x19a41bb4c57801a 0x316e140837a98b3 0x317604b808101a5 0x322601c0751805) (w 0x31860538c5f8132 0x2d2a631c4eb0bc5 0x5c45084b4b828e 0x1eac4de89ae98cb)) (q (w 0x178a4d7c80f1006 0x1afc5ea4c678aee 0xf1e3d683c698d3 0x1b4c31483910e8e) (w 0x18a43694c6b8dba 0x297e0b88a5e98db 0x1b5a637c5d10a89 0x300c4a34c718d86)))) (q (q (q (w 0x1a8c4e44c0398ba 0x2bee3198afa9393 0x31ce0b58171128d 0xbce17882f30df1) (w 0x31d621c84350a39 0xbc41778c5905e5 0x1aac234854285df 0x31661a3836a85e3)) (q (w 0x20525f0c40d17c1 0x31b263bc17502da 0x313408b4c6d8c46 0x1ac0838188989b) (w 0x1494223850698f3 0x316263dcc750a3e 0x2d0263ec69d07b6 0x162a63fc69d07b6))) (q (q (w 0x1c5c3fd80f701e6 0x1baa2c5c7db0f1e 0x1bda640c36f0d0e 0x1bea641c6290c4a) (w 0x1a746404c858d8e 0x321e35189589903 0x14ca644c4690c25 0x132437b4c8b8a1a)) (q (w 0x2dfa264c5bf0bc2 0x36c28f4b7f80ce 0x4440640db81ee 0x27ea646c00d002a) (w 0x1a746434c8f8a1a 0x32463af8182990f 0x1bea649c21d03b1 0x24bc62b4c9587de))))))) (q (q (q (q (q (q (w 0x325e2df86fa98af 0x203264cc6c70df1 0x5421f4c9b82e2 0x327e1c48186993b) (w 0xc5618a831b0f21 0x540068011102d 0x86c601431b92c2 0x11ac0ba8548902f)) (q (w 0x214437d49618d5e 0x1d6c3de841a9807 0x2e1e5c381889943 0x328e2d5859710b1) (w 0x1512652c6cb0ddd 0xde2653cc7318aa 0x2d864cb89bd16c2 0x3162654c41f0f72))) (q (q (w 0x32ae35183d9026a 0xbc2656c6c910b1 0x192c37b4caf8a1a 0x32ce23484849963) (w 0x261a55dcabb1549 0x1afc56c4c37986e 0x15fc1de8b10996b 0x2c6e58d841a9623)) (q (w 0x32de2df85b90fad 0x16e62df85b90fb5 0x32e62bc81031895 0x1fb24fac9f50bbd) (w 0x2c4c5e08b2d061a 0x15dc2ef4bc1844e 0x13b627685e29977 0x91c1b44cbd8aea)))) (q (q (q (w 0xe242f04cbf8496 0x1a2430c4cc18312 0x11ac64e4cc38a9a 0x265c1bc4c9d88c6) (w 0x48c21f4cc58f72 0x272628689c8998f 0x114627c8451090d 0xeec31d8b570841)) (q (w 0x3326234854496af 0x332e23185d10a85 0x120a666c0750909 0x2d82667ca5308ba) (w 0xc2414d4b6187ee 0x2d8a668c6190c26 0x2042284b638eb6 0x1214018847c88a3))) (q (q (w 0x335622e847c99a7 0x14c2654c3f71951 0x27bc28f4cd78246 0xdaa66dc5df19b3) (w 0x1a9c40549439286 0x110266fcc4119bb 0x278c37b4ce18a2a 0x10345f249e38bbe)) (q (w 0x4d45aa836a97cb 0x339626a865299c7 0x337c673c61f12b9 0x34401580ce99bf) (w 0x1124083852499d3 0x33b61db86d499d7 0x16c62d984950b61 0x268a2d9c45304ed))))) (q (q (q (q (w 0x2de2677c2070afe 0x13c42f74cf1841a 0x2da67ac5cd19e7 0x2de0fc81f70616) (w 0x212a185c4990b8e 0x72c0514cf78fc2 0x34416d8033097e 0x4ac0ca4cf98196)) (q (w 0x1a741b84cfb810a 0x33f62cd852c86e3 0x2ffa67fc8490329 0x19ac5994bff8d5a) (w 0x14c5f746658cca 0x200c4ca853a8cd7 0x2b5c4254b338bbe 0xf0c4e04ad78d7e))) (q (q (w 0x2ac0fa49c18afe 0x1ad638186b497df 0x29c42a44d018d22 0x1e42204d0382ce) (w 0x341e0ae81929a0b 0x652684c0710442 0x2cca685c18f00a2 0x343e56c8d0d8cce)) (q (w 0x182a2d9c4550b65 0x1f1c2254d1197ea 0x268436e47c78e22 0x344e32186ee9343) (w 0x133432786c71461 0x26f429c86fd0df6 0x9dc1b34d15932a 0x184c155861484ef)))) (q (q (q (w 0x34662fb895e9a2f 0x346e05582fd0191 0x14b2604c30d1811 0x2be459445b38b66) (w 0x2b9c2ef4d1d879a 0x1a942fb8d1695cf 0x348632686f69a3f 0x14aa691c46908f9)) (q (w 0x34745894d258a1a 0x89c57c842a9627 0x349e229852a9a3b 0x2cba694c9950a79) (w 0x14245994b2f87c6 0x34b62b685b71a57 0x155e2a885570a3d 0xd72697c14b0a79))) (q (q (w 0xfdc1bc4d31867a 0x3246648879c9a67 0xec2974d3586ba 0x34e634a8d378a56) (w 0x15e44c6c98d0305 0x2af269dc103040e 0x15dc63a4d3d8106 0x34fe109818298eb)) (q (w 0x1492694cd290f71 0x26c26a0c1030af2 0x1be26a1c5bd07ee 0x212c41c8419164e) (w 0xedc3f088290f76 0x1afc21d8439067a 0x16f46784b2787ee 0x351652d835c99e3)))))) (q (q (q (q (q (w 0x14b26a3c30f03f9 0x2a526a4c13308aa 0x13f42f44a95841a 0x353627285e89a97) (w 0x17246a7c4f10bd1 0x32263558c889aa3 0x114c2984d538bee 0x355e087835c9aab)) (q (w 0x63a469c6a111a5 0x8bc0c74d598446 0x357635585489ab7 0x27ea6afc2e304e9) (w 0xf8437549fb8d56 0x33566698cd49ac3 0x3072457c8af0fe9 0xac0c64c1d8d36))) (q (q (w 0x151a015c12503b2 0x8845504d638d4e 0x20a43cb835c9acb 0x28ce3488a329acf) (w 0x35a63dd89ed1a81 0x35ae29784b70a61 0x294a6b6ccc50835 0x1a5c1b54d6f88d2)) (q (w 0x35ce38386b89ae3 0x2c226bac33d0fc1 0xcf43374d778d4a 0x19be35f843b0872) (w 0xd7a6bcc5990a59 0x17c2a34d7b8e56 0x1a445074d7d8a86 0x1a9c2868d7c9aff)))) (q (q (q (w 0x19be533866e9b03 0x194a490cb271241 0x1864309829709ba 0x134c2898010964f) (w 0x121452985490a8a 0x1526029805d0d4e 0x31d26c1c1710a99 0x24d44a48b0f13b6)) (q (w 0x276e21b86950d22 0x14826c2c61f1281 0x361e21a84390212 0xad26c4c5bd1429) (w 0x1a7c6aa4d8b80ee 0x314e34d8c529aab 0x8445954d8d8a1a 0x36464e9842a9b1f))) (q (q (w 0x6326c9c3c306b9 0x1a1452c4d9580f2 0x365e2e88c6494b3 0x1a1433d846b0a99) (w 0xc040684d9982e2 0x36762e58c649b37 0x341a6c9c33d1b25 0x13dc2f44d0780f2)) (q (w 0x3686229852c9b3f 0x19226d1c5110a5d 0x14446aa4da585d2 0x36a62fb860a9b4f) (w 0x29d26d5c5cd0bd1 0x35142904dad8b8a 0x36c652b835c9b5f 0x25226d9c6850dcd))))) (q (q (q (q (w 0x248638087071242 0x2c926dac09b03ad 0xcf46994b258776 0x25126dcc14b1b6f) (w 0xb9c3244dbb8d72 0x24845c988f89b7b 0x24864a28dbb121e 0x2d9256ac6bf15a9)) (q (w 0x276c5644dbb85ae 0x276e490893d0b7a 0x23e26dfc8230cc5 0x24d434b8c750cde) (w 0x24f44878c290d6e 0x276c49c86a71242 0x276c50789388cdf 0x19be33789490d22))) (q (q (w 0x1862487c51513f5 0x11a43538cd10a92 0x24864f286fc8a93 0x11f2337c66f1289) (w 0x114c692493988a6 0x144c2e7854693b7 0x31d6289854693cb 0x1a243058d5f0c09)) (q (w 0xa441594cd18cee 0x370608e8da69abf 0x58c6e1c0790325 0x25143548b9e9b8b) (w 0x8c40c74dc78cde 0x17dc135860a9b93 0x3736357838a9b97 0x345c44f8c0909b5)))) (q (q (q (w 0x1adc47186750cf2 0x19bc35489410c3e 0x27426e7c9451b8e 0x374e0af8dd1811e) (w 0x371c3378d8511c6 0x14aa471cdcf127a 0xe1a49ec59b0d36 0x19dc4fd4d858522)) (q (w 0x373e3548a9a9b8f 0x37561a386a106d9 0x9d26ebc08f0325 0x6941d24dd985c2) (w 0x37561348dd49bb7 0x11fa6eec3b70835 0x4244d44ddf8102 0x378e4d9837a9bc3))) (q (q (w 0x4400680151021 0x11d4670495592aa 0x338635585450a8e 0xda26f2c3030ca5) (w 0x28726f3c2690692 0x1ab41c14a1d8656 0xec294845c9bd3 0x12bc2a8848e9bd7)) (q (w 0x323e3558c8e9bdb 0x28c2574c6ad15d1 0x268a6f7c3fb07fa 0x9d26f8c5770d7e) (w 0x17dc44f4df3807a 0x30662798c189beb 0x37de2bb86bf13c5 0x329616483d51949))))))))) (q (q (q (q (q (q (q (q (w 0x37e607e81110e41 0x340088015103d 0x37c3d0488d911a 0x163c2898dac8f43) (w 0x13c427b80109b5b 0x52c4d983789bf7 0x37b26fec995132e 0xd7436a80250e42)) (q (w 0xe026f6c35b0dae 0xd726ffc3ed02be 0x1a7c4ed479f8f3e 0x1afc1e18a9893b7) (w 0x38061e086d69533 0x19d4701c5991415 0x316c12e4e058d12 0x1e3438e8777029e))) (q (q (w 0xb4c36e4c5b8f22 0x267c52b83c106b6 0x382626384609c0f 0xfdc705c5bd14fd) (w 0x383e57e88b89c1b 0x22b43c18325054d 0x1f404187a710ae 0x22d43db806506f6)) (q (w 0x57c0ab815d032a 0x8fc12182410446 0x1c8a708cd590282 0x1aa4468823d0d2e) (w 0x22c45608892847b 0x90c0c7823d0432 0x14043f0423d847e 0x16f446286a70a8e)))) (q (q (q (w 0xfdc3d18acd0b6a 0x90411e88b5155e 0x1afc45c82450486 0x22d461388b0847b) (w 0x107c55783b507de 0x9043e187ab0842 0x22c42b48d18486 0x224c468880f1656)) (q (w 0x6440c782010432 0x22445648938b7a 0x215e193832310ae 0x22e407881911126) (w 0x8f446c8d7f118a 0x63a11ec0f11c22 0x8f44648893844a 0x1e0c153423d81e2))) (q (q (w 0xdec04187a7115a 0x57c0ab88b50f6e 0x50411f82430482 0x22e442b805100ca) (w 0x383445c47b79c22 0x21443d48af31c22 0x90c120837b0f56 0x2324112819490af)) (q (w 0x58445a88c510ae 0x8f43db814102be 0x1aa4405423d81e2 0x15fc1de8ad88f6f) (w 0x22b6650818290af 0x332468c75f0311 0x2c32066c0d1038e 0x4dc47241c787de))))) (q (q (q (q (w 0x19dc07748e58d46 0x2b362da853a9583 0x2fea5e1c2951785 0x281c29d4bfb88d2) (w 0x32860368188940f 0x38461218241155d 0x1ba2709c68d06d9 0x23522cfc59f0c8e)) (q (w 0x2c7c29d4e158d72 0x385e1378b64963f 0x355270cc2230859 0x1e9437c4e1b8a1a) (w 0x1f8270fc3f71c3b 0x388612282430a06 0x388e35f85bd0ded 0x15324ddc5771375))) (q (q (w 0x1afc7104e258282 0x36461118d909c43 0xf2e35083cb1bcd 0x2352713cb9311a9) (w 0x14ca714c8c1153a 0x22d2715c69f08a6 0x2e147114e2d9b9e 0x15dc42588050b7a)) (q (w 0x38846b988c91c52 0x38a470888b9170b 0x383e6b98e0e9c23 0x1e8a708ce1111a9) (w 0x38467148e111c42 0xad2710c34d0705 0x2e147144e2f866e 0x20e45ea4b8591aa)))) (q (q (q (w 0x91412186bf1052 0x389c45883b70a06 0x9167148b851172 0x9145c2cb9f1199) (w 0x384445a88d50d52 0x13041748646848b 0x38a6047818a9c23 0x21ca631c57518c5)) (q (w 0x90c5a2835f047a 0x2d1671388b1047e 0x2bf4718ca2b1169 0x2d143cb89971c67) (w 0x22e471388b10482 0x23543488e150e06 0x383a70ac24511b2 0x3c41b18797132e))) (q (q (w 0x1bac29788b5074e 0x279c33d867f0d52 0x8fc12087010b36 0x230434d8e271162) (w 0x22d612288d91c2a 0x383e1228a4111b1 0x90440787ab1c65 0x230434d8e271162)) (q (w 0x236470788b91c2a 0x2ac47184e35848a 0x90471a85e10cc2 0x3854460869b0486) (w 0x84c12288d90b7a 0x22d44648e0f1172 0x2abc2ad87a2848b 0x22c411f82430482)))))) (q (q (q (q (q (w 0x21cc11e8e2d1c4e 0x22e470a88c1048a 0xcb45b6423d9c1e 0x90e26985f0847f) (w 0x132426386671585 0x156e3568bc2848b 0x2fa211ec23d11a9 0x2f645034873869a)) (q (w 0x296c28f48b58a7e 0x8f461488c49563 0x2f0e2bb871896db 0x389c45882411c65) (w 0x18cc1db8aa68483 0x1a4446688d9154f 0x389c45882410d26 0x1cac4228797132e))) (q (q (w 0x1b4c3198b848483 0x236446486bf0aee 0x1a9c35c87030e0e 0x2db4460823d118a) (w 0x90445c872b108a 0x2db45a288c0847b 0x56c487423d847a 0x22c62868c1c8483)) (q (w 0x21fa11ec23d11a9 0x10ec2fa487f91c6 0x1f6621d87d88beb 0x1f123eec43b0fb9) (w 0x13046d2443b8876 0x12de25b8dea8f8b 0x358a45cc6951489 0x361c43f48c18a1a)))) (q (q (q (w 0x23263528d16918b 0x2cba466c6ad17c9 0x1a7c69348d58d42 0x238e3538a0491b3) (w 0x340a487c6a11bcd 0x244634a058d5e 0x28263388a08918f 0x338a588c20d1621)) (q (w 0x1a745674b2f8d46 0x252e103894a959f 0x32e25a2c31f16ad 0x19f430d4b57840e) (w 0x1ec46346178c2e 0x120c01d8cce8c37 0x23c4046886c918f 0x23c403d894696db))) (q (q (w 0x2f661308c7e970b 0x2f962b58575091d 0x1bb465cce1103b1 0x340e3ee882899c7) (w 0x1f1a68bc25b06bd 0x296c1b147c7847a 0x1b242cb8a4a9a4f 0x265c4ca8de29ac7)) (q (w 0x369627e85f09b0f 0x378e28581450a79 0x26ae0c189ab1311 0x32326f3c30319c9) (w 0x51429d4c8d92e6 0x1dc14782b29bd7 0x331e09b8cc69c1f 0x8640d54e158a5e))))) (q (q (q (q (w 0x14720d5c1fd03fe 0x1c843e3848f0ae2 0xd141bd41ff847a 0x12ac28e4e27829a) (w 0x38b64cf89ed0b02 0x8f4388874b0225 0x56c08d818e8227 0x38ce11d81949c63)) (q (w 0xc4271ac5bd12c5 0x19c46c24e378c96 0x90c2f54e398cf2 0x1aee35d89888487) (w 0x52c0a6814f0225 0x38f62d186ee9c77 0x348271fc4070701 0x331420c4d218cce))) (q (q (w 0x54a662c3f7067a 0x54e1bc83770092 0x390602880550a89 0x2c2e5816b19c1) (w 0x11a45da4e438026 0x11546ef4e458d56 0x1b142e086f69bbf 0x1f563ea84609c8f)) (q (w 0x8f42e085c31461 0x21143e184189c93 0x1bc619f86f09c97 0x393627d84f50019) (w 0x393e45b86430dcd 0x394633a86890a65 0x128e2f084a30bbd 0x1a388c23d0e21)))) (q (q (q (w 0x8f438a4007847a 0x141e11e85068e2b 0x1c5a390c23d0e41 0x8f438e4717847a) (w 0x1e4611e87908e3b 0x1e323c9c23d0f25 0x8f43a3478d847a 0x1d2611e87488e8f)) (q (w 0x31ea15ec23d0579 0x8f46354c7b847a 0x30d611e8c3498d7 0xc52518c23d1461) (w 0x8f42c54315847a 0x313611e8c4c8b17 0x34525a5c23d1695 0x8f46f74d15847a))) (q (q (w 0x1e7e11e879e9bdf 0x37e26f6c23d1bd9 0x8f462d4df9847a 0x316e08c8946847b) (w 0x394e03b828f0569 0x395608c8125128d 0x395e38e877d0509 0x28aa72cc71d0f21)) (q (w 0x17dc49b4e399c72 0x397604782b69cb7 0x1cbe03787110e5d 0x397e1af8d1704aa) (w 0x7c12e871d0ef1 0x4245af8e5f054a 0x397e2e186fc854b 0x39862db856b19b5))))))) (q (q (q (q (q (q (w 0x2092731c14b1355 0x25ac00a800d0022 0x399e390848e9ccb 0x151a70ece1d15c9) (w 0x151e28a86af02da 0xaba734c25506bd 0x29f2735c2b5005e 0xb9c0ec4a7d8d0e)) (q (w 0x9245a14e6d85d2 0x1e243fc85869687 0x1fe613886088f13 0xfaa0a8c71502a1) (w 0x44a737c2bf058a 0x16dc3ed411381ae 0xed46ab4e718b76 0x36163568d849aaf))) (q (q (w 0x39ce22a812d0a59 0x1154296802d08fd 0x1a0c34583a49ceb 0xcf40a583789cef) (w 0x39ee3568e5a9cf3 0x24da73ec5bd130d 0x1f4423049378d5a 0x2752740c7db1cff)) (q (w 0x652741c15d00f2 0x612742c19301be 0x1a9c5cf4e878ec2 0x3a2e31d8a309d13) (w 0x652719c12d1c65 0x52c6c34e8d825a 0x3a460a5853e9d1f 0x2e023eac7210fa9)))) (q (q (q (w 0x18745c0c38b08be 0x93c3034e938d5a 0xdec3368d2e9d2b 0x181c6f986049d2f) (w 0x3a66092818a9be7 0x63a74dc14d0a75 0x1745e24e9d823a 0x14740138e3a978b)) (q (w 0x17c02d83a09d3f 0xec070843e80b7 0x84c0a58ca89d43 0x46421f4ca98b7a) (w 0x3a8e116818d024a 0x24de317862d126d 0x166c34d850d1a6d 0x3a9e0af89d09d4b))) (q (q (w 0x28c2754c08d090d 0xecc3c94eab85f6 0xcc0ea4ead8752 0x27e420c403383ae) (w 0x3ac633c83829d5f 0x107a759c5771679 0x5842a24eb58426 0x19c434083689d6f)) (q (w 0x1c1c464896a9d73 0x3aee35c862f0c5a 0x25ac317862d1191 0x1bf24b5c6b90e02) (w 0xfdc6a189b31166 0x1ae275ec5bd0296 0x9f457e4aed95da 0x18b449b86151236))))) (q (q (q (q (w 0x2f5442287ab0c5e 0x202c48383b70d7e 0x25fc75d892f0d4a 0x187c477462d92d6) (w 0x2e7c4b9462d8c5a 0x63a316c6a50c5a 0x27d4210462f8252 0x18dc31a8a3091df)) (q (w 0x18de5c384208c6b 0x22ce4d889b31165 0x241e1fb814b142a 0x2f5248dc25506b5) (w 0x16f4748492f9c96 0xd3c0b48baa926f 0x1a6c522496b8a22 0x25fe5a5818292e7))) (q (q (w 0x27d62638d210a71 0x1c5a522c0db1869 0x2f725d5c78d0502 0x392e2ef85e10ada) (w 0x3a460a281490e41 0x28c436183b10da9 0xeec18f84189d77 0x3b065ee85e09d7f)) (q (w 0x1cce03787330f19 0x3a5a6eec2131bb9 0x3a5e0a58047008a 0x1dea761c4fd0bd9) (w 0x1e42762c2850e92 0x38b2763c3f907e6 0x4cc5d34ec98a06 0x3b2e0418e98974f)))) (q (q (q (w 0x642276c57b09d9 0xa7c1ad4ecd825a 0x1eac395841915ca 0x1c3a9429f8f86) (w 0xff43a3415382a6 0x18ba3a9c3c90f5a 0xd3c5d4462f845e 0x2ea608887168f5b)) (q (w 0x612316c62d12f5 0x1cba4bdc0670292 0x6bc20c4ecf808e 0x3b4638e8ec6835f) (w 0x27f272fcec71cbd 0x3b4e2e18539099a 0x1e3e3c787fb0b11 0x17c276ac30f09b5))) (q (q (w 0x382429c4ed78452 0x123c39b806e9db3 0x31fc01c813a8e6f 0x1b0c36a4c7f98fa) (w 0x3b6e1fb86f88d87 0x2b7a76ec0210f8d 0x14f40c284cb0042 0x3b860cf81f49dbf)) (q (w 0x12a44c485571dbd 0x155e281851f0a42 0x3b7e12a83b506c5 0x1ebe1e482bd0f5d) (w 0x10dc0a481450f8d 0xecc12c83629dc7 0x3b9e20a8a729dcb 0x17d2530c12714c1)))))) (q (q (q (q (q (w 0x3ba623088290fa6 0x10ca361c3ad0d85 0x20a2775c3db0e0a 0xa6430c43918722) (w 0x1af464a83849ddb 0x9241644eef8cf6 0xe141c38401080a 0x189c4144ef18c5a)) (q (w 0xecc1b14ef38c52 0x1b142474ef584a2 0x3bde37e86fb099a 0x1bf277cc4070859) (w 0xfec6424efb8c9e 0xcf4128860e990b 0x29c0314efd84aa 0x1b1c1c686fa9dff))) (q (q (w 0x1fec3e5844a9e03 0x18fa3e5c4a90b12 0x15c43ed463f895e 0x12a43e347fb8b02) (w 0x292781c51f0a42 0x12243e342f985f2 0x3c1e01a8dd89e0b 0x340a784c2dd0855)) (q (w 0x30ea379c3790de6 0x190c13a4c3b829a 0xb2631682c89a07 0x2b6a4e9c62d13a5) (w 0x18b44184adb8c5a 0x1c8e31687229063 0xf52594c62d1651 0x18b45aa43d58c5a)))) (q (q (q (w 0x2b4e3168ad296ab 0x2efa3f6c62d0fd9 0x18b45e34bbf8c5a 0x29563168a54978f) (w 0xf4a60fc62d183d 0x18b459643d38c5a 0x36316800c965b 0x24ea163c62d058d)) (q (w 0x18b4527493b8c5a 0x2be63168af8949f 0x52008c62d0021 0x18b459740158c5a) (w 0x2f063168bc0965f 0x347264ec62d1939 0x18b45894d1d8c5a 0x152631685489627))) (q (q (w 0x37ea50ec62d1439 0x18b46524dfb8c5a 0x39363168e4c994b 0x2d0a6c8c62d1b21) (w 0xd0c1c8462d8c5a 0x21fc06b81508723 0x3c2e0ab88149687 0x3c36111822b110d)) (q (w 0x3c3e117823b1149 0xe02788c00d1055 0x1a844c94f1382de 0x3c5e1fa87909e2b) (w 0xb1a1e3c747078d 0x22c4e842c7997e 0x9a43508d10997f 0x540088f109a23))))) (q (q (q (q (w 0x3c660a0818e9e23 0x3c6e4e98a1d0855 0xada78eca1d0861 0x167a6c8cd9104ca) (w 0x287452783cb0d96 0xf6c775832b105e 0x100450e459f8d3a 0x24fa775c433085a)) (q (w 0x3bac1e78c1f143a 0x23d4084887a927f 0x1b761db86dc9dd7 0xd6a78fc0470a79) (w 0xecc3c84f218cd2 0x8c44514f238752 0x3c9e19d87e09e4b 0x3ca6125824706d9))) (q (q (w 0x3cae48181091111 0x1bbc04c809b0c8d 0x11942404f2d83b2 0x3cc604481949e5f) (w 0x2092524c1631491 0xb22799c119024a 0x75404c8f35833e 0x227279bc3d503b2)) (q (w 0xb2279cc23b0462 0x3cb279dc40d0816 0xdac1b3868704d2 0x2d0a79ec69d07ce) (w 0x13bc2ed4b438222 0x3d0633c8be89e7f 0xa2c7a1c0b100c5 0x39b673686ee9e8b)))) (q (q (q (w 0x12027a3c2df0dd9 0x4c440f4f49896a 0x120a7a5c871023e 0xa47814f4d811e) (w 0xecc12c835a9e9f 0x3d4e20082c89ea3 0x36127aac4491ccd 0x1a2c44f4f57868e)) (q (w 0x131c2474f599b0a 0x178462284a31d22 0x10dc2de817b020e 0x2843438a22898f) (w 0x7641b58f3d04c2 0x288e4c2869d06ce 0x7e279ec2911bd1 0x3d6e0fd805780ae))) (q (q (w 0x3d6a78dc19f1e35 0x7527adcf1b13a6 0x10ac1988f5d9e36 0x12fc19b80a09ebf) (w 0x274c7ae81d10856 0x1c142cf44bf9e36 0x3d761478f128b3f 0xada7b0c0e103f1)) (q (w 0xf2e13483cb143a 0x3864219833113a5 0x3d4e2028f529c33 0xa127b1c2f70509) (w 0x5bc412477f8efe 0x41c3904f6582d2 0x193c37c4f6781ee 0x298e2068a629ed3)))))))) (q (q (q (q (q (q (q (w 0x1ab46fa84db1cb5 0x3cec59c82c89cb7 0x3dae17984189673 0x103479d83d51cd9) (w 0x1a0c33a868b0716 0x136c2068d469cdb 0x14e26a3c89f0c2a 0x9ec1574f6d9dc6)) (q (w 0x102c52a4f6f9cd6 0x29265248e0f1ca6 0x1bf2707c2d104b9 0x2efa729cae51ec6) (w 0x57c4494f638656 0x5bc0b489469127 0x3dce26d86149ee3 0x3dd64548103111d))) (q (q (w 0xfa7bbc4450901 0x1c727bcc6090f8a 0xc3426d4f7b8292 0x3d646c289a70702) (w 0x131c29c4f598522 0x140c57989f31312 0xb5616a83c6898f 0x33621e3c4a90f1d)) (q (w 0x33662818cf10af2 0x160c22380931401 0x3df61328b648127 0x3dfe0ab815d128d) (w 0xf644c28a3f097d 0x28fe2c88858897f 0x3e0627a84fb10b1 0x140c2908b691351)))) (q (q (q (w 0x674560836a96d3 0x3dfa560c34b023e 0x3e0e447822519f6 0x10ac06880ab0fd9) (w 0x1394277886d066e 0x3e0c6e84f8591ae 0x3e1e2e688589f07 0x3dfa3c7c4470f1d)) (q (w 0xc2a7c4c36704ce 0x5e47c1430b834e 0x3e267c48e289f07 0x3e2e2de8d431311) (w 0x27742cf4f8d8296 0x167e49888d712da 0xf6c093822f1445 0xdfc3bf8be49f1f))) (q (q (w 0x1bf4539864d0c9e 0x1dfe108886c86ff 0x3e1421585e1066e 0x1045c2837f07de) (w 0x87425f811f128e 0x22a44c288d7053a 0x213c7c7888f0af2 0x265457987ab1006)) (q (w 0x22a42de89890fea 0xdfe1ed85690af2 0x3e227c2c0d110d9 0x2ef459980f10402) (w 0x3e261ed85bd0a06 0x3c47ba8201097d 0x235c2818bbd1666 0x24c41bf8f890b7a))))) (q (q (q (q (w 0x155a1bfc9810b3e 0x1ea44f6875f15e6 0x1cc630459f8f46 0x3e2632182c898c3) (w 0x30827c7cb650591 0x11b44634c21864e 0x243c5f98f8e9f23 0xacc15b82fd07a6)) (q (w 0x3e3e134808f121f 0x206a7c9c2330855 0x1dc40a4f9582ae 0x55c4064f978106) (w 0x49c5aa83669f33 0x134422e84869f37 0x243a7cecccf0922 0xaca487c26914d2))) (q (q (w 0x1e8c1bc4f9f84fa 0x3a1e74387f49f43 0x22b206ec19901b9 0x1940c24fa3840a) (w 0x3e9e5b189a89f4b 0x28be4de8a2f06f1 0x12027d4cdfb0bd1 0x3794672849108ba)) (q (w 0x29ec23686170606 0xb2253dc07b0526 0xdac1b3834904c2 0xccc6304fab96aa) (w 0x3eb60ce81fa98c3 0x3ebe303844f1b79 0x20aa745c6391d15 0x93c7cf4fb182ae)))) (q (q (q (w 0x16442d080149f3f 0x3ed617b86f89f67 0xac27dbc1a110b1 0x1064107831316da) (w 0x61a7dcc29d0836 0xc6420f4b6396c6 0x3ef60a589229f77 0x28fa7dfc11b128d)) (q (w 0x80c3cd4a3f8b42 0x3f0e12d8a5c9f83 0x14f42e180471d01 0x1d643f781851312) (w 0xfe47b54fc58a06 0x117c4e283789ed7 0x3e927e3c33d07ee 0x5747854fa58ebe))) (q (q (w 0x227c4668f729e17 0x185a7e5c2911f93 0x19646764fcd8c96 0x52c2cf8e788cb3) (w 0x3f4602f88149f9f 0x21627e9c19d128d 0x299c2ab4fd589ee 0x1e5c3ce89950ebe)) (q (w 0x2b4a7ebc9910aaf 0x1d640c24fd98d12 0x3f5e0a58fd69fb7 0x7040d08fa9128d) (w 0x3860708225024a 0x3ea6338867d0c15 0x26227cac15d1f29 0x15dc2de8aa515d6)))))) (q (q (q (q (q (w 0x3f760878cd895d7 0xcf45808a5b1aad 0x3f8610c8eca9fbf 0x3d7e7af81e303a9) (w 0x3d6e19884251eb5 0x155c1bd8f9f1449 0xcf408489450b3e 0x3f8e3268a309f3f)) (q (w 0xcc42128f1b03ad 0x16042b88a309fcb 0x388c32b8b4c9fcf 0x176c2bb85030d7e) (w 0x1f8c4f689bd100a 0x16f42bb85030a3e 0x84427785e29fd3 0x15e41038b069fd7))) (q (q (w 0x108c7104b079602 0x26fc6c44e21943a 0x3b642ed49bf954a 0x18de19386369db3) (w 0x396c7f6c40d0715 0x27bc2ed4fef8522 0x295c6ab49ef8a3e 0x3fce0d081d29fe3)) (q (w 0x2ef27ebc1091fad 0x2ca27fac14b0b7a 0x35cc4b34f639ec6 0x3fe622f8fcc9fef) (w 0x251a7f8cff10f45 0x38a476581191492 0x205a524c15f0432 0x1394277886d066e)))) (q (q (q (w 0x4947af85690bb6 0x8bc46b8f7f02ae 0x3c0c01485209ebf 0x3fee52b89ed06be) (w 0x8bc7148ecb18b5 0x165c0508fe49ffb 0x286c26f85d3092a 0xcdc2118f5b1e36)) (q (w 0x3b2c1f08d910662 0x235c29b8ffd045e 0x854193841e89bf 0x6643b187749b23) (w 0xecc1d4825d0ad6 0x147c001814d0e36 0x27b47fd835d06be 0x140c7ef833d14ae))) (q (q (w 0x97605680d08333 0x355c290878f0a3d 0x2da38dca5713da 0x89446b80e11d46) (w 0x36bc2238f54816f 0x119405b88a9076a 0x5047148f91118e 0x2bf41bc8c3b0092)) (q (w 0x146c2fc871b0f46 0x23c19e89450a06 0x16d44b6822507ee 0x1f2a05bc5c10b86) (w 0xd7c290851f0052 0x1e8c52b89ed1aae 0x38619e850306f2 0x26223b1c4491f85))))) (q (q (q (q (w 0x27dc6c8478f915e 0x201476c47cb842a 0x22be3f189ed132a 0x394a3e5c4ef0f95) (w 0x1eac38a877b137a 0x29743f587e304b6 0x53c1fb85030a42 0x147a4fbcf8b029a)) (q (w 0x398476048af915e 0x140c1d984150f26 0x1c142de896c94bb 0x37438a4e539262) (w 0x345c03787310eca 0x36bc3f583a90e56 0x112439b40dd8a42 0x81410780dd088e))) (q (q (w 0x1c6c3ac8183030a 0x3c7c0c240dd8212 0x1cc60a487590fde 0x1cde29083c70a3d) (w 0x397a765c6ad1fdd 0xf1c2c4864d0ffa 0x192c73d891c878f 0x16263628e471426)) (q (w 0x1945b682110301 0x388671082b48ffb 0x397e08482131355 0x84443683370e25) (w 0x139c56f4e7b8402 0x3b660c085e10042 0x289478082d10ea5 0x39ec48e8fd71362)))) (q (q (q (w 0x200c42785211db2 0x2bcc3b0872b13da 0x15ac3fa87ef132a 0xf845de89890aea) (w 0x25143678e5f1262 0x140c58388a90212 0x5240a28edc8ea7 0xfdc38d8fa09cbf)) (q (w 0xcf428185c30b82 0x33d42c788588e37 0x338a73dcbcd0bd6 0x2f344b64ed987aa) (w 0x33d42e388589dbb 0x3f7410c88a89e37 0xfc61f88f169e3f 0x38a47f0861b18b5))) (q (q (w 0xf3c4e98f1c98b7 0x3c5e1118e1907be 0x3862e083f701c1 0x25b444782251cf5) (w 0x39ec76e8f1a9cf7 0x39ee4b6888f044a 0x345278dcf1f1c51 0x29be53785db09d6)) (q (w 0x3b1c3c98317082d 0x295c3e08ee50de2 0xed408487590ebe 0x1a47484417840a) (w 0x1f5c20b81830312 0x4242818093091e 0x17042e18205076a 0x24e7ee88a880d3))))))) (q (q (q (q (q (q (w 0xd8a20bc7c90895 0x295c4f68a791e9e 0x3c7621087bb0f93 0x10543fa872b1321) (w 0x42473189890f1e 0x159a78fc14b067a 0xf840d086eb0cee 0xefc4c84f4f8d92)) (q (w 0x12a42658a571bde 0x2dd44ce879b0eb2 0x22a41018de116d2 0x13c442c854f1e9e) (w 0x3b0c2f6886d09ee 0x52c08489450a06 0x17b64b6822b0b6a 0x264419b83ef1615))) (q (q (w 0x1eac395886d1cf2 0x147c45487eb0406 0x17b42b485a30f36 0x25b408485030456) (w 0xb443d745ed8296 0x1772585c38d0f5f 0x15e44f6880509de 0x87443688a91602)) (q (w 0x24fc1008503044e 0x3825b4c5bd11ae 0x85459540e18e36 0x2dae5b587a28e37) (w 0x1f726f0c3f914b9 0x2f944574f4f8e42 0x1d8c38a87210f9e 0x5340a785bd0a06)))) (q (q (q (w 0xf5437547cf9f16 0x16f42818b06915f 0x3bf61298efc9eab 0x10b47adc2ff149d) (w 0x1eac1c88efc9f23 0x147a1c8c7eb0fc6 0x299c5804fa19406 0x94c7a783909f87)) (q (w 0x1fac395835d06be 0x117c5bd4391867a 0x3d3e30a861304fa 0x194426e84e10741) (w 0xc3c5428b949faf 0xc3e3298309061a 0x2c027efc82f13a5 0xc3a501c10f1406))) (q (q (w 0x84459d430f9fae 0x1b2c6248a4e9677 0x10bc57c832f066a 0x31261088ca0949f) (w 0x3f861088b2b0712 0x28927f2c9d3085d 0x1e8c2cf8a5704aa 0x3fbe084814b1cf2)) (q (w 0x28943b082a10309 0x26242ab8b1f0fea 0x424281814b067a 0x3a1e74389889ffb) (w 0x1e4c0c286f30ead 0xdec51282510542 0x167c2ab83fb07fa 0x140c0a5833d1fde))))) (q (q (q (q (w 0xd8a379cffd0212 0xf3c57c4ffd874e 0x101c113893b0862 0x19c273858a9fff) (w 0x2ccc2f08c63188a 0x1d840838503030e 0x26244ca88030fea 0x3bf41af4c458b7a)) (q (w 0x400e5f482c8a003 0x401632984dd1671 0x2894803c6030a41 0x1fd43f7872b13da) (w 0x424281814b1312 0x402e16f8274a013 0x265410b88031e7d 0x1c5458789f10ee6))) (q (q (w 0x16f443f85030faa 0x4445588d16842f 0x3f414082168ee7 0x53c0a6821693e3) (w 0x2c7c4f88bbc842f 0x85e10b833d0a06 0x16ac3b98859098a 0x280c45485690b2e)) (q (w 0x2e3c2818255067a 0x21fc5f282168ee7 0x85e43f81111bf2 0x6ac058c0b10591) (w 0x174c04f809d0926 0x67c0ce81a110b2 0x27e46b81d503b2 0x2ef4025814d0721)))) (q (q (q (w 0x43c58085791766 0xd437181d88357 0x27a4f8c60b0c0a 0x14dc0788217098a) (w 0x140c0d5409f911e 0x53c1408b1e8357 0xb743b986ec9563 0x2a1c46b85bd13a6)) (q (w 0xf84447822f085a 0x95419e8a031152 0x3be23b9cb8f0a06 0x3e445434a038446) (w 0x36ec7a94a8787c2 0x10b47ef84329b77 0x37e611183db11ae 0x36ee2168dbb0865))) (q (q (w 0x307c7a98bf70ab5 0x2fde2fb8dbb07be 0xd3c4a380851d31 0x1ab41c083850532) (w 0x115c09289f09b77 0x201453749f18d32 0x14743f189ed137a 0x3dfc6ca4a6f8a06)) (q (w 0x49c51c826d128e 0x1e414b8f429d33 0x251c1648f7f08da 0x28e474c89f10692) (w 0x17dc1ed88d71e2a 0x3be646b89d29d33 0x85c40184e70bb5 0x2ac44c48bbd132a)))))) (q (q (q (q (q (w 0x3c5628185bd067a 0x14740888f05042d 0xcf455889ed1ff6 0x6ac78a814d0a06) (w 0x3a0210bc87f0b7a 0x13ac4fa865b1c8e 0x212c561865b8bb6 0x21fc10b87ef100a)) (q (w 0x140c2de833d1562 0x175404f42178c3e 0x140c2de833d1562 0xa8c6bd409f9152) (w 0x140c4c48b1f0fea 0x340c30542a3867a 0x3c5c47849f58c0a 0x235c44787731a07))) (q (q (w 0x24fc48e4773971e 0x235c30f877311e2 0x1dce5c7888f0446 0x85c4548569150d) (w 0x247434c887f0356 0x88c3b9897517ee 0x2e3c46b888f0b7a 0x2e3c46b888f1a06)) (q (w 0x50435d8f5e8ee7 0x201432d46bb98b6 0x12c32dc995137a 0x2ecc5de87e313da) (w 0x16f4281810f1602 0x17e411186ba950f 0x16f430f88f106a6 0x2ece54388a907c2)))) (q (q (q (w 0x15e445483e10d75 0x23c42de82231766 0x1aee1a985f90c3e 0xa8c49183ef013d) (w 0x27e10b85690b7a 0x148210bc69913e9 0x11140c780f10722 0x3dfc04f814d042e)) (q (w 0x2ac445483e113e2 0x88c1a988f10356 0x25d42fb85030b7a 0x21fc44787730d76) (w 0x27e5c7891d067a 0x175426f89f11efd 0x15e454341ab811e 0x88c0d5809e89bf))) (q (q (w 0x223c35d89750bee 0x1dcc26f88a907c2 0x1f8a04fcb8f10fe 0x14842ba856b1a2a) (w 0x63c16580f114de 0x85c1f78f53088a 0x27c44a8f591b76 0x137c45483e113e2)) (q (w 0x88c35d89750bee 0x21fc28185bd0ee6 0x2e3c1a988d7111e 0x25b43828e7a813f) (w 0x223a04fcb8f013e 0x2a8443641ab9bf2 0x2ef410580f109bf 0x1aee4b685031666))))) (q (q (q (q (w 0xd2c3b9c079128d 0xd9c1b5818b04e6 0x1f8c4f6865a93eb 0x27d40788b170a3e) (w 0x25b428186bb029e 0x115c139860a8cb7 0x1aec7bf865a8d77 0x303a32dcc410bee)) (q (w 0x22a432d891d112a 0x1c141ed8ef91d32 0x31042fb86bb1c2e 0x11b402e86188cb7) (w 0x28e434089f5128e 0x15e44548993024e 0x1c144b683db0cb6 0x196e62085f70d76))) (q (q (w 0x46c44aca7b128d 0xdfc48e49938256 0x38a463e814113eb 0x196c4788f8f1326) (w 0x146c0d58e530446 0x28d446b887f0d9e 0x2e3c447809f1212 0x3d4c1a78de8813f)) (q (w 0x29a450e82b48357 0x264e22b8dca8cb7 0x27a534c8050bb5 0x304a04fcb8f12f2) (w 0x2e2a537c22302be 0x3f84619819f0d96 0xc0c2ad4a7b8b7a 0x22a47aa89dc950f)))) (q (q (q (w 0x3dcc30c4b8b843a 0x1fac3b08c489767 0x27741138b0110da 0x424281821d1152) (w 0x3fbc203891c97ef 0x25e45fb842d07de 0x316e5c7809f128a 0x17b64bc85bd0bd9)) (q (w 0x402474380651f3d 0x25e4084814b0bda 0x2da44ee893e8bdb 0x2e3c46b85ed123a) (w 0x2e3c62d88f1013e 0x2da62de8922927f 0x80473185bd13b9 0x3dd410e837098b7))) (q (q (w 0x303a1b8c8d701e2 0x1e6c48e8141080e 0x2b3c1008c5b0ad2 0x27c5c78503058e) (w 0x31fc06f8830858f 0x87462d891d18fa 0x5e45c7851b085a 0x17dc70b89d3013e)) (q (w 0xdc45c788d7058e 0x242451a809f02f2 0xb1e14e8b8f127e 0x27c367814b06fd) (w 0xdc65c7894512f2 0xa445ec8f531bd1 0xdc448e437f868e 0x23c45c788d706fe)))))))))) (q (q (q (q (q (q (w 0x2e3c49f8909058e 0x247419d88cc858f 0x1d6452b899106ba 0x30cc03682030312) (w 0xe9c5fb89d30862 0x235c60f83cf07be 0x24241f088a91662 0x27c5c782c707b6)) (q (w 0x24740d58b8486e3 0x28742f6865b1cd6 0x24241b888f10c5a 0xb1c1ef83cf07b6) (w 0x6ae5c788d7013e 0x1ab41c582952005 0x21642798816858f 0x7640d0819d0136))) (q (q (w 0x29ec215437183aa 0x52c15143df880e 0x2e2c45483df123a 0x140c4848109160e) (w 0x1c144b68e53013e 0x347443642a3971e 0x248c62283ef0422 0xdac48e83490296)) (q (w 0x25e436780f118fa 0xf7e34e88d7128a 0xfbc48e814b16d1 0x235c6198d1d0e26) (w 0x4ea218c86d044e 0x250c1b5819f034a 0x1b2c2018349074a 0x5e428d8fe10862)))) (q (q (q (w 0x394c15183df0d3a 0x2e3c04f870512da 0x3d6448e42a38356 0x38821efc1410296) (w 0x247435682910ffa 0x235c08487532012 0x1d844bc870512da 0x23c41ef853b0fea)) (q (w 0xdfc4fa44318a06 0x23c41ef84311212 0x235c4a28979013e 0xdfe3678b8f1ca6) (w 0xf6c4548f551211 0x25b41bf82a307c2 0x2e3c04f81ab0e0a 0x6ae3438eee813f))) (q (q (w 0x2642151c6991b51 0x1dd41bfca251c1e 0x10c6301836287bf 0x1fd43f7872b14f2) (w 0x18b62278ae28bdb 0x27e5c7809f1261 0xb1a389cef71585 0x26f438942c79e76)) (q (w 0xd7c3908797132a 0x53419e85030ec6 0x1c4e2de83f71246 0x6743a9c0850ee5) (w 0xb223b1c1d50316 0x84c66d477390e6 0x285c53947fd8212 0x1b242cb86ee90e7))))) (q (q (q (q (w 0x27d610c8c22927f 0x185a53dc27d1ff1 0x117c557864b04fa 0x26f45618a730dfa) (w 0x1fac3f187ab132a 0x3762557c3f70b7a 0xd8a567c1d90056 0x147c3f5872b1d2a)) (q (w 0x2c1e30f896695c7 0x26f42de8ee719b5 0x2cc6281851f0fc6 0x1fac39583631f42) (w 0x32a5b4c5030a3e 0x31e47814b8b89e6 0x2144425876113da 0x2fde30f88a697b3))) (q (q (w 0x178260fcf3b1061 0x57c0c94c2389d2 0x31f63958ee498b7 0x31fe13f871d1e45) (w 0x3b1a681c64f1fc5 0x178450c880f18fa 0x1c745f28bdd0c9a 0x140c73087fd1d22)) (q (w 0x84c4d581450292 0x10841f98de098fb 0x27b43e188051d6a 0x31f422485210fd6) (w 0x1c4a63ec2130a06 0x1eea389c4890c06 0x3c74210843514f2 0x36ee3658f889af7)))) (q (q (q (w 0x2adc0a481451af5 0x3cec3b94d7b8a06 0x1b9a3b9c6ef0c86 0x23126e5c6410b56) (w 0x23162818437158a 0x542562c64b1a3d 0x12c3d58ef31dfa 0x2cc43f587e304a6)) (q (w 0x147c5b48b17177a 0xe9c1d486eb0ad2 0x231404f85bd0a06 0x212c20c8a130d7a) (w 0x53c0a68ffb0f76 0x140c19e83f71f16 0x2c5e462809f0b7a 0xc8c20f8c791da1))) (q (q (w 0x3a1a598c7610f86 0x3a026ecc14900ce 0x203c56185e109ce 0x2f646418b310fea) (w 0x35ec2ba81450766 0x1ff46ec8e611356 0x23142de85030426 0x18fc6df4b318646)) (q (w 0x336c40e8bdd1012 0x1d1c3c98a5d1cc2 0x1b3c28183f9082a 0xea41d988c50b7a) (w 0xc3c68f463f813e 0x62472f8520861f 0x26ac28187570fc6 0x29cc1d98b148e8f)))))) (q (q (q (q (q (w 0x18fa40ec9bd1a2a 0x23141d984131fc6 0x104e04f83f907e6 0x201431fc7931d81) (w 0x104c6bd87c9063e 0x1d1c40e83f307f2 0x26ac2ba8149028a 0x140c10987fd1cc2)) (q (w 0x104e46285bd013e 0xa9a3a3c067030d 0x1df476382d1050e 0x107c210871d07f2) (w 0x1f043c2814902fa 0x32a407b8107188a 0xc8c3678213098e 0x22da143c5bd013e))) (q (q (w 0x36ec376477d896a 0x1b9a3c2c3d50dd6 0xa547f646e78efa 0xfdc7578d568efb) (w 0x3d1c5b247c9867a 0xd3458647fd8c86 0x85a40ecf3b0592 0xc6479148c5888a)) (q (w 0x2f662d1878494bb 0x130a622c3f71f79 0x113c2d584f90136 0x13cc7bb44c38c82) (w 0x1ff460f4d1588ca 0x194480247fd8bee 0x1194127861316ca 0x1ff42b48ca316d2)))) (q (q (q (w 0x1c3c46b821902be 0x3f7445484110baa 0x247435685f7013e 0x2cc434c888f162e) (w 0x1c3c191861f12ea 0x2c5e04f84110baa 0x23c2598c2051525 0x30225b4cb8f0c3e)) (q (w 0x2f64375855b0d0e 0x2f6635685a30d32 0x75c6abc19d0279 0x2d9413882e103b2) (w 0x93c19d8b5e84e3 0x1dcc305855b1812 0x3dc436f855708ae 0x9c460f8df30282))) (q (q (w 0x1bcc48e86ad17b2 0x25144bc851b111e 0x25d42fb869911ae 0x87c2d183a716d2) (w 0x2c5c4b683b51152 0x2e3c48488f1013e 0x33946d586528aaf 0x1ab43098619052a)) (q (w 0x11e472a818c8dbf 0x53c1c84bd988da 0x24741fb8c3b1b6e 0x1fac3d58bd90dbe) (w 0x3dfc10b84450a42 0x155c0bc8e7b13e2 0xed445485a3043e 0x25144bc8503074e))))) (w 0x23c404f8b1712da 0x2da44ba85f71212 0x391971e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(21,66497856775238581711192197),(25,8117414157133615939717),(43,8191210140627507470471),(45,67102725657544451289251975),(52,144296507004969032677219520349741487693841),(63,792726454156796037),(73,74959156637155004527419445),(79,139094060081216),(88,837764099563708551),(91,185591070718948841959809772778695475919545594838163476),(102,62870636581021727692275848),(109,12544200348019135275027),(110,6227534775198857137729927735419997613177699168662767041429510),(112,1382790497985136106442319331859669843305480212),(137,163423802254450953630540414980),(168,19949268380100378662846468),(169,51509329287318229683920247373133037572),(204,4649841502959057529392961616838444913766072326),(209,9224371956933029240979),(213,1720513058646966366),(215,96716463925149483609071637),(227,1121496924475826239),(255,3791296842547965798877896812522907600360095748),(267,76473007717332334281031812),(286,28317776298909169624835092882556359134184931999748),(287,7674633757517434462344),(288,14429659283),(289,1153045214430617760),(290,945892588104166460805685567520),(302,7674777876553801015432),(303,10773348927599370608644),(310,99517413433477),(312,344403809059738396364365283421196832186520),(314,810742502202318980),(315,68915708509051679579209860),(316,1026919682362613892),(317,1026919682631049348),(322,1324083581899038726),(323,5131712102331862359842771100180501),(333,819750800968704134),(335,1072075721353374567144484126761),(337,139103590449316),(338,3434430467545675139617442544597636995849723910),(341,136902553690209),(350,1806001728584532012),(355,619026845908522091301014053014),(356,102266259734690),(362,269902967459890680502558244892),(375,1720545485649223727),(376,14899929298),(377,210014908588079),(380,1216014784571498502),(384,68009752131199995640807559),(387,999899734335553686),(389,68010157747885589478375558),(391,5050887035555000609402745592660065),(394,14905446628855839596585),(397,981902380337037398),(428,1866130252360779871084523250941964),(435,103366241058964),(440,614084757342395914175250595985),(447,6247705145133938837241673724141572),(448,104465886920854),(452,2892057),(456,76471199675144402597552148),(458,155039394127890),(461,9298023808193998979227),(464,67102467358087024095707278),(483,34894734381773292267662026738197350907118994423836),(485,8449478080004202184840),(489,1139514621721690274),(490,1139514621251829917),(495,7870337527507329603326250598998020),(502,113260906021007),(504,14905446628856175190060),(521,5131712103238925668452862592753684),(523,1787984032748314628),(536,11363649250904626339860),(541,26374602851),(542,887298196832829572),(543,896305396087570564),(544,950348591616016516),(545,124804368744580),(549,1459221259950268420),(552,13758505093),(558,1026937276964839556),(560,179225630400518),(583,15053020595190753755202),(585,923326993851793540),(587,932334193106534532),(589,986377388634980484),(590,119860593524899),(593,1585320401457225760),(597,14020088513049064480837),(603,125359158239381),(605,108313439240333),(607,58337349278957948743426196),(609,1139536613564719249),(611,1062184593820167800035664404501),(612,14094897806459651350560),(621,16040648878),(623,9150305720623023947792),(630,12987070831176427241489),(643,262468981064678267941168398340),(652,981902380739747986),(662,120960574849172),(666,1130537661654278292),(674,122060220711062),(675,122060220588179),(676,1121520566459089064),(677,123709488226454),(685,130857253134511),(686,124826092304153396034289690),(689,1008928926440472731),(708,945861151864216582810917068865),(709,168797668150216573936684183442075429158916),(719,6308091860250353609142682482032660),(728,1135030266232471708),(729,8117526753722108256404),(732,14610298741271156064322),(758,12654921344860387975188),(762,27112800355),(768,563003285574426694),(772,129757741613220),(775,3456759802112509794809503356636015011421011972),(779,15973531814),(781,125356406546567),(789,1135037411916849288),(790,1139544861513105613),(791,959372834039341206),(794,269902968825080357342314709038),(795,19647258322155502548688904),(798,309521885785468468857410125844),(799,58488181990143066183668368909057490976),(803,130307430383788),(804,138554371571884),(809,16040706222),(812,114852565098908380782043185),(813,869296994006646920),(815,12987007780782785044512),(818,309517654471344368206515503124),(821,135255097942151),(823,1491011),(858,1139547611433173185),(860,2097401),(861,1099004218327867525),(865,1711436585125814331),(876,1711436585126035516),(878,14020088505352482988085),(879,8338941752192443801760),(883,77380587633871626778149073),(886,1153060608667254972),(888,11363577188362718978073),(889,2150183032292206961371919168118809),(904,1751936540138848260),(905,9683574666993773073546776047430047786032471113734),(906,1769950938648330244),(907,1787965337157812228),(908,4612100396326377136148),(909,1585320401457127441),(910,1823994134176776196),(911,3318039),(912,1842008532686258180),(913,74357940741665912989597844),(914,15385147558008749203476),(915,1108007568553975958),(916,29319845718413225780183072),(917,3547445),(918,1860016886029533206),(919,19948751844240868136501252),(920,15348082927575582801927),(921,2150079032935904588249800676261892),(922,3318025),(923,462804624196584106184806590227570263031828),(926,3350797),(929,3481873),(930,3547409),(931,10330361346455935041543),(932,1769972931565568044),(934,3252501),(936,2629943),(937,136349710696585),(938,3514653),(941,3449113),(943,3514649),(944,3547417),(945,614084757342323854931676807316),(946,3219739),(951,16980549716),(952,3547421),(953,42041906573282835690041566544352526493),(955,3252517),(958,1107986125593895062),(959,1116971878934913049),(961,3481897),(962,633901773675247879286538125469),(963,3547433),(964,2150173130585465956269840052797468),(965,14499618272979467206722),(966,1783483730447679532),(967,28412966877252667945926678),(968,1819512527466643500),(969,1842030525603495980),(972,1873533183275270176),(973,27808430166941764950343700),(975,51177427936563469212387987540404125700),(976,999887088206897294),(978,3137847),(981,3547447),(982,7748456756011550802067),(983,307041168638452088749129244700),(987,16711606453),(993,3547457),(994,16913375373),(995,30225949706249592599789572),(996,25692072013786669973372957),(997,436900845264027665),(998,3318085),(999,144296507045533851884965587565603461701652),(1000,3252551),(1001,3318087),(1002,2878011867357325082628),(1003,14942340130748496445506),(1004,26643038307),(1005,14610298737421724516418),(1006,27381235811),(1007,3252585),(1008,1878068121400131634),(1010,2793793),(1011,19647332235247982129479712),(1012,11400650838089163833364),(1014,869298644079460514),(1016,4612122915425703477313),(1017,86321931665556),(1019,1945622115810689074),(1020,1062975419295572101),(1021,119688268305299409180672066),(1022,77380587539282837443461270),(1024,756685010740740136),(1027,1107989974220185750),(1029,16712122549),(1030,1026900988382969956),(1032,954843394345042004),(1033,864771401797632064),(1034,1134987379439861884),(1035,9150521906049991196817),(1037,819735405523927094),(1038,9187302803108221173913),(1039,684627416702812184),(1041,3481969),(1042,1008886589873487968),(1044,1860053722890649650),(1045,810728206269186100),(1046,657604719426961424),(1047,1153060604975915181),(1048,104465886970006),(1049,1711436586065633372),(1050,9335065928322052685958),(1051,1134992872366907445),(1053,1711436586065240109),(1054,125908377272456),(1059,11843233067774922489876),(1060,73752887527039391577047177),(1067,37783433305411992103944221),(1068,136354073264332),(1073,11843372695856515293204),(1081,176477924999219),(1087,548888),(1088,37782068102212808392048669),(1094,981897982155882520),(1097,123707340300436),(1098,9150611997834553213060),(1103,124258102993065),(1105,92919471218836),(1110,19647332235236435579551764),(1111,633901773896676362165463302301),(1112,1139534415213011092),(1113,14130629346659406372886),(1114,945889562248423569864027463702),(1115,77380587633871626778149068),(1116,1121517267924459668),(1118,633901773675283912484691009733),(1119,9445872501804441968788),(1120,1121518367436087446),(1122,76473007717323537382408261),(1123,1026937276561793160),(1124,136905171419233),(1126,12282380463),(1128,1932061834005872648),(1129,1031423831812767891),(1130,1031424932129906845),(1132,125908847075538),(1137,1121520016703504534),(1138,959366238378991749),(1143,29319919527907518755242016),(1149,9002835366219214913669),(1155,4612109404625479065625),(1159,1139536611954204808),(1160,810733703222796349),(1165,11363649245956354228265),(1168,4058720597062372016160),(1169,3468379745758382317590),(1175,37783433323410447493726256),(1179,12618009843414642122777),(1180,125908377272518),(1181,77378373745326065200660625),(1182,1139534415078768836),(1183,9335151509363181977757),(1185,1098981675319574661),(1187,136349240836228),(1189,3579051200253008257049),(1194,981901280825409620),(1199,1121526064957112516),(1200,118211594346631),(1205,117110270566547),(1209,1139531666433941652),(1213,10330568516986596392967),(1215,983009018435182895615164186628),(1217,626473226892776360596723966005),(1218,846776247090651269),(1219,210015110283326),(1220,1540282755446382614),(1221,210013029818430),(1222,27808430103891370167156756),(1223,11806208974137992675345),(1224,11363577188362450542617),(1225,134155787903109),(1226,3383639),(1227,3383607),(1228,18740379517029239962648584),(1229,18740379584583234373206036),(1230,25691961310803128658108438),(1231,3416445),(1232,37782916796576829731733536),(1233,37783433354953239219109920),(1234,37783433323428041827393568),(1235,15973376166),(1236,10330568524683647590420),(1237,28412966877236173258014740),(1238,1265563178176757782),(1239,1589822349669490710),(1240,1544786353395785750),(1241,1540282755446104086),(1242,9445872506202152935572),(1243,1396149973036736534),(1244,864796143829500051),(1245,12544348973408069525524),(1246,3383679),(1247,37782510945686460199043127),(1248,4612122919272450531357),(1249,6936791011218812985484),(1250,1400667318371532822),(1251,1098995421160833157),(1252,118211795656837),(1253,11363464594523139842073),(1254,16443154556),(1255,1157562001754161216),(1256,123705327009928),(1257,106115691282594),(1258,106113140965512),(1259,17181942009),(1260,16980582625),(1261,125908847091925),(1262,136350247157824),(1263,2531613),(1264,125357210992681),(1265,4501501003276764282912),(1266,135254628819094),(1267,140754200477909),(1268,3449141),(1269,689133215487361088),(1270,3416405),(1271,29319919527918515348176916),(1272,5213205735017699649397080919842949),(1273,3514721),(1274,100615851286676),(1275,1126319677704355523350017616774119525661868052),(1276,2629941),(1277,14430126230),(1278,210015110414430),(1279,3449173),(1280,1866192158128120523177374324523020),(1281,1153027620096893081),(1282,968382783818088601),(1283,14094852763866106617878),(1284,9445872512250003554485),(1285,1098999269653364941),(1286,210015110414398),(1287,16712106199),(1288,122060220317831),(1289,1720442134173589559),(1290,1720443783441031223),(1291,3137857),(1292,4058707070319363227680),(1293,7010469897823791005838),(1294,869296994543542434),(1295,120960574922900),(1296,1441187618577842208),(1297,626464157735272239870382416020),(1298,11363577185613537116185),(1299,210014103650355),(1300,136905640345652),(1301,16712106167),(1302,136901479596084),(1303,15238406781245875216406),(1304,262470492037476332793191841836),(1305,140754468937943),(1306,16980549684),(1307,140754200461495),(1308,1098981675319402643),(1309,1098995419684708499),(1310,968383332164452484),(1311,1117016417478754461),(1312,16980582593),(1313,9445872513898734166197),(1314,56494056015493839418056447216622551044),(1315,19647332212727234408218646),(1316,1116993324244508825),(1317,9445872513898734067869),(1318,1540340480276619346),(1319,42540427918930686869821692343330537617),(1320,1139527817807241364),(1321,13758939272),(1322,105015844151461),(1323,3416373),(1324,1153060607593439420),(1325,2793781),(1326,14905446628856040955953),(1327,135254360342663),(1328,1139511323186667673),(1329,100617059377302),(1330,1391648023012311072),(1331,3514709),(1332,1873550777609060432),(1333,1153060607593250925),(1334,8301741982433502462088),(1335,1153027619761283225),(1336,116010759012502),(1337,210013029646387),(1338,9335052421375286984858),(1339,7010483406423381401742),(1340,15384967400829514850324),(1341,7449665575),(1342,1153060608667254963),(1343,14094852755069543628822),(1344,968374537145335958),(1345,118208439959606),(1346,67707742001203571661652110),(1347,125906363752623),(1348,2398346975799809458208),(1349,3121461),(1350,37783433305389451108917273),(1351,4612122897831369613337),(1352,1391681012522254396),(1353,30527775292244086355132436),(1354,11806353092076122857501),(1355,2398346975800010735636),(1356,1711436584387518493),(1357,16712122581),(1358,2040021),(1359,117111746961556),(1360,720660063086346385),(1361,169882935853116),(1362,208915598639164),(1363,1711436584656052277),(1364,4612235516961863745596),(1365,3121463),(1366,636377653827673173427274530994),(1367,12581116355268028407863),(1368,28412966863738020437499911),(1369,1013430876867526816),(1370,1715922041267961924),(1371,19647258394216945212899348),(1372,3121473),(1373,4612100385331395133472),(1374,720662262310830213),(1375,125909249728676),(1376,846776246285287571),(1377,1540284404713799750),(1378,136904566497377),(1379,1387154318989631508),(1380,2040052),(1381,3449175),(1382,1540353673946349590),(1383,36557583422799868134201316216436605076),(1384,1711498158918287452),(1385,9298258017367942070468),(1386,68725181423645),(1387,210564866080828),(1388,37783433305411993916112928),(1389,9298190461723391656069),(1390,1387141674270367780),(1391,262473514794756239832709087236),(1392,139102919516317),(1393,40546241087151241613882319956911497236),(1394,1396149973036736550),(1395,4501442454832206561312),(1396,9224471039422762541239),(1397,4612122915425703395350),(1398,138555176779873),(1399,8117414157133615890579),(1400,11806479192864883712025),(1401,3514711),(1402,6936768500367971418221),(1403,125354526449688),(1404,869296994543485073),(1405,208915598712924),(1406,1396151622304178214),(1407,16980582646),(1408,12544222866021097578525),(1409,17181909236),(1410,29319919527907518889558048),(1411,125359358738473),(1412,140754200477925),(1413,307041168638461097597651427356),(1414,1121500773102272665),(1415,1540282755446382662),(1416,4612235510912603635741),(1417,1153027618351849617),(1418,19647332235247982129446932),(1419,626472616858278736307824173076),(1420,1544788004811014176),(1421,37783433354935644885319712),(1422,37783433354935644281241632),(1423,28412966863738020437475350),(1424,28412966809694825110355993),(1425,37783433282889047305846804),(1426,1711436586065338413),(1427,1108009768113979527),(1428,1153027619291414685),(1429,1585320401456857105),(1430,77378373754332164943773841),(1431,7859128224801036189853),(1432,250083535194063555421043630100),(1433,29319919527919614859411478),(1434,37783433354950489835864084),(1435,4949474988139360190908788021829652),(1436,549700692219197857197966205078),(1437,10330613552982870114321),(1438,4612100396326712680473),(1439,1531305793096949828),(1440,1098981675453816996),(1441,25691666153874806527926278),(1442,563000535318634528),(1443,8117414171977224265868),(1444,12544348967910376710169),(1445,14647012062339038109700),(1446,37783433354950489835978772),(1447,15200680126069894455316),(1448,176480005619772),(1449,76472122102460217629556876),(1450,851279847053607069),(1451,3579091735398031007769),(1452,1711436584052219964),(1453,9224371956933029675165),(1454,1098977826827509908),(1455,11363577184513824161817),(1456,1860038327513047062),(1457,19647332181193240051105800),(1458,1139536614974136484),(1459,864776896871931929),(1460,16979918949),(1461,1400670067352027156),(1462,136348636086288),(1463,138553766936617),(1464,2810165),(1465,26297162157928485549711380),(1466,26297272838392927807021076),(1467,1540284404713824326),(1468,12986944728738130296861),(1469,26297162157928486757777430),(1470,4612100385331260874784),(1471,10330424401798990340103),(1472,6937193211099269804917620864696407),(1473,869299194305052817),(1474,1116972981131706408),(1475,1445673074249859080),(1476,12544348966810663952413),(1477,7637672702180257267848),(1478,3579082729299630407712),(1479,2072825),(1480,62870636653085369849487502),(1481,2039989),(1482,136904567210150),(1483,1031448573777313925),(1484,1540278906014556182),(1485,19647258394216945212899336),(1486,1585320401323089952),(1487,16712122597),(1488,2040037),(1489,15790975927630359339028),(1490,29319919505397767626555414),(1491,1031445275242373253),(1492,119989023840511190087385094),(1493,17613609726801645310645872814238875652),(1494,959367336481177747),(1495,1445708812874547232),(1496,16711122996),(1497,135255098245286),(1498,1108009218089869510),(1499,8117553784115428565140),(1500,118210789040275),(1501,84122707042440),(1502,3468402264857574031380),(1503,869298643609600157),(1504,1153027619626958993),(1505,4612122914324513988628),(1506,91819959591047),(1507,77378373722804218773110941),(1508,4564094339509986466142754654273678),(1509,1153045214430601376),(1510,1153060607928934560),(1511,1153045214095081632),(1512,9445746396066401747101),(1513,87971467567237),(1514,1711436586065633340),(1515,1108016365384810567),(1516,74960743507545443292881046),(1517,87971199107205),(1518,15053020599039849799746),(1519,1130538760830238870),(1520,8781474434586324025489),(1521,1130537659506532500),(1522,123314344747336099095494722),(1523,10330320812410021150725),(1524,9224227824150620029085),(1525,103366240837765),(1526,62870636653088118829883528),(1527,7010550965915685666961),(1528,9003042556540749947013),(1529,124807187701924),(1530,124806717800596),(1531,125354794885148),(1532,1067447680156934276),(1533,15369691302),(1534,73752924623199418436657316),(1535,100617260548231),(1536,8301827554674377605256),(1537,237502699651134),(1538,14020088513048594579485),(1539,1031423832416747653),(1540,1108016912255041711),(1541,1107986125795221654),(1542,104465887019183),(1543,104465887043734),(1544,13959757959),(1545,9445602261084432236694),(1546,66497856797758229383905413),(1547,864788446912512165),(1548,1071978770998018193),(1549,6494006103054195196039),(1550,1139534415078768788),(1551,100616857993366),(1552,309515538592784015738666221585),(1553,12986944728737727643665),(1554,1121499673590669476),(1555,1121500773102297238),(1556,16711868629),(1557,1441187618913329184),(1558,968371786755506323),(1559,118209647976595),(1560,1116972981668618372),(1561,1116998822943662096),(1562,25994340335139282386731012),(1563,4612122919274463871008),(1564,436899197338763296),(1565,1396163717401862163),(1566,1396149973036507155),(1567,1117010918041362486),(1568,16644866089),(1569,1585320401255530525),(1570,3468379745758583644185),(1571,130307430523052),(1572,10330613552982870097937),(1573,29319919527918514005606420),(1574,207993875794555023565875363844),(1575,1026918033095172228),(1576,936862535100989575),(1577,139102516822221),(1578,136354408882380),(1579,981897982156210240),(1580,1098981675453816980),(1581,100616052613256),(1582,7674638256169058181253),(1583,53199119357155448965939336),(1584,6383334645811997974663),(1585,1585320400853245984),(1586,14899929223),(1587,12987070831176964505632),(1588,208915598712892),(1589,7707625167041847724932197085708316),(1590,208915598762076),(1591,118211393142934),(1592,1711436584052031547),(1593,136353871487108),(1594,1108007568822427798),(1595,9298127387684947132540),(1596,10330559509787811454981),(1597,6896281739058667973788143892611076),(1598,1182076985717155296462739432356236789824036884),(1599,144290691023950803611259243151416832868356),(1600,77380587498732848476881044),(1601,25636462686),(1602,210013029621815),(1603,134702322122836),(1604,15973761239),(1605,9003002018100078477460),(1606,1026940575633997924),(1607,14430150806),(1608,1391629878721429524),(1609,8117436690524915531916),(1610,210019539697758),(1611,1720442134375030846),(1612,210014103388219),(1613,8412683654554367066212),(1614,8043748802220791185540),(1615,1589788262325731336),(1616,10330361346455935025169),(1617,1139547059999326365),(1618,626471413061253001856599474333),(1619,1117010918779699332),(1620,3579060199205053530137),(1621,959372835784401053),(1622,1139548711078707404),(1623,14899929301),(1624,210022760923230),(1625,14430109832),(1626,4612122919274463854624),(1627,14942340134597927993410),(1628,71637267518359673010102420),(1629,12987070831177568526368),(1630,12986944723789791100945),(1631,123705327009937),(1632,29319919473846178935898120),(1633,9076798001593164546198),(1634,2398346975800010866710),(1635,7859209291242790887558),(1636,14899929238),(1637,135254360342735),(1638,114362498031751),(1639,1026937276561686660),(1640,8449559153044570308740),(1641,13960265861),(1642,1026937277233332422),(1643,9002970490152766840979),(1644,3579060210200840740884),(1645,29319919527918515347783700),(1646,16711868597),(1647,125356472975401),(1648,999917325649100932),(1649,633901773084911518938060529812),(1650,16040730798),(1651,125358687567913),(1652,7674638256168252850309),(1653,12544240884268098854917),(1654,14020088513050138124341),(1655,37783433354953239218593817),(1656,12986944724889839869981),(1657,1153045214564835488),(1658,140752589545632),(1659,1724945734069534770),(1660,66800826099900788803485832),(1661,99516540985477),(1662,1139534415078654100),(1663,604183654621506695799975911572),(1664,139104933036225),(1665,33551602609415338357899308),(1666,7785255666367503343748),(1667,10738671751),(1668,10268844167),(1669,87971199090823),(1670,37178048044889095121666070),(1671,309514329740872988338164072470),(1672,1031432078955454612),(1673,76473782561666368001245357),(1674,113809185374277),(1675,11363649242107861958661),(1676,136905037226180),(1677,6457112614906776092808),(1678,7121298999747663904913),(1679,136905171443809),(1680,210013029818447),(1681,14430109892),(1682,1098999269787607236),(1683,1535760461839237140),(1684,1445703314645237782),(1685,29319919527921814218211350),(1686,4612122917624860639254),(1687,12617964804669589348377),(1688,1387141674270367764),(1689,1396151622304153622),(1690,18135842874288826065534996),(1691,1098999269653364869),(1692,1121517267790217349),(1693,3579051193653321211926),(1694,761196308493181061),(1695,10330613566177009647636),(1696,12544222866020157857817),(1697,12654903331561725681686),(1698,1535760461839351828),(1699,609134811828393942177463664790),(1700,120960574529669),(1701,1013431976714305681),(1702,1013431976714305617),(1703,1013431976714690720),(1704,1013430876867518624),(1705,15973785815),(1706,125908377288852),(1707,64079709974592245548097668),(1708,106113140965524),(1709,869281050014171284),(1710,118211594469526),(1711,100616656683144),(1712,77380587633871626241056925),(1713,1153060607526084765),(1714,84122707067025),(1715,36875853429412795251048468),(1716,11843246591219194896409),(1717,1098995421161300116),(1718,19647332235249081641074710),(1719,14430085256),(1720,1121499673456427156),(1721,16711950529),(1722,15385134050509878386741),(1723,17181909221),(1724,1013427027905642644),(1725,16617114727416420043555862137129869332),(1726,1108007568553951367),(1727,16980582615),(1728,1121518367436087431),(1729,9076798001593970114695),(1730,100617260703894),(1731,15237433991081509568534),(1732,14093875475599671697463),(1733,792726454291079303),(1734,139102651064525),(1735,1585320401456799761),(1736,1441205211435089937),(1737,11363757329598631878676),(1738,720660063086346375),(1739,14430101639),(1740,138003609215111),(1741,4564057206446336809721012212007047),(1742,15101255815),(1743,1013431976714674336),(1744,125908847075476),(1745,1098999269652856979),(1746,1153045214430232721),(1747,125908376780947),(1748,134155788124324),(1749,1013430876397756576),(1750,1139534415481462938),(1751,25692699239116721896177684),(1752,1878034033519509524),(1753,9445872510601273245907),(1754,66498484090639526938230929),(1755,1396151622304178198),(1756,11437373174605322559513),(1758,138554371571901),(1759,1914090322020401200),(1760,125908376821907),(1761,87971199107207),(1762,100616052613255),(1763,16443433110),(1764,1013396238090027156),(1765,77380587633871626845135005),(1766,7932955736241568268438),(1767,16711852215),(1768,123706400776342),(1769,123707340431513),(1770,1031424932129874068),(1771,92919471218838),(1773,9224227824150620029075),(1774,96718677692073663508422681),(1775,959381083127947397),(1777,1540278906014343187),(1778,16040706225),(1779,16040730801),(1780,104465887019174),(1781,12617996332616565071891),(1782,34714098371530974360876913147404806476809793323014),(1783,262470492037476332793527459884),(1784,4612172460519766794272),(1785,73753182891143742128226472),(1786,125907370434729),(1787,4612181467719021535264),(1789,123709689569415),(1790,15237433991081979469849),(1791,7600914342913118437519),(1792,14020088513049064284205),(1793,1099002018432434381),(1794,124809670992077),(1795,15385147558008279416877),(1796,179225831727110),(1797,14094852756718811070486),(1798,115465033783040500491018262),(1800,15906668685),(1801,1098994319703179412),(1802,604181237950603219490953248902),(1803,1139536614974202029),(1804,77378373745318368619266201),(1805,125908511531156),(1806,4501500984032693231654),(1807,1400686561704026167),(1809,1720443784515035223),(1810,9076798001593970114583),(1811,1396163716931960851),(1812,761196308224721044),(1813,1031445275242807444),(1814,15385147574503101579341),(1815,869287647956312200),(1816,968373436425642131),(1817,8301994206003068993669),(1818,136353803935839),(1819,7010555477762455486575),(1820,136901479964822),(1821,215421516141055859897210675204),(1822,76473782561670216627486877),(1823,106115154362518),(1824,122060220211335),(1825,15101255827),(1826,15101288663),(1827,210014103625815),(1828,262472003526792244406432153644),(1829,1010265462141159845005571407904),(1830,1013429776952729733),(1831,77380587633871626241147053),(1832,1022438075987951764),(1833,9482766000938252165184),(1834,1116979029519540358),(1835,19948973304261589440970756),(1836,262463237744553761983627837444),(1837,125906363728041),(1838,96768365985945),(1840,29319808824936074953621524),(1841,28412966877248818111520788),(1842,1008926177124515936),(1843,262470492037476332790507159556),(1844,11363649242107862130708),(1845,96768366002309),(1846,344406633689511840148722944417902122680468),(1847,864795044384989340),(1848,119687567288493311217205314),(1849,120960574496901),(1850,990909029970133125),(1851,1022421581635739802),(1852,11437373172956055117849),(1853,1153060609471545368),(1854,1720443783642538046),(1855,218258293186566),(1856,32039854985043497991028742),(1857,12953264263),(1858,87971199082632),(1860,16711983319),(1861,309517956961044677848063229998),(1862,959354691828908165),(1863,15237433991081509568537),(1864,15089828501747556081668),(1865,6937173412218890521231969407975511),(1867,103374594950219900188172295),(1869,12617996332616565317651),(1870,959354691829022867),(1871,462799306899207946952516221462738133770261),(1872,7342691439533838475398),(1873,492749102924242514252317917318),(1874,1139534415213011077),(1875,123707340300424),(1876,114362364010641),(1877,2251609936497372893390938420232236),(1878,15089914069593136472110),(1879,1391648023146627120),(1880,1108020211259728038),(1881,4612122914324849532953),(1882,11806353092076257017881),(1883,122060220711065),(1884,135802303979684),(1885,517249969098023311461261407400700556984364),(1886,4058720593213074628633),(1887,1441220604597878829),(1889,9445746397716004733073),(1890,32038674249289998237229062),(1891,1819512527936544812),(1892,15385147574503235821645),(1893,1031424931928547478),(1894,959350843336884357),(1895,21460868448531279285133316),(1897,14094852772111974023247),(1898,16040648847),(1899,1153045214430625937),(1900,5192923325111595100091296790061204),(1901,1720442135247331383),(1902,9445872512798215635040),(1903,93091014645392451370721300),(1904,7010605009111415439502),(1905,247614304797877565876598923268),(1906,11363649248705133256724),(1908,1022575348376940506053578473478),(1909,6715425574331791884309),(1910,1108009766436135047),(1912,9076667379610442629270),(1914,11363487112520941248532),(1917,210013029646383),(1919,7305658333200229924999),(1920,210013029638203),(1921,6896266878942124250284575321800708),(1923,98967322140813),(1924,8744625990132632494240),(1925,1134991228871409788),(1926,106113677393944),(1927,869283249036984348),(1928,981897982156111924),(1929,104465886920839),(1932,87971199090711),(1933,41209495975410401392554721483684323381),(1935,28412966877254317213392921),(1936,1387176309222187044),(1937,14905446628856040955950),(1938,1013402835428253844),(1939,1878099459092267090),(1940,134152566628500),(1941,8412526029114077519893),(1942,42041906573282533458586650241534165137),(1943,114363102429320),(1944,761196308224704657),(1945,8264848494286016135264),(1946,783720904035377307),(1947,626464157218677832465591206033),(1948,1013398437112578076),(1949,105015642783906),(1950,104465887019177),(1952,9224475523229704216733),(1954,7305698876042572267655),(1956,1067465824917815432),(1957,6678405983748827086872),(1958,108864805871769),(1959,609138438752994345254230835222),(1960,11363649248705133297709),(1961,869299743725289634),(1963,100617462030486),(1964,12282306710),(1965,633901773675207330947912835234),(1966,104465886945415),(1968,8191210140627239084179),(1969,9445602264382564483229),(1970,1008906931979452512),(1971,15089819494548301324294),(1972,210014908694575),(1973,14094753691269427855407),(1974,56826525293524543281516596012574236676),(1975,8412526042313049579686),(1976,136351724003460),(1977,1108009766503170214),(1978,1116978479696093205),(1980,76170776127303093832450181),(1981,122406949266701350246432772),(1982,1139536614974136489),(1983,136349710737540),(1984,1117016417277452433),(1985,1117016414794096793),(1986,74961075454363176883257360),(1987,1117016417613070540),(1989,3579060210200840953878),(1990,3579060210200840953881),(1991,9335083925128846000281),(1993,7121298999746992775313),(1994,819739254955474998),(1995,9297920205609078169724),(1996,8412404431376664789092),(1997,6678505071188846551193),(1998,1026937277165666436),(2001,19647332235234786312110100),(2002,1932119558366347284),(2003,215421214167868895066453123092),(2004,135805055565988),(2005,73751153501566317282697364),(2006,8191210140627708829838),(2007,76171329678278180971454628),(2008,6641517000300547833908),(2009,1013431426018943123),(2010,1720442132025958439),(2011,1117005970977038491),(2012,6490985142511261020656101757517849),(2013,1441187619047596064),(2015,9150400296215131504772),(2016,227806659927573427674333478929),(2017,15827743311141397766173),(2018,69122005939089116812296775597472006164),(2019,60147269628627534167318550),(2020,9076815998398145831078),(2021,1108009765429461161),(2022,13288915055),(2023,17614299400537759427590288122937810964),(2024,9298055312498387615868),(2025,1116979029653635204),(2026,1117016417277452494),(2027,8818476017921362755734),(2028,9298258017366935437508),(2029,1873511190358032392),(2032,3579091711206292094993),(2034,77378373745322217581068448),(2035,2535563671855448907461402672087084),(2036,563003285574426644),(2037,1585320401322582033),(2040,11474257655553352679453),(2041,8117553768722064375948),(2042,29319845718424220560728084),(2043,1121521664493650016),(2045,69288037731723697135179020372218626054),(2046,1387212592636002324),(2047,9445872482560169492625),(2048,3457034751261902909926668778704163414525231110),(2051,12544240880419606929428),(2053,851279296895164548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695798,get4 s2695798 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695798 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce2138c3e904e1 0x307c7b88c5d150e 0x21b42d184fd04e2 0x804102820f1152) (w 0x223c3798d7b123a 0x25144bc84110a36 0x2c5c4b6832311ae 0x17dc48488f1013e)) (q (w 0xe445c78b6912ea 0x182c3728ace84e3 0x11b45ec8e550c0a 0x17dc34c815f0dbe) (w 0x36ba2abc5a3044a 0x247419e8bd3118a 0x8942fb89090aae 0x15a43718ae28aaf))) (q (q (w 0xe430546e58d32 0x1bce0428457031a 0x11dc00a85c70bd1 0x1bcc10b8947089e) (w 0x57c36f846d08ca 0x11de11285f70d32 0x1b9423b87c91239 0x5e473d85571152)) (q (w 0xc8c281839104e2 0x23c404f8b1712da 0x2da44ba85f71212 0x90c6564271971e) (w 0x8c42d18edd0dd6 0x2c521c8c96d111e 0x50426f455790e6 0x24741fb8f8b0f96)))) (q (q (q (w 0x223c078821913ea 0x16f408788a90212 0x2e3c04f890904e2 0x22c5b284ba89bf) (w 0x3dfc0ec818d159e 0x17dc1c889f1042e 0xe9c30f89750d32 0x8c42d180f111e2)) (q (w 0x42444784df12da 0x2424138810f1152 0x3c646624391971e 0x25d225dc909123a) (w 0xe4425d861f08ee 0x3c404f88f10646 0x137c4b682310b46 0x43c4548109111e))) (q (q (w 0x9c65c7890904e2 0x14621c8c6ad0ef9 0xd72076c0ed0aca 0x1eec4de8a5714e6) (w 0xe9223bc4190f72 0x3b61a68ae901da 0xcf41fb8eaf06b9 0x12ee1a388e4874b)) (q (w 0x352a26fc15f1f29 0x1a8435d45198472 0x1aee34c8dca8acb 0x1f1a21cc4390a0d) (w 0x1aac6614507886a 0x54643f81508dbf 0x1f52089c87f0225 0x3c18546e5886e))))) (q (q (q (q (w 0xc2e0848b42801f 0x1e12379cf291f55 0x3ca4391477d8d32 0x1e163518e148e47) (w 0x3a0221ac43515bd 0x88c70c4437886e 0x1f263118e8a8f8f 0x398231ac6230c69)) (q (w 0xf9c51147d58a12 0xdc610d837090e7 0x39b23b9c6990ee5 0x1ab47e548c58cfa) (w 0x7fe21c81fe91cb 0x16a41b5868d0a5d 0x27c61f381350d3a 0x12fa4fac21b18c1))) (q (q (w 0xf543b944bf843a 0x231612688c48ee7 0x10da511c4fd0909 0x2b3e1408a738952) (w 0x28ba56fc22519e9 0x19a41524a2f932e 0x1cac4de81890dee 0x178440788030ec2)) (q (w 0xc9c18f86610cba 0x5240a2841318fa 0x16f404f82131356 0x1b2c7be82c8854b) (w 0x1fda209c7730d06 0x3843d586290c4e 0x140c19e8f1f1cf2 0x3e2c1b9866f07ee)))) (q (q (q (w 0x1c4c4fb40e18296 0x16f41b9866f0f9e 0xd7a330cf8b029e 0x1cac4f68ffb200e) (w 0x13fa389c7f50fde 0x251415247739a12 0x223c4b68b8f12f2 0x1ab46a342a5971e)) (q (w 0x21c6ab47cf8522 0xb8c17482b103ae 0x231471e82c705ba 0xa443e786830d16) (w 0xf1a462c21f0b46 0x148437d84470d8a 0x1fbc57989ed109e 0x26ac4c48bbd082a))) (q (q (w 0xcec38943c78a06 0x117c32985390722 0x1ab4281889f0c2a 0x191416346c58522) (w 0x1b14341868b1c7a 0x23142e385cd10b2 0xf1c0a081450292 0x25e446b89450a36)) (q (w 0x247413882a50baa 0xecc1d386cf01c2 0x223c04f83b51152 0x1b92163cb8f1212) (w 0x14f406e86458682 0x27b400c89950e62 0x1cdc0a08f710fc6 0x16d42e085c3118a)))))) (q (q (q (q (q (w 0xe9c1da88a9058e 0x235c4a285030a36 0xa942ea8979053a 0x1b3c070891d04e2) (w 0x2e3c4478909013e 0x212c2248a7881bb 0xfbc26286fd0dca 0x192c1c8838b0ca6)) (q (w 0x117c44f86170d16 0x14e40a081450292 0xa4435685031312 0xf543458390858f) (w 0x1b1610f88c50f9e 0x3cec1998bed0561 0x8a43e7868b0716 0x1a45b6886d09fa))) (q (q (w 0x251428d86c51152 0x27c14e890911ae 0xa443568979111e 0x19141ae40698b6a) (w 0x1fac4f6872b0e62 0x3f1452b83628c8b 0x148439b85830c06 0x14f400c86450a3e)) (q (w 0x170c03481411ee2 0x3742f682c70b82 0x17544bc89450a06 0x38448e8271054a) (w 0x223c484809f0d9e 0xd3c21f4069971e 0x396c2368f710722 0x1a44ba8df51326)))) (q (q (q (w 0x235c36780e1123a 0x2424447809f04e2 0x1a1c1c54069971e 0x171c7c340dd8cf6) (w 0x7e405a8fb6858f 0x38f432082c703fa 0x104c144840d01ba 0xed445485a3043e)) (q (w 0x392206ec8d7074e 0x147c29083c70952 0x27b41da83b30752 0x50429e87ef0bda) (w 0x117c26d82ed0722 0x2474148889f0c2a 0x251428186cf01c2 0x25d45c78979013e))) (q (q (w 0x19c433a86790d32 0x242415285d500d2 0x1a65c7888f04e2 0x24244b68a490125) (w 0x1a41388b8f013e 0x24e13880691ba6 0x25e4138829d0cc1 0x27c049891d12da)) (q (w 0x1bf2070cb8f1212 0x212c5618afd14f6 0x140c0cc87130f46 0x16f41fb833d128a) (w 0xa747c5814d029e 0x25b40708b8f013e 0x24c48e82711212 0x293446340e1971e))))) (q (q (q (q (w 0x53c0a68e290e26 0x23c05b878f0282 0x9c44a2851b0d9e 0x1a411285d512f2) (w 0x140c484833d01c2 0x247404f83f70bf2 0x194a05bcb8f0126 0x3d14242861709ae)) (q (w 0x666236829300c6 0x1b1c18f83190e91 0x22a41da8d67074a 0x38a421d81991caa) (w 0x264c3108f7f1032 0x89419e829d12f2 0x25d434c808f12ea 0x9c40348503016e))) (q (q (w 0x2474484809f01c2 0x1212034cb8f0126 0x1934372409380f2 0xf4c1338bf2816f) (w 0x3d5c46688e51ee2 0x24741a388d716d2 0x3b2070cb8f00d2 0xf4c79d82c90d96)) (q (w 0x1a742fb83911c2e 0xa9646b80ed868e 0x17dc07685651ee1 0x1a446b851b0a6e) (w 0x2e3c0708975123a 0x2f6c6e28fbe81c3 0x3b60af82251126 0x38404f8c45111d)))) (q (q (q (w 0x197451743c7971e 0xfdc4d48fa70eae 0x168c6a544138296 0x81410788a910da) (w 0xf1c2da84130402 0x223c0a58f8b12da 0xf1e5c7809f01c2 0x49c2d183e70ec5)) (q (w 0xbfc5e44413844a 0xb6c19c8519058a 0x29c0688cf90196 0x13f408d812b128e) (w 0x1466112808b1aca 0x160e27b84f10019 0xf9c4c28a391129 0x3e0c4b646458d3a))) (q (q (w 0x2da432288a919b2 0x27c034851b0bf2 0x148232ec3c7171e 0x130c55788591a2a) (w 0x140c66c88a91ac6 0x1f2c436808b0e1e 0x1a432e89750b7a 0x27c07083f70822)) (q (w 0x19861e38b8f12da 0x68404e8d4f0019 0x7640ea8f7f03ca 0x49c2d183e70826) (w 0x1554539409d844a 0x2c3c50985210a3e 0x19344ca89bd13da 0x107c50c87b90f76))))))) (q (q (q (q (q (q (w 0x53c28c886d0412 0x25e428189230282 0x1044478832307ee 0x353405f44139152) (w 0x3c0c01085690046 0x27b43a185210a3e 0x82420f87bb0f7e 0x5340a7851910da)) (q (w 0x10444a285030282 0x22a411288f10646 0x1484567851e8047 0x26544f6837d0a7a) (w 0x107c3dc87bb132e 0x3dfc28c886d0412 0x25e428185f70aca 0x22a447883230822))) (q (q (w 0x16d42e185c10046 0x2744ba83f70826 0x19744ba8f8f0cc2 0x38403488d7078e) (w 0x60a011cb8f013e 0x11b477f4069840a 0x3863968756813b 0x106a1e3c25306bd)) (q (w 0x2c1c47544138aae 0x1b41078b628a33 0x6be0d7841e8aab 0x25e44a282870045) (w 0x542143c8f1111e 0x15e45c68b330096 0x22a408680fb041a 0x8c281837314c2)))) (q (q (q (w 0x5460bc809f0b7a 0x2e3c2abcc4111e1 0xeac18a81ae8cbb 0x1c744078b050f86) (w 0x434678820d0af2 0x18c7e941af8b7a 0xbfc17e8a8503ea 0x32c06880990672)) (q (w 0x130c42c80ad09e6 0x358c43682190116 0x44c00c870f0f96 0x53c32e81af1152) (w 0xfdc491814101ae 0x9c41a98151123a 0x27c208828702f2 0x2514478896d0b7a))) (q (q (w 0x8c29b8b8f12f2 0x13bc5d78d908033 0x2b45c54113842a 0x6be4ec801882a3) (w 0x39ea143c64f1431 0x155a18ac0190baa 0x2f8c525465d835e 0x4242d1890907ce)) (q (w 0x8c078888f1eea 0x197434c81af0032 0x5e40d783148cc3 0x3dc415243158cc2) (w 0xdc41808858854b 0x52c2aa886d0986 0x37ec152891d07ee 0x6740cf89470592))))) (q (q (q (q (w 0x14dc10f81d50342 0xf9c2d1832311ae 0xf9c1b3826f04e6 0x3c428d888f1eea) (w 0x1c14498865d0046 0x6bc00c831511e2 0x2d414d42a584e2 0x3f5c23284e30c2e)) (q (w 0x251c007801509e2 0x3dfc1638d651b2a 0x1a642fb85650c5a 0x197407880ed044a) (w 0x9c400c83150e0a 0x6601181af054a 0x26543ad8e97030d 0x1ee43de80ed932e))) (q (q (w 0x189c67b86f8835f 0x10f2138c6290c4a 0x234c487845700f6 0x50478d42a59a22) (w 0x25b4084888f01e2 0x1eac6db891c8603 0xc0429d87f51492 0x6404f85030b7a)) (q (w 0x223c08788a912da 0x2e3c01189090212 0xc7c18c87928603 0x235c1528644862b) (w 0x24741fb86fc854b 0x12c4de8f57016e 0x2e3459988030282 0x83428185bd19e2)))) (q (q (q (w 0x22a408680fb0af2 0x3c428d8301054a 0x25b400c809f0046 0x3c94454409f971e) (w 0x27c084888f021e 0x242401180f10032 0x87c43940fb971e 0x6401180f10b46)) (q (w 0x27a086c0fb013e 0x4347ba80191f06 0x665c780fb0046 0x10fa011c4f11b55) (w 0x10c4290409f88da 0xe2c1f786fc81f7 0x186430b868b0c96 0x2b0c29d845f0282))) (q (q (w 0x16f43568995137a 0xa960a08d84821b 0xc0634186750dd5 0x3ec2218c1411ba1) (w 0x5046db462582ba 0x18a630f88e68c4f 0x197600c864592a2 0x643b786b10aad)) (q (w 0x26b40c145578d5a 0x3ad234ec1410cc3 0x32441af46c5908e 0x3bd2389c341028a) (w 0xfe47638f2314ca 0x84c38986c50e3a 0x1b1603580670b7a 0xa1e76382870f21)))))) (q (q (q (q (q (w 0x198628581450cc1 0x3b1c14383a908ed 0x1ac36282510e3a 0x16f4330832300ce) (w 0x96c3cf42878426 0x14e223bcee506c6 0x1f4c3eb8e090aa6 0x154c0a4853a8cc3)) (q (w 0x1c3a2a9c7d70cc2 0x175420886619b9e 0x1c4e30f89028d8b 0x155e2ab86c50cb9) (w 0x14ec503850b016d 0x1b164ec894e8cbb 0x1c044f3472d92ae 0x25d44a889670e63))) (q (q (w 0x1cde00c86ad0c3e 0x23c4473873111d5 0x1ab400c85570e6e 0x1cde36488b68aaf) (w 0x155c46f861f1231 0x1b8c01c85b28aaf 0x1ac44af821705c6 0x18fa2d9c453157e)) (q (w 0x26f44078ef51c8e 0x1d643ab876114ae 0x28640c483f307f2 0xc8c143c5bd050e) (w 0x642d9893512a6 0x192c10986a50bee 0x84c14343f39a3e 0x16cc39642878646)))) (q (q (q (w 0xfcc35285f70ede 0xfce2ab80190ede 0x1b2c574850f10b1 0x156c30982c908ca) (w 0xb8c31686ad11ae 0x17dc2298605157e 0xfe4325828687f3 0x255c4a289790ede)) (q (w 0x33f2143c91d0032 0x114c55f82170072 0x13d42f4455b8bee 0xa1c2ad896c8c7f) (w 0x155c1f9801912ae 0xfce35285b2850f 0x1dbc14388f111ce 0xa1e2ab85f70032))) (q (q (w 0xa1c48483f311f9 0x155c2fb80190ede 0x223c1f98882850f 0x1dbc2ab85f7050e) (w 0x1c0c58142878032 0xd7a2abc92507e7 0x200c39589bd144e 0x1444528472d901e)) (q (w 0x1c0c4f047638242 0xa1c00c876f0d62 0x1dbc358478f8d4a 0xe240c147cf8d4a) (w 0x211e1f988e08fa7 0x1e3c2fb85b30aad 0xa1c00c876f108e 0x3ff452745578d4a))))) (q (q (q (q (w 0x203c436872b044e 0x235c66085e100da 0x21b22d9c97504aa 0x101c2d984ef1ffe) (w 0x16f400c876f11ae 0x120476a80ca8b67 0xd439685e109ca 0x85c325824f005e)) (q (w 0x242422983f9157e 0x3d4c41840358bee 0xd6113803487f3 0x1dbc2d98fe110da) (w 0x23c4484801912ae 0x30ca2d9c5bd111e 0x1bac217872d8d96 0x22a420385a907c2))) (q (q (w 0x16cc1008211040e 0x223c00c89570ede 0x1dbc01a8c408b67 0x3f84436801912ae) (w 0x24742d988f11ca6 0x155c44782871262 0x251c14c809c806b 0x27609981211ee2)) (q (w 0x21b4796872d06e1 0x30c404e437187c2 0x21b41b881330242 0xe460a409d8b52) (w 0x16a42298abf042e 0xe429643718bee 0x1cb622d8b970b67 0x22a41f083711881)))) (q (q (q (w 0x255c01a8201040e 0x24c4478888f0032 0x17aa01ac557050e 0x1c144ee8bcd058e) (w 0x3102143c93112da 0x644ab88f10ab6 0x21b2418c96d0f1f 0x166c143484789fa)) (q (w 0x20c244ac96d10e7 0xe1a01ac557006a 0x1782125c24b0492 0xcec1c54245848a) (w 0x13362668eaa8aaf 0x3b5a418c5091461 0x297420f48c589fa 0x307a469cec70836))) (q (q (w 0x20d2472c6ad0496 0x4cc0ec495f8266 0x393406549ab812e 0x7f20f0c1a103c2) (w 0x134c06849ad815a 0x10ca4f3c0ad03fa 0x3c8a219c42d1eb6 0x17841ae864f0aa6)) (q (w 0x281c69085df0946 0x26f4086880f1366 0x1d5c3b08a57132a 0x16f40a081830eb2) (w 0x253c49282131eb2 0xa4400c893512a6 0x155e1f78556926b 0x16f41da8b0506ba)))))))) (q (q (q (q (q (q (q (w 0x1dbc51b89311152 0x254e14886ad0032 0x260c1ae85570835 0x1ab43e18a2b1262) (w 0x203c5ce45578522 0x1b84371855713ef 0x643b7814112a6 0x155e2d48b670ad2)) (q (w 0x155c0c1876113ed 0x155e2b485a916ce 0x22d2152c6870549 0x60c3ab8995137a) (w 0xa9451b89310426 0x1dbc18086eb0b7a 0xa9614886ad0032 0xd449a85570cc2))) (q (q (w 0x164c2d288588603 0xe2c1f784128aaf 0xd7419d866d0d3a 0x1b8617f82c88d3b) (w 0xa4435685bd0d39 0xe9c6e789310426 0xc0601a89350602 0xb241f5821b047d)) (q (w 0xe2c1a68a7d05ce 0x106c05d83ef10da 0x139415283a70842 0x178403281410ad2) (w 0x84c0c481830bbe 0x16f451b88d71262 0xa4435680190ede 0x1d7c4f987bb0cc2)))) (q (q (q (w 0x24d4180879d14ae 0x2a6c4b642a5806a 0xd43568935054a 0xa945158908854b) (w 0x281a152c0190ede 0x185c4ca89bd0c96 0x2e942f0845f1006 0x2a7448943018b7a)) (q (w 0xa96152891d0032 0x2162330c701146d 0x1a7634286c918a6 0x4cc4a38b850331) (w 0x1a744c186e39972 0x22a410f8bad0046 0x198414e83b501ba 0x1b8c71e40dd8b36))) (q (q (w 0x87c5d680230d3a 0x1b8e2cd8661053a 0xd3c44f8d37013d 0x11da04fc68b0d1a) (w 0x19a44de8a571ed2 0x106c58a87b90f76 0x1b8c1f788a9040a 0x374765838b12ea)) (q (w 0xa4435681410292 0x166c04f894512f2 0x1dbc33088d712ae 0x257c7b844778032) (w 0xed406e88a902de 0x22a206ec66111ae 0xe2c37183ef1f46 0x27c14886ad1d96))))) (q (q (q (q (w 0x1b8e33088d70b36 0x121c28784651fa9 0x11540438d370906 0x11dc06e86e31ee2) (w 0x1dbc33089570b36 0x1dbc33089090032 0x1945c340dd8032 0x22a41588fb9040a)) (q (w 0x3cec1ea82d905be 0x1ab41c5839107de 0xe2e1d388d70522 0x1a247378ce50c29) (w 0x21c69b8133090e 0x5bc7b8883508aa 0xa44356809f0716 0x1984498859b11ae))) (q (q (w 0x1984498895701ba 0x1cc204fc0190ede 0x247448980dd8d4a 0xd400c82a5013e) (w 0xa963818a36813f 0x3dc41a68a1d1cd5 0x1ab42038e3f0706 0xa941c5c8d70522)) (q (w 0x2472152c0190ede 0x1dbc04f82a507e6 0x3b1a01ac0350032 0x9ac5cb409f863e) (w 0x269c5c042a58bee 0x1bdc1f7864b0c2e 0x16f408686671316 0x4364de89950d5a)))) (q (q (q (w 0xe462cd85a31141 0x11de221843f113d 0x11dc79d82631abd 0x78223bc16f02d2) (w 0x1e420f0c097043e 0x1082330c3ab0772 0x1e4204fc41b013e 0x3c8a371c3af077e)) (q (w 0x27e469809f0572 0xa44086489f8e3a 0x234e19f835c916b 0xfbc30e868b1bd1) (w 0x281c4c5845f0c96 0x26544de853b0a7e 0x2f5c29c49358d5a 0x254e37e898b0c96))) (q (q (w 0x220c3568a9b111d 0xd600c803510f6 0x281a4afc50b1cad 0x24dc6c3898394f6) (w 0x27de090882a934f 0x32940cf8db50c8d 0x281e199832d0592 0x251a50ec12115dd)) (q (w 0x3744924a278242 0x3dcc5ca40dd9262 0xcb450385f7145f 0xa4c503c6a50562) (w 0x26ac50e88251493 0xd741af83a7049e 0x229452b85a91196 0x1a43d1896d10d2)))))) (q (q (q (q (q (w 0x643b78db71a7e 0x8040c28065067a 0x204a526c14b0306 0x93c4d58a1d1492) (w 0x22ec1ae835f074e 0xff44af48bb8b52 0x26546fe8d870a76 0x257e0a583730cde)) (q (w 0x17a4243844d058d 0xe444ab886d09fa 0x29344a7439193b2 0x34fc03480190722) (w 0x83c100818500ca 0xe4601a814b0306 0x29263ab89971b6d 0xe4601a814b0722))) (q (q (w 0x52c4ca89bd134d 0x22ec43049a78b7a 0x1941008b670422 0x1d5c3cb81850306) (w 0x249406e8929134e 0x1dbc0a583911262 0x37601a833d0032 0x255a1c8c7ab1805)) (q (w 0x17543828b0310e6 0x218620880190ede 0xc44439cf3503f5 0x1e5245dc4d509a6) (w 0xb3419486210fbe 0x194c331836305da 0x1e5c410824f0c96 0x269c15886170bf2)))) (q (q (q (w 0x24fc23686310c8e 0x26c27288bb0022 0x29c4e980c901a2 0xcdc4a3829313ea) (w 0xf842d489ab143a 0x81c10888a910da 0x6140c180650402 0x104414e876f0296)) (q (w 0x25b400c895711ae 0x269c3ab42b190c2 0x21844b682b10653 0x643b780dd07e6) (w 0xca469f40dd806a 0xfcc39888f71202 0x37448488fd0d4a 0x643b780350296))) (q (q (w 0x156c734897481bb 0x255c19e87a314ae 0x52c6db88f10032 0x25b45248d3e8563) (w 0xac60a589310562 0xac2194ca9b129d 0x643b780351592 0x142c80042b181ba)) (q (w 0x19bc2de83fb0a76 0xcf41bd828106e6 0x295c4cb89951cf2 0x25e40a587590eae) (w 0x26f432e89368f2b 0x9541af8797132a 0x2c4c1b88e5312ea 0x81c43688a907c2))))) (q (q (q (q (w 0x25ec59d806b0402 0x25b43ca81850306 0x235c4ab88f10f1e 0xcf406e814b0032) (w 0x19761588411006a 0x197438180190f9d 0x32a448042b18562 0x242447b89d90646)) (q (w 0xd406e82b111ba 0x1dbc158890907e6 0xc7c1d240dd8032 0x2f3444642b18766) (w 0x1976026853e87e7 0x220a3c7c0dd111d 0x1cc635280190e62 0x117c68b8b711585))) (q (q (w 0x9f417b86171cae 0x36dc57e8c3b029e 0xfdc19e83730cde 0x1a6c58147958c96) (w 0x177c10688708f9f 0x1c723efc5690b52 0x345c706814f029a 0x1e8c3d48a5715e6)) (q (w 0xac43c888890f2a 0x1bf4363864f158a 0xdcc3378a131316 0xfdc2de833d1116) (w 0x80450342b1853a 0xed4127809f10e2 0xd741af871d074e 0x1b1e44588751a2e)))) (q (q (q (w 0x2e5421f85110a55 0x1b1c444899308a6 0x1f7c046869b10ea 0x53c13e808d0332) (w 0x36dc57e8c3b0282 0x1f0c3d5872b13e6 0x214c1588851109e 0x220c1b9866f0f96)) (q (w 0x221c2de833d0032 0x2bda0ccc87d07ee 0xac61fb86fd158a 0x8040a0830f1111) (w 0x1cac20f8db71cd2 0xac442887c30f56 0xfdc0cc88770646 0xcf41b9853710fa))) (q (q (w 0x1cc444385bd10f2 0xd606e80350f1e 0x1e3c01a87030f9d 0xd606e80191106) (w 0x37634d85a9115d 0x22fa0ccc21f1139 0xd4078859b1b42 0x14b445e89b48563)) (q (w 0xc3e2d4869b14a2 0xc3c1528f650ff9 0x245c46588a50b52 0xd408080f10562) (w 0x1af46588e92854b 0x26f464a86830d0e 0x22fa158c6bd132a 0x1a1446c430f81e2))))))) (q (q (q (q (q (q (w 0x5421e46c78b36 0x116c22c849d0022 0xd42ad830e8e63 0x5fc033889e861f) (w 0x25b22adc0f5020a 0x644ab82a5061e 0x86c11f8ed8854b 0x2db4579884f0b12)) (q (w 0x139427387d70aa6 0x128c2f0809f10da 0x1ee440185df1656 0x24c42d488b50426) (w 0x25e44a288d71152 0x3c414e85bd123a 0x8fe15280350202 0x1bac0a083e911c9))) (q (q (w 0x3dc2158c2b1126a 0x1a140d5853308aa 0x26f4158829501ba 0x235c2d4869b0b7a) (w 0x27c7bd818681bb 0x4143dc87570ab6 0x23c410980dd01ea 0x24744bc89451262)) (q (w 0x8fc08080f11152 0x644ab82a5006a 0x368430d883481bb 0xa640b78a708357) (w 0x247446b8835183a 0xd406e870f01e2 0x338a06ec01912ae 0x8fe11b86eb0d8e)))) (q (q (q (w 0x294214cc2370865 0xf842d486eb0d0a 0x643b789571152 0x37401a810101e2) (w 0x14047158c40854b 0x644ab85a90a76 0x1d1440742b1932a 0xc94277830f817e)) (q (w 0x2441b8809d1656 0x5f40bd821d03b2 0x16a43b7803501e2 0x23c44b6801912ae) (w 0xc4204ec3e10716 0xa54328832f015e 0x32e449f8ca510b2 0x26c04c8f5306e2))) (q (q (w 0x2cec436823303b2 0x23c404e82b10eae 0x25b41f085a90716 0x235c4ab88a91ca6) (w 0xa94382876f123a 0x6408080dd0822 0x276484803501e2 0x25b2057c1490e8d)) (q (w 0x22a42d488d70356 0x2144706801912ae 0x36dc3d487ab15e6 0x31fa06ec14b1262) (w 0xd5c2ad82a70502 0x265c66287830f72 0x23c46db83230f4e 0x3c406e89791262))))) (q (q (q (q (w 0x4041b9866f0296 0x383206ec0f5020a 0x374484417b8296 0x8f206ec09d006a) (w 0x8fa0bec25504a2 0x6ae2d483e10e0a 0x361c4af804d126d 0x8f62de814b132a)) (q (w 0x26c43d588511c15 0x8fe2de814b1cf2 0x251c0c389ab0efd 0xa9672b8041008a) (w 0xdc4a38041016d 0x140442886f70a66 0x2c8458f87ab0cce 0x28740ec82a506f6))) (q (q (w 0x1d5c11f83fd043a 0xdcc337814b047a 0x6ac4b685bd067a 0x16a41f0876f053a) (w 0xa6201bc01912ae 0x3cda0d5c3e10e0a 0x874436842b065e 0x52c11f83ef1676)) (q (w 0x16a40d5896d07c2 0x643b788d712ae 0x25b42de82b10eae 0x16a401b88f10356) (w 0x1dbc46b89571152 0x3740a580f10032 0x3d40828101013a 0x19744af4037806a)))) (q (q (q (w 0x2764ca814b1b0e 0x2a7401bc0371211 0x374515891281bb 0x6ae01b86910032) (w 0x8f63808d77117d 0x1444287849d087d 0x11942368455089a 0x8fe24284870a5e)) (q (w 0x186433582490881 0xc423c86890a22 0x1a9411f852f0a5a 0x32a4109865e847f) (w 0x29fa14cc5bd1d7a 0xfdc6db8d430f4a 0x1b1401b42a58b7a 0x2492158c0dd0032))) (q (q (w 0x1a4415882a50d6a 0x6ac0a580370d4a 0x28b206ec01901ba 0x200c14c41ab8d9e) (w 0x1ac438188f7134e 0x1a9434881ab11ea 0x6447e823d1202 0x37401a803701e2)) (q (w 0x19bc19e817c806b 0x68c00a403786e6 0x119427984e281bb 0x142429d417d815a) (w 0xd444741ab8b82 0x1c443a58114847b 0x142c74d411590fe 0xac610d8f368533)))))) (q (q (q (q (q (w 0x644418a9d0479 0x9fc572423d806a 0xc9c42d435787fa 0x29c06543718646) (w 0x12c426a80108717 0x42e0858d168867 0x1a6c2c9850f0a55 0x154e2b388588947)) (q (w 0x156e33f868d0705 0x279c0fa856303f9 0x1e5c73445638156 0x110409c85328b13) (w 0x127400a800d0022 0x197634d86410e62 0x1ac634d85a91ac1 0x1872121c23b0485))) (q (q (w 0xa5e328829708e6 0x4e2239c4f10bcd 0x36cc49e46b581be 0x166c34d87310cba) (w 0x1b1624e84408cbb 0x2e9c34286bb0022 0x1cc432e893d0ec6 0x15f42f1465d8b36)) (q (w 0x6342888d048d77 0x10f2363ce730a5e 0x1b1c296815d02ae 0x4a42d486c79ce6) (w 0x1d2e10389a88e8f 0x108420d831f07e1 0x1aee27586ba8ec7 0x2f9a3c1c06b1d21)))) (q (q (q (w 0x2654122478f80d6 0x12c21b4245937a 0x18323cac5390a76 0x15bc5ee460d8d12) (w 0x1d1a3d3c5e10bbe 0xfd47dd47478d36 0x1f3e3eb87630cc2 0x1d8a3efc0450e2d)) (q (w 0x1d1a3b1c7d71e46 0x3d439047478432 0x13cc12e40f5820a 0x12d4258860484bb) (w 0x1444091852e8963 0x208600684408ffb 0x2186123824d157d 0x21c6243805508f9))) (q (q (w 0x352a43ac50b1bd5 0xcdc5c1488b846a 0x227e35e8f68911b 0x1f9a08ac0d70229) (w 0xa923f3c3b5041a 0x85442a48af8296 0x27e448d4855841a 0x22f610683b50842)) (q (w 0xd6a45fc3ef1bd1 0x1dec12d87490752 0x53c7a882851cae 0x1cac5728c3b06f2) (w 0x3b32142c33d0f56 0x14342a1477b810a 0x246e33b854291cb 0x60a49bcac70a3d))))) (q (q (q (q (w 0xf0c56c493f8212 0x1f2436a495f8afe 0x9fc5d549938686 0x211432c86f89363) (w 0xe943cb872b137a 0x26d635f833d06ba 0x22f231fc5cd0c7d 0x19e451549e78646)) (q (w 0x281e3398f4093f3 0x185430980610535 0x19ec3408be89427 0xd7454586da945b) (w 0x1b6e1e1810f0b0a 0x29260878d451711 0x36743738565128d 0x1b2446c86e6949b))) (q (q (w 0x29341f546e78b1e 0x19c433e86eb1c9e 0x76c0d381a918ea 0x87c36484951b5a) (w 0x163c2f385eb0456 0x1dbc28786e6834f 0x69c4b141a992ae 0x163c2f381a90032)) (q (w 0x3fc46db41a793ae 0x3b0a0d4c91d067a 0xc3420741db8452 0x69e2e281a687d7) (w 0x163e47e801911fd 0x39d22f3c6711d61 0x118c2a146e789b2 0x172467949d78b92)))) (q (q (q (w 0x258c00c8956949b 0xc6c00c8954949f 0x246e338891a8637 0x29345e68a3310b1) (w 0x255611d8705034e 0x1a9c519c5cb0a85 0x69c64e849710b2 0x39042424a5d8e0a)) (q (w 0x29866fd80110b92 0x1c140d38c9d14ba 0x29961158a4c94bb 0x2984220449d893a) (w 0x69c24e8c9d14ba 0x19ec5ef449d8e0a 0x12741158bcc94bb 0x69c00a800d0e0a))) (q (q (w 0x193437e449d8e0a 0x8429246fd8b7e 0x203c3b081070312 0x60a530c80513da) (w 0x392200ec187003a 0x1c82539c3bb075a 0x265c3ad8c3d003a 0x178253ec7b90f7a)) (q (w 0x1d5c40181870176 0x61a05dc14b1bfa 0x30f41be801d0fbe 0x13b440787ab0ec2) (w 0x1e4c05d85bb091e 0xeec1d683170f1a 0x52c696841b083e 0x13b40228e668177))))))))) (q (q (q (q (q (q (q (q (w 0xdf42dd801d030e 0x37f43ad89f3187a 0x1ee43de87c1132e 0x2ee0a58d2d0176) (w 0x60c0c4804318f5 0x1c3c376431799d6 0x1b2c1e78dda89db 0x10c0108438879f)) (q (w 0x60c0c485250a3e 0x10fc22085428fbf 0xfdc35f892e94ff 0x25446c28628925f) (w 0x18a60af89f91742 0x10b2557c3b70831 0x140c3cd4ac5977e 0x9245d94acf8b0a))) (q (q (w 0x235c35282c3049a 0x9362d08d9e8493 0xcf407e811102a5 0xb0e07e8ba882a7) (w 0x326256cc5991795 0xff43e44ae387f6 0x2bbe5b88d2e95d3 0x17aa517c6a5145d)) (q (w 0x16342f54af78966 0xc9c1078420960f 0x2c5e1078ca0961f 0x251a590c0450309) (w 0xedc6b64b2b8d4e 0x41c38e4b43867a 0xc243294b6381ee 0x110c5b2c6190c26)))) (q (q (q (w 0x2cac1248497087e 0x2d9e3498ad29657 0x110c42c861f191a 0x124c24b843d0936) (w 0x20325b4c6cf0492 0x24f418d4b718c3e 0x110421e8b69102a 0x126c24984971656)) (q (w 0x2d9c5b84b698492 0x10f4221831b16cf 0x126c24984971656 0x1b3c5b34b718492) (w 0x92421e84930886 0x1aa45568a3696cf 0x110c19d833d1036 0x279c5208c569037))) (q (q (w 0x92424d84970926 0x279c10b8c8c93cf 0x20542d480171036 0x2dc434a852b16ce) (w 0xd4c220843d0886 0x125c5b48e65053a 0x251c124849b0926 0xf0412c8f209037)) (q (w 0x1a544a349e79076 0x110421e852b155b 0x23427f4b678492 0x10f427fc47d0906) (w 0x9242498497087e 0x4e25b4c81b1002 0x14c45b4859d1e9a 0xd4c220843f087a))))) (q (q (q (q (w 0x2ab45b3881b1002 0x83c5c34aad8492 0x204c08483b7161e 0x2346b9881f105a) (w 0x120c27f8065011e 0x204418d881510b2 0x10f440d8801155a 0x125c24d8b2b087e)) (q (w 0x20aa18dc2490926 0x2d9218dc31b1726 0xc6c4a3449b8d4a 0x13fe16b8bfc8637) (w 0x12d413a802f0901 0x2006569860505c6 0x1e42409c64d13f9 0x14c240dcec71df6))) (q (q (w 0x39e46264aad825a 0x2cae1b9866f1876 0x26421c5c0750715 0x30aa577c50315de) (w 0xef410286d91572 0x2da62328cd496cf 0xd84334866d1645 0x8544c747e98fd2)) (q (w 0x29261e18a48931f 0x16ca591c57b0bc5 0xcbc5df403d807a 0x2dc61918aae8b67) (w 0x2e06778834d0591 0x1aac30984dd0a85 0x169c2ca800c8a87 0x2e1e35589d69707)))) (q (q (q (w 0x10aa5c4c6a319ad 0x39c0e84b8b93a6 0xf0c1b140e781be 0x14445c44b958202) (w 0x74c1cd81d89713 0xef410484208737 0x17162e28c74973b 0x2ab25d2c6931b51)) (q (w 0xbf477f4aad88aa 0x158e0538a850ac6 0x1ff2542c59d0bd1 0xf6c6de47fd8d46) (w 0x19c2568506974f 0x6240de852501b6 0x1d5453381830f1e 0x121a3aac1030ebe))) (q (q (w 0x273c35c4ba9810a 0x2eae0788ede939f 0x278a5d6c5bd1969 0x118c0064baf9a1a) (w 0x13545b44bc9993a 0x2da63098b650922 0x163c4848a35141d 0x2f2e22c8d788b1f)) (q (w 0x2b4a56bcad71429 0x2e843894bd788ae 0x13f4104885c8e27 0xec1fb8487083a) (w 0x2f4c45188f51132 0x1076041822502be 0x217401c82390329 0x20c1898327056e)))))) (q (q (q (q (q (w 0x21143e1841c97b3 0x2f6435f86330daa 0x24441188d3c883b 0x240c38988dd083a) (w 0x28a46b988f71742 0x8945ed441d9592 0x19347f3441d883a 0x189620e862497b3)) (q (w 0x2e725efc1191b91 0x37443e1885d06e2 0x24445ea8845197e 0x11b44158bdf1132) (w 0x2b2454e867516d2 0x1c0448586bf0c4a 0x107435c870711ee 0x10763528ba11206))) (q (q (w 0x163e485851b0b1d 0x163e2c78a9d11f9 0x33840b8816b14fd 0x20ae1fb88f48c4b) (w 0x143470189d71e21 0x28ca488c6a70d2a 0x1a9c2fc8b690d12 0x2446722891108d2)) (q (w 0x24464888e891205 0x1fa4ebc6751591 0x140c66d407f866e 0x20cc0ff4a338aee) (w 0x26c61a189b094ff 0x38257ac24f15e9 0x19b45bf81470502 0x1ade33a86b681c3)))) (q (q (q (w 0x24225f1c6a51192 0x2e844844be78e26 0x2ff615f8f6e97db 0xaac23284db1bca) (w 0x2a745f1867516d2 0x24245f686a51592 0x2eb25f3cbe711ba 0x22cc4c34bed874e)) (q (w 0x300e0d081fa9167 0x24245f38d731201 0x305632589fc97cf 0x16ce5e385b31275) (w 0x178a49dc35101dd 0x11ec2964bc78fa6 0x5cc10e81f8983f 0x2ee10980ba9863))) (q (q (w 0x112a472c6a711c9 0x16fc18b444b8f9a 0x10d23e6c57916f2 0xc2430c4b79804e) (w 0x194c35584690bee 0x315e0428d04988b 0x28a630c0ad1e21 0x11d46ae42e585ca)) (q (w 0xd3c0b6838698eb 0x4842994c7d8d5e 0x14ce34f84530a22 0x27da536c12914d9) (w 0x37c21f49f78266 0x23064728d811182 0xffa0d2c1a51859 0xbec7808a310776))))) (q (q (q (q (w 0x1ed435f86fb13fa 0x16545ad46fb8fae 0x14ac75085668f6b 0x2d6e2ca8ff291cb) (w 0x2d1a63fcbbf0855 0x2d1e1978af9177e 0x324634f845b1915 0x143469c88c11171)) (q (w 0x230635f895e9173 0x43c4afcac71601 0x20144f6880f0e56 0x32561868652958f) (w 0x170c76384af0fad 0x27f437c86d50dae 0x1cac4de88451c8e 0x2752257c6bf0f2e))) (q (q (w 0x16f41224c9982c2 0xe5c16c86e0848b 0x327627c838a8dc3 0x86c57c84031dc1) (w 0x215e10688569943 0x329611a859d1b49 0x32b6356846d1dd9 0x3162658cc950c29)) (q (w 0x3ac6074cb5872e 0x3ae35080e5196a 0xe8c62c80df181d 0x1ab4075868f073a) (w 0x3ae35083470bee 0x9bc30382e71681 0x1a842fb82950592 0xe1a14ac0eb0026)))) (q (q (q (w 0x1ab414a834701be 0x181c173836e8d1f 0xb22173c6a104de 0x185434782e71812) (w 0x1ab400980eb052a 0x32b2009c3470bee 0x125c5b240eb8bee 0x17dc35680eb087e)) (q (w 0x9242fb85650026 0x182c5cb843c8027 0x3ac139831a81d7 0x11d477640eb8d42) (w 0x4c418d42958d5a 0x3da4539443d823e 0x1f0c764884f0832 0x1afc3fa87ef15e6))) (q (q (w 0x125e1908b9c887f 0x2f6c347c11d0635 0x2ea413a4a73831e 0xb561c682d4973b) (w 0x2ea63c780af0e2d 0x9cc1b5834b0635 0xdf262cc3670d42 0x2d2c38b81171642)) (q (w 0xb3c36a474d8e9a 0x27f2167c3bb0832 0x1482590c98705f6 0x166442c4cb59a4e) (w 0x2d4420c4cb98b1a 0xdf25a8c3f7077a 0x2716281814b138a 0x28ea661c19f03f5))))))) (q (q (q (q (q (q (w 0x4d44fb4a3b8d46 0x6961a881a493ef 0x184a316c6990c59 0x100c1e746138d4a) (w 0x1ed628787b4879f 0x8fa62dc22318b5 0x11bc2a1423f8d2a 0x189635586248a87)) (q (w 0xb52618c4071861 0x17dc51742d58c46 0x2d1e1198b46945f 0x22ea2aac3210aa9) (w 0x40c56744d789ae 0x2b3e3528b689177 0x1bea0a9c87f02a5 0x42448546fb9906))) (q (q (w 0xb7c0ec487f9122 0x3cf216fcf070736 0x31b45bc439b9ea6 0x1e52485c51d0a3e) (w 0x3b244854b699906 0x2de6006831a9217 0x1b5a636c1a1033a 0x2cca2a8c6c10aa2)) (q (w 0x2c12360c2130296 0xedc19e8e0707e2 0x14740138e3b0e3a 0x20140a7814d13da) (w 0x140c65d8cdb1666 0x5e478643f18aee 0x272e1e189ca9977 0xde266bc4570c15)))) (q (q (q (w 0x32721c7c38f071a 0x2640eb4c9d8136 0x336620489d3177e 0x3f6a670c1211b45) (w 0x1b94764806b020e 0xb3c5184ce3886e 0x1fbc3e1899f1d92 0xa046718d2f0fea)) (q (w 0xdf42e185c104fe 0x52c28183f7120e 0x1ac0838184859f 0x172c57b8bce99c7) (w 0x116c728860a95ef 0x7ea5e7c69f04d6 0x1e840ce81d10dc2 0x2c1e2e38b0699e3))) (q (q (w 0x172c50784691235 0x43c41b8b149237 0x8ec11889331156 0x3e5a507c33d0402) (w 0x22ac118819502ae 0x2734078810f10fe 0x23cc34a89591452 0x5dc23b8f3c90ff)) (q (w 0x32c479e44778016 0x1eac4db4cb18522 0x2dd457787f5082a 0x117c658891f1a5e) (w 0x19d43388ccf1f3a 0x35cc49986930cf2 0x1a544ac85031452 0x10540048476882b))))) (q (q (q (q (w 0x25940bc867911b6 0x28940b4891e882b 0x295c4f685210c06 0x21c0c288150eb2) (w 0x140c20a806500f6 0x2564349897712ca 0x105648d8a290d2a 0x23c30d8e851029)) (q (w 0x295c1ae88371a7a 0x189c1fb87a3141e 0x1a4c51489cd067a 0x17544e7869512b2) (w 0x11dc7e5891e88ef 0x224433c86750ce2 0x1056479887f082a 0x3f1c56744779b8e))) (q (q (w 0x1a4c33a85d5139e 0x1a544ac85031452 0x11dc4b28e39123e 0x238a20ac8f3082a) (w 0x38e448f44778282 0x259421888910296 0x19dc20a814108ee 0x3cc220acac911e6)) (q (w 0xc9c51042398472 0x16746a54431841e 0x2e7c5b7841488ef 0x28a435944158d4a) (w 0x186e2ce8d488c07 0x1ace0d085910acd 0x2056287858d11b1 0x75c0fb855f0b59)))) (q (q (q (w 0x20de1a78b0c8b5b 0x224410884ef0601 0x2594046808f10de 0x50432d8e6b18ee) (w 0xe6c6c284010662 0x236c14889f91e7a 0x2602180c41512de 0x2e844bb439b882a)) (q (w 0x100647989810c3e 0x1cac0c282a11449 0x262458f87f50ec2 0xcf4281814b0212) (w 0x26240a08dd68543 0x16f42f08803132a 0x10041cd896f0446 0x1ae4448839b0e1a))) (q (q (w 0xec7e8465b9302 0x8844518dd71d0a 0x21bc0448485090e 0x25bc32d84e509de) (w 0x22620088910736 0x8861008bd31e15 0xe4499807f10dd 0x22ac09f820d0416)) (q (w 0x228c6eb8e850442 0x22440448201011e 0xe6c4b7840106a6 0x3d8c3e3407f8a36) (w 0x15d43e087628113 0x1e6c3af85bb07ea 0x52c4d48e63133a 0x42410987d50a06)))))) (q (q (q (q (q (w 0x247c3868a36827f 0x25244be8933027e 0x1a4c03f839b12de 0x38ba110c98112ee) (w 0x398c108886f011a 0x167c1bd827d0b7a 0xc0448f833d0296 0x25bc4a4897d0442)) (q (w 0x42420089810736 0xe9c446422180fe 0x8441f785ed10de 0x52c73189231312) (w 0x25bc2de8301123e 0x88403f81090736 0x1d5a110c9810802 0x38e40a0893f116a))) (q (q (w 0x24cc109813f123e 0x25bc4a4897d0442 0x1fc20089810736 0x4fe5d8898080ff) (w 0x1c3435c407f80fe 0x113c7a486048443 0x1c8473887a68603 0x25ba1facc4d0e2e)) (q (w 0x19dc709439b8736 0x17b60b28dc28803 0x62232dc3471501 0x2c8a3b1c1830f06) (w 0x16ec2db848f17ba 0x4a40ca47839c96 0x1f1e2de8b208f4f 0xc6a3eac46d1999)))) (q (q (q (w 0x64c5e98e8500be 0x21fe2de890690df 0x52c4cc8ecf1389 0x1e0c0228c9e911b) (w 0x22463c687930e2e 0x22ae1d683431ad9 0xa0c75a86e51a51 0x41c44688910632)) (q (w 0x1e6c5a285bb01ee 0x15dc28188bb07e2 0x52c10988ab0176 0x27cc53e87828177) (w 0x291c3e0828307e3 0x84c0a583191d6a 0x52c1f887c08507 0x7405d874c87e3))) (q (q (w 0x203c3d587611876 0x1e343c983bd0f06 0x22ac3898ebf0836 0x23d4141814b0426) (w 0x23e42c78be711ee 0x3b41f840bb920a 0x84c05d87b90f7a 0x23dc2c788f9120a)) (q (w 0x2ee47a814b17ce 0x45a076c14b035d 0x60c0228047138a 0x4002814b030e) (w 0xde40268b98800b 0x1d5c4cb899506fa 0xef415e874f000a 0x3afc20f841b0632))))) (q (q (q (q (w 0x160a588ab01da 0x3afc20f83191d89 0x1d7c4cb87c106fa 0x23dc45589050eae) (w 0x1cca023c58f17ce 0x29fa026c3270632 0x1c5c3348ec90ff6 0x30ec1bc8b2b0996)) (q (w 0x265c6fe89ed133e 0x13420f87b90f76 0x60c0c388ab11f2 0x24140028047003a) (w 0xef447a814b0e26 0x163c5f388f70776 0x26545cc837881db 0x13420f4117932e))) (q (q (w 0x22ac07681170f72 0x14023801d030e 0x23d40a58713120a 0x163c5f388f70776) (w 0x132c2a8848e803b 0x37f408b899f0c72 0x1ee43dd8a7d1636 0x746b6841b0cd2)) (q (w 0x163c47c8905000a 0x23d40a58be711ee 0x14f422f8a22800b 0x11dc47e8503087e) (w 0x241403989070b6a 0x237447a814b11f2 0x2ec480858f0e26 0x2264107885d0402)))) (q (q (q (w 0x2f9c47b8005040a 0x241c21f853c803b 0x8fa023c14b0a06 0x11c47e859d13ee) (w 0x23427e848508be 0x237447a88f9120a 0x2ec480858f0e26 0x81444c820f10ba)) (q (w 0x745f388f7000a 0x164463080d0803b 0x7412685e90626 0x1c4c46e808d09fa) (w 0x217410080bb1202 0x141028899041e 0x241c2da8be711ee 0x163c47a8be711ee))) (q (q (w 0x14e422f8b64800b 0x187c5cf8902803b 0x107443c80050d52 0x19d433c8fc8808f) (w 0x13635482911456 0x21e4002804711ba 0x1344154005883a 0x160028be711ee)) (q (w 0x16002871311b9 0x2df2023c58516a1 0x244447f40bb8b0a 0x150c5b24005800a) (w 0x11ac0458ea281db 0x8fe5d48e70835f 0x1ee43e089f30489 0xb5c01c827a848b)))))))) (q (q (q (q (q (q (w 0x231c15582b50566 0xaf636782208507 0x165f3858f000a 0x2b4a16bc6991a25) (w 0x282a1f8c605097a 0x1294369441d8ce2 0x2fe221fc57b0bb6 0x1448442e985d2)) (q (w 0x11de34a852e800b 0x12252c10f1b25 0xf6c00245518fda 0x12a625484aa87b7) (w 0x12ae33b867f0e45 0x129625285851545 0x20320aec15d1f31 0x67c0ce82c90ac6))) (q (q (w 0x57410d88cf1436 0x362448c458f8132 0x233c4e98f3b1256 0x143c1cc80ee8b77) (w 0x29c64682c9101a 0x233c0fa80ad0156 0x1ed41ce82c88733 0x2b40f780ab191a)) (q (w 0x7be04d8099119e 0xe764b5816f1019 0x2be4188827d1d1d 0x5ec4958bbf079a) (w 0x28c2389c8cf132a 0x1b5421f850905a6 0xd6c35f8b1f190a 0x144bb827d067a)))) (q (q (q (w 0xf3457c82ed0622 0x25c45df83d907c2 0x20e41d38941119e 0xb4e38988030f2e) (w 0xb4c4958d431c19 0x140423b897485a7 0xb4a1e6cacb0a76 0x143c64684c509ba)) (q (w 0xf34426897508ee 0x5744448141039e 0x7ec2da839d1232 0x25c0e4839903de) (w 0x26c0e1821b0132 0x171c2e68c8c85a7 0x5c40b5880c879b 0x259c169895d087f))) (q (q (w 0xe640f781fb079a 0x25c04d80990436 0x32320f7c1c30392 0x3232169c5d10b9e) (w 0x143c2888441052e 0x25d423b867f0d12 0x26cc6b64297919e 0xe661098d430b7a)) (q (w 0x3cec1cb8297081d 0x7240e781ef13a6 0x25c04d8099119e 0x31606284e28393) (w 0x11c4182830d00c6 0x6840b8801103fa 0x86c50e81d5101a 0xb4c05581c9012e))))) (q (q (q (q (w 0x10fc0fb41ef8136 0x86c16981ef038a 0x7be05580970136 0x222414bc87f1231) (w 0x7dc207c15d073a 0x16740e2897712ce 0xc4c71b41c58b52 0x366a21fcca91d7a)) (q (w 0x10fc4b3447189ea 0x174444891908e2 0x78c0ae839d00a2 0x71450e880d0022) (w 0x25c0e4821b0156 0x3120f1c1a10136 0x134406840c580aa 0xc3417f80c500c6))) (q (q (w 0x440f181fd060a 0x28740ea880d0342 0x25c04d821b038a 0x7bc4ae80ab0392) (w 0x222421f8918838b 0xbf42b1858f073a 0x2ac04b821b05fe 0x2eda0f1c96712ba)) (q (w 0x14c188443f8b2a 0x7ac0f285630186 0x2f8414b41e58156 0x1c406180531112) (w 0x30c0f180d08187 0x7940ea85a912ee 0x259c0f7895d0156 0x323426984dd079a)))) (q (q (q (w 0x26c10d81c9087e 0x5746b240c3838a 0x16a44bb887f1112 0x20344b58a1d1232) (w 0x7141e689670186 0x26c10d81ef12ba 0x326a061c1c9012e 0x222443f895d034a)) (q (w 0x7dc79d815d1232 0x6960cf88cf1986 0x246443f8d651111 0x7164678f3b03e2) (w 0x25740e2840f03e9 0x25dc4b381a505a6 0x67c0ea85a90b3a 0x26446780c30592))) (q (q (w 0x10fc64680ad012e 0x30e04d821b0392 0x10ac19b829b0c39 0x18720d2ce77058a) (w 0x7d41ce81a500ba 0x86c0cf8a2d1cee 0x13ac4188b1e834b 0x35c4002833d1c02)) (q (w 0x200c1fd85db12ea 0x1afc74788b31072 0x57407489771112 0x7d42b485a90282) (w 0x25ac0ce8a1d1232 0xc4413e8053101a 0xb2457c82ed01a2 0x13644b3895d034a)))))) (q (q (q (q (w 0xf3416984dd09a6 0x25c4a089710b6a 0x10fc64680ad098a 0x274c04d821b0392) (w 0x233c04c80c31256 0x17426b80d0834b 0x6740e2c80d00a2 0x330c0fd81fd15f2)) (q (w 0x30c49589d3034a 0x233c21f8c8d015a 0x25c04d80990436 0x72421540c38392) (w 0xe7448c82a51256 0x4d400283cd12ce 0xb4c4ae81f50282 0x48440680a703f6))) (q (q (w 0x30c0df821b012e 0x39dc59341a58136 0x24ac0d28af9145a 0x259c4ae8919054a) (w 0xb4c0a0839d00be 0x233c0fd81f5079a 0x6fc0e4809b0436 0x20340538135000a)) (q (w 0x69604b80c30242 0xb4c4b38ca912b9 0x17a44b341c9879a 0x7dc0b8895d1952) (w 0x86c18980c70392 0x22240df81cb0136 0x48440680a70252 0x274c49580970186)))) (q (q (q (w 0x233c0d28f3b1232 0x13f44b340c78132 0x1eac579885102f6 0x26dc4ae80cd0f52) (w 0x7dc0a0817100a2 0x4a444481bf0436 0x20340538135000a 0xfbc04b80c30242)) (q (w 0x3cec48c89d31256 0x31c04c88cf034a 0x259c457895c818f 0x246406383cd05a6) (w 0x6944e98f3b1256 0x4a409a8889000a 0x26c04c88cf0186 0xf6425f82768187))) (q (q (w 0x3cac360892b018f 0x233c0a58bbd01e2 0x644bb85770a06 0x31c79540cd82f2) (w 0x3282063c8cf01e2 0x2fbc5df40c18182 0x304215821b0386 0x16d410d8bbd0282)) (q (w 0x15dc04c88cf1e76 0xf344b3801912ee 0xb4c4ae80c312a2 0x24640bc80c70136) (w 0x259c169895d019a 0x25442da809b079a 0x30604c80970186 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1474612),(3,1805979735667294212),(6,119860593524869),(7,8302021209458690121872),(8,119860593524871),(9,15369429173),(10,119860593524883),(11,702641815212294172),(12,16979255381),(14,103372234393061831329112146),(17,123709823770784),(21,66497856775238581711192197),(25,8117414157133615939717),(26,1139509671972495385),(27,421967749017621098016838501415330152333316),(30,120960574595205),(35,4612068860133533679645),(38,16711606441),(43,8191210140627507470471),(45,67102725657544451289251975),(52,10330469431197724491796),(63,138546787311701),(68,9445602253386978402457),(73,114362498097287),(78,124825059254939726519672836),(79,14906410421716555046944),(87,10330568516987066195975),(88,837764099563708551),(91,499938592508919812),(93,37782068102216657152507933),(96,564568062649727278247930789913),(97,8412674650653580173412),(98,589326561720434769307691458695),(102,310366100218470408540273252884088910962713),(109,12544200348019135275027),(110,75566055071188231870718099),(112,3062407236757427003399),(115,6936696433976968110220),(117,69219342060625074274320518),(118,1108009767577206982),(122,15089733919008555704326),(125,841892317728794067319516471316),(133,11363649242107862032389),(134,1860087262558822487),(137,436899745752399889),(138,25388475337674377253666820),(139,15237402456538739040278),(159,16912449588),(168,932333093527847048),(169,6287759928510736227634058669236230),(174,1026904837814517860),(190,130856783569041),(204,1013415480079679516),(209,9224371956933029240979),(211,1153060607929049303),(212,74960115813791545119973398),(213,188022595969046),(215,64987105338097116107686033),(226,170628765431703632844339207848414052475756991420072036),(227,1121496924475826239),(237,1153045214564941969),(240,68007870329103000978653317),(255,462804790350093481308189430282135533568004),(267,76473007717332334281031812),(272,138555177042112),(284,1013402835159777425),(286,139100301754455),(287,3122248623636678210952499758036985970612707346),(288,14429659283),(289,9445746396615620960409),(290,1445708812538994720),(292,163),(293,135252212474006),(294,1013431975707672733),(302,932341890627543176),(303,10773348927599370608644),(310,99517413433477),(312,58829375520818),(314,810742502202318980),(316,1026919682362613892),(317,1026919682631049348),(321,616563056158067638867231572065),(322,589386673826748360339209544126256732553256),(323,1139547059931316288),(330,124259243843719),(332,1540282755446136851),(333,819750800968704134),(335,1072075721353374567144484126761),(336,28412966877248819520938009),(337,139103590449316),(338,3579060199205053571094),(341,136902553690209),(344,76472675441733133644497041),(350,136904231616637),(353,14647097636781151133702),(355,136354543165644),(356,102266259734690),(359,28317988185936561297284965195761011038804464836626),(361,1026943325017047140),(362,32945590051500394952376348),(363,9335178527112722612397),(367,5111711971772587440219856609452180),(370,918838238302544004),(371,8449626698792509481108),(372,130302598029444),(375,1720545485649223727),(376,14899929298),(377,210014908588079),(380,1216014784571498502),(384,9003042556543501910152),(387,999899734335553686),(389,3136189716049103593478),(391,106690655276233193636855816),(394,1842030526073356337),(395,56497869158021764166160151371535556628),(397,9798992004),(404,1121531562178642004),(427,1396146124611772457),(428,1866130252360779871084523250941964),(435,103366241058964),(440,92368640942129),(447,6247705145133938837241673724141572),(448,104465886920854),(452,2892057),(453,936836693155217543),(455,1396149423549374486),(456,170982246170686),(458,155039394127890),(460,240186664156296377263158665238),(461,16912449632),(464,67102467358087024095707278),(466,2398346975800010866708),(483,11363433067675876753413),(485,8449478080004202184840),(486,1026944425065545828),(487,1139516821147631763),(489,1139514621721690274),(490,1139514621251829917),(493,139101174472756),(495,7870337527507329603326250598998020),(501,1076465876877131958),(502,113260906021007),(504,9298258017367942209732),(505,633901772974222057192153088024),(506,32154218092819401747196446038640175946032054583300),(508,869295344940499094),(512,116010624778388),(521,28412155116929533650141204),(522,138555177050236),(523,1787984032748314628),(526,1112510068535476429),(536,1441187618577653777),(537,1076480171736342663),(538,32040223973969267557703684),(539,3911115110478942625798),(540,32039670540121858879045636),(541,26374602851),(542,99516339626118),(543,8080633274370245238932),(544,950348591616016516),(545,124804368744580),(549,1824012829767278596),(552,13758505093),(558,1026937276964839556),(560,179225630400518),(568,557135586046667262227242877063),(569,1153045214564942031),(583,15053020595190753755202),(585,923326993851793540),(587,11806479192864413949969),(589,136904365949126),(590,9335065929424517562561),(593,139102919499972),(594,4612068857384754651165),(596,1711436586065436741),(597,950360138837049492),(599,6267574085787558647063809985314860),(600,1099004218328096973),(603,125359158239381),(605,959367338091946117),(609,1139536613564719249),(611,1062184593820167800035664404501),(612,14094897806459651350560),(614,2251609936497299083896645445173292),(621,16040648878),(623,84122774044726),(630,76473708738658527365038268),(639,9003042556542897758381),(643,3689691126247949647876),(652,125359359328352),(662,120960574849172),(665,1031445275242373267),(666,1130537661654278292),(673,124259244064975),(674,122060220711062),(675,122060220588179),(676,1121520566459089064),(677,123709488226454),(680,869298643609600052),(681,619044981234851520566003335322),(682,2398355975300804952081),(683,1139547059999383758),(685,116011228913830),(686,124826092304153396034289690),(690,125909249466501),(705,123709689569413),(708,15200572009439448866836),(709,168797668150216573936684183442075429158916),(711,2542589881193955132828947582692596848054534244),(719,6308091860250353609142682482032660),(726,343041848540563921151122663058858549821580),(728,1135030266232471708),(729,77378373722796522057474193),(732,14610298741271156064322),(733,945855105833179487905034018903),(738,1108009218089869462),(755,134702926586022),(758,118208238657671),(762,27112800355),(768,563003285574426694),(769,1153058410314301492),(772,129757741613220),(774,9003074083390563582116),(775,3456759802112509794809503356636015011421011972),(777,136905171419334),(779,15973531814),(781,123709353599109),(786,122060220416132),(787,1396198901975277621),(788,1121512867729973332),(789,1135037411916849288),(790,139103590695117),(791,959372834039341206),(794,32946955232168386186657838),(795,19647258322155502548688904),(798,309521885785468468857410125844),(799,1013430876330262673),(802,125358554021972),(803,130307430383788),(804,138554371571884),(809,16040706222),(812,114852565098908380782043185),(813,968374537346662550),(814,5192923325414011220622115417260184),(815,12987007780782785044512),(816,14905446628856040898589),(818,309517654471344368206515503124),(821,135255097942151),(823,1491011),(839,959350843269759108),(846,1139548711078764750),(856,9445872513898264404125),(857,9224385468831423414429),(858,6641530511650326749316),(859,16712122595),(860,2097401),(861,1585320400316006429),(865,1711436585125814331),(866,65894242622850078675615876),(867,73752592523240603670225044),(876,1711436585126035516),(877,37783433354946639397535773),(878,14020088505352482988085),(879,999917328065151126),(880,105016045478050),(881,14905446626656480772125),(882,351319804805693444),(883,8228238765904430227589),(886,1153060608667254972),(888,11363577188362718978073),(889,9002826355171669549204),(893,7748189982017836973216184903639094),(894,210013231112254),(904,1751936540138848260),(906,1769950938648330244),(907,1787965337157812228),(908,4612100396326377136148),(909,1585320401457127441),(910,1823994134176776196),(911,3318039),(912,1842008532686258180),(913,9076897063191639670932),(914,15385147558008749203476),(915,1108007568553975958),(916,29319845718413225780183072),(917,3547445),(918,1031448574247477381),(919,19948751844240868136501252),(920,1031444175731146949),(922,3318025),(923,77380587606841232384024780),(926,3350797),(929,3481873),(930,3547409),(931,1139527814586015897),(932,1769972931565568044),(933,84628386433217747979804692),(936,2629943),(937,136349710696585),(938,8701401335782853755795872046882841),(941,3449113),(943,3514649),(944,3547417),(945,1012719580152844817852717539348),(946,3219739),(951,16980549716),(952,3547421),(953,8265082710607388680327),(955,3252517),(957,117108257243269),(958,77380587539282836839481501),(959,1116971878934913049),(961,1010265462141159845005101645856),(962,66498779337645340180627590),(963,3547433),(964,2150173130585465956269840052797468),(965,14499618272979467206722),(966,1783483730447679532),(967,10330361346456203501573),(968,1819512527466643500),(969,1842030525603495980),(970,846783026873813153362249105484),(972,1873533183275270176),(973,27808430166941764950343700),(975,51177427936563469212387987540404125700),(976,999887088206897294),(978,3137847),(979,959354692097482888),(981,3547447),(982,7748456756011550802067),(983,307041168638452088749129244700),(987,16711606453),(993,3547457),(994,16913375373),(995,1720443783642538031),(996,37782953658532082238308398),(997,436900845264027665),(998,479174070493839378320782074830749304037396),(999,53171269989667405922270528087676682269),(1000,3252551),(1001,1589788262325731348),(1002,13959831687),(1003,14942340130748496445506),(1004,26643038307),(1005,14610298737421724516418),(1006,27381235811),(1007,56497869158019043824780075127055523860),(1008,1878068121400131634),(1010,2793793),(1011,29318849481636657039179805),(1012,37782326446705681499455508),(1016,4612122915425703477313),(1017,86321931665556),(1019,1945622115810689074),(1020,1062975419295572101),(1021,119688268305299409180672066),(1022,120960574726291),(1024,5111771404078734205488185505808549),(1027,1107989974220185750),(1029,16712122549),(1030,1026900988382969956),(1032,954843394345042004),(1033,210015110283343),(1034,125909182669013),(1035,9150521906049991196817),(1037,122115601570983102653087788),(1038,9187302803108221173913),(1039,684627416702812184),(1040,65894242622850079749456006),(1041,3481969),(1042,1008886589873487968),(1044,1860053722890649650),(1046,657604719426961424),(1047,1153060604975915181),(1049,1711436586065633372),(1050,9335065928322052685958),(1051,1121500773102067859),(1053,1711436586065240109),(1054,125908377272456),(1059,136354543050768),(1060,73752887527039391577047177),(1066,702640713217089569),(1067,4612235510914549817373),(1068,136354073264332),(1072,15369674915),(1073,11843372695856515293204),(1079,896304297314295944),(1080,13960249479),(1081,549702807839382182799021940878),(1082,1540282755445891091),(1087,4612122915424361177113),(1088,37782068102212808392048669),(1093,1013431976714281105),(1097,123707340300436),(1098,1139547059461554240),(1103,210023565738031),(1105,92919471218836),(1110,19647332235236435579551764),(1112,1139534415213011092),(1113,4612109404625277739030),(1115,77380587633871626778149068),(1116,9187478468785342161058),(1118,250093206785087918140614320157),(1119,100617260679231),(1120,4612122919271846379549),(1122,140752589652113),(1123,1026937276561793160),(1124,136905171419233),(1126,12282380463),(1128,1932061834005872648),(1129,1387141674538803220),(1130,1031424932129906845),(1132,125908847075538),(1137,1121520016703504534),(1138,340322912878049595222002457726033773895814),(1143,29319919527907518755242016),(1149,9002835366219214913669),(1155,4612109404625479065625),(1157,4650222659586080175621638772194707298239266894),(1159,1139536611954204808),(1168,4058720597062372016160),(1175,4612140917727907209264),(1178,15237834854881672486934),(1179,102770058275970783923052564),(1180,125908377272518),(1181,7748474768760792842387),(1182,1139534415078768836),(1183,10330559516384881221654),(1185,1098981675319574661),(1187,136349240836228),(1189,3579051200253008257049),(1193,945889562248423569864027463742),(1194,1139534415212847257),(1199,841892317581220102634742194196),(1200,118211594346631),(1205,117110270566547),(1209,1139531666433941652),(1213,10330568516986596392967),(1215,983009018435182895615164186628),(1217,115465033769529702011428886),(1218,846776247090651269),(1219,210015110283326),(1220,1540282755446382614),(1221,210013029818430),(1222,27808430103891370167156756),(1223,11806353092076122742801),(1224,11363577188362450542617),(1225,63140865403068533716297291064681062446),(1226,3383639),(1227,3383607),(1229,18740379584583234373206036),(1230,25691961310803128658108438),(1231,3416445),(1232,37782916796576829731733536),(1233,37783433354953239219109920),(1234,37783433323428041827393568),(1235,1860039978256883737),(1237,66498779238544706290983045),(1238,8191286718314249896081),(1239,1589822349669490710),(1240,2150098842696874520912291057254404),(1242,37781330218942909888503828),(1243,1396149973036736534),(1244,864796143829500051),(1245,12544348973408069525524),(1246,3383679),(1247,37782510945686460199043127),(1248,4612122919272450531357),(1249,6936791011218812985484),(1250,26297272838396777641328665),(1251,1098995421160833157),(1252,118211795656837),(1253,11363757328498918924313),(1254,16443154556),(1256,123705327009928),(1257,106115691282594),(1258,106113140965512),(1259,2040035),(1260,16980582625),(1261,125908847091925),(1262,136350247157824),(1263,2531613),(1264,125357210992681),(1265,4501501003276764282912),(1266,135254628819094),(1267,14020912673430744506413),(1268,3449141),(1269,689133215487361088),(1270,3416405),(1271,29319919527918515348176916),(1272,139102516584605),(1273,3514721),(1274,779215654804922503),(1277,14430126230),(1278,210015110414430),(1279,3449173),(1280,1866192158128120523177374324523020),(1281,1153027620096893081),(1282,968382783818088601),(1283,1103486374928408733),(1284,9445872512250003554485),(1286,210015110414398),(1288,122060220317831),(1289,9076870065233442750632),(1290,1720443783441031223),(1291,3137857),(1292,4058707070319363227680),(1294,8117526762517664342163),(1295,120960574922900),(1296,1441187618577842208),(1298,11363577185613537116185),(1299,9150544413602230616196),(1301,16712106167),(1302,1112493574183149725),(1303,136904567013542),(1304,262470492037476332793191841836),(1305,37782510954693660795731988),(1306,16980549684),(1308,1098981675319402643),(1309,117110606307475),(1310,968383332164452484),(1311,1117016417478754461),(1312,16980582593),(1313,9445872513898734166197),(1314,56494056015493839418056447216622551044),(1316,4612068869479248314397),(1317,9445872513898734067869),(1318,1153045214095073440),(1319,139104865665236),(1320,1139527817807241364),(1321,13758939272),(1322,105015844151461),(1323,3416373),(1324,1153060607593439420),(1325,2793781),(1326,138003139313814),(1327,135254360342663),(1328,13023815693936053395461),(1329,100617059377302),(1330,1153045214095073473),(1331,3514709),(1332,1873550777609060432),(1333,1153060607593250925),(1334,8301994186211859808392),(1335,1153027619761283225),(1336,116010759012502),(1337,959354691829022854),(1338,9335052421375286984858),(1339,7010483406423381401742),(1340,15384967400829514850324),(1341,7449665575),(1345,118208439959606),(1346,8302034749398522790045),(1347,125906363752623),(1348,2398346975799809458208),(1349,3121461),(1350,37783433305389451108917273),(1351,4612122897831369613337),(1352,1391681012522254396),(1353,30527775292244086355132436),(1354,11806353092076122857501),(1355,2398346975800010735636),(1356,1711436584387518493),(1357,16712122581),(1358,2040021),(1359,117111746961556),(1360,720660063086346385),(1362,208915598639164),(1363,1711436584656052277),(1364,4612235516961863745596),(1365,3121463),(1366,1098995421160874117),(1367,11806479192865823432752),(1368,28412966863738020437499911),(1369,1013430876867526816),(1370,1715922041267961924),(1371,19647258394216945212899348),(1372,3121473),(1373,4612100385331395133472),(1374,720662262310830213),(1375,125909249728676),(1376,846776246285287571),(1377,1540284404713799750),(1378,77378373754328316653076637),(1379,13023838211936069525533),(1380,2040052),(1381,3449175),(1382,1540353673946349590),(1383,1121521666709160134),(1384,1711498158918287452),(1385,9298258017367942070468),(1386,68725181423645),(1387,4612109407374258176055),(1388,1153045213960839328),(1389,9298190461723391656069),(1390,1387141674270367780),(1391,140752589545625),(1392,139102919516317),(1393,210014103363639),(1394,1396149973036736550),(1395,4501442454832206561312),(1396,309517956370694817696558039095),(1397,4612122915425703395350),(1398,138555176779873),(1399,26297272838395678129823769),(1400,11806479192864883712025),(1401,3514711),(1402,6936768500366360551461),(1403,1153045214095057056),(1404,869296994543485073),(1405,208915598712924),(1406,1396151622304178214),(1407,16980582646),(1408,12544222866021097578525),(1409,17181909236),(1410,29319919527907518889558048),(1411,1153045214363558048),(1412,140754200477925),(1413,307041168638461097597651427356),(1415,1441187618913198097),(1416,4612235510912603635741),(1417,1153027618351849617),(1418,19647332235247982129446932),(1419,10330469437794794242065),(1420,1544788004811014176),(1421,37783433354935644885319712),(1422,37783433354935644281241632),(1423,28412966863738020437475350),(1424,210015110283311),(1426,1711436586065338413),(1428,1153027619291414685),(1430,77378373754332164943773841),(1431,7859128224801036189853),(1432,250083535194063555421043630100),(1433,29319919527919614859411478),(1434,37783433354950489835864084),(1435,4949474988139360190908788021829652),(1436,549700692219197857197966205078),(1437,10330613552982870114321),(1438,4612100396326712680473),(1439,1531305793096949828),(1440,1098981675453816996),(1441,37781330218940160975044630),(1443,66498041319243261519470732),(1444,12544348967910376710169),(1445,14647012062339038109700),(1446,37783433354950489835978772),(1447,15200680126069894455316),(1449,76472122102460217629556876),(1450,851279847053607069),(1451,3579091735398031007769),(1452,1711436584052219964),(1453,8080633258976881049740),(1454,1098977826827509908),(1455,11363577184513824161817),(1456,1860038327513047062),(1457,14942245541958624911366),(1458,135255098507462),(1459,37782916774043985570406425),(1460,945889556640000838475486707788),(1461,1400670067352027156),(1462,136348636086288),(1464,11806479192865823432745),(1465,26297162157928485549711380),(1467,1540284404713824326),(1468,981897982155833478),(1469,26297162157928486757777430),(1470,4612100385331260874784),(1471,10330424401798990340103),(1472,74356059173766546995822742),(1473,995412629462950021),(1474,1116972981131706408),(1475,123709488251087),(1476,117111143178387),(1477,7121289985950399873184),(1478,3579082729299630407712),(1479,2072825),(1480,62870636653085369849487502),(1481,2039989),(1482,11363757328497979400217),(1483,1031448573777313925),(1485,19647258394216945212899336),(1486,62871374554380113431273625),(1487,16712122597),(1488,2040037),(1489,15790975927630359339028),(1490,136904567193764),(1491,1067465274826399925),(1493,93092785694959711948185629),(1494,4612122918174616682528),(1495,33249039131141550303870998),(1497,135255098245286),(1498,1108009218089869510),(1500,118210789040275),(1501,84122707042440),(1502,3468402264857574031380),(1503,869298643609600157),(1504,1153027619626958993),(1505,4612122914324513988628),(1506,91819959591047),(1507,29319845686869884097708052),(1508,981902929958592674),(1509,1031448024021835924),(1510,1153060607928934560),(1511,8449599694786327117957),(1512,9445746396066401747101),(1513,87971467567237),(1514,1711436586065633340),(1515,9298258017367942070405),(1516,2535576055185145854442073225543724),(1517,87971199107205),(1518,15053020599039849799746),(1519,1013396238090027155),(1521,16712056929),(1522,123314344747336099095494722),(1524,9224227824150620029085),(1525,103366240837765),(1526,6973432263148120498208),(1528,9003042556540749947013),(1529,124807187701924),(1530,124806717800596),(1531,125354794885148),(1533,15369691302),(1534,8412526042313250906278),(1535,100617260548231),(1536,8301827554674377605256),(1537,8191340761509778399374),(1538,14020088513048594579485),(1539,1031423832416747653),(1540,1108016912255041711),(1541,1107986125795221654),(1542,104465887019183),(1543,104465887043734),(1544,13959757959),(1545,9445602261084432236694),(1546,210022760947806),(1547,864788446912512165),(1548,1071978770998018193),(1549,6494006103054195196039),(1550,1139534415078768788),(1551,990909030036832393),(1552,309515538592784015738666221585),(1553,12986944728737727643665),(1554,1121499673590669476),(1555,1121500773102297238),(1556,16711868629),(1557,1441187618913329184),(1558,968371786755506323),(1559,118209647976595),(1560,8191322748762079862938),(1561,1116998822943662096),(1562,25994340335139282386731012),(1563,4612122919274463871008),(1564,436899197338763296),(1566,1396149973036507155),(1567,1117010918041362486),(1568,16644866089),(1569,1585320401255530525),(1570,131407009210574),(1571,130307430523052),(1572,10330613552982870097937),(1573,29319919527918514005606420),(1575,1026918033095172228),(1576,936862535100989575),(1577,139102516822221),(1578,136354408882380),(1579,950348592085876873),(1580,1031427680908771462),(1581,106115154256008),(1582,7674638256169058181253),(1583,53199119357155448965939336),(1585,1585320400853245984),(1586,14899929223),(1587,12987070831176964505632),(1588,208915598712892),(1589,7707625167041847724932197085708316),(1590,927853683961716870),(1591,118211393142934),(1592,1711436584052031547),(1593,136353871487108),(1594,118211594076295),(1596,10330559509787811454981),(1597,6896281739058667973788143892611076),(1598,118209782268051),(1599,58337681351883070110957725),(1600,77380587498732848476881044),(1601,25636462686),(1602,210013029621815),(1603,134702322122836),(1604,15973761239),(1605,9003002018100078477460),(1606,1026940575633997924),(1607,14430150806),(1608,8449599695888791535749),(1609,8117436690524915531916),(1610,16040706239),(1611,1720442134375030846),(1612,118210453250184),(1614,923325895078453383),(1616,58337201673477412225163406),(1617,1139547059999326365),(1618,1153045213960446097),(1619,1117010918779699332),(1620,3579060199205053530137),(1621,959372835784401053),(1622,15168102535),(1623,14899929301),(1625,14430109832),(1626,25692699239116721896062996),(1627,14942340134597927993410),(1628,1117016417478811854),(1629,106113677860960),(1630,12986944723789791100945),(1631,123705327009937),(1632,29319919473846178935898120),(1633,8191210155471317213326),(1634,2398346975800010866710),(1635,7859209291242790887558),(1636,14899929238),(1637,135254360342735),(1640,8449559153044570308740),(1641,13960265861),(1642,1026937277233332422),(1643,1099004218327728261),(1644,544751955003749634081444544657),(1645,29319919527918515347783700),(1646,16711868597),(1647,125356472975401),(1648,1098999269652930707),(1649,10330559509787341668357),(1650,16040730798),(1651,125358687567913),(1652,7674638256168252850309),(1653,12544240884268098854917),(1654,14020088513050138124341),(1655,37783433354953239218593817),(1656,549698878387692531539994853516),(1660,66800826099900788803485832),(1661,99516540985477),(1662,1139534415078654100),(1663,604183654621506695799975911572),(1664,139104933036225),(1665,33551602609415338357899308),(1667,10738671751),(1668,10268844167),(1669,87971199090823),(1671,309514329740872988338164072470),(1675,11363649242107861958661),(1676,136905037226180),(1677,6457112614906776092808),(1678,7121298999747663904913),(1681,14430109892),(1682,1098999269787607236),(1685,29319919527921814218211350),(1687,12617964804669589348377),(1688,1387141674270367764),(1689,1396151622304153622),(1690,18135842874288826065534996),(1691,1098999269653364869),(1693,3579051193653321211926),(1694,761196308493181061),(1696,12544222866020157857817),(1700,120960574529669),(1704,1013430876867518624),(1705,15973785815),(1706,125908377288852),(1708,106113140965524),(1709,869281050014171284),(1714,84122707067025),(1715,36875853429412795251048468),(1716,11843246591219194896409),(1717,1098995421161300116),(1718,19647332235249081641074710),(1719,14430085256),(1721,16711950529),(1722,15385134050509878386741),(1723,17181909221),(1726,1108007568553951367),(1727,16980582615),(1729,9076798001593970114695),(1731,15237433991081509568534),(1732,14093875475599671697463),(1733,792726454291079303),(1734,139102651064525),(1735,1585320401456799761),(1739,14430101639),(1740,138003609215111),(1742,15101255815),(1744,125908847075476),(1747,125908376780947),(1752,1878034033519509524),(1755,1396151622304178198),(1756,11437373174605322559513),(1758,138554371571901),(1759,1914090322020401200),(1760,125908376821907),(1762,100616052613255),(1764,1013396238090027156),(1766,7932955736241568268438),(1768,123706400776342),(1770,1031424932129874068),(1774,96718677692073663508422681),(1775,959381083127947397),(1777,1540278906014343187),(1778,16040706225),(1779,16040730801),(1780,104465887019174),(1782,34714098371530974360876913147404806476809793323014),(1783,262470492037476332793527459884),(1784,4612172460519766794272),(1785,73753182891143742128226472),(1787,4612181467719021535264),(1789,123709689569415),(1791,7600914342913118437519),(1793,1099002018432434381),(1794,124809670992077),(1800,15906668685),(1805,125908511531156),(1806,4501500984032693231654),(1807,1400686561704026167),(1809,1720443784515035223),(1810,9076798001593970114583),(1811,1396163716931960851),(1813,1031445275242807444),(1814,15385147574503101579341),(1816,968373436425642131),(1817,8301994206003068993669),(1818,136353803935839),(1821,215421516141055859897210675204),(1824,122060220211335),(1825,15101255827),(1826,15101288663),(1828,262472003526792244406432153644),(1832,1022438075987951764),(1834,1116979029519540358),(1836,262463237744553761983627837444),(1838,96768365985945),(1843,262470492037476332790507159556),(1844,11363649242107862130708),(1849,120960574496901),(1850,990909029970133125),(1852,11437373172956055117849),(1854,1720443783642538046),(1855,218258293186566),(1857,12953264263),(1858,87971199082632),(1862,959354691828908165),(1870,959354691829022867),(1871,462799306899207946952516221462738133770261),(1874,1139534415213011077),(1875,123707340300424),(1876,114362364010641),(1878,15089914069593136472110),(1881,4612122914324849532953),(1883,122060220711065),(1884,135802303979684),(1885,517249969098023311461261407400700556984364),(1886,4058720593213074628633),(1889,9445746397716004733073),(1890,32038674249289998237229062),(1891,1819512527936544812),(1892,15385147574503235821645),(1897,14094852772111974023247),(1901,1720442135247331383),(1905,247614304797877565876598923268),(1906,11363649248705133256724),(1908,1022575348376940506053578473478),(1909,6715425574331791884309),(1919,7305658333200229924999),(1923,98967322140813),(1924,8744625990132632494240),(1926,106113677393944),(1927,869283249036984348),(1929,104465886920839),(1939,1878099459092267090),(1941,8412526029114077519893),(1943,114363102429320),(1945,8264848494286016135264),(1948,1013398437112578076),(1949,105015642783906),(1957,6678405983748827086872),(1959,609138438752994345254230835222),(1961,869299743725289634),(1966,104465886945415),(1968,8191210140627239084179),(1970,1008906931979452512),(1971,15089819494548301324294),(1972,210014908694575),(1973,14094753691269427855407),(1974,56826525293524543281516596012574236676),(1976,136351724003460),(1978,1116978479696093205),(1980,76170776127303093832450181),(1983,136349710737540),(1984,1117016417277452433),(1986,74961075454363176883257360),(1989,3579060210200840953878),(1990,3579060210200840953881),(1993,7121298999746992775313),(1996,8412404431376664789092),(1997,6678505071188846551193),(2002,1932119558366347284),(2004,135805055565988),(2006,8191210140627708829838),(2007,76171329678278180971454628),(2009,1013431426018943123),(2010,1720442132025958439),(2016,227806659927573427674333478929),(2017,15827743311141397766173),(2022,13288915055),(2023,17614299400537759427590288122937810964),(2026,1117016417277452494),(2028,9298258017366935437508),(2032,3579091711206292094993),(2034,77378373745322217581068448),(2035,2535563671855448907461402672087084),(2036,563003285574426644),(2037,1585320401322582033),(2042,29319845718424220560728084),(2043,1121521664493650016),(2053,851279296895164548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695798 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ccc0a08c2712e9 0x24ac1098eb3000a 0x33448c8f3b0182 0x16d404b8099119e) (w 0x644bb85770a06 0xf344b382d312ba 0x30606189510136 0xe0440680530b1d)) (q (w 0x25d440e88370156 0xf3404c88cf1e76 0x22240ae809b05a6 0x2032063c0970182) (w 0x7d42c7819d00e2 0x26c16983cd0436 0x25c060888902ba 0x158408c893a80e3))) (q (q (w 0x7a464682c9101a 0x233c05680ab014e 0x22240ae809b0132 0x38ea060c0970182) (w 0x246436b8989076e 0x16d40d68941018e 0x2134565899f0d7e 0x27b428f851d004e)) (q (w 0x30403885bb1096 0x644bb85770132 0x25441e689670a06 0x26c169895d0186) (w 0x31c4e9892a818f 0x26446780c100e2 0x2be40e28c8c80e3 0x330c0fe81a1033a)))) (q (q (q (w 0x25c04d821b03f6 0x233c04c89d300e2 0x1b341a88be88183 0x32341648bbf101a) (w 0x30405680ab014e 0x26c04c88cf13a6 0x73c5f440c1812e 0x203436681a306a2)) (q (w 0x2ac0538c8d0592 0x26c04c88cf015a 0x259a063c071012e 0x24644ae84711f16) (w 0x20340b7817100a2 0x6741648141191a 0x7ec66181fd0342 0x26410d88cf018e))) (q (q (w 0x30c4a880970136 0x31e060892b00e2 0x5c44448f8d12b9 0x13d4031896702ba) (w 0xbfc06280d109a2 0x24ac16483eb060a 0x3164678f3b1232 0x2b2c3ed8e7f1a5d)) (q (w 0x1be4425884d1c5a 0x13d42e084e30c96 0x25dc4b386bf120e 0x257400c85031f1a) (w 0xe840ae81711112 0x131406282c500b6 0xfbc495894112e2 0x1044678f3b1232))))) (q (q (q (q (w 0x259c2c885e880b7 0x1c410d84fd1f1a 0x3044958f8d12ce 0x3cec48c80c312a2) (w 0x32344678099018e 0x5c4444895d0136 0x32340d081f702ba 0x25c04d821b00b6)) (q (w 0x30403880c312a2 0xdaa02dc099018e 0x1a5c27e85e9039e 0x25c40680e91e56) (w 0x24ac7c6896712ea 0x3164ae89191112 0xb3c27e8ea911d9 0x25dc35f894112e2))) (q (q (w 0xd0c7c689670032 0x2574062859f06f2 0x5040ae816b1112 0x3543d0819d03ee) (w 0x25044b8805b101a 0x30c22e89510436 0x24ac03880970136 0x3cec48c83ef0182)) (q (w 0x16e4678099018e 0xe7c07781cb0acd 0xb2440685170746 0x2ac05381e7191a) (w 0x31c02d81ed015a 0x26404d809700e2 0x3acc4bb405b919e 0x75c359859712ce)))) (q (q (q (w 0xb2449583970746 0x16c10d88cf13a6 0x2892038c1f30156 0x265c52b8b4f15ea) (w 0x12a451840c18f46 0x1be464b852505ee 0x1cac4de8a67108a 0x30e35f87970f3a)) (q (w 0xbac01486311669 0x30c512824f0c1e 0x3041bc8ae5028e 0x1afc19e87190762) (w 0x24ac19a84071232 0x7344bb89671d66 0x25c42b485971f66 0xfbc06a805b1282))) (q (q (w 0x1408c888901e2 0x153c0908951023e 0x3da451840c18596 0x30e4c386f9099e) (w 0x2622062c3191461 0x257406285c31eda 0x1064014897511c6 0x21343e18a791596)) (q (w 0x19b406188511096 0x25044b886f106ba 0x2cf42c08eb312ce 0x1be432c8418818b) (w 0x1cac4de87bb108a 0xd8a063c79714ae 0xe9c49580c7018a 0x75c66c89770d7a)))))) (q (q (q (q (q (w 0xb2c0608a7501ba 0x233c646854f00e2 0xfbc0ce805b0436 0x39407881f3015a) (w 0x464444812112a2 0x17a2038c11f000a 0x9e2060cfb309f6 0x12f406982eb011a)) (q (w 0x33645df8af90966 0x3acc49589d30806 0x1402d821b119e 0x25dc1ea8b52818b) (w 0x1c40608967018a 0x46408f89511112 0x16c10d88cf0242 0x7cc05580ad033a))) (q (q (w 0x26f473e895c80e3 0x2a944dc8839185a 0x3ecc4bb896707de 0xe9c5df83d50ad2) (w 0x2ac03881d103a6 0x16c10d88cf015a 0x134c6464071833a 0x1b842af80cf0966)) (q (w 0x30646781d103a6 0xb4c2d6801912b9 0x86c0fb805b079a 0xbfc06240c792a2) (w 0x16ac4b380cf12ee 0x73406385a10966 0x86c02d81f70182 0x84c66040c592a2)))) (q (q (q (w 0x259c27d83cc818f 0x33c03284e5018e 0x3364370892b0192 0x47c44480c503ae) (w 0x30407881210232 0x233c03881f70b6a 0x1c60ce805b0436 0x2efa060c4f51f65)) (q (w 0xe6449540c58812 0x33c0608967018a 0x24640e9895d074e 0x5ac073888919e2) (w 0x7b40f8816901be 0xfbc038814102ba 0x67402d821b119e 0xfdc1d3839880e3))) (q (q (w 0x2b42e681fa8183 0x257406089671f66 0x5ac444891903a6 0x5040ae816901be) (w 0x1c40ce805b0436 0x31e2da8ad68183 0x31c48c883712e9 0x169c4a88eb31112)) (q (w 0x157c7d98c8d12ce 0x2b40fc83a70ad2 0xf544bb8b55000a 0x86c0ce81f50156) (w 0x3b4c5b440c7919e 0x24643548384819b 0x172c4ae890712ea 0x25444448eb312ce))))) (q (q (q (q (w 0x74c090811901c6 0xf540028977018e 0x7d42da80ab16aa 0x86c46780c103f2) (w 0x306038819d00b6 0x74c2af84b31919 0x7d406780df09a6 0x2efc055832f03f6)) (q (w 0x86c46780c11256 0x306038819d00b6 0x3ecc2598d230ba5 0x157c25b80ad191a) (w 0x75c0e881f903ea 0x67403880c101ce 0x3272038c05b0436 0x306038880d0436))) (q (q (w 0x2d344f6865714d1 0x2da063c5770a3e 0x1804063811101fa 0xb4c4b3895d1c46) (w 0x203402080c1079a 0x37635f85b500e2 0x15dc2ed84e50715 0x27cc06083cd12ce)) (q (w 0x16c10d80dd109e 0x16e2da8071101a 0x2574060cc9d05a5 0x86c02d89770032) (w 0x30202dc071101a 0x2574038880d0436 0x330a02dc05b0a06 0x1c657c833513a6)))) (q (q (q (w 0x143460e8ea50d1d 0x3760b28c748183 0xad2071c3451361 0x65456784290556) (w 0x2a7456482830cea 0x341c0ab831a81cb 0x12074c18f01cf 0x1fc4ac40ef8f6e)) (q (w 0x1f1c16a415d92ca 0x213c45986d30dae 0x16f45de84c71086 0x68e2bb851e82f7) (w 0x69609981210635 0x2aa20dfc133138d 0x4245e141c38d7e 0x4242bb8ff4838b))) (q (q (w 0x72e5a585b88393 0x2ef20e6cd73110d 0x72447341cf8212 0x74e47588e911be) (w 0x39620f1c5bd1465 0xf041d882fb0096 0x2ccc07e811115ce 0x2e3435f8bad1bee)) (q (w 0x15dc28185bd03c6 0x1a9c35b854881fb 0x78e2e386b28223 0x67439386811859) (w 0x2e0a0f2c16b0242 0x6fc6a486711996 0x143463281e50636 0xe3c17a87ae83cb))))))) (q (q (q (q (q (q (w 0x35520f4c37b06f2 0x166450f41eb9fb2 0x7c667d80e683df 0xe020fac2890bcd) (w 0x120fdc05300a2 0x1a7c64542779956 0x1ff401e844084f3 0xffa01ec6a30a5e)) (q (w 0x388a141c7490f66 0x11643244297937a 0x17dc3498ba50c0e 0x13845c842ab84ea) (w 0xb3e15f8ce50ca6 0x136c67280930535 0x17dc3528a13145e 0x30ac3aa87c08127))) (q (q (w 0x2abc55c8cec8537 0xb56314888285a7 0x2b6c22d84bd1a31 0x37ca17dc5f70e5a) (w 0x4244dd42ff8c92 0x1eec3348db0860b 0x19a46764343963a 0xe3e20a896e8717)) (q (w 0x14fa1cbca8b19d9 0x287418d43999632 0x32dc04f439d9356 0x150c2348b64873f) (w 0x20e44de8e23122a 0x244c2bb864b15f6 0x19dc34a89171192 0x2b2448f87070cea)))) (q (q (q (w 0x24643528a410d72 0x8841d0c04d1742 0x27fc07d43a3971e 0x140c422883f0e56) (w 0x1afc1db891519da 0x2b3c0028eeb08d2 0x2a7433a86971226 0x246431981791592)) (q (w 0xe8c4ec891f1742 0x3ee02683a1121a 0x217c37a82091841 0xc4c27284fd0cc6) (w 0x226c72e84870b0a 0x21bc2a080390076 0x8940a084df1146 0x21044ca88231ba2))) (q (q (w 0x245463485031072 0x1422f8469076e 0x23c33a8913159e 0x21ec5648a9b1016) (w 0x276448f863301f6 0x24345d089190d4a 0xee1d1804d0742 0x246401d861f11bd)) (q (w 0x338418d404d9742 0x187c47040fb9a92 0x1340af8cbe8743 0x1afc0e382d28747) (w 0xdc451586790c66 0x21dc026803b0746 0x12169c03b0c3e 0x1a9416983719016))))) (q (q (q (q (w 0xe8e6b983a085a7 0xc6a169c2d30076 0x8c45ff8bdb17be 0x2f4c6e2831b02b2) (w 0x56656486790462 0x8240af8cbf10d5 0xc8c0ac88a71102 0x8c40938cfe82b3)) (q (w 0x1f0c0e3841887d7 0x16141de8aa5108a 0x1a5c1a383eb114e 0x2a7416a8159000a) (w 0x23b46b9892b0646 0x1345d082d31112 0xe5c1ae41598076 0x71e1db866d0cce))) (q (q (w 0x332169c38b06b9 0x15a42b885e90b6a 0x110c56740cd967a 0x23a42348cd31772) (w 0x13f43ea863d019a 0xd7442d8669046a 0x1cac4ca89bd161e 0x2a9c42288390f86)) (q (w 0xedc28d8109038e 0x1f52066c61f0c66 0x2c3c42d80fb09fa 0x167463488450f86) (w 0x187c06688e70d2a 0x8c00840cd876e 0x1a24702821f03c6 0x1a5407d8cad0d06)))) (q (q (q (w 0x11441e641c78b3a 0x8d427e85e900b6 0x18da02dc1c712a2 0x2cf216ac20f00da) (w 0xb54435805b0ad2 0x71c4a88109076e 0x24aa02dc0cd11da 0xe8a066c05b1ae6)) (q (w 0xec02680cd00b6 0x1202dc1591742 0x16e02d80cd9726 0x23820e3c84518d1) (w 0x2b5447342d593c2 0xc8c44089508717 0xb54102838b0c3e 0x2fdc44b42d59ae6))) (q (q (w 0x1454e82d50717 0x2e840ac805b1726 0x276420a405b8076 0x11a4567405b80b6) (w 0xb56564867502b3 0xb521d1ccdf0009 0x12c05b42d5953a 0x16f45bb8e231312)) (q (w 0xf362038f12816f 0xa5a1f5c20b1181 0xc1408487e3018e 0x31e35f85bd0a06) (w 0x302414bc4db159d 0x2b245f186750cf2 0x1345d086a5153a 0xc162bf8b66809b)))))) (q (q (q (q (q (w 0x2cc2207c5031699 0x27ea214c3b50202 0x13428c44418d12 0xee5d0803b00b6) (w 0x1366ee8a17130d 0x1fa025c04b0615 0xdba02dc0191376 0x3492185c34b0246)) (q (w 0x10cc24244438d2a 0x2222219c4830c2e 0x116631984519742 0xa6428e8027016d) (w 0x20fc4ca89bd13fe 0x3fa436980279072 0x2a7444185030aee 0x116435f85bd0076))) (q (q (w 0xa6654e8882816f 0x3c4193823910c9 0x104438689b5125e 0x254401d83f70d9e) (w 0xedc14c8a9b1742 0xa6606686b90d4a 0xa6454e8b8f12b1 0x116641d8eba8533)) (q (w 0x3965d0808f01c9 0x35cc4a788c30112 0x22614c89251106 0xa341958d8b1021) (w 0xf643798a39130a 0x220c0448697024e 0x2f8a044c299124a 0x20e44de8e230c96)))) (q (q (q (w 0x25345c980051532 0x29044ac80891142 0xa644928d73129e 0xa665d082d48113) (w 0x2263528a9b0112 0x29040ae80b71109 0x9a05bc0890a36 0x16f47f485030aee)) (q (w 0x2e4c07286b8804f 0x35cc4ad40b7816e 0xd842ff866481cb 0x211441c872b1052) (w 0x161408783c30dae 0x2294787886e85ab 0x14567833d05aa 0x2b240478b930cea))) (q (q (w 0x140c28d8ff70c66 0x35cc35f803b0112 0x5743528b9f039a 0x394044851b1482) (w 0x3dac14240b7816e 0x35d43fb87bb1096 0x140c19e83730cde 0x3961fb86bf076e)) (q (w 0x17f42fd839715b9 0x3961db86bf01ca 0x71a0e6c0b70579 0x9c407241c78e56) (w 0x22414e850307ee 0x396002803b067a 0xc9c078823910cd 0x22141fb892f136a))))) (q (q (q (q (w 0x73407283b70076 0x2e8445340e5800a 0x34f46858f988473 0x3c41188dc91742) (w 0x14087823908a2 0xfdc4da42398112 0xedc01d823904e3 0x2e4c0e680e5000a)) (q (w 0x23c4378ace81cb 0x3ce456486751742 0x1afc31982d5113a 0x2e84002892b067a) (w 0x249c43e85031016 0xec35281cd01ca 0x39605b80890a36 0x3940e6cb8f071d))) (q (q (w 0x2b243488aec81cb 0x54a05bc0e5016e 0xecc68140e58092 0x3e2c74f89ba82a7) (w 0x26fc42583b713da 0x140c1b9866f1b12 0xef44df42398aee 0xde40728376850b)) (q (w 0x9f436f40e5867a 0xaf66db8afd0282 0x136c6f2861117f9 0xdde5f18b6506c3) (w 0x2e84044851b02b1 0x22605b8ac90cea 0x22401d83730221 0x3ccc0738d5a816f)))) (q (q (q (w 0xcf416a88a517a6 0x32ec683880b000a 0x256c281803b0d4a 0x2e844b38633016e) (w 0x39e6b986bf110e 0x1a940738d730651 0x39c680838e81cf 0x187c43b40e78d4a)) (q (w 0x5665d088890112 0x19bc1bc80e306f9 0x276449440e386e6 0x113c5ce8ba485ab) (w 0x24c15f82ff09ee 0x187c49586930bee 0xec1b986a51016 0xfdc49482d511c2))) (q (q (w 0x56407380890076 0x1434b8b0285ab 0x39c3868929076e 0x35dc4b343298d9e) (w 0xc8c3868329125e 0x1b3c01d808911d6 0xa7a194c0e71252 0xca40e6429f867a)) (q (w 0x1eac313818e839b 0x2f5458d88450402 0x26d407886bf0c66 0xa046f64329876e) (w 0x285476d8afd0c9a 0x214406b899714ae 0x33143dc87bb108a 0x23b41918b71053e)))))))) (q (q (q (q (q (q (q (w 0xedc4da832912e2 0x2e845c98005067a 0x1afc01d83730cde 0xb540e689d9071e) (w 0xe8406bc08902b2 0xb7a14fc0e70112 0x227479c82750072 0x12e425e86db174a)) (q (w 0xafc6f982ff0c62 0xd4c36783730126 0x17dc349803b067a 0x9f43258e1c8073) (w 0xaac15f8a2f1426 0x17dc01c892505f6 0xdcc352829f1256 0xd4c36782d50076))) (q (q (w 0x5640e6808901ae 0x1a941b886bf01ce 0xe44ec89328073 0xe607381cd01ae) (w 0x2bea049c16118dd 0x23a2013c577004e 0x191430080d799ce 0x2b2433a8acf08be)) (q (w 0xe404486a51536 0x304201ccba1016e 0xfdc01d40b78cd6 0xdcc220854881cf) (w 0x17dc31641598076 0x1c74642881a839b 0x3e43dc8049137a 0x2a246b6825b04b2)))) (q (q (q (w 0xed43f384130836 0x4440ae4049841a 0xe401d808906e6 0xe63528aff153a) (w 0x334a044c9af0cbd 0x3da44c940f98b06 0x265c4de899f06f2 0x19bc20c87b90f76)) (q (w 0xa7e1fb86bf06e6 0xaae2c281031699 0x2082071cce301c5 0xafe27b84f11bf6) (w 0xb56236866b0905 0x10ca006c00d0d89 0xa7a02ec05100ba 0xb6c051429f8646))) (q (q (w 0x2de2051c0d10196 0x3ecc2c882db8022 0x5416d42df8b42 0xb6e3268920802b) (w 0x399a17dc5b90fb6 0x2ad441942ff98c6 0x32194c581088e 0x15bc695400d8022)) (q (w 0x1afc58840118b6e 0x1b4c57486f886f3 0xdcc3378843109e 0x3d9c4bf43978d7e) (w 0xdcc3378b7f18f2 0x299c57183968743 0x1f321cbc7e3137a 0x16ac00a4419840e))))) (q (q (q (q (w 0xea458a44338b2e 0x164c2d280148883 0x116e1158af688a3 0x184c66a84d50935) (w 0x11765d08ac90d2a 0x253c0a585031e9d 0xcf435288c912b6 0x11c601c803b019a)) (q (w 0x39a417a80451d89 0x1d8439589b7030a 0xf041d887f50f56 0x140c577853d16f6) (w 0x259c4a7814b0212 0x11619e895b12d2 0x254430f836103a5 0x11941a983730392))) (q (q (w 0x2e3c0ae804508e2 0x3345d0845f08d2 0xd82022c03b0072 0x74a0e4c0cd06a6) (w 0x1144ae81c90c3e 0x1194234815d08e2 0xdcc564869508ba 0x2e3c01c803b019a)) (q (w 0xe2a0e4c9d71742 0xec066833d151a 0x3e920e9c6bf0072 0x5646b7879d0282) (w 0x25640ae8109144a 0x2e3c01c803b019a 0x3344798255153a 0x19d41bb4159971e)))) (q (q (q (w 0x25dc0ac82559592 0x3341a986a5071e 0x7242488ba1171e 0xd4c352825482b3) (w 0x7242488ba1019a 0x1afc70f8db684ab 0x126c34a804486c3 0x724248895b1592)) (q (w 0x11a424d425584aa 0x275c0e4849104aa 0x275c022849a84ab 0xb52022c1c90922) (w 0x169c29580fb0d12 0x2e8428c42d5889a 0x11406b437784aa 0x74a022c2551742))) (q (q (w 0x1a94022869505aa 0xddc12a81c91742 0xec1b9811102b2 0x2e844f0404584aa) (w 0x213c4fe40d791c2 0xf041d88af31c92 0x117c1768aef0a7a 0x3d3c56782970c96)) (q (w 0xcf41b9866f0d4a 0x2e3c0228415019a 0xe401d814b0a06 0x1fbc566824c8223) (w 0x17cc0f18d75002a 0x8c08886830d12 0x18cc1948b4d0ad2 0x52c084892d1256)))))) (q (q (q (q (q (w 0x29240cc86bf113a 0x11420a833d0a06 0xe401d8925171e 0xf046b34111819a) (w 0x188440c843b0e92 0x17e47e783fd07f6 0xdcc33786bf0222 0x2e3c0228415067a)) (q (w 0x140c0668109125a 0xa7401c89250076 0xd8206bc92701ae 0x1ee455786bf0cb2) (w 0x39e43d18997133e 0xe401d814b01ce 0x2e3c0228415019a 0x42407389b48223))) (q (q (w 0x35c1db8111129a 0x105401c803b019a 0xe654e8b8f008a 0x2b2433a867701d9) (w 0xe6352803908d2 0xe201dc4f70029 0x37ba01cc0451ae6 0x1f4c63340458c9a)) (q (w 0x31241c48fea819b 0x39e1db827081af 0x3b636a8a8b1a61 0x2bea088c1010786) (w 0x22da0acc5691072 0x8940f8419998a6 0x33820e4c00513a2 0x2a444e541d38b3a)))) (q (q (q (w 0xc6a0f8c5850786 0xfdc5a1425599a6 0xa5e2d48d4884e3 0x14ba16ac2dd0ff1) (w 0x1b242c9869b11ca 0xd861ec80048653 0xdde28181031f81 0x2fa21c4c4950e6d)) (q (w 0xe2e1ec83490806 0xe221c7c0f11fd1 0x199c4f143898b26 0x52c1038bae87b3) (w 0x5846ac44038b7a 0x10ee0948a9e882b 0x24a22ec9430009 0x37bc37d409388c6))) (q (q (w 0xf740504471930e 0x125410e843f16b6 0x11de0b58544887f 0x1f7a24ac03911e1) (w 0x4d4002449b8212 0x12de66e8004826b 0x1c62093c1270009 0x309c00244bf876e)) (q (w 0xd2e1a58004898f 0x3362267c3b716f9 0x274c19a8b9103ce 0xf8e1f1800489af) (w 0x12130c2610009 0xdb4002436986d2 0x9b6136800486db 0x1226dc8070009))))) (q (q (q (q (w 0xf5c002436b86d6 0x4be097800487af 0x121b7c36f0009 0x270c002436786ce) (w 0x137e4c2800489bb 0x4f209cc3530271 0x4c4002413d86a6 0x47e08f80048263)) (q (w 0x1208dc11b0009 0x4ac00241238246 0x4de09b80048257 0x1227ac6970009) (w 0x1a8400245178d46 0x99e13380048a33 0x121a3c3470009 0xf4400243498692))) (q (q (w 0x9a6134800487a3 0x12137c26f0009 0xd4c13a427384e6 0x9ee1a9827a84eb) (w 0x121b2c3650009 0xf9400243e787ce 0x14764e6800487cb 0x122a0ca4b0009)) (q (w 0x309400245439682 0x152639180048a8b 0x122afcb550009 0x20bc002456197d6) (w 0x159e5ae80048ac7 0x121e9c3d30009 0x301c00245839816 0x164659680048b1f)))) (q (q (q (w 0x122cbcbf30009 0x30fc00245a597ea 0x16de61780048b5b 0x122ddca090009) (w 0x321c00245c79092 0x17ce64080048ba7 0x122fdcb2f0009 0x33ec00245fd9782)) (q (w 0x180646a80048bff 0x3342308ca430009 0x2724002461386a6 0x18866ea80048c3b) (w 0x12313c7850009 0x331c00246299c62 0x12ee25d80048c6f 0x1231eceb90009))) (q (q (w 0xf2c0024645981e 0x194e7a580048797 0x1232bcac10009 0x28e400246599f36) (w 0x199648780048cbf 0x85a334c9f10009 0x1594002421786a6 0xd61a980348acb)) (q (w 0x8f232ec3530cb9 0xd4c35a423d86a6 0x19de1a988008cd7 0x402a33fcba70009) (w 0x2e24002469186a6 0x1a5651d80048d27 0x121a9c3531e0d 0xb9c00240eb81d6))))))) (q (q (q (q (q (q (w 0x10f621e800485cf 0x1234bcc590009 0x196c00240138026 0x100620080048cb7) (w 0x12350c8fb0009 0xc2c00244ab8956 0xf601e80048617 0x2d7a002c38b0009)) (q (w 0x8400f85210cda 0x1a8e01c89568717 0x2b12352c5f719ad 0x19e427f46b39826) (w 0xfe41ee842b070a 0xd8a1eec5f70d5a 0x169c00a425184a2 0x4141e343f98b2a))) (q (q (w 0x36f47848648878f 0x19f47d486070972 0x1d46ef89468973 0x16564318c2a89ff) (w 0x2c3a01dc4f10075 0xedc10783270686 0xd241e8836e8687 0x1ad610f8fac8cf3)) (q (w 0x28fc5e88fd50be1 0x11b407546b7949a 0x1b0634985f708fa 0x14c4306c7c50c19) (w 0x251c1398137007e 0x1694305403f8d26 0x13942778f848b4b 0x260454785168d8b)))) (q (q (q (w 0x143462a8d8d1ad6 0x11f2366c8a912c6 0x48c30e894708d6 0x36342598981151e) (w 0x258c62a852912c6 0x1b3645486cd0a53 0x17fa36dcd49144d 0x267c16946f18476)) (q (w 0x48424942d394ae 0x2ed401d44939a92 0x14345c346f39cea 0x1bec72280148df7) (w 0x11fc028831a8df7 0x323c23486f301be 0x11340f78e030ce2 0x1bce28686fb09ee))) (q (q (w 0x16342868b870029 0x14fa379c6f30b32 0x26f44ca8d871306 0x28d41ed836a8a7f) (w 0x1fe00c807e8df7 0xdb2383cc451aa5 0x3012389c6710d02 0x30cc62f47238786)) (q (w 0x24da393c2c110da 0x24e2399ca5713da 0x9a4304473788ce 0x1d3601c89628e93) (w 0x20f23a7c05f0905 0x1d566e0886118ae 0x1e161e1857f0e49 0x120c25a84d10019))))) (q (q (q (q (w 0x1a24229869f0c0a 0x37044308c570a1e 0x314400a47558eaa 0x114c40a85991bf6) (w 0x370418d807911b2 0x1e5e34f8755155a 0x1dca3d4c4f318a1 0x370418d879709a2)) (q (w 0x2364259869f155a 0xc6c03c84830eaa 0x1d5434f8aad1b82 0x82c2f144d188a6) (w 0x1344243477389de 0x114c6e0831b00f2 0x13463aa869f155a 0x36288850f0019))) (q (q (w 0x251a3aac07b0795 0x12ee31084bb0246 0x188635f85bd1345 0x18fc00a84c30e15) (w 0x21b440a859d194a 0x814107896d1152 0x134444789310426 0x21c44a3463f8402)) (q (w 0x114c34f861b03a6 0x74e4b688150076 0x21843d7c1390d81 0x205401d84d108a6) (w 0x14b434485110e5a 0x25b4229869f0a56 0xd4c306472d83a6 0x33e406583371aaa)))) (q (q (q (w 0x240408ce9007e 0x225410084530d3e 0x205401d863f0822 0x25b43968cb9015a) (w 0x74c454820310da 0x369a004c4d1111e 0x28c03a831b0f42 0x32e416380ad0012)) (q (w 0x80c436872d0b32 0x205401d81d31152 0x804268888f12da 0xfe0908da68013) (w 0x1c426c84ff08fd 0x28e27980ad102e 0x14ac07d8c9d0019 0x218401f80a307f2))) (q (q (w 0x18fc10084530d3e 0x81c454821110da 0x26268888f0012 0x7dc30981c10a55) (w 0x4d4229869f09a6 0x1cdc4a340a38266 0x14405181210266 0x2e144a3829d0166)) (q (w 0x3f62028c1210266 0x14b46aa80a38b52 0x114c34f849100a2 0x1ec348836080a3) (w 0xbc260894703b2 0x39440068abf0c0a 0x14cc229869f1c56 0x2afa090c05107f2)))))) (q (q (q (q (q (w 0x114c34f862d0cee 0x4cc4a3807b00aa 0x4d402883f90a66 0x85c56940558242) (w 0x4d4229869f00aa 0x484099894700f6 0x15602883f90a66 0xfe402a868911b1)) (q (w 0xedc2ca405180a2 0x2e142b485a91302 0x35540df852b01e2 0x114c34f8689007e) (w 0x2b4a01fc9310012 0x2e1429985a70b52 0xbc1718275053a 0x1a7c01f8abf0c0a))) (q (q (w 0x2a7c051403f88a6 0xfc09a852d1aaa 0x14201fc4530d3e 0x260201fc03f043a) (w 0x6243ac8785006a 0x24447810100ca 0x146268803f1152 0x24741d3814b1735)) (q (w 0x12ec1938b850616 0x2db403d808704d2 0x1344447869f11e2 0x3faa02ac0650012) (w 0x2c5c051c0bf0366 0x1f043ad874313e6 0x13bc19187bd0f7e 0x6c41878fea8243)))) (q (q (q (w 0x2fa0d8c4ef036a 0x35c3ae81b70e86 0x48458781b10312 0xfd2090c32309de) (w 0x1e3c0c480af0d76 0x1ef43e0875b13e6 0x35434a83a71856 0x21b40408075128e)) (q (w 0x146c49880550242 0x1940048979128a 0x1344447803f1152 0x114c349405580a2) (w 0xc9405140d580a2 0xc6c040886d09de 0x2bc3ae874301aa 0x146c35d83f50082))) (q (q (w 0x1940048979128a 0x22a407f80f300a2 0x206268888f007e 0x61c0a580131239) (w 0x24040880f0ec2 0x144268888f00ca 0x1d5c4d3891c8103 0x223c03280810312)) (q (w 0x144009800909a2 0x251c09185a48103 0x12543aa808704d2 0x218402880550102) (w 0x27ea028c4530d3e 0x258c70d850d01be 0x1b3448e405580a2 0x15418d89611c82))))) (q (q (q (q (w 0x386c4ed850d005a 0x1344447805112c6 0xb43d74051807e 0xfc268845310c2) (w 0x1444b688150076 0x2f2c67e81ea80ab 0x25b4229869f00aa 0x23445d1405580a2)) (q (w 0x223c08080650012 0x1a7c295856909a2 0x144449e89810786 0x154349803f1152) (w 0xfe028896d08a6 0x1e3c35d80f307e9 0x1463ab88030e96 0x15601f84530e9d))) (q (q (w 0x386c30e81230635 0x28e2fb83f08103 0x1a540918e2b07b6 0x15404081770a22) (w 0x134400984530d3e 0x38ac25e867e80ab 0x35628886950246 0x19a445489a700a1)) (q (w 0x104236830115a6 0x159430280d5128e 0x114c34f851b0bee 0x244bc888f128a) (w 0x23c42688013123a 0x14601f88610796 0x20409a86cd1421 0x1444b18e1b13b6)))) (q (q (q (w 0x2474268888f00aa 0xec36040518026 0x1444b68055902a 0x152028c45310c2) (w 0x247202ac45310c2 0x3c42808a7116e6 0x17c030852d0a56 0x258c00484530d3e)) (q (w 0x117c268888f13b6 0x394428880ea80bf 0x218402f86370c4e 0x12d4315405f88a6) (w 0x18622987490cca 0x4c06acca91239 0x120403088f10646 0xfc268888f08a6))) (q (q (w 0x1544b680511262 0x17e02f89db12c6 0xe9c47883230e51 0x10041b5896304d2) (w 0x1a7c346850d0a4e 0x24c402a896d0012 0x18602f856900a2 0xd1c1b583a70e51)) (q (w 0x15a400480d50d3e 0x144498832300be 0x1344447805512da 0x5143ad823e81ab) (w 0x23bc55b87bd0c72 0x26041de8af1060a 0x251c43687a908a2 0x4dc09180d71152))))))))) (q (q (q (q (q (q (q (q (w 0x114c06a80f1026a 0xfc0048979128a 0x17c2b4805512da 0x24c419184d1111e) (w 0x14a4632405180a2 0x4d44b088a9123a 0x1444b18e1b0102 0x1544b684d1111e)) (q (w 0x18aa028c06100be 0x23c43a48665097a 0xfc229805f00a2 0x205401d848680a3) (w 0x15601f845312da 0x17e3b180af01e9 0x28a030c4630905 0x2602040c4530d3e))) (q (q (w 0x17c3c140a38c42 0x1fd44ca87611006 0x38ac47885011586 0x14cc18d8133179e) (w 0x11b4051857f1152 0x1814180863108be 0x114c34f85f715a6 0xfc0048979128a)) (q (w 0x276c4b180511302 0x134444780550102 0x156387877c8013 0x114c4ed80610aad) (w 0x5201fc009007e 0xd44b1405f89e6 0x223c0288009007e 0x9bc1b7403589a2)))) (q (q (q (w 0x12bc422883a807f 0x392028c6bf0e56 0xec2f440618212 0x28e1da8a968103) (w 0x2a52031c0b300c5 0x12843ef40af9ad2 0x8e403f40b38a4a 0x37e59f836e81ab)) (q (w 0x140c4f6899f1215 0x1b2c00240e580fe 0x3ce4f6831681d7 0x134412183890029) (w 0x1c1411d8bcd0b36 0x1c1435c895681eb 0x48600c874c81ff 0x1dbc07a80ff81fe))) (q (q (w 0xe444740f58242 0xfca07ac0f50243 0x255478681a7149a 0x3d638285d501ea) (w 0x1272099c70514c9 0x3fc382813308b6 0x10442ea828681ff 0x1844367867b0c06)) (q (w 0x4ce07f859b0e0a 0x17c20a2c8150cb9 0x1c141c4803b0456 0x5de07f869b0b36) (w 0x11cc35886e70271 0x5143428511057e 0x218446c88151b42 0x3fc2cd813302ee))))) (q (q (q (q (w 0x3d638280f502f2 0xb9417486c90ddd 0x34406484fb1f02 0x1ba462386ea81ff) (w 0x4e670881d68267 0x265c4de8fb515c9 0x11744a3414587fa 0x298c338855f0cbe)) (q (w 0x3d741a388d709b6 0x1a840fa855e82ef 0x5dc7b8813109be 0x1d1c527417791ae) (w 0x161a0c3c8d702c2 0x1c420d3c7930ffe 0x1a8a0d8c143028e 0x6ce01c89810aee))) (q (q (w 0x203c0d8872b07bd 0xdcc33785e3019a 0x2d427140cd8212 0x124424c85ae816b) (w 0x111c22481ca836b 0xf6466d41b7915a 0x7060848d34837f 0x12520e9c12b0829)) (q (w 0x74c3a641d9856e 0x7ae134849483a7 0x7d608d834b06d9 0x88c2f68629128d) (w 0x56c0b2894683ef 0x1d340e981f682cb 0xe3c0e9c74d096e 0x235c384859083ef)))) (q (q (q (w 0x2fb210bc3db0446 0x74c454820b0afe 0x82e1ed898106c2 0x274c105821710d9) (w 0x82e2ea88d707ae 0x65210bc22301d1 0x85e11182170ac2 0x8e668585ff0635)) (q (w 0x3a611d86f101d1 0x25b2105c6b90415 0x25b2105c20b0d72 0x3a4105423f8072) (w 0xd44ba40e9842e 0x63c0ab82388417 0x3a610b80e9084e 0x1fa03bc0770929))) (q (q (w 0x7de07481d303ee 0x379425c83650855 0x13c430b8619192a 0x12145e285190bee) (w 0x7dc4b6823b118e 0x64097807908da 0x46c095894703a6 0x3a409786a301d2)) (q (w 0xf0c25240798072 0xf0c2bf86d881d3 0x7de159849483a7 0x2f2210bc13106dd) (w 0x11ac2868d8d0652 0x9601281148473 0x5a08ac391136d 0x371200bc825041a)))))) (q (q (q (q (q (w 0x46c18d42438402 0x90e12188930256 0x3cec1c386710acd 0x9a61a381fb00a6) (w 0x215443482091149 0xbc38985830cb2 0x804095818b00fa 0x1f60af82430492)) (q (w 0x12ac13487ad1049 0x9d612481270316 0xace27a86a90a91 0x22941048aa110d1) (w 0x8040af807d04ea 0x342400b42b78486 0x82443482b70236 0x90c1008275114a))) (q (q (w 0x2ffa13ac07d02be 0x49c08d8017068e 0x5e03e815f0486 0x8040c5808b10a9) (w 0x46e0af8275002e 0x2a8413487ad1059 0x5c0c584ab0236 0x9241008275042a)) (q (w 0x74200bc07d02be 0x1f604b856103c2 0x46e429821310d1 0x49e1078215110d) (w 0x20942a28a551835 0x4c408f855f0132 0xe1c2c18f3b0816 0x25b435484c70566)))) (q (q (q (w 0x15120e8c3471196 0x2644fa8c1b189e 0x4c4329855f0c02 0xacc1c385831e76) (w 0x92444786a9098e 0x8041a381d10426 0x5c093811b035a 0xbc68d838283a3)) (q (w 0xdb404b8f3b0abe 0x1aa4017c56706d6 0x223c329881f09ea 0x7860d683470492) (w 0x13d43548131005d 0x84c465896d1eca 0x7440b7816903c2 0x8041a381270236))) (q (q (w 0x13f4674402f802e 0x5bc17e831b0156 0x171c065411b82d2 0x5dc098858f012e) (w 0x1aa40f18f711f02 0xe0c2f3855b0cf6 0xd1c20680ab0236 0xc6c098807c8197)) (q (w 0x9240b4816f0abe 0x1f601782010196 0x21b2065c0170241 0x32e065820f0072) (w 0x305c600407d80fa 0xc6c0298059051e 0x47c09882010822 0xe1c2c1855f0a8a))))) (q (q (q (q (w 0xd1c35482b30496 0xbe065807d005e 0x157c1368657128d 0x191446b840d1e76) (w 0xd1c03e802f17fe 0x22a4102888e805f 0x5c01780ef00b3 0x67408f81d4802f)) (q (w 0x1f61a883ce805f 0x1fa065cb4900fd 0x1674445411b8fe2 0x5a6764807e824f) (w 0x1fa0b7c2330b65 0x91c01e40c7818e 0x5de1258b80807b 0xe72013c02700fd))) (q (q (w 0x87403841d18436 0x7561db82d280e3 0x66207ec0fd00fd 0x94c01b41998d36) (w 0x7860848fce806f 0x3f0a102c1070715 0x1afc39188430a06 0xcc424a420f80fe)) (q (w 0x91e19984948487 0x1252125c2630929 0xcac24a425384c2 0x98e19b849484c3) (w 0x1252134c2a90929 0x23424a426d865a 0x23e0478494811b 0x1252041c0830929)))) (q (q (q (w 0x1ec24a407380e6 0x99e133849480f7 0x125213ac2890929 0xa3424a42898516) (w 0xa3614984948517 0x1252148c2910929 0x9ac24a426584ca 0x21e043849484d7)) (q (w 0x1252147c28f0929 0xab424a4293855e 0xab615a84948553 0x106214ec29d0671) (w 0x320c23842af8206 0x30e31180c28567 0xad628c81eb0c15 0x31fa15bc2910c31))) (q (q (w 0x1ab415b42bf9ea6 0xa1614280d4856f 0xe042158275177d 0xdcc0b984071506) (w 0x61400f835e85a7 0x92c7a94185820a 0x141a125c1f71bd2 0x1da40cd848d18f6)) (q (w 0x1e06c8043000e 0xaec2ee84e90129 0x12b421c80070b72 0x1e745338d411602) (w 0x1c4438b89910e72 0x1d640c48043186a 0x3640848ac70e66 0x6f44ef8990800f))))))) (q (q (q (q (q (q (w 0x6240218007186a 0x36408487330eb2 0xd643368a00800f 0x6e00f80210036) (w 0x1db44ff89e912bd 0x62400d80070376 0x1e08487330eb2 0xbdc18b85bf0dfd)) (q (w 0x27a41ab8ae506fe 0x1db44cb89bd13fe 0x7e1fe81090ed6 0x2f744a584ad05f5) (w 0x1c7437183fd0e42 0x1e341fe8c390e2e 0x1bfa0ddc3af077e 0x1eac4de8ae505ee))) (q (q (w 0x156424d87eb0fc6 0x6e40cd848d0916 0x1d9c084801f0376 0xebc1df878d07fa) (w 0x25405c85dc803f 0x178a05cc73b0b72 0x20140dc80b9094e 0x147c3f589ed0ee2)) (q (w 0x62400f8667072a 0x7e3b383bf0212 0x199c17b85b90dfd 0x2c04572860f088e) (w 0x265c4de835f1a82 0x1d643ab8a5713da 0x1e343ba83fd003e 0x51c19e8b4b0362)))) (q (q (q (w 0xefc1d781090286 0x2e601c8978803f 0xcf40858a5b19d5 0x81c00f80068217) (w 0x26f440784c8803f 0x1d841df8def0cce 0x26743cd84470eae 0x7c4c6893f0382)) (q (w 0x81c081833d0216 0x11ac1478a048207 0x23c0b381911caa 0x6ee1db8d308337) (w 0x6f613584571ef1 0x16a452889610db5 0x13c06742e58a1a 0x20c719404f81a6))) (q (q (w 0x64c0b1831a819f 0x7ec18d41639d0a 0x26415f41fb82c6 0x98c15480d304ea) (w 0xfbc3458952857f 0x24d40a08381070e 0x26f44ca86ad0522 0xbde135829285d3)) (q (w 0x95217dc0771931 0x17dc62284d5016e 0x2de23486ab1aa6 0x956236828d0c2d) (w 0xbf62fb826b172d 0x27aa180cd370cd5 0xd34125430580ee 0x90c130827b0592))))) (q (q (q (q (w 0x92e14882ad03ee 0x2ea13dc241016d 0x3a340b140bb877a 0x4ac133836682c7) (w 0x67c058831a8257 0x2c60fc81fd033a 0x234a185c2430559 0x132c29d430f8762)) (q (w 0x1b8414943178a7a 0x94c0ec43298706 0x14e14480530592 0xa4a195c2430591) (w 0x173400a405380a6 0x163401d432d960e 0xbaa198c5ef0bd6 0xbae1328099048e))) (q (q (w 0x1a6432182650c0d 0x1dc041831a84cb 0xb7417181d88667 0xb8e129854285bb) (w 0x5d614781750cb5 0xb8e51a83e505c5 0x5218ac315091d 0x13c068809b0152)) (q (w 0x2a61178abc809f 0xbaa19bc03b1565 0x1a2c06f42eb8c86 0x14643048607088a) (w 0x267c5ac81a281bf 0xc6a0d1c57713da 0xce61318c5d009e 0xce402fc4f900bd)))) (q (q (q (w 0xd461318f928673 0xd4e131808d03b1 0x521acc26b0d49 0x55c199436594a6) (w 0xd241b44157832a 0x26412380d28707 0x5c477f43898436 0x1ce23a828d00e6)) (q (w 0x92418d8a3d1b05 0x14641f1803e82e3 0xe2e21e8696807f 0x2f6c0fd439186c2) (w 0xe561d88c7083f7 0xe76043826b03b1 0x9e21d7c12d0635 0x124c33542798e62))) (q (q (w 0x17404384b3183e 0x11a4647848308fa 0x3d4a02ec249089a 0xafc1a880d305c2) (w 0x98c16942bf84c6 0xf2e225852086a3 0xd761ae8b0b06bd 0xb6a1afc33f0881)) (q (w 0x1abc57f42db8b7e 0x28642738314879f 0xd7c20981531242 0xf3c0cd888e82a7) (w 0xf3e01484348337 0xfdc20d875100c1 0xd8c77283ce80c3 0x3ab43cc8a5714f2)))))) (q (q (q (q (q (w 0x15d42b58be51462 0x18454b43cf86be 0x24fc68b8b4a80c3 0x42419e87610e56) (w 0x28c45ee82da87af 0xfdc2ba856b1d5a 0x36fa1d4c3a90766 0x107c50c87bf0bae)) (q (w 0x18c41d483190c9e 0xfdc03083a70dda 0x1864a289790ad2 0x208c1ea8a6b0cc5) (w 0xc543df82ed0c9e 0x16fc2eb839f079e 0x15ac2b4815306be 0x37320a9c2490aea))) (q (q (w 0x11a414882b70d16 0x4240a983ef02e6 0x1c3c030891d0336 0x25e42ea84110a6e) (w 0x24c1b24061928a 0x223c0c381af15c2 0x8541098b6d10da 0x1866bf824900c2)) (q (w 0xfdc0a085b50229 0x247435e8a5d1b32 0xb946708199147a 0x143401a829701f6) (w 0x255c0a9c70f0492 0x1dbc2ea84110ad2 0x30a4351418780c2 0x329a030c061030e)))) (q (q (q (w 0x363469b8c550472 0x66612481878a1a 0x143408e80dd0635 0x1dbc0cc89568337) (w 0x1842b488a90af2 0x4140e540619afe 0xfdc54b8271009a 0x1fca026c213076e)) (q (w 0x25ac18d41998252 0x223c026891d12c2 0x15a46a48c730332 0x22a42bd894512f2) (w 0x15dc4ab850d0afe 0x882026c0611302 0x18402685d50822 0xb241a68384809b))) (q (q (w 0x323a030c2491e76 0x255c4548d4918e6 0x6be2e780148333 0x22e4221844d1996) (w 0x72e12486a70a1a 0x1c3430f8b0912a1 0x17540e586cf0822 0x15dc2bf81990d4e)) (q (w 0x16220ccc569009a 0x24740a0833d16c2 0xb94647897501e2 0x15a42da803512e6) (w 0x22a40cc8981009a 0xc0464741cb995e 0x1a6c286817912e6 0x26042b481cb035a))))) (q (q (q (q (w 0xc2402a41cb8332 0x10446208d5317f6 0x255c2bc88a90baa 0x1340cc89810396) (w 0x25d202ac2490ad2 0x666120861f016e 0xe402a888f009a 0x1561f482ea809b)) (q (w 0x2f4c2f68e850635 0x1bcc4ab41cb811e 0x87c57080808443 0x1344b680818b96) (w 0xaa211cc0390ad2 0xc6c543826b17e2 0x1a642fb82951766 0x1ada120c2910d5e))) (q (q (w 0x1c2c026896d043e 0x8e620880390472 0x144c2e2867b03c5 0x8862c2822084d7) (w 0xc0429742719302 0x24740b98cc8852f 0x40402c83b5152e 0xbae2e588a9111e)) (q (w 0xe4026896d0472 0x5040b381a88603 0x43c458895682cf 0x37406041a981e2) (w 0xcda060c9570a1a 0x247435785c5044a 0x17a206ec3b5152e 0x3741008209108e)))) (q (q (q (w 0x6a42e580c102ce 0xc0411c88a90ad2 0x9c4026803912da 0xe44b682391152) (w 0x874359404d809a 0x306124840702e6 0x203c1fe872b06b9 0x37619e85e11242)) (q (w 0x323a0b3c3c104a1 0xd462041a9852e 0x9041488c7c8473 0x694648831a8483) (w 0x274c62a80b084a3 0x2ac03e82c884e3 0x92434d8186852f 0xc0601c8569030f))) (q (q (w 0x315414589d310e5 0x2fec62284e104ca 0x8746a985f7039a 0x22a402689310492) (w 0x25b418089570af2 0x1a2471242658072 0x192c37a8c89133a 0xc2623486ab0b6a)) (q (w 0x198c0a082cd0381 0xa2c3c886350dbe 0x4e437741c185da 0x4e6365819f140e) (w 0x199c12d84491969 0xf244ce86f91696 0x96e57181091bde 0xb2c4e981390591)))))))) (q (q (q (q (q (q (w 0xc2457181c104b6 0xf5c413885108d2 0x16fc65b85b90f62 0x15a42da85d70bb2) (w 0x15ac367894512f2 0xcf44ba83e10aea 0x22a40268931043a 0x1f6a0e0c2490af2)) (q (w 0x1784326880f07ae 0xa5a12dc10901ba 0x98c40b86c50712 0x1394277886d16da) (w 0x9c214bc249043a 0x6740eb809b0132 0x2db419c800b02d6 0xa5c12d821110da))) (q (q (w 0x15a410e8ae10382 0x15ac367894512f2 0x15e445483e10aea 0x25d44b6804d1262) (w 0xc1c195400b8492 0x101c0b982d30272 0x9241f085b5043a 0x3304032824a8137)) (q (w 0x4e612489570212 0x21b45b68233057d 0x92409c84e509de 0x8441a8886c8273) (w 0x247404d81390402 0x22a41f085690016 0x24c44b689570af2 0x21c5c2400b809a)))) (q (q (q (w 0x924148824b18fa 0x223c132800a8137 0x7a2005c0390602 0x264451283c71696) (w 0x1d643ab8a57132e 0x16fc2dc8be50742 0xcf42bc85750bb2 0xac404b813c8273)) (q (w 0x10ac162807d168e 0x92410e83e11a3a 0x4f401687268383 0x2640eb819d03ce) (w 0x70420489d30562 0x87409c8fe110da 0x1b3c4a289790ad2 0x22a41f0888f0212))) (q (q (w 0x92449889570af2 0x354c2708c44805b 0x101c0b981fd1882 0x15e445485b5043a) (w 0xb448e893112ae 0x1344b683010016 0x26b442c41398072 0x2b84203817318aa)) (q (w 0x3f8443684c30466 0x25b444789570212 0xb448e81391882 0x22a402689310016) (w 0x25b418089570af2 0x3140fc400b8072 0x944639819d143a 0x1aac6be821d05fa))))) (q (q (q (q (w 0x255a016c2490a1a 0x15fc454857703ca 0x1144c341398b6a 0x267c4de883b13fa) (w 0x11635f88051006 0x17442e781a504f1 0x24c42b4802d00e6 0x22a42bb8957009a)) (q (w 0x1146c7886d0afe 0x25e44a2857b0ada 0xc444de8c14805b 0x31a4055828b1072) (w 0x7441d38bbf018a 0x25d4124826300e6 0x1146c7886d005a 0x25e402689310ad2))) (q (q (w 0x255c2b6857b128a 0xb62bf88a90aee 0x4e401680c11239 0x15fc454804d1262) (w 0x8e44ab402d9302 0xb44c0857700e7 0x25b4447800b0e12 0xf046f7400b8072)) (q (w 0x2ae10e82d2805b 0x3d44c082211151 0x306005804d1262 0x31ca062c77706fd) (w 0x9ac339868317ae 0x93419b851303c6 0x24c411b80f50ad2 0x4e600580c1009a)))) (q (q (q (w 0x11bc18d8de505ed 0xadc14a8c7d0c2a 0x4f635785f70522 0x247401983a701d9) (w 0x31b41358c3118e6 0x36746a8824d066e 0x42411b86bf0ad2 0x26044ba863312ae)) (q (w 0x4e4026893101ea 0x2c44780c10de6 0x2f62005c00b0b96 0xc41ee40c18c9e) (w 0xcd40bb40318492 0x8dc01880d3065e 0x17243834097812e 0x2e01c800a8273))) (q (q (w 0x14bc69b82fb0d1d 0x5de4ab876f0a1a 0x15e4454822f0395 0x24c4005856902ee) (w 0x5de4c0896d009a 0x14342978d370335 0x2c2b489570ede 0x73462a419b9302)) (q (w 0x15a40b0802b0c4a 0x15e4454822f07c2 0x134498896d0336 0x310412489810016) (w 0x56c199402b82ee 0x56e0058195031e 0x255c7398165191d 0x15a44b6802b0aee)))))) (q (q (q (q (q (w 0x33c347402b8016 0x1dc0c9417785f6 0x22a40928e5502ca 0x56c0bb89570b0a) (w 0xac4aa89810476 0xae02689310016 0xac620827b0015 0x14340d4400b8072)) (q (w 0x60a015c9570ede 0x203c5308761003e 0x7c282879a809b 0x404103810b0206) (w 0x404103804c803f 0x13940468cb2809b 0x1347f585e310da 0x25e400585370056))) (q (q (w 0x25b44548207128a 0x276c4ba402b911e 0x255c42281d30c66 0xf0c4e581c50e56) (w 0x25b419e802b1302 0x26a015c88f1152 0x26a081c91d0482 0xac04dc91d027a)) (q (w 0x42e03e831a8057 0x114428686ab1995 0x7c3838974827b 0x25144bc800b0a6e) (w 0x4f44ab81b50206 0xac44788a912da 0x74c319820a803f 0x404698872b108a)))) (q (q (q (w 0x16c44c0809b0786 0x223c454802b003e 0x16a40c3401f92da 0x27b463d83de8057) (w 0x16fc0a381b10e56 0x2f1c407880514c2 0x26e08485e301ba 0x1cac4de835d1315)) (q (w 0x199c4078803028a 0x37619e89ef0bb6 0x42406e83090135 0x14540b5854c8137) (w 0x8444368b6d0672 0x1aac4a284690136 0x42406e85b5043a 0x2c4bc8411035a))) (q (q (w 0x25b43678ae1052e 0x223c00f802b12ae 0x90c13080608057 0x247435780ab02e6) (w 0xae00f802b00c3 0x32bc62a85cf00b9 0x267c57d80cc80bb 0x26e633880514c2)) (q (w 0x2db413183891fc9 0x26c27284ef10da 0x9240e283a7043a 0x7cc0f6854c8137) (w 0x2db464480c90d12 0x274c167809908d2 0x8444368263085e 0x255c0e283a70136))))) (q (q (w 0x1c2410e86ab00ba 0xac4c0801f0016 0x184124888f12da 0x2a44698401f803e) (w 0xec41e0878c8057 0x223c08080a28137 0x54a051c88f0426 0x2ae49885a90d36)) (w 0x2c05584cf1301 0x7c498888f0426 0xab92da 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1126006022265348148),(3,1182071540368354799847419608234572676480573463),(4,138555109974229),(5,14429167669),(6,117112150016204),(7,8302021209458690121872),(8,3579078225696647258134),(9,15369429044),(10,14631420108),(11,100609676443681),(12,16979255381),(13,1866192151478474986872263139205125),(14,103372234393061831329112146),(15,74961665925832063668625448),(17,123709823770784),(18,25388807397082652425232390),(19,454916894517534775),(21,37783433282875301598502932),(22,20771337592410081520240229894234497077),(23,8117414157133615882292),(24,4645149701522125344558157210394757),(25,8117414157133615939717),(26,16644874453),(27,51509734987502575441508606129801043986),(28,249),(29,15101280465),(30,8117526749872475127860),(31,8449410521610939695156),(34,7160000107138863617761387345272885),(35,4612068860133533679645),(36,144296507045551177302638306354150819381277),(37,3136266277794537988117),(38,480496316330930799062082827705543655923737),(39,539804727765020336780639010951),(40,6267574085787558647063809985314869),(41,56221544604673610776739880),(42,9335083920729994043432),(43,8191210140627507470471),(44,1116978479695929377),(45,1531277205459083284),(46,9150553451588011597864),(47,14631444625),(48,9150553440593230872616),(49,7637843850511506276487),(52,10330469431197724491796),(56,67102504229050576106823822),(57,16643686441),(59,84121834545192),(60,12953264180),(61,9195020328),(62,139101174456467),(63,8322211925),(64,1139534415548571805),(65,84121834528808),(67,9195003944),(68,274852008640747215059243237398),(70,9731907624),(71,10268778536),(73,14430101657),(75,334875902765639993480472432171370868252805),(77,14610384314609596538926),(78,124825059254939726519672836),(79,14906410421716555046944),(81,74959009063190318209736733),(84,869281050014056581),(85,5030592243830835939912499608330280),(87,240186059804080545189710766105),(88,549702807765550169408197017732),(89,56497869158019043824793587025449263124),(90,8781650092566125265071),(91,15369691282),(92,107),(93,4612068860133533548573),(96,309518561423967999809823391788),(97,63473172402020505524933309382638649388),(98,8052879213940194637141775860572164),(99,436896998315434009),(101,1531271707766267929),(103,8301994206003068969000),(106,3579060210200840953884),(107,3579082704007037354001),(109,12544200348019135275027),(111,841870561786871402707760619572),(112,3062407236757427003399),(113,51513264173823492832552645276297535510),(114,1032478868691268590847188967502),(115,562985691240636436),(116,562996686356914205),(117,1139516821147459636),(118,37783433354932895636430868),(119,16711606324),(121,69291688617451579442859294326733873172),(122,16980385985),(124,123709689479301),(125,1098999269652930694),(126,32040113279997874037760032),(127,2821381868268127356707595703803203007013781636),(133,1139516821147271300),(134,1860087262558822487),(136,37783433354930146722947097),(137,436899745752399889),(138,4501428926438655303702),(139,15237402456538739040278),(141,436896998315573313),(143,86321663205428),(144,1245208),(145,117107988783156),(147,1013431976244519057),(149,846760851511083048),(151,117108257234996),(152,86321663090740),(153,77380587633871626777886892),(154,117108525670452),(155,117107988668468),(156,125909182701783),(159,16912449588),(162,1860053720004730927),(168,932333093527847048),(171,720660063153455144),(172,226514227404901),(174,138552828133500),(177,959367336682528904),(179,11363757328498583478292),(180,1878068120661958733),(183,9445602261083559796881),(184,9076798001593969688708),(186,968374534258720808),(189,11419342031400631746601832842664817802642496626710),(190,130856783569041),(194,93097618525725993520513029),(204,136353871503401),(209,15385147560759206051860),(210,117108525670534),(211,17614218285756137113753512616315420700),(213,188022595969046),(215,122609976590540),(217,138552692973661),(219,79327843672023878054033827887398684921245696941826068),(221,11363757335096324431892),(222,9298190418837270208552),(223,33249039131141550169653268),(224,5131994387421347923137659401281589),(225,563009333357953084),(227,169882935926844),(228,123705326895156),(230,16980418765),(231,28413151353713248545480726),(234,15385147566805177770004),(236,96768030212136),(237,1153045214564941969),(240,2150183032292206961375767593132057),(241,1126023616599310493),(242,122060220833949),(245,125905154768936),(247,123709353992340),(248,37783433251346255580471321),(250,1098968479300739124),(251,91270472073256),(253,7010586994712637522066),(255,462804790350093481308189430282135533568004),(258,102770058244427991996243973),(263,436896998315434013),(267,73751411773994998611091508),(284,16644743209),(286,139098422173749),(287,1835104),(289,106114751766568),(290,1445708812538994720),(291,97318390079528),(292,163),(293,68915892985494116223066152),(294,1013431975707672733),(297,95118829191208),(298,15973015592),(302,932341890627543176),(303,10773348927599370608644),(304,106114751782952),(305,106114751537192),(307,90718635196456),(308,97317987590184),(309,1013430327111295126),(310,97318524297256),(311,125905692565556),(313,125905155432500),(314,100617059360808),(315,959372835784204340),(317,15369691289),(321,32038895686787773938122796),(322,37782510945686461541261367),(323,1139547059931316288),(324,96218475716648),(325,11745419304),(326,11208286248),(327,100616522227752),(328,12282290216),(329,96768164659240),(332,2040023),(333,2028468767024467566144278549995545),(334,864788446912544809),(335,309512213530271240344721235990),(336,28412966877248819520938009),(337,139103590449316),(338,3579060199205053571094),(340,792724804889280552),(341,37783433354946641343520793),(342,96768164429864),(343,7140250064340820585500926894383129),(345,7748189982017836973216184903639084),(346,1031448572635545640),(347,124258102992936),(350,93699942342885263978979381),(353,14647097636781151133702),(355,136354543165644),(356,102266259734690),(362,1031432078687051909),(363,9335178527112722612397),(365,436893149622157344),(366,130303738839080),(367,123709890871453),(369,1139511322648936488),(370,9335169512216416673949),(371,8449626697142906290228),(372,1860087257726902312),(373,74961702819299870122713141),(375,1720545485649223727),(376,14899929298),(377,210014908588079),(380,1216014784571498502),(383,479135186863242093145582478421381026463748),(386,5645379300722706219048),(387,999899734335553686),(389,869289846979493928),(391,1387177408666705940),(394,262470492037476332793661702193),(395,1540278906820091926),(397,9798992004),(404,609123627825693949460714111016),(406,9445746398265291145376),(408,1153045214564884640),(409,84122438541352),(417,37782916652440197487820817),(419,12282388532),(420,12550823988),(421,12013690932),(425,106113879121960),(427,1396146124611772457),(428,134155787608104),(432,106115556941876),(435,103365100077108),(436,1098981675118133300),(437,1098981675118002228),(438,1098976176620339252),(439,9002857882567748780084),(440,16712122420),(443,27808503967427209403219985),(444,563003284097843229),(448,104465886920854),(449,1098981675722113076),(453,1031427679298043956),(455,671105070465212501),(456,1031430428077113396),(458,1711436584052023349),(459,103065538303612107117674551),(460,29319919527919614054105110),(461,16912449632),(462,125905893629992),(463,6490633545776819385620021253677088),(464,1012754948353597334298070089753),(465,125350097354793),(466,2398346975800010866708),(471,959350843269857414),(485,1002834194205556931943454638084),(486,106115154362503),(488,103916399468596),(489,1139514621251829812),(493,139101174472756),(499,139100905775156),(501,4612122919271846354961),(502,113260906021007),(508,121510330744989),(513,33249039122131600122552345),(519,37783433354950489970221076),(523,1787984032748314628),(526,1112510068535476429),(532,3726535066004918345753),(536,1441187618577653777),(537,139103053660317),(538,32040223973969267557703684),(539,3911115110478942625798),(540,32039670540121858879045636),(541,117111746961561),(542,86321663098932),(543,66196547806157397262729348),(552,139103053717710),(556,517249969381982002508687944186045084901422),(558,1098981675117879348),(560,179225630400518),(571,122060220711059),(583,15053020595190753755202),(587,11806479192864413949969),(589,56497869158019043824780075128464867353),(593,139102919499972),(596,1711436586065436741),(600,1099004218328096973),(607,4612100396326712680468),(609,1139536613564719249),(614,2251609936497299083896645445173292),(619,544756488549490770724594622609),(622,6936696433976699617332),(630,76473708738658527365038268),(651,16443416628),(652,16443547700),(654,16442687540),(662,120960574849172),(666,1130537661654278292),(671,1860038328989442070),(672,9445872513898733871156),(675,122060220588179),(676,9076897063189559279668),(677,123709488226454),(680,869298643609600052),(681,619044981234851520566003335322),(682,2398355975300804952081),(683,1139547059999383758),(686,124826092304153396034289690),(687,851275997957562420),(689,1153060604707446836),(690,125909249073204),(709,168797668150216573936684183442075429158916),(715,124807187562548),(719,6308091860250353609142682482032660),(726,1117010918040322100),(731,118208037281844),(732,14610298741271156064322),(733,9445872512250003554356),(745,134698496589876),(761,77380587498732847335899188),(762,27112800355),(765,7859114711802325475380),(766,1153027618351751220),(772,129757741613220),(781,123709353599109),(782,118211795263540),(786,122060220416132),(791,959372834039341206),(798,135802303840308),(803,130307430383788),(804,138554371571884),(813,968374536339898420),(816,14905446628856040898589),(820,139102516387892),(823,1491011),(828,9002853371271070253108),(842,117110606028852),(846,1139548711078764750),(849,1736788),(858,8302034736750716412046),(859,9445849982156366151837),(860,2097401),(861,1585320400316006429),(865,1711436585125814331),(867,73752592523240603670225044),(876,1711436585126035516),(877,9150575969586484781190),(878,14020088505352482988085),(882,351319804805693444),(889,15101255893),(893,1139516820543406132),(894,210013231112254),(899,15369691342),(906,1769950938648330244),(907,1787965337157812228),(908,4612100396326377136148),(909,1585320401457127441),(910,1823994134176776196),(911,3318039),(912,1842008532686258180),(914,15385147558008749203476),(917,3547445),(919,19948751844240868136501252),(921,15384998935372755279892),(922,3318025),(926,3350797),(929,3481873),(930,3547409),(934,1753174),(937,136349710696585),(941,3449113),(943,3514649),(944,3547417),(946,3219739),(951,16980549716),(952,3547421),(953,1585320401322614801),(957,117108257243269),(959,1116971878934913049),(963,3547433),(964,2150173130585465956269840052797468),(965,14499618272979467206722),(966,1783483730447679532),(968,1819512527466643500),(970,846783026873813153362249105484),(971,125909182619801),(975,51177427936563469212387987540404125700),(978,3137847),(979,959354692097482888),(981,3547447),(993,3547457),(995,1720443783642538031),(996,37782953658532082238308398),(997,436900845264027665),(999,53171269989667405922270528087676682269),(1000,3252551),(1003,14942340130748496445506),(1004,26643038307),(1005,14610298737421724516418),(1006,27381235811),(1008,1878068121400131634),(1010,2793793),(1012,37782326446705681499455508),(1021,119688268305299409180672066),(1033,210015110283343),(1044,1860053722890649650),(1049,1711436586065633372),(1050,9335065928322052685958),(1067,4612235510914549817373),(1068,136354073264332),(1080,13960249479),(1082,1540282755445891091),(1087,4612122915424361177113),(1097,123707340300436),(1103,210023565738031),(1113,4612109404625277739030),(1115,77380587633871626778149068),(1118,250093206785087918140614320157),(1119,100617260679231),(1122,140752589652113),(1126,12282380463),(1143,29319919527907518755242016),(1155,4612109404625479065625),(1183,10330559516384881221654),(1187,136349240836228),(1205,117110270566547),(1209,1139531666433941652),(1213,10330568516986596392967),(1219,210015110283326),(1220,1540282755446382614),(1223,11806353092076122742801),(1226,3383639),(1227,3383607),(1229,18740379584583234373206036),(1231,3416445),(1232,37782916796576829731733536),(1234,37783433323428041827393568),(1235,1860039978256883737),(1246,3383679),(1248,4612122919272450531357),(1250,26297272838396777641328665),(1253,11363757328498918924313),(1257,106115691282594),(1258,106113140965512),(1260,16980582625),(1262,136350247157824),(1264,125357210992681),(1265,4501501003276764282912),(1266,135254628819094),(1267,14020912673430744506413),(1270,3416405),(1273,3514721),(1278,210015110414430),(1279,3449173),(1281,1153027620096893081),(1283,1103486374928408733),(1286,210015110414398),(1290,1720443783441031223),(1291,3137857),(1296,1441187618577842208),(1298,11363577185613537116185),(1302,1112493574183149725),(1304,262470492037476332793191841836),(1306,16980549684),(1311,1117016417478754461),(1314,56494056015493839418056447216622551044),(1319,139104865665236),(1321,13758939272),(1323,3416373),(1324,1153060607593439420),(1327,135254360342663),(1328,13023815693936053395461),(1331,3514709),(1334,8301994186211859808392),(1335,1153027619761283225),(1336,116010759012502),(1337,959354691829022854),(1339,7010483406423381401742),(1340,15384967400829514850324),(1341,7449665575),(1346,8302034749398522790045),(1353,30527775292244086355132436),(1359,117111746961556),(1362,208915598639164),(1365,3121463),(1367,11806479192865823432752),(1368,28412966863738020437499911),(1373,4612100385331395133472),(1379,13023838211936069525533),(1381,3449175),(1384,1711498158918287452),(1386,68725181423645),(1388,1153045213960839328),(1390,1387141674270367780),(1391,140752589545625),(1392,139102919516317),(1397,4612122915425703395350),(1401,3514711),(1404,869296994543485073),(1405,208915598712924),(1410,29319919527907518889558048),(1411,1153045214363558048),(1415,1441187618913198097),(1417,1153027618351849617),(1421,37783433354935644885319712),(1423,28412966863738020437475350),(1424,210015110283311),(1426,1711436586065338413),(1428,1153027619291414685),(1435,4949474988139360190908788021829652),(1436,549700692219197857197966205078),(1437,10330613552982870114321),(1438,4612100396326712680473),(1445,14647012062339038109700),(1446,37783433354950489835978772),(1451,3579091735398031007769),(1455,11363577184513824161817),(1457,14942245541958624911366),(1458,135255098507462),(1461,1400670067352027156),(1462,136348636086288),(1467,1540284404713824326),(1470,4612100385331260874784),(1471,10330424401798990340103),(1474,1116972981131706408),(1477,7121289985950399873184),(1480,62870636653085369849487502),(1482,11363757328497979400217),(1487,16712122597),(1489,15790975927630359339028),(1493,93092785694959711948185629),(1497,135255098245286),(1501,84122707042440),(1503,869298643609600157),(1508,981902929958592674),(1513,87971467567237),(1514,1711436586065633340),(1518,15053020599039849799746),(1537,8191340761509778399374),(1542,104465887019183),(1548,1071978770998018193),(1553,12986944728737727643665),(1562,25994340335139282386731012),(1563,4612122919274463871008),(1564,436899197338763296),(1566,1396149973036507155),(1568,16644866089),(1569,1585320401255530525),(1572,10330613552982870097937),(1573,29319919527918514005606420),(1577,139102516822221),(1578,136354408882380),(1581,106115154256008),(1582,7674638256169058181253),(1585,1585320400853245984),(1586,14899929223),(1588,208915598712892),(1589,7707625167041847724932197085708316),(1593,136353871487108),(1596,10330559509787811454981),(1597,6896281739058667973788143892611076),(1602,210013029621815),(1609,8117436690524915531916),(1616,58337201673477412225163406),(1617,1139547059999326365),(1620,3579060199205053530137),(1622,15168102535),(1627,14942340134597927993410),(1628,1117016417478811854),(1630,12986944723789791100945),(1649,10330559509787341668357),(1653,12544240884268098854917),(1655,37783433354953239218593817),(1660,66800826099900788803485832),(1664,139104933036225),(1667,10738671751),(1671,309514329740872988338164072470),(1678,7121298999747663904913),(1687,12617964804669589348377),(1689,1396151622304153622),(1693,3579051193653321211926),(1696,12544222866020157857817),(1705,15973785815),(1714,84122707067025),(1715,36875853429412795251048468),(1721,16711950529),(1732,14093875475599671697463),(1734,139102651064525),(1735,1585320401456799761),(1739,14430101639),(1756,11437373174605322559513),(1777,1540278906014343187),(1778,16040706225),(1779,16040730801),(1780,104465887019174),(1783,262470492037476332793527459884),(1784,4612172460519766794272),(1787,4612181467719021535264),(1791,7600914342913118437519),(1811,1396163716931960851),(1818,136353803935839),(1825,15101255827),(1826,15101288663),(1828,262472003526792244406432153644),(1834,1116979029519540358),(1844,11363649242107862130708),(1849,120960574496901),(1852,11437373172956055117849),(1857,12953264263),(1870,959354691829022867),(1875,123707340300424),(1881,4612122914324849532953),(1883,122060220711065),(1886,4058720593213074628633),(1889,9445746397716004733073),(1891,1819512527936544812),(1897,14094852772111974023247),(1901,1720442135247331383),(1905,247614304797877565876598923268),(1908,1022575348376940506053578473478),(1939,1878099459092267090),(1943,114363102429320),(1949,105015642783906),(1968,8191210140627239084179),(1971,15089819494548301324294),(1976,136351724003460),(1978,1116978479696093205),(1983,136349710737540),(1990,3579060210200840953881),(2004,135805055565988),(2007,76171329678278180971454628),(2022,13288915055),(2032,3579091711206292094993),(2035,2535563671855448907461402672087084),(2036,563003285574426644),(2037,1585320401322582033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695798 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153415e850116d5 0x5042da86ab08d2 0x2c1fb899b1896 0x2ac4ab81090426) (w 0x24c444780a31152 0x1e7a051c96d003e 0x10c00d87eb0e56 0x62424d831f0632)) (q (w 0x1d64273842100d2 0x1ccc63185e30f76 0x40402e8957158e 0x25144bc800b076a) (w 0x177a00dc88f0426 0x13ac3e189f3073e 0x1b744d088451086 0x26044ba83b70c66))) (q (q (w 0x25e400582e5006a 0x25b44988213128a 0x318c65b85de80bb 0x1d843e0880f013e) (w 0x20147f540ab8ebe 0xc06d806f13da 0x10c39a871f02aa 0x27b41028a448007)) (q (w 0xc04f87bb14ae 0x2ac0c4893f0086 0x1744ab81090426 0x28c48e801b1152) (w 0x25144bc800b0a6e 0x25b4447801f1262 0xa425084388007 0x289428f85250bc6)))) (q (q (q (w 0x1d8452b89ed101e 0xa00dc1090eb2 0x38428f401f8472 0xe843ac801b13da) (w 0x178c2df85b917ba 0x1346318c430bbe 0x24fa00dc2070212 0x42439980070eb2)) (q (w 0x93c1514007840e 0x11147348b5f12ea 0x27b428f85250cda 0x42456a898114ae) (w 0x1dc40dc404392ae 0x1cf406c87eb012a 0x16fc5ee8c350166 0x310c2ef85e300ce))) (q (q (w 0x31e449f818918c6 0xefc0218759100a 0x81c08480d7000e 0x25e44a289570036) (w 0x1e4b685370016 0x13cc0388b911715 0x8cc42c8c55015a 0x6e1248ae107c2)) (q (w 0x16ac27c84d70381 0x92443682330036 0x2c4ab810901ae 0x7c00388a912da) (w 0x6e44780031262 0x6c38482491625 0x255c08480d710da 0x1c454896d0016))))) (q (q (q (q (w 0x223c0018931003e 0xed4214829a800f 0x264186829c8037 0x138c0a881fd01a2) (w 0x31545e480ad09e6 0x10e124821b10b2 0x10a026c4c31881 0x504032804d15c2)) (q (w 0x25e4055893f0312 0x3acc4c08411128a 0x22a408480d710da 0x2c4b682130036) (w 0x223c00f89570006 0x279400a4003800e 0x26c0148416800f 0x28942928afb0952))) (q (q (w 0x295c4f6899f028a 0x1c6435f87590eae 0x1404178401b8212 0x2c44781090a3e) (w 0xc2e586f312ae 0x26c57d80c4803f 0x1cac0a28843030a 0x7c3f587e314ce)) (q (w 0xcf408487190d7e 0x260437989570036 0x223c001893101ea 0x216200dc00b12f2) (w 0x50400fc54b04d6 0x8dc2e5824d0036 0x1bcc4ab8ad51152 0xc49880f51302)))) (q (q (q (w 0x255c56a88a900c2 0x24c407a89810de6 0x21c0de401b8006 0x13612482c88087) (w 0x2ca202ec24913a5 0x9242af40618492 0x1be124855080cf 0xf4a038c249177d)) (q (w 0x92457c40958492 0x26e12488348133 0x2f2204fc2490bf5 0x92468e40a38492) (w 0x3161248f3a8157 0x1b1a064c2491671 0x9240b740cd8492 0x366124862481a3))) (q (q (w 0x17f206dc2491941 0x92405840dd8492 0x386124824a8163 0xca2029c24900a5) (w 0x1afc0f841038492 0xc07a8981111e 0x5ac05b413d867a 0x8dc620824d003e)) (q (w 0x255c48e813d1152 0xc2e580030de6 0x31042a380b6803f 0xc6208139003e) (w 0xa00dc9310036 0x20200fc01b05d6 0x20600f80030b46 0x21b411a870b0d6d)))))) (q (q (q (q (q (w 0xedc39287bb161e 0x104400580811302 0x1bcc4ab81090036 0xe00f888f0006) (w 0x23c5298c551d6d 0x2602005c4690006 0x174216401b95aa 0x63c08c8332803f)) (q (w 0x66400140818326 0x90c00f40038016 0xa005c061043a 0x41404e40038072) (w 0xe9c63480ed1072 0x1afc45983ef085e 0xb1a00fc6330296 0x2762f885eb0962))) (q (q (w 0x4161e181c71395 0x260208cc2030301 0x4e60018963047a 0x3844018d8f16d9) (w 0x255c01a85bd05d2 0x4f60018963018e 0x8744368263003d 0x4f448e80451b1e)) (q (w 0x255c454803512ea 0x15b42bd857f0e12 0x25142ea80c70b7a 0x1b3c001896312f2) (w 0x3dc40cf8032803f 0x10ac12180c9009a 0x3dc2022c40700e2 0x1141308307073a)))) (q (q (q (w 0xb46b340458b6a 0x42435f833d03c2 0x3c9c3f7402d8a06 0x2ecc3ca8405181a) (w 0x247414886ad008a 0x25143ed87d9005a 0x17dc2fc86bf12f2 0x1b3c00489570a06)) (q (w 0x2472022c00312c6 0x14e40a5845f056e 0x27f44268acb062e 0x8dc022864d0b86) (w 0x140c2c285811152 0x258c00485f712ae 0x25b436785690006 0x50408c4045803e))) (q (q (w 0x3841c3806516da 0x211414886ad0ec2 0x444634833b123a 0x1afc08083c3020a) (w 0x2d92063c9750c66 0x1b6c33d868308da 0x13c4287843f03c6 0x16d454281270076)) (q (w 0x1b6a064c61b046e 0x10fc0d08c0300ae 0x8c1638859024e 0x258c0a5811507de) (w 0x186c11b86bf0006 0x19d423c82b680af 0x1ec36d80fb0a5a 0x32402b891d01c2))))) (q (q (q (q (w 0x25144ab8789093e 0x22a44b6856912f2 0x39e43d28a0c81f7 0xf040608def0203) (w 0x42435f80ed0762 0x101c6f440ed8b02 0x3840438b85069e 0x3b407d40e18522)) (q (w 0xc4b18979128a 0x69a076c9750c66 0x267c56589e71312 0x21341fe83fb0e56) (w 0x27f408a88511096 0x3b4244864d0b86 0x31c070891d0296 0x258c4bc804512ea))) (q (q (w 0x24c400f86bf0006 0x1b6a022c88f0272 0x15c22681ef10e2 0x255c01a80e1123a) (w 0x17042b8803b1152 0x25b4022854f0ae6 0x223c0018963003e 0x7e09c89310ad2)) (q (w 0x1cac18781671c91 0x11635f8459108a 0x25c0188f2f07d9 0x6844a3803b08ae) (w 0x8dc0fe81f9033a 0x101c2fb8cad0d5a 0xb540cf804c8063 0x3dc421584570066)))) (q (q (q (w 0x17dc0388bb30062 0xc620386ad046e 0x1b443e4833f1acd 0x16d401882ed008a) (w 0x258c28186bf0ad2 0x22a40d9896d0006 0x15c43ed87d90b0a 0x255c2c0894512f2)) (q (w 0xc62fc86cf0012 0xc3c0b38b211fcd 0x1fd4579872b109e 0xb448e80310f2a) (w 0x25e44a287db0fb2 0x258c28181090bf2 0x255c2b885810006 0x72016c6cf0012))) (q (q (w 0x213448e8acb0d5a 0x19342e189fd0542 0x255c281802d098a 0xc4b180090bee) (w 0x4e400f8c410d9e 0x25b200ec88f1262 0x2474148810d118a 0x1eac5878db910da)) (q (w 0x31a442288390f86 0x15a400489750c3e 0xc4b183b70d9e 0x76c2da8794803f) (w 0xd0c0ea886d0fde 0x258c281810912f2 0x255c759896d0006 0x285c557402d911e))))))) (q (q (q (q (q (q (w 0x359c19f83150186 0x18cc31d87d91d8e 0x15c43fd87d7005a 0x255c08485030b02) (w 0x15a44bc8945003e 0x1044367870b0d7e 0x223c0018963076e 0x3b8a00fc01d0272)) (q (w 0x29e41b185390052 0x255c08485031312 0x2b2c5ea89750012 0x27f4425884d133e) (w 0x122432685c300a2 0x1b3c1db86bf003e 0x25e44a2801d0272 0x760018963111e))) (q (q (w 0x39246f7864f0201 0x7e1e083b10b86 0x7bc2ce8e4900ad 0x3c44b683fb04b2) (w 0x5144d38e7915ba 0x258c4bc89450056 0x244ba86bf0006 0x38448e40298d9e)) (q (w 0x223c06388a90052 0x211439587ab1072 0x1b3c00489751066 0x244ba861f0d7e) (w 0x204c15940298d9e 0x38200fc3c1003e 0xa400f891d1882 0x25d44198839137a)))) (q (q (q (w 0x223c4bc89450012 0x1afc367800312c6 0xa9c03587208053 0xd545d9829112f6) (w 0x247441486ad0682 0xbb417987d905ea 0x1f6c24780c3003e 0x3b4c1ca86d71462)) (q (w 0x26544de88430bee 0x299c4ba87610f0e 0x18cc31d87eb0fc6 0x4242818b4d0a3e) (w 0x25e44a2802912ae 0x740018963111e 0x15a00fc1390d7e 0x269c4b6859d0192))) (q (q (w 0x31c45480e1123a 0x24447800312c6 0x20e424f81390d9e 0x7435f86390da6) (w 0x244ba861f0272 0x24c400f81390d9e 0x255c084840e8053 0x258c00f86390052)) (q (w 0x1afc00e888f0006 0x2e5200fc9310272 0x1d9438a819704ae 0x5241ff82830f66) (w 0x261c59083930296 0x26f42ae81ab10ea 0x211441c872b132a 0x170435f8979128a))))) (q (q (q (q (w 0xa600189630a12 0x26f44c38b210505 0xa436b402b8b82 0x20ca016c6bf111e) (w 0x1b3c00489750052 0xac3f140298d7e 0x4240e7851f0296 0xec41e0802912ae)) (q (w 0x7c2e08509005a 0xc4b1888f12f2 0xcc200fc139003a 0x25b41148ad9058e) (w 0x25d430f8291021a 0x1b3c00189630012 0x21b448e8b3d12ae 0x1f0c3d58b0f1b72))) (q (q (w 0x2a9438588451072 0x1b3c00f8411076e 0xc4b1801d0272 0x19cc29a4009911e) (w 0x7e2338062803b 0x27540ca812d1efd 0x293c04780298446 0x24c4015c0031302)) (q (w 0x8e4527402d8012 0xb601680031302 0x184005826100e1 0xce121804c8063) (w 0x21b2022c0290011 0x2014127877306a6 0x15dc08781a30fd2 0x24047804512ae)))) (q (q (q (w 0x15e014895680a3 0x1865018a6f00e1 0x18e4ab862f1151 0x258c57585bd07d6) (w 0x38d2035c0090006 0x3dfc03540718006 0x15c045808510da 0x24001896315d6)) (q (w 0x3dfc74e894680af 0x88c0148e83010a 0x24c402b802c8053 0x1ae199818a80af) (w 0x62a015c02b0011 0x255c454822f071e 0xc4b1804500a2 0xac004808f0282))) (q (q (w 0x18a015c0571262 0x293a022c5770afe 0xc00489810052 0x321401b835a80a3) (w 0x2201bc33d029a 0x12c5bb40298052 0xdc014895700b6 0x26544de89ff1642)) (q (w 0x20e441f87ab0e56 0x1afc02286d7108a 0x258c4bc85bd00a2 0x50449880090006) (w 0xd5a014c02b00ae 0x2c2015c7c70f4a 0x2ac4161403780ba 0x1cc19e85031fd2)))))) (q (q (q (q (q (w 0x2474018802b0f1a 0x25e44a2870900c2 0x1c400189630baa 0xec436780091262) (w 0xb41e188a90782 0xcf402440298052 0x7445b402b87ee 0x22a42d481290876)) (q (w 0x1c3c01a89750056 0x17540048979128a 0x293c2de80290822 0x258c03f89810ede) (w 0x53c012402b8006 0x1cac15281bb06b6 0x36244e0885101aa 0xcf41fb802b076e))) (q (q (w 0x16f4014800902f2 0xeba012c00312c6 0x25ac035402b823a 0xb6094815f0432) (w 0x77c0ee8c530aa5 0x155c1c08a710d3a 0x251c4c0828f003e 0x644454811d07d6)) (q (w 0x255c016877b02c6 0x25e44a2821501fa 0xc4b185bd0052 0x2474004815f011e) (w 0x2eec436401f804a 0x9448e815f003e 0x1e5200fc009011e 0x19b42be856f132a)))) (q (q (q (w 0x22f447787b9048a 0x8342de8321131e 0x3c4549402d876a 0x25d4016886d1aca) (w 0xed41078957006a 0xc4b18979041a 0x240af8029003e 0x63200fc025123a)) (q (w 0x255c4b581290ea6 0x12fa016c21902be 0xedc2bb8aeb0096 0x22a4016807f0236) (w 0x240018963003e 0x7e0148025123a 0x8ec7bf830514e5 0x24498896d019e))) (q (q (w 0x3d400d4025803e 0x255c00f896d1262 0x2a200dc8a9004a 0x8ec0408f7f0106) (w 0x7c4b680091262 0x379c156401b8036 0x2b6442c4025890a 0xa61128b0715be)) (q (w 0xc9c43680a701fd 0x3c401583a50626 0x1dbc2cd80cd1ce6 0xed428d80290e16) (w 0x2420888a9044a 0x1fa014c01f12da 0x23c014895701d2 0x6c001800912c6))))) (q (q (q (q (w 0x29b2015c8a9123a 0x244ab861b1efe 0x10a016c01f12da 0x3c40734043824a) (w 0x10c7bf8045831e 0x6400f896d0462 0x24047802d00fe 0x258c48e801b0056)) (q (w 0x11448e40438006 0x7c4b680090462 0x31a45558d32808b 0x10c4ba80450282) (w 0xb403f83b7067a 0x24740158009011e 0x6e00d800312c6 0x7c4b6808f1d4d))) (q (q (w 0x36a00dc0090036 0x166c527402b814e 0x25d43cb8956805b 0x6c004861f01d2) (w 0xa2021c01f12da 0x293c14384a308f6 0x17a401d80431302 0x25b40048003044a)) (q (w 0x24c2014c8a9003e 0x25d2022c98101ea 0x8245278a930f2e 0x24c438580f1076a) (w 0x3c3a98c5b031a 0x57c2f585e90076 0x2400d8003044a 0x2474436801f12da)))) (q (q (q (w 0x3102007c8a90052 0xb1c0218981039a 0x22a400f896d0036 0x37fc53b81fa8053) (w 0xee0af8407031e 0x7bc52b8bab12e9 0x108452787bb0f2e 0x24c438583b50412)) (q (w 0x173427b85f10076 0x240018225058e 0x21b4192801f12da 0x3c014891d0036) (w 0x3d840fd400f9152 0x8ec0af84071126 0x24c411d803b0b9a 0x247442287c3092e))) (q (q (w 0xf0c35f80430dae 0x3c2b4802d1302 0x2400d80031152 0x3e436801f12da) (w 0x2f4c72a8f7f031d 0x7c4b682311a0e 0x3e00780298012 0xc52787971881)) (q (w 0x2400f896d0036 0x148c2228486805b 0x43c2c28ba314ce 0x25d43cb89570a06) (w 0xb44c083c30c3e 0xc4b1801b1152 0x22c00f896d09fa 0xe40148009001e)))))))) (q (q (q (q (q (q (q (w 0x21c03d831a8007 0x3e020831a8013 0x5200dc2610065 0x7e2e885cf153e) (w 0x1c1c27085d103f9 0x13bc05f40299aa6 0xb60368211064a 0xce1988ad90659)) (q (w 0x317418d8075009d 0x10e02f80990077 0x792024c5d1035d 0x3e406c401f803e) (w 0x13e72180b68097 0x7400681e30029 0x87c2ce81ef0046 0x7602f803a801b))) (q (q (w 0x17446cb84770635 0x164c22884550146 0x1a6c28689730a62 0x3914234804a8047) (w 0x107400a403b8b96 0x17442e78a5f07f2 0x143400f81e5034a 0x5840498006803f)) (q (w 0xc2003c46914a6 0x1aac003404b8e12 0x8e6c68022800f 0xd2028c2610099) (w 0x19e402640358072 0x16e2cb860680af 0x142c6f1831708c1 0xdcc33787d10e2e)))) (q (q (q (w 0xe0c02640618296 0x7dc2b18289012a 0x18e001807703b2 0x4ac0fb828b0129) (w 0x7d4031831b0106 0x9ec44740638006 0x1e4498406b92c6 0x15dc1424071911e)) (q (w 0xa3418d407380fe 0x1d6001851906b2 0x146416c82dd00b5 0x16e00181eb03b2) (w 0xd44ab80731239 0x1ae001807100d6 0x4c400a85d102e1 0x29642f9867b0c82))) (q (q (w 0x2b841f3854109da 0x15a00ac0030b6e 0x2b412e8cf90606 0x86c051805f1832) (w 0x2b8421985ab00aa 0xc04681eb0a32 0x162c2dc8c2280ab 0x2dfc59d8c491696)) (q (w 0x17e00180ea80af 0x15ac1088c7900ad 0x16c02840578aea 0xda403d834903b2) (w 0x7ac28c83610722 0x17c021405b8006 0xc10e85b715c2 0x267c56880de80e3))))) (q (q (q (q (w 0x5ea039c00313da 0xc35f89790296 0x15dc00a89808103 0x258c2ea870f0ad2) (w 0xd44ab89311f1a 0x130c62a80548107 0x5600181eb002a 0x1a2c344821702e1)) (q (w 0xc2db85190cfa 0x216631831480ab 0x1cc3dd88051442 0x30dc1d383ad0b7e) (w 0x544c086bf16fa 0x25e4041811310da 0x258c2ea870f03d6 0x255c1fb8c391f1a))) (q (q (w 0xc4988213006a 0x35043f287ce802b 0x1cbc530802118c6 0x1a40c48143028e) (w 0x1f3a010c5790426 0x1d843e0880f18c6 0x8610980210ebe 0x44c01084e705b5)) (q (w 0x544548f750af2 0x24c410983f71872 0x25e401a895702f2 0xf6c36c8980802b) (w 0x18242cb8631074e 0x267c6a08445056a 0x21b47f5880513da 0x16c45483530af2)))) (q (q (q (w 0xc0f5803512ae 0x2474035866f002a 0x1bf463c82fe802b 0x26f43ad89f3187a) (w 0x1ef43e08041132e 0x288461c838b0f72 0x19bc109832307ee 0x1ac4bc803512ae)) (q (w 0x227a034c003123a 0x10416b80a505f2 0x4c421e8c73006e 0x2fc05e80911926) (w 0x1e2c4de87430e7e 0x1d5c3ae85b50b7e 0x3f842b4856b0aea 0xc9427780d71892))) (q (q (w 0x1c4436821100da 0x25e401a8957043a 0x15a01bc00307ce 0x1d043a1875b1012) (w 0x15a46498091005a 0x9fc12f82a6805b 0x328c26280a50572 0x2443bc873f1926)) (q (w 0x2fc05e8b630e2a 0x1d843c3874516fe 0x13bc0168feb101e 0x21b4108806d064a) (w 0x3c408380f700e2 0xf9c0348931006e 0x17e403f898112c6 0x25e401a89570cde)))))) (q (q (q (q (q (w 0xc0358015123a 0x1a41d38aba805b 0x1ac48e821307ee 0xde01a89570aee) (w 0xc6c639802b085d 0xd84137827300ba 0xae001821b0b6e 0x15400285cf0085)) (q (w 0x86c2db83610d06 0x21b40158b370006 0x14647f480d712c6 0xd44ab857700d6) (w 0x175436787090d7e 0x5401680371262 0x31540b8402b8006 0x14643058565089e))) (q (q (w 0x1a2c34680438006 0xd8428c836f0d02 0xa202ac0030b6e 0x9bc139805d18e6) (w 0xc10e80550053 0xac04080f112c6 0xb42bb80371262 0x5448e803512ae)) (q (w 0x10d2015c1ad00d6 0x1bf46a08c790d76 0x26f44f6875b13e6 0x1ee43dd87bd0f82) (w 0x81c1fb8a211872 0x17e4498802d8646 0x5401588a912f2 0xd44ab806b123a)))) (q (q (q (w 0x1a341a58042806f 0xda400186810d16 0xc4b183db0a32 0x156085804c8087) (w 0xdc11380290085 0x21b403f898112c6 0x3dd4454857901ae 0x5e401a89570056)) (q (w 0xa6001806b002a 0x15e406b80dd10d9 0xd44ab8f751152 0x1754384800302f2) (w 0x22a401689310d9e 0x17e401a895712f2 0x54015891d0052 0xf441c1401580d6))) (q (q (w 0xd435140298006 0x5601c80148057 0xdaa016c00306d9 0xc1b740378006) (w 0x15e00183668087 0x4d2034c00309b9 0xc091406b8006 0x1c6001813680db)) (q (w 0x28d2039c0030695 0xc28b40818006 0x21e00185188107 0xd22045c003068d) (w 0xc1ed408d8006 0x24e00183e68123 0x150204bc0030a39 0xc2a440998006))))) (q (q (q (q (w 0x19e00180668147 0x1ba052c00306e1 0xc04a406f8006 0x29e0018596812b) (w 0x16da054c0030b59 0xc2dd40b18006 0x2f600185d2816f 0x27a05fc0030745)) (q (w 0xc22e409f8006 0x31e001861c8187 0x1592064c0030c79 0xc63540cd8006) (w 0x3560018694819f 0x4a06bc00305cd 0xc32d40138006 0x36e00180ee81b3))) (q (q (w 0xf2070c003027d 0xc13b403d8006 0x3a6001866881cf 0x12075c003023d) (w 0xc06e40058006 0x3b6001812e81bb 0x10f2077c00306c1 0xc09840f58006)) (q (w 0x3ee001867881f3 0x1e207ec00303d5 0xc37d40798006 0x406001826681ff) (w 0x5a017c003005d 0xc12940178006 0x42600182e2820b 0x14a085c0030391)))) (q (q (q (w 0xc0ba40538006 0x37e00180de821b 0x3ea2001c003007d 0x29433e80c91f5e) (w 0x2ea01fc0fd010e 0x3ea052c8a900b2 0xa2c03a804d01d6 0x8fa05dc0fd010e)) (q (w 0x13e0278015802a 0x1e443fd863b0da5 0x42a075c71d0e2e 0x1c047d740fb811e) (w 0x1ae433e8fa90192 0xd40438957173e 0x3ec44740c981fa 0x1d3400c803f01f7))) (q (q (w 0x6600a80c9009e 0x42e0ae8039149d 0x43e35f8fcd1db5 0x22a4436858506ed) (w 0x16e07e805b06a6 0x26f408b845f021d 0x192406f410f87ee 0x91c2b485a100ce)) (q (w 0x21b415481db04da 0x1ee43f1843116da 0x1b3c38580fd021e 0x241c2da8179014a) (w 0x42c0a5805b1262 0x35a033c963006a 0x1d405d80f100e6 0x9f41be859f0bee))))))) (q (q (q (q (q (q (w 0x24c41fb80a500ce 0x258c4bc814b00b6 0x640bc866f0bf2 0x32401a804f0216) (w 0x42c367803f002a 0x27200cc04f006a 0x223c1188adf147e 0x1d64071403f810e)) (q (w 0x15a41dd80e50f46 0x170c43681db053e 0x241c2aa85b50b82 0x22a42fb803f0296) (w 0x104436785f90e16 0x2e4191804707ee 0xd408586bf0e9a 0x5402780190056))) (q (q (w 0x29ec506403f8072 0x265c4de811706fa 0x18e415d80ce808f 0x1c5c0ff80eb0ff6) (w 0x3dc2cf8c3c80b7 0x9fc02d40678296 0xbc18d405b8502 0x1b9407280410ad2)) (q (w 0x16c1be89c50f46 0x16e0a581ad01de 0x19c02d80cb1151 0x20e43ab87e319c6) (w 0x22cc2e085c3008e 0x25e435f866f0bf2 0x1e4447822b0296 0x64015810b12c6)))) (q (q (q (w 0xd400a804f1262 0xdd4774405b807e 0xbc00740678502 0x210c2b48ce301d6) (w 0x1fac53383970ec2 0x160428f400f8d7e 0x60008107086e 0xb7c2d080ad0141)) (q (w 0xbc03486b50006 0x1b94020831b01ea 0xdec19d800f0002 0x22a407780671c4e) (w 0x16d437a87c90556 0x14fc18b81ab1a5e 0x19bc2fc8997132a 0x52c28189790d7e))) (q (q (w 0x258c03c888f0456 0x24c400c802b0216 0xfc01a8015009e 0x16c1fe83fb07de) (w 0x17d47b383ca8003 0x140c0b487e10fba 0x1f243fd86d2801f 0x1fbc03083170356)) (q (w 0x1afc1408375001e 0xff41fd814b0a06 0x2842e6817c801f 0x1a400182df0b42) (w 0x10418d80f5005e 0x1bdc325864d01d6 0x2bcc19d8345109e 0x543378989163e))))) (q (q (q (q (w 0x3340a585030d7e 0x5fc15340038bee 0x10d418e83a10a42 0x1fec7f382d1091e) (w 0x1f2436986d50b02 0x3c00185c10b86 0x338c06588a901de 0x20e43ab87810fc6)) (q (w 0x16c1fd83fd0002 0x52c11585f7019a 0x24c42818079111e 0x19bc2fc896312f2) (w 0xac01a810b0d7e 0xfc00a804f0032 0xe448e40018072 0x2cc2f140018002))) (q (q (w 0xe3ab87e31006 0x10a000c0130001 0x319418d400f81f2 0x36340368049018e) (w 0xde44c040138046 0xfdc00f80131152 0x564b18957123a 0x6603680710635)) (q (w 0x20c03881010059 0x1b40b680a2803f 0x22c086801f0636 0x25b200fc6af0106) (w 0x7a00ac931002a 0x255c00080151882 0x1b2c026401592c6 0x204123826d0266)))) (q (q (q (w 0x2b8400e401f8002 0x1a00ec0b10436 0x44478c41011e 0x7600f801c800f) (w 0x24c1fb87cb10da 0x5c4080800e803f 0x1a1c00f85b50162 0x24c52c80990cf6)) (q (w 0x15a42bb8981012e 0xe9c00e8980801f 0x107a00fcb05186e 0xeb43e189f3010a) (w 0x2bec5be88451086 0x24c00e402387ee 0x7c2df80231302 0x1c3c007811310da))) (q (q (w 0x30e44ba89790cde 0x24741fb896d0426 0x298465e400f8002 0xeac3308a310e3a) (w 0x2ba00ec5790426 0xfdc5ab8213036e 0x51c2238d3a803f 0xee41d5801d1462)) (q (w 0x1d6c4f982ae803b 0x1eec3de87c113da 0xbbc00e80208047 0x30f400f8023083e) (w 0x16fc0018997137a 0x22a47ba857916ae 0x2fc1098c39001e 0x25b41fb800702f2)))))) (q (q (q (q (q (w 0x5448e897912ea 0xe49880010cde 0x2fc0b9829101b1 0xe4b180010006) (w 0x3bc10e805d0855 0x24432386ee800f 0x40402b400f8002 0x5200ec31b002b)) (q (w 0x7200ac31b00e2 0x35400a401d81ea 0xc2c02882ac802b 0x17c004801d051a) (w 0x152004c0910162 0x414080828d0516 0x4ea00ec1d9055a 0x23403e80ff0186))) (q (q (w 0x7e048808100f2 0x21b442189f31fd5 0x22a42bf80dd1066 0x223c4ba87090062) (w 0x25b44c086bf00f2 0x400180bf0002 0x8400489628043 0x41402940098006)) (q (w 0x19343b080f28047 0x177c0df880f100a 0x1e4447820712f2 0xae000857912ea) (w 0x20147f58b6d0039 0xb603c888f13da 0x1d840c080650039 0x7603c888f101e)))) (q (q (q (w 0x34c02e82e103b1 0x21b45b682270156 0x742f18feb09ca 0xb46758c7b028e) (w 0x1e4447820712f2 0x16fc00d857912ea 0x2444b180a90056 0x255c00f8f750002)) (q (w 0x1e44b1896d0026 0x2445480030042 0x1d3414c8001017e 0x2600089748007) (w 0x9d414780950029 0xe341e284cc8027 0x269461b89e30732 0x81c2bf80111a1e))) (q (q (w 0x15a008c6bf0b7a 0x3bc07a8007020a 0x18c0808f7e803b 0x1fc05e808f0322) (w 0x384387888f01da 0x22475e401f8006 0x16f4109814b1952 0x7a010c3f70006)) (q (w 0x24c401080090c3e 0x7e001807f12ae 0x4c08480c51bd1 0x7c48e808b1302) (w 0x860008c40803f 0xc03f8957003e 0x1dc11687a6803f 0xe9c38d801510da))))) (q (q (q (q (w 0x213c0e188a913e6 0x24c450a83f710ae 0x16f444780090c66 0x21fc498402b8d7e) (w 0xae00f80030056 0xdc1d388bf0385 0x22a404f806b04ea 0x24c448e88570116)) (q (w 0x16f401580090c66 0x20c00f86bf0006 0x22015c0011882 0x37c2013c957004e) (w 0x24c44ab891d002e 0x37dc32a8df0805b 0x24ac4a88919002e 0x5e00080270b7a))) (q (q (w 0x9c00b86330059 0xc2de801f0056 0x15a400740178072 0x6c20184910d96) (w 0xab4185864b1bca 0x20c146807b04aa 0x3a44548091002a 0x247400983cc801f)) (q (w 0x26040488015001e 0x5c03c8003111e 0x1c0c05b8d00801f 0x8401c800e8027) (w 0x1e4447400f8072 0x4402588a8803f 0x52c367897912ea 0x19bc001800f003e)))) (q (q (q (w 0x3104000801706e6 0x33bc45440118002 0x24319891d01ce 0xc2de801f0022) (w 0xe400786bf002e 0x2440098956801f 0xc29b807f02ba 0x46000800f002e)) (q (w 0x1dfa009c0790241 0x24744548df101a2 0x243198cef12ae 0x1b3c2de8709004e) (w 0x3c00880130d7e 0x8fc01c8003002e 0x8940ab818e8007 0x32004c0ed0006))) (q (q (w 0x6404d400d80d6 0x26004888e801f 0x24c2006c00d0005 0xec0014011803e) (w 0x2bec36180c08027 0x26f44cf8a0d164a 0x18cc35f87b90f76 0x4e009874c802f)) (q (w 0x7e000803912e9 0xa34236802504a9 0xc007802180f6 0x2601c8008801f) (w 0x22a402c83bd1635 0x1afc48e83f7001a 0x1754007839b0c66 0x240bc801f0006))))))))) (q (q (q (q (w 0x2600f861f0072 0x3601c80fb0005 0x21b402381591d85 0x241c218821f0b6a) (w 0xfdc0a580a5002e 0x25d438589570736 0x17545278979123a 0x19bc00985370006)) (q (w 0x340bc80090822 0x7a004c0390002 0x112004c0090c3e 0xc2ea839b13b2) (w 0x6401e8292801b 0x119432880b4801f 0x3c16385e51972 0x64145800303de))) (q (q (w 0x8400a806f084a 0xc2ea89dd0066 0x8a007c0091262 0x1e003801d0582) (w 0xa434182691765 0x108c0028a2d140e 0x2c00382610036 0x140c15588a901de)) (q (w 0x25d4319800f12ae 0x1afc00980111262 0xe40008009001a 0x1e0008c41000b) (w 0x4002800913c1 0xe00180071ae6 0x2ecc0808103014d 0xa441c388cd1ee2)))) (w 0x3104001808b0d5a 0x180db0002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h52 h56 h58 h59 h60 h63 h64 h79 h92 h100 h108 h115 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,Z777,Z1580,(R u52 Z2553 52)⟩,⟨⟨(R u100 Z180 100),Z3927,(R u100 Z180 100),(R u100 Z180 100)⟩,Z944,(R (R u100 Z1867 100) u116 116),(R u121 Z2938 121)⟩,⟨⟨Z471,Z4041,Z471,Z471⟩,(R u85 Z1158 85),Z2064,Z3302⟩,⟨⟨(R Z587 u44 44),(R Z4165 u60 60),(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1388 u92 92),Z2346,Z3508⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u79 Z808 79),(R (R Z1632 u28 28) u64 64),(R (R u52 (R (R Z2671 u36 36) u51 51) 52) u60 60)⟩,⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,Z992,(R u37 Z1906 37),(R u121 Z2981 121)⟩,⟨⟨Z492,Z4065,Z492,Z492⟩,Z1199,(R (R Z2141 u44 44) u58 58),Z3327⟩,⟨(R u79 Z648 79),(R u85 Z1487 85),Z2370,Z3572⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),Z2796⟩,⟨⟨Z382,Z3995,Z382,Z382⟩,(R u85 Z1062 85),(R u101 Z1941 101),(R u57 Z3111 57)⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,(R u57 Z1245 57),(R Z2196 u59 59),Z3394⟩,⟨Z704,Z1518,(R u63 Z2394 63),Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3903,(R u65 Z130 65),(R u65 Z130 65)⟩,Z920,(R (R Z1788 u36 36) u51 51),(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨(R u65 Z437 65),Z4019,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1108 85),(R u101 Z2000 101),Z3187⟩,⟨⟨(R u79 Z545 79),Z4128,(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1313 u58 58),(R u101 Z2313 101),Z3439⟩,⟨(R u79 Z761 79),Z1542,(R (R Z2460 u44 44) u64 64),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,Z791,(R u79 Z1587 79),(R Z2590 u116 116)⟩,⟨⟨Z184,Z3932,Z184,Z184⟩,Z967,(R u37 Z1873 37),(R u121 Z2942 121)⟩,⟨⟨Z475,(R Z4047 u60 60),Z475,Z475⟩,(R u85 Z1168 85),(R u57 Z2076 57),(R (R Z3311 u120 120) u127 127)⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1392 u92 92),Z2353,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u79 Z812 79),Z1652,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z333,(R Z3958 u60 60),Z333,Z333⟩,Z1016,(R u37 Z1910 37),(R u121 Z3029 121)⟩,⟨⟨Z498,Z4070,Z498,Z498⟩,Z1203,Z2161,Z3337⟩,⟨(R u79 Z660 79),Z1501,Z2374,Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R u65 Z868 65) 85),Z1732,(R Z2803 u120 120)⟩,⟨⟨Z400,Z3999,Z400,Z400⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u121 Z3137 121)⟩,⟨⟨Z521,Z4099,Z521,Z521⟩,(R u121 Z1268 121),(R Z2220 u108 108),Z3410⟩,⟨Z714,Z1524,Z2413,Z3635⟩⟩,⟨⟨⟨Z152,Z3909,Z152,Z152⟩,Z924,(R u115 (R u100 Z1799 100) 115),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z446 65),Z4024,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1112 85),Z2020,Z3206⟩,⟨⟨(R u79 Z550 79),Z4135,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1336 u92 92),Z2329,Z3446⟩,⟨(R u79 Z765 79),Z1546,(R Z2483 u108 108),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,Z795,Z1606,(R u115 Z2639 115)⟩,⟨⟨Z247,Z3938,Z247,Z247⟩,(R u115 Z971 115),(R u101 Z1889 101),(R u121 Z2973 121)⟩,⟨⟨Z479,Z4052,Z479,Z479⟩,Z1180,(R u121 Z2100 121),Z3317⟩,⟨(R (R Z615 u92 92) u108 108),(R u21 Z1456 21),Z2359,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,Z816,(R Z1657 u92 92),Z2753⟩,⟨⟨(R u79 Z343 79),Z3983,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1038 u116 116),(R u101 Z1932 101),(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z502,(R Z4076 u60 60),Z502,Z502⟩,Z1219,(R Z2167 u108 108),Z3352⟩,⟨Z688,Z1507,Z2378,Z3603⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,Z894,(R u100 Z1751 100),(R u115 Z2851 115)⟩,⟨⟨Z404,Z4006,Z404,Z404⟩,(R u21 Z1081 21),(R u101 Z1985 101),Z3178⟩,⟨⟨(R Z533 u15 15),Z4116,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u121 Z1280 121),(R u37 Z2278 37),Z3424⟩,⟨Z718,Z1532,(R u79 Z2426 79),Z3645⟩⟩,⟨⟨⟨Z172,Z3918,Z172,Z172⟩,Z928,Z1809,(R u121 Z2930 121)⟩,⟨⟨Z459,(R Z4031 u60 60),Z459,Z459⟩,(R u21 Z1131 21),(R u100 Z2042 100),Z3210⟩,⟨⟨(R u79 Z556 79),Z4142,(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1340 u92 92),Z2335,Z3458⟩,⟨(R u79 Z769 79),Z1554,(R Z2487 u108 108),Z3719⟩⟩⟩,⟨⟨⟨⟨Z35,Z3794,Z35,Z35⟩,(R u79 Z804 79),(R (R Z1628 u28 28) u64 64),(R (R u115 Z2644 115) u116 116)⟩,⟨⟨Z287,Z3944,Z287,Z287⟩,(R u115 Z982 115),(R u101 Z1895 101),(R u121 Z2977 121)⟩,⟨⟨Z486,Z4057,Z486,Z486⟩,(R u56 Z1191 56),Z2112,Z3322⟩,⟨(R (R Z642 u5 5) u15 15),(R u85 Z1478 85),Z2366,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,Z821,(R u37 (R u1 Z1677 1) 37),(R u56 Z2767 56)⟩,⟨⟨Z366,Z3987,Z366,Z366⟩,(R u21 Z1044 21),(R u101 Z1937 101),(R (R (R Z3103 u92 92) u108 108) u116 116)⟩,⟨⟨Z506,Z4083,Z506,Z506⟩,(R Z1230 u120 120),(R (R Z2191 u44 44) u59 59),Z3372⟩,⟨Z693,Z1514,(R u63 Z2385 63),Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,Z901,Z1755,(R u56 Z2863 56)⟩,⟨⟨(R u1 Z417 1),Z4013,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1104 85),(R u101 Z1995 101),(R Z3182 u64 64)⟩,⟨⟨Z541,Z4122,Z541,Z541⟩,(R Z1309 u28 28),(R u37 Z2291 37),Z3433⟩,⟨Z723,Z1538,Z2439,Z3663⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3923,(R u100 Z176 100),(R u100 Z176 100)⟩,Z933,(R u100 Z1848 100),(R u121 Z2934 121)⟩,⟨⟨Z465,Z4036,Z465,Z465⟩,(R u21 Z1143 21),(R u100 Z2050 100),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z565,(R Z4156 u60 60),Z565,Z565⟩,(R (R Z1364 u28 28) u59 59),Z2342,Z3495⟩,⟨(R u79 Z773 79),(R u63 Z1562 63),Z2541,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,Z788,(R u79 Z1582 79),(R u52 Z2557 52)⟩,⟨⟨Z181,Z3929,Z181,Z181⟩,Z953,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u121 Z2939 121)⟩,⟨⟨Z472,Z4042,Z472,Z472⟩,(R u85 Z1159 85),(R u57 Z2067 57),Z3303⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1389 u92 92),Z2347,Z3512⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u79 Z809 79),Z1641,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3951,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u52 Z993 52),(R u37 Z1907 37),(R u121 Z2982 121)⟩,⟨⟨Z495,Z4066,Z495,Z495⟩,(R u56 Z1200 56),(R Z2142 u58 58),Z3328⟩,⟨Z651,(R u85 Z1488 85),Z2371,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3878,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),Z2797⟩,⟨⟨Z391,Z3996,Z391,Z391⟩,(R u85 Z1065 85),Z1957,(R u57 Z3112 57)⟩,⟨⟨Z515,Z4088,Z515,Z515⟩,(R u57 Z1248 57),(R Z2217 u108 108),Z3395⟩,⟨Z705,Z1519,(R u63 Z2399 63),Z3619⟩⟩,⟨⟨⟨Z139,Z3905,Z139,Z139⟩,Z921,(R u100 Z1796 100),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4020,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1109 85),Z2009,Z3198⟩,⟨⟨Z546,(R Z4130 u60 60),Z546,Z546⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2317 101),Z3441⟩,⟨(R u79 Z762 79),Z1543,(R (R Z2461 u44 44) u64 64),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,Z792,(R u79 Z1591 79),(R Z2591 u116 116)⟩,⟨⟨(R u100 Z185 100),Z3934,(R u100 Z185 100),(R u100 Z185 100)⟩,Z968,(R u37 Z1875 37),(R u121 Z2943 121)⟩,⟨⟨Z476,Z4048,Z476,Z476⟩,(R u85 Z1169 85),(R u57 Z2080 57),(R (R Z3312 u120 120) u127 127)⟩,⟨(R Z612 u92 92),Z1393,Z2354,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u79 Z813 79),(R Z1653 u92 92),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z334 79),Z3959,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1021,(R u37 Z1911 37),(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨Z499,Z4071,Z499,Z499⟩,Z1213,(R Z2164 u108 108),Z3339⟩,⟨(R Z669 u69 69),Z1503,Z2375,Z3579⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R u65 Z873 65) 85),(R Z1735 u36 36),Z2806⟩,⟨⟨Z401,Z4000,Z401,Z401⟩,Z1076,(R u37 Z1969 37),(R u121 Z3138 121)⟩,⟨⟨Z522,Z4100,Z522,Z522⟩,(R u121 Z1271 121),(R Z2221 u108 108),Z3412⟩,⟨Z715,Z1527,(R u79 Z2415 79),Z3637⟩⟩,⟨⟨⟨Z155,Z3910,Z155,Z155⟩,Z925,(R u100 Z1800 100),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z447 65),Z4025,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1128,(R u56 Z2025 56),Z3207⟩,⟨⟨(R u79 Z551 79),Z4136,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1337 u92 92),Z2330,Z3451⟩,⟨(R u79 Z766 79),Z1547,(R Z2484 u108 108),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,Z796,Z1608,(R (R u115 Z2641 115) u116 116)⟩,⟨⟨Z262,Z3941,Z262,Z262⟩,(R u115 Z972 115),(R u101 Z1890 101),(R u121 Z2974 121)⟩,⟨⟨Z480,Z4054,Z480,Z480⟩,Z1182,(R u121 Z2102 121),Z3318⟩,⟨(R (R Z616 u92 92) u108 108),(R u21 Z1461 21),Z2361,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,Z817,(R Z1658 u92 92),(R u56 Z2764 56)⟩,⟨⟨(R u79 Z344 79),Z3984,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1933 101),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨Z503,Z4077,Z503,Z503⟩,Z1220,Z2168,Z3353⟩,⟨Z689,Z1511,Z2381,Z3608⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3895,(R u65 Z117 65),(R u65 Z117 65)⟩,Z897,(R u100 Z1752 100),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z405,Z4008,Z405,Z405⟩,(R u21 Z1083 21),(R u101 Z1986 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z534 u15 15),Z4118,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1288,(R u37 Z2281 37),Z3427⟩,⟨Z719,Z1533,(R Z2429 u127 127),Z3649⟩⟩,⟨⟨⟨Z173,Z3920,Z173,Z173⟩,Z929,(R u115 Z1810 115),(R u121 Z2931 121)⟩,⟨⟨Z460,Z4032,Z460,Z460⟩,(R u21 Z1133 21),(R u100 Z2044 100),(R u63 Z3227 63)⟩,⟨⟨(R u79 Z557 79),Z4143,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1341,Z2339,Z3470⟩,⟨(R u79 Z770 79),(R u63 Z1557 63),Z2488,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3795,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u79 Z805 79),(R (R Z1629 u28 28) u64 64),(R (R u115 Z2645 115) u116 116)⟩,⟨⟨Z288,Z3945,Z288,Z288⟩,Z983,(R u101 Z1898 101),(R u121 Z2978 121)⟩,⟨⟨Z488,Z4060,Z488,Z488⟩,Z1193,Z2117,Z3323⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1481 85),Z2367,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,Z822,(R u37 (R u1 Z1678 1) 37),(R u56 Z2768 56)⟩,⟨⟨Z372,Z3988,Z372,Z372⟩,(R u21 Z1046 21),(R u101 Z1938 101),(R (R (R Z3104 u92 92) u108 108) u116 116)⟩,⟨⟨Z507,Z4084,Z507,Z507⟩,Z1235,(R (R Z2193 u44 44) u59 59),Z3375⟩,⟨Z694,Z1515,Z2387,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3900,(R u65 Z127 65),(R u65 Z127 65)⟩,Z903,Z1758,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨(R u1 Z421 1),Z4014,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1105 85),(R u101 Z1996 101),(R Z3183 u58 58)⟩,⟨⟨Z542,Z4124,Z542,Z542⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2296 37),Z3434⟩,⟨(R u79 Z751 79),Z1539,(R (R Z2456 u44 44) u64 64),Z3665⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3924,(R u100 Z177 100),(R u100 Z177 100)⟩,Z934,(R u100 Z1857 100),(R u121 Z2935 121)⟩,⟨⟨Z466,Z4037,Z466,Z466⟩,(R u21 Z1144 21),Z2052,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z566,(R Z4157 u60 60),Z566,Z566⟩,(R (R Z1365 u28 28) u59 59),Z2343,Z3500⟩,⟨(R u79 Z774 79),(R u63 Z1566 63),(R u52 Z2542 52),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,Z789,Z1584,(R Z2588 u116 116)⟩,⟨⟨(R u100 Z182 100),Z3930,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z959 u51 51),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u121 Z2940 121)⟩,⟨⟨Z473,Z4044,Z473,Z473⟩,(R u85 Z1166 85),(R u57 Z2070 57),Z3306⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1390 u92 92),Z2348,Z3514⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u79 Z810 79),Z1647,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3952,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1001,(R u37 Z1908 37),(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨Z496,Z4068,Z496,Z496⟩,(R u56 Z1201 56),(R (R Z2143 u44 44) u58 58),Z3331⟩,⟨(R u79 Z656 79),Z1496,Z2372,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R u1 Z849 1) 21),Z1712,Z2799⟩,⟨⟨Z392,Z3997,Z392,Z392⟩,(R u85 Z1066 85),Z1958,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z516,(R Z4097 u60 60),Z516,Z516⟩,(R u57 Z1251 57),(R Z2218 u108 108),Z3399⟩,⟨Z706,Z1520,Z2409,Z3620⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,Z922,(R u115 (R u100 Z1797 100) 115),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z441 65),Z4021,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1110 85),Z2011,Z3199⟩,⟨⟨Z547,Z4131,Z547,Z547⟩,Z1331,(R u101 Z2320 101),Z3443⟩,⟨(R u79 Z763 79),Z1544,Z2475,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,Z793,(R u79 Z1596 79),Z2592⟩,⟨⟨(R u100 Z186 100),Z3935,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u115 Z969 115),(R u37 Z1879 37),(R u121 Z2944 121)⟩,⟨⟨Z477,Z4050,Z477,Z477⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R (R Z3314 u120 120) u127 127)⟩,⟨(R Z613 u108 108),(R u21 Z1449 21),Z2356,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,Z814,(R Z1655 u92 92),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u79 Z335 79),Z3981,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1036 u92 92),(R u37 Z1912 37),(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨Z500,Z4073,Z500,Z500⟩,Z1214,(R Z2165 u108 108),Z3341⟩,⟨Z671,Z1504,Z2376,Z3598⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R u65 Z875 65) 85),(R u100 Z1749 100),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z402,Z4001,Z402,Z402⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u121 Z3150 121)⟩,⟨⟨Z528,Z4114,Z528,Z528⟩,(R u121 Z1274 121),Z2222,Z3415⟩,⟨Z716,Z1529,(R u79 Z2417 79),Z3639⟩⟩,⟨⟨⟨Z158,(R Z3915 u60 60),Z158,Z158⟩,Z926,(R u115 (R u100 Z1801 100) 115),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z450 65),Z4026,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1129,Z2026,Z3208⟩,⟨⟨Z554,(R Z4138 u60 60),Z554,Z554⟩,(R Z1338 u92 92),Z2332,Z3454⟩,⟨(R u79 Z767 79),Z1548,Z2485,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,Z797,Z1609,(R (R u115 Z2642 115) u116 116)⟩,⟨⟨(R Z270 u5 5),Z3942,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u115 Z980 115),(R u101 Z1891 101),(R u121 Z2975 121)⟩,⟨⟨Z481,Z4055,Z481,Z481⟩,Z1187,(R u121 Z2106 121),Z3319⟩,⟨(R (R Z617 u92 92) u108 108),(R u21 Z1467 21),Z2362,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,Z818,(R u37 (R u1 Z1666 1) 37),(R u56 Z2765 56)⟩,⟨⟨(R u79 Z346 79),Z3985,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1934 101),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z504,Z4081,Z504,Z504⟩,Z1222,(R Z2169 u108 108),Z3357⟩,⟨Z690,Z1512,Z2382,Z3611⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,Z898,(R u100 Z1753 100),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z406,(R Z4011 u60 60),Z406,Z406⟩,(R u21 Z1085 21),(R u101 Z1987 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z538 u15 15),Z4119,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1293,(R u37 Z2284 37),Z3428⟩,⟨Z720,Z1536,Z2435,Z3651⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3921,(R u100 Z174 100),(R u100 Z174 100)⟩,Z930,(R u115 Z1811 115),(R u121 Z2932 121)⟩,⟨⟨Z462,Z4034,Z462,Z462⟩,(R u21 Z1140 21),Z2046,(R u63 Z3231 63)⟩,⟨⟨Z558,(R Z4145 u60 60),Z558,Z558⟩,Z1352,Z2340,Z3488⟩,⟨(R u79 Z771 79),Z1558,(R Z2511 u51 51),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u79 Z806 79),(R Z1630 u64 64),(R u115 Z2646 115)⟩,⟨⟨Z291,Z3946,Z291,Z291⟩,Z989,(R u101 (R Z1904 u69 69) 101),(R u121 Z2979 121)⟩,⟨⟨Z489,(R Z4062 u60 60),Z489,Z489⟩,(R u56 Z1195 56),(R (R Z2138 u44 44) u58 58),Z3325⟩,⟨(R u79 Z645 79),(R u85 Z1482 85),Z2368,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,Z830,(R u101 (R u65 Z1692 65) 101),Z2770⟩,⟨⟨Z378,Z3990,Z378,Z378⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),Z3105⟩,⟨⟨Z509,Z4085,Z509,Z509⟩,(R u57 Z1239 57),(R (R Z2194 u44 44) u59 59),Z3380⟩,⟨Z697,Z1516,(R u63 Z2388 63),Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,Z906,Z1763,(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z429,Z4017,Z429,Z429⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z543 79),Z4125,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1311 u28 28) u58 58),Z2299,Z3436⟩,⟨(R u79 Z753 79),Z1540,(R Z2457 u44 44),Z3666⟩⟩,⟨⟨⟨Z178,Z3925,Z178,Z178⟩,Z936,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u121 Z2936 121)⟩,⟨⟨Z469,Z4039,Z469,Z469⟩,(R u85 Z1156 85),(R u100 Z2055 100),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z567,Z4158,Z567,Z567⟩,(R (R Z1366 u28 28) u59 59),Z2344,Z3505⟩,⟨(R u79 Z775 79),(R u63 Z1571 63),(R u52 Z2545 52),Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3760,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z790,(R u79 Z1585 79),(R Z2589 u116 116)⟩,⟨⟨(R u100 Z183 100),Z3931,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z962 u51 51),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u121 Z2941 121)⟩,⟨⟨Z474,Z4045,Z474,Z474⟩,(R u85 Z1167 85),(R u57 Z2074 57),Z3309⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1391 u92 92),Z2351,Z3515⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u79 Z811 79),Z1648,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u79 Z331 79),Z3953,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1010 u28 28),(R u37 Z1909 37),(R u121 Z3028 121)⟩,⟨⟨Z497,Z4069,Z497,Z497⟩,(R u56 Z1202 56),Z2150,Z3333⟩,⟨(R u79 Z657 79),Z1500,Z2373,Z3577⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R u65 Z862 65) 85),Z1729,(R Z2802 u120 120)⟩,⟨⟨Z395,Z3998,Z395,Z395⟩,(R u85 Z1069 85),(R u37 Z1959 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z520,(R Z4098 u60 60),Z520,Z520⟩,(R u121 Z1265 121),(R Z2219 u108 108),Z3403⟩,⟨Z708,Z1521,(R u79 Z2412 79),Z3632⟩⟩,⟨⟨⟨Z149,Z3908,Z149,Z149⟩,Z923,(R u100 Z1798 100),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z443 65),Z4023,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1111 85),(R u56 Z2019 56),Z3205⟩,⟨⟨Z548,Z4133,Z548,Z548⟩,(R Z1335 u92 92),Z2325,Z3445⟩,⟨(R u79 Z764 79),Z1545,(R Z2482 u108 108),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,Z794,(R Z1601 u127 127),(R Z2593 u116 116)⟩,⟨⟨(R u100 Z187 100),(R Z3937 u60 60),(R u100 Z187 100),(R u100 Z187 100)⟩,Z970,(R u37 (R Z1888 u5 5) 37),(R u121 Z2945 121)⟩,⟨⟨Z478,Z4051,Z478,Z478⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R (R Z3315 u120 120) u127 127)⟩,⟨(R (R Z614 u92 92) u108 108),(R u21 Z1452 21),Z2358,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,(R u65 Z64 65),(R u65 Z64 65)⟩,Z815,Z1656,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z336,Z3982,Z336,Z336⟩,(R (R Z1037 u92 92) u116 116),(R u37 Z1913 37),(R u121 Z3041 121)⟩,⟨⟨Z501,Z4074,Z501,Z501⟩,Z1216,(R Z2166 u108 108),Z3351⟩,⟨Z683,Z1506,Z2377,Z3602⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,Z883,(R u100 Z1750 100),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z403,Z4002,Z403,Z403⟩,(R u21 Z1080 21),(R u37 Z1972 37),Z3158⟩,⟨⟨Z532,Z4115,Z532,Z532⟩,(R u121 Z1277 121),Z2276,Z3417⟩,⟨Z717,Z1530,(R u79 Z2421 79),Z3644⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3916,(R Z164 u36 36),(R Z164 u36 36)⟩,Z927,(R u115 Z1808 115),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z455,Z4029,Z455,Z455⟩,(R u21 Z1130 21),(R u56 Z2031 56),Z3209⟩,⟨⟨(R u79 Z555 79),Z4139,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1339,Z2333,Z3456⟩,⟨(R u79 Z768 79),Z1553,(R Z2486 u108 108),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3774,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z798 u15 15),(R Z1627 u28 28),(R (R u115 Z2643 115) u116 116)⟩,⟨⟨Z284,Z3943,Z284,Z284⟩,(R u115 Z981 115),(R u101 Z1894 101),(R u121 Z2976 121)⟩,⟨⟨Z484,Z4056,Z484,Z484⟩,Z1190,(R u121 Z2109 121),Z3321⟩,⟨(R (R Z639 u5 5) u15 15),(R u85 Z1475 85),Z2365,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,Z819,(R u37 (R u1 Z1672 1) 37),(R u56 Z2766 56)⟩,⟨⟨(R Z349 u69 69),Z3986,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1936 101),(R (R (R Z3102 u92 92) u108 108) u116 116)⟩,⟨⟨Z505,Z4082,Z505,Z505⟩,Z1225,Z2170,Z3359⟩,⟨Z691,Z1513,Z2383,Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3898,(R u65 Z125 65),(R u65 Z125 65)⟩,Z900,(R u100 Z1754 100),(R u56 Z2862 56)⟩,⟨⟨(R u1 Z408 1),(R Z4012 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1103 85),(R u101 Z1988 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z539 79),(R Z4121 u60 60),(R u79 Z539 79),(R u79 Z539 79)⟩,Z1305,(R u37 Z2287 37),Z3432⟩,⟨Z721,Z1537,Z2437,Z3661⟩⟩,⟨⟨⟨Z175,Z3922,Z175,Z175⟩,Z932,(R u100 Z1845 100),(R u121 Z2933 121)⟩,⟨⟨Z463,Z4035,Z463,Z463⟩,(R u21 Z1142 21),(R u100 Z2048 100),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z562,Z4146,Z562,Z562⟩,(R (R Z1363 u28 28) u59 59),Z2341,Z3491⟩,⟨(R u79 Z772 79),(R u63 Z1560 63),(R u121 (R u115 Z2516 115) 121),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u79 Z807 79),(R (R Z1631 u28 28) u64 64),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z293,Z3948,Z293,Z293⟩,Z990,Z1905,(R u121 Z2980 121)⟩,⟨⟨Z491,Z4063,Z491,Z491⟩,(R u56 Z1197 56),(R (R Z2140 u44 44) u58 58),Z3326⟩,⟨(R u79 Z647 79),(R u85 Z1484 85),Z2369,Z3570⟩⟩,⟨⟨⟨Z87,Z3876,Z87,Z87⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),Z2778⟩,⟨⟨Z379,Z3992,Z379,Z379⟩,(R u85 Z1060 85),(R u101 Z1940 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z510,Z4086,Z510,Z510⟩,(R u57 Z1242 57),(R (R Z2195 u44 44) u59 59),Z3384⟩,⟨Z702,Z1517,(R u63 Z2390 63),Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,(R u65 Z129 65),(R u65 Z129 65)⟩,Z908,Z1765,(R u56 Z2869 56)⟩,⟨⟨(R u65 Z434 65),Z4018,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1107 85),(R u101 Z1999 101),Z3186⟩,⟨⟨(R u79 Z544 79),Z4127,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3437⟩,⟨(R u79 Z760 79),Z1541,(R (R Z2458 u44 44) u64 64),Z3668⟩⟩,⟨⟨⟨Z179,Z3926,Z179,Z179⟩,Z941,(R (R u100 Z1866 100) u108 108),(R u121 Z2937 121)⟩,⟨⟨Z470,Z4040,Z470,Z470⟩,(R u85 Z1157 85),(R Z2061 u120 120),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z576,Z4159,Z576,Z576⟩,(R Z1367 u59 59),Z2345,Z3506⟩,⟨(R u79 Z776 79),(R Z1574 u15 15),Z2551,Z3749⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
