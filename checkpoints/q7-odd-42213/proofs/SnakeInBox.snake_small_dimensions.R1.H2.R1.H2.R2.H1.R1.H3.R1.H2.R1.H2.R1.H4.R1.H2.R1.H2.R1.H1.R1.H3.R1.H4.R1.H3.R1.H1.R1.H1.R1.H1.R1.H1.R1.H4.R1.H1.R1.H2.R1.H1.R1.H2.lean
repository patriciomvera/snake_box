import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2752783 : Store4 := (node (node (node (node (node (lf 57349) (lf 483375) (lf 51682885648406) (lf 3211583)) (node (lf 95118293082253) (lf 103366442524820) (lf 15101321431) (lf 123154966773776)) (node (lf 14429642899) (lf 4228309039) (lf 68726792429645) (lf 136353804124246)) (node (lf 15100813469) (lf 5436448781) (lf 69826371108926) (lf 15100813469))) (node (node (lf 13221568645) (lf 15906250925) (lf 68725718605909) (lf 3244363)) (node (lf 7674638256168252833928) (lf 101717107974313) (lf 123710025113761) (lf 138548666662936)) (node (lf 828750302635278484) (lf 4161241136) (lf 140203773255855) (lf 139653412798566)) (node (lf 10773348923201055662084) (lf 7449747535) (lf 3260675) (lf 10773348923201055662084))) (node (node (lf 13355786375) (lf 4058562945784431820814) (lf 123709890978005) (lf 3342685)) (node (lf 99516339658901) (lf 4501284810151336230938) (lf 468429893160960036) (lf 123156577386536)) (node (lf 414348759850500108) (lf 1630279) (lf 2089143) (lf 414348759850500108)) (node (lf 56628540203047) (lf 53331750395921) (lf 3162395) (lf 56628540203047))) (node (node (lf 84122371432583) (lf 11215841098488869093392) (lf 9298167940976811278492) (lf 3285391)) (node (lf 47832447000599) (lf 33538661785629) (lf 468430992672604198) (lf 1490998)) (node (lf 999903581619568790) (lf 1044949476048404616) (lf 68727664902236) (lf 999903581619568790)) (node (lf 26940786663461) (lf 12470404365078758055954) (lf 3195179) (lf 26940786663461)))) (node (node (node (lf 1106053) (lf 12483674284) (lf 6376104027) (lf 3195205)) (node (lf 9731956871) (lf 1499191) (lf 14967070935) (lf 138548129792016)) (node (lf 1253401) (lf 69823216672815) (lf 1639370194458083372) (lf 126458870415456)) (node (lf 88521223381137) (lf 3984911095072614285324) (lf 141304358969569) (lf 88521223381137))) (node (node (lf 13221666949) (lf 12684992653) (lf 53332555767837) (lf 3211601)) (node (lf 5570224147) (lf 136901614297241) (lf 9445746397716005126304) (lf 100066027552796)) (node (lf 1270064574820999186) (lf 1613893) (lf 1007699) (lf 138555109113976)) (node (lf 125906229469349) (lf 7449862223) (lf 3350935) (lf 125906229469349))) (node (node (lf 11208417415) (lf 16040468655) (lf 121510733455517) (lf 3293535)) (node (lf 117110136316053) (lf 4094124085) (lf 129757943210148) (lf 100067638165556)) (node (lf 121506572230797) (lf 1468229558850871302) (lf 2039929) (lf 121506572230797)) (node (lf 10847144912192706764806) (lf 14027448465) (lf 3326235) (lf 10847144912192706764806))) (node (node (lf 11342520455) (lf 3959873587) (lf 53332690001999) (lf 3162491)) (node (lf 10256777027746147745798) (lf 103916399665309) (lf 66527500755045) (lf 117661971955796)) (node (lf 18143888220177) (lf 647245) (lf 141304224653533) (lf 18143888220177)) (node (lf 468400752277372964) (lf 5704925252) (lf 3326251) (lf 468400752277372964)))) (node (node (node (lf 2483101701) (lf 7315267629) (lf 6376087579) (lf 3342661)) (node (lf 11745222791) (lf 34638307581975) (lf 9371954918371161194702) (lf 98966247473176)) (node (lf 1677901832) (lf 12819292335) (lf 130307430383788) (lf 139653010145376)) (node (lf 29140078370853) (lf 14832738501) (lf 141304291852512) (lf 29140078370853))) (node (node (lf 1543577607) (lf 3288719399) (lf 68725718556749) (lf 3342673)) (node (lf 84672462880915) (lf 136901614182553) (lf 194620404039779) (lf 125354795368476)) (node (lf 12550643867) (lf 1459221259950268420) (lf 679987) (lf 12550643867)) (node (lf 810742502202318980) (lf 14027448519) (lf 3293449) (lf 810742502202318980))) (node (node (lf 1122313) (lf 1450033) (lf 123709890928797) (lf 3309923)) (node (lf 117110136283269) (lf 68723570860085) (lf 61029942616135) (lf 136351522422836)) (node (lf 8117414157133615939732) (lf 15503909063) (lf 8389615675) (lf 8117414157133615939732)) (node (lf 127005338443943) (lf 123709085556881) (lf 3309861) (lf 127005338443943))) (node (node (lf 10268778629) (lf 1482805) (lf 69825364418639) (lf 3309947)) (node (lf 118207768879251) (lf 139100905971885) (lf 15638257893) (lf 1736788)) (node (lf 6509830173) (lf 1695949) (lf 139104060407996) (lf 6509830173)) (node (lf 6789194545579406164104) (lf 14765695172) (lf 3162419) (lf 6789194545579406164104)))) (node (node (node (lf 4630814725) (lf 7315365933) (lf 1810525) (lf 3293511)) (node (lf 114910844690577) (lf 34088551759894) (lf 53332622934048) (lf 125354526933016)) (node (lf 101715631349909) (lf 4228358177) (lf 69826438291503) (lf 138553766936676)) (node (lf 55528088969221) (lf 15906480269) (lf 3195139) (lf 55528088969221))) (node (node (lf 4764917767) (lf 3154436111) (lf 105181121531399715726983196) (lf 3195229)) (node (lf 99516339626131) (lf 4094124083) (lf 57731139018789) (lf 138548935098396)) (node (lf 1286173) (lf 14295801989) (lf 2040023) (lf 1286173)) (node (lf 56628003282983) (lf 16040714383) (lf 3211543) (lf 56628003282983))) (node (node (lf 22541666164741) (lf 3288703017) (lf 139103053717709) (lf 3244397)) (node (lf 30238247673875) (lf 8389107765) (lf 56631493189671) (lf 117659958689846)) (node (lf 14966546583) (lf 14027382981) (lf 2072701) (lf 14966546583)) (node (lf 100617059360903) (lf 6107603027) (lf 3227943) (lf 100617059360903))) (node (node (lf 11342585993) (lf 3557179428) (lf 123710025195735) (lf 98965710602256)) (node (lf 100615582834823) (lf 1135011022429847708) (lf 15638241449) (lf 123159664394326)) (node (lf 6509830161) (lf 1679437) (lf 69826438225983) (lf 6509830161)) (node (lf 8560118009301034123400) (lf 120960574849172) (lf 3195197) (lf 8560118009301034123400))))) (node (node (node (node (lf 155653) (lf 163831125229612) (lf 47834259308566) (lf 3277119)) (node (lf 112710479126669) (lf 101167217803412) (lf 140202833862863) (lf 125353990062096)) (node (lf 12282159239) (lf 8523341879) (lf 68726792429613) (lf 138552827412566)) (node (lf 10805780625) (lf 6241755205) (lf 1153061708313116862) (lf 10805780625))) (node (node (lf 10000375941) (lf 12684992677) (lf 51133398294557) (lf 3260747)) (node (lf 1204243) (lf 101717107974297) (lf 1153045214564942032) (lf 139648178307096)) (node (lf 828746454143238280) (lf 4161241120) (lf 131407076245678) (lf 2031736)) (node (lf 10773348927599370608644) (lf 6375989319) (lf 3293443) (lf 10773348927599370608644))) (node (node (lf 10134610055) (lf 11879702695) (lf 139103322218715) (lf 3162463)) (node (lf 117108525703317) (lf 12819341499) (lf 486445941139210276) (lf 1376296)) (node (lf 86322065875085) (lf 56630687948871) (lf 1892567) (lf 86322065875085)) (node (lf 56628540137479) (lf 1513254010252525584) (lf 3244315) (lf 56628540137479))) (node (node (lf 9731907719) (lf 3691421747) (lf 1826911) (lf 3309935)) (node (lf 47832446984211) (lf 68723570810925) (lf 495453140528185382) (lf 136351656640566)) (node (lf 999903581619568782) (lf 127556637982856) (lf 68727664902204) (lf 999903581619568782)) (node (lf 22542605918217) (lf 1744981) (lf 3244331) (lf 22542605918217)))) (node (node (node (lf 1204359) (lf 1417261) (lf 8255152219) (lf 3227973)) (node (lf 113809185431687) (lf 34638307680295) (lf 17114587355) (lf 139647641436176)) (node (lf 18143619768329) (lf 11732696719070832541742) (lf 1639378441399271468) (lf 1835104)) (node (lf 123705863938201) (lf 14027432133) (lf 141304224751841) (lf 123705863938201))) (node (node (lf 13221798021) (lf 15906349229) (lf 68725987057741) (lf 3244369)) (node (lf 369322658980085779) (lf 101716973658265) (lf 1153045214564843680) (lf 116558702215196)) (node (lf 1270064576834273307) (lf 55531042086981) (lf 1007667) (lf 139654620758136)) (node (lf 125905424130181) (lf 6375989263) (lf 3178761) (lf 125905424130181))) (node (node (lf 13355901063) (lf 11745419407) (lf 139103053766813) (lf 3318163)) (node (lf 99516339626117) (lf 4094124061) (lf 127558718357668) (lf 116560312827956)) (node (lf 121506572181645) (lf 14430101703) (lf 140754200363192) (lf 121506572181645)) (node (lf 10847144912193109417990) (lf 123709085573265) (lf 3293473) (lf 10847144912193109417990))) (node (node (lf 84122371432581) (lf 3691405331) (lf 69825498701911) (lf 3187075)) (node (lf 10256777044238822162438) (lf 139100906021045) (lf 57731273498665) (lf 123159530176596)) (node (lf 2214830105) (lf 745549) (lf 140754468831452) (lf 2214830105)) (node (lf 468396903785332744) (lf 50583239802948) (lf 3178801) (lf 468396903785332744)))) (node (node (node (lf 4630585349) (lf 4094009381) (lf 14967087323) (lf 3162439)) (node (lf 13892968591) (lf 34088551858214) (lf 1843297) (lf 100065759117336)) (node (lf 17593863946248) (lf 17114325175) (lf 138554371571884) (lf 126459138850916)) (node (lf 55528357437477) (lf 15906480325) (lf 141304157634784) (lf 55528357437477))) (node (node (lf 2617319431) (lf 4228259887) (lf 51132995575837) (lf 3162451)) (node (lf 86321931657363) (lf 1116994424628740264) (lf 1876069) (lf 126454307012636)) (node (lf 14698127515) (lf 14295867589) (lf 67076786634802) (lf 14698127515)) (node (lf 1026915284316102788) (lf 14966989007) (lf 3326217) (lf 1026915284316102788))) (node (node (lf 13745036271623) (lf 3288719401) (lf 139103322218701) (lf 3342691)) (node (lf 6641530511650192507012) (lf 68723570860061) (lf 61029942616103) (lf 138550545711156)) (node (lf 8117414157133615890572) (lf 14430036103) (lf 8523833435) (lf 8117414157133615890572)) (node (lf 100616656707719) (lf 15101206673) (lf 3326245) (lf 100616656707719))) (node (node (lf 11342520453) (lf 33538661834789) (lf 12913153249393756520526) (lf 3342715)) (node (lf 10268893319) (lf 139100905971869) (lf 15638257833) (lf 136353669906516)) (node (lf 2214797329) (lf 1794253) (lf 1153060608667254972) (lf 2214797329)) (node (lf 8560118009301034123428) (lf 14765695124) (lf 3227955) (lf 8560118009301034123428)))) (node (node (node (lf 9463472261) (lf 3984766962290204639244) (lf 53332555817045) (lf 3342663)) (node (lf 7674566190327676371080) (lf 105015777091735) (lf 436900847076114464) (lf 126454038577176)) (node (lf 101715094446217) (lf 4228259873) (lf 1648378493358686254) (lf 1884262)) (node (lf 29140078338053) (lf 1695823) (lf 3219847) (lf 29140078338053))) (node (node (lf 4765048839) (lf 7449468967) (lf 105181121531399715726917660) (lf 3244381)) (node (lf 117108525670547) (lf 8254890043) (lf 59930162274341) (lf 139648446742556)) (node (lf 51131384569883) (lf 15369543813) (lf 2039991) (lf 51131384569883)) (node (lf 30239321546759) (lf 8781650092566125265038) (lf 3277079) (lf 30239321546759))) (node (node (lf 22541666230281) (lf 26941055115281) (lf 121510330736797) (lf 3309933)) (node (lf 47830433718291) (lf 4094009373) (lf 61029808136231) (lf 123157516910646)) (node (lf 14966546575) (lf 15638077639) (lf 68727732019293) (lf 14966546575)) (node (lf 1035923583082487942) (lf 5704933395) (lf 3309863) (lf 1035923583082487942))) (node (node (lf 11342651529) (lf 4026966052) (lf 140202833862875) (lf 100065222246416)) (node (lf 118207768879239) (lf 1564735) (lf 16712016041) (lf 125358687682646)) (node (lf 10625756950164750401552) (lf 5436448837) (lf 69827176546398) (lf 10625756950164750401552)) (node (lf 8560118009301034107016) (lf 1761367) (lf 3277117) (lf 8560118009301034107016))))) (node (node (node (node (lf 155655) (lf 1433773) (lf 51682885550102) (lf 3350935)) (node (lf 918828891648401540) (lf 103366241058964) (lf 15101321423) (lf 1179664)) (node (lf 14429642887) (lf 8523341871) (lf 1639378441399468108) (lf 139652339056726)) (node (lf 15100813465) (lf 7315497029) (lf 141304359002361) (lf 15100813465))) (node (node (lf 11074117765) (lf 11611185293) (lf 53332555767885) (lf 3293515)) (node (lf 1812127763) (lf 136901614297269) (lf 1013431976714698912) (lf 92369446043676)) (node (lf 828750302635278472) (lf 4161142816) (lf 139654017433774) (lf 2064508)) (node (lf 99517413531813) (lf 7449731143) (lf 3318163) (lf 99517413531813))) (node (node (lf 11208351879) (lf 12819243183) (lf 123709890977949) (lf 3211615)) (node (lf 99516071190661) (lf 104466222637210) (lf 130307766132933) (lf 138549740404776)) (node (lf 103914386186389) (lf 56630687883271) (lf 1892535) (lf 103914386186389)) (node (lf 10846928735012546469894) (lf 1513262256791076880) (lf 3277083) (lf 10846928735012546469894))) (node (node (lf 92919001325703) (lf 3959857203) (lf 53332690034775) (lf 3342703)) (node (lf 47832446984199) (lf 68723570810909) (lf 1071984270166769830) (lf 138550679928886)) (node (lf 999903581619536014) (lf 127557309087880) (lf 68727664771132) (lf 999903581619536014)) (node (lf 26940786663433) (lf 50583239802948) (lf 3260715) (lf 26940786663433)))) (node (node (node (lf 9798992004) (lf 3288703013) (lf 6376087635) (lf 3260741)) (node (lf 11745239183) (lf 34638307680279) (lf 14967038159) (lf 85772107743256)) (node (lf 17593863946248) (lf 12819325111) (lf 139104127590605) (lf 136354475212896)) (node (lf 123705863905425) (lf 14832771277) (lf 141304291885304) (lf 123705863905425))) (node (node (lf 7231862348606289805445) (lf 15906218125) (lf 53332555702301) (lf 3260753)) (node (lf 10134659219) (lf 136901614280873) (lf 1153045214430625952) (lf 117658213859356)) (node (lf 1270064576834265106) (lf 55531042021381) (lf 811091) (lf 139654889193596)) (node (lf 125906229502117) (lf 7449731087) (lf 3211529) (lf 125906229502117))) (node (node (lf 13356032135) (lf 12819226767) (lf 123709890928845) (lf 3162467)) (node (lf 117108525670533) (lf 8389107771) (lf 1062977070777794724) (lf 123157382692916)) (node (lf 121508719730837) (lf 15503843527) (lf 8523849851) (lf 121508719730837)) (node (lf 100617059377319) (lf 15101206733) (lf 3178789) (lf 100617059377319))) (node (node (lf 9731907717) (lf 3959840787) (lf 69825498701903) (lf 3219847)) (node (lf 10268893331) (lf 139100906021021) (lf 66527500754985) (lf 125358553464916)) (node (lf 53328528777241) (lf 745551) (lf 140754468831420) (lf 53328528777241)) (node (lf 468400752277372936) (lf 6174711876) (lf 3211569) (lf 468400752277372936)))) (node (node (node (lf 2483134469) (lf 3020201997) (lf 14832853147) (lf 3211591)) (node (lf 927837190414786694) (lf 34088551858198) (lf 53332690051105) (lf 117657945423896)) (node (lf 2147688456) (lf 17114325167) (lf 1957999) (lf 1867876)) (node (lf 29139809902597) (lf 15906611405) (lf 3162371) (lf 29139809902597))) (node (node (lf 4764803079) (lf 7449485359) (lf 68725718556701) (lf 3342675)) (node (lf 99516071190675) (lf 1116994424494424216) (lf 59930162520133) (lf 1277980)) (node (lf 14698111123) (lf 15369609413) (lf 2089209) (lf 14698111123)) (node (lf 1368103) (lf 14027448463) (lf 3244301) (lf 1368103))) (node (node (lf 22541666164743) (lf 26941189333009) (lf 123709890863261) (lf 3178861)) (node (lf 7822122132367603810436) (lf 4094074925) (lf 61029808365639) (lf 139650057355316)) (node (lf 10805797015) (lf 15503777927) (lf 8523833403) (lf 10805797015)) (node (lf 127005875314855) (lf 1008921229322190992) (lf 3162407) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 32988906012708) (lf 12913288357932669026382) (lf 83572547584016)) (node (lf 12282175639) (lf 139100905906333) (lf 16712016101) (lf 138552693194836)) (node (lf 53328528744465) (lf 1794255) (lf 2089087) (lf 53328528744465)) (node (lf 8560081976655523119240) (lf 14295793812) (lf 3309875) (lf 8560081976655523119240)))) (node (node (node (lf 10000343173) (lf 12685025453) (lf 68725987057755) (lf 3162443)) (node (lf 7674638256168252850316) (lf 12819292327) (lf 53332622835744) (lf 1245208)) (node (lf 6789122479188201341064) (lf 4094042145) (lf 1648386740299874350) (lf 136354877866086)) (node (lf 55528894341157) (lf 5436465223) (lf 3227907) (lf 55528894341157))) (node (node (lf 10134560903) (lf 4228243471) (lf 105181121517887267174711324) (lf 3277149)) (node (lf 117110136283283) (lf 4228341811) (lf 486445941139456068) (lf 98967321215016)) (node (lf 51131384602653) (lf 125908377182341) (lf 2089191) (lf 51131384602653)) (node (lf 56628540153895) (lf 1712209) (lf 3293463) (lf 56628540153895))) (node (node (lf 9739988966106397196292) (lf 3288702993) (lf 139103053717661) (lf 3342701)) (node (lf 30238247673863) (lf 8389107757) (lf 495453140528414790) (lf 125356540198966)) (node (lf 855771900466610318) (lf 127557309087940) (lf 68727731888189) (lf 855771900466610318)) (node (lf 1035927981531652230) (lf 6107619411) (lf 3326247) (lf 1035927981531652230))) (node (node (lf 9887797121270329483268) (lf 103916265447573) (lf 15101321435) (lf 116557896908816)) (node (lf 118209782161559) (lf 4228341815) (lf 1117020816129425576) (lf 126458199326806)) (node (lf 10805813401) (lf 6241787981) (lf 69827176546366) (lf 10805813401)) (node (lf 385069) (lf 52232641372183) (lf 3309885) (lf 385069))))) (node (node (node (node (lf 141838207991812) (lf 1532079) (lf 122060220711062) (lf 3178821)) (node (lf 918828892453707908) (lf 846777897163456660) (lf 17114603743) (lf 136349106503696)) (node (lf 14429905047) (lf 69823216705591) (lf 1639378441399468076) (lf 125359358771296)) (node (lf 15100813457) (lf 7315628109) (lf 141304359002337) (lf 15100813457))) (node (node (lf 11074183301) (lf 15906218149) (lf 68725987057749) (lf 3342667)) (node (lf 3422740499) (lf 101717107875993) (lf 1153045214564941984) (lf 98966515908636)) (node (lf 828750302635262088) (lf 4026925088) (lf 1007715) (lf 2080894)) (node (lf 99517145063557) (lf 5302181903) (lf 3326211) (lf 99517145063557))) (node (node (lf 13355835527) (lf 11879702671) (lf 139103053766869) (lf 3244383)) (node (lf 117108257235077) (lf 1548349) (lf 129757943210180) (lf 139649252048936)) (node (lf 103914386186381) (lf 1468220762757849094) (lf 1761463) (lf 103914386186381)) (node (lf 10847144907794660253702) (lf 15101206735) (lf 3293467) (lf 10847144907794660253702))) (node (node (lf 10268778631) (lf 3557187603) (lf 69825498701915) (lf 3252619)) (node (lf 10256632912558071889926) (lf 95509714816837451367415836) (lf 1908841) (lf 139650191573046)) (node (lf 1318945) (lf 127557309071496) (lf 68726725247036) (lf 1318945)) (node (lf 26940786647049) (lf 6174711890) (lf 3309867) (lf 26940786647049)))) (node (node (node (lf 1089541) (lf 4094042157) (lf 8255168603) (lf 3293509)) (node (lf 13892722831) (lf 30239992635415) (lf 17114587343) (lf 92369177608216)) (node (lf 2147688470) (lf 17114325179) (lf 139104127590573) (lf 138553498501216)) (node (lf 1351717) (lf 15906513101) (lf 141304291885280) (lf 1351717))) (node (node (lf 1105927) (lf 1433647) (lf 68725987057693) (lf 3293521)) (node (lf 10403094675) (lf 136901614280857) (lf 6913040483) (lf 123155772080156)) (node (lf 10537361555) (lf 1459212463857246212) (lf 811059) (lf 10537361555)) (node (lf 125906229436549) (lf 4058707078566841466894) (lf 3227913) (lf 125906229436549))) (node (node (lf 7305658333200028598407) (lf 16040452239) (lf 139103322218709) (lf 3228003)) (node (lf 117110136348821) (lf 33539064504349) (lf 1892455) (lf 1474612)) (node (lf 8117288054694580748428) (lf 13893165191) (lf 8389615707) (lf 8117288054694580748428)) (node (lf 96218610196615) (lf 14027432081) (lf 3227941) (lf 96218610196615))) (node (node (lf 92919001325701) (lf 11289668611578937106450) (lf 69825364451415) (lf 3277179)) (node (lf 100615582834835) (lf 103915996946589) (lf 66527500738601) (lf 126458065109076)) (node (lf 2214830097) (lf 181425459019852) (lf 140754468700348) (lf 2214830097)) (node (lf 468400752277356552) (lf 121510330671253) (lf 3309873) (lf 468400752277356552)))) (node (node (node (lf 4630618117) (lf 7315234853) (lf 122060556427418) (lf 3227975)) (node (lf 26940249612297) (lf 30239925518358) (lf 53332622934096) (lf 123155503644696)) (node (lf 101715094462601) (lf 4228358193) (lf 69826438291535) (lf 136354743648356)) (node (lf 55528894308389) (lf 14832738445) (lf 3187075) (lf 55528894308389))) (node (node (lf 2617434119) (lf 4228243495) (lf 105180088500219139439820828) (lf 3178845)) (node (lf 117108257235091) (lf 4228358203) (lf 55531981545509) (lf 136349911810076)) (node (lf 14698373275) (lf 15369674949) (lf 2040039) (lf 14698373275)) (node (lf 30239724216359) (lf 13893165199) (lf 3326221) (lf 30239724216359))) (node (node (lf 13745036271621) (lf 3288719377) (lf 139103322218653) (lf 3195245)) (node (lf 1237015) (lf 4094074909) (lf 61029808365607) (lf 116560447045686)) (node (lf 10403111055) (lf 1035945575865442438) (lf 13946306041455445753914) (lf 10403111055)) (node (lf 127004935774343) (lf 5839167571) (lf 3211559) (lf 127004935774343))) (node (node (lf 10268844169) (lf 4026966066) (lf 12913288357382577635406) (lf 85771570872336)) (node (lf 14429659287) (lf 851282596235411612) (lf 136904835899561) (lf 139652204838996)) (node (lf 6509830169) (lf 14631420108) (lf 69827243532351) (lf 6509830169)) (node (lf 8560118005452542083208) (lf 120960574849172) (lf 3178813) (lf 8560118005452542083208)))) (node (node (node (lf 11074084997) (lf 11879686285) (lf 53332555816989) (lf 3195211)) (node (lf 7674638256168252850312) (lf 855785096552431766) (lf 53332488618016) (lf 136349643374616)) (node (lf 720660063086346376) (lf 34088887386144) (lf 140203773452495) (lf 138553901154406)) (node (lf 55528894275589) (lf 6376005711) (lf 3252619) (lf 55528894275589))) (node (node (lf 11208302727) (lf 7449600047) (lf 105181121531399715324264476) (lf 3293533)) (node (lf 86321931657349) (lf 4228341787) (lf 486445941139456036) (lf 100066832859176)) (node (lf 270233571774644236) (lf 1026937276964839556) (lf 2089175) (lf 270233571774644236)) (node (lf 56627600613383) (lf 53331750412305) (lf 3326231) (lf 56627600613383))) (node (node (lf 9740061023700435124228) (lf 3288670225) (lf 139103053652125) (lf 3211631)) (node (lf 47830433718279) (lf 8389107741) (lf 495453140528414758) (lf 126456051843126)) (node (lf 999887088542466190) (lf 114362498449544) (lf 68726792364093) (lf 999887088542466190)) (node (lf 1384489) (lf 5839151123) (lf 3162411) (lf 1384489))) (node (node (lf 86321394720901) (lf 103366442524836) (lf 123710025162959) (lf 117657408552976)) (node (lf 12282159251) (lf 8523341883) (lf 1941613) (lf 1753174)) (node (lf 10805813393) (lf 7315529805) (lf 69827176415294) (lf 10805813393)) (node (lf 483373) (lf 51682885648454) (lf 3162431) (lf 483373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbe1a1846907fd 0x1cc606581a7050d 0x1002399c54d0afd 0x14a41f2473587ae) (w 0x14a42bf47378ac2 0x19c038800c8e73 0x1cf613182768e77 0x1cfe02a8059000d)) (q (w 0x80c18481b70525 0x167c2e685e30342 0x1c2ca859d0b2e 0x1d0e070810e8e83) (w 0x15fc3a2c52b0529 0x1d2623e83768e8f 0x14c4200474b890a 0x1d3e13182948e9b))) (q (q (w 0x323a8c3d707cd 0x1d56076875381e6 0x1d5e23f834b080d 0x3443acc33907e9) (w 0x1d7616b82768eb7 0x614092475f8a62 0x1d8e25784dc8ec3 0x187a3b2c0c907e5)) (q (w 0xbc42b747678cda 0xc4c14f47698b0e 0x1dae27d854a8627 0xffc3b6c5290af5) (w 0x1dc619983f08edf 0x101a3b9c1a50411 0xc0c2bf477586a6 0x1de62c3856e8eef)))) (q (q (q (w 0x1aaa3bdc5b901cd 0xa4a3bec6a70192 0xfe211cc23d0472 0x5f40af423d8666) (w 0x1e0613182788eff 0x1bca24dc4630935 0x16f2368c6d10192 0x32437b45a58b4a)) (q (w 0x32437845bd8daa 0x192c31247838d9e 0x1e16101836f0bce 0x323c3c0bd0501) (w 0xeb43b74789817a 0xd4c00643a7874e 0x1dbe163856e875b 0x1e2e0a0813f0832))) (q (q (w 0x17a610185a90bd1 0x15ba3c6c1d3053d 0x30c365478f85e6 0xfca365c77d0182) (w 0x116c1bb477d88ba 0xe2c1b247918892 0x16a42df479386c6 0x1e5622e878e8b7f)) (q (w 0xa7a3cbc2f30501 0x6a41424799839a 0x1e7627f85728f37 0x1dd23cfc3d707d1) (w 0x120420347a188f2 0x1e962a9857e8f47 0x80a3d3c53107d1 0x121c25545e78bce))))) (q (q (q (q (w 0x115c3c747a9830a 0x1eb639c84008f57 0x1ebe07c80ef0019 0x8f23c4c0d10f11) (w 0x2dc006445b88b6 0x1dc08f47b1818e 0x1ed62a685648f67 0x323dbc3030525)) (q (w 0x49a3dcc0bf0166 0xe4c28947bb817e 0x1efe19b84ca8f7b 0x1f061b787670cbd) (w 0x63c0f447c38a36 0x1f1e333859c8f8b 0x144a3e4c0070bc6 0x89e26384cb044e))) (q (q (w 0xbae17582f10411 0xdbc00387c70c41 0x1f2e00c81ea8f8f 0x1c2cc859b0ef5) (w 0x1dee13182748b37 0xffa3e6c6670c41 0x112c20b47cf88d6 0x1434263444b8266)) (q (w 0x1f4e18183248fa3 0xa4a3eac52f0525 0xbd410447d784c6 0x65c26042ed85da) (w 0x169e2d485a68fb3 0x7ec26582210f79 0x88615681a90992 0x16a61f2852d0979)))) (q (q (q (w 0x1ef606580b90019 0x1f6e1f28329098d 0x7a23eec0b90501 0x32c3cb47df832e) (w 0x1f8e1eb83fe8fc3 0x1f5a3f2c54d0ac1 0x10a41f347e78606 0x1fae0bb84988fd3)) (q (w 0x9da3f6c2d90e79 0xb642b247ef85b2 0x1fce15686ce8fe3 0x1a3fac54d0fe1) (w 0x4523fbc59f0b3a 0x4c40b047f982ee 0x1ff61eb87ce8ff7 0x15823ffc5e90cc9))) (q (q (w 0x1f241014801870a 0xb6429582768f93 0x200e21387f18fe2 0x12f22f1c5e30405) (w 0x18841b748058a4e 0xbbc17482088c43 0xbbe294856485d3 0x1614392480787ca)) (q (w 0x4cc20b48098e4e 0x10a41f6448b8916 0x88e11182809017 0x1cfa162c1310589) (w 0x13222cec59f0b3a 0x14ac2bf459f8a1e 0x1a406c7b70e7f 0x12622cac5970b2a)))))) (q (q (q (q (q (w 0x38420145978852 0x1d42408c3d7101f 0x109c1f34813884e 0x205e06e8112902b) (w 0x43a40cc5591011 0xf5c201481b82ee 0x146c17f87fe903b 0x207e2bd857f047e)) (q (w 0x132a410c77106ed 0x14c4201433d867a 0x209616c85629047 0x9dc413c52b0ac9) (w 0x170633585c09053 0x2c2415c7ed0dc1 0x20be05d882d825e 0x26a418c0f50239))) (q (q (w 0x1ff4404483380d6 0x20d63ff851a8ffb 0x1d9e1b787670c89 0x252419c07f1065) (w 0x1ec09340958496 0x20e612f8326906f 0x1dda41dc2af0d9d 0x20fe235883d8a9a)) (q (w 0x1d0a420c4810949 0xb64193484382d6 0xb7c0b58326908b 0x212621a8564908f) (w 0x14bc25f484b85ca 0x10d43a8484d84f2 0x24e0498162909f 0x1822428c43507cd)))) (q (q (q (w 0x214e31486098cda 0x215628b85190f09 0x12b242bc52d09c1 0x216e2298859879a) (w 0x48242ec0710f75 0x100a42fc125003a 0x3241fa485790ae 0x169e2d3800690c3)) (q (w 0x592431c4ef0e29 0x81c17c4865811a 0x219e0d7828285f3 0xa0a434c4af09bd) (w 0x97c34242238446 0xa7c125816490d7 0x12bc270424b8622 0x21be04783ba90db))) (q (q (w 0xfca438c3370365 0x15342be4873889e 0x1b9416f86a890eb 0xdbc3e6860a90ef) (w 0x214439247cd8662 0x8940d948798d6a 0x11404a4225804a 0x2560c48832808b)) (q (w 0x1a1d3c471074d 0x166400345a38b46 0x1e2d080068b33 0x80a2d0c5df0405) (w 0x179410145df8bc2 0x17862f9826e8407 0x9ba2f2c5f504dd 0x18741b7426f8be2))))) (q (q (q (q (w 0x17ce30f836e8be3 0xdba2fac62306dd 0x189c1b7461d8c4a 0x187e31a83e086df) (w 0x12c21f0c63307c1 0x194c25846238c9e 0x189e32884b08c4b 0x155a258c64d0961)) (q (w 0x19cc2ab46338cde 0x193633885568c6b 0x17fa2abc6690aad 0x19ac2ea45ff8cd6) (w 0x184e33586128bab 0x1682321c66b0c85 0x19ac13745a18cd6 0x17c633585f084df))) (q (q (w 0x12c21f0c66b07c1 0x19ac2ab44b18cd6 0x17e633685f88aaf 0x195a31cc66d0c71) (w 0x19b42cc464f8cda 0x177e33685de8b33 0x16ba2f9c66d0be5 0x199c2e745af8cce)) (q (w 0x176633385d88b9f 0x185a305c6670c15 0x199c2f046178cce 0x188e33386228bc3) (w 0x18b2306c6610c19 0x1984003462d8cc2 0x80e3308202800f 0x16c22fac6610be9)))) (q (q (q (w 0x192c2e345b18c96 0x172e32585ca8b8f 0x1862307c64b0c1d 0x192c31746198c96) (w 0x18fe325863e8c5f 0x168a324c64b0c91 0x192c30e45a38c96 0x174e30285d28c3b)) (q (w 0x17722e4c6050b91 0x18142d945dd8c0a 0x16de30285b68b67 0x9e2110c4f70441) (w 0x65c42646058a5e 0xb5c16c86b88c97 0x99c13287c88ca3 0x9ec13b81950ca7))) (q (q (w 0x88c00f81b28caf 0x120c1bb46618506 0x15ba334c47b0ccf 0x19b6288866b8456) (w 0xc9a337c1a90505 0xe143c2467185ae 0x19ce25f84c10422 0xa0a419c0f90019)) (q (w 0x13a438d484d834e 0x19b6336856a90f7 0x21f62b583f10726 0x15543bb487f889e) (w 0x220e013827e9103 0x22161ed83d90f8d 0x1e9c13b488780aa 0x6e40df87c89113))))))) (q (q (q (q (q (q (w 0x223606c87f69117 0x4a23d2c4670f49 0x8941424129814a 0x6f4434422582a6) (w 0x1c2dd80ea911f 0x44c14881ec8b77 0x112e244844a9123 0x2c609781010161)) (q (w 0x16444348938172 0x221e214811507ce 0xa5244ac0d9021d 0x226606c889784d6) (w 0x7a244dc4670931 0x10643ce489d8396 0x22862988294913f 0x17ea451c4b50a65))) (q (q (w 0x32452c2e70406 0x107c44d48a78202 0x12fc0cc832e9137 0x33c1f948a9897a) (w 0x22442ce85e29157 0xb6c19282fd0602 0x22922cec895064e 0x6f427048ad8432)) (q (w 0x22c61a7835e915f 0x1dc2459c45d1155 0x12241bb48b588b2 0xa4a45cc48d116f) (w 0x6ec14b48bb8a56 0x1fc03680a0917b 0x223606e888c8143 0x44a082c1050ee9)))) (q (q (q (w 0x164197477583ca 0x101a45fc1ef0986 0x15442b248c1891a 0x15f2169c2d31187) (w 0x1602462c233046a 0xf9a463c233046a 0x19542f888c987b2 0x12641bf839f0a16)) (q (w 0x232e1088177093e 0xf0a466c5f30c51 0x7aa467c8cd04be 0x234602a8113006e) (w 0x16a419588c9119d 0x127c24c839f1196 0x23341e148c982ee 0x17c432a850a9197))) (q (q (w 0x22ec46248cd8422 0x142a45dc2330462 0xd2c1bb48cf8422 0xcbc2d3861091a7) (w 0x235e0f3811491ab 0x232c1bd837f0986 0x23661cf846704be 0xa5a46dc5470dc1)) (q (w 0x45246ec11303ca 0x3742cc88df80b2 0x22a429788dd01b2 0x18a4304864f119e) (w 0x191423b48a98786 0x237406c80dd0b32 0x12f4261852f0332 0x22a41b5837b06fe))))) (q (q (q (q (w 0x236412f839f11b6 0x5dc24c849f1192 0xaf42f085e29153 0x236628d857c9193) (w 0x14ca46ec52f09c1 0x83c2b348e1895e 0x16a2472c50311c7 0xf0a473c5010656)) (q (w 0x23ae2f388e98c5e 0x1582461c2cd1185 0x2016280837b100a 0x127c402839f11d5) (w 0x214c1e148eb9186 0x239412988ea90a7 0x150c39048e582ee 0x22a412f88e491d7))) (q (q (w 0xe427048a98fd6 0x8d4118886891cb 0x23be25784be91db 0xf9c1f6832b1109) (w 0x23ce1d484dc91e3 0xdc47248f58746 0x23de1bd832e91cb 0xf0a47cc4af0979)) (q (w 0x130a47dc36d06d6 0x235a47ec383070e 0x197c46c48ff82ee 0x149c3c285f305fe) (w 0x197e47e84bf11de 0x236646785e90cb9 0xbfc480c5550afd 0x24161c384bc9207)))) (q (q (q (w 0x452483c4af11c9 0x179c17e829303ca 0x197446784bf0a5e 0x96412985a70b46) (w 0x43c06c88df11fa 0x22a446d88d711a2 0xe842bd490982ee 0x158a485c46d093a)) (q (w 0xc8a486c503041e 0x1e142af890f85fe 0x5dc48588d70cbe 0x2434462841d0856) (w 0x14fc475465f8a9a 0x23ae015800c91af 0xcbc191855f0985 0x168430086070616))) (q (q (w 0x238446b490d8bbe 0x2a4053890d0aa2 0x2344213842b0b76 0x43c0bb88df02ee) (w 0xbf414948d782ee 0x13042f381e50a5e 0x94c46a85a3022a 0x43c46f80d904b2)) (q (w 0x94c12c88d111ae 0x109c32f842b02ee 0x796454890911fe 0x1c5232fc055102d) (w 0x2a41f341e583ca 0x22a610888e2902f 0x1aec37b80cf0509 0x8dc0f4818f0a7e)))))) (q (q (q (q (q (w 0x1640f748d1860a 0x23ec24e48d58332 0x11dc24e48d78812 0x235c21e836906fa) (w 0x17f4321862d0c7e 0x235e17385f70bf6 0x364471c1e3052d 0x181c2d188bf04d6)) (q (w 0xb7446a85a10bce 0x43a45fc42b0abe 0x23fe0c981e90522 0x22fc47f859d11ad) (w 0x2244180830300b6 0xadc13888db0cbe 0xb9a2cec327064a 0x197c00385fb11fe))) (q (q (w 0x109c21488db112a 0xc9415b88d50b3a 0x5dc0f28271064e 0x224602a88f08b3b) (w 0x16a61bd837f0b51 0xf9420784bb0ac1 0xdc3fb88850c42 0x44c0f781ed102e)) (q (w 0x103e1cf88df1122 0xadc11b81931149 0xc9c19281ef03da 0xe7c2078891110e) (w 0x237c24f84990b52 0x205e236857e881f 0xb1c16e88d10bbd 0x79419383251186)))) (q (q (q (w 0xe7c40283c30c52 0x18a62ce849f0932 0x79431482df064d 0x214a314c11500b6) (w 0x22b2402c8f706f6 0xadc0f484c3046e 0x11dc18288a490a7 0x17ec321862d11f6)) (q (w 0x214c0c982e70bee 0x18c223bc2b7073e 0xe0403e83c30b6e 0x4b400385c48b6f) (w 0x16dc0a080a50822 0x201423b82db021e 0xadc08a805500b6 0x23541388327064a))) (q (q (w 0x79424f8499073e 0x15f2003c6290b3a 0x9c420740a58aaa 0x1e003859d03ca) (w 0x50633b845d0d11 0x1e38a8177000d 0x79630e865b0a11 0x1a207c37f0f09)) (q (w 0xb34487400790c6 0x94c12c85e68823 0x33c179828488ef 0x16de18283248b3b) (w 0xc8a003c0070dfd 0x180c18545c58616 0x17ee48187848bef 0x146a003c0070e45))))) (q (q (q (q (w 0xe9427046298cc6 0x6f425784eb111e 0x35c1a084068c5b 0x10bc16f85648c63) (w 0x11b4233861c8c87 0x11b42338620900b 0x221e1e0849e90a7 0xdda448c42f0931)) (q (w 0xcfc1b148ad8792 0xc0c3a348bf8f26 0x220e44182808e8f 0x1a468c4631019) (w 0x15342bd40078a72 0x23fe174828091af 0x1c37f4909819e 0x24364768324800f))) (q (q (w 0x1272487c40d0a65 0xec1a348f591ea 0xcc4307865a9223 0xcac39b49138a12) (w 0x1440fa47378a02 0xc040e08292922b 0x22340e18296922f 0x24662f385e30b46)) (q (w 0x246e1d0839d09b9 0x97419348f591ea 0x247e27f8566923b 0x1684490c6550a11) (w 0x27c00d80869247 0x5c42cb4925813a 0x24a60608280924f 0x1214495c3c70955)))) (q (q (q (w 0xe5c0a58086925b 0x26c04f821f0046 0x1c406281268047 0x52e22783f8810f) (w 0xa7a10fc4c50cd9 0x3cc092439783b2 0x24be0308183098b 0x412498c0ed0019)) (q (w 0x106424c493388c6 0x48401e8126926b 0x21c619c8870926f 0x24e62ca86070661) (w 0xd2249dc2230365 0x143c2b8493d874a 0x2506081800c927f 0x21c41fc494381fe))) (q (q (w 0xe9e1d383ae90e3 0x12621d7c33707e1 0xc9a4a2c41d08ca 0xf9a454c2dd1152) (w 0xfca206c409081a 0x43a4a3c3f10052 0x1bc3dd494982da 0x252e23589268f77)) (q (w 0x25362c1824f02c9 0x253e066833907f1 0x12924a8c1870949 0x614253495387a6) (w 0xaac0d4828692ab 0x25661e384a492af 0x15c24adc33707e9 0x1c408f495d88ba)))))))) (q (q (q (q (q (q (q (w 0x1ece0c187b292bf 0xfd24b0c2af0501 0x9824b1c3f30722 0xb6419149658bda) (w 0x25a612f832492cf 0x129a4b5c3030af9 0xc0c14a496d8302 0x1214251496f84c6)) (q (w 0x25ce131875c92e3 0x4124bac0c30ef9 0x5bc1924977891a 0x25ee0b5832292f3) (w 0x12924bec4810209 0xcd41af497f879a 0xcdc1fc4981879a 0x12b24c2c0c91307))) (q (q (w 0x1e841bb4987830a 0xd4c4c087a18eae 0x43a4c0c06701f6 0x11e420b498982d6) (w 0x263618183209317 0x25ba1c5c38b07e1 0x8ac289498f81c2 0x264606081208a27)) (q (w 0xc8a4c9c07b0cc1 0xecc1af499582e2 0x265e07d840700ce 0x256a4ccc2d70645) (w 0x19c092499b816e 0xc9a4cfc0f9133b 0x32414149a182f2 0x26960c281209347)))) (q (q (q (w 0x4924d3c4630949 0x264c09149a980f6 0x26ae03387609327 0xa024d6c5d90395) (w 0xa8433749af8542 0x26ce3a682969363 0xdba4dac1a904fd 0x7124dbc3870812)) (q (w 0x26e626e84e10476 0x1272437c3c910dd 0x110c4c5410b8216 0xbac49f82089317) (w 0xdda49fc311061a 0x26f61e389bb879a 0x8ac4dfc2c30411 0x7c24e0c56f0ad6))) (q (q (w 0x9da00dc0250036 0x1dc08e41f18ca6 0x99c00c859a8ca7 0x270e13b827b04c6) (w 0x148a3b8c44d0ee1 0x100a127c24f0772 0xee607282970076 0x1eb24e2c39d0691)) (q (w 0x19324e3c30308d6 0x10643da49c98c3a 0x2736068884c9397 0xc8a4e7c07b03f5) (w 0x274e0b589d185be 0x10024eac311053d 0x18bc331476d8eda 0x15ec485851b0786))))) (q (q (q (q (w 0x5dc24e849906fa 0x16c08a49d788d6 0x276e227876493b3 0x1720d6c1ad0b3d) (w 0x11ac2bd459f8b66 0x14242b149dd8a9a 0x27861c784c693bf 0x14423cec2c70f39)) (q (w 0x4724f1c399045a 0x121c25349e580f6 0x27a603d811e93cf 0x1faa4f5c37d0879) (w 0x14a43e747eb88d6 0xd8a294c90b073a 0xa8442649ed8682 0x21b6274886c93df))) (q (q (w 0xe2a4f8c4e9120d 0x13a4477438b871a 0x1cde218873693e7 0x223a43fc58710fd) (w 0x10c4473488f89d6 0x16a61be85a891cf 0x27d61b18029117d 0xdba4fbc1970f01)) (q (w 0x1f624fcc41b084a 0x27ee27487d9895e 0x278e2b989e302a5 0x9e24fec8ed03d1) (w 0xe4c2b949ff833e 0xf7c06d84029403 0xadc15c82929407 0x8cc3ea84de940b)))) (q (q (q (w 0x38408847d5846a 0x1b942a0872c940f 0x282e15589289413 0x1f1a506c0db0801) (w 0xffc06d8a0f8686 0x191423a4a118e6a 0x9ac14b44758be6 0x20041f2464581c6)) (q (w 0xaac4f24a138862 0x285e10681a2942b 0x286607880b50241 0x24ee064893b1345) (w 0x130425e82170a15 0x12a250ec52d1437 0x247250fc3c70906 0xc540494a2182e6))) (q (q (w 0x93411489be8127 0x5843bf814f02a2 0xa4c01b80e882c3 0x1342034229852a) (w 0x10420340498092 0x11bc2bd424d807a 0x1d142be477f8aa6 0x26fe30d83488e8b)) (q (w 0x288e23784710f09 0xdda512c26504ed 0x15aa513c3d10796 0x1262514c66d0a1e) (w 0x1b921bec49d06fa 0x18f2515c6a1054e 0x28be4f58a2d8bea 0x976465825d0f09)))))) (q (q (q (q (q (w 0x142a4e7c4fb139d 0x12bc3ec84bf070a 0x16542d54a31832e 0x1742519c05f0b57) (w 0x1b9a51ac1a10b46 0x71251bc53b0a6a 0x16020e2c5e30bb2 0x11ac24c4a3988e2)) (q (w 0x23c420589c89477 0x11ac2c048f18a66 0x11da319c5330c66 0x2726191832705fa) (w 0x137a448c1711121 0x280251ec2970a5e 0x65c13c43918722 0x28fe039800c9403))) (q (q (w 0x8b6116822b02a5 0x29062f88637086d 0x81e102820705ed 0x9fa2fbc2030bed) (w 0x11943104a438542 0x8d428d4a4588d2 0x291e21a88288a37 0x219e06282a310cd)) (q (w 0x292619c80c707f1 0xa52525c2a11399 0xd22526c26301c2 0x49a527c6210c2e) (w 0x1f5a528c125015a 0x3943e34a53837a 0x295e0de81ec94ab 0x20da52cc0c7024d)))) (q (q (q (w 0xd042724a5b8192 0x26fe2d389be94bb 0x297e14b8531101d 0x32530c0e30801) (w 0x24ea014c029015e 0x166c20140af8546 0x298e1cf87c69277 0x228607088a1101d)) (q (w 0x1ec532c0f50ec1 0xa9c07a829e94cf 0x29ae1fe829894d3 0x29b61098219097d) (w 0x29be16482d50bd1 0x69c0fb4a7193f2 0x23743db4a7380de 0xb743c248dd837a))) (q (q (w 0x16ac02e4a75859a 0xd1407288568b57 0x29de0bb832490af 0x158253cc5cf0bc5) (w 0x203253dc54f0842 0x6f418188dd14d6 0x29f64fa812294d7 0x215253fc54d0ac5)) (q (w 0x63c13d4a81883a 0x2a1613482929507 0x2a1e23685170af5 0x7aa544c88b09c1) (w 0x9640f74a8b89b6 0x3fc4174a8d8326 0x2a4606d8110951f 0x2a4e0cc832d0981))))) (q (q (q (q (w 0x6fe0df834510d9 0x14ca54ac2ff0149 0x1642d14a978bc2 0x37c2d34a99822a) (w 0xca43cf4a9b81b6 0x259e0bb8966953b 0x169a54fc0e10e69 0x45406d80df0026)) (q (w 0xd40198a5e9543 0xafc0954a5f81c2 0x2a8e2ef85d6857f 0x71a552ca2100bd) (w 0xbfc2f34aa39546 0xf5c5094aa7860a 0x2aae1d2836e9553 0x2852556c1b50531))) (q (q (w 0x149c26f4aaf8182 0x2ace23287849563 0x1fda443c42b110d 0x7843eb4ab581ca) (w 0x70c42b4ab78642 0x8dc11f84de9573 0x2af606381229577 0x1fa24b4c17912d1)) (q (w 0x44255fc75d0a62 0x7b2560c05501be 0x2b0e1a480350076 0xc9c562c2db154d) (w 0x2b265278402958f 0x2122565c01903dd 0x1504393484985be 0x2b3e2a286e0959b)))) (q (q (q (w 0x100a568c2e9050d 0x2b4e54d85a7068a 0x1f343078aa71471 0xae41904ad58662) (w 0xf9215cc5e5057a 0x1472482c32b120a 0x784434886d074a 0x197433288cf13e6)) (q (w 0x11bc4814ad791da 0x21a428b85e706de 0x2b5c46789f303c2 0x96456985a30cba) (w 0x14ca467c1bf04a6 0x190415c843b0816 0x10ea56ccad30b46 0x10341d18adb945a))) (q (q (w 0x2b6406d87350806 0xcb41f3838304e2 0x6fc25783d707d2 0x28441a188f295b3) (w 0xf5c56988f386de 0x1e1428189f295a7 0x21520f1c1b903c6 0x2b7643481e90326)) (q (w 0x1534299826d03c6 0x100c1d18475095e 0x2b4c06d8a910e6a 0x6fc25783d70842) (w 0x43c54d88f283c7 0x78c56c816b0846 0xf9c1c184af037e 0x78e1eb83e9065a))))))) (q (q (q (q (q (q (w 0x17a479c3a511ad 0x23344f94ad982e6 0x100c0f3840d0746 0x233c06d8a910e6a) (w 0xfa419683e70706 0x9b429948cd87ae 0xe8c4f986730ab6 0x2a4439a840303ce)) (q (w 0x23342108ad301b6 0xf9c1c184af037e 0x94c1eb83e9065a 0x78e0f1871a8ce7) (w 0x78e0f186730e35 0x2a6c20686410875 0xfa41c1840307fe 0x10ea466c3d707ce))) (q (q (w 0xdb41a448cf86da 0x186c32088cd0876 0x45406f8a9b02d6 0xf9c1f483830222) (w 0x2b3c0f14a9187ae 0x149c25789d683c7 0xb9c0fe8a6d0616 0x5dc53b8327056e)) (q (w 0x12744e283fe93af 0xe0c4eb8673148a 0x16c1f38429084e 0x2a6c30d87f7022a) (w 0x168c2fe85990c02 0x5dc08780df01b6 0x19ce1eb83e9065a 0x78a4e2c3a30be1)))) (q (q (q (w 0x2b4a0f1c2710ce6 0x108c08780db01be 0xf9c1f4838302d6 0x78c36149d787ae) (w 0x11c428d80a483c7 0x153c2b24ad3954e 0x106c3104adf8842 0xffc1be8499073a)) (q (w 0x127a570c3d7093a 0x11a452289f90b52 0x37c54d87f715c2 0x115c1124ae382ee) (w 0x158a572c18105e6 0x19143e34ae78a06 0x297c52787c7837a 0x281c2068383065a))) (q (q (w 0x203c1d183e707d2 0x2ba6070873507ae 0x17920f1c1e30d86 0x8c40e542bd857a) (w 0x18da575c1eb03de 0x103421d88cd138a 0xf5c1f383e90706 0x271654d89f8919b)) (q (w 0xf9c24a8469021e 0x1540884aed87ae 0xd22577ca9b0b4e 0x2bbc30a8403000a) (w 0x2bc61b785f31536 0x2aa579c03b03d5 0x22641358169057e 0x17242d985a700be))))) (q (q (q (q (w 0xe0c1968a5f06de 0xfa43a18a07081a 0xf5c40783a307ce 0x10ea57ac0e10e6a) (w 0x36c49c4af78c6e 0x2bee1c180df15f3 0x160457ecacd0dc1 0x7ac0f784db0636)) (q (w 0x24e4009801911be 0xdb40b5843a95ff 0x176c31c86190692 0x237c57581770bae) (w 0x2bfc57d80130032 0x3841eb83ff0ab2 0x2bfe1c180df01b6 0x19544efc55113bd))) (q (q (w 0x2c0621085f10f0a 0x96418d85811412 0x7bc18e81b909b6 0x4c00c88df03d6) (w 0x2c0e1c183431272 0x10ec582c5510ac5 0x14241a485df06da 0x96431c864f0c32)) (q (w 0xc7411885d70bb6 0x2bac0f7817702d6 0x4c00c88df03d6 0xe0c57f8b0315f6) (w 0xf5c1ff83e707d2 0x1cd406f80db01c2 0x7b40fe81ca8c73 0x2bfe5758a170346)))) (q (q (q (w 0x7f4109830b063d 0xc7e50b81a303fe 0x17c231cc1e30c71 0x10ec31b8afd08e2) (w 0x2bda581c4950ab2 0xb02580c5f11602 0x19542e085a10252 0x14bc29385630a12)) (q (w 0xea423884dd1412 0xc7412c831b1602 0x8c424a83fd1606 0x7bc0f580e102d6) (w 0x2be446f80130032 0xfa42068ac10706 0x18e41eb83e703c6 0x17cc2388afc9607))) (q (q (w 0x3845818aeb0bae 0xe0c57c80130032 0x18e42068ac107ce 0x2c0e1eb83e903c6) (w 0x4441d180590f99 0x10341c18b030806 0x78c1eb83e707d2 0xb344ef41e38c72)) (q (w 0xa640dd89be8c73 0x100c1d1830314d6 0x285c0f649df87ae 0xe0c49c4a1783d6) (w 0x2c1e00989389607 0x4441d180130f99 0x4c08a4b098806 0xf9c57684951617)))))) (q (q (q (q (q (w 0x2c22576c3d707d2 0xfa41c18735081a 0x1b0a586c3d707ce 0x136c14c41e383c6) (w 0x16342544b0f8e8a 0x136c3ef4b1187a6 0x240c23b85e50efe 0x9ec16a8a309627)) (q (w 0x150436a4a31832e 0x2c4c5188b158d92 0x102c4df84af0a66 0x28c62d1843b06da) (w 0x192c0cb855f04f5 0x28c4589c6cf0abf 0xfa41c180df01c2 0x2bbc32e864107ce))) (q (q (w 0x1cd406d83d707fe 0x15043904b178272 0x2c5c57d4b198a8a 0xf5c1f383e90e6a) (w 0x2b1e5638324962f 0x2c764818b1b88ee 0x2c7e0cb82d704f5 0x28c40b58b1d162a)) (q (w 0x168c1f3838301c2 0x2bbc32e864101be 0xfa439a80db07fe 0x157c3534a3187ae) (w 0xf5c1f38a31109e 0xfa439a8afb162e 0x1b3a2afc3d707ce 0x237c0f7831d04f6)))) (q (q (q (w 0xfa42af80130032 0x1e122afc1e307ae 0x1e12353c8d7074a 0x12bc4eb4a318686) (w 0x2c54466847115e2 0xfa41f38383081a 0x23324ebcae907ae 0x275c0cb827b05ae)) (q (w 0x2b0457c8b0893af 0xe0c20689d715d3 0x275e1eb83e707d2 0x275c1eb8b1307cd) (w 0x2ba24ebc1e30abe 0xf9c1f48383081a 0x275e2af89d707ae 0xdba2f2c5a30bc9))) (q (q (w 0x11bc238854d1552 0x1b542388b0095d3 0xc4c0b58259063a 0x10343648109056a) (w 0xe0c2af88df140e 0x44406b832d07ce 0x7ac0f78231036a 0x78c1eb83e90032)) (q (w 0x157e4eb80590a92 0x7bc2af831d04f5 0x16446f83e90032 0x2bea02cc3d713ae) (w 0xfa439a80e10ce6 0x237a2afc3d707ce 0x2baa2afc55f02ee 0x175c508839d0216))))) (q (q (q (q (w 0x65c54d859913f2 0x37c06d80e1065a 0x106c1f483ff0e6a 0x42e1eb83e7084a) (w 0x42c339cb070ff1 0x157c1f383e9084a 0xf5c39a80db01be 0x9ea02cc05915da)) (q (w 0x2aaa085c2d5033a 0x2a9c2bf85810816 0x2a6c364c5a30abf 0x36c1c1832d0216) (w 0xc6439f49d781be 0x2bec00c827904f6 0x1b1c4eb8b07022a 0xf9c1f483830a82))) (q (q (w 0x36c1eb83ff0d7a 0x1cd407086bf01be 0x1a9a555c05903c6 0x1a9e46b8733047e) (w 0x43c56cc03515b1 0x16cc54d84030222 0x11c42a086c695df 0x2bd435f8aef06de)) (q (w 0xf9c1f48383065a 0x164555840d07ae 0x5ac16c843a95e3 0x4c00c811504f6) (w 0xdbc2f88a9b0c6e 0x1afc2a086c708e2 0xe0c5788b0d01c2 0x10341eb83e707d2)))) (q (q (q (w 0x78c02c86bd1556 0x37c578867283c7 0x78c576873501b6 0xf5c1f383e90706) (w 0xd2430c862883c7 0x29c29984af0c53 0x1dfc3bb83050b36 0xdb41ff80390afe)) (q (w 0x1cd40f183d70816 0x2a345534673865a 0x5bc09e805d0642 0x18742d98477163a) (w 0x2b9a363c90306de 0x1b1c57b4aab85ba 0x267c00646c78be2 0xa8c0c2885f15cf))) (q (q (w 0x2bde0c981e895e3 0x176c2af84770396 0x2bc4370455f9206 0x2bee2a2870895f3) (w 0x166c0518af90db6 0xe941a18a390606 0xe0c06b81e30d8e 0x1cd41eb83ff0072)) (q (w 0x23841a446c7865a 0x18842d38617014e 0x235c2a683a506de 0x1b1c36748e18072) (w 0x78c339869d11c2 0x1cd41ff83e70706 0x19ce1eb83e9065a 0x1a3435085870f55))))))))) (q (q (q (q (q (q (q (q (w 0x1b1e34886970d46 0x168c2d38ad70571 0xae62578533014e 0x8dc173c2e70641) (w 0x7a40e5820103fa 0x12dc575805d04be 0x14cc2fc85dd0b66 0xd2405386150c36)) (q (w 0xffc01c82b9137e 0x64c17342b98706 0xa34134847703d2 0x17f425781bd0a66) (w 0xae407185a3137e 0x108c21083ff0072 0x78c1eb836d0816 0x1a4a146c32d0e6a))) (q (q (w 0x78c34e42b98a82 0x1b6c2a0871085cf 0x17f62a086e08bf3 0x23860c282a31321) (w 0x1aa256bc6e70d76 0x2b5c2c387ab0a82 0xe3c3d447ab81ae 0x2be62c3856b0cda)) (q (w 0x4e443c84b30e4e 0x38c2ca86370876 0xe41c1841915fa 0xfa414682e7065a) (w 0xffc39a867307ce 0x1ad243cc70b07ae 0x238606b86e111c2 0x58425281331375)))) (q (q (q (w 0x1ad40c284870182 0x169c1b7839b0e4e 0x106406b88e101c6 0xf5c1ff80390706) (w 0xa34367832d0e6a 0xb9c43c884f0e16 0xf5c1f483e70ce6 0xd2426a8532851b)) (q (w 0x19ce1b6840b0efe 0x2c7457f816f00b9 0x19cc3e6843b0686 0x184c2e985b30c76) (w 0x1844307860b0baa 0x24e419880a70c0e 0x21e61ff80390706 0xe0c43c80e31271))) (q (q (w 0x1cd41eb83ff0072 0x645458a4e90f3 0x235c1d287cd0026 0xa8c3cb48e18842) (w 0x19cc51849bb8182 0x175c2f185e10396 0x24f42c041cb8bbe 0x18640e5830314d6)) (q (w 0x8c4481825908ee 0x4c00c81ef03d6 0xe41c188790006 0x238439a83d707fe) (w 0xf5c1ff80390706 0xa8c3b041cb8e6a 0x285c17980510d52 0x14cc56b84d90ef2))))) (q (q (q (q (w 0xd0c3e6840b0846 0x18442e9841907ae 0x2272211c3830662 0x5bc2ab831f0402) (w 0x17429987ab04be 0xd2457f862706da 0x29c06b83d70846 0x38c5048b150c1e)) (q (w 0x17542ff80391272 0x16cc2e986070c26 0x8061c183310c22 0x17e218fc5410db5) (w 0xe0c49c80e30402 0x169407342018072 0x21ac1e987a88847 0x1c2c39387250b0e))) (q (q (w 0x804009801903de 0x72c1eb83ff0e6a 0x8dc0d181e88403 0x11dc190830b03fa) (w 0x174c29985510aba 0x184430785ff0962 0xcc41a180a70c0e 0xe41c187cd1272)) (q (w 0x1e141668b0089b3 0x18e42ef45578842 0x2bac2eb85ff8c9e 0x8c412c85570686) (w 0x4c00c81ef03d6 0xf5c26c85578706 0x24e226cc4210072 0x184e58381bd0f96)))) (q (q (q (w 0x1ad443580c10f65 0x640f786cf01ae 0x13640718b071272 0xe0c0e58201109e) (w 0xffc01c83e707d2 0xa3434e873507ae 0x174c57f41cb83c6 0xcc430386110baa)) (q (w 0xa362d386c88403 0x124c20c85910f1d 0x109c35084290d1a 0x127418d8a3889b3) (w 0x94c3c2839d074a 0x6e43c245d39206 0x26b42f146398686 0xe9451c83050c9f))) (q (q (w 0x174c0f68639149e 0x7aa364c903151a 0xc1c14885e70326 0x27e41d28a390612) (w 0x1b2407185a70b46 0x1cd41eb83ff0072 0x9642e946c98836 0x29b44d0805c8ba7)) (q (w 0x2b744fc86390b66 0x1e3e20d84af0686 0x1742d985b10abd 0x127451c8179060a) (w 0x1e3c527839d074a 0xffc01c89030ba6 0x1b2420d873507ae 0xa4457b85e280bb)))))) (q (q (q (q (q (w 0x28e404b8309060e 0x27e41ce83a5093a 0x38c2d585a70fee 0xffc01c86c900ba) (w 0xcb41c1873507ae 0x1aec4dd86e680bb 0x12fa04bca090bfa 0xb04149852703c2)) (q (w 0x11dc18d831d04d2 0xb0615d853283c3 0xa3c25b85e70642 0x7b40f781b70522) (w 0x16ac546850b03c2 0x170c0948ae102f2 0x169c3fb85a30cba 0xe41c1809701c6))) (q (q (w 0x106c39a83d707fe 0x1741968429084e 0x1760f182e70d9e 0x1f342df800301cd) (w 0x15d426c412993f2 0x7ac1488a3883c3 0x24e45278019074a 0xe40718613160e)) (q (w 0x106c1c1812889b3 0x8042cf86108253 0x4c56542018662 0xe7424e81790402) (w 0xe42e981290e5e 0xffc1c1841b09b2 0x25a100c73507ae 0x1c6a04bc429084e)))) (q (q (q (w 0x157e39384d98a7a 0xe0c04b80e30c26 0x1a7410086cf0072 0xf5c1ff81e300ba) (w 0xf9c1f481cb0e6a 0xa8c372405d87ae 0x108c23b40978d42 0x8063bc870a8397)) (q (w 0xffc211c0390b35 0x95612a85e28b3f 0x16ce0c882d504f5 0x9ec0f783170e7d) (w 0xa34009801904f2 0xc5e1f485b30706 0x15fc1d2855306dd 0xe9456d45bf8b02))) (q (q (w 0x174e2bf85810aa6 0x2a9c364c60f0661 0x24e23c7c75d0ba6 0xe40718781032e) (w 0xfa41c1873507fe 0x142a3d4c3d707ce 0x65c325827b0432 0x1e040ca87a88a17)) (q (w 0x1cd41eb859e8f53 0x98c0c887408b3f 0x9e4133859e8e83 0xf5c1f48197065a) (w 0x1d060cb87408f57 0xfa41c1878f07fd 0x1a9a3c7c3d707ce 0x9dc3c7842105a2))))) (q (q (q (q (w 0x65c0c8859f04ce 0xfa41c183ff032a 0xc5a2cfc3d707ce 0x167c18bc27904ce) (w 0xf9c39a83ff0072 0x78c02e87a907ae 0xaf41d2861c8b3f 0xaf6295873f0af6)) (q (w 0x293a353c72f0f99 0x2b523c7c4250836 0x644353878f074a 0x1cd41ff8039032a) (w 0x1eac212841b07d2 0xf9c18b83d707ce 0x1cd41eb83ff0072 0x1a9e1d289be862f))) (q (q (w 0x78c02e87a9062d 0xe7424e43178b3e 0xe40ca859a8b3f 0x4c0e581ee8f1f) (w 0x1e3c13c82650846 0xffc1f481cb8072 0x1c9a211c73507ae 0xb1c39284190402)) (q (w 0x1834198420185b2 0x1e3e1c1843b0c7a 0x1ea62f1860b0661 0x108c133820104ed) (w 0x78c02e83d707ce 0x10843104201862e 0x96c12a43178862 0x8c42d581ea84ab)))) (q (q (q (w 0x9563fb85e304aa 0x7a212dc369119d 0x178a1b4c88b04aa 0xfa2211c1e9036e) (w 0x18d22d5c3e71606 0x1e023d5c40b0576 0x27dc2d547cb832a 0x21e607187cb07ae)) (q (w 0x80439a805d01ca 0xc6425886328403 0x1274303860d0592 0xe741d2833104ee) (w 0x4a400182670e5e 0xf5c1ff80390396 0x4a6212841b0e6a 0x1cd4094803910f1))) (q (q (w 0xf5c1f483d707fe 0x78c10083d707ce 0x17410083d7102a 0x169c32e850a8253) (w 0x1094213832d04ce 0x65c1f383e904f2 0x8041ff87350072 0x17602e812907ae)) (q (w 0x2bca094c26508ed 0xc40f541cb806a 0x72e0e58403006e 0xb5c3ae81290641) (w 0x17d4553863d0876 0xfa42d983830c3a 0x11ac237847107ce 0x4a61eb8afd00ba))))))) (q (q (q (q (q (q (w 0x9ea100c2b90d45 0x169a0c8c19105c2 0x9e419689b704ce 0x65c1f383e90c96) (w 0x99c1d1893a8573 0xfa413c82b9065a 0x2aa15cc19707ae 0x4ec2d584b181c6)) (q (w 0x98c13b83b90f96 0x1f32285c3d707ce 0xe0c285878f08d2 0x1f2c1f383e9081a) (w 0x27dc094805d07ae 0x165449041298252 0x99c13d81950b66 0x94c2d0450b84ee))) (q (q (w 0xdc28481ed0caa 0x1f341d184030062 0x14ac13285630a16 0x16cc13d8277032a) (w 0xfa4206843105b2 0x1712285c3d707ce 0x80c2e5860302f6 0x188c32c42038bce)) (q (w 0x171629985630a12 0x4a6094850b00b9 0x4a40cb81cb0571 0xae602e81e307ae) (w 0x4a2285c1bd09c5 0x2b1a094c2b913ee 0x29215cc25f02de 0x96423b84db154e)))) (q (q (q (w 0x2bac0f781eb0806 0xc00c801301ce 0x17cc2dc87cd0bb6 0x78c57e84710c3a) (w 0xfa41c1805d081a 0x17420f1c3d707ce 0x285c2f9c3310c1e 0xe8c2018031006e)) (q (w 0x17d600087cd0002 0xfa4206838303c6 0x4a402e83d707ce 0x180e07a89a483c7) (w 0x1a84372870f012e 0x15dc299460d8da6 0xea4285855e8c67 0x225a31ec4750746))) (q (q (w 0x2b4c23b465981c6 0x6400981ef04b2 0x18741b786630b4e 0x29ac32c84710bea) (w 0x196231ec63d0606 0x100a319c26b0c66 0x4c0f58349051e 0x18cc29985a70032)) (q (w 0x18ce23883d70c4e 0x169c00c801303d5 0x103431e478f8c8a 0xf5c1f383e90706) (w 0x1f2e1cd83768c7b 0x78a0d8c50f0361 0x18f602e81290c7a 0x2056181865913bd))))) (q (q (q (q (w 0x18f243cc2690a65 0x9a4160463d83be 0xc9414585328583 0x1e3c16084770c9a) (w 0x18742fa86271392 0xfa424a842513f2 0x78c09483d707ce 0x119423584690ab2)) (q (w 0xa2e31e81df00ba 0xf9c1f484250c25 0xa2c0de864510ae 0x77c1eb81e30c7a) (w 0xa2e1a4840283c7 0x21e2309c3a3149d 0x6f4319463d8aa2 0xa7a319c78f0c2e))) (q (q (w 0x17d4319464d8206 0xf5c57483170c3a 0x174238846f0252 0x18ce218854d03be) (w 0x215e35485410d75 0x21e620183a308e9 0x39e07385ff0b71 0x15742f186230a65)) (q (w 0x172c23b45ff859a 0x1714191855102f6 0x5ee14782910bfe 0x157429986c90c4d) (w 0x138c0dc87a8851f 0x100c2cd80a7051e 0x17d423a83a30752 0x80a147c2dd059a)))) (q (q (q (w 0x68a101c25304be 0x193a0d1c1e90be6 0x80c19081a3046e 0x158a0d1c5c50aa2) (w 0x68c26e85271226 0x180430483308347 0x7f412c83210616 0x166c05381a303fe)) (q (w 0x11d41d183a90806 0x164094828f0bea 0x204c02e840d07d2 0xf5c1f38431109e) (w 0x96407341a383be 0x155c0f7840304a6 0x204c00180190026 0x10c41f485f5109e))) (q (q (w 0x174094840d07ce 0x39e1eb81df00b2 0x39c0d184710f99 0x10c402e840d07d2) (w 0x39e0ef83d707ce 0x16aa0d1c3010bcd 0x100c07181290bea 0xfa431984750746)) (q (w 0xf9c2188813081a 0x39c1eb81df00ba 0x96412f817a83fb 0x4c0f781eb04a6) (w 0x100c28581fd0032 0x18cc23a83a30752 0x213c409840d07d2 0x39c1eb83e70862)))))) (q (q (q (q (q (w 0x39e0ef805900ba 0x39e07381e30e49 0x21d20bdc63913f9 0x23140f4823b046e) (w 0x5ec2f341e38a9a 0x156c281853304da 0x228a0bdc4af097e 0x102423a41eb8ab6)) (q (w 0x1a7457886ce83fb 0x100c2fc80d70dc2 0xf5c05181fd0746 0x239c02e812900b2) (w 0x39c3a8881303be 0x7fe582820283fb 0xb342ae8a970bc5 0x12dc25d825303fe))) (q (q (w 0xc40e58a8d03da 0xe8c201859b006e 0xf5c19681fd08ea 0x39c47380590252) (w 0x1743a884091026 0x7f61eb83e903be 0x1430e817b149d 0x7ac53a856282f7)) (q (w 0x78c0bd8403014e 0x2154564417b8a9a 0x14cc2be826d014e 0x5ec0c984b7154e) (w 0x11c430e854d07ae 0x17420480e711ce 0xf5c1f4800503be 0x17820bdc1fd0ea2)))) (q (q (q (w 0x12ec2998563059a 0xcb43fb81cb096e 0x1534310817b07d2 0x1d4420481fd08e2) (w 0x239c094805d07ae 0x5ee42781df01ce 0x191420181bd0c25 0x239c1eb800501c6)) (q (w 0x17420480e702f6 0x95421141e383be 0x12d4281863d03d7 0x1fdc0f541fd8fee) (w 0x12ec0e581fc83d7 0xb3416e81ea83fb 0x72c25f85270ac6 0x6dc180824083d7))) (q (q (w 0x178c23b83ab0752 0x7fe3fb85a3062e 0x7fc072881510f1 0x7ac0c984b70c7a) (w 0x1641eb832d03fa 0x109c073817b11ce 0x78c0ef805d0812 0x5ee1eb83e90ea2)) (q (w 0x1407187c70515 0x2b0c11985e683c7 0x100c13482990326 0xee40dd81cb037e) (w 0x185c0f187f701ca 0x11a42328a450c3a 0x241454987c68327 0xf5c257862d037e))))) (q (q (q (q (w 0x8b428841bb81ce 0xbcc0a985710732 0x3040be88570397 0x10a4367869d10ae) (w 0x16450487510832 0x5ec07384b30252 0x78e0ef805d08d6 0xf94196832b0325)) (q (w 0x77c073805d07ae 0xcb40c941eb83c6 0x39c0ef805d07ae 0xfa40f5842503c6) (w 0x24b41bb419387ae 0x16434e41e3830a 0x60c34041eb83be 0x1abc33082b9023a))) (q (q (w 0x1b6c4dd82a301ea 0x30430641fd83be 0x7fe35086d30d72 0xae434480770ec1) (w 0x3d40ff84330c3a 0x1a84372870f012e 0x5ec02c81290da6 0x11c43a884090326)) (q (w 0x25e57e81df00ba 0xbac0ffc5910add 0x60c04481650622 0x2d40628681001a) (w 0x10cc30e81fd0572 0x1b6c4dd80f50d5e 0x7f62ba84190a92 0x80e56d832b07d1)))) (q (q (q (w 0x8b615186611061 0x314006892f0d09 0x1b84151822d016a 0x10cc30e82b9030a) (w 0xf5c0f581fd0406 0x5ec07384b308c6 0x11c43a884090326 0x25c57e81df00ba)) (q (w 0x25e0ef81290d9e 0x1c92094c3c706ed 0x26f4252417b82f6 0x110c229837683d7) (w 0x80e2c384a683fb 0x8b6351853d0d35 0x12a412ac38f0cd9 0x1c9c2c3856b030a))) (q (q (w 0x1640c9870b045a 0x1d4420c84090376 0x39c259809702f6 0x1660ef805d08c6) (w 0xcb41958a551029 0x174238846f01ce 0x77c02c83030cb2 0x1661eb83e9012e)) (q (w 0xdda02ec3410805 0x98c1dc4097888a 0x5ee25d81a081cf 0xb9a0c9c52b04e9) (w 0x1a720ddc2a30542 0xe8c370822d901e 0x61441b426d88ea 0xae602c86c5051f)))))))) (q (q (q (q (q (q (q (w 0x8b61eb83a30459 0xb9e16482d50bcd 0x1b0a185c18b106d 0x12bc260439980b2) (w 0xf960e781f68773 0x592211c3d30955 0x14f41878583049e 0xc544a6424f8412)) (q (w 0x12d618a8582861f 0x100a271c1810951 0x93a285c0d713da 0x614357424f861e) (w 0x60c33b430f82fa 0x255c361455182fa 0x2bb434e41cb8396 0x91c022801a8aaf))) (q (q (w 0x1fc18a809302c6 0x1cc401682e9028e 0x3cc006806f034e 0x3040be8a1501da) (w 0x6e36286b90556 0xbcc060817d0395 0xca42ab801b0d6a 0x118c02c83d707d2)) (q (w 0x1d4421484270832 0xb627c84cc8037 0x10c420483d704d9 0xfa2022c7250ea2) (w 0xe8c56d80938706 0x10241eb86c71022 0x11d20e5c5590ea2 0x1b840e58433045a)))) (q (q (q (w 0x6c02287510812 0x24e0498474808b 0x6c3a8840907ae 0x8b650a86c08397) (w 0x5860b0813303d5 0x207406b841908c6 0x164060822d0746 0xe8c40e80d7061e)) (q (w 0x340328760845b 0x9b605a80c5048f 0x1a9435782ab051e 0x16440e80d7045a) (w 0x6c3a881cb0746 0x1da412741cb808a 0x155e362822d8b0e 0x155c155822d0571))) (q (q (w 0xf5c1d1840301ae 0x91a116c05908c6 0x100c06b85570556 0x2d402c84630746) (w 0x6141eb822d018a 0x10d421984750e16 0x1d4420484190396 0xc8a00dc0450036)) (q (w 0x150400d4045859a 0x72e03d81228037 0x15ba00dc01b0d9d 0x3e43c6422d85da) (w 0x1d44213870a81f3 0x196415f84b0848f 0x9e41f480190fee 0x17241eb80e704c6))))) (q (q (q (q (w 0xafe0708b0c8573 0xb24478455795ea 0x12bc3fb826704ee 0x8222adc3e9065a) (w 0x54c0a880810262 0xae4370455d85da 0x11a44fc84250c42 0x6c3a884090852)) (q (w 0xc7e18f85c58a82 0x18ea049c4090125 0x24c12d86410572 0x1d74049c3d70812) (w 0x91c2e2831f04c6 0x682123c01b0ea2 0x165425d82170b9a 0x9ec29580190ac6))) (q (q (w 0x37c06d888904ee 0xb6440e869d00b2 0x6c20484750746 0x1d4421882470926) (w 0x16840e482408573 0xc7418c82d50baa 0xea431b826509ba 0x181413d83a30756)) (q (w 0x2b6c21d811504f2 0xe0c00980190002 0xae410083e9119a 0x1d44204805907ae) (w 0x72612384930036 0x7c403e82570ce1 0x170c096813f042a 0x9ec00c87f70b6a)))) (q (q (q (w 0x36c16b816b144a 0x11d41d1840301be 0x10241eb820107d2 0x10cc00d82470926) (w 0xc3a03ec7510392 0x13c4266413f8926 0x13fc25d86df0dba 0x14bc0c7856309ba)) (q (w 0x9dc13d83290a56 0x11d41d183a907d2 0x91c249840907ae 0x6c16c87510862) (w 0x80610186e48393 0x4fc20c84630392 0x15043a8824700fa 0x1f40c28246827f))) (q (q (w 0x1642a086be80fb 0x1f42a082008393 0x1064231813f086a 0x1fb403ec2470ea2) (w 0x124c3a880930036 0x24e00d807d048e 0x173429984b70341 0x12c42d385950c6a)) (q (w 0x64167813b05c2 0x10d43c0827707d2 0x1f407382630126 0x102402c83d70036) (w 0x6a4521401b8ea2 0xc44186820880fb 0x4ee25789b88127 0xfa200dc01b0e4d)))))) (q (q (q (q (q (w 0x4fe1eb8a9b1616 0x4fc24e839d13f1 0xffc34e817707ce 0x80600d83d70e6a) (w 0x14ca101ca9f0d39 0x8562d384b70f56 0xfa43c080190b56 0x852123c2630e7a)) (q (w 0xfa413c827713fe 0x340e98312842b 0xae64f280bf0166 0x1b3c170c17d155d) (w 0x1cd402c80d70d86 0x13a186c2010036 0x1ad2048c1cf0122 0xc363a88429061a))) (q (q (w 0xc763a884270e49 0x293c27c855b0e29 0x2b841de839d06c2 0xca41ff8341093a) (w 0xae218fc3d707d2 0xa9c03d831f02ce 0xffc01c80d70dc2 0x38c12342b987ae)) (q (w 0x1094213841b0572 0xf5c1ff87350072 0x80400d8751061a 0x1d4421486b50732) (w 0x1b344d887068403 0xae63de868c848f 0x17f2186c1bb0dc1 0x1aba101c01b0406)))) (q (q (q (w 0x1a92170c6c105c2 0x10d418780591322 0x9b406b81ca863f 0x58218fc0d7063e) (w 0xaac35280c1090e 0x164170830f063e 0x10d420c873501ae 0x72a0b0c6cf0ea2)) (q (w 0x20cc37241cb8556 0x121c0c2824e85c3 0xc7e36285870ed2 0x16420c80d70396) (w 0x35c18f82ab04da 0x1c2c39a80590832 0x6c100820302c2 0x121c4aa426d8ea2))) (q (q (w 0x9b436686d30b0e 0x80c0b087510832 0x16aa0b0c2010036 0x1ee44f2426d8032) (w 0x158c25d85aa863f 0xfa429582670032 0xb641eb827704f6 0x67413a43ab8072)) (q (w 0x804385419d85aa 0x11d616b89c28867 0xfa401c8109061e 0x216c1bb44b187ae) (w 0x42451589a8896f 0x216c23d83768ab7 0x156c2c38a1f094e 0xf5c1f3841901ae))))) (q (q (q (q (w 0xffc1d584b10392 0x10cc101801b0e6a 0x7260b083d70402 0x85400c82d51469) (w 0x98c071878104ee 0xeac1f383e90392 0x58439a83ff0072 0x6e00d805907ae)) (q (w 0x5dc24c813f13f1 0x586046809a827f 0x2ba200dc01b0e4d 0x69413f41c99536) (w 0x80e02c85568403 0x1e6210ac1d30c99 0xbc41d5c2eb0126 0x176c30c83488867))) (q (q (w 0x8ec01d84b1838e 0x100c3a2829909b6 0x6c181847107ae 0x8ec25845b580b2) (w 0x160440683a509b6 0xffc01c80590606 0x12c600d873507ae 0x1641eb832d15dd)) (q (w 0xf5c57483e90b87 0x6c2358399048e 0x88c4a183aa848f 0x1c3a1d5c9ef135e) (w 0xe640dd83ab048e 0x1b6a123c01b08d6 0x11ac34b82470406 0x170c58442478036)))) (q (q (q (w 0xf5c574846f0b8b 0x172600d854d1552 0x1a4c2e5c3d707d2 0xe64426800c8bab) (w 0x6ec2ea810301fe 0x92c47f45db8baa 0x213c2e4868d0302 0xf5c123846307d2)) (q (w 0x17262ea81bb0bb6 0x1ac21d5c3ab0d41 0xdba2eac7190f2e 0xfa43a883830b8a) (w 0xf5c00d847108de 0x172437081bb0756 0x13e426545c58732 0x176e36e85c98352))) (q (q (w 0x7241f48329065a 0x2c2a2fac01b07ae 0xdbc56d8aef02d6 0x17e63a883e90706) (w 0x1a6434d89f10275 0xa1c09887728277 0x60412582e902a2 0x72419689b10d62)) (q (w 0x106457485dd0276 0xf5c3a883e9109e 0x91c00d846300b2 0x35c2a289b107fa) (w 0xe6437081bb0b8a 0x4c42fc83aa8263 0x1641eb86e10376 0x11c4237846b0732))))))) (q (q (q (q (q (q (w 0x38434e41318036 0x802098c1310b6a 0x604125809305d2 0x1a340dd82150206) (w 0x4ee34b86930572 0xcb43838b110d05 0x158c27f802c8377 0x6ec0d4807d058e)) (q (w 0x4c08a816702e6 0x4ec2e585f51536 0x15242ac854d109e 0x106423584630aea) (w 0x1d441c1836f0652 0xf5c1f4847108de 0x10cc03e402d8036 0xcb406a8699015a))) (q (q (w 0x43a007c3e3001e 0x2b6c34e816b1542 0xe0c1b7846b005a 0xfa4238846f0ea2) (w 0x132a016c01b07ae 0x172434c40d58352 0x196407285a7065a 0xb418185b50406)) (q (w 0xfa4194838306de 0xe641eb81310ea2 0xb600d847108de 0x213c18782ab106d) (w 0xb41cc801b08d6 0x4ee14786da8263 0xbac0e6809314d1 0x4ec15589af0446)))) (q (q (q (w 0x6c23581310c1a 0xe6401682ab0212 0xc3c57386a88263 0x1f209dc2ab109e) (w 0x6ee389871f05d6 0x3e452181a50125 0x6142ad41c985d6 0xaac0e442018e1e)) (q (w 0x80e03d87608393 0x3407c83110391 0x72615580f50402 0x614100c07b0989) (w 0x4ec0e486db001a 0x4c406080b5018a 0xe64155801b08d6 0x72c1cc4131805a))) (q (q (w 0xb409885b501ae 0x91e18789a88277 0x1943b085c90e0d 0xcb419482ab001a) (w 0xfa41c1836f0b4e 0x4ec05a80c50ea2 0x16d432c80d701ca 0x11c401681310606)) (q (w 0x6c1eb846b08de 0x35c0e5402d8732 0x4c61cc802d0e6a 0x10d40e482030db5) (w 0x1cd406b82ab048e 0x7264a586b48277 0x2d406287510276 0xb41cc81310182))))) (q (q (q (q (w 0x29c15e41318036 0x108452784d50a66 0x235c55483a50ea2 0xf5c1ff80390a9a) (w 0xbaa053c01b0e6a 0x26bc09dc2fb0f32 0x1c4c38f85c30b7e 0x26c41c183d707fe)) (q (w 0x6c39a80d70a8a 0x4540b585d48397 0x19ca143c013065a 0x2bbc2f28a110c36) (w 0x26c41d581cb050e 0xe4481839900b2 0x4c439a83d707fe 0x1d441c1802d014e))) (q (q (w 0x72e370879f0036 0x1c7c0dd893f0f31 0x1f20ddc5450e26 0x1a8434c800f05e6) (w 0x141410d400f865a 0x14cc13788c90caa 0xc6c2a9877f09aa 0x174c56d83050632)) (q (w 0xd0c007811502d6 0xcb400c80170376 0x106448183d70026 0x2a94548400f8706) (w 0x19cc21d8a1105b6 0x166c30d86410b5a 0x169c2cc85e5051a 0xf5c1ff80391206)))) (q (q (q (w 0x72c00785da802f 0x35c1eb83ff0732 0x5c19683290262 0x1cd405387510706) (w 0x1e7c02c801b005a 0x36c34e400f861a 0xb40988735001e 0x16ac571859a801f)) (q (w 0x1fe40f0401787ae 0x782053c5490026 0x29c00b41bb8a92 0x1d4400781bb01b6) (w 0xffc01c81310f3e 0x6c016873507ae 0x3e367802d0962 0xffc09f81770b3d))) (q (q (w 0x146c190401787ae 0x1fec104402d8afa 0xa9c53340a78126 0x4fe46283208263) (w 0x6ee0858aa71446 0x9ec25d82170a11 0x196c00782d90ac6 0x11c42a68aa90c3a)) (q (w 0x72e3cf801b08de 0x9ec10b801902f5 0xcc20bdc2d90ac6 0x14ac13280190376) (w 0x3c16b875d04f6 0xe0c2f886070c3a 0x2b6c00d846f08e2 0x11c4237846b0706)))))) (q (q (w 0x6ee0e5879f0036 0x173c0bd41cb8ea2 0xe941f4854d062e 0xf9c1eb83ff11ae) (w 0x3c00d805907ae 0x11d412340598396 0x35c15381090926 0x1cd41eb83ff0072)) (w 0x5ee3cf81cb001e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8412530502476195242009),(7,544992735355641908),(11,3579091736499086106647),(13,567520080482197589),(17,66800826099900788803485832),(20,108312298430598),(22,110621398517228526578942012),(34,68723637968928),(36,122060220457095),(44,563016480854827093),(46,109407246106646),(62,1031427681043259561),(67,828761847977156741),(72,7305698876042572267655),(73,12819292332),(74,7674552683927042113669),(75,1013431426019328157),(80,7674638256169058181253),(82,69826370846779),(83,67102135280663800793243798),(87,68916630855267512113897604),(88,118208037290131),(106,1044961020786155689),(115,391858251249393671),(124,7010591510957722378375),(130,14899929223),(133,6778429485),(148,123709689569484),(152,123707340431513),(157,626454788412605287701530460223),(159,572024227046588463),(160,8154420226473410658320),(165,1139534415078654100),(176,7674633752568625463432),(189,557128332270357107173598355541),(200,29140078370845),(201,67623992074276),(206,55528894382125),(209,1819488887966720044),(214,1139538264442970285),(216,76473302878739515617616004),(221,4464580492432002179157),(223,4464575992130506661895),(226,17531416839961858464342022),(228,702631367368433749),(229,544992735892529237),(241,1153045214296375449),(242,4021840617514677665836),(245,1013431976714780832),(248,2213848004917117108228),(254,139103322218702),(255,9372085536504652988604),(256,828755250907390087),(257,1013411082570768534),(259,103915929854108),(266,855785096552456327),(271,77380587575318783771377861),(272,9298280535363058737288),(273,101167217877140),(274,564567155771003225575670390932),(275,1135034664815788228),(276,84023517582450822507331602),(278,1153060607593136285),(284,30239925592079),(286,120960574922900),(293,8191183131675536392342),(294,122060220211335),(295,9445881505701604622486),(298,9445872506752445677777),(301,12839492374438441771036),(302,27203819665191653647720494),(310,30226281806191365070143494),(325,98531217826241567279726598),(348,6678405983748827086872),(351,450407797197561881),(352,441397847553171511),(354,104466222637213),(361,68725651234845),(368,76167972019532010070442038),(371,222105442885678),(372,103915996954781),(373,139100905971886),(374,139100905914525),(375,68725651431484),(380,1135011021691650204),(389,8301863588420004290708),(391,88520954478620),(393,1148519072331514006),(398,138544975372373),(399,55616823422432118175875206),(414,1044961021926867077),(436,17282053177007426723718187985863229444),(439,224306412503116),(446,53332622811168),(453,14295900365),(456,1153060606586691772),(459,7010591510958125006983),(460,756671264831758421),(467,38387453479846891496267846),(470,118210855846020),(471,15369732309),(476,468430992873914404),(496,14351972260597132320786),(498,70124486727690471777304711),(518,6376087637),(519,32946549363266367393218604),(520,69827377455136),(529,1153045214564450449),(549,139102919516317),(557,117111746961556),(570,2545889388896698163206),(571,222105241526313),(581,140202498285725),(589,1004356049392238624),(600,4464580491881843695671),(602,1153061708313116847),(603,9445872500154704707744),(610,828750302635163783),(620,2089062),(625,9445746397716005126301),(645,8560172038750451982418),(649,138554371571901),(653,1648378493358686257),(660,4685909891720273322016),(680,88520953921552),(683,391859900516728857),(686,76472675441732034132869265),(687,1032294),(714,213856219611140),(715,436900846605959197),(716,216055242866692),(718,1139527815861141661),(720,213858904293420),(721,222652312633348),(722,3318039),(723,224851335888900),(724,468429892288651341),(725,3689731665791421562884),(727,3252489),(728,3318025),(729,3557138473),(731,69822209974304),(733,3173083187703512612868),(734,9371635122109512581172),(736,3186971),(739,3318043),(743,3252517),(745,2576173057811192995662985037332508),(748,3252519),(750,3350823),(751,216057927548972),(752,14646976032994075500562),(753,217707194990636),(755,222105241501740),(756,224854020571180),(761,1319609671501783044),(763,4648863265240792809516),(765,38386863166017186210103340),(766,2089014),(769,1013411083510292628),(773,3252549),(775,3318085),(779,3252551),(780,3318087),(782,222657145061452),(783,15052948535398095282194),(784,217709342736460),(786,224307217989731),(788,4095636594411230838790),(791,3318097),(792,122060219670551),(799,3318109),(801,68727664812061),(804,3318111),(805,486445941139087401),(806,855785096552431751),(807,30829748465705265861550086),(808,138548934582325),(809,6789122479188201341073),(811,2213848004917117394950),(812,47832917008403),(815,247720521641435143),(819,1148541615004664012),(820,140202833862860),(821,1153060608734363821),(822,1153060608130384076),(823,1031425481885687956),(824,29140279623709),(851,4095636590559383044100),(869,689132662241525788),(872,9150274193224595308596),(919,463924093772251215),(921,69827377741886),(922,51682885672982),(923,68726255427661),(924,69825297276990),(925,10268852361),(926,4026982453),(927,69825297104947),(928,2576009637333004807194080471728132),(929,47832447057945),(930,572017629976780822),(931,69825297047574),(932,123710025089228),(933,15101321420),(934,51682885394454),(935,34088551882774),(936,6174728277),(937,84122774159492),(938,10268893316),(939,123709488226454),(940,14295400581),(941,14295670917),(942,3557179421),(943,5570469917),(944,1013411081497002120),(945,495453140528439366),(946,120960574726297),(947,192970331111500),(949,140754199969961),(950,572017632124526614),(951,140754468700221),(952,15101239501),(954,1807965588250882678806),(955,69827176415287),(956,1148557008301686972),(957,32989040255012),(958,139102516387988),(959,69826371084375),(960,3691421732),(961,84122639433780),(962,3320765255823988736044),(963,959370087072440467),(964,117110136283270),(965,9445872394039147577356),(967,1012666387416795292665098059782),(968,121510330744989),(969,127557107761288),(970,1153060607123431581),(971,1139511872942481556),(972,7010591510958125162646),(973,1031427680908943508),(974,1153060607592603709),(975,5839167556),(976,1013428127349784711),(977,123709488152726),(978,69825498669118),(979,5704810547),(982,572008835561537558),(983,100615582834820),(984,117108257235078),(985,84122707067025),(986,69827377725500),(987,69822679760934),(988,86321931657350),(989,6789163015433608175749),(990,99516339626118),(991,127558718496932),(992,201766424133708),(993,4095636601008770613294),(994,743151116342337574),(996,2140029502323630850052),(997,14631403599),(998,3689754181594427990020),(999,572010484829143110),(1000,1139538264443166916),(1001,69822679744544),(1002,3837386668333064380454),(1003,34088551882790),(1004,3837386693623106936873),(1005,8707908163804714410066),(1006,846777897163399315),(1007,3837377660034230853670),(1008,1139511872942481541),(1009,51682885673030),(1010,69827377856604),(1011,69822679785510),(1012,53332018872349),(1013,572010485164728345),(1014,8389058613),(1015,8389042226),(1016,8389361717),(1017,136901614182452),(1018,69827377725493),(1019,218254266122244),(1022,77682670947288317778632774),(1023,201764276387884),(1024,563017029805252677),(1025,68725986992181),(1026,1824027674583752780),(1027,563000536661000252),(1028,141303955308668),(1029,53332018757661),(1030,572008833883758630),(1031,391858252256043033),(1035,572024229395554366),(1036,141304224751742),(1037,6509764630),(1038,47834460635158),(1039,4686022489958167199788),(1040,120960910532814),(1041,47833453846550),(1042,68727664902197),(1043,68725651243059),(1044,68725651243061),(1045,12214837301),(1046,86321730322579),(1047,117108525678739),(1049,824242854582960260),(1050,4095636594410358423596),(1051,828755250907390100),(1052,32988100558865),(1053,136901614051380),(1054,69827377741879),(1055,572025878663061559),(1056,1013430876867526816),(1057,47832447033369),(1058,68723033899040),(1059,68722698199065),(1060,68727664713757),(1061,563017029335293981),(1063,68725315903517),(1064,68725181661213),(1065,1783495277937418316),(1066,38387490413869084560539692),(1067,85770363125788),(1068,1153045214430601376),(1069,1153060607928934560),(1070,828750302903738501),(1071,828750302635278469),(1072,117111143178393),(1073,125352446599209),(1074,8191210148874247389329),(1075,1031424932129742981),(1076,495453140528439334),(1077,9664077865),(1078,544992186539229222),(1079,1071978770998018193),(1080,8117526753722108256404),(1081,139103322153108),(1082,69827377872958),(1083,1135007172124975158),(1085,126451958227045),(1086,1153060608130384085),(1087,1148557008503054549),(1088,69825297080375),(1089,103366442524805),(1090,3136320334185749331972),(1091,563003284902903825),(1092,46733808074805),(1093,31131979875570177766735876),(1094,1787959290313760772),(1095,495452590638030889),(1096,68725987065885),(1097,118209647976595),(1098,30238717452307),(1100,34088551653395),(1101,572010485097168925),(1103,1153060605445120093),(1104,391851654649405465),(1106,37478951172067865758367772),(1107,118207634522244),(1108,68725651120160),(1109,120960574726301),(1110,119860794851473),(1111,3837386691973973729321),(1112,936862535100989575),(1113,139102516584605),(1114,16980287693),(1115,122609976590540),(1116,14967038156),(1117,69822679752751),(1118,247725470047715335),(1119,8560316187477793636484),(1120,118211393142934),(1121,8389361723),(1122,69827176046639),(1123,69825296998447),(1124,19042574141505591390339090),(1125,405368501919383568),(1128,1004372540053184550),(1129,119861197504711),(1130,3837377657284981891077),(1131,69827377872990),(1132,37480722140567033904218156),(1133,1761334),(1134,4685941425713019543593),(1135,22542136057861),(1137,2029367050631890780169),(1138,468430992672219143),(1140,1824002384541089808),(1141,108312969494662),(1142,468430992873758767),(1143,486445941273698340),(1145,572025878461669447),(1146,3837386691975785865248),(1147,1459212464192790532),(1148,486445941273698372),(1149,184724061036560),(1150,468429892825489444),(1152,69825297104955),(1153,8523595835),(1155,468430992873545735),(1156,959367887847800989),(1157,572024229395554336),(1158,3837386693622704234528),(1159,549493036985049138),(1160,1468220762757849127),(1162,8560081976655523119113),(1163,56628540227631),(1164,2089231806845254059076751080964100),(1165,468430992672694351),(1166,32988368994321),(1167,130300517253180),(1169,4021840609816753848364),(1170,515044718053547161499015979150),(1171,53332622876701),(1172,846777897163399321),(1173,1153045214564835488),(1174,140752589545632),(1175,101165338599559),(1176,84122774061188),(1177,14429511775),(1178,121502545199136),(1179,828750302635262087),(1180,3689691126247949647876),(1184,100615448576132),(1185,12282159236),(1186,563003285842878496),(1187,14765695109),(1188,53328260309014),(1189,572010484829167645),(1191,120960574529669),(1192,1013431976714698897),(1193,1013431976714305681),(1196,1013431976714690720),(1197,15369674900),(1198,1139540462392541341),(1199,720660063086346373),(1200,1121499673456222356),(1201,14295867540),(1202,14462468055461750177808),(1203,563003283896442905),(1204,53330475032593),(1205,69827176546359),(1206,1153045214564941981),(1207,69822679785494),(1208,1153045214430625999),(1209,3691421725),(1210,139102516387993),(1211,14430101639),(1212,34088081924113),(1213,34088887230489),(1214,15101255815),(1215,1013431976714674336),(1216,1031448024155627655),(1217,125908847075476),(1218,1031445275242569881),(1219,1153045214430625945),(1220,1946361878),(1221,1139534415481462938),(1222,69823015346224),(1223,572004985123282969),(1225,8412544059459062907028),(1226,53330475188253),(1227,7933032305682778628231),(1228,34088417493021),(1229,125908376821907),(1230,828750302635278471),(1231,828762947488784519),(1233,959367887847719065),(1234,1013411081497002132),(1235,1013430876397371487),(1236,828755250907390102),(1237,1013411081497002119),(1239,846777347407683732),(1240,1031424932129874068),(1241,423386197419933718),(1242,1031427681110368425),(1244,727940178971584252433408524294),(1246,15101280465),(1248,1153060607593275566),(1249,2545920927288229289990),(1250,240188478356786131135161884676),(1251,572010484828921878),(1252,1819487238497837088),(1253,121504558719036),(1254,959367887847760005),(1255,9187307307807158861977),(1256,68723637747741),(1257,68723637723161),(1258,828762948495523990),(1259,172880225806060309890126654625872573833239),(1260,22542136057873),(1261,1139534415078531225),(1262,572025879535558743),(1264,1044961021658767556),(1265,633901773084911518938060529812),(1267,1153061707440685216),(1268,761196308224721044),(1269,105181121517887267174752284),(1270,127556503273543),(1272,544992186538844167),(1273,544994935452770340),(1274,8560316187477793742984),(1275,55529028624425),(1277,4464575992129231691817),(1279,55528894382085),(1280,55528894382121),(1281,47833453633555),(1282,33539064520742),(1283,47832447000584),(1285,846776247090651289),(1286,423386199231766547),(1287,255042852133805447216663412740),(1289,563017029335531597),(1292,7932928713543084351635),(1293,110016824845891428028088388),(1294,110016824845891427021455428),(1296,32988368936977),(1297,38386900045993434027507756),(1298,4027015221),(1299,123709689569425),(1300,1153060607593382061),(1302,191870819483724),(1303,307037240588872628475169177628),(1305,1475820599486753849348),(1306,30224768984008543076139012),(1307,16711139382),(1309,572010485164728352),(1310,4058752127205888016406),(1311,92918531563654),(1312,29017651170518961356374044),(1315,562996686692458525),(1316,120960574496901),(1317,959367338091946117),(1318,391847256133115929),(1319,3763541157889266212870),(1320,828750302635253896),(1321,463904850171043881),(1323,3837386668332997222408),(1324,7859141725702904152197),(1325,7859141737248850182297),(1326,1071984270166507591),(1327,391843405828792327),(1328,423386199232012307),(1329,28715308994614063085436932),(1330,1013411083510292616),(1333,4685941425714160394281),(1334,468429893160902701),(1335,224854221955118),(1336,29319882602901320837275694),(1337,70124486754712069675884677),(1339,53330475089945),(1340,161082346160172),(1341,68726725238869),(1342,574473094822445782560559775880),(1343,69827377856572),(1344,2576175538225075449395465706487852),(1345,11073454133),(1346,34088820334630),(1347,572024229798355023),(1348,2109625644049131898388847865774084),(1351,117110270566547),(1354,8523726907),(1356,14942047364883322912774),(1357,1842020078028251140),(1358,13221158997),(1359,423386199433338905),(1361,30829748429675369062522886),(1363,222109872152620),(1365,68727664844845),(1366,91813382119446),(1368,554003234286264358),(1369,240189082819664412155060797484),(1370,14647106637931078631428),(1371,2287666511357753499685),(1372,468430991934283783),(1373,468430992672546863),(1374,7859141721854412128389),(1375,53332018634781),(1376,47831507476487),(1378,1819524072674402333),(1382,1499262),(1383,1892406),(1384,6789217066326187810964),(1388,79791723712386121001410564),(1389,37480242601799905253621788),(1391,68725584339004),(1394,76472970819332340091953300),(1404,9408979013657022922905),(1405,123157584068704),(1406,1032246),(1411,3689691126247949672454),(1413,37935298846725),(1414,450407797197316118),(1415,4685936904520669257750),(1420,12281954406),(1421,14905541200598582689821),(1423,55528894308381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752783,get4 s2752783 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752783 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45400c831904f5 0x275c06d8b070b56 0x78601c838307ae 0x124c1c185d30d3a) (w 0x11d40f0873e8437 0x86c123c0390eba 0xf5c1ff800f0036 0x1e7c02c81cb0e6a)) (q (w 0x21542c0417b82f6 0xb544e1421b954e 0x86e1c1861d0436 0xbec0be80f9063d) (w 0xa9c20d86af0ba6 0xe41a1821a84df 0x75424e87088437 0xbec13b829f0632))) (q (q (w 0xe942bd85810a56 0x9bc10d8a4f073a 0x4241c1890308ea 0xffc01c80d7054e) (w 0x3c00d83d70e6a 0x5ec3cf80590396 0x1a5c0f085d283ab 0xc644e141e18706)) (q (w 0xe741d2849d0b02 0x106c00b821b149e 0xe0c481824703c2 0x1cd41eb83ff0072) (w 0x5ec0ea800f00b2 0x1b8400d81cb0f3e 0x682007c3990ea2 0x5e13c82770426)))) (q (q (q (w 0xf9c00781bb0961 0x304185400f87ae 0x1662c4876a8037 0x2b6a0bdc18b0241) (w 0x153442441bb8706 0x75600787228397 0x7520f0c4271475 0x2d4006421b8a76)) (q (w 0x12141bb4247818a 0x15ac1c784a884df 0xa1e2c384870cda 0x26d2146c46b0e69) (w 0x7dc0fd824305d6 0x6a403d84f9051f 0x1bc032800c857b 0xc360608ad08617))) (q (q (w 0x77218bc33f06cd 0xa0c12189f5009a 0x1ec27d89cf03ee 0xec418b431f8a6e) (w 0x163a18bc8bf06e2 0x12c0928535030a 0x69c45f831706ae 0x14dc2a58221063e)) (q (w 0xfec1f184fb00f6 0x261a110c1d50436 0xc5e336856b071e 0x1c2a147c1a9051d) (w 0xd042c585590ffa 0x152c18f81a7117e 0x88427d807b051e 0x8860ea821b07c6))))) (q (q (q (q (w 0x43c0888ad9101d 0x86c370431f81c2 0x53420b81ea867f 0x51613f8283028a) (w 0xcb431085af063d 0x5140c784c10656 0x604231847108de 0x1c940e5883d0d6a)) (q (w 0x162c0ef84af07ae 0x1a41f241458ed6 0x1640a28726829b 0x1a7438d833f0e2a) (w 0x1660ea82210a6e 0x1cca0a2c2210d39 0xa34385431f860a 0x5dc3a1439981c2))) (q (q (w 0xcfc02c870b0757 0xcd42894059828a 0x9fc0a2c4cb0992 0x1640ea81a909f6) (w 0x10ce2c5876a87cb 0x5bc34b846b0b2d 0x1a8c33a866f0572 0x2e44c486ae8573)) (q (w 0x1b6c00680e10cde 0x3405c86a88877 0x3405c86ba88eb 0x11d623a80e1051a) (w 0x11d43a1894b0dcd 0xae421d866f02ee 0x1a403980790866 0x1641f2828f0a6a)))) (q (q (q (w 0x8840ea821b09f6 0x111422a837680b3 0x16602c86ce80f3 0x3c02c82ad0e45) (w 0x115c4b640598d9e 0xa3e01a8a4e8443 0x24c209fc305027d 0x3215cc17b126e)) (q (w 0x1eec15c80b30402 0x124c425830f0d6a 0x1534393420180b2 0x1cf437042018402) (w 0x5ec059830a8573 0xd5a185c18b024a 0xd5e1b183670762 0x1b921f2c51509c9))) (q (q (w 0x29443a9443b8e7a 0x12c600c888888eb 0x75429d882b00b1 0x14ec4b786e48a0b) (w 0x156e396805901ae 0x14ec18586510875 0x1b92185c0590562 0xc2c350853b131e)) (q (w 0x1624282872d0ab6 0xf0a185c05903aa 0xc2c2c943c382f2 0x156e21387f48877) (w 0x10ec29a830b0b1d 0x10ee0be89a88617 0x1b922c9c46b1011 0x90c0ee459b8e86)))))) (q (q (q (q (q (w 0x90e1db835e83bb 0x1a740ea82b10401 0xede158876a8403 0x25a2cfc1d50616) (w 0x24b425584a7079a 0x214434684870302 0x8042cf830b07ae 0x8061db86a0812f)) (q (w 0x25e0ea830b012e 0x5cc23184230d11 0x384087873502ce 0x25c282853b0dca) (w 0x20a204bc1d50616 0xc2c1004423884e 0x166a100c50503aa 0x1c3c10081770436))) (q (q (w 0x283a04bc0970a0a 0xd041f24201868a 0xc2e21288548437 0x9e42d5801907d1) (w 0x4ac2e085cc87cb 0xb5416481a10836 0xf9c00180e30156 0x98c1f2827704f2)) (q (w 0x682282c3d70fd2 0x6ec1f3459b94f2 0x168c55341bb87d2 0xf9c19689c48b3f) (w 0xc922d6c3d707d2 0x24b43a445af84ae 0xbf40d145b58442 0x2224136827a8347)))) (q (q (q (w 0x16fe008827a84db 0x25c2e0c58b0e15 0x164c0ea45c383aa 0x164e2e180970ab2) (w 0x1ec42e84751351 0x1aec351817d0562 0x14ec37044758fd2 0x17262c987348b8b)) (q (w 0x172406b843b0d69 0x75415885c31296 0x16141eb84750d3a 0x10ee2e181d5012e) (w 0x10ec2c98a9f067d 0x10ec1db81d48877 0x263c2e243b78d3a 0x75402c83b70b0b))) (q (q (w 0x2a7c23182208b27 0x1c444b986bb0b87 0xedc29a85c98756 0x25c02c8593067e) (w 0x1d0202cc43b03aa 0xc0c5294097832a 0xcfe0ba89d883ab 0x192a0c8c1910cad)) (q (w 0xfa21dbc27b0f3a 0x394200443b8972 0x131c0d884ca8b27 0xcec0d784ca8363) (w 0x172e43186c28677 0x174e1f3889f0c95 0x24e22d5c2670b55 0x1e7a2eac79f1616))))) (q (q (q (q (w 0x3c2edc7810972 0xcd619a87d08bcb 0x8222f8c19704f5 0x13ac47742c5858a) (w 0x17e616385f08beb 0x9e22ffc3030645 0xb241b4860184ce 0x65c260832d05aa)) (q (w 0x174a1b4c4eb095e 0x1f7a2e9c4eb07ae 0x36c44585a308ee 0x43c16a82c901be) (w 0x130419681770be2 0x181627584af032e 0xf5c3e7803906d1 0x1cd4302819704f6))) (q (q (w 0x5ac357436988d6 0x86e0da821a8c0b 0x15fc2bd82ff10a9 0x182620c87508c0f) (w 0x1c542fc85d30e35 0x1fa435a45d38a6e 0x12b2306c70b0bf3 0x216c3a444ad8302)) (q (w 0x6041108613925a 0xf1e1e389708443 0x12722e9c5d30d85 0xda438d4621877e) (w 0xb9a1b4c5370e2a 0xda438546238b46 0x1c2a1b4c58b1032 0xda42e946278392)))) (q (q (q (w 0x14d439343698d86 0x143c04982c48ba7 0x20b400642c58ae2 0xb1c304856e8c5b) (w 0x9d2304c53b0572 0x38c1f24633812e 0x1b84131828d0b26 0x11ac25983d70a76)) (q (w 0x174c304858b0e16 0x154089436986d2 0x7f430984a68b27 0xda436741fd925a) (w 0x1826132878486d3 0x15aa309c2c305ed 0xa9c07c425584aa 0x18d627587d881f3))) (q (q (w 0x6a31bc2ab14e5 0x6344a9401b8556 0x18e610888d8831b 0x295a31dc2ab14b5) (w 0xaac15e463d89da 0x19160e087d4857b 0x1f7208bc1170a15 0x33c140450b85e6)) (q (w 0x87c2a5464b85e6 0x113c2b583f10726 0xd4583421f8b16 0x19861728a468cb7) (w 0x24a2162c2ed0589 0x6f414c42ed85e6 0xa3418187090cdf 0x210c359467381c2))))))) (q (q (q (q (q (q (w 0x19cc2c585c30cde 0x1b8429b80e10606 0xabe157854a8b87 0x25820ddc46f0375) (w 0x19be179869d0182 0x114c0f146738c4e 0x1a7433983170886 0x78c2c5862683c7)) (q (w 0xabc34e41e38cde 0x14ec2e181e309ea 0x19ca0f1c3690ba6 0x14ec2e181e30b16) (w 0x78e36183690ba6 0x1c42157c5c90da9 0x1a7418bc3ab0a6a 0xda651b81e30562))) (q (q (w 0xabe2c58535055d 0xda415785350d45 0xabe51b81e30562 0x10cc18b84750e21) (w 0xf5c51b82af0a6a 0x59c3a142af83c6 0x263c366858b03fa 0x14120fec0e1051a)) (q (w 0x3940ef80590bb6 0xac434e4059851a 0xc5e2e0854a851b 0x7f427d8059051a) (w 0x1b3c0f182af0b8a 0xab4219839880b3 0x1a7417681c883fb 0x174c0fe8317055a)))) (q (q (q (w 0x13ec02c82ad0b8a 0x24b425b405983c6 0x16439141c9830a 0x13941da852480b3) (w 0x75c027809106ca 0x2194053404f86aa 0x25641bb40918126 0x123c28f886e814f)) (q (w 0x78e1798a0a83af 0x1a320fec4831255 0x892146c17102ee 0xf2c254422585e6) (w 0x75e1a681d6855b 0x1b0a157c2eb0501 0x151438d42ed89da 0x16021a6c2ed062f))) (q (q (w 0x11ac3e7880d0436 0x1641a6800e8437 0xda629e8726869b 0x16400782ed0abd) (w 0x6340ac87b28733 0x115c0a88153010a 0x2160c280c105e6 0x724221847d094d)) (q (w 0x15a43ed4151830a 0x21ac4bc41538832 0x1d2c0c641598d0a 0x5440a986c302b2) (w 0x86a042c0850d6a 0xbb426c41518606 0xf920a9c059001e 0xc0c13180e70cb2))))) (q (q (q (q (w 0x54c393834d0dc2 0x172c25983d70d9e 0x320a9c059001e 0x544567415986aa) (w 0xbb438d84e707ae 0x54602c8399001e 0xc0c15f80850d39 0x544385834d0dc2)) (q (w 0x54c0d6833b0732 0xf5c2e584b3066a 0x21602c800f09ce 0x16b20a8c4d107fd) (w 0x1f3c24e865b073a 0x126406d8425022a 0xf5c0bb879f021e 0x1d0c2fe415388d6))) (q (q (w 0x6b643d8714831b 0x72602c800f0a8a 0x77c0e485570dc1 0x141215fc69d010a) (w 0xcd61eb85e501ce 0xf941b180e300b9 0x1e7c2f280e70652 0x98c00784e707ae)) (q (w 0xafc042807b0d9e 0x17602c81c90dc2 0x1741eb81e30bf1 0x80a0e4c085057e) (w 0xca44f641e381ae 0x3c273879f103a 0xaac0e4870b03c6 0x16415f807b00ba)))) (q (q (q (w 0x8bc162405d810a 0xc000826d05ce 0x1c6c39787cd0c3a 0x1e7c1c184190c1a) (w 0x12cc1eb83e70836 0x1c2c2a286cf00ba 0x1b8419a870a8393 0x77c02c81c90d9e)) (q (w 0x11c40dd41c9810a 0x1c9c0b583190e7e 0x15041f285d504da 0x156458680df01b6) (w 0xe0c249805d0966 0x6ee3cf83d707ce 0x2140dd81310d39 0x68a0ddc6cf0392))) (q (q (w 0xe0c32c83310c1e 0xf9c1f2801905aa 0x39c3cf87810e7a 0x1b3c37083d704c6) (w 0x39e0dd805d0966 0xfa20ddc07b0d39 0x139c1eb80d50652 0x3c073805d010a)) (q (w 0xb2431c405d80b2 0x39e0cb83b6810b 0x7c20e4c0db021d 0x78e085827b033e) (w 0x1efc0d880270295 0xdda013c4f1066e 0x1df2101c44708b2 0x19ac2b542bf8176)))))) (q (q (q (q (q (w 0xd364a3800c866b 0x254a1ccc2530b6d 0x26a1dac6850302 0x53c0998157144e) (w 0x6560ca85a282af 0x596242808f02c9 0x8221dbc4f10f7d 0x11ac49a4209848a)) (q (w 0x4541288914848b 0xcf21e5ca83064e 0x115c35541ab8356 0xb9c0f1433d889e) (w 0xc1418c81e287cb 0xb2c16d85e68837 0x11d600984c08867 0x1d1428a8a5d1141))) (q (q (w 0x120e0708aad01c2 0x43c247c3190e79 0x12de0708263052a 0x12de25b853d0da9) (w 0x12dc18184f30905 0xadc55144b7959e 0x1cf411b8a5f0426 0x1e045268297140e)) (q (w 0x238c109c0e104c6 0xade07082630f02 0x13061e989a70e8d 0x14f4366833d0daa) (w 0x43c0b3881b1312 0x16c33c805d01c2 0x12dc50382b70d7a 0xc9a15bcacf099e)))) (q (q (q (w 0xcf616a827b041a 0x86a15bc2b70d39 0x101210dc46b0e72 0x12de07282970076) (w 0x1a9a282c1770645 0x44c202876d00aa 0x149606f85928a3f 0x11da2afc0e1138d)) (q (w 0x164e193832305fe 0x11bc2d6c3dd0801 0x170e1ef8a608b83 0x1f5a2aec17f0ab9) (w 0x1e122e4c309036e 0x22404d45d5885a 0x13e279804e8bb7 0x1ad42f2c9730dc1))) (q (q (w 0x46c027800c8bf3 0xacc15b80b7018e 0xadc0c289e8809f 0x13e2a282b3009e) (w 0x2dc06389ab0019 0x13e15b804f134a 0x46e05b80c70ea5 0x13e02782b710e6)) (q (w 0x1c2a306c0e51179 0x1bc4027c537009e 0x11744f1462780ba 0x111c1f846398186) (w 0x98c0de82968cd7 0x19be0708948852f 0xa5a339c74d04ed 0x23dc24d429781c2))))) (q (q (q (q (w 0x1e3c28a86110b06 0x66425e8ab9111e 0x12bc27481bd13e6 0x126e16b86a88333) (w 0x268a33ac3151381 0xa8c057814b0056 0x262435a40af8192 0x148c2c1414b81c2)) (q (w 0x34a103c2070c26 0x6740e240d3815a 0x2722309c5310a47 0x94c19246798866) (w 0x2c6a33cc6790602 0x32353c89b0c3a 0x10cc193406180c2 0xc9c55d84328d7b))) (q (q (w 0x1874465825f12d2 0xdfc25e46bf82e2 0x13bc25786bf06f6 0x8ec1d286288d7f) (w 0x1cfc14987cf09b6 0xc0c07287390b02 0x2882072c46b138e 0x232c3c2862985b6)) (q (w 0x12741be889b0a52 0x2a62360c46b1206 0x11dc35e46c58392 0x6fc06f851e8d7b) (w 0x1af436280050002 0xff408740059206 0xc1c31943fd8ec6 0x147e131860d0b86)))) (q (q (q (w 0x9d43068901012d 0x25e13185c30a3e 0x1b3a28fc5210b05 0xbaa319c7150be2) (w 0x18cc39383770a3e 0x126417d84630d86 0x1ad228fc2c70646 0x111c22c851f02e2)) (q (w 0x147e43e841908ba 0x1a9c35ec7950d69 0xdf429486c30c66 0x1b162358903093a) (w 0x5dc34789750d49 0x1b3a352c6c502e2 0x1c5435a85f10f2a 0x147c36281710d4a))) (q (q (w 0x66426c451f858e 0xe04096878a8333 0xb2c21987850b8e 0xc94191865904a6) (w 0x2b34370819905f6 0x1ad4105839b08ca 0x14441bb8499093e 0xe5420c845d088e)) (q (w 0x1c9c2b6856f09fe 0x4b6361805d0e2a 0x5c434e86390d69 0x4b6096816702ee) (w 0x39c35386bd0d9d 0x106429485cb0e2a 0x1b0c24c849d06fa 0x666096846b1206)))))))) (q (q (q (q (q (q (q (w 0x35c07a89c70d51 0xef403b8023023e 0x80c24b868d011e 0x15bc20c845d0282) (w 0x59c0bb817102f2 0x147c096846b0332 0x60c492412d8ab2 0x12dc0ca82748333)) (q (w 0x17f40d185c304c6 0x65619382590646 0x4b40ca89850d9d 0x1c6a0cac6c3058e) (w 0x24d40ca420b85da 0x35c0c1824e832b 0x6f41938a3d10d6 0x14f428a871b05da))) (q (q (w 0x1b0c19a86750b06 0xbac29084b4849f 0x11641bb85f90d9e 0x1b84127845d088e) (w 0xb1c0ca8463159a 0x150415c41958e4e 0x5c435a87950d9e 0x26cc3ba8326849f)) (q (w 0x1a7436185fd01c2 0xb1c393824f032a 0xadc14b871a8573 0x28f214bc69d0d9e) (w 0x1c6c28a82ed037a 0xbac18a853d0b06 0x2b3437080e1052e 0x65434e82b908c6)))) (q (q (q (w 0x1b0c1638727049e 0x2a9c29488e8832b 0x97c191849d06fa 0xb1c235832704b2) (w 0x18404d424f8d86 0x51c24883b3012a 0x24c417815d0266 0x25c37080f50122)) (q (w 0xbd411686cf011a 0x1ad4342845d0f2a 0x5dc0b881790d3a 0x15d4235824f02ce) (w 0xb1c1fd86c3032a 0x21ac047819880c3 0x1e0c4ad408d84a2 0x5c402e808d0ce2))) (q (q (w 0x1a72046c3bd0d6a 0x2b34370808d0cde 0x106428786c3093e 0x15b4286844706ee) (w 0x15bc22e86b502e2 0x126420c856e811b 0x4b4030808d08d6 0x2364ba86b480c3)) (q (w 0x5dc0b880918d3a 0x29da030c70b00c2 0x25e0b88327158a 0x43a096ca2d0879) (w 0x33c11241479536 0x125c0ba88ca832b 0x12720bac12d0932 0x11740ca41998a52))))) (q (q (q (q (w 0x8963b286ce832b 0x126420c86c3163e 0x17f2127c08d02e2 0x10b414bc61d0cf2) (w 0xa2a15cc171093e 0x14b43d9860d01ae 0x1a1425e86bf0a5e 0x18741e0837f06f6)) (q (w 0x1e0c2fe86790c32 0xae42778b1f02e2 0x1842a4805d0b22 0x119423486c30926) (w 0xdba127c08d049e 0x23dc50e4147828e 0x101454d86110cba 0x237c0a3839d07fe))) (q (q (w 0x107c1be84ef0d3a 0x1742ac8499093a 0x237c0a3428b82e2 0x11a40b8869d028f) (w 0x136215cc28b08ca 0xae4216849f0d7e 0x1644145846908ca 0x124c030854902e2)) (q (w 0x125a145c24f0d86 0x130a15cc4990786 0xbd624f837f06f6 0xf7420080e10bf9) (w 0x1742ac869d02ea 0x15242c8828b049e 0xada0bac49300c2 0x1a1438d817f032a)))) (q (q (q (w 0xe741d083bf0ec6 0x1ad434e8177093a 0xdf40bb869c862b 0x1b0c277831502ea) (w 0x51a0bac28b049e 0x1b0c127869d02ee 0x51e0ba846508d2 0x63c0cb859d0d9d)) (q (w 0x5d447e82f482eb 0x51c35a869d02ee 0x1b0c277824f0516 0x5d62358198828f) (w 0x6c20a3c1470e29 0x66619b89851492 0x22b20d8c0c307f1 0xa5c361424f879e))) (q (q (w 0x119420f84988517 0x126420c83ae852f 0xcf4129865685eb 0x1b3c01782d70ce2) (w 0x266c5248985001a 0x23c01183f4862b 0xf0434280770306 0x127c1bb83bd0516)) (q (w 0x1b0c18a841908b2 0x11a419b866b052e 0x15242c8814705ea 0xa2e046849300c2) (w 0x15242c8818d0d39 0x124c030828b0926 0xa2e45a8376831b 0x51a17ac0c31305)))))) (q (q (q (q (q (w 0x8c4ad4315875e 0x50404783c900ee 0x51c2ac83150406 0x6340bc817102ce) (w 0xc5622e89828283 0x1a4c0ec81030625 0x8bc32b831914a6 0x294a0ecc5b3005e)) (q (w 0xb14349873d0632 0x1a4415a869b03b2 0x33c05d800d056e 0x11742c88315019a) (w 0x15240a0868f0d1a 0x5dc0a3849300c2 0x1cf20a0c18d02e2 0xb5c046413d827a))) (q (q (w 0x106411241478e7a 0x48a0a3c1470932 0xa9c52480c30f5e 0x42437081bb0d6a) (w 0x78a0c6c4990832 0x19cc119871b120e 0xb5c33885450646 0x63438a86e1044a)) (q (w 0x50424c8419028e 0x6360b8808c828f 0x16442b94147828e 0xcdc27c836683b3) (w 0xef40ddc1090376 0xb160a0849d056b 0x125a189c171028e 0x22b215ac419056a)))) (q (q (q (w 0xcdc0dd83cf0cd6 0xad40bc82f50cee 0x51c0a08313058a 0x20dc08d8124828f) (w 0x2ad208dc16700f6 0x8342f440e381c6 0x9d41b7830105fa 0x19c416b842d0646)) (q (w 0x1194234808d04c6 0x259215ac49f028e 0x83412e85df0782 0xc8c13a830105fa) (w 0x234131867105ae 0x11a40a081df056a 0x9d60c6814708ca 0x3b407989cd0019))) (q (q (w 0x1b3c3c182ab0246 0x9d40a0805d00f6 0x3e215ac5fd04eb 0xb5c006832305f6) (w 0x1aec06380b70b7a 0x3d44ba811b0246 0xad4373807b054e 0x1740a3846b04ea)) (q (w 0x46e34e80f98282 0xcdc1b041478756 0xa84325427589f2 0xb160a386e0856b) (w 0x45446580570401 0x28fa100c343052e 0x23d451742f580d2 0xc4e29683dd0ebe))))) (q (q (q (q (w 0xc5608a819f08e9 0x184432e88f71435 0xc6625783150b4e 0x1c5441782f504e9) (w 0xef41a082010d6a 0x37c06d831901ae 0x12741be8141021e 0xffc2ac805d0236)) (q (w 0xdf402e85590626 0x25a100c499093a 0xa5c360861d118e 0x23ea04bc17506fa) (w 0x23243158a6d1442 0x1b3a13ac5330bc2 0x3e415b871b0402 0x8060a385fc81f3))) (q (q (w 0x3e607c846b0e4e 0xc1426a82750db9 0x1e943bf879b07fe 0x33c17983dd0816) (w 0x240c04b86a9145e 0x12740a386e702ea 0x43c06d849906fa 0x50407c82710402)) (q (w 0x25e08d855900ba 0xa84163813b0a09 0x124c2a481ff0277 0x43c20c80d7012e) (w 0x46c0a082010932 0x63c142409781f2 0x7fe2b884ff13e6 0x69400680930429)))) (q (q (q (w 0x9d64d7827f017a 0xa8452589430276 0x25c23582010dce 0x3e408d81470282) (w 0x35c09d856e812f 0x10642a08591021e 0x46c24985490932 0x3e60a080f9058a)) (q (w 0xb1407c846b1631 0x25e08d8177012e 0x266c19b815906c5 0x17e207cc1ab00f6) (w 0x46e34e86cf12ea 0xf743bf84d10f9d 0x46c1d586e08277 0x13941aa89308237))) (q (q (w 0x74431b81f90492 0xaac03d82af0246 0x1d0c34e41478192 0x139c0a081ad028e) (w 0xeac34e4147812e 0x1b840a38141057a 0xec4145411b8236 0x1ec0dd866b06c6)) (q (w 0x139c0d6869d066e 0x1a740c6811a828f 0x28d208dc11b02ee 0xcf413d826701be) (w 0x56616b8277021e 0x5640c6c5bf0229 0x1dbc1e5415985ae 0x164411681cd02ee))))))) (q (q (q (q (q (q (w 0x117424985490a82 0x77c43d81590d6a 0xcdc06a86cf02ee 0x6b4273811b028e) (w 0x46a04bc141012e 0xada04bc0970a8a 0x3561db80f90352 0xbfc23b81c90b45)) (q (w 0x3e60b58323064e 0x1e0a08dc0970e15 0x17438a869d01ce 0x46c22782ed10e6) (w 0x6c435a41418d86 0x1b3c31a8b1f0652 0x1c9c53586e1015e 0x113c17687150d3a))) (q (q (w 0x51e4de8366815f 0x7bc19480510cd6 0x2ba0acc1970c6a 0x46c36181410b0e) (w 0xd9c020835c815f 0x3441e68333001a 0x39c367866d017a 0x39e439844f0e2a)) (q (w 0x94c31983850109 0x65c4fd81590bea 0x13f4361855904e2 0x1c54176811b0a92) (w 0xb1c07c86b4810b 0x6fc22781ff15ca 0x15e41fe41418e2a 0x5ac1cc8005064a)))) (q (q (q (w 0x23540a080cf0d6a 0x120a0c2ed0e2a 0x129435a846302d6 0x94c1e98187032a) (w 0x214367814110d6 0x161c22787150e4e 0x152427e80af01ce 0x1608d82ed0d86)) (q (w 0x12042c3c706ed 0x1c6c08d844f075e 0x25d44b986ba800b 0x27a406185f8815f) (w 0x614057896f01ae 0x61431d40af8512 0x1443f80af0d9e 0xdc410340af8236))) (q (q (w 0xa1c243866d0302 0x113c2c38779066a 0x2be057869c81cf 0x2bc34e81310dc1) (w 0x2282057c11b000a 0x3841818131961e 0xd1429585228283 0xbfc43487630af6)) (q (w 0x27c43094159860a 0x65626d840507fe 0x1d8c1a2810b0389 0xc1417f857910d2) (w 0x27c406d87c88357 0x1cfc3d68519033a 0x26620d8c5811206 0x27fc0d841bb82d6))))) (q (q (q (q (w 0x6742cf41b18e7e 0x676200874d07be 0x67406d85a307c9 0x5640ca84e1068a) (w 0xc1417f84af0282 0x65620d831482b3 0x10120cec48f0e85 0x28320dfc0df068a)) (q (w 0x33c0ff41c987be 0x2ba0e8c45d05e6 0x7440a5419d833a 0x2bc0ce81f98d9e) (w 0x7fe0198110833b 0x37c1a2820190da 0x6760ce8afc840f 0x1c9a116c2c703c5))) (q (q (w 0x92608d827101ce 0xb1c191816b10ad 0x113c3bc80e703a2 0xc8c163827481cf) (w 0xad435d81d182d6 0x1b9c36a82a11496 0x67412481f901ce 0x1c5405780050236)) (q (w 0x5640df819481cf 0x56625781410356 0x168c1ef80db0155 0xb240cf82730256) (w 0xf940f184bf0b8e 0x12bc116895d09fe 0x2ae10381bb0d6a 0x23b419281730769)))) (q (q (q (w 0x46c22786b50156 0x6c423784630376 0x21ca055c1df02b2 0x292c10a800d017a) (w 0x1b8438586cf0542 0x4ae0a0809705f6 0x292c15a81d10d69 0x4ac37086cf0542)) (q (w 0x1438a81410156 0x1605781ad01ce 0x1408d844f075d 0xc0c24140058e36) (w 0x25c57c804e8157 0x46c00282b7089e 0x25e1828320809f 0x2be08d89db009d))) (q (q (w 0x19dc260853d0d75 0x1d0c4c4816702e6 0x2b3c00240e781c2 0x1a7443980cf01ce) (w 0x2bc027844f000a 0x15a4030404f8236 0x131c15b80270332 0x1427880d5066e)) (q (w 0xd541ae4027809e 0x19ac05e800d137a 0x6bc08d844f10e2 0x131c06a850f004e) (w 0x13c1db833709e2 0x16842f54005800a 0x5e433b402784c2 0x1ac498404f82e2)))))) (q (q (q (q (q (w 0x24bc3d881270242 0x1c455e40618306 0x2be00881e880d7 0xffa06ac4ff1049) (w 0x39e48d839f0a5a 0xd6c12a833b0019 0xebc12a411b92fa 0x46c17b412b8886)) (q (w 0x4dc203856f1452 0xdcc4c58155026a 0x110c25184a70302 0x50609586f28237) (w 0x50402e811b0e01 0x1bfa08dc4430946 0x4ac37841418a72 0x128c08d814100b2))) (q (q (w 0x1437840598886 0x32095c05d0237 0xd641ad84cb035e 0x95437f897d080e) (w 0x4d425180590256 0x60409b82f702aa 0x15bc2b5822b094e 0x262c37f41358886)) (q (w 0x16602c812b026a 0x4d6298826704d9 0x15f209bc1690229 0x112424541559562) (w 0x24dc038893082b3 0xdba0b4c1270242 0x4c4424195883a 0x4541f683e70062)))) (q (q (q (w 0xd42704199821e 0x44e4f881130066 0x1b5a0cec2571195 0x13320d5c6d900ba) (w 0x9dc0c7852b01aa 0x1baa06ac2d904f6 0x11ca0d7c05d000a 0xc0c3a241b18ece)) (q (w 0x74622a897e8377 0x78e09089e90565 0x21620fcc3db07cd 0xc1c0524207889a) (w 0x137c48884dc842b 0x8b622084a68457 0x92621a82ef10a1 0x22aa12ac17313b1))) (q (q (w 0xf4c420425788a2 0x9ce07b87a284db 0x9d620c878907ed 0x89a143c58700b1) (w 0xfd2145c35d13c2 0x2aec48640c7818e 0x16244f342af895e 0xaf603185da856b)) (q (w 0xdda162c1791071 0x84419342ed8eae 0x11444c142198432 0xb7c0b7832685df) (w 0x31e19c80c685e7 0x1cb217ac44907e5 0xb6416b86bb12ea 0xc1e22884a485ef))))) (q (q (q (q (w 0xfca189c0bd07e5 0xdd4230431588a2 0xecc1ea431986e2 0xcd605f895e8667) (w 0x2520bdc0b302f5 0x25603883c90486 0x90e45a83af0cd9 0xcee2c084950649)) (q (w 0x105a1a2c08902bd 0x1412014c3f10052 0x22404e43598606 0xd6e1818968813b) (w 0x822073c39d01cd 0x1e02104c2c3043a 0xaf210ec1150022 0x4c19742c3879e))) (q (q (w 0x168432a8506865f 0x10fc1b5843886bb 0x1bcc02e870086c3 0xea420487c286d7) (w 0xc842bf857d046a 0x1ed42a68825070e 0x97c179437185b2 0x159c119840e85e7)) (q (w 0x22a446183270646 0xb41c387c086eb 0x10242a687b50ac6 0x1ccc1d4854d0aca) (w 0x22ec3ff402d90ea 0x8442b143818a36 0xa62190c2dd0642 0x11ec143439581c2)))) (q (q (q (w 0x5960c38164850f 0x972136c18704d9 0x13a4089419d833a 0x44432d881c8227) (w 0x1e7c1eb83e70706 0xc1d187cc84bb 0x97640e825d0e6a 0x3c2738a9d01a9)) (q (w 0x1b84055836881ab 0x3c10584e70a8a 0xd0423187e28157 0x89c145818b03a2) (w 0x1e7c42883290d6a 0x17439284e707ae 0x3c055869d0b96 0x27a454e81168157))) (q (q (w 0x3c27383d7106e 0x35439241178156 0xd8c1aa86cf035a 0x2fc3cf800d0652) (w 0x139c00d81170166 0x2ac03d805d001e 0x1ad442787248037 0x6e0c2801b00ba)) (q (w 0x97206ac05d0e49 0xe0c25c813501be 0x2b7c13d82770f3e 0x3c34e82d90fe2) (w 0x2b3a08bc01b01aa 0x44209ac1ad01c2 0xf9c1c18421051e 0x133c06a83d70f3e))))))))) (q (q (q (q (q (q (q (q (w 0x207439a83a3035a 0x3c00d869d026a 0x4d42598b0c826b 0xba40a687bc8417) (w 0x6a403e82a11362 0x139c35a86cf0dc2 0x3c427820b01c2 0x4d408b80ab01aa)) (q (w 0x2ac00d869c8157 0x111423e84e28037 0x45e0a888d68157 0x159209ac20505f1) (w 0x1bb20a6c54f0812 0x81637d815180ba 0xb0a105c20d097d 0x1437742278106))) (q (q (w 0x151c36f425d80ba 0xa3e20681b08517 0x97438e858b0b69 0x16409442c38dfa) (w 0x162c1c582c30942 0x174377825d0e3a 0x115c2c584ad0dfa 0x16637e825d0e3a)) (q (w 0x112c05341298902 0x29e02c84570302 0x29c23f847906ed 0x6040e8405980b2) (w 0x23ca02cc0590252 0xe7c46b40a78746 0x11f411641298742 0xb0e07b8124845b)))) (q (q (q (w 0x105a17cc451129d 0xeba099c133088a 0x21743aa43558882 0xe2e29a858e86d3) (w 0x26721cdc4410ec9 0x22542d1439d81f6 0xe860b588df0cf2 0x4541d9c05704c1)) (q (w 0x168c1dbc5eb076b 0x1f4c45d84330b42 0xb2c16d80dd01b2 0xef60bb83591036) (w 0xef21e0c21d0c45 0xe8640d80dd0742 0x71c2ee86650a35 0x281454a8817038f))) (q (q (w 0xe021dec8a50576 0x153443a82cd102e 0x83c1de820f0606 0x22ec40d80dd0782) (w 0xd6418188990fa6 0x23e21acc3a102ee 0xb74193438189d2 0x30c09343a184b2)) (q (w 0x140c5368a7e877b 0xc7e235831e8783 0x26521e1c8230529 0x142453d43c78606) (w 0x29fa1e5c65d06de 0xdd424f43cd8432 0x125c1bf856086eb 0x17a41e543cf8856))))) (q (q (q (q (w 0x237431882988797 0xf9618181bd09da 0xfe62438181060d 0x20021fec3a309b9) (w 0x36448c44058706 0x48403a82b28813 0x140a84075823e 0x102e0bb832682a3)) (q (w 0x268a206cab70ef5 0x19c262440f8546 0x3360668758882f 0x4ca20dc97d0019) (w 0x2ec058413388fa 0x2c4066800c8163 0x191412040b1820a 0xc2411c85190382))) (q (q (w 0x10b610e888c819b 0x14640e088bb0481 0x8f20e0c3090472 0x3211cc0c9089a) (w 0x8f60438a19073a 0x4c1bd80dd14c5 0x127c08a83db07b2 0x1fa44058597021e)) (q (w 0x209a0b6c16d0852 0x9063f782e5085e 0xeea21cc12b0e49 0x1bda1ddc34b08fe) (w 0xa7a21ec7050036 0x1bba01ec03f007a 0x9ea21fc6fd0036 0xb8c53f8217842e)))) (q (q (q (w 0x112600e800c888b 0x1bf2096c37d0259 0x6bc37c425d84ba 0x5460a886fa835f) (w 0x27cc1dc8385065d 0xe162158a80865f 0x164a1dcc2c91449 0x1bc222ac39905ce)) (q (w 0x209222cc7251006 0xb742f444758a56 0x11d623a827685bb 0x11ee355805d0d59) (w 0x17c2030c0610d09 0x1c367447d85b2 0x120e44886a8800f 0xc72245c7ed0e49))) (q (q (w 0x11942d6431d80ba 0x11617e804488cb 0x230217ec2d90819 0xc0c17e440d81ee) (w 0xd6e1ad867c85fb 0x206a0d8c3a90361 0x150c37f40d981b2 0xc0c52686fe891f)) (q (w 0xad40fe80788923 0x113c12141fd8b12 0xcdc1aa81468487 0xad619c8356828f) (w 0xd5e22383730cd9 0x1b3a1b9c0c308b5 0x220c367427584ea 0x10361a5840c88b7)))))) (q (q (q (q (q (w 0x3224ac8a7080d 0xd540f54105820a 0xd2e1a58996892f 0x1b3a1e6c3cd154d) (w 0x33c367425784ae 0x30606086ce819f 0x8cc19e860904ed 0x1262250c323064e)) (q (w 0x5ac19e44ad883a 0x20941068192896b 0x64e16a8219064e 0x1b3a0d2c1a50d9d) (w 0xa0c367421984fe 0xa0614086ce84ff 0x1b3a141c2a50d9d 0xa1436740c98192))) (q (q (w 0x32e06586ce850b 0x1b3a05cc0b90d9d 0x2f436740b5816a 0x31606286ce817b) (w 0x1b3a13ec27d0d9d 0xaac36740d181a2 0x69e0d386ce854b 0x1b3a150c2a10d9d)) (q (w 0x6a436742a38546 0xaae13882b28353 0x1b3a159c2f10d9d 0x1f8436742f18f2e) (w 0xba617486ce896f 0x1b3a25cc8610d9d 0xbac36742238446 0x12f644986ce85d7)))) (q (q (q (w 0x1b3a25fc9090d9d 0x21c36744c18f12 0x130e3de86ce810f 0x1b3a262c9930d9d) (w 0x286436744c78eb6 0x135643386ce89a3 0x1b3a03ec07d0d9d 0x192c367430d861a)) (q (w 0x138e28586ce89b3 0xada272c2710c4d 0x9c406942b784e2 0x13c645986ce81a7) (w 0x1b3a0f1c27103c5 0x1e1c36743138626 0xe6e1cd86ce8a0b 0x1b3a207c40f0d9d))) (q (q (w 0x91c367423d847a 0x1d61388074848f 0x1b3a11cc2390d9d 0x1e9c4ff42719156) (w 0x14c413c432d865a 0x4e009801107d2 0x141e37985370ddd 0x15342be81b10e65)) (q (w 0x12c6258827a8363 0x141e283805d0df9 0x7f2284c5350e45 0x1b404d450b8302) (w 0xb7616682dc8a1b 0xdda287c37d0bf5 0x251c06987570052 0x1d5c1bb84790ee2))))) (q (q (q (q (w 0x1dc40058313015a 0x2c4be834c8017 0x3407d87a08017 0xa63b88a49016e) (w 0x2c05d894f0835 0x1cf2005c3f30052 0x4043ab40298ca2 0x2c226844106ee)) (q (w 0xd7c1268448815b 0x6ec39340bb87de 0xeec28a853f0dc2 0xfd419c800d0086) (w 0x11fc06b85470176 0xddc4de88d30eae 0x2b4005844d0882 0xa4c29788ae8017))) (q (q (w 0x2b6108820a8087 0x47a021c1bd0085 0x1e1205dc06701f6 0xc0c0aa40d39216) (w 0x8ec11f87d68203 0x82e061895a8377 0x1c8a11fc38d08c1 0x90435a424d89ea)) (q (w 0x107c2ea42418e16 0x90612087248627 0xc641a6c0050dfd 0x90218cc38d07aa) (w 0xc641af834f0406 0x26f445883768483 0xebc19b8355089a 0x31c4cd800d00ce)))) (q (q (q (w 0xd3e1e488b08633 0x8e1af80470045 0x104c20a80f30689 0x80c0c18023047e) (w 0x8e0338241069e 0xd7c1018413047d 0x3ec1a9834b080e 0x57a011c02300ce)) (q (w 0x8c25c40f38232 0x266c006831912b6 0xcdc10583af018e 0x1054079892e8047) (w 0x11c1ea83770826 0xc644ad83b10096 0xe34063899b001a 0x9341b14047875e))) (q (q (w 0x340118067008e 0x11e19b80c71336 0x8c023824d06cd 0xcdc4cd800d00ce) (w 0x113c0d74023818e 0x12e48f84cc808f 0x1faa063c4c112b5 0xf3419140f3870a)) (q (w 0x84420880d281f7 0x4fc193842b083a 0xb643da882502ee 0x119c25640d38a9a) (w 0xee01d81c48233 0x8aa0c1c20d0ef5 0x15f42ef85270c2a 0x8c455840a5814a))))))) (q (q (q (q (q (q (w 0xdc3a741c5918a 0xdec0cc40378fae 0x20fc06a419987da 0x12f405d800c8417) (w 0x3dc0be83350182 0x114c22182ec841b 0x8fe4de88408423 0xab2120c84f01a9)) (q (w 0xdc551424d890a 0x237c2d18454855b 0x1c940bb884485db 0xe9a18cc69d0e16) (w 0x4a6094851708e2 0x1b0a00ec01d07e9 0xc0c1b8407d80fa 0x1bdc02e8704868b))) (q (q (w 0xd3e40186f68697 0x1b6c36b801b0db1 0x3ac001805e86ab 0xb7446285b680bf) (w 0x46430e836f01f6 0x3ee2a68179110e 0xf2a0fdc1fb0d85 0xe3c1af43639426)) (q (w 0x6a4361435f8726 0xd9e05a827e8353 0x1b0a1b8c4ed001d 0x8c36e406580ca) (w 0xe36061831486f7 0x17a20fbc1f70d85 0xc8c19382ff04b2 0x20d21c7c39914de)))) (q (q (q (w 0x14ac39f896b0752 0x12d411981f08727 0x43c19380310646 0x1ad21d3c2d7022a) (w 0xeee34e83b182d6 0x1a5a1e4c1770e15 0x19f2146c28d0c0a 0xf2e33f86870036)) (q (w 0xf361518167133d 0xa8c1e682470c05 0xf41118092848f 0x47400f827e879b) (w 0x3d41518167018a 0xf361e6862c818b 0xf5615180c1023a 0x5bc34082a30ca5))) (q (q (w 0x3d406283d50d5e 0x321f7c24702ce 0x1a041f780b5125e 0x59c1ea86af02de) (w 0x31407a82470546 0x91e151839c82df 0x1b2c123831d0d59 0x59c05a800d0182)) (q (w 0x13a123c171018a 0x91c0b3811d00ee 0xf3415180f502de 0x59c0b78247023a) (w 0x13e06280f50546 0xc444758103072d 0x12fc54783f704fe 0x582062c451019e))))) (q (q (q (q (w 0x19f4513807f003e 0x1a7400d8173001a 0x3fc081804f02ce 0x940ab83ca80ff) (w 0x1a540068173003e 0x59c08180ff00fe 0x7a200fc549009e 0x6d427687330636)) (q (w 0x92c14f86c308c6 0x7a012c1670f32 0x63c04980251396 0x88c39282c705d2) (w 0x4cc178828104fe 0x31421e8545087e 0x176a00fc5470a82 0x5741bb814307a2))) (q (q (w 0x4cc14e803f02ca 0xf4c15e40258112 0x9414f80930102 0x3434e81730796) (w 0x7c06580b91286 0x13c0b38547018a 0x6c37f401f8a92 0x7c1e4869c804b)) (q (w 0x13c34e401f809e 0x1fe29d8722807f 0x7e02783bb003e 0x9b2027c3b1007d) (w 0x9b434240818422 0xa0c391812b0dfe 0x115c01f8173003e 0xa6c0af4089809e)))) (q (q (q (w 0x1b400640b982c6 0x4bc0a4809b057a 0x1214047824d0172 0x1434006406d87a6) (w 0x130c0a7812f02b6 0xddc2548083044e 0xf4c055806d00f2 0xa0c2c6804f02ce)) (q (w 0x1a142a08089003e 0x5dc385803f02e6 0x140d5401f807e 0x4642fd403f8db2) (w 0x974283404f9216 0x1e607f882c80db 0x712044c1e101a9 0xb6423a408f846a))) (q (q (w 0x2ae2a6813e8137 0x44a05cc3430251 0xac436140c5895e 0x1b0a07fc54b0197) (w 0x13dc3614103834a 0x46627d86c28227 0x1b0a094c4f90d85 0x1ec361412f89e6)) (q (w 0x1be03786c280f7 0x1b0a034c0690d85 0xa9c361413f834e 0x52615086c28287) (w 0x1b0a0a7c1cd0d85 0x1cc3614157839e 0x56e0e986c280e7 0x1b0a0aec2a50d85)))))) (q (q (q (q (q (w 0x7cc361415f8fe6 0x58e0fa86c282c3 0x6ca0b2c1df03b5 0x77c27e416f83be) (w 0x69e0ef82aa834b 0x195a0d9c52505d9 0x9a0e2c2d90a4a 0x8ec1c94027918a)) (q (w 0x73614a829904d2 0x127c1cf814d06e9 0x25ac55581cc829b 0x9e20e6c54d0606) (w 0x16aa008c1110022 0xe0c19841cf8a62 0x3d403541d387d2 0x27c40ff406b8286))) (q (q (w 0xb5c0c683a683b7 0x7e42d1418d82d6 0x173400181a083bf 0xb542d285a101d2) (w 0x9dc13c82e70592 0x98c14982950386 0x68600482b481d3 0x4920e1c8e50219)) (q (w 0x1b20f0ca511066 0x7ce1fd82b7000a 0x4420fac0650019 0x253a01ac0350072) (w 0x3dc0f140398f22 0x29640f042118a92 0x76010801c83c3 0x48409280650f71)))) (q (q (q (w 0x7ec0ee81f68043 0x89e00c878083bb 0x1002123c2d11449 0x2a12125c4030746) (w 0x93612c84770346 0x9e6182851910e9 0x18f202dc05b026d 0x8b4137413784be)) (q (w 0x129c22089bc845b 0x1bc006426f8956 0x40c10c406580ca 0x1b62081c1490566) (w 0x1022141c6d7001e 0x22c1bb4293867a 0x20e04e809f0106 0x109400c85f3002d))) (q (q (w 0x43a045c3e707d2 0x5f40f1409d885a 0x91c491809a813f 0x1bfc40180d4852b) (w 0x14fc012853f0e16 0xd1c4dc429b8de2 0x922062c4af018a 0x14fc37f424985be)) (q (w 0xca41f6429d801e 0x1ad2150c4ff099a 0x55c0ee42a58492 0x1ec0ae830d03ee) (w 0xa9e02e86fe82af 0x55c34e85570dfd 0x6b40d484e70dc2 0xca402541578a82))))) (q (q (q (q (w 0x1ad421a82df100e 0x6a4153872502ae 0xa74273829b035a 0xa5a025c6f10a7e) (w 0x1340ee415782e2 0x2742f1404d83ee 0x22e21d808a813b 0x1bfa14bc53d0095)) (q (w 0x3b4032429b81aa 0x1cc00640ed824e 0xf6c299406980d2 0xc74385407384d6) (w 0x49e29f86ff0036 0xa4407180af03d9 0x38e09386f0815f 0x2bea093c33107d1))) (q (q (w 0x3642d141ed89da 0x71612981c481b3 0x119430e84690c41 0xc040d185e3015e) (w 0xb144b48887059a 0x2be0bc83a104be 0x98c48b82931035 0x10bc0a641a382ee)) (q (w 0x68a0a6c2df1122 0x5dc10e873d0592 0x5360b8814c8347 0x1aba135c0c912c5) (w 0xb6416b870f12ea 0x104407d80268523 0xc240dd85808527 0xfb411385988377)))) (q (q (q (w 0x98c01b82290b72 0x5f416141f983f2 0xa7647280ea8453 0x1c8a11ac2351069) (w 0x30c35842a78a72 0x75437042ab8d32 0x16438442b18a8e 0xace00586f080b3)) (q (w 0x112c0f542b58e16 0x26f20f5c4810302 0xaf624084a50266 0x4ce3ab813306ed) (w 0x1920f5c45703d5 0x74409942c3816e 0xee448c41338902 0x32168c2631132))) (q (q (w 0xb5c1e342f192ee 0x5644de83f88603 0xc3602b85a28613 0x168c2f18aa70b5d) (w 0x14e02980570fee 0x252188c45d0ab9 0xc6e1bb87550672 0x61430182c303c1)) (q (w 0x3bc03243298286 0xcc603d8a6480cb 0xd0e35080230e31 0x90a07fc11901fd) (w 0x14ec2f241198b16 0x1262121c6b50e46 0xeac2e2412d825a 0x1c8c15386ff0e16)))))))) (q (q (q (q (q (q (q (w 0x1c9437880910707 0x1bfc06a82430272 0x162c1104091854e 0x90c39180910e4a) (w 0x17c41c580fe8123 0x1a7416c80230e2a 0x2442ac87230706 0x1a744c7872681ff)) (q (w 0x14ec1c685350dc2 0x1c8c15380ff0dfe 0x116438540ff8486 0x3fe07f80910ab2) (w 0x8606583690041 0x1c8c15385850dfd 0x1c9c28582428197 0x32e07f87230196))) (q (q (w 0x1c9a010c0210d39 0x62c01041fd83fa 0x1ebc0bd40218d3a 0xaa44cf885d001a) (w 0xbf4370417b8316 0x32c010869d02f6 0x3fc39182430122 0x32c34e818b03fa)) (q (w 0x86391824301fe 0x1c7a048c0ab0cad 0x1435640cb84ba 0x150c14540ff8d72) (w 0x28942cd827a82f7 0x137401d84de83fb 0x1c8429f86fc8077 0x1b6429f86e68443)))) (q (q (q (w 0x1cb429f87028487 0xb8c2818a7e84bb 0xaa606986da8517 0xda637c853f0e21) (w 0x23e047830514ed 0xe0e13189170811 0x11d201fc03f0dc9 0x263210bc2e3042e)) (q (w 0x1aca0c1c2d50306 0x9da02cc71f00b2 0x452132c265059e 0x17c167c10f0062) (w 0x1f9a02fc10f022a 0x272156c303055a 0x2b3c38d409d8772 0x1621acc35905c7))) (q (q (w 0xd660c68359091e 0xe2e37f853f0e4d 0x2a4045435986b2 0x4c2dd82670c02) (w 0x5dc08781150062 0xd640f987248117 0x49c4f541f38042 0x15dc24e837d0932)) (q (w 0x189453b85330aa6 0x18040548a0103ce 0x45401882ed04ce 0xe3c46f818d021e) (w 0x5dc22a863f0c1e 0x115c136412783e6 0x79e35a870b0d0a 0x49c0c682ed84aa))))) (q (q (q (q (w 0x1c9429f872703e6 0x32c15b86fe824f 0x6ca093c021024e 0x6ce23581770392) (w 0x1aa2093c1270e49 0xb241c141f38a8e 0xc0c4b781830646 0x12bc47a80c4856f)) (q (w 0x3ac02b8267002e 0x18642e785d900be 0x179c2f185b10b4a 0xcf40878115059e) (w 0x15e0bb80210772 0x17e0d183fb011e 0x11741d785470db9 0x63402f84e903e6))) (q (q (w 0x31609381a30042 0x1bc202fc05f024d 0xfec062805f0116 0x90a02fc1270346) (w 0x68c02f80c58a8e 0xada02fc12707f6 0x820f9c177043a 0x4ac02b42b7869a)) (q (w 0x15e01081f3011e 0x4b2045c08b0dd1 0x35423581750276 0xadc0c680570116) (w 0x17c09381f302ee 0x22e071834a80af 0x8402f8057056e 0x15c158812680af)))) (q (q (q (w 0x17c0d986fe80bf 0x68c062405780ae 0xd34045405f87f6 0x49c02b802100be) (w 0x17e0e7801680af 0x183c0ef80a903a5 0x17c2e685d10b2a 0xd40ed886c80bf)) (q (w 0xc140aa408f8042 0x2a627685190372 0x1694029829d0219 0x14bc1338aa7004e) (w 0x99433883230a56 0x5ac4b984b50eba 0x243c3bb402785ae 0xf141c4836f0aa6))) (q (q (w 0x1f9c131851709ae 0x160429383fc80a7 0x296181896b014a 0xd7402981730439) (w 0x27fc00a8361014a 0x168c317863f044e 0xdc1dc82e714de 0x1e0439e80cd1132)) (q (w 0xfec13183030306 0x26e428b8346802b 0x4429780538076 0x1694001800101d6) (w 0x177c2eb85e70c32 0x7fc27040038772 0x168c008c03511ca 0xc00b852f04ce)))))) (q (q (q (q (q (w 0xee42f385a10b9a 0x16ec51981108007 0x14bc133819b0022 0xb540b9827704f6) (w 0x14a001c003067a 0x177c2eb85e70c32 0x9c00a80028023 0x60415e401787f6)) (q (w 0x241c01a820080a7 0xfec1dc810b0022 0x5400b84af0042 0x49c02b83fb004e) (w 0x11cc30b8646802b 0x154c26e83a30456 0xc142be85810a4e 0x11cc39c40178a32))) (q (q (w 0x145c32483e907b2 0xb4405285e70032 0x5c18181830f02 0x42c00840198772) (w 0xc257808f006b 0x5c00a83b90032 0x56093805707f6 0xd2062c129028d)) (q (w 0x1bec01ac4af0772 0x1a4006802f018a 0x1ba435682bf05f2 0x840d78491004e) (w 0xb3c06d830c804f 0x9a034c10f022a 0x5a013c0210236 0x9e01080270236)))) (q (q (q (w 0x5c001808f0069 0x6bc013801b0032 0x49c02b8021002a 0x5602b82b48007) (w 0x454009803100bd 0x5cc0f34013821e 0x15c00a818d0026 0x49c010800309d2)) (q (w 0xc09586fe8007 0x1540e140038042 0x5ac3ae81910a5e 0x5601084ed05ae) (w 0xbb200bc44b047d 0x5601080a9002a 0x8400a811b0dfd 0xc00a81af004a))) (q (q (w 0xe010812700ae 0x14fc388800b0ded 0x128c3b88668802b 0x1c141438587137a) (w 0x22c0d78005008e 0x5a00ac021002a 0x147200bc45702ce 0x77c31f866504b6)) (q (w 0x2742f385e90076 0x12bc196808f055e 0x5c009833d09d2 0xa5c1a587110d76) (w 0x841dc818d07c6 0x9b43454013802a 0x1aec12a871108ae 0x63400980e30696))))) (q (q (q (q (w 0x15c001801507c6 0xe3928021024e 0x163413782070459 0x18c04140138302) (w 0xa00ac0a1001a 0x14fc356401781a6 0x123c11040198d76 0x38c37b4025802e)) (q (w 0xc612385f6804f 0x102c0c982330426 0x9416c817712ce 0xc200bc003002e) (w 0x64c0d1823301a6 0xb640bb89670816 0x65200bc0170006 0x39c24e40258856))) (q (q (w 0x140447c403188d2 0x2c36b4035880a 0x37c1a4403b8db2 0x11bc1ee85c107fe) (w 0x186c320843706da 0x6c1dc82170bd2 0x1ed453f83870156 0x1c2c0c6802105b2)) (q (w 0x1561848726808f 0x6c013818d0d6a 0x17e38580578042 0x11e0018017008e) (w 0x1e1423781bf03e1 0x85c13d8923033e 0xe1c05c82790772 0x17c16c87b514fe)))) (q (q (q (w 0x11e0018017008e 0x4e00580130d59 0x9ec25d80ab03f9 0x12c410b809b1112) (w 0x4c378405f85b2 0x842ba85590a92 0xc023818d00be 0x1fb42a386da8027)) (q (w 0xc00b80130df2 0x2c37f4013808e 0x4c00b836900bf 0x198437b4063808e) (w 0xc010806301c6 0xc2438240638026 0x106402940838016 0x20c07187050fe2))) (q (q (w 0x4c1b480630032 0xc0108017008e 0x2ac0cb82948027 0x1fc4218821704f6) (w 0xc00986f105b2 0x151c37c401780be 0xc3f682a901a6 0xb640484017802e)) (q (w 0x14e18a86b0808f 0x5c5608217008d 0xe2c00bc0130006 0x5e00b8057008f) (w 0xc640bb82590389 0x4c00185590e16 0x52001c017008e 0xc34e4013849e))))))) (q (q (q (q (q (w 0x12344bb84948007 0x111c101833911a6 0x208200ac3f307ea 0x2c424684890f22) (w 0x11e0c180a4802f 0x35400783d7022d 0x17e45a801480af 0x1b7c3f6897300b1)) (q (w 0x16637f848f0a8e 0xc38583290dc1 0x164385801b0de2 0x139439240638042) (w 0x18c2ba8059068a 0x84002848a80c7 0x8400d80270107 0x18c57e80590e16))) (q (q (w 0xc061802880c7 0x48416181248053 0x18c38d408b8006 0x19fc061831080c7) (w 0x1c0c001802101fe 0x8c419281790a86 0x9dc16482ad045e 0x18c18081830f6e)) (q (w 0x2b3c1818263099e 0x23e56784cf068a 0xe2c002848b159d 0x86c04780918042) (w 0x2b3c09780910606 0xd3a047c4cf00c6 0x1c9a048c02101c6 0xd14010809b81c6)))) (q (q (q (w 0x94411d833a813b 0x63c1dc8163055a 0x6d4374878103f2 0xc0c0c187b70436) (w 0x4bc04e87250696 0x18c001810900f6 0x98c04780e3099e 0x1b5a04ec5430042)) (q (w 0x23c04e85450ab6 0x1b9a031c4cf00c6 0x23c04e80e30a8a 0x18c39240a18042) (w 0x15140d540638142 0x5ec047809d00c6 0xe2a031c4cf013a 0x19404540838106))) (q (q (w 0x1c2a032c00303c2 0x20c370408b8652 0xdd421584a08107 0xefc2a8408f85b2) (w 0x25140478469093a 0x50c0328167029a 0x20c032c08b0006 0x1439240838006)) (q (w 0x20c047c0210117 0x4f452040838716 0xc8c1c3847108de 0xb6453f87b50e66) (w 0xe143da409d8606 0xdec16c89030516 0x11ac4ee848b0dbe 0x8400280630006))))) (q (q (q (q (w 0x2841f1809c8143 0x1439286e10106 0x23c00180650042 0x24438540658dfe) (w 0x12c37b843d01aa 0x12e010806300ca 0x1b5a041c3450dbd 0x11ac04180570916)) (q (w 0x1564010806500c6 0x6c37840578096 0x19402b870b011f 0x35437840578042) (w 0x15e03280570123 0x181a04ec31d0ddd 0x1ed4215841d088a 0x18c235809d05b2))) (q (q (w 0x12e025854d00ca 0x50c02583310e15 0x8421c800300ae 0xbdc39e404b8dfe) (w 0xfec121853f0006 0x1d433d40578096 0x3ec07b817d0186 0x20c0a68a870d52)) (q (w 0xc2a4854d0fda 0x84025805700c6 0xa404f86b880cb 0x35c4b980030a92) (w 0x23402b802112de 0xa6032800312e6 0x12bc3d8802f0021 0xcf41bd88b5002a)))) (q (q (q (w 0x5c44ca830505fe 0x1b944ba86a90936 0xfec03280290dbe 0x15c025800300c6) (w 0x5601d86da8023 0x98c13b800b0521 0x4400a804b0006 0x2e1f1804b07f6)) (q (w 0x70402383b90615 0x42437a871f03f2 0x60c13183fb0006 0x18c02583030f4a) (w 0xddc1bc88548023 0x9dc22582c9081a 0x1cf200ac0030d56 0x145c00a81f914e2))) (q (q (w 0xc08481c1008e 0x60c1fd897304c6 0x5602583030f4a 0xab43dc89330375) (w 0x1acc0be83b903c6 0x25bc06b8011002a 0x2c2a489730306 0x8402580630006)) (q (w 0xd7c0ec40118dc2 0x117c39e8353058e 0x112c0f183770f72 0x6407b817d081a) (w 0x44121825d12e6 0x124c29f83fb0a92 0xc010804b00f6 0x23)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1245237),(2,139102516093015),(3,8412152194057900466201),(5,959366783167799336),(7,66527433515093),(8,6715173346365185368104),(9,8043573137643249221777),(11,14430150813),(12,85770363387932),(13,123703179010133),(14,14295310469),(15,12281348129),(16,983093),(17,15369674905),(18,1837537373954220110),(19,116556689252436),(22,572025878998401084),(24,3837386691425358962720),(26,4612235514763444789325),(27,34088551882759),(28,117111814070405),(30,855785096552194183),(31,963870384137904182),(33,3837386676580274069545),(34,68723436609568),(36,122060220457095),(37,14361731112),(38,574473698805677192465142054952),(39,2576175541549400078886664677982240),(41,8412728724635635187740),(42,123709353599102),(44,56081536172085),(45,22541934731281),(46,16979255381),(47,139102651064468),(48,117110337642512),(49,15502581800),(52,1824005679988547601),(53,959367336212602920),(54,1139537163924963430),(55,84121834528808),(57,549493036313665555),(60,100615851245715),(61,10268778536),(62,1031427681042202664),(63,1499256),(64,1139534415212494993),(65,8486321998865952981045),(66,1153045214430707916),(67,828750302635139124),(68,572010484829167648),(69,117106310848599),(71,123709286195287),(72,14228095063),(73,12819292332),(74,7637834838364650610821),(75,69823015288879),(77,14228111481),(82,314470019275912677502579228716),(83,69827377619015),(86,468429893160804397),(87,37782769222621489598373905),(90,84122639949876),(92,572025879065714767),(93,968361891083747463),(94,117107988783156),(96,86321931657268),(99,125908376666164),(100,117108257234996),(101,1035945570361876582),(102,4685941425712012869679),(103,117108525670452),(104,117107988668468),(106,8322211925),(108,14942299579106839281668),(113,17114497145),(114,69825498636343),(116,2089335803178171895428333598736408),(118,6789122479188268449832),(121,2576175538225075449392165963530265),(124,314463066328857160383392169988),(125,572025878662987793),(127,7896165816038547464220),(128,4685968447862754172966),(129,1139511322648936488),(130,122060220285060),(137,136904835899432),(140,139104932864213),(148,15638241320),(149,16979533911),(152,38387195193890916597440534),(153,1013428124397052054),(154,138551150108828),(155,4464575966838652018696),(159,90718635196456),(160,2039894),(162,1135034664815665316),(164,101717106917416),(165,85767745888281),(166,8389402653),(167,100617059360808),(168,1139536064412590180),(169,572010484829167641),(171,53332421566493),(172,140202431127709),(173,100616522227752),(174,101715093651496),(175,136901613223976),(176,8560118009300832780328),(178,1035923583015108649),(180,101165808427156),(182,436895896790343705),(183,1026915284114505769),(186,572010484829118496),(193,69822679785517),(204,3394583760066339667993),(206,3320778767723590533169),(208,8560325195777566638213),(210,1117020816129425449),(211,1116994424627699753),(212,125905154768936),(214,126459139006569),(216,38388006891177951707627582),(224,572013781216280623),(227,274853519207667371243443904518),(228,51682885181459),(229,69827377668125),(230,4686036000757518884886),(232,1013431975707672733),(234,572013781216305193),(235,140203236384913),(238,574473698252265853157117050920),(241,74960116151609902194917429),(242,4021840617514677665836),(245,139103322169501),(246,8264965570281188622377),(250,689131016531509288),(251,8560118003803140194344),(253,8560118009300698333224),(257,139103053717710),(258,1139536064413335652),(260,12819341489),(261,572010484829167671),(262,118208037330996),(264,64986478139789211369152565),(266,69826370822199),(268,103366442385460),(271,1139547610023633080),(273,101166680801332),(274,120960574496820),(276,968375085491757192),(282,4095636594410358448172),(284,1013427027905290292),(286,968375085693083700),(288,5839167517),(289,100064014549046),(290,995365343147515936),(292,8389304349),(293,47834259382294),(294,1819484489316114470),(299,123709353599028),(302,138546921832534),(309,117111746928692),(312,120960574529588),(313,123709488152729),(314,959374481762787380),(316,69827377815599),(318,103916265185332),(319,101166076821556),(320,103366442254388),(321,7896161326732369788982),(322,103365100077108),(326,123155772538913),(327,3542202751401538994252),(329,2576175541549400006814227098828832),(333,14362312789),(336,8560320664683168890965),(337,101717107744820),(338,10470006869),(339,1761400),(341,8412674646252512837656),(343,468430992873742368),(345,15101255764),(348,12396648918379894784076),(350,1013430876867133597),(352,441397847553171511),(354,53330340814865),(361,68725651234845),(366,224858516987950),(368,76167972019532010070442038),(369,835638),(371,222105442885678),(372,103915527053364),(373,139100905914420),(375,1031448024021442708),(376,118211392716932),(377,68722228437009),(378,120410818715796),(382,572025875844210729),(384,572010482681421853),(387,8302034749398522790045),(391,88520954478620),(393,29319882571365127322697757),(394,123709353599124),(395,1499238),(397,65894316400793336205729937),(399,572025878663061551),(400,68727664525357),(407,802221719300356454291347898377),(409,1008928926104912016),(410,720662262310944901),(415,53329065615377),(417,1135024212408041496),(421,1144053407936053374),(422,139102583955577),(426,7896161326732369723446),(427,1153060608130375893),(429,64078381673879059237888041),(433,2535603288052326241976796079046700),(435,828752501658509364),(436,123153758814294),(437,1139547059529613432),(440,544992185599828009),(441,117111746961561),(445,959366786456518710),(446,53332622811168),(448,544994935452770372),(450,314474553005990655443782287404),(453,1032278),(454,123709353599129),(456,1153060606586691772),(458,391847256132993049),(460,69822142816288),(461,1013430326977044532),(464,68722496970784),(469,53332152868889),(470,118210855846020),(471,15369732309),(473,752682354924100121502851080197),(474,752682354924100121503320973317),(475,960656281524044007686373842949),(476,483381),(478,7859141725703172726920),(480,4686036001857030864941),(481,391851654649405462),(483,572010483016982557),(487,563017030140936269),(496,14351972260597132320786),(498,67103315660587294345584681),(518,14430101657),(519,959367336950964276),(520,69827377455136),(523,101165808427143),(525,123709487726724),(529,563003285440004149),(537,222105442828317),(540,8322490455),(542,9371959417022582866041),(549,139102919516317),(557,103366442131508),(571,222105241526313),(573,1139528367697264668),(574,68726255165481),(577,6715317473098133651510),(583,1892438),(587,8449622217735689380000),(603,1139511871331672116),(606,118208037281844),(607,959367887377899572),(608,117107988676660),(610,8412544044065698775092),(611,14295277620),(616,7932928701997742448692),(618,1031424930250530868),(620,1139527816062410804),(625,1139511871331786804),(626,9372085527150213128245),(632,139102516387892),(642,959370087072161844),(644,2089080),(647,314466089898005497289764077600),(649,138554371571901),(653,1648378493358686257),(658,391835709717291015),(680,88520953921552),(685,572025878663045173),(687,572010484828921881),(720,213858904293420),(721,222652312633348),(723,224851335888900),(724,468429892288651341),(729,3557138473),(738,2039862),(740,571987392802971689),(745,2039934),(751,216057927548972),(752,14646976032994075500562),(753,217707194990636),(755,222105241501740),(756,224854020571180),(760,55529364168745),(763,4648863265240792809516),(767,69823015346208),(773,3252549),(775,3318085),(783,15052948535398095282194),(788,24740957986833),(790,707147614802460804),(791,3318097),(801,68727664812061),(806,855785096552431751),(807,30829748465705265861550086),(811,2213848004917117394950),(815,247720521641435143),(819,1148541615004664012),(869,689132662241525788),(872,9150274193224595308596),(921,69827377741886),(923,68726255427661),(924,69825297276990),(925,10268852361),(926,4026982453),(929,47832447057945),(936,6174728277),(938,10268893316),(942,3557179421),(944,1013411081497002120),(962,3320765255823988736044),(968,121510330744989),(969,127557107761288),(978,69825498669118),(983,100615582834820),(985,84122707067025),(987,69822679760934),(994,743151116342337574),(997,14631403599),(999,572010484829143110),(1001,69822679744544),(1007,3837377660034230853670),(1010,69827377856604),(1011,69822679785510),(1013,572010485164728345),(1014,8389058613),(1019,218254266122244),(1025,68725986992181),(1026,1824027674583752780),(1035,572024229395554366),(1039,4686022489958167199788),(1050,4095636594410358423596),(1053,136901614051380),(1054,69827377741879),(1055,572025878663061559),(1059,68722698199065),(1065,1783495277937418316),(1071,828750302635278469),(1073,125352446599209),(1077,9664077865),(1081,139103322153108),(1082,69827377872958),(1083,1135007172124975158),(1088,69825297080375),(1091,563003284902903825),(1094,1787959290313760772),(1096,68725987065885),(1100,34088551653395),(1106,37478951172067865758367772),(1108,68725651120160),(1114,16980287693),(1115,122609976590540),(1116,14967038156),(1117,69822679752751),(1121,8389361723),(1125,405368501919383568),(1128,1004372540053184550),(1131,69827377872990),(1133,1761334),(1134,4685941425713019543593),(1135,22542136057861),(1146,3837386691975785865248),(1152,69825297104955),(1157,572024229395554336),(1166,32988368994321),(1171,53332622876701),(1184,100615448576132),(1185,12282159236),(1192,1013431976714698897),(1197,15369674900),(1204,53330475032593),(1209,3691421725),(1211,14430101639),(1213,34088887230489),(1216,1031448024155627655),(1220,1946361878),(1246,15101280465),(1253,121504558719036),(1256,68723637747741),(1257,68723637723161),(1258,828762948495523990),(1262,572025879535558743),(1275,55529028624425),(1279,55528894382085),(1281,47833453633555),(1282,33539064520742),(1297,38386900045993434027507756),(1309,572010485164728352),(1333,4685941425714160394281),(1339,53330475089945),(1342,574473094822445782560559775880),(1348,2109625644049131898388847865774084),(1351,117110270566547),(1363,222109872152620),(1365,68727664844845),(1369,240189082819664412155060797484),(1375,53332018634781),(1382,1499262),(1420,12281954406),(1423,55528894308381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752783 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x562ad87ed0dad 0xb6400a84230ded 0x12c29f8011002b 0xe1c1c040118016) (w 0x154c3c2832b07d6 0x27fc2d183db00e6 0x1cf41dc80e905ce 0x29428b84d70de2)) (q (w 0x1f9c0c1800b0212 0xdc02c8263019a 0xfec01080110606 0x2e37080030096) (w 0x6422b818b0579 0x90c12e836912e6 0xfec00880030016 0x1fb412140118096))) (q (q (w 0x12c1fd80110016 0x13a40e080e88017 0x98c01080030212 0x4602583fb0606) (w 0xddc05983ad0f25 0x1ec206833503c6 0x1acc07b817d0896 0xc18080110e3e)) (q (w 0x8402580630a92 0xaf2008c00b09ce 0x1c9438586b508ae 0xa6001830f0096) (w 0xbe06b80810d09 0x1b8400889730051 0xc0c26988748023 0x15240f180028053)))) (q (q (q (w 0xa404140378042 0x4400580630fce 0x10c421081b08017 0xe2c00586e08023) (w 0x12c2a3804b07f6 0x1aa40ea86b28017 0x65c1bd40298016 0xa416b873d04f6)) (q (w 0xee00580030186 0xa023c35b0dad 0x842a481a70452 0xc0436b404b8016) (w 0xec0258029157e 0x842a481a70246 0x6201dc0030016 0x90c131875d02fa))) (q (q (w 0x69c09283fb0076 0xc00580210a92 0xee00180f70a86 0x2dc01bc17d006d) (w 0x19ea025c00301e2 0x2c18082d7058a 0x12e2a1804b0052 0xc07880b3006d)) (q (w 0xdc55f8028806f 0x1dc005804b008e 0x1c4033800d0a86 0x1a2a01bc0030076) (w 0xdc3908243026e 0xec02880770a86 0x2c29f83fb0006 0x150c38440378042))))) (q (q (q (q (w 0xdc36d836903aa 0xde2a3800b07f6 0xcd405d80790019 0x25a01dc0fd02fa) (w 0x16cc32b800b04a6 0x84401040478016 0xec00180370316 0x2fc20d403b8006)) (q (w 0xc01b803b0166 0x42978a888077 0x16cc3ae86df0146 0x25cc00680470772) (w 0x217c014804105ae 0x15240d385430ec2 0xd040c280f70076 0x2c01b800304e6))) (q (q (w 0x90a000c5470042 0x6416b85470e7a 0x61fd803b0002 0x13b400cc5430e35) (w 0x600580210002 0xa600589f70e31 0x2c01489f702a1 0xc01180010042)) (q (w 0xa60108001007e 0x11f41bd40378fda 0xa401b800b0006 0x8c15580528053) (w 0x437f40378212 0x20d41d287ce8077 0xc0c44085810e72 0xec235818303aa)))) (q (q (q (w 0x2c392834b0b92 0xa4385828301c6 0xa0c3f680210002 0x10601080010052) (w 0x75403684e50075 0x124c141800b0e4a 0xa40718041087a 0xa0a020c0010042)) (q (w 0x401080290fda 0x8c00140298082 0xce404a80388083 0x1dc08f87af0073) (w 0x193c305832e808f 0xb2411b80330bc6 0x25a43ef81ef05aa 0xa4144825f058a))) (q (q (w 0x65c010803b001e 0xe417040338016 0xa2403b811f01de 0xcc34481890186) (w 0xa438580410e32 0x407f803b000a 0xa019c0030042 0x407f8033071a)) (q (w 0x11f434140338042 0xb6416280030046 0xe638580330016 0x62406180470051) (w 0x2a014c0390006 0x104358403988fa 0xa601980390052 0x2c001847d006d)))))) (q (q (q (q (q (w 0xd0a014c0290066 0x140058109163e 0x8400180290076 0x17c401187148067) (w 0xa4005803305ca 0xec00786f10006 0x15440b440038042 0xc02088628053)) (q (w 0xea019c00b0042 0xde01087250256 0x8401980e30029 0xbf421e4015806e) (w 0xdc00a870b06aa 0xcc071800b0002 0x151437740018042 0x2c000800309da))) (q (q (w 0xdc40180210066 0x1c2c047803a8003 0x601080330002 0x132a001c46307c9) (w 0x40d483370252 0x31c4bb82028017 0x560008725075e 0x1c8c00a834d0e49)) (q (w 0x8e011869c8043 0x464385855f0b89 0x8400a86ff0046 0x5601085d30e4a) (w 0x6dc0f4818f0509 0xb1c1668235106a 0x21d4535802d0642 0x8600083030a9a)))) (q (q (q (w 0xc8440b829314ed 0xb62a6830302ee 0x256a019c2b30dfd 0xc8c16f86b5019e) (w 0x400a838b0606 0x1c2c12b86b4806f 0xdc0bb816b0073 0x5c35740378002)) (q (w 0xde01b80228077 0x5dc01cc0010071 0xdc020c74302d6 0xdfc0f240378046) (w 0x89443b89ca808f 0x42ac86930486 0x406782ee8097 0x14e01b86e080a3))) (q (q (w 0x5840fb82090079 0x15e000815b0292 0x14c02cc5470dfd 0x277420880f280c7) (w 0xe842a2871b159a 0x18c0008015003e 0x19601180530016 0x14603280510e15)) (q (w 0x54032c14d0d69 0x230c20c849680db 0x1c9c2fb8487030e 0x237c435825301f2) (w 0x1c2c4e9884705be 0x1b41d085250d6a 0x4005801f002a 0x8c01b805300a2))))) (q (q (q (q (w 0xbc43c8400b80c6 0x560008271097a 0x1f92011c5130991 0x1bc0ee40378542) (w 0x57434e4051801a 0x26419940538002 0x13402483650f26 0x8f402881fb03ee)) (q (w 0xd9c2a1812900f6 0x14c24980010352 0x1cca024c69d0dfe 0xf92001c3030006) (w 0x13618181bd11a2 0x1c6a029c0010419 0x1c9c031c543009a 0x1bfc024800b01c6))) (q (q (w 0x1c9a024c7230dc2 0x38c02486e101ca 0x146a024c7230016 0xaec10a81bd1216) (w 0x1f4c1918477049a 0x1b633181770606 0xed2037c00b0de1 0x214c40287f70bde)) (q (w 0x109c21288a51102 0x662038c001041e 0x1c424c849f08da 0x22640b688bb01ba) (w 0xc0c3e9810f0646 0x38c393807182ee 0x1c9a039c00b00de 0x197c46f80d900da)))) (q (q (q (w 0x5dc00580e300e6 0x11a024c0490dc2 0x242c24c849f08ce 0x1260248722808f) (w 0x2c37880d50281 0x14e43a886fe80db 0x1b4213800b0de2 0x126024800b0de2)) (q (w 0x9fa036c0010431 0x414040738002 0x206000828480eb 0x2d2041c001019d) (w 0x405e408d8002 0x256000827c811f 0x1b2a04bc00101a1 0x411240998002))) (q (q (w 0x27e00086d0813b 0xba2050c001096d 0x411140a38002 0x2a600082ea814b) (w 0x1782055c0010979 0x445240b18002 0x1e00080068167 0x21a05ac001097d)) (q (w 0x422d40878002 0x2ee00084c4816f 0x134205ec001098d 0x426a40bf8002) (w 0x31600084e28187 0x9d2063c00109e1 0x428240cd8002 0x34600084c0819f))))))) (q (q (q (q (q (q (w 0x8f2069c001081d 0x411c40d98002 0x39e00084d881bf 0xa8a074c0010735) (w 0x441d40eb8002 0x30600080c081df 0x57a064c0010191 0x40d440f18002)) (q (w 0x3f6000815c81e7 0x7a07fc001027d 0x40a4401f8002 0x42e00083668213) (w 0x40a03ec00100f9 0x413541038002 0x4a44c080508003 0x14607980fd0216))) (q (q (w 0x12437f870b0d3a 0x43603780d5099e 0x43437f804d054d 0x3541c5806f01aa) (w 0x9a41b1410d80de 0x9e405383210a62 0x6f446e83030f6e 0x142053c4ed0a9a)) (q (w 0x146024870b099e 0x3cc089814500d9 0x14437f411181fa 0x1bc08887230036) (w 0x124385810d0ab2 0x29c39340518d3a 0x29e00584b301c6 0x1d54006808d0241)))) (q (q (q (w 0x614043c417010e 0x1c8c088c0ef011b 0x1c2c34e8051014e 0x1460378049021a) (w 0x18b2053c0490e15 0x123a086c0c10eaa 0x1c6c29b87230036 0x1460378051014e)) (q (w 0x2c3788011006d 0xe52008c3030092 0x17b41d94037837a 0x22ec2f385df0b46) (w 0x45416d82cb01ba 0x5ac4bd8989064a 0x226439281eb0d6a 0x13407981290022))) (q (q (w 0x29c181805107f6 0xfec1c58019054e 0x744011806c8023 0x60427a80f301e2) (w 0x20f435a8463006e 0x1c6c02e83030482 0x35400d87230a6e 0x1c8c2e9800b0de2)) (q (w 0x1bc400886ff0036 0x1b840058051014e 0x6601386f28023 0x8e34f80e30d45) (w 0x4403780d500b1 0xde2a38010804f 0x3cc061810b0019 0x1a74024c0110212))))) (q (q (q (q (w 0x15c0248022809b 0x3c38584e70112 0x3cc00585490036 0x8e37f801100fa) (w 0x1c8c08980570099 0x3cc03780370046 0x8e008801f00fa 0xa7c0a780a30549)) (q (w 0x43c06b832305f6 0x7c084807d058e 0x9c03780230022 0x109c02387e48047) (w 0xdc439540278a9a 0x8c00885450e42 0x1bfa023c00b0032 0x55c2874037806e))) (q (q (w 0x1a7a024c46b02ea 0x442a2869b06e2 0x72c35b404d8046 0x43409a40518182) (w 0x24c01e829f02ca 0x14403a80a5023a 0x1c2c00d87af030a 0x7c01185450112)) (q (w 0x3ac061805d01aa 0x1504023403d8022 0x44037804d007a 0x9c0f6403d806e) (w 0x7c259800f0742 0x1bc06a80230022 0x54c3864023806e 0xdc037803d0046)))) (q (q (q (w 0x8c00d87228047 0x1c8a011c03700de 0x8c023802781c6 0x4429d80370016) (w 0x4605e81048017 0x1a34055883d08c6 0x1c942a6864301fa 0x150c00a86b28047)) (q (w 0x190c0118003017a 0x17a001c7250a9a 0x25dc45b40238192 0x22d404780d10022) (w 0xe001801180be 0x2c06480f70175 0x190c00b868c806f 0xdc00887250a9a))) (q (q (w 0x7408f40038006 0x1c94025817d002a 0x1a4c06480f70046 0x10a001c6f10006) (w 0x101c38e834109d6 0xdc45c80fd0a86 0x1a7c181800101ee 0xc37186f30e2e)) (q (w 0x1c92001c6ff0016 0x440058007005a 0x16841db888c802b 0x83c165810f0bc6) (w 0xc0c3e983231176 0x1aa40a686e4803b 0xc00a80170022 0x17ac1da85a6802b)))))) (q (q (q (q (q (w 0x5dc00383e10c3e 0x5437840238016 0xb0425781c6802b 0x281410a890b0046) (w 0x37410780b30aaa 0xc8c44c88bb0f4a 0xb453b801d021e 0x5436c86fb0606)) (q (w 0x2c001800702ee 0x13bc46e87088007 0x101c07e85430682 0x407b80371172) (w 0x1c3a000c00b0e0e 0xea008c6eb0022 0x1bac191801105be 0x5c14640118606))) (q (q (w 0x1c3437c80010022 0x600186db0dd6 0xe06780b70019 0x4604b80ff00e5) (w 0xa000c5470001 0xa7c0a7815b0152 0xe08481030126 0x672000c0010dfd)) (q (w 0x127c192846d0b52 0x5c41e382cb124e 0x5618187a50852 0x1c5400a80530d69) (w 0x1b8434e800b0002 0x1ec1a88a7c802b 0x139c07b80fd035a 0x2c00083e3002a)))) (q (q (q (w 0x2c00a88630d3a 0x1c437040158e16 0x54385800b000e 0x32000c7230002) (w 0x2006c0c50142 0x629c86ff0a8e 0x1bfa00ac1bd0201 0x5e07280018002)) (q (w 0x1b8c03587af0005 0x35421c869f0de6 0x8e00b80010e4a 0x2a9c1c2862f0571) (w 0xbfc28b83c1079e 0x13a4257873311ae 0x1c54016c54d08d6 0x8c39182e30016))) (q (q (w 0x2752011c0170002 0x232a01bc109029e 0xee0ab80490c52 0xf6084815b0c99) (w 0xf4006803b08f5 0xc4157837d093a 0x40c27481770126 0xfec0458725040a)) (q (w 0x36005810908d6 0xfc00685450195 0xc1b5400d87f6 0x444a1800107f6) (w 0x41fd836b0212 0x5c00687290dc6 0x232a001c0010046 0x1fac24e80fb083a))))) (q (q (q (q (w 0x11ac0bb83cf1216 0xc011854d0002 0x5c4122809c8007 0x1c94073869d0d6a) (w 0x157c000800301e2 0xfec14d86f10002 0x3600185c50002 0x36006883f0001)) (q (w 0xe00685c50005 0x1262006c17d010d 0x146428b82db0626 0x13ac00a89010bfe) (w 0x1c8a00ac1710606 0x1bc43928001000a 0x207a00bc00101aa 0x2aac17a83730f96))) (q (q (w 0x11ac36e8693005a 0x2c041883f0a9a 0xc7c1d0804e8047 0xb6235854d079e) (w 0xb400f80230905 0x8e000846b107e 0x28ec004802b0199 0x3ac06980a502de)) (q (w 0x27c41f86e3003e 0xf8c00080230d3e 0x2600b80030016 0x5dc011c02d0001) (w 0x2600b80030012 0x7c36e84ef0505 0x41fd883f0046 0x1e439d40238016)))) (q (q (q (w 0x3ac0be80f5023a 0x14444886e30d6e 0x8c379869f0416 0x1bca015c00108d6) (w 0x24011802b02a6 0x260018001002e 0x171200bc00b0e29 0x14dc235871b002a)) (q (w 0x1c9400b80c70d6a 0xe00480030002 0x56235883d0b89 0xe00180090002) (w 0x2400180150121 0x10e439140018002 0x260d281a08007 0xd22000c0010e15))) (q (q (w 0x36c1ef8a030496 0x5ac00e40158a4a 0x8e0768120803b 0xda015c0830629) (w 0x4405a8a8f1282 0xb627480348023 0x2fc092885f03e9 0x407e818501ee)) (q (w 0x236c37f80630d3a 0x61406c40318dfe 0x1a74000872301de 0xa3a018c0310dfe) (w 0xea400084930e6e 0xc0c00b88750e66 0x1ad201ac0010566 0x437f801d03d6)))))))) (q (q (q (q (q (q (w 0x1c9437f88db0062 0x16c017810e803b 0x740f586b502d6 0xc400086ff0e4a) (w 0x41c0c08132803b 0xd412486e10d6a 0x401986ff003a 0xb7c0b585fe803b)) (q (w 0x6140648022805f 0xc0c09881cc8047 0xc600b801d01c2 0xcba01ac02b0001) (w 0x1b43078115031e 0x13a400f82c70866 0x17b40348260806f 0xbfc05685df0bce))) (q (q (w 0x5c00e8323064e 0x12bc000801b006e 0x74274801f055e 0x2c42994037802e) (w 0x288c2f183dd0392 0x136c43a403b8f0a 0xc0c07083c30532 0x11c4010403d803a)) (q (w 0x7400b84ef107a 0xb7c46f80f88043 0x2e401d403f8a4a 0x153400b84af005a) (w 0x237c3fb402d803a 0x17a42f1861b002a 0xe64208802d0a4a 0x5c2a68aab003e)))) (q (q (q (w 0xfa00ac031003a 0xd4354402d82d6 0x74018802d002a 0xb6075808c802b) (w 0x84011c0fd0045 0x6c37880c90006 0x8600e80010e46 0x4010802d0dc1)) (q (w 0x1ad401b83168043 0xc437081090022 0xc010869d002a 0x4391801b0de2) (w 0x40888011803a 0xfc41c88084802b 0x21cc2278357012a 0x4008858b043e))) (q (q (w 0xac35a401b8016 0x1c9400a869d005e 0x442e280010036 0x4088869c802b) (w 0x14dc38d803d0022 0x5437880d50022 0x600885c5003a 0x5f407e807b0779)) (q (w 0x1a5429f86a28023 0x1d5200ac00101fa 0x32403d8123017a 0x76000838a8037) (w 0x1c8c000809b0116 0xae00087268043 0x943c282dd1239 0x22a45594025883a))))) (q (q (q (q (w 0x23d444380250932 0x13a42578045055e 0x46008869c804b 0x5c274800f0032) (w 0x92016c001003a 0x3f404c802902f2 0x13a4007814d0d1a 0x1c2c011869c804b)) (q (w 0x64010802d004a 0x5c274801d001e 0x1b82012c6e10002 0x3c00c80250082) (w 0x400e801709d2 0x4566400f8e46 0x6c34a400f801e 0xac00a80e30a7e))) (q (q (w 0x4600880e2802b 0x3c008853d0d65 0x8c0a6870a8023 0x1439280110d3a) (w 0x46015801501c6 0x262407183ab0071 0xac00e86e101c2 0x2c62008c7230022)) (q (w 0x3e0008011001e 0x3c008c5350055 0xac29a8020801f 0x47c033862c802b) (w 0x4e42a88083066a 0xdcc18d86848033 0x13bc057801905ea 0x14fc391869d0dfe)))) (q (q (q (w 0x3c37880170106 0x66179800e802f 0x5400b80650e15 0x5e370870b0056) (w 0x3435a801900c1 0x5400b869d01de 0x3601585410de2 0x17dc04082370f89)) (q (w 0x26f43338306802b 0x5e0c580e901be 0x1d5200cc0330019 0x1dc3d981d70012) (w 0x1c9435a82f30d0a 0x37c1bb8019000a 0x3400b80e90192 0x3c015853f0a92))) (q (q (w 0x1a7401585090016 0xeac00340058de2 0x3a004c00b001e 0x24370400d867e) (w 0x52004c0050e16 0x29dc19382c7059a 0x1a140bf801304a2 0x340418a8f02b2)) (q (w 0xc0bb83a100ca 0xa24015800710c6 0x3c00285490012 0x1fc385800b0002) (w 0x1540a540078012 0x1437080330002 0x10644a84009800e 0x94c1e985f705a6)))))) (q (w 0x274417988470d0a 0xe8402a86b5090e 0x1400f80330006 0xac004853b0512) (w 0x1bc40078001000e 0x9c015400187c6 0x110002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h28 h32 h44 h56 h58 h59 h64 h79 h100 h108 h120 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752783 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1050 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3608⟩,⟨Z287,(R (R Z1337 u89 89) u122 122),(R u79 Z2415 79),Z3909⟩,⟨(R u79 Z551 79),(R u32 Z1558 32),Z2770,Z4130⟩,⟨(R u79 Z807 79),(R u37 Z1909 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z807 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1106 85),Z2335,Z3665⟩,⟨Z405,Z1422,Z2470,Z3938⟩,⟨(R Z614 u108 108),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2852,Z4153⟩,⟨(R Z906 u17 17),(R u37 Z1961 37),Z3323,(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1154 u151 151),Z2356,Z3749⟩,⟨Z497,(R Z1470 u157 157),(R (R Z2565 u58 58) u178 178),Z4025⟩,⟨(R (R Z693 u10 10) u142 142),Z1765,(R u123 (R u121 Z3038 121) 123),(R (R Z693 u10 10) u142 142)⟩,⟨Z954,Z2026,Z3441,Z954⟩⟩,⟨⟨Z172,(R Z1205 u56 56),Z2379,Z3823⟩,⟨Z522,Z1517,(R (R Z2618 u59 59) u179 179),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u79 Z773 79),(R u100 Z1867 100),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z773 79)⟩,⟨Z990,(R Z2086 u33 33),Z3519,Z990⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2278 37),Z3633⟩,⟨(R u79 Z331 79),Z1341,(R u79 Z2421 79),Z3916⟩,⟨Z565,Z1571,(R (R Z2776 u53 53) u56 56),Z4134⟩,⟨Z814,(R Z1931 u166 166),Z3296,Z814⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1110 85),Z2342,Z3690⟩,⟨(R u1 Z421 1),Z1430,Z2485,Z3945⟩,⟨(R (R Z640 u5 5) u15 15),Z1712,(R u57 Z2924 57),Z4165⟩,⟨Z924,(R u37 Z1972 37),Z3328,Z924⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1159 85),Z2362,Z3755⟩,⟨Z501,(R u32 Z1501 32),(R (R Z2589 u113 113) u122 122),Z4034⟩,⟨Z706,(R (R Z1788 u33 33) u36 36),Z3052,Z706⟩,⟨(R Z960 u17 17),(R u100 Z2044 100),Z3449,(R Z960 u17 17)⟩⟩,⟨⟨(R u100 Z177 100),(R u57 Z1248 57),Z2387,Z3865⟩,⟨(R Z534 u15 15),Z1532,Z2649,Z4114⟩,⟨Z788,(R u37 Z1873 37),Z3198,Z788⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3525,(R (R Z1011 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1080 21),(R u37 Z2291 37),Z3641⟩,⟨(R u79 Z343 79),Z1358,Z2429,Z3923⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u79 Z1596 79),(R (R Z2802 u117 117) u120 120),Z4140⟩,⟨Z894,(R u101 Z1936 101),(R (R Z3315 u96 96) u120 120),Z894⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1130 21),Z2346,Z3696⟩,⟨(R (R Z455 u89 89) u105 105),Z1440,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3953⟩,⟨(R u79 Z647 79),(R (R Z1735 u33 33) u36 36),(R u57 Z2928 57),(R u79 Z647 79)⟩,⟨(R Z930 u81 81),(R u101 Z1985 101),Z3357,(R Z930 u81 81)⟩⟩,⟨⟨Z141,Z1182,Z2368,Z3773⟩,⟨Z505,Z1507,Z2600,Z4047⟩,⟨Z720,(R u100 Z1799 100),(R u57 Z3112 57),Z720⟩,⟨Z969,Z2052,Z3495,Z969⟩⟩,⟨⟨(R u100 Z182 100),Z1288,Z2399,Z3871⟩,⟨Z542,Z1544,(R u100 Z2676 100),(R (R Z4120 u56 56) u120 120)⟩,⟨(R u32 Z793 32),(R u101 Z1889 101),(R (R Z3209 u122 122) u125 125),(R u32 Z793 32)⟩,⟨Z1036,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3553,Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1085 21),Z2329,Z3649⟩,⟨Z399,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3932⟩,⟨Z603,(R u32 Z1609 32),Z2824,Z4146⟩,⟨Z899,(R u101 Z1941 101),Z3319,Z899⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1141 21),Z2352,Z3743⟩,⟨Z491,(R u21 Z1452 21),Z2557,Z3959⟩,⟨Z671,(R u100 Z1753 100),(R u123 (R u121 Z3028 121) 123),Z671⟩,⟨Z943,(R u101 Z2000 101),Z3424,Z943⟩⟩,⟨⟨Z155,(R u32 Z1193 32),Z2372,Z3813⟩,⟨Z515,(R u32 Z1513 32),Z2610,Z4055⟩,⟨(R u79 Z763 79),(R u100 Z1845 100),Z3158,(R u79 Z763 79)⟩,⟨Z979,(R u57 Z2070 57),Z3501,Z979⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2409,Z3901⟩,⟨Z546,(R Z1550 u96 96),(R u100 Z2689 100),Z4124⟩,⟨(R u32 Z797 32),Z1905,Z3231,(R u32 Z797 32)⟩,⟨Z1040,(R (R Z2169 u108 108) u122 122),Z3599,Z1040⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3610⟩,⟨Z288,(R (R Z1338 u89 89) u122 122),Z2416,Z3910⟩,⟨(R u79 Z555 79),(R u32 Z1560 32),Z2771,Z4131⟩,⟨(R u79 Z808 79),(R u37 Z1910 37),(R Z3261 u125 125),(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1107 85),Z2336,Z3666⟩,⟨Z406,Z1423,(R Z2482 u108 108),Z3939⟩,⟨(R Z615 u108 108),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2855 u117 117) u120 120),(R (R Z4162 u56 56) u120 120)⟩,⟨(R Z908 u17 17),(R u37 Z1969 37),Z3325,(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1156 85),Z2358,Z3750⟩,⟨Z498,(R u85 Z1475 85),(R (R Z2567 u58 58) u178 178),(R (R Z4030 u56 56) u120 120)⟩,⟨Z702,Z1782,(R u123 (R u121 Z3039 121) 123),Z702⟩,⟨Z956,(R (R Z2034 u36 36) u56 56),Z3445,Z956⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1239 57),Z2382,Z3824⟩,⟨Z528,Z1518,(R (R Z2619 u59 59) u179 179),Z4062⟩,⟨(R u79 Z774 79),(R (R u100 Z1868 100) u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z774 79)⟩,⟨Z992,Z2117,Z3521,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,(R u37 Z2284 37),Z3635⟩,⟨Z333,Z1352,(R u79 Z2424 79),Z3917⟩,⟨Z570,(R Z1579 u15 15),(R (R Z2777 u53 53) u56 56),(R (R Z4137 u56 56) u120 120)⟩,⟨Z816,(R u101 Z1932 101),Z3302,Z816⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1111 85),Z2343,Z3691⟩,⟨(R (R Z429 u10 10) u137 137),Z1434,(R Z2486 u108 108),Z3950⟩,⟨(R (R Z642 u5 5) u15 15),Z1729,(R u57 Z2925 57),Z4166⟩,⟨Z925,(R u37 Z1973 37),Z3351,Z925⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1167 85),Z2365,Z3756⟩,⟨Z502,(R u32 Z1503 32),(R (R Z2591 u113 113) u122 122),Z4039⟩,⟨Z715,(R u100 Z1796 100),(R (R Z3104 u108 108) u122 122),Z715⟩,⟨(R Z962 u17 17),Z2046,Z3473,(R Z962 u17 17)⟩⟩,⟨⟨Z178,(R u57 Z1251 57),Z2388,Z3866⟩,⟨(R Z538 u15 15),Z1533,Z2651,Z4115⟩,⟨(R u32 Z789 32),(R u37 Z1875 37),(R (R Z3205 u122 122) u125 125),(R u32 Z789 32)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2142 u10 10) u58 58) u170 170),Z3545,(R (R Z1013 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1081 21),(R u101 Z2304 101),Z3642⟩,⟨(R u79 Z346 79),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2435,Z3924⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u79 Z1598 79),(R (R Z2803 u117 117) u120 120),Z4141⟩,⟨Z896,(R u101 Z1937 101),(R (R Z3316 u96 96) u120 120),Z896⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1131 21),Z2347,Z3697⟩,⟨Z486,(R Z1442 u96 96),Z2541,Z3954⟩,⟨(R u79 Z648 79),(R u100 Z1749 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z648 79)⟩,⟨(R Z932 u81 81),(R u101 Z1986 101),Z3359,(R Z932 u81 81)⟩⟩,⟨⟨Z146,(R u32 Z1187 32),Z2369,Z3774⟩,⟨Z506,Z1510,Z2601,Z4048⟩,⟨Z723,(R u100 Z1800 100),(R u57 Z3117 57),Z723⟩,⟨Z970,(R u100 Z2055 100),Z3496,Z970⟩⟩,⟨⟨(R u100 Z183 100),Z1293,(R Z2404 u15 15),Z3872⟩,⟨(R u79 Z543 79),Z1545,(R u100 Z2683 100),Z4121⟩,⟨(R u32 Z794 32),(R u101 Z1891 101),(R Z3210 u122 122),(R u32 Z794 32)⟩,⟨Z1037,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3557,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1102 u150 150),Z2330,Z3651⟩,⟨Z401,Z1373,(R (R Z2459 u64 64) u176 176),Z3933⟩,⟨Z605,(R u32 Z1614 32),(R (R Z2829 u53 53) u56 56),(R (R Z4150 u56 56) u120 120)⟩,⟨Z900,Z1958,Z3320,Z900⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1142 21),Z2353,Z3745⟩,⟨Z492,(R u21 Z1456 21),Z2560,Z3960⟩,⟨Z681,(R u100 Z1754 100),(R u123 (R u121 Z3029 121) 123),Z681⟩,⟨Z944,Z2009,Z3427,Z944⟩⟩,⟨⟨Z158,Z1194,Z2373,Z3816⟩,⟨Z516,(R u32 Z1514 32),Z2613,Z4056⟩,⟨(R u79 Z765 79),(R u100 Z1850 100),Z3166,(R u79 Z765 79)⟩,⟨(R Z985 u81 81),(R u57 Z2074 57),Z3505,(R Z985 u81 81)⟩⟩,⟨⟨(R u100 Z187 100),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2411,Z3902⟩,⟨Z547,Z1553,(R u100 Z2693 100),Z4125⟩,⟨(R Z799 u15 15),(R u37 Z1906 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z799 u15 15)⟩,⟨Z1041,Z2170,Z3602,Z1041⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1060 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3613⟩,⟨(R Z296 u69 69),(R (R Z1339 u89 89) u122 122),(R u79 Z2417 79),(R (R Z3914 u56 56) u120 120)⟩,⟨(R u79 Z556 79),(R u32 Z1562 32),(R (R Z2774 u53 53) u56 56),Z4132⟩,⟨(R u79 Z810 79),(R u37 Z1911 37),Z3291,(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1108 85),Z2340,Z3668⟩,⟨(R u1 Z417 1),Z1424,(R Z2483 u108 108),Z3943⟩,⟨(R Z616 u108 108),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2856 u117 117) u120 120),(R (R Z4163 u56 56) u120 120)⟩,⟨Z920,(R u37 Z1970 37),Z3326,Z920⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1157 85),Z2359,Z3752⟩,⟨Z499,(R (R Z1496 u89 89) u125 125),Z2579,Z4032⟩,⟨Z703,Z1785,(R u123 (R u121 Z3040 121) 123),Z703⟩,⟨(R Z957 u17 17),(R (R Z2036 u36 36) u56 56),Z3446,(R Z957 u17 17)⟩⟩,⟨⟨Z175,(R u57 Z1242 57),Z2383,Z3825⟩,⟨Z532,Z1519,(R Z2643 u113 113),Z4063⟩,⟨(R u79 Z775 79),(R (R u100 Z1869 100) u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z775 79)⟩,⟨Z995,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3522,Z995⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1077 21),(R u37 Z2287 37),Z3637⟩,⟨(R u79 Z334 79),Z1353,(R u79 Z2426 79),Z3918⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),(R u79 Z1591 79),Z2796,Z4138⟩,⟨Z821,(R u101 Z1933 101),(R (R Z3312 u96 96) u120 120),Z821⟩⟩,⟨⟨Z87,(R u85 Z1112 85),Z2344,Z3692⟩,⟨(R u65 Z434 65),Z1435,(R Z2487 u108 108),Z3951⟩,⟨(R (R Z644 u5 5) u15 15),Z1732,(R u57 Z2926 57),Z4167⟩,⟨Z927,(R u37 Z1974 37),Z3352,Z927⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1169 85),Z2366,Z3765⟩,⟨Z503,(R u32 Z1504 32),(R Z2593 u122 122),Z4041⟩,⟨Z716,(R u100 Z1797 100),(R u57 Z3106 57),Z716⟩,⟨Z967,(R u100 Z2048 100),Z3488,Z967⟩⟩,⟨⟨(R u100 Z180 100),(R u57 Z1254 57),Z2390,Z3868⟩,⟨(R u79 Z539 79),Z1536,Z2656,Z4116⟩,⟨Z790,(R u37 Z1879 37),(R (R Z3206 u122 122) u125 125),Z790⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3546,(R (R Z1014 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1082 21),(R u101 Z2311 101),Z3644⟩,⟨(R Z349 u69 69),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2439,Z3930⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u79 Z1599 79),Z2806,(R (R Z4144 u56 56) u120 120)⟩,⟨Z897,(R u101 Z1939 101),Z3317,Z897⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1133 21),Z2348,Z3706⟩,⟨Z488,(R Z1446 u96 96),Z2547,(R (R Z3957 u56 56) u120 120)⟩,⟨(R u79 Z657 79),(R u100 Z1750 100),(R u123 (R u121 Z3026 121) 123),(R u79 Z657 79)⟩,⟨Z936,(R u101 Z1988 101),Z3375,Z936⟩⟩,⟨⟨Z149,Z1188,Z2370,Z3810⟩,⟨Z507,(R u32 Z1511 32),Z2606,Z4049⟩,⟨(R u79 Z751 79),(R u100 Z1801 100),(R u57 Z3118 57),(R u79 Z751 79)⟩,⟨Z971,(R Z2061 u120 120),Z3498,Z971⟩⟩,⟨⟨Z184,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2406 u15 15),Z3895⟩,⟨(R u79 Z544 79),Z1546,(R u100 Z2687 100),Z4122⟩,⟨Z795,(R u101 Z1895 101),Z3211,Z795⟩,⟨Z1038,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3560,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1104 85),Z2332,Z3661⟩,⟨Z403,(R u123 Z1385 123),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3936 u56 56) u120 120)⟩,⟨Z612,(R u32 Z1620 32),(R (R Z2830 u53 53) u56 56),Z4151⟩,⟨Z901,(R u37 Z1959 37),Z3321,Z901⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1143 21),Z2354,Z3746⟩,⟨Z495,(R u21 Z1458 21),(R (R Z2562 u58 58) u178 178),Z4017⟩,⟨Z687,Z1758,(R u123 (R u121 Z3036 121) 123),Z687⟩,⟨Z945,Z2011,Z3428,Z945⟩⟩,⟨⟨(R Z163 u36 36),(R u32 Z1196 32),Z2374,Z3817⟩,⟨Z520,(R u32 Z1515 32),(R (R Z2615 u59 59) u179 179),Z4057⟩,⟨(R u79 Z771 79),(R (R u100 Z1865 100) u108 108),Z3168,(R u79 Z771 79)⟩,⟨(R Z988 u81 81),(R u57 Z2076 57),Z3506,(R Z988 u81 81)⟩⟩,⟨⟨(R Z270 u5 5),Z1326,(R u79 Z2412 79),Z3907⟩,⟨Z548,(R u32 Z1554 32),(R Z2695 u120 120),Z4126⟩,⟨(R u79 Z804 79),(R u37 Z1907 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 Z804 79)⟩,⟨(R u21 Z1044 21),Z2188,Z3603,(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1066 85),(R (R Z2218 u105 105) u108 108),Z3632⟩,⟨(R Z298 u69 69),(R Z1340 u122 122),(R u79 Z2418 79),Z3915⟩,⟨(R u79 Z557 79),Z1566,(R (R Z2775 u53 53) u56 56),Z4133⟩,⟨(R u79 Z812 79),(R u37 Z1913 37),Z3293,(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1109 85),Z2341,Z3670⟩,⟨(R u1 Z420 1),Z1428,(R Z2484 u108 108),Z3944⟩,⟨(R Z617 u108 108),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u57 Z2923 57),(R (R Z4164 u56 56) u120 120)⟩,⟨Z923,(R u37 Z1971 37),Z3327,Z923⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1158 85),Z2361,Z3753⟩,⟨Z500,Z1500,(R (R Z2588 u113 113) u122 122),Z4033⟩,⟨Z705,(R (R Z1787 u33 33) u36 36),(R u123 (R u121 Z3041 121) 123),Z705⟩,⟨(R Z959 u17 17),(R u100 Z2042 100),Z3447,(R Z959 u17 17)⟩⟩,⟨⟨(R u100 Z176 100),(R u57 Z1245 57),Z2385,Z3854⟩,⟨(R Z533 u15 15),Z1525,Z2647,Z4064⟩,⟨Z777,(R (R u100 Z1870 100) u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190),Z777⟩,⟨Z1001,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3524,Z1001⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1078 21),(R u37 Z2290 37),Z3639⟩,⟨(R u79 Z335 79),Z1355,(R u79 Z2428 79),Z3922⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u79 Z1595 79),Z2797,Z4139⟩,⟨Z883,(R u101 Z1934 101),(R (R Z3314 u96 96) u120 120),Z883⟩⟩,⟨⟨Z88,Z1129,Z2345,Z3694⟩,⟨(R u65 Z437 65),Z1436,(R u57 Z2490 57),Z3952⟩,⟨(R u79 Z645 79),(R (R Z1734 u33 33) u36 36),(R u57 Z2927 57),(R u79 Z645 79)⟩,⟨Z929,(R Z1983 u167 167),Z3353,Z929⟩⟩,⟨⟨Z139,(R u85 Z1171 85),Z2367,Z3769⟩,⟨Z504,Z1506,Z2594,(R (R Z4046 u56 56) u120 120)⟩,⟨Z719,(R u100 Z1798 100),(R u57 Z3111 57),Z719⟩,⟨Z968,(R u100 Z2050 100),Z3491,Z968⟩⟩,⟨⟨Z181,(R Z1256 u17 17),Z2394,Z3870⟩,⟨Z541,Z1543,Z2662,Z4117⟩,⟨(R u32 Z791 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3207 u122 122) u125 125),(R u32 Z791 32)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2161,Z3550,(R (R Z1015 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1083 21),(R (R Z2325 u105 105) u125 125),Z3645⟩,⟨Z370,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3931⟩,⟨Z599,(R u32 Z1608 32),Z2823,Z4145⟩,⟨Z898,(R u101 Z1940 101),Z3318,Z898⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1140 21),Z2351,Z3742⟩,⟨Z489,(R u21 Z1449 21),Z2551,Z3958⟩,⟨(R u79 Z660 79),(R u100 Z1752 100),(R u123 (R u121 Z3027 121) 123),(R u79 Z660 79)⟩,⟨Z941,(R u101 Z1997 101),Z3380,Z941⟩⟩,⟨⟨Z152,(R u32 Z1190 32),Z2371,Z3811⟩,⟨Z512,(R u32 Z1512 32),Z2607,Z4054⟩,⟨(R u79 Z761 79),(R Z1817 u97 97),(R Z3129 u53 53),(R u79 Z761 79)⟩,⟨Z972,(R u57 Z2067 57),Z3500,Z972⟩⟩,⟨⟨(R u100 Z185 100),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2408 u15 15),Z3896⟩,⟨(R u79 Z545 79),(R Z1547 u96 96),Z2688,Z4123⟩,⟨(R u32 Z796 32),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3227,(R u32 Z796 32)⟩,⟨Z1039,(R (R Z2168 u105 105) u122 122),Z3598,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1105 85),Z2333,Z3663⟩,⟨Z404,(R Z1388 u89 89),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3937⟩,⟨(R Z613 u108 108),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2849,Z4152⟩,⟨Z903,(R u37 Z1960 37),Z3322,Z903⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1144 21),Z2355,Z3747⟩,⟨Z496,(R u21 Z1461 21),(R (R Z2563 u58 58) u178 178),Z4018⟩,⟨(R (R Z692 u10 10) u142 142),(R Z1763 u97 97),(R u123 (R u121 Z3037 121) 123),(R (R Z692 u10 10) u142 142)⟩,⟨Z946,Z2020,Z3430,Z946⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1199 32),Z2375,Z3820⟩,⟨Z521,(R u32 Z1516 32),(R (R Z2616 u59 59) u179 179),Z4058⟩,⟨(R u79 Z772 79),(R (R u100 Z1866 100) u108 108),Z3178,(R u79 Z772 79)⟩,⟨Z989,(R u57 Z2080 57),Z3517,Z989⟩⟩,⟨⟨Z284,(R (R Z1336 u89 89) u122 122),Z2413,Z3908⟩,⟨(R u79 Z550 79),(R u32 Z1557 32),Z2753,(R (R Z4129 u56 56) u120 120)⟩,⟨(R u79 Z805 79),(R u37 Z1908 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z805 79)⟩,⟨(R u21 Z1046 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3606,(R u21 Z1046 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
