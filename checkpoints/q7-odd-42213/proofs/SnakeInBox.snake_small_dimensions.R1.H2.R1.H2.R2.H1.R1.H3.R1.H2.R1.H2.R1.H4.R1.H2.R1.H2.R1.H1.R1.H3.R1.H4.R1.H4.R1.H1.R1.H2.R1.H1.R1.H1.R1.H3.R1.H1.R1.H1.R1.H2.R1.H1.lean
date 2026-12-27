import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2703233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548129792016) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 181425459019852) (lf 132507057627309)) (node (node (lf 92919001325701) (lf 125357211287616) (lf 92919001325701) (lf 92919001325701)) (lf 106114751733905) (lf 132505178595529) (lf 1876181)) (node (lf 118207768879251) (lf 68723839311925) (lf 8255152219) (lf 3211535)) (node (lf 15100813457) (lf 1613893) (lf 9445746397716005191888) (lf 3227975))) (node (node (node (lf 13221568645) (lf 1376296) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 15906513101) (lf 61029808201775)) (node (node (lf 9731956871) (lf 126458065109076) (lf 9731956871) (lf 9731956871)) (lf 3557179428) (lf 8855378520966094717072) (lf 68726725247036)) (node (lf 2147688470) (lf 69823350956087) (lf 12839492374438441861204) (lf 3293473)) (node (lf 125905692598437) (lf 117111478853765) (lf 59380406452260) (lf 3293523))) (node (node (node (lf 13355786375) (lf 109962437656616) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 6375989263) (lf 1144046262788145326)) (node (node (lf 1812127763) (lf 131956697071716) (lf 1812127763) (lf 1812127763)) (lf 101167352037526) (lf 52232641470535) (lf 141304359002337)) (node (lf 155037179535378) (lf 12953575599) (lf 69825498701903) (lf 3260715)) (node (lf 56628540137479) (lf 12027736550504451858438) (lf 1071984270166769830) (lf 3228003))) (node (node (node (lf 40134925950981) (lf 138550545711156) (lf 40134925950981) (lf 40134925950981)) (lf 62125695639569) (lf 53331750412305) (lf 9445818464107210014928)) (node (lf 954862087250813074) (lf 1531963) (lf 119311441764553) (lf 3227907)) (node (lf 999903581619568790) (lf 35738289143840) (lf 14967070935) (lf 3309885)) (node (lf 26940786663461) (lf 44535120453641) (lf 1080992019110232232) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 98966247473176) (lf 1106053) (lf 1106053)) (lf 483375) (lf 14631420108) (lf 1080994217999302828)) (node (node (lf 110511187435657) (lf 139650862661696) (lf 110511187435657) (lf 110511187435657)) (lf 8855234388183685070992) (lf 132505178595473) (lf 8389615707)) (node (lf 100615582834823) (lf 106115557187765) (lf 14967087323) (lf 3227927)) (node (lf 123708011454617) (lf 55531042054213) (lf 9445746397715736690848) (lf 3195211))) (node (node (node (lf 13221666949) (lf 1638472) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 13758931085) (lf 140203907735783)) (node (node (lf 13892706439) (lf 123159664394326) (lf 13892706439) (lf 13892706439)) (lf 1499191) (lf 6107619411) (lf 69827243532351)) (node (lf 88520954929301) (lf 11732417495893935570990) (lf 123709890978005) (lf 3227941)) (node (lf 99517413499013) (lf 954875284611965060) (lf 61029808365607) (lf 3277149))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 14966989007) (lf 62129856946225)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 101717107974297) (lf 51682885648454) (lf 141304358772929)) (node (lf 14698373275) (lf 140200551866551) (lf 12913288357932669026382) (lf 3211569)) (node (lf 10847144912193109417990) (lf 127008023060679) (lf 132506789404901) (lf 3195245))) (node (node (node (lf 40134926082057) (lf 116560447045686) (lf 40134926082057) (lf 40134926082057)) (lf 11216124826914795094032) (lf 44535388905489) (lf 9445818464106941382832)) (node (lf 30238247673875) (lf 8254890043) (lf 119311441666201) (lf 3293443)) (node (lf 35736342700049) (lf 141300197744829) (lf 17114587351) (lf 3277119)) (node (lf 26391030841380) (lf 43985364631560) (lf 62129722662989) (lf 83572547584016)))) (node (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 7315529805) (lf 69826572574823)) (node (node (lf 147335631970308) (lf 125357748158536) (lf 147335631970308) (lf 147335631970308)) (lf 3959873587) (lf 132506252353741) (lf 13946306041455445753914)) (node (lf 14429642899) (lf 139101174472885) (lf 53332555817045) (lf 3162395)) (node (lf 55528894308389) (lf 46734412128261) (lf 1876069) (lf 3342667))) (node (node (node (lf 1543577607) (lf 1867876) (lf 1543577607) (lf 1543577607)) (lf 3154436111) (lf 1695823) (lf 140203907735727)) (node (node (lf 44533509529617) (lf 138552827412566) (lf 44533509529617) (lf 44533509529617)) (lf 34088551858214) (lf 1744981) (lf 69827176415294)) (node (lf 6789122479188201341064) (lf 11732696719620923899950) (lf 139103322218701) (lf 3211559)) (node (lf 30239724216359) (lf 56630151028807) (lf 60480052543526) (lf 3211615))) (node (node (node (lf 40133315338247) (lf 105565196386356) (lf 40133315338247) (lf 40133315338247)) (lf 35737416622121) (lf 13893165199) (lf 62129789829168)) (node (node (lf 99516071190675) (lf 139654889193596) (lf 99516071190675) (lf 99516071190675)) (lf 106115288703145) (lf 122610110881943) (lf 141303419248833)) (node (lf 12819112087) (lf 17114325175) (lf 15101321435) (lf 3326257)) (node (lf 100616656707719) (lf 118211393151111) (lf 132506789404841) (lf 3162479))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 106114751783057) (lf 53331750363153) (lf 1007667)) (node (lf 47832447000599) (lf 4501284810151336230938) (lf 123709622395033) (lf 3178761)) (node (lf 1297071879269580816) (lf 141300197728417) (lf 53332690051105) (lf 3178821)) (node (lf 101716168335525) (lf 7969930299079227113608) (lf 1639371844329701452) (lf 105562780467216)))) (node (node (node (node (lf 4630814725) (lf 126454038577176) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 6241755149) (lf 69826572574767)) (node (node (lf 112159850864772) (lf 139651399532616) (lf 112159850864772) (lf 112159850864772)) (lf 1482805) (lf 123709085524113) (lf 68726792364093)) (node (lf 14429905047) (lf 1564735) (lf 68725987057749) (lf 3326235)) (node (lf 1315106069458231300) (lf 11953940565911115702276) (lf 59930162274341) (lf 3293521))) (node (node (node (lf 4764917767) (lf 2080894) (lf 4764917767) (lf 4764917767)) (lf 4058562945784431820814) (lf 6375989319) (lf 140203773255855)) (node (node (lf 6493974569610265067656) (lf 131956428636256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101717107859607) (lf 6174711876) (lf 140754602934462)) (node (lf 7969822190145161576584) (lf 140200686117051) (lf 53332690034775) (lf 3326247)) (node (lf 56628540153895) (lf 56630687948871) (lf 128108608413863) (lf 3318163))) (node (node (node (lf 13745036271621) (lf 123157382692916) (lf 13745036271621) (lf 13745036271621)) (lf 62126769446959) (lf 1712209) (lf 132507192107185)) (node (lf 117108257235077) (lf 864792845495992488) (lf 118761685827734) (lf 1157563658807279808)) (node (lf 12819062927) (lf 35738356260897) (lf 140202833862863) (lf 3178813)) (node (lf 819750800968704134) (lf 1035945575865442438) (lf 128108474212521) (lf 3309935))) (node (node (node (lf 110512261111943) (lf 109964048269376) (lf 110512261111943) (lf 110512261111943)) (lf 97318390276241) (lf 101553901283135817486237712) (lf 67076786634802)) (node (lf 10256777027746147745798) (lf 1548349) (lf 1008925627771322520) (lf 3326217)) (node (lf 10805780625) (lf 9445602264933595545760) (lf 53332622934048) (lf 3293509)) (node (lf 97318121808009) (lf 8560262142083443753096) (lf 132507057823949) (lf 123154966773776))))) (node (node (node (node (node (lf 155653) (lf 139647641436176) (lf 155653) (lf 155653)) (lf 8560118005452542083208) (lf 1695949) (lf 139104127590605)) (node (node (lf 110511187370117) (lf 126456722931776) (lf 110511187370117) (lf 110511187370117)) (lf 132504104607913) (lf 114912858284177) (lf 1876149)) (node (lf 10268893319) (lf 1423172670715281460) (lf 6376087635) (lf 3260687)) (node (lf 15101075617) (lf 46734412161093) (lf 8302034753247350751392) (lf 3293511))) (node (node (node (lf 10000375941) (lf 1474612) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 14027432077) (lf 13503521126143398363182)) (node (node (lf 11745239183) (lf 131955623329876) (lf 11745239183) (lf 11745239183)) (lf 4026966052) (lf 5839167571) (lf 1153060608667254972)) (node (lf 1677901832) (lf 69823350956079) (lf 12839492374438441861196) (lf 3326241)) (node (lf 99517145063557) (lf 125907571875973) (lf 1062977070777794724) (lf 3178845))) (node (node (node (lf 11208351879) (lf 116559507521576) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 7449731087) (lf 1144045712428351662)) (node (node (lf 3422740499) (lf 138553766936676) (lf 3422740499) (lf 3422740499)) (lf 104465886920854) (lf 52232641470487) (lf 141304359002305)) (node (lf 155037179789339) (lf 140200686117039) (lf 69825364451415) (lf 3309867)) (node (lf 10846928735012546469894) (lf 12027736550504854511622) (lf 127558852591782) (lf 3309923))) (node (node (node (lf 22541666230281) (lf 139650057355316) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446929) (lf 62127843434513) (lf 9445818464107210014896)) (node (lf 954862087049461892) (lf 4228358203) (lf 119311441764505) (lf 3252619)) (node (lf 999903581619536014) (lf 35738289045536) (lf 17114587355) (lf 3326269)) (node (lf 22542605918217) (lf 44535120437257) (lf 1080992018976014504) (lf 3277179)))) (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (lf 19998916654) (lf 1679437) (lf 1135039063399170220)) (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (lf 3691421747) (lf 123709085556937) (lf 8389615675)) (node (lf 118207768879239) (lf 139101174472891) (lf 14832853147) (lf 3277079)) (node (lf 123708011454609) (lf 46734143692805) (lf 9445746396616225063072) (lf 3244363))) (node (node (node (lf 13221798021) (lf 1736788) (lf 13221798021) (lf 13221798021)) (lf 3288719375) (lf 14832738445) (lf 132507192058063)) (node (node (lf 927837190414786694) (lf 125358687682646) (lf 927837190414786694) (lf 927837190414786694)) (lf 34638307680279) (lf 5839151123) (lf 69826438225983)) (node (lf 101715631349911) (lf 96114251527134608856891438) (lf 139103322218715) (lf 3309861)) (node (lf 125905692565637) (lf 1026937276964839556) (lf 56631493189671) (lf 3293533))) (node (node (node (lf 13356032135) (lf 138549740404776) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 16040730831) (lf 62129856716849)) (node (node (lf 10403094675) (lf 139653412798566) (lf 10403094675) (lf 10403094675)) (lf 106115288719529) (lf 51682885648406) (lf 141304224686305)) (node (lf 119859250946194) (lf 17114325179) (lf 12913288357382577635406) (lf 3244337)) (node (lf 100617059377319) (lf 118210990497927) (lf 128108608659657) (lf 3244397))) (node (node (node (lf 79790579942186610048679940) (lf 117659958689846) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11216124835161333678096) (lf 62128917192781) (lf 9445818463007429755056)) (node (lf 47830433718291) (lf 4228341811) (lf 123709622493385) (lf 3318163)) (node (lf 53328528744465) (lf 106115691389105) (lf 17114587343) (lf 3309887)) (node (lf 22542538801160) (lf 43985364615176) (lf 68727060930637) (lf 1179664)))) (node (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (lf 12483674284) (lf 6241755205) (lf 62129856897103)) (node (node (lf 147339658526733) (lf 126457259802696) (lf 147339658526733) (lf 147339658526733)) (lf 3691405331) (lf 123709085556881) (lf 2072701)) (node (lf 118209782145171) (lf 139101174472877) (lf 68725987057755) (lf 3195163)) (node (lf 55528088969221) (lf 55531042021381) (lf 59930162520133) (lf 3178833))) (node (node (node (lf 2617319431) (lf 1884262) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 5436465223) (lf 140203773452495)) (node (node (lf 2951623176328392572936) (lf 139652339056726) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 34088551858198) (lf 50583239802948) (lf 69826371108926)) (node (lf 7969714099905612644488) (lf 11732696719070832541742) (lf 1008927827197329612) (lf 3227943)) (node (lf 25841275035655) (lf 56630687899719) (lf 56631426072614) (lf 3244383))) (node (node (node (lf 22541666164743) (lf 109963242962996) (lf 22541666164743) (lf 22541666164743)) (lf 26941189333009) (lf 16040845519) (lf 508967238280806448)) (node (lf 117108257235091) (lf 106115288703129) (lf 122060287959238) (lf 1157564759124345056)) (node (lf 14966595735) (lf 17114325167) (lf 123710025162959) (lf 3227955)) (node (lf 127005875314855) (lf 127008023044231) (lf 128108608430249) (lf 3211631))) (node (node (node (lf 110510650499207) (lf 131953610063926) (lf 110510650499207) (lf 110510650499207)) (lf 132504104607919) (lf 62127843385361) (lf 811091)) (node (lf 47832446984211) (lf 12819341499) (lf 1008925627905638600) (lf 3211529)) (node (lf 1297089471455625232) (lf 141300197630113) (lf 53332689952801) (lf 3195205)) (node (lf 101716705222823) (lf 8560226109437932765320) (lf 1639378441600868428) (lf 109960827043856)))) (node (node (node (node (lf 306264566675865605) (lf 131951596797976) (lf 306264566675865605) (lf 306264566675865605)) (lf 12684992677) (lf 3984911095072614285324) (lf 62129856700463)) (node (node (lf 112161729937549) (lf 117661971955796) (lf 112161729937549) (lf 112161729937549)) (lf 33538661834789) (lf 132505178546321) (lf 68727664902236)) (node (lf 118209782145159) (lf 35738356244535) (lf 68725987057741) (lf 3178785)) (node (lf 1315106070263537668) (lf 117111747322053) (lf 59380406698052) (lf 3162451))) (node (node (node (lf 4765048839) (lf 98967321215016) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 7449731143) (lf 1144046262788341966)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 855785096552431766) (lf 121510330671253) (lf 1153061708313116862)) (node (lf 7969822190145161560200) (lf 106115691372719) (lf 69825498701915) (lf 3162411)) (node (lf 56627600613383) (lf 56630687883271) (lf 131407143297191) (lf 3342687))) (node (node (node (lf 40133315338245) (lf 125356405981236) (lf 40133315338245) (lf 40133315338245)) (lf 62125695688721) (lf 53331750412361) (lf 141303419363537)) (node (lf 117110136316053) (lf 864792845495992472) (lf 999917878962077846) (lf 3162371)) (node (lf 14966841499) (lf 35738356162593) (lf 15101321423) (lf 3195197)) (node (lf 1035923583082487942) (lf 1646665) (lf 132506789159081) (lf 3342703))) (node (node (node (lf 84122371432581) (lf 116561118134336) (lf 84122371432581) (lf 84122371432581)) (lf 132503030833321) (lf 101553901350691461298487312) (lf 2072805)) (node (lf 10256777044238822162438) (lf 35738222026805) (lf 1794139) (lf 3178765)) (node (lf 12953329817) (lf 9445602264933595480224) (lf 53332622835744) (lf 3342661)) (node (lf 101716168319113) (lf 647245) (lf 132507057823917) (lf 125353990062096))))) (node (node (node (node (node (lf 155655) (lf 1245208) (lf 155655) (lf 155655)) (lf 8560118009301034123400) (lf 1794253) (lf 139104127590573)) (node (node (lf 110512261111941) (lf 131954281152576) (lf 110512261111941) (lf 110512261111941)) (lf 132503030800529) (lf 132506252353743) (lf 1745077)) (node (lf 12282175639) (lf 1423205656265465914) (lf 8255168603) (lf 3162391)) (node (lf 106113677861009) (lf 55530505183301) (lf 9445746397716005191840) (lf 3342663))) (node (node (node (lf 13221601413) (lf 1490998) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 14832738501) (lf 13503584177088541343790)) (node (node (lf 13892722831) (lf 138552693194836) (lf 13892722831) (lf 13892722831)) (lf 103915996881045) (lf 6107603027) (lf 2089087)) (node (lf 17593863946248) (lf 69823216705591) (lf 12839492372788973043788) (lf 3178789)) (node (lf 125906229469349) (lf 117111747289221) (lf 1892455) (lf 3195229))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 4058707078566841466894) (lf 1974385)) (node (node (lf 5570224147) (lf 139653278580836) (lf 5570224147) (lf 5570224147)) (lf 106115288719541) (lf 47834326425623) (lf 141304358904033)) (node (lf 12550627475) (lf 17114341567) (lf 69825364418639) (lf 3326251)) (node (lf 10847144907794660253702) (lf 118211393167559) (lf 1071984270166769830) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 105565330604086) (lf 40133852274697) (lf 40133852274697)) (lf 11215908654132681310224) (lf 53331750395977) (lf 8892402629997261095088)) (node (lf 954862087250813060) (lf 4094124083) (lf 123709622509769) (lf 3260675)) (node (lf 999903581216882830) (lf 35738154827808) (lf 140202699579599) (lf 3162431)) (node (lf 26940786663433) (lf 43985364631620) (lf 1941613) (lf 3309947)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 5436448837) (lf 1135037413527748780)) (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 3959857203) (lf 132505178579145) (lf 8523833435)) (node (lf 118209782161559) (lf 139100906021045) (lf 122060556427418) (lf 3293463)) (node (lf 1351717) (lf 55530236715013) (lf 6913040483) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 1753174) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 15906480269) (lf 132507192058031)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 30239992635415) (lf 6107586579) (lf 69827176546398)) (node (lf 119307280507017) (lf 11732696719620923932726) (lf 123709890928845) (lf 3326245)) (node (lf 810742502202318980) (lf 1630279) (lf 61029808136231) (lf 3342685))) (node (node (node (lf 7305658333200028598407) (lf 139649252048936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715618958) (lf 14966972615) (lf 62129722499121)) (node (node (lf 10403111059) (lf 138554572243056) (lf 10403111059) (lf 10403111059)) (lf 106115288719513) (lf 47834259308566) (lf 141304224686273)) (node (lf 10805797015) (lf 12819292335) (lf 123710025195735) (lf 3260721)) (node (lf 96218610196615) (lf 127007083520135) (lf 128108608659625) (lf 3309933))) (node (node (node (lf 79791760533807327459983364) (lf 123157516910646) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751783081) (lf 53331750395921) (lf 1007715)) (node (lf 30238247673863) (lf 4228341787) (lf 123709622493337) (lf 3326211)) (node (lf 53330676293657) (lf 106115557105825) (lf 1843297) (lf 3326271)) (node (lf 26391030841352) (lf 128107132035271) (lf 68726792429645) (lf 98965710602256)))) (node (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 7315497029) (lf 62129856897071)) (node (node (lf 147339658502148) (lf 131954818023496) (lf 147339658502148) (lf 147339658502148)) (lf 3959840787) (lf 132505178579089) (lf 68727732019293)) (node (lf 12282159239) (lf 139100905971885) (lf 68725718605909) (lf 3277083)) (node (lf 55528894275589) (lf 11953868503918762827780) (lf 59930162520101) (lf 3211601))) (node (node (node (lf 4764803079) (lf 1966192) (lf 4764803079) (lf 4764803079)) (lf 4228243471) (lf 6376005711) (lf 140203773452463)) (node (node (lf 2951695233922430500872) (lf 125359358771296) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 30239925518358) (lf 6174711890) (lf 140754603065566)) (node (lf 7969822190145161576596) (lf 106115691405495) (lf 1135028616763703500) (lf 3260711)) (node (lf 56628003282983) (lf 47833655336967) (lf 60480052314150) (lf 3277151))) (node (node (node (lf 40133852209159) (lf 116560312827956) (lf 40133852209159) (lf 40133852209159)) (lf 62125695688745) (lf 16040714383) (lf 62129789599792)) (node (lf 117110136283283) (lf 101716973658265) (lf 999917878962077846) (lf 1157564759124345024)) (node (lf 14966841505) (lf 1581121) (lf 140202833862871) (lf 3309875)) (node (lf 127005875364007) (lf 963883583378350214) (lf 132506789388489) (lf 3244399))) (node (node (node (lf 92919001325703) (lf 138550679928886) (lf 92919001325703) (lf 92919001325703)) (lf 132503030849681) (lf 62128917192721) (lf 811059)) (node (lf 47832446984199) (lf 12819325083) (lf 1008925627905638552) (lf 3227913)) (node (lf 1297089473536073752) (lf 7121298999747529801888) (lf 53332555735073) (lf 3227973)) (node (lf 101716168335497) (lf 8560262138234951729288) (lf 1639378441399468108) (lf 116557896908816)))) (node (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 14027432133) (lf 69826438291535)) (node (node (lf 112161729912964) (lf 123159530176596) (lf 112161729912964) (lf 112161729912964)) (lf 32988906012708) (lf 132506252353681) (lf 68727664902204)) (node (lf 1253401) (lf 69823350956091) (lf 68725718556749) (lf 3211553)) (node (lf 99517413531813) (lf 125907840344261) (lf 59380406698020) (lf 3227987))) (node (node (node (lf 10134560903) (lf 100066832859176) (lf 10134560903) (lf 10134560903)) (lf 11879702671) (lf 5302181903) (lf 1144046262788341934)) (node (node (lf 7674638256168252850312) (lf 139653010145376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 104465954168998) (lf 990910679573102740) (lf 140203706269886)) (node (lf 1269787) (lf 12953575607) (lf 53332690001999) (lf 3195179)) (node (lf 30239724199943) (lf 12027664488512367419398) (lf 130857454854342) (lf 3162467))) (node (node (node (lf 22541666164741) (lf 126455917625396) (lf 22541666164741) (lf 22541666164741)) (lf 35737416572945) (lf 62127843434569) (lf 141303419347177)) (node (lf 117110136283269) (lf 833265998702641304) (lf 122060220711062) (lf 3187075)) (node (lf 855771900466610318) (lf 35738221944865) (lf 17114603743) (lf 3244349)) (node (lf 1035927981531652230) (lf 44535120453701) (lf 1080992019110461640) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 117660629778496) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 101553901350691461298454544) (lf 2072789)) (node (lf 10268893331) (lf 68723839311931) (lf 6376104027) (lf 3195149)) (node (lf 15100813465) (lf 9445602264933327044768) (lf 53332488618016) (lf 3162439)) (node (lf 6789194545579406164104) (lf 745549) (lf 139104396091597) (lf 126453501706256))))) (node (node (node (node (node (lf 141838207991812) (lf 92369177608216) (lf 141838207991812) (lf 141838207991812)) (lf 8560118009301034107016) (lf 1794255) (lf 1135039063399366828)) (node (node (lf 92919001391241) (lf 138551351017536) (lf 92919001391241) (lf 92919001391241)) (lf 132504104607889) (lf 123709085573265) (lf 8523849851)) (node (lf 14429659287) (lf 1423205656064114740) (lf 4501428942933745877018) (lf 3211543)) (node (lf 123705863905425) (lf 42336097181701) (lf 9445746397716005126304) (lf 3162443))) (node (node (node (lf 11074183301) (lf 1572928) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 15906480325) (lf 13503584176538181550126)) (node (node (lf 11745222791) (lf 139652204838996) (lf 11745222791) (lf 11745222791)) (lf 846777897163456660) (lf 5704933395) (lf 69827243663423)) (node (lf 2147688456) (lf 69823216672815) (lf 12839492374438441812044) (lf 3195173)) (node (lf 125905424130181) (lf 1026937276964864197) (lf 61029808365639) (lf 3244381))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (lf 12819226767) (lf 14027448519) (lf 62129856946257)) (node (node (lf 369322658980085779) (lf 131956831289446) (lf 369322658980085779) (lf 369322658980085779)) (lf 101717107974313) (lf 52232641372183) (lf 141304358904001)) (node (lf 14698111123) (lf 12819325111) (lf 12913153249393756520526) (lf 3178801)) (node (lf 10847144912192706764806) (lf 127007486189767) (lf 130857387475110) (lf 3178861))) (node (node (node (lf 40134926016521) (lf 109963377180726) (lf 40134926016521) (lf 40134926016521)) (lf 11216124835161333678120) (lf 62127843418185) (lf 9445818464107209818288)) (node (lf 1237015) (lf 4094124059) (lf 123709622509721) (lf 3285391)) (node (lf 1318945) (lf 106115691421857) (lf 14967038159) (lf 3211583)) (node (lf 26940786647049) (lf 40136872591368) (lf 68727060930661) (lf 3342715)))) (node (node (node (node (lf 9798992004) (lf 109961363914776) (lf 9798992004) (lf 9798992004)) (lf 1532077) (lf 6241787981) (lf 1957999)) (node (node (lf 7379454313395251101828) (lf 123158724870216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3557187603) (lf 114912724066449) (lf 8523833403)) (node (lf 12282159251) (lf 106115557138605) (lf 1810525) (lf 3326231)) (node (lf 29139809902597) (lf 55531042086981) (lf 194620404039779) (lf 3293515))) (node (node (node (lf 1105927) (lf 1835104) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 8707854109071898083468) (lf 140203907735759)) (node (node (lf 26940249612297) (lf 131955757547606) (lf 26940249612297) (lf 26940249612297)) (lf 34638307581975) (lf 12470404365078758055954) (lf 69827176546366)) (node (lf 119307280490633) (lf 11732696719620923932718) (lf 139103322218709) (lf 3162407)) (node (lf 1368103) (lf 47834058006599) (lf 60480052543558) (lf 3162463))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 16040714439) (lf 62129789829200)) (node (node (lf 84672462880915) (lf 139654083887216) (lf 84672462880915) (lf 84672462880915)) (lf 101717107875993) (lf 51682885550102) (lf 141304224555201)) (node (lf 14966595739) (lf 140200551833775) (lf 140202833862875) (lf 3309873)) (node (lf 127005338443943) (lf 127008023109831) (lf 132506789404873) (lf 3342701))) (node (node (node (lf 79791760605864921497911300) (lf 125356540198966) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030849705) (lf 62128917192777) (lf 1007699)) (node (lf 47830433718279) (lf 8254906427) (lf 119311307448473) (lf 3350935)) (node (lf 53330676293649) (lf 141300197728433) (lf 53332690051153) (lf 3350935)) (node (lf 26391030824968) (lf 8560262142083443769540) (lf 1639378441600868452) (lf 100065222246416)))) (node (node (node (node (lf 2483134469) (lf 125354526933016) (lf 2483134469) (lf 2483134469)) (lf 11879686285) (lf 7315628109) (lf 69826572574799)) (node (node (lf 94567664820356) (lf 138551887888456) (lf 94567664820356) (lf 94567664820356)) (lf 11289668611578937106450) (lf 132506252353737) (lf 68727731888189)) (node (lf 14429642887) (lf 1135012671898730668) (lf 53332555767885) (lf 3293467)) (node (lf 1315079681179164676) (lf 11953940561512800755716) (lf 55531981545509) (lf 3260753))) (node (node (node (lf 2617434119) (lf 2064508) (lf 2617434119) (lf 2617434119)) (lf 7449600047) (lf 7449747535) (lf 131407143362735)) (node (node (lf 2951695242168969052172) (lf 126458870415456) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 34088551759894) (lf 5704925252) (lf 140754603065534)) (node (lf 7969822186296669536392) (lf 12953575611) (lf 1826911) (lf 3309863)) (node (lf 30239321546759) (lf 56629748359175) (lf 131407277777063) (lf 3293535))) (node (node (node (lf 40134925950983) (lf 117659824472116) (lf 40134925950983) (lf 40134925950983)) (lf 35737416622097) (lf 8781650092566125265038) (lf 62129655382064)) (node (lf 99516071190661) (lf 106115288604825) (lf 122060287959190) (lf 1157564759124213952)) (node (lf 12819062935) (lf 35738356260913) (lf 15101321431) (lf 3326259)) (node (lf 127005875298439) (lf 1035941177416278150) (lf 132506789388457) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 139650191573046) (lf 110511187370119) (lf 110511187370119)) (lf 106114751766697) (lf 101553310987325458780586000) (lf 679987)) (node (lf 10256632912558071889926) (lf 104466222637210) (lf 977398781112287384) (lf 3293449)) (node (lf 1297089473536073744) (lf 9445602264933595545776) (lf 53332622934096) (lf 3260741)) (node (lf 128105521160359) (lf 8560262142083443769480) (lf 139104396091621) (lf 117657408552976)))) (node (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 14832771277) (lf 69826438291503)) (node (node (lf 1216014783430647814) (lf 125358553464916) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4026966066) (lf 8855446076609906966728) (lf 68727664771132)) (node (lf 18143619768329) (lf 35738356211759) (lf 12839366271999406669900) (lf 3244321)) (node (lf 95119098552453) (lf 112713432342661) (lf 55531914428452) (lf 3277139))) (node (node (node (lf 11208302727) (lf 105564391079976) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 7449862223) (lf 1080995317645164718)) (node (node (lf 1204243) (lf 126459138850916) (lf 1204243) (lf 1204243)) (lf 104465954168982) (lf 1761367) (lf 141304359002353)) (node (lf 155035032051730) (lf 140200686117047) (lf 69825498701911) (lf 3244331)) (node (lf 56628540203047) (lf 12027736546106405347334) (lf 130857454854310) (lf 3195235))) (node (node (node (lf 40133852209157) (lf 131953475846196) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446953) (lf 62128917192783) (lf 132507057660081)) (node (lf 810731505810817156) (lf 864792845361676440) (lf 123709622509781) (lf 3195139)) (node (lf 999887088542466190) (lf 35738289143856) (lf 140202699612375) (lf 3277117)) (node (lf 1384489) (lf 40136939708425) (lf 1080992019110461608) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 123158187999296) (lf 110510650499205) (lf 110510650499205)) (lf 132504104607917) (lf 123709085573321) (lf 2072757)) (node (lf 100615582834835) (lf 68723570860085) (lf 6241869907) (lf 3244301)) (node (lf 12953329809) (lf 9445602263833815416992) (lf 141302345441441) (lf 3211591)) (node (lf 8560118009301034123428) (lf 745551) (lf 139104396091565) (lf 131951059927056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1322469c3b30991 0x1ac246ac3b90a7a 0x128c26548d78d0e 0x1a6c33784b291b3) (w 0xce41a1821291b7 0x237633786b08673 0x134a46fc28b053d 0x19d415a48e18aca)) (q (w 0xecc26748e38b66 0x14c02e800691cb 0xc9c0d882b091cf 0x1c9439f81990416) (w 0x1b6c37086dd0dc6 0x3c409048e9800e 0x23b630886ae91d7 0x1022477c6710565))) (q (q (w 0x132a478c55b0aa2 0xa2c15948f38cee 0x23de25184b491eb 0x1a7a47cc10709ad) (w 0x40c00748fb8d0e 0xf1426a48fd81fa 0x1f5c39a48ff8aa6 0x22ec0c188868e6b)) (q (w 0x240e0be81389203 0x241616a82d3107d 0xcde19b83410425 0x16ba483c17b0271) (w 0xb5c48349098b1a 0x24363f087889217 0x243e2ae86c90b09 0x135a488c3530425)))) (q (q (q (w 0x13a445449138ad2 0x13c44464915911e 0x21fa48ac91509ce 0x4e40be88471216) (w 0x245e1a882ba9217 0xafa48cc6730b3d 0x1764440491b86a2 0x219248ec83f10f2)) (q (w 0x20f248fc83f059e 0x247e48f82cd05ae 0x202c40382cb1019 0xf242e14921923e) (w 0x222448d88649247 0x249e1e484d8924b 0xa82494c6870d59 0x155c26b492b8516))) (q (q (w 0x24be33786ac925b 0xb4440649318992 0x21fa499c905100e 0x22f249ac87909e2) (w 0x1aba49bc89909e2 0xf2c26d49398d0e 0x24ee19086b089b7 0x1c4a373c6e70e05)) (q (w 0x241c41347038fc2 0x208c06d882a8e27 0x24fe38380f8927b 0x20824a0c2770425) (w 0x2516413894385ae 0xac24a3c0131255 0x12f211ac2350462 0x125c2c549498736))))) (q (q (q (q (w 0x253618c83629297 0x253e41484f1105d 0x254644580db10a5 0x1c324a9c5f70d45) (w 0xb5c41d46eb8dd6 0x2152386c90510a2 0x1e3a482c67f0cfa 0x82c20087430f72)) (q (w 0x10f4221893092ab 0x24c61418376887b 0xafa4abc3cb001d 0xd141be49598632) (w 0x1bbc3a2495b82f6 0x74415d47458416 0x12da4afc33d12bb 0xd140b149618946))) (q (q (w 0x259633a859e92c7 0x1c2247cc56911f1 0xb3c42747098fba 0xb2441e49679076) (w 0x20924b3c96705aa 0xfda4b4c821059e 0x1c3a20ec3f5083a 0x17f4351470f8dde)) (q (w 0x25b6190836292d7 0x84a4b7c1cb0575 0xcf415f49718692 0x21640c4885092e7) (w 0x22740c4887a92eb 0x25e6141820692ef 0x1a8a4bdc58d0b3d 0x155c26a497d8bca)))) (q (q (q (w 0x260634686b092ff 0x4c20aec0cb02b9 0x14c42c0498382f6 0x261e33b84b6930b) (w 0x1aca3a1c7430415 0x109420449898c22 0x16242c5844d0a12 0x2636141837c9317)) (q (w 0x263e2ff827b0cd5 0x258e0c1855d12c5 0x264608480ff001d 0x4e24c9c0890265) (w 0xc8415849958112 0x26661318364932f 0x1f4a4cdc677053d 0x188c4cec401121a))) (q (q (w 0x26863ee86e0933f 0x84a4d1c0070e7e 0x1e2a186c30d062a 0xc5620080071342) (w 0x1e2a4d0c28b0539 0x14fc26449a58fba 0x26a614582b0934f 0x166a376c6ef0dd9)) (q (w 0x26ae25986ef8ce6 0x13224d6c19103d1 0x1a1c34d49af8946 0x26ce19089a89363) (w 0x21e24dac1910b3d 0xdea4dbc8810712 0x179c43949b985f2 0x11bc2be49bb90de)))))) (q (q (q (q (q (w 0x111c3008408937b 0x19824dfc6690cc6 0x198430686690432 0x270618083648c1b) (w 0x4924e1c0f1099d 0x11d42bd49c581ce 0x27261c484b2938f 0x1a4e5c66f0969)) (q (w 0x12d24e6c6e30dc2 0xf9a4e7c2a10cee 0xe2442d49d180d2 0xc0434f49d390a6) (w 0x275e3a287da93ab 0x219a4ecc0e70241 0x1a6a4edc86f0712 0x93c1b149dd882a))) (q (q (w 0x278623783e893bf 0xe2c44849e380d2 0x268c10549e58726 0x279e338829e9347) (w 0x82a4eac9d50602 0x19d4158473f8e7e 0x12d4337869a93d3 0x27b6336859a93d7)) (q (w 0x10024f7c167024d 0xc24109478b8f16 0x27ce337869e93e3 0xe241f249f58966) (w 0x27e612f89ac93ef 0x1fca4fdc9870541 0x239a4fec46f08ea 0x209a370c6e30dc2)))) (q (q (q (w 0x19c435846e382da 0x1b7436d800691cf 0x1b7607384ce8db7 0x15e24ffc5630d79) (w 0x3b40924a018a6e 0x188c18e89d69407 0x281635686b1046e 0xad2503c28b0569)) (q (w 0x1a6a504c4cd0cee 0xd4435e4a0b8bce 0x283e0c881ea941b 0x283a388c7df0e21) (w 0xd2c35e4a0f80d2 0x21940e9883e9423 0x32e065815e9427 0x2436200890d0f61))) (q (q (w 0x90c0554a158a96 0x285e046813a8487 0x27c250cc25d06c9 0x155c2c149f1861e) (w 0xa8433a859c9437 0x19a42108662943b 0x288603481ec943f 0x1334511c6730b5d)) (q (w 0xde413889f0944b 0x11cc1f44a2786fa 0x28ae05180bc9453 0x134a516c6110d59) (w 0x15342694a2f8aa6 0x28ce08984d89463 0x16de33385b70cd5 0xcfc51ac5550d71))))) (q (q (q (q (w 0x28e62ae86b8946f 0x16c251dc9b7096d 0x1f843b94a3d8b1a 0x249607389248ee7) (w 0x28fe024804b0581 0x1602520c18d054d 0x113c3204a438a6a 0x187430f8954948b)) (q (w 0x292633985b2948f 0x16ba525c27306f9 0x122c2c54a4d8cda 0xcda528c531149f) (w 0x294e1bc837f04fe 0x295625189d3096d 0x162252bc5570b11 0x1a7252cc4850aa6))) (q (q (w 0xeb42e34a5b8bce 0x297e07382c094bb 0x298609c801d0269 0xfaa531c50f0979) (w 0x299e0338a6588e6 0x27c419b823b06f9 0x9f419b4a69861e 0x932535c37906fe)) (q (w 0x29a419b82710146 0x936535830f13e2 0xcd419d827f0425 0x16ca534c37906fe) (w 0x1332536c58d0766 0x143c47d4a6f9492 0x29ce1d685b294e3 0xaf253ac3350425)))) (q (q (q (w 0x137c26b4a77867e 0x7400f82a694f3 0x28de3648a3694f7 0x29f61d98a490991) (w 0x170a53fc3b30999 0x18444944a818082 0x17862e385e09507 0x1352376c6ed000d)) (q (w 0x19c1f54a858a9a 0x2a2613989f0950f 0xb02545c4730cad 0xcec4f84a8d83ae) (w 0x16d2547c37f06fa 0x28405e4a918766 0x25c61a789709527 0xd3c35b82450579))) (q (q (w 0xafc12082c0869f 0x2a5e1e683f6952b 0xaea54cc55509ad 0x1acc54dc1af0632) (w 0x2a7e3088650953b 0x1af2520c2f91481 0x8ec15d4aa18c1e 0x2a964b882be9547)) (q (w 0xafa553c58d0b65 0x29422b4aa9867e 0x1fd413088a288af 0x125c2e783f69557) (w 0x60c19b837c955b 0xecc30885b4955f 0xc4c18582129563 0xcec551837c9567))))))) (q (q (q (q (q (q (w 0x2ad619e82ba9547 0x1dd255bc3cd1559 0xe5c4d2c401134a 0x2aee2f385eb1573) (w 0x29a255ec1051235 0xdfa547ca8f1512 0x1ae255fc30f04fe 0x230a560c2130696)) (q (w 0x90a561c8970712 0x139447f42438086 0x2b161628aa891ff 0x257a563c2c91579) (w 0x3c4492495f822a 0x29ae0bf8a6a924b 0x93221ec5450879 0x1ba4003424d82fe))) (q (q (w 0x1b7e36f80068dd3 0x82a003c6e5000d 0x1cf410546e58e76 0x82e3a0820a8e77) (w 0xa5a39ec753052d 0x1d5c14b47418eaa 0x1d4e3c38400852f 0x10023aac7890801)) (q (w 0x1e3c20047578f1a 0x10063c884008f0f 0x12ba3c4c7a1095d 0x1e7c257478d8f3a) (w 0x12be3cd84ae8f1f 0x163a3c8c7c10b1d 0x1efc2c7479b8f8a 0x1e7e3e1858e8f3b)))) (q (q (q (w 0x1a422c7c7bd0b1d 0x1f9c34847a18fc6 0x1a463f286908f7b 0x1c123b2c7df0ec9) (w 0x1f7c39747058fbe 0x1df63ef877c8e5f 0x1f423d7c7df0f5d 0x1f7c37247bf8fbe)) (q (w 0x1d4e3ef87528dcb 0x163a257c7df095d 0x1f8437e458f8fbe 0x1c9e3f087268dfb) (w 0x1e923adc7e10eb5 0x1f843e447a58fc2 0x1b7e3f086de8f83 0x1d5239dc7e10e75))) (q (q (w 0x1f843ce47558fc2 0x1bd63ee86f48f3b 0x1cca394c7dd0e51 0x1f743ba47338fba) (w 0x1e063ee87808eeb 0x1e3239ec7dd0e79 0x1f743c8478d8fba 0x1dde3eb87768f23)) (q (w 0x1e5a3a6c7d70e99 0x1f5c00347978fae 0x82e3eb820a800f 0x1bda3abc7d70ead) (w 0x1ee438b46f78f72 0x1c863dc87208e2f 0x1e0a3bcc7b90ef1 0x1ee43cc47838f72))))) (q (q (q (q (w 0x1eae3dc87aa8f33 0x1ba23dbc7b90f6d 0x1ee43c346e98f72 0x1e263dc87888f0f) (w 0x1cb23b6c76f0ed9 0x1dbc38c472d8ede 0x1ce63b787388e33 0x1d8a37cc76f0df1)) (q (w 0x1dbc39147638ede 0x1d463b787508e47 0x257a14bc76f052d 0x19d4150476f8596) (w 0x1f0e0c88a1c8f73 0x2ada3e2c1910b41 0xe8400747c980ee 0x1f5e18088368fa3))) (q (q (w 0x1f76147828d1345 0x1f7e151829f031e 0x175424b83a307f1 0x1f8e0e985c28fc3) (w 0x1f963088a9d1479 0x1f9e06980d9001d 0x257e24b85db07ed 0x167c50ec41512a9)) (q (w 0xed44e64a9d8b3a 0x2b2626584cf0956 0x2b2e46283891131 0x1ae2566c4850b01) (w 0x2b462b48acf868a 0x29d2569c1910539 0xdfc1bc827104fa 0x2b5619d837c94eb)))) (q (q (q (w 0x29d653a8ab304e2 0x2b5e52d867115a5 0x1a6a56cc16d1379 0xc5256dc59d0cda) (w 0xfaa56ec4a7094a 0x11ac2be4adf88de 0x2b8e171895495c3 0xa7a572c53709b9)) (q (w 0x279c34f4ae7930e 0x6d40dd89a295d3 0x1b943ac830695d7 0x9f4138821295db) (w 0x9f607489cc84e3 0x178a577c31906e9 0x2602578c5c70792 0x11ac2004af38a76))) (q (q (w 0x1a342834af588be 0x1a9e353867895ef 0x1ab257cc0c10281 0x2bf657a8afb8d1a) (w 0x193a57fc5730c96 0x1aac3c38b018bd2 0x2bfc2bb85410a76 0x2bfe19287450e86)) (q (w 0x2c0e2b9864b0d65 0x2c1609181e5056d 0x192c57a853b15f5 0x1aac580840095f7) (w 0x2bec2bd85410a76 0x1d1257dc3250e8a 0x2bd43578b078d1e 0x28f2325caf30c96)))))) (q (q (q (q (q (w 0x1c2c07d4b098372 0x1d9c1994b0b800e 0x3a418a4b0d8e76 0x6bc57885be961f) (w 0xa444d14af183be 0x2c460f582b10326 0x2284322860f15e1 0x79c2ce4af18372)) (q (w 0x3b407486751622 0x192457882b70562 0xd92578c255113e 0x4440674b1184be) (w 0x1e1c3e685f49627 0x2c5e20a84b8962b 0x1bb258cc0e90241 0x2c64093805d00a6))) (q (q (w 0x145c2a084009637 0x2c6c57a857d0af6 0x2c7614982b29637 0x4644b94b1f81d2) (w 0x19e2591c2c51643 0x6c439f4b258b26 0x2ca60b389d8964f 0x15e2595c5110965)) (q (w 0x7a2596c5110a76 0x1ae2597c5970392 0x8241984b318ad2 0x165c33c432d865a) (w 0xcf41a288768663 0x2cd633b82b29667 0x7ba59bcadd096d 0x145c5704b39809e)))) (q (q (q (w 0x45c088800e95c3 0x2cf63618ad09677 0x166c2ce81930729 0x1d4c3d18524967f) (w 0x16ca5a1c4fd1683 0xf144704b458372 0x2d262cc8656968f 0x1a423783eb03de)) (q (w 0x2d3633882b09697 0x185c347851712a9 0x2bcc35986b10aee 0x2d4607384d6969f) (w 0x1bb25a9c3c91065 0xfaa5aac2b7036e 0x1ae25abc0690712 0x1cc5494b598d86))) (q (q (w 0x2d6e1a2837a9527 0x2d763b6868f0651 0xafa5afc2c506e9 0x2c8c4124b61858a) (w 0x2b725b2c6e316c7 0x12d425c838f0726 0xcf45af4b6781da 0x5fc59187ee96bf)) (q (w 0x2c6e5968b1a96d3 0x9f25b5c43f0c9d 0x2dbe15a8b6d81da 0x64c5b782ab0245) (w 0x1a40934b6f83d6 0x2dce5a9882896e3 0x193a567c6c3159d 0x45c26d4b758c22))))) (q (q (q (q (w 0x136e28c89b0822f 0x2dde43488751376 0x2c142b8854116cd 0x2c0e5818255169e) (w 0x1aba5a7c5e70b35 0x1464343869b0c92 0x24e2581cb031186 0x2ddc58188a515e2)) (q (w 0xdfc1bd82c50632 0x1a94369824f02ce 0xdfa5b3c56d0c8a 0x19145bb82c516d2) (w 0x2bc43274b79849e 0x227c2f38afb0c96 0x2d9c5bc8b1b114a 0x1a94369825504c2))) (q (q (w 0x15f2325c56d0c8a 0xcf41be4afb8a32 0x9845b482c5049e 0x2de63438a5a96cf) (w 0x2dda5bdc8a5113e 0x2bfa5b3c64516ce 0x2c0c41b88310a32 0xbe45bd8b671636)) (q (w 0x1a9436982550c96 0x136a325c56d0c8a 0x221c440887b0bce 0xc0a26dc25f0c96) (w 0x2bfe372864b8eb2 0x2c0e350869b05d2 0x21bc58dc5e70a32 0x2ccc1ba82c510ea)))) (q (q (q (w 0x2bd25b3c29902ce 0x15f434482e90e8a 0x14645bbc6a10d36 0x2dee43a886f0bce) (w 0xdfc1ba833f0da5 0x179c28c8ada96fb 0xb145b48b7c96ff 0x984322856d16f6)) (q (w 0x93c12f825516ce 0x19fc26d882b0cfe 0x15f432686a096cf 0x2d9417c88370a32) (w 0x2d9e33f8b671056 0x14645b4c5e713d5 0x1a7c1718afe96f7 0x2c1658289cb1703))) (q (q (w 0x20dc5c1cb7b1061 0x1cfc5b782b0970b 0xba45b7c1e703c2 0x1a8434d8adb0ce2) (w 0x2e26550864e970f 0x15a41a28b870aea 0x2e1e44f85e704aa 0x19b43458b6f0b39)) (q (w 0x10fc5714b6f8ce2 0x9542bd864f15e2 0xac40f2812695c7 0x1d1414882e315e3) (w 0x2dbc52d8ae315ea 0x2e1c5bb851b0a26 0x229444f88a70bce 0x136c12a8b67170a)))))))) (q (q (q (q (q (q (q (w 0x2c6c43d44db8cfe 0x95426d88871102 0x136e33f829904be 0x1a2417487530c95) (w 0x1a8434d845f08d6 0x192e28c85e70cae 0xcbc571c20b0ed1 0x20c25b3c2e31637)) (q (w 0xd5414c88370c96 0x195421f857a970f 0x2e1a5c5caf50802 0x2cfa5c3c4db0cfe) (w 0x26963368689134a 0x82417188d70c4d 0x1f4c59f858d0606 0x1d4c3aa87630ee2))) (q (q (w 0x1a6c289856f15ea 0x117c23589a514b6 0x179c5a586570ca2 0xd545c388a5113e) (w 0x269626d867f0532 0x2cfe0b6864b1101 0x19441b1823716ed 0x20c428c85e70c96)) (q (w 0x192e14c8837167e 0x1d145bb85131715 0x194417e846b046e 0x5b41b283630cae) (w 0x229444f887b0bce 0x19fc26d89a50c96 0x1a7c3448a1489b7 0x1a1426d464b91f6)))) (q (q (q (w 0x2696148867889b7 0x1a7a59fc56709a9 0x1ba43954b4b8d16 0x136e26d882c96ef) (w 0x2e1e114822d0d5d 0x2e2e114822d0d65 0x199a5c6c67f106d 0x7aa5c7c6af0c1e)) (q (w 0x2e460298125006e 0x11e45c9c7550f29 0x2e5e1a886b8972b 0x1f043a44b998d7e) (w 0x10445cdc26b0be6 0x1d4c3e385f2973b 0x2e861c48828973f 0xdea5d1c05d03d5))) (q (q (w 0x2d345c34ba5866e 0x2d6a5a6c229044e 0x1d241354b5b8d8e 0x1b943a34ba78eaa) (w 0x134a5d5c26b1753 0xf142044bad8792 0x2ec60318126975f 0x49a5d9c4e109ad)) (q (w 0x1afc35a4bb583ce 0x21c443b8629176f 0x79415a4bb990e6 0x1740934bbb824a) (w 0x2efe35f86b8977b 0x1aba5e0c38d0dbd 0xcfc35c4bc38c46 0x16ca5e3c6c7178b))))) (q (q (q (q (w 0x44c0074bc98cea 0x1a144524bcb8236 0x17b45d34bcd8cfe 0x14ec2a0869b170e) (w 0x89c15b4bcf8d0e 0x2c165828bd18452 0x7ac3a4822704d5 0x12e41c985990dbe)) (q (w 0x2c1408f80e901da 0x5b414c8b6513d6 0x6c4e64b0582d6 0x164c2ca811f01da) (w 0x1bf433c82b30126 0x2c7c3a4874b05ca 0x2f4e5b3826b1756 0x3b4003819303d5))) (q (q (w 0x2c7c15b875f023e 0x82411482270606 0x192c344850317a6 0xac25eac5ed142a) (w 0x2dbc0f08bd78452 0x2dbe34d8adb0ce2 0x2f4c5b38b1f095d 0x2eac3a3868b0d3e)) (q (w 0x1d725ecc5ed04d6 0x1a7c0c98303139a 0x47c076867103d6 0x89c58f82b70562) (w 0x2f645edc2090452 0x2d945b78bd507fe 0x5b40b58b05179e 0xbf44aa4b6f8532)))) (q (q (q (w 0x23ec5c38bcf17ab 0x17b429d857d086a 0x2f3e5d886870d36 0x19e25eec73d0cf1) (w 0x136c5e74bdf8b1a 0x12944e48478979f 0x1e6434d854b0bda 0x1d1c3a7868b0f5e)) (q (w 0x1ebe21a826b1756 0x1d7c1c4879708f1 0x192c25283030966 0x1e5e2be8435142a) (w 0x2f862f6838f1355 0x15f43d782090f2d 0x1e6423c479797c2 0xbf425987430712))) (q (q (w 0x10d450a864b094a 0x2f8e17e8b4a8f5f 0x1e5c12887af0af9 0x11e23cbcbb117c2) (w 0x1a6c2f687af96e2 0x2eac3a7868b0f32 0x2f962be843504d6 0x11e43ca875b0605)) (q (w 0xa64325812700d2 0x5fc5ad464b886a 0x192e325857c96b7 0x17b420689ed0d35) (w 0x2f94104864a97cf 0x192e5b7857d17ce 0x10d43a187990f5d 0x9445f1857d17ce)))))) (q (q (q (q (q (w 0x20a2325cb6f0c96 0x14dc3d7c82b1766 0x18c238812501ce 0x15f45e787970c96) (w 0x2e3426d829916de 0x2e2c1718baa8c97 0x22223cbc8fb11ae 0xffc5ec4b6f8ad2)) (q (w 0x2c0c3a7879908f2 0x2f042cf4bcf84d6 0x12b415881e1036e 0x2f4c3aa8b670ce6) (w 0x1a2c148845b0d3e 0x2c0c5d58bcf0e92 0x5ac0b68bdb04d6 0x1e5c5828b6517ce))) (q (q (w 0x15e42bb816d02d6 0x136c14c8b8d0c96 0x1e5e5dc88748c97 0x28f2582c0390b65) (w 0x2eea5dcc22d044e 0x1d2414886df01da 0x23225e0c26b1756 0x16342ce4bcf8c52)) (q (w 0x12e41c78adc97a7 0x10fc2d74bd9896a 0xe525f2c43917b7 0x1bb43bd812700d2) (w 0x2fae188883697d3 0x2cc2582c0371609 0x22244328bed86a2 0xdec1a2883897df)))) (q (q (q (w 0x2fc60b386e317d6 0x79c33a8b9d0b39 0x2fce0928bbb17a2 0x23425fac40d0729) (w 0xc641584bf78ad2 0x232c2e7892297f3 0x19a25fdc8cf1132 0x16342cd4bfd8c52)) (q (w 0x72403481ea97ff 0x1b6c5da8ba29803 0x19fc43a4ba38f8e 0x104c20b85a09807) (w 0x301e19486ae980b 0x19b43a88b8704d5 0x30145cf859d0802 0x150427e8571176a))) (q (q (w 0xb0a604c5711762 0x30045fa4c0b8232 0x1f6c28887730e72 0x10dc3118ba70fa6) (w 0x16843368bbd0d5a 0x2ed45c88bd30b3a 0x15ec2078b8b173a 0x192c6048b651762)) (q (w 0x3a436f4ba789b6 0x4943a48c0181da 0x30260f3819304d6 0x19d45de8b0f1775) (w 0x2e446028b9f0b3a 0x2cc20c8094961f 0x1b6c38086fb013e 0x49407680e90dbe))))) (q (q (q (q (w 0x2c3c0f381931812 0x15c42b784fd0a82 0x30040f381228833 0x1c060c9826b0e92) (w 0x2c3e15a81e50245 0x2c3c08f82af03d5 0x167433a866d0d62 0x5ac3808c051736)) (q (w 0x10dc3114701969a 0x2ef44e686ad0faa 0x16745c880e90cda 0x2e746048bf317a6) (w 0x1c042bd8bb1169a 0x136c5d38b4d0832 0x105c5cf44198c96 0x1f560b68bb48e03))) (q (q (w 0x1d5418e87d31785 0x16745e9866d12aa 0x1c043ea8b9b980a 0x192c26d84fd0a82) (w 0x1f3a5cec41904a2 0x2bca5d3c5f30e8a 0x1c065d38701063a 0x16745e9866d1409)) (q (w 0x2e9c2ce47018e02 0x1acc356831d0cda 0x1f542078701086e 0x192c26d8b9d0af6) (w 0x106620c825102da 0xc74380c68f0d61 0x1afc3618884973b 0x222436688ce974f)))) (q (q (q (w 0x13f450a4ba7974e 0x1d2460082b49777 0x2f0e5d5826b0522 0x233444386c711a1) (w 0x93c5f88ba7974e 0x2fba5f8c4db0832 0x2fce5d38c031646 0x1aea600c4170b35)) (q (w 0x23245fb8c098c52 0x2f02606c8cd11a2 0x167433a82b10452 0x18c0f28ba30be6) (w 0x484074812700ba 0x2ed45f98b91180a 0x136c325841917e2 0x2f0635f88349747))) (q (q (w 0x173c5f8c3c90b79 0x2c12607c62917e7 0xd446064c118b1a 0x15a43cb4c0d91a2) (w 0x1f545d14c1390ee 0x2eee6028bba8fab 0x16845fa85110ea9 0x1e543b987c10be6)) (q (w 0x2eec2bd8c0508f2 0xf2424d83f28ee7 0x226446588030b9e 0x2eee1c08bc1119e) (w 0x1f343d58525096e 0x2eec2d04bc18be6 0x225a5ddcc051782 0x233446888c9181e))))))) (q (q (q (q (q (q (w 0x19fc6064bbb9776 0x2a9c3cb8bbb9776 0x14dc21c8b0b018a 0x2eec609479787fe) (w 0x10cc5538b0b018a 0x1dcc1ff87970af6 0x49c027806903ca 0x5b412e81211722)) (q (w 0x192c26d87d5177a 0x10665d1816d0832 0x2bc23b9c6bf1661 0x167433a87430636) (w 0x1bb437487cf0be6 0x3a45de8c0504a2 0x10645da8b910242 0x2e8c0b6864b09b6))) (q (q (w 0x1e5e03483e88833 0x1ab23eac74704d5 0x2bc62a0857b086e 0x2d945d5832511ad) (w 0x1a1c5c3816b0ae2 0x1d1c5d8826a9747 0x146c5d18af10ea6 0x2e8e3438b870a26)) (q (w 0x1a645ddc31d06c1 0x2bc45da8b9b12aa 0x144c28d8ba302da 0xfaa5cdc687170e) (w 0x111434e83c10b32 0x1d7c3c284010606 0x3b400386ed0ce2 0x2f445dc8b1f0562)))) (q (q (q (w 0x824114822d0456 0x15d42b88b651786 0x144c28d829902d6 0x8ae0c981e103ce) (w 0x1a541e0c5950cf1 0x2ed64f6869c9747 0xfa25e0c56910ed 0x8ac0934bc388b6)) (q (w 0x5b4093422b83ce 0x3a115c1e70456 0x1a642d04bf58056 0x1dc4199839506c2) (w 0x168639d86e50ece 0x1b5c22c85b70585 0x15a42bd88cf1196 0x15b43d785371782))) (q (q (w 0xd8418c83550d26 0x1a742f28bdf05fa 0x30c2d082fd0d16 0x146c26d8b0b018a) (w 0x39c0b68b910a32 0x4840b68bbd16e2 0xc6c15845a182da 0x167c3a181e50cea)) (q (w 0x9445f486e9024e 0x16840908bbd01d2 0x93c0b682511722 0x8ac28c8b9b0a36) (w 0x168626d864b0832 0x1f522dbcb63104d 0x167c0f2867517ae 0x3a45f486db024e))))) (q (q (q (q (w 0x15a43d747d5977a 0x11c41f547af97f6 0x4845d887d496c7 0x1f5628c851b1722) (w 0x24c00d838d0f5d 0x9ac3a486fd0dbe 0x7ac0d782270372 0x39c08f80e901da)) (q (w 0x2eac1488b0e8037 0x1f540b5801b17a2 0x2e6c11585a10b6e 0x192c20c85190a36) (w 0x280a00dc83109b6 0x18a436c409380a6 0x7ba115c6b90d7a 0x249a20cc19300ba))) (q (q (w 0x37400744db89c2 0x16860d781ec81bb 0x2e322dbc6851055 0x1ebe2db864b8a32) (w 0x13523eac3190d61 0x14c5ec4b0f8a6e 0x103420889aa9723 0x2ef45c881269737)) (q (w 0x2e462be8579086a 0x2c3e07383ad161d 0x2e462db87af1721 0x2d925f4c5410d61) (w 0x1d7418182e30566 0x19bc253869f139a 0x14c08f84b50cee 0x2fee20c816d0532)))) (q (q (q (w 0x2c0c606c5990971 0x2d940f781ed0362 0x2e340b6829917f6 0x1ebc00d8b910b6e) (w 0x1ebe34786ae8037 0x20c2581c6c71071 0x104446d401b8036 0x1f342f84b65881a)) (q (w 0x1f6c3114b918f0e 0x304e28c857897f7 0x1a7a60ac41112a9 0x18a42df4c178d12) (w 0xbf45dd4c198b9e 0x306e12887429777 0x16fa60ec32306c5 0x30863168c1f83aa))) (q (q (w 0x137200dc01b1059 0x46c26c4c238792 0x1ae2613c3cb184b 0x2e744aa497192e2) (w 0x30ae25284b29853 0x1ada1a3c3470425 0x30b6363827f0672 0xdea617c38d07cd)) (q (w 0x16ca618c28702fe 0x6e42c68b090876 0x173c3148a1e9867 0x1b1c3148c2d186b) (w 0x30e62708bac986f 0xfda61dc3ad09a9 0x10d42bc4c3d8792 0x1ad41248ac0987f)))))) (q (q (q (q (q (w 0x6cc0f64c418d72 0x150429d87869887 0x150429d878a988b 0x152e27e854a988f) (w 0x2262595c4a51655 0x183c3594c498ad2 0x15842b384089897 0x313e08c891a989b)) (q (w 0x27c2628c5e70cad 0x29ac1268a270492 0x11b42be424d82fe 0x9fc139821288db) (w 0x314e238857a944f 0x39c62ac3ad09b9 0x316628c887498af 0x316e28c85e71355))) (q (q (w 0x1a6a62ec40d0b35 0xf2426a4c5f8d12 0x10741d583f498c3 0x35606a80dc98c7) (w 0x3761fb802107dd 0x18fa632c3ab07dd 0x92635c86b50492 0xada633c03d07e1)) (q (w 0xfc2634c4d501ce 0x1fe03f839f091e 0x123e1e5811b09a9 0x2d8a306c62f0c19) (w 0x10e42bd4b6380ca 0xd8a635c45b07ca 0xec45ed4c6d9772 0xe142f6859a98df)))) (q (q (q (w 0x2f965f2857a98e3 0x1f32639c03b0779 0x31de1cb8c758ef2 0x30fc2be4c798be2) (w 0xc7c0df82b0987f 0x31f60e082b498f7 0x1d0c39f86e916da 0x10dc21985ae98ff)) (q (w 0x3a5f2cbe51903 0x1f4c312407d80fa 0x32162af84d29907 0x16c2643c3930971) (w 0x1a7c33686bd0c1e 0x322e180869c9913 0x323637287c70be1 0x323e003870b01ed))) (q (q (w 0x1622648c32106c1 0x32562ad8c9388fe 0x34464bc077001d 0x4ea64cc1350272) (w 0x23a64dc08301ae 0x327609c80e3001a 0xdfc35182190511 0x2acc5138ad4993f)) (q (w 0x12e2650ca690616 0x179c5da4ca38712 0x18a46164bb58712 0x32961c483e6985b) (w 0x13642a9804107ad 0x41c4964ca789ae 0xfc540492d89ce 0x32a608684d69503))))) (q (q (q (q (w 0x3282655c6c30d6d 0x11bc2bd4ca18d9a 0x32be23a857c995b 0x16ba658c1030271) (w 0x3a659c6130762 0xce41bc4cb581fa 0x280265ccabf196f 0xecc1f24cbb82ce)) (q (w 0x32fe07388d8997b 0x330636d8771072d 0x234a661c43b077d 0x39c15d81af1492) (w 0xecc46b88e50632 0x331e28c88fa998b 0x1bb2664c6170d59 0x2b24665c0eb01de))) (q (q (w 0x1112564c78b0802 0x185c1d7843d887a 0x3336394878a888b 0x333e0bf827106e9) (w 0x19aa668c06514c9 0x1945144cd3892e 0x29d60c58a749453 0x15e266ac6ef096d)) (q (w 0x162266bc5130a72 0x336e2728cd9892e 0x337627e85030969 0x19e266fc0f10999) (w 0x5b40904ce18d0e 0x339631886ba99c7 0x339e35d824b02c5 0x33a624b84e50b01)))) (q (q (q (w 0x1ad2675c49d0b0d 0xba44d24ced8c52 0x33c627188f899df 0x1aea679c4850811) (w 0x33de3178cf58ab2 0x4d267cc28312b5 0x23409b4cfb82f6 0x33fe2ae86ba99fb)) (q (w 0x15ae317856b0d75 0x17f4632c0dd18c9 0x3406669849709ca 0x1362016c09b0059) (w 0x264a04dc4d7089a 0x21c098499382f2 0x9741b14d0382f2 0x341e343893a9a0b))) (q (q (w 0x135a684c1810b11 0x237a685c4d30092 0x1940924d0d8602 0x341e29f8d069a1f) (w 0xdd2688c16b138d 0x6242c24d13866e 0x155c08b4d158d9e 0x345e3088938822f)) (q (w 0x346608080d1019d 0x160a3f0c0830fc1 0x15342864d1b8ab6 0x112422586ba9a3b) (w 0x34861e485c49a3f 0xaca691c1890b11 0x349e1458d258642 0x1952684c55d1a11))))))))) (q (q (q (q (q (q (q (q (w 0x97c32a4d2988e6 0x34b6180829c9a57 0x168a697c4810cd1 0xf5c2694d31831a) (w 0x34d618c82c29a67 0xfe269bc56109ad 0x1dc09c4d39892e 0xb0a69ec1091a77)) (q (w 0x11642c34d3f86a2 0x350e36589529a83 0x18926a2c2cd1941 0x1f5415d4d478466) (w 0x35260e982c08fab 0x860108029026d 0x13c46a5c08d0271 0x353e39981c89a9b))) (q (q (w 0x34fa6a8c1830b0d 0xd826a9c5b3035e 0x12143064d558602 0xad2306c6c50806) (w 0x35c00748f391e6 0x8fc3204d5781a2 0x250613689409ab3 0xeaa6adc4a30999)) (q (w 0x10021d5c0290976 0x171225dc41709fa 0xc9c4aa45c58c52 0x8cc0e14d5d864a) (w 0x115a6afc5af0b66 0x47c2bd44578906 0x2b426b0c3e90907 0x14644fa4d638d92)))) (q (q (q (w 0x64418085f49acb 0x32e06480ca9acf 0x52a68ec52b1a39 0x122c204414b85ea) (w 0x41415d4d6988fe 0x90e12182cd1ad7 0x35b6013801d03f9 0x57a3eec7dd053d)) (q (w 0x2242794d6f8296 0x323a6b8c131026a 0xa8c145828f0032 0x17343f14d73853e) (w 0x92c22a863e8fc7 0xad401d84cc8497 0x10cc1df4d7581ea 0x35e63c386909aef))) (q (q (w 0xde26bdc92f0995 0xc645984d7d82f6 0x360631486b69aff 0x1aea6c1c41507c9) (w 0xdf26c2c60f0a6e 0xc3c19c4d878312 0x1a1c29f86ac9b13 0x363628c88f69b17)) (q (w 0x344a6c7c5f10d39 0xf742bb4d1382f6 0x27c419c8a4a9b23 0x4c2525ccb9157e) (w 0x34ba65cc10900ea 0x13c44a54d2f8c5e 0x364e17c897c9297 0x88621682210c11))))) (q (q (q (q (w 0x13ca216c4f1142d 0x285e09a8131011a 0xc141cb87770ebd 0x1bc37c8af49b2b) (w 0x35f616b8d7c9b2f 0x36660be855d0b09 0x14926cdc4490b15 0x13ac2c54d9d881e)) (q (w 0x11642bd4d9f892e 0xd926d1c5371b43 0x20409d4da582da 0x4044934da785ae) (w 0x19ac22586429b53 0x12443354dab8cc6 0x12742c44dad8bfa 0x10941d54187830e))) (q (q (w 0x45e27281168757 0x36a26d7c6bf1b01 0x13c43e44da989d2 0x2d6e1438b5a8f93) (w 0x32e23f0c4f10fc1 0x14745f04cb9859e 0x2a3e1628a8e97c3 0x29d2525c6c71495)) (q (w 0x15142224a758d9e 0x34063658d00888b 0x2e070800b01c9 0x2f9a070c40f1735) (w 0x14745b240e5881e 0x111622e844496cb 0x10025cdc1911255 0x26d25f3c5110a2e)))) (q (q (q (w 0x2ee40f44db18b1a 0x1bb43cd86789b67 0xed41d980f30556 0x36d626484cb11ae) (w 0x7aa6dbc1950541 0x1ad26dcc1bb00a6 0x1b146754dbb8d82 0x36f60dc82b499d7)) (q (w 0x1a8a6dfc7990f99 0x3ac2664427884e 0x13da6e0c3b30956 0x13de2c28587092e) (w 0x1ab437486190e85 0xa84338828f051a 0xb941584dc38b32 0x27a42d84dc585c6))) (q (q (w 0x371e116822913d3 0x16ba6e4c075001d 0x37362c68dcb8766 0x2d826e7c0f10245) (w 0x14c42044dd1867a 0x13ac2c04dd38a56 0x139c0c34dd5892e 0x19cc25a41878aaa)) (q (w 0x21d456388d09baf 0x132a6ecc861103a 0x240714ddb81d6 0xee418a4ddd801a) (w 0x236426480eb1bbf 0x1d543d885489bc3 0x37962f4859a9bc7 0xad26f3c673070a)))))) (q (q (q (q (q (w 0x12ca6f4c0f30526 0x189a6f5c51d13ba 0xb5450b4ded8466 0x26bc21a83e89bdf) (w 0x1c940cd4df1875e 0x40406881349be7 0x13b40c4813a9beb 0x37e64a0837c9bef)) (q (w 0x7f26fdc5630811 0x18d435e4dfd848a 0x380608181309bff 0x380e23a84711129) (w 0x381633985f30b35 0x15da6cdcd9b0b09 0xe2c56e4e078a32 0x1a642f584b50972))) (q (q (w 0x382e2aa84dc9c13 0x383619e82cb0575 0x383e27f85030aed 0x384611382330ca9) (w 0x161a664c66f1991 0x28e2709c47f0ab2 0x2c543274a39868a 0x385e281878e9c2b)) (q (w 0xacc158803701f1 0x11c02584d49c33 0xf402084d4808f 0x387608884d69c37) (w 0xf245184e1f8aae 0x1a342a186ac9c43 0x23be47786ae9c47 0x12da712c785077d)))) (q (q (q (w 0x15144aa43918722 0xa3414f4e278a86 0x124c24384089c53 0x38ae3608b968927) (w 0x38b62bd840f0af1 0x712717c45b12a9 0x21d2718c6e90e6e 0x22aa719c81d059e)) (q (w 0x172c5f84e358d02 0x38e61db85b29c6f 0x16fa71dc46f1119 0x211271ec1d30b9a) (w 0x17ca71fc8ab0322 0x16346d8859d082a 0x8543324e418322 0x1b6c3784215843a))) (q (q (w 0x662721c06f043b 0x1ccc0e14e4596ee 0x15143594e478e7e 0x392e23786549c93) (w 0x19e45ec85011af1 0x1e8429f86b29af3 0x123433047a18cf2 0x19d42d846618bfa)) (q (w 0x393e0dc82b51c9b 0x39460df83271351 0xa82213c425084d 0x7c0ff4e538322) (w 0xb2454a4e55840a 0x1d4c3d1851e952b 0x87c10c837a9caf 0x6ae0d585a2843f))))) (q (q (q (q (w 0x26a272cc2d31935 0x35744aa89390466 0x396e17f851d0a2a 0x185c35684350c9d) (w 0x397e1c484b69cbb 0x39862a283af0991 0x398e29e85390f15 0xc52732c22d0c45)) (q (w 0x13bc25e4e678706 0xfc2734c3a101b2 0x39ae1d084bd003a 0xaca52ec1af14b9) (w 0x12d2736c28b01e2 0x14fc46b4e6f8a32 0x39ce02083d49ce3 0x7ba73ac5c90b7d))) (q (q (w 0x1a46e74e778322 0x1e2c3c083be9cf3 0x39f608682c09cf7 0xac273fc5a90561) (w 0x6e40f64e818372 0x3a061458e809d07 0x32ba742c0f50629 0x2e4c23b4e8782d6)) (q (w 0x30ee61d85b49d13 0x237a6fbc0d91bed 0x1bb47124e8b85fe 0xb0c1d686dc9c4b) (w 0xad433b8cde8dbb 0x19e2747c0f11d1b 0x1e4433c4e918956 0x3a5635486789d27)))) (q (q (q (w 0x4da74bc0f30995 0x4e274cc10101a6 0x323c2664e9b821a 0x3a7e47382b09d3b) (w 0x3a860788b3519bd 0xada751c73b0e61 0x41c0984ea5898e 0x3aa608c82ba9d4f)) (q (w 0x2f9c755c2fb0e89 0xa341478aea9d5b 0x6e45e489969d5f 0x3ac61c48db09793) (w 0xa4c49fc6df127d 0x3ad60c781ee9d67 0x29ba10ec21d00d9 0xd8a537c3bb01ea))) (q (q (w 0x1ca439f4eb782da 0x1a6a75dc1971d73 0xaea75ec6890a2a 0x41c26a4ebf821a) (w 0x3b0e03481ee9d83 0xc845e48ea51d3d 0x275c3124ea58372 0x3b1e02583d69d8b)) (q (w 0x2752764c61512a9 0x6445e94ecb8a32 0x1a1c34e4ecd8bce 0xecc6b084ce9d9f) (w 0x14fc6564d6188de 0x357c37487369da3 0x3b562898a469da7 0x298a76bc5e912a9))))))) (q (q (q (q (q (q (w 0x1141eb4a638702 0x3b6602f8b6c808b 0x270a76dcb6d0e7d 0x144c2bb49c38a7e) (w 0x3b7e28c8ca29dbb 0xa72662c53f1989 0x18743564ee1851a 0xe245734ee38a82)) (q (w 0x155c26f85829dcb 0x3ba628a8c2a9dcf 0xa3c5854eeb8712 0x3bbe2d681ea9ddb) (w 0x48a5c9cb9308f5 0xe4c2cf4ef181d6 0xeec5534ef38326 0x1b7c3a44ef58376))) (q (q (w 0x3bde134805f00aa 0x286a77cc31d0f5d 0x33242644a1b89ca 0x1c8c0bb4efb8866) (w 0xb8c49c4efd8802 0x3c0617f8e289dff 0x19e2781c0690245 0x1a41f54f058526)) (q (w 0x3c2624c85829e0f 0x2732785c22f03d9 0x15f2786c73f036e 0x97c1af4f0f882e) (w 0x3c4e07888d89e23 0x3c5634484fd0d35 0x15e42bd851315e9 0x1a2c17f869c9e2f)))) (q (q (q (w 0x3c6e30c873e9e33 0x355278ec2c7057d 0x1ea42914d5582da 0x3c862a28f1f8eae) (w 0x3c7a791c38507c9 0x145c2be4f258826 0xd40198e8c9e4f 0xbb40a14e8d81e2)) (q (w 0x2c7c14980c705db 0x3ca620087190dda 0x195a795c35b0ca9 0x103c3274f2d881e) (w 0xf92797c5eb0d36 0x193a798c4350872 0x46453c4f338bce 0x3cde75181c49e6b))) (q (q (w 0x3ce6191831d0e85 0x3cee3088a4d11d9 0x384279ec4a31bd5 0xbe446f4f3f88e6) (w 0x3d0e21d84009e83 0x16c27a2c6c912b5 0x18445168f478cda 0x1b943ac83049e93)) (q (w 0x3d3603383e89e97 0x1952236c51b08d9 0x3d44e64f4f846e 0x29be0e08a6e9ea3) (w 0x3d4e11782370b61 0x38e27aac0d9026d 0x15a41154e398376 0x26a40f0829c9eaf))))) (q (q (q (q (w 0x33f27acc28b06be 0x1ee44da4cfd89d2 0xfc24dac1910712 0xe2448c4f5b88b2) (w 0x34160b78d049233 0x3d7618c81af1351 0xefc7afc43b0ca9 0x3bc36f877f1aee)) (q (w 0x128c46c84c901d6 0x14c07781229ec3 0xd401d81ec9ec7 0x332c2668f65877e) (w 0x3d9e3aa84010efe 0x19527b4c4331ebd 0x3d9c7b5c43f086a 0x18645764f6d99ba))) (q (q (w 0x207c5ce88d70d66 0x389a7b7c35f1ec2 0x148c49c82fd0c32 0x1d4c7b387a3103e) (w 0x104c7b78cdd1ed6 0xd7c25184b5096e 0x3847134f6f84be 0xc7419186ab0caa)) (q (w 0x104c7b68f609ee3 0x3d8625184b5096e 0x388c33c8619165d 0x1d5439c80c30d1a) (w 0x3d943bf87850dbe 0x3bec7af4b2f8072 0x38aa77dc4c9165e 0x3dce40e8f6d8aba)))) (q (q (q (w 0x3d943bf87550a2a 0x132477d881f1ed2 0x3d8425a841311b2 0x3da625184b70726) (w 0x3d8440f8f711edd 0x128c25b825f0726 0x3dbc35285489edf 0x33747b587570f6a)) (q (w 0x97c7b088151ed2 0x12dc1c984b50826 0x39ec2664f698946 0x3dc600c81ee9edf) (w 0x1e147b28d771ebd 0x236426480390dda 0xa647b44f5f8946 0xf6c41088310b4a))) (q (q (w 0x10647b04f69906a 0x20f4405886f04be 0x20d42d283db1ed2 0x23640798f5e9ed3) (w 0x3dd636086b89ebf 0x332c37683bb0999 0x3de627e8c2a9eef 0x2ae43bc8f391c91)) (q (w 0xb941af4f7b872e 0x12ca7bec74105d6 0x20e27bfc38f1802 0x18927c0c8251a7e) (w 0x78451e8aa70876 0x1f3c3ed85f317a6 0x150c5ce4bb99772 0x28f430e87430802)))))) (q (q (q (q (q (w 0x2ee42f98bd303c2 0x9447bb86e90f9e 0x140433c4f839dea 0x1eb47be85231f0b) (w 0x3c7a7c3cf770dd2 0x23642668cdd0872 0x104c14c8f8701d6 0x128c25b8393096a)) (q (w 0x2f6a7c3cef50b1a 0x3ddc2008de10772 0x6d44aa4bdb8946 0x3e245238a3c9f13) (w 0x16343438679052a 0x236426684391bc6 0x128c28a8bdb01d6 0x3e1c7c5cef50b1a))) (q (q (w 0x12dc1c984b50826 0x10ec4944f878946 0x3e3e2a284c91f1b 0x2f4a7c8c16900dd) (w 0x79c66e8439173e 0x3ac77888d9099a 0xe4c25a84131f06 0x19e27c1c4a3096e)) (q (w 0x2f4c54e8695052a 0x236426681e70872 0x14545ed80eb1de2 0x104c2c68ef51f06) (w 0x128c25b8393096a 0x3e1c4194f8384a2 0x97c7c188329f0f 0x1eb42914f879f0e)))) (q (q (q (w 0x13342648ccb19ba 0x128c25a84b70826 0xfcc24b84f49f27 0xeb47c94f9587ea) (w 0x47425f84b11f2a 0x173c25184b70702 0x3e661ff85229f2f 0x1eb47c98f9b9eca)) (q (w 0x13c0918ccb0f0a 0x12d425b84131f2e 0xd7a7cbc5a50946 0x72433c822f0d2e) (w 0x1b7c37487311efa 0x7b40f780ef0b2e 0xe4c2518ef10246 0x1d0c11781e89f3b))) (q (q (w 0xb8c34b86790b2e 0x1ba41b183651efa 0xeb426680eb023e 0x3e7402780531f2a) (w 0x12fc25885cf1f2e 0xe241c084b5023a 0x169425184b70726 0x1e143d68f9a9f2f)) (q (w 0x337421c8f669f37 0x3e4c7cd8ccb11b2 0x128c25a84b70826 0x19e42cb81e89f37) (w 0x34fc7be8697035e 0x3e7e46786e906ca 0x236449480eb023e 0xe4c25a84390876))))) (q (q (q (q (w 0x14c43984a3096e 0x47c2a28f9e9f43 0x3e8426684c901d6 0x3e7428a80531ece) (w 0x3e5c7b088731f36 0xe2425a84130532 0x169425184b70726 0x148c1ff83be9f2f)) (q (w 0x332c3c287ad1f37 0x3e54027812301de 0x3e4c08e84bf075a 0x12d420983810962) (w 0x128c25b83930712 0x1a727cec5cf0b4a 0x72434581eb0b32 0x1b7c37487310e86))) (q (q (w 0x48c09380ef06ba 0x3e7e12883931de2 0xd842c982eb0cf1 0x1d0c34582fd0d3a) (w 0x1334075811f0dd2 0x13c0298f95075a 0x12c42e78f9d1f3e 0xe4c1c0811d097e)) (q (w 0x9442d284a3096e 0x4747c38f971ed2 0x2e8425b4f698b22 0xc1a5d0cf690946) (w 0x5b475b836505c6 0x15ec6bb84c89ed3 0x104c7b48f831cc6 0x273425a85190712)))) (q (q (q (w 0x1ba43b08ccb0f0a 0x5b409080ef01d6 0x3da625184b70726 0x97c7b088d517cd) (w 0x5b40908ccb1ed2 0x12dc1c98389096a 0x10e43a94f618946 0x148c7c58f669ed3)) (q (w 0x12d42098f690f46 0x128c25b83930712 0x3d9e21c8cdd1ec2 0x3d9c12f8f831cf5) (w 0x48c66e843900a6 0x2e8407388d9099a 0x12d420982991ec2 0x208425184b70712))) (q (q (w 0x3d862ae8cea9743 0x3d9e1a886c50d75 0x23447c1c6290aba 0x145460b4f8790ea) (w 0x10cc288878a9f17 0x15ec2648e2d0af2 0x37a418a4f978946 0x3a3473d8f9d8372)) (q (w 0x337420983890726 0x10e425a84b71b9e 0x3c446c84a319be 0x2e865d088211f3f) (w 0xcf415d824f0b41 0x221c1628beb16be 0x49c0b3867f10ea 0x3e8635888888b43)))))))) (q (q (q (q (q (q (q (w 0x126414385df07e5 0x20045618beb16be 0x22ec43a8901110e 0x168402780630cfe) (w 0x12dc28885150702 0x39c5d08591096a 0x13242d283ad11b2 0x2b1441345a18946)) (q (w 0x2f6a7d1c839104a 0x16347798f7f0b42 0x236407780eb0946 0x3e9617587408b43) (w 0x3e9e43a8dd1110d 0x3ea67d389291f45 0xe4c712843b0cfe 0x13245d084b70712))) (q (q (w 0x3bc07580e70946 0x7222d0c5a111b2 0x3eae0f581ef044e 0x18c21c85711df9) (w 0x3ac77884cd0242 0x2e8425a8cdd17b6 0x3dfc7798ef50b42 0x1e8a5edc4a30b1a)) (q (w 0x33742918f931ed2 0x128c25a84b70826 0x4846658be69de3 0x128c25a85710a7a) (w 0x1bb402981229dfb 0x141df4f699996 0x332c7b4877f099a 0x3e8a7c9c4010eaa)))) (q (q (q (w 0x10e42a284cd01ce 0xe241c98f930946 0x12d425b8cdd0826 0xec0f54f938946) (w 0x16845ed8f929f5b 0x16864108f9f1742 0x104c1c98e8d1e51 0x12d425b8dcf19ba)) (q (w 0x23642518cdf0872 0x1e8c2914ba181e2 0x1a4c7118f1e97b7 0x1ab45ae86b29e53) (w 0x34fc4448f2917ce 0x7ac0d781b50b5a 0xee466080150032 0x3bc07580e70766))) (q (q (w 0x12d425b84130992 0x236407888650946 0x3e4e0cd8faa9e53 0x1a47cfc7310e56) (w 0x3c466086df0dd2 0x3ebe20980ef01d6 0x7ac2e581af0b85 0xe2c00a801910f2)) (q (w 0x13241d688831f5e 0x3ca47d8c8810946 0x236425184b5096e 0x24a44434f298532) (w 0x16b469f88891e52 0x5400c81eb035e 0x21947d883b31982 0x3ac07880e70532))))) (q (q (q (q (w 0x104c26488d901de 0x3ca625184b5096e 0x16b41ad86b31f01 0x2ef40f581ef035e) (w 0xecc66080150032 0x7bc1138ea29f63 0x5400c81eb1f56 0x3bc0788b9d1f5e)) (q (w 0x1e943c18f9a9d47 0x3eac0b687310e6e 0xe2c00a8019177a 0xa643498fb11f5e) (w 0x3c407384a30992 0x3e6e20980ef01d6 0x1f1c7d8c68b1b1d 0x3ece28a875312aa))) (q (q (w 0x3ed643a8d3f11a1 0x97c1ad86b31f66 0xd740d781b50b5a 0x645de81eb03de) (w 0xecc1dc8cc1002a 0x1a2c34e4fb78826 0x1cec1ff85231f73 0x1f043c185f1077e)) (q (w 0x1cc439b825f0f4a 0x7bc0b6835d044e 0x645de81eb1f56 0x3edc7d7838b002a) (w 0x12dc2098f291f36 0x128c2648299096a 0x3bc07580f101ce 0x33023d2c5a111b2)))) (q (q (q (w 0x3bc0758faf0766 0x3ea2794c4130992 0xb1455a4f9b86aa 0x1ce47d54ab590ea) (w 0x16b421d84011f53 0x6bc55a85151f36 0x3ca400a801903d6 0x12d425b84130cfe)) (q (w 0x3bc07880e70532 0x1e9425184c911b2 0x10d420047a58b42 0x3ac6658cc10f2e) (w 0x15143a94f9b898e 0x1a4c29187a31f02 0x16a433c4faf8ae2 0x1d4c7d98bda9f6f))) (q (q (w 0x1b9457c82f09f77 0x1a742f887c70e22 0x16bc7da86750cda 0xd6c7dd843f0a8a) (w 0x3ebc413835d04be 0x6bc2b884c701ce 0x7bc0f580f1044e 0x3e6c5de80150032)) (q (w 0x12dc66e8f630826 0x1e9425184b50b42 0x1d542a28f808e23 0x39c3888fab0e62) (w 0x640f581af01e2 0x12d42098f9b002a 0x16843d28cdd1ec6 0x24e2388c4a3096e)))))) (q (q (q (q (q (w 0x3eec17182e51f6e 0x1524130868712aa 0x1c8c3da8fab02ee 0x128c20087570e72) (w 0x7bc0f582270ae2 0x3ed61aa8fa29f5f 0x2ad47da85451f5d 0xd540f581af0cfe)) (q (w 0x5400c8bbd0e22 0x168407380f11f36 0x104c7b187a519ba 0x1c4625184b5096e) (w 0x10e4034805d1571 0x104c38884cd0246 0x128c25a84b719ba 0x3ec22d0c7a50b42))) (q (q (w 0x1a4433c471185fa 0x1b7c3748f9e8d23 0x10041c18e248f4b 0xc8475282b7036e) (w 0x128c26684390a86 0x3ebe2a184009f3f 0x20827d8c19b03d5 0xf7c66045a18b42)) (q (w 0xf7c55c4fb7802a 0x13340918439002a 0x3efe00a81269f7b 0x12dc25a8efd0ae2) (w 0x33747de4efd8946 0x12d425b841311b2 0xa341824fc18946 0x6447e2c2a31f87)))) (q (q (q (w 0x16b44d64fc790a2 0x2e7460d87411c46 0x3f2e48d88629f93 0xa347208aeb13f1) (w 0x27e47e5884e93f3 0x163433c8fc71f92 0x148c1ff85011c4a 0xa8a4fcc6e90ec2)) (q (w 0x1f0c0c88e418d32 0x21647b688629f8f 0x27e27e4c84f10c2 0x12d420980f101ce) (w 0x3da43e787ad01de 0xe2446c80eb0992 0x208a4fcc4a3096e 0x12d44fc8fc79f8e))) (q (q (w 0x3ce435849f98946 0x148c7b685011072 0x20944138837105e 0x3f2c28a84009f97) (w 0x1eb44fc8cc1075e 0x3ac0788f690dd2 0x104c26488d901de 0x27e625184b5096e)) (q (w 0x3d2a3afc20b0ebd 0xa847b4c2a3051a 0x1aca7e6c8511f97 0xa8c7e48ea30b5a) (w 0x3c4264835b06ba 0x12dc25a88d91f9a 0x3e82751c2270946 0xaec48b86710632))))) (q (q (q (q (w 0x3e8642888650542 0x21643f68f6110bd 0xd7446b82a310c6 0x3e840b4825f06b6) (w 0x7bc0b381af1d46 0x5400c8bbd03d6 0x12dc28789f90726 0x3c407384a3096a)) (q (w 0x4742d082df11b2 0x6447e282a093f3 0x1ba43b083551046 0x3a8e46c80ef01d6) (w 0x94c0f682310169 0x140433c828d0e86 0x1e7c291809502ee 0x330409383b307ba))) (q (q (w 0xd547518f291f6e 0x1c7466587ad0dd2 0x3ac36d86fb0dbe 0x104c46c80ef0992) (w 0x8c625184b5096e 0x3f1c66083af1591 0x12dc20982310a2a 0x236407780eb096a)) (q (w 0x208a118c4a30992 0x3eaa37dc3551f96 0x10ec4aa4ea38b5a 0xee44aa4f299252) (w 0xdd416182dc9ec3 0xa3417c8f291666 0x145441182a10546 0x6bc12782270df6)))) (q (q (q (w 0x104c00c81eb03de 0x2ef425a84b702ce 0x3c44fc823100ba 0x128c46c84c901ce) (w 0x3ef2118c11d0b42 0x12d237dcf631f36 0x8c477884a31f8e 0x337437d49f98b42)) (q (w 0x128c25a84b70826 0x3e6e12a8f6a8df7 0x1bee11889f90df5 0x10023a0c6e90e81) (w 0x150c2a286871e7a 0x3e862d0882293f3 0x10fc39885af1f55 0x7bc11389550e76))) (q (q (w 0x19d41468fc583d6 0x642638fa10542 0x33746e781230826 0x402e84b5096e) (w 0x8c625182310df6 0x100470a87391d45 0x10cc2bd46fb83d6 0x10cc2418faa9d47)) (q (w 0x1b7c5f387311bc2 0x3c41c981911996 0x132446c80ef01d6 0x12d428b8511096e) (w 0xebc20044838946 0x3bc0758ccb1982 0xa341138f4a9f43 0xa8415181eb03de))))))) (q (q (q (q (q (q (w 0x49c0b68fa10032 0x145c28c84831f6e 0x208c25a84b70a22 0x236426480eb01de) (w 0x8c42d08efd0946 0x1acc2808f428463 0x120e3748f390d62 0x3ac20983931996)) (q (w 0x8c441045a181de 0x235c11b8f289e87 0xd47c84f299252 0x332c26681230242) (w 0x33847784f918df2 0x1bb41df828f0b1a 0x1e042668123006a 0x1514200878b1996))) (q (q (w 0xe4c66e84b50826 0x338625184b70712 0x8dc200876d0651 0x3bec3114fa18876) (w 0xefc3c187d91836 0x323c06186790b1a 0x1ac4711893b0646 0xffc2648039173a)) (q (w 0x3d0c2518501104e 0xe241c9841311b2 0x326c69e800e9f8f 0x3cc43282c902fa) (w 0xc647244fcb817e 0x10ec43282c9057e 0x1d0a7e6c4a30992 0x1ab4724868f064e)))) (q (q (q (w 0x1bb4200843b1f9a 0x21e449a8fcb0dd2 0x132401c80e710fe 0x3f2e1c483930946) (w 0x252a7e6c2c9057d 0x97c77d4fcf8d96 0x21d47e788729df7 0x16447e689db02fa)) (q (w 0x3f447e6886c9fa3 0x392418c83211df6 0x3f2c78f843b0772 0x1324209850f01ce) (w 0xe241c988d90946 0x30c5ef83be9f97 0x10043c586ed0f02 0xe449486870876))) (q (q (w 0x217c0be8fce97bf 0xee472483211df6 0x21444308f1f0876 0x2f7c7e5885913a6) (w 0x143c7a18fc7100a 0x236426484b50826 0x12dc1c483930b22 0x97c5dc4efb8946)) (q (w 0x30c37486ed1efa 0xd7a5dcc58d0cf2 0x8241178307860e 0x1b412e81e90392) (w 0x1ce437c85971f56 0x1dfc3c286790eb6 0x2ee471283bf0186 0x1d6e20984c90072))))) (q (q (q (q (w 0xaac1488c1b060d 0x38943b0858d0cf2 0x209c3ad80f30dd2 0x140428a84c90072) (w 0x23647a184a307fe 0x202a183c3890726 0x3d0c402475b9eda 0x219c7b688989773)) (q (w 0x3f1e79284b49efb 0x3f462518fcb896e 0x3f4e2e7849707dd 0x3d0c7eac67f1bb1) (w 0x22243608d989faf 0x5f44a54d99926a 0x3cc36d8bda9fb3 0xe4c01c84131fae))) (q (q (w 0x3bec25a84b7060e 0x2f6e25184c911b2 0x217a7ebc67f1175 0x21747e98fdb9a56) (w 0xeb4219843b0772 0x1bb40798fc89fbb 0x21442788fdd0802 0xe045ed885913a6)) (q (w 0x236426480390826 0x3bec18383930b22 0x2ee425184b5096e 0x6d411b8a3c97b7) (w 0x1a5c60d835f0666 0x30c33c88270d16 0x10043c3876d0dda 0x3f7601c858d0772)))) (q (q (q (w 0x232c7efcfd3119d 0x16441c089371596 0x2b1c4334acb8712 0x3f663628fd89fc3) (w 0x20d42788fd31065 0x10cc21d8d2b1052 0x128c7ee88271cf6 0xe41d684130702)) (q (w 0x20a27e9c3890726 0x2b2c7eec8351fb2 0x10cc21d83b91e66 0x3f4c07986ed0802) (w 0xe41d684130a1e 0xe4c46c84a30992 0x2f6c41783070712 0x12dc25a8efb1772))) (q (q (w 0x396464c43078946 0x62433f8ac309e2 0x23640738fd705a6 0x3d7c5974acb8b22) (w 0x236432a843b0c22 0xe241c984a30992 0x2f6e2a78408965f 0x1fb41308b2f10c6)) (q (w 0x162c6cd84590932 0x1b3c68a8a5110be 0x21844ba84f11f9e 0x2014565885913a6) (w 0x2b2e1aa85911e86 0x62441c894f121d 0x2f7c402890f905e 0x3d0c1838acb0a2a)))))) (q (q (q (q (q (w 0x104c28784c911b2 0x12dc1c48393096a 0x169c33c43078946 0xffc2808e23077e) (w 0x1df43d385231597 0xe5c06187710eea 0x132401c84131982 0x2f7e396879a965f)) (q (w 0x1e2c39287331f25 0x17543354c998ea6 0x3cc7c945f78bee 0x100439687390dda) (w 0x3bee1d783df0766 0xf7c1d98db51f25 0x1ce439686871572 0x3bbc73d4db58802))) (q (q (w 0x36d41c580150032 0x3d7e28a89290876 0x3f4e33c82ad1f61 0x1e6c39287391f25) (w 0xecc33c8fe38b1e 0x323c59780c307be 0x3f9626480391276 0x3f942808efb165d)) (q (w 0x209c26480390826 0xb02597c4a311b2 0x3f960d78efb8592 0x220c2e58c4b0b81) (w 0x3f9443282af0372 0x39c428888110f2 0x6bc25184c9075a 0x7245658f609897)))) (q (q (q (w 0x1cec398873f0e7a 0x3a9466186b29ec3 0x306c3c18f610642 0x7ac1138c4b173a) (w 0xe2c00a801903de 0xe42098b2f0006 0x3d7c46c84a30992 0x128c26480390826)) (q (w 0x19fc7e44b2f91b2 0x33040798c4b9bb2 0x21b2661c4130072 0x140464c4ea5958e) (w 0x1e940618fe30cf2 0x1cac2808fd28f4b 0x1ba42008c998f36 0xecc3d280f30dda))) (q (q (w 0x128c66183af07be 0x221a661c0390826 0x20926ccc87f1b32 0x19ec42d4f5f9df6) (w 0x3da7e9c8611ec3 0x39c7af4fe58dd6 0x1e7a7f3c1eb035e 0x14041df86790f06)) (q (w 0x24dc7ef4fe987fe 0x233249bc8cb1132 0x24dc33f88971fb2 0x172c2e24fd984be) (w 0x223c45e88b71172 0x6e47ec8fdf916a 0x366412f8fd31fce 0x640f781eb035e))))) (q (q (q (q (w 0x2364661838b002a 0x13241d683810a1e 0x2142661cb2f0946 0x66c0f44d999f46) (w 0xd7c199822f1f47 0x19e434586971836 0x1de43b2858f0e5a 0xee406187710ef6)) (q (w 0x104c55c8cc1072e 0xbf47dd47658072 0x3ee27ddc51512aa 0x1c4439d4fd985fa) (w 0x3eac39887118f82 0x89c12f8fbb0772 0x5400c81ef03d6 0xecc3d24fe78826))) (q (q (w 0x3f9c3b283af07be 0x104c07384a31b32 0x7aa3b2c5150072 0xecc0dc8cc10032) (w 0xebc18a4d999f6e 0x3f7449b4feb8716 0x6bc4138d2b1fbe 0x64219843b03d6)) (q (w 0x36647f58cc11cf6 0x14543b280f31f6e 0xe042878b2f1986 0xeb425a84b70826) (w 0x236425184c90072 0x1d967a18307100a 0x19e439685ab1f61 0xe5c06185010ef6)))) (q (q (q (w 0xe42098cc11572 0x27c45518874926f 0x2332597c37f0622 0x62459786cf0da2) (w 0x1b344a94b2f85a6 0x22d445d88b90622 0x98423b4953965e 0x217a37dc1ef0df6)) (q (w 0x214c43089751f9e 0x1bec4a9c95310b2 0x16b471187530f26 0x640f781eb049e) (w 0x104c28780e7126e 0xecc1aa88d90072 0x1bee25184c90772 0x140433c85a71c45))) (q (q (w 0x547db8ab90186 0x104c1d983b90df6 0x236425184c90072 0x1cbc3968f928df7) (w 0x24de1cb87710ef6 0x10ec4a985f50c9d 0x1f043c183bf1aee 0x3eac12787310e6e)) (q (w 0xd5449b801903de 0xe2c1d787a48f83 0x143c07384a30f82 0x3e9a3d2c0390826) (w 0x24de1aa87c18cfe 0x213c27882cd120d 0xf7c49b885910a6 0x39c37d87a5009e)))))))))) (q (q (w 0x1bee46c84a30992 0x3fa473d843b1c91 0x640f582af055a 0x3cc6cc8fb71982) (w 0x32623d2c4130072 0xe2c7f586ed0dd2 0x3cc6cc8fb70946 0x1e9449bc4130072)) (w 0x236425184c90df6 0xc44367837e8df7 0x1e947a288d08f4b 0x1e967eb82d30312)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,116560313385109),(13,8412530502476195242009),(16,7969880750134456926341),(22,505138779740014902056903049349),(34,1035941177416278159),(35,999917878961823879),(62,761188611106349190),(63,7969916788280344584325),(73,247720521641435143),(77,118761685901462),(101,999887088206897294),(106,117110136283270),(110,8560262142083443769477),(112,55531042119757),(114,68726255394893),(139,123709488177287),(165,119859586490514),(174,7010483406423381401742),(195,77380661380305078736593041),(213,8707908163811694452869),(261,26911129646),(266,8892402627796626940069),(270,21761550277852453192908804),(271,9445800424966601416864),(272,131957302001805),(277,77078319199900433626169534),(280,756652571858640921),(282,30239925592079),(289,62266801009150399167463567),(292,9445881515601102094542),(293,131957436235919),(294,1153027619828441233),(312,106115355779217),(318,14646962506250328260612),(331,15089697890763104739346),(374,155037179830299),(387,415978382119031290104434294825),(390,139100905971886),(394,3320765255821304053764),(406,1432213955031851062),(408,4501460462632102674469),(411,12953575596),(412,140200686117036),(419,105015642800300),(423,1153061704688918703),(456,46734747738117),(469,125359158239381),(480,4501496501875354517541),(512,224306412503116),(524,454889953395154949),(526,8560262140434176327816),(531,1153060606586691772),(534,68009493773195773224362132),(542,38387453479846891496267846),(546,572019280922140745),(555,8781650092015966797969),(566,563003284902903825),(577,67793203883811210995420423697289232388),(583,8191327264457543311495),(585,123709689569425),(599,14351972260597132320786),(605,1837528577726980174),(621,1040449725718405270),(635,5192893613644031880424195819307160),(677,12913288357382778961998),(693,1153061708514320574),(711,213861857525859),(720,172880225806060309890126654625873379139607),(731,1482836),(738,9408924972660920205478),(752,72544330876505513857974438),(763,77380587593330982452273328),(774,77078319244940828349309135),(805,99512312635477),(816,77380587593335931865243849),(840,1000293637481139055464473378866),(851,4685972948162437439538),(877,213856219611140),(878,7342659925882056720471),(879,216055242866692),(880,1787951593732325385),(881,105559626096665),(882,26105823278),(883,3285263),(884,222652312633348),(885,3318039),(886,224851335888900),(887,59380406575172),(890,3252489),(891,3318025),(892,3350793),(893,17631069680195751501752354678410413717930289561641),(894,3219725),(896,69825297104955),(897,3219739),(898,3186967),(900,3252503),(902,833250047998459944),(903,3350807),(904,118781573967613882750476334),(905,7969822186296669438016),(907,3318043),(908,3350811),(912,3318049),(913,3350817),(915,3219749),(916,3252517),(918,3350821),(919,3186983),(921,3252519),(922,3285287),(924,3350823),(925,26374258734),(926,14646976032994075500562),(927,26575585326),(928,17531416866987303042596868),(929,27112456238),(930,27448000558),(934,3285297),(936,3350833),(937,213861052039244),(938,216060075294796),(939,220458121805900),(941,9408979012002855174168),(943,21273985070),(945,3350845),(946,475419753512208088338268586025),(950,3350847),(951,106115154387079),(953,1148557009375387838),(954,3252549),(955,3285317),(956,3318085),(958,3187015),(960,3252551),(961,3318087),(963,222657145061452),(964,14942268070955837972498),(965,217709342736460),(966,14647120165776485146642),(967,14757800630218742456338),(968,218259904036963),(971,360328107062009881),(972,3318097),(973,224307217989731),(974,216060880781411),(975,222108194734179),(976,544472392338743929706584993514618278592562),(978,58337349310478196050722912),(981,3318109),(983,69826370846779),(987,3318111),(988,6644211748),(990,15053110685878018850874),(991,3187055),(992,815234004248166454),(993,59380406329385),(994,486444289657053225),(996,8892371098750474723463),(1000,959377234770149510),(1002,55617339958283929771786334),(1003,138542827675701),(1006,270245117787422724),(1007,270245117787709446),(1008,8892362091551219982469),(1009,1040457421293019305),(1010,455617248347862551842482069598),(1011,117108257235078),(1129,463922444504809545),(1130,463924093772251215),(1131,69827377741886),(1132,51682885672982),(1133,563009333223923780),(1134,69825297276990),(1135,4026982453),(1136,1148536666665377990),(1137,463909248217432086),(1138,463922444504735766),(1139,69825297104947),(1140,2576113625203072971356835363733508),(1141,47832447057945),(1142,572024230469492798),(1143,572017629976780822),(1144,15101321420),(1145,423386197419933718),(1146,34088551882774),(1147,6174728277),(1148,140202229817497),(1149,69827377725500),(1150,10268893316),(1151,1013428127551529110),(1152,1134995625105686592),(1153,8302007711854148894856),(1154,16979230772),(1155,7969862735735947444360),(1156,60480052568134),(1157,534845713204365852970920181800),(1158,192970331111500),(1159,8117436671281381245000),(1160,140200551858348),(1161,140202229817494),(1162,977365238222078024),(1163,1148519072331514006),(1164,454910297179234340),(1165,140200082071702),(1166,8597047484457519939624),(1167,833250047998476328),(1168,833201119059836952),(1169,1044962121573015718),(1170,58035228310822711600554007),(1171,1040450275608436886),(1172,69827377872990),(1173,3691421732),(1174,15101255833),(1175,69826371108947),(1176,77380144655278989490192553),(1177,833265441161150488),(1178,8006751703237483102272),(1179,136128400808606492422262147663990299631639),(1180,69827377872958),(1181,572024229194113079),(1182,84122639433780),(1183,3172948079714691497988),(1184,106115355779241),(1185,106115288473640),(1186,101715093749800),(1187,30240126607365),(1188,8117540287063462060180),(1189,77380144799410671112683673),(1190,105007722922016),(1191,119307280056392),(1192,7379386762146062336052),(1194,405366852517576750),(1195,968384434159108228),(1196,101167351906367),(1197,9445881489759491457177),(1198,7010591510957722353799),(1199,72846082639502610793832584),(1200,5839167556),(1201,1148541612990840974),(1202,55529901023268),(1203,833250047327371304),(1204,101715093667880),(1205,9445872508950931939516),(1206,571992890495336480),(1207,7010591510958125162646),(1208,1153061707239055532),(1209,106115221610646),(1211,7822144650911939199040),(1212,72846340790327503502999688),(1213,56631627382820),(1214,1153060607593250925),(1215,1013428677844189334),(1216,69825297342526),(1217,7121271958906030162056),(1218,77380587521269540660576461),(1219,5704810547),(1220,572019281996005438),(1221,77379554463061318557016224),(1222,77380144655278989221634208),(1223,77380587593332631719485609),(1224,100615582834820),(1225,7969898747490334834833),(1226,65289410679057909309161617),(1227,571992890495352870),(1228,508942496047562769),(1229,5570527285),(1230,201766424133708),(1231,33854018585810625662386222),(1232,32989040255012),(1233,261234068362936324),(1234,549493036112371767),(1235,572010484829143110),(1236,34088551882790),(1237,486444291267928132),(1238,454892702644117542),(1239,51682885673030),(1240,69827377856604),(1241,571992890495377446),(1242,454910296507981865),(1243,8412616123095850721344),(1244,9445602264932790042685),(1245,8855464076159572877366),(1246,508960090381426720),(1247,633898146676441616215547707565),(1248,562985691106377760),(1249,4685909891719534927897),(1250,83015275585544),(1251,508960090515308561),(1252,454914145604223049),(1253,8255144021),(1254,218254266122244),(1255,50583239565348),(1256,328801260268757017),(1257,8412616116498780954676),(1258,68725651284021),(1259,24629428270),(1260,10133700633),(1261,8412616117598292582454),(1262,563017029805252677),(1263,97311141642272),(1264,508960089106333704),(1265,4169401049959085973529),(1266,1026930671908069381),(1267,8254881845),(1268,495452588020785190),(1269,68726725247061),(1270,67627213692996),(1271,10804731912),(1272,106115557138606),(1273,68725651431484),(1274,563000536661000252),(1275,454910296977907782),(1276,15053115190025522962517),(1277,46733808017444),(1278,900799097895395409),(1279,140203706245310),(1280,122602056810528),(1281,247715573369208839),(1282,38387896282777701094899777),(1283,30240126844950),(1284,391851654179504150),(1285,563017031214735452),(1286,140203706269879),(1287,3726571094801937383449),(1288,140203706269883),(1289,8523260544995784310824),(1290,4649007398023202455628),(1291,4543789653634645920312620712378516),(1292,292766963879641105),(1293,8302025743298780012704),(1294,4021795574920730066990),(1295,9445818464106941358256),(1296,328789163828887577),(1297,60480052420678),(1298,495452589698629654),(1299,132504104681649),(1300,508946894765105169),(1301,7674638264415596716168),(1302,572024230469492830),(1303,1013428677844263110),(1304,1013430327178879174),(1305,972895730301067411),(1306,1153061707440644286),(1307,1148541614467588279),(1308,140754602959041),(1309,8412616123095850827840),(1310,60480052568102),(1311,109413756493959),(1312,828761847171096613),(1313,5192920848324896149784143857320140),(1314,1144046262788087982),(1315,4685972950911753486394),(1316,56630419439654),(1317,9408924951217289207968),(1318,67627347927110),(1319,77379554481080115515695264),(1320,77380587521266241387438240),(1321,9445818439364976771232),(1322,8412616116498915303476),(1323,9445746394417134698656),(1324,77380144799408473029337248),(1325,563017031214735420),(1326,130857386434599),(1327,101167352037399),(1328,7969822190145161576581),(1329,972894627433259077),(1330,508946894630821896),(1331,508946894631018513),(1332,77380144655277889710121120),(1333,1153027620096901265),(1334,463926292795432998),(1335,56630687752199),(1336,121504558719036),(1337,109408319979558),(1338,9335065917328413089937),(1339,1148524020201087142),(1340,1013431976379195542),(1341,846777897163235461),(1342,463922444504735782),(1343,463918595878494230),(1344,127558852092039),(1345,572025879736934494),(1346,8302021240249378193558),(1347,360328106927792145),(1348,1085473625753428145),(1349,508966136420106257),(1350,1040432681274491015),(1351,9445818439364641202336),(1352,495452589698654246),(1353,7674750854956036792455),(1354,824258249356419222),(1355,70126220906302428157116551),(1356,1148541614534877334),(1357,828762946816958503),(1358,30528992912474685042966564),(1359,572019282331623472),(1360,140202632265839),(1361,77378373727311667563593878),(1362,1148519072331563158),(1363,56631627399206),(1364,1148524020201087126),(1365,8855391997672062066729),(1366,72846304040972138493558920),(1367,9445746381770670342316),(1368,4685981958110806876198),(1369,139101174472878),(1370,76169447894176891979923510),(1371,72846304040972138493051015),(1372,30226466255621554296102916),(1373,309519165997544756919897989124),(1374,140200082071705),(1375,77380144655275690485457056),(1376,1153061707238981804),(1377,9298185943824139460677),(1378,1148524020133961878),(1379,140200014946457),(1380,232759931426677612220204130308),(1381,54168616924539339162553746534389137414),(1382,77380144799411771899838671),(1383,140204712902849),(1384,140754602877121),(1385,454896551270432809),(1386,77378373727311667630825632),(1387,4612194980714644938793),(1388,4169401060404647960601),(1389,563009333827960868),(1390,3136320334185749331972),(1391,508960089106317320),(1392,508960089911697440),(1393,21408202798),(1394,118210788769887),(1395,46733808074805),(1396,68725651243061),(1397,3800290510505160884228),(1398,558479892791328814),(1399,7121289990348714803263),(1400,572024229395554336),(1401,69825498669118),(1402,1837530776884428881),(1403,4685896383670841393178),(1404,155037179535383),(1405,563003285440167968),(1406,123315119582654135588864081),(1407,288263915149099054),(1408,508967237811044429),(1409,141303418986622),(1410,56631425687559),(1411,224858651713582),(1412,495452590638030889),(1413,3173083187703512612868),(1414,567488191557713966),(1415,972895723387936791),(1416,508942496047636512),(1417,118207835963539),(1418,4575283477620974010444),(1419,59929558425677),(1420,30238717452307),(1421,567488741649104942),(1422,34088551628819),(1423,34088551653395),(1424,118210453504183),(1425,118210453495989),(1426,4501496501875354673202),(1427,1783457341967245351),(1428,10805764121),(1429,53332421550148),(1430,572010485097603104),(1432,140754602877118),(1433,106115690905654),(1434,45633893752854),(1435,3136297815087563980804),(1436,75319768064036),(1437,14429642884),(1438,140204712845505),(1439,972895730905170070),(1440,4575211414528975290444),(1441,4575220423377497473100),(1442,463924642386993193),(1443,1148536666665377993),(1444,4169419068205819101221),(1445,68725651243067),(1446,69822679752751),(1447,563012082607079492),(1448,122060287959063),(1449,118210990497894),(1450,123614952699581494068396036),(1451,3726625152843020312601),(1452,1148557008100139198),(1453,1148550409084174481),(1454,123617351082568498106777646),(1455,7121289989799294664864),(1456,869299193969549462),(1457,436889300592959505),(1458,68725181653069),(1459,567488741649129518),(1460,563012082607030357),(1461,508966137896763471),(1462,1787959290313760772),(1463,1004420927289540672),(1464,40134926139417),(1465,118210855485512),(1466,572019282331623504),(1467,161079661477892),(1468,572025879736918076),(1469,563012082607071317),(1470,5111761499046045117776241871945888),(1471,4612194980717128228900),(1472,37783433282877501158621230),(1473,1026889442101305429),(1474,1135032458007027797),(1475,69827176046639),(1476,9408839381170336399440),(1477,69825296998447),(1478,1482876),(1479,633898146602546530435076145214),(1480,4132561619851944771660),(1481,33853465129440271045066768),(1482,33853243727977340482420752),(1483,140754602934455),(1484,1148557009375445175),(1485,55529028624425),(1486,69825297129531),(1487,4575296993367658446924),(1488,454911396824932377),(1489,37782953708079925550268453),(1490,9445602263833278513312),(1491,1157494381789184064),(1492,20468678702),(1493,4132358934776217190416),(1494,1040453574210543817),(1495,981902929958609095),(1496,22542136057873),(1497,999917329072070806),(1498,4612194980716322824252),(1499,1148557009375576286),(1500,92369177993301),(1501,572025876515348512),(1502,22542136057861),(1503,1148557009375445182),(1504,1004420926618452022),(1505,436892599463755784),(1506,1153061707239137463),(1507,1148550411030372535),(1508,4685936903971114770473),(1509,118209782145156),(1510,12147720276),(1511,9408974517205159870566),(1512,30239858483222),(1513,59380540940324),(1514,37782252628212986168188974),(1515,247725470584791078),(1516,3726656680789526233092),(1517,1148541615004565708),(1518,982961267046021349965711179794),(1519,161085299392611),(1520,68726255427661),(1521,68725651284027),(1522,463924644199129120),(1523,1837521980522930254),(1524,572024229395554366),(1525,106115557138556),(1526,140754602877111),(1527,9445701345220747591734),(1528,1071984270166909129),(1529,1085498367583903945),(1530,108312969494662),(1531,1135029716073300092),(1532,105007051849766),(1533,15053047628335000698926),(1534,77380661380308928101482672),(1535,59380540940356),(1536,454917444675936324),(1537,100067705847862),(1538,55531578957860),(1539,787368252881775604444546121774),(1540,9445881516150925017278),(1541,118210252169382),(1542,490947890895298597),(1543,1148550411634532553),(1544,56631627014151),(1545,563003286044188704),(1546,4021795576570601488430),(1547,68725651497020),(1548,1148550411634417830),(1549,1819489987478298665),(1550,571992890025566240),(1551,1071984270166646959),(1552,1085495069048758447),(1553,1040453574143320214),(1554,972895730301067399),(1555,972895730502393991),(1556,38386863166017186210258990),(1557,50583642480708),(1558,1148550411634352305),(1559,454903699236519941),(1560,9445818439365111021713),(1561,463926292258414633),(1562,77380661380308376600780976),(1563,9408924972109419585729),(1564,1040453574143418569),(1565,67103352950408152362049574),(1566,70126220906306276918108296),(1567,53332488609824),(1568,140754602934444),(1569,216198623388565511),(1570,1824027674583752780),(1571,1783495277937418316),(1572,1004420927826411592),(1573,4649138005708783386648),(1574,14967038156),(1575,140202162454711),(1576,563012082606932016),(1577,436900845800652817),(1578,122060220317767),(1579,122060219670551),(1580,9297978721614351212598),(1581,4612194980717128228932),(1582,486444291670548557),(1583,68726725247067),(1584,8523395679932774949014),(1585,574473094970082794893887996036),(1586,574473094970082798742581878982),(1587,65289669010057028514799751),(1588,67103352950434537419497510),(1589,436892599463739424),(1590,3800484178484821090336),(1591,463924644064911433),(1592,563005485335814217),(1593,12027664488512367419431),(1594,2990405),(1595,13466573575556983988228),(1596,33853944789819434585333764),(1597,463906499438460975),(1598,463901001544548359),(1599,255033179546539802132117340164),(1600,56631426162767),(1601,14462814868921438027822),(1602,1148538315999994054),(1603,55531511914501),(1604,631416522428858306711823810598),(1605,563017030878896181),(1606,4132561619851005083694),(1607,1992356458997280194564),(1608,571992890830938144),(1609,77379554490087314904653984),(1610,9445746394416597770400),(1611,905307647540011140),(1613,65289410679069454651039877),(1614,2408769074122888558802038175874258175773507716),(1615,348491185430730741382270250912280632098960),(1616,9335137974922451017888),(1617,55531511914569),(1618,454910296508121096),(1619,69521536635570077278847113),(1620,999917878961954969),(1621,1148557009173881022),(1622,508960090515644448),(1623,508960090381090833),(1624,7969822190145161461895),(1625,508963389319012425),(1626,84122774061188),(1627,77380661164111953577476256),(1628,6752269527285920596103),(1629,122606351818844),(1630,463918595744276548),(1631,83019436843093),(1632,30225949719762040749342724),(1634,455617247499303311754627047497),(1635,572025878663045180),(1636,572019281391935567),(1637,1842020078028251140),(1638,161084493905996),(1639,7121298999747664085137),(1640,508946894630887441),(1641,77380144848956865694474416),(1642,59380406591556),(1643,563003285842878496),(1644,77380144799411771631280288),(1645,77380144799411771564171424),(1646,6376087637),(1647,391858252256043033),(1648,314467298897634611162333487129),(1649,53330676228118),(1650,9445881516150320775343),(1651,77380661294717441678770326),(1652,77380144799411771899830473),(1653,77077913344508114605703313),(1654,1153061708514517214),(1655,441397847553171511),(1656,140202162692249),(1657,1085491219885859020),(1658,9445881514501254799550),(1659,9445881516150522241214),(1660,77380661380287484470304921),(1661,7969862735735947444372),(1662,64987179224159199817810068),(1663,1153061708313141438),(1664,42041724001885539835292774635983650992),(1665,6789163011584847675537),(1666,436884902143926289),(1667,4686035998007800373303),(1668,9445881507353825247377),(1669,122060287959175),(1670,68723839262773),(1671,328780366661992465),(1672,508960090515251217),(1673,7121289990348714901657),(1674,76472860125378542650794137),(1675,572025879736934462),(1676,968373436022988947),(1677,8302025743848535875744),(1678,1139534415481462938),(1679,1153061706366836926),(1680,8781695141207319584934),(1681,77379554490087314971697305),(1682,571992890495352854),(1683,571992890495377430),(1684,508967235931734033),(1685,508967236401635369),(1686,562985691106394148),(1687,77380661380308926490812592),(1688,1062977070777794597),(1689,69521425955105635424600198),(1690,100616455241791),(1691,120411020517526),(1692,72846340934460285912645768),(1693,65289410679057909309161607),(1694,65289410679070554162667655),(1695,140200014823574),(1696,9445746397716004733009),(1697,9335137994716412084412),(1698,9335137974922383720601),(1699,13503584177088541343783),(1700,1040432681274646678),(1701,65289410679062857581273238),(1702,68009493773195773224362134),(1703,14647174191377277050886),(1704,9445746397716005126337),(1705,9408663718793965224006),(1706,4612122903329531928601),(1707,99516071190662),(1708,1144046262788145329),(1709,47834460635158),(1710,4685878361574743728183),(1711,88859848212345678522023942),(1712,34155954870293305093595161),(1713,140202833797313),(1714,563003285440069692),(1715,901253294632539205489865859109),(1716,123709689569481),(1717,855785096552431769),(1718,6789194545579406041221),(1719,67103426629303556386209934),(1720,4543789653634645879776375574003857),(1721,2545920927288229289990),(1722,391858251249369095),(1723,12027736547755672788998),(1724,1405115744344913376794941379945371489070530564),(1725,572017632124526614),(1726,9445602264933595422873),(1727,140754602876991),(1728,1153061708514517182),(1729,490936345016475718),(1730,1153061705090981983),(1731,77379554359468630516039833),(1732,1148524020670898357),(1733,572025879535558743),(1734,68725987008597),(1735,110016861820450416188031036),(1736,3579091739247060246597),(1737,1153060607592603709),(1738,2515266401832911423232570233929732),(1739,18777313057047181392524342728432074756),(1741,9445746396616225054880),(1742,12839492372788973043793),(1743,77380144799410671918325920),(1744,114905475432480),(1745,122609573044256),(1746,436884902009765913),(1747,65289115463598735545761925),(1748,1040449724912705683),(1749,633902075796053850299794063534),(1750,77380587593332632860598448),(1751,1148557009375518910),(1752,463926291520200745),(1753,3800484168587807080484),(1754,778601280000094208691388613025070215335663576753771692036),(1755,55528894382085),(1756,463893304023654407),(1757,1148557009174143198),(1758,463901001544704022),(1759,2990417),(1760,463918595274121235),(1761,2576145827059595889961264136372228),(1762,33539064520742),(1763,463901001477644326),(1764,761192459464155268),(1765,495452590436966473),(1766,495452590638293065),(1767,47832447000584),(1768,106115154485398),(1769,139103322218702),(1770,77380144799411771899814089),(1771,6644531285),(1772,9297726534876007923736),(1773,423386199231766547),(1774,116560313360519),(1775,255042852133805447216663412740),(1776,17115717215089039464917264092310323204),(1777,4649011904371877331020),(1778,508962289807368260),(1779,508962288800735305),(1780,47832447107091),(1781,563017029335531597),(1782,13503584176538181550119),(1783,4543789653634535239848178455068820),(1784,391859902127611912),(1785,1747451634491105284),(1786,65289927187903518518485139),(1787,68009936535594184767242373),(1788,77378373754334915199312032),(1789,140202699505868),(1790,72240106916522971331068040),(1791,1148544913472209071),(1792,6789122479188067025031),(1793,1080973868241920017),(1794,110016824881920224040419396),(1795,563003286044188752),(1796,309519165997522238921828179974),(1797,1148541614467629206),(1798,869295344739205270),(1799,53332421533776),(1800,62127776063527),(1801,77380661308244735383117984),(1802,307043285955912527111399260236),(1803,14757823148216879308818),(1804,84023517582450822507331602),(1805,999917878961578119),(1806,122060287959187),(1807,123709555400851),(1808,8523409192380991725769),(1809,69826371084375),(1810,30830486416546749686530052),(1811,4685900884520682864686),(1812,4027015221),(1813,1148557008301703351),(1814,53332622811168),(1815,29319771904421381364203566),(1816,30829305680793252013326340),(1817,9297992271997732044824),(1818,117662039179350),(1819,1071983720276877513),(1820,463924642588205063),(1821,7896107245602079424593),(1822,1071983720276615337),(1823,8412679160296561352741),(1824,563009883046584356),(1825,21762140573662811898560516),(1826,3689528979069178265604),(1827,2140065532221638107142),(1829,508967237542551600),(1830,60480052158502),(1831,495452587550908438),(1832,572013781216305199),(1833,55528894382121),(1834,8560118009301034123397),(1835,3542193746401240399948),(1836,65289410719601851297374341),(1837,314474552341826793549437788213),(1838,572024230469533775),(1839,55531042127945),(1840,572004986935435337),(1841,1783478785128718412),(1842,13503521126143398363185),(1843,222854899623056136557652131844),(1844,990909029500002437),(1845,66498890031625530464845957),(1846,391847256133115929),(1847,68725986992210),(1848,572025878663061566),(1849,963883583378350217),(1850,1085498367584018598),(1851,454892702644117512),(1852,391853303446970393),(1853,30830929165428868883472390),(1854,968375087236694169),(1855,4095641109555126394930),(1856,463904850171043881),(1857,463901001410486280),(1858,222855504085979446974875844612),(1859,508960090381033489),(1860,29017540449518823783596048),(1861,68723436609589),(1862,391843405828792327),(1863,391851654179504153),(1864,549493036447842323),(1865,14647264289761727758386),(1866,4685914399718014181426),(1867,423386199232012307),(1868,65289927318509556509859976),(1869,65289927187904618030112904),(1870,215426352397745645625091866628),(1871,572008833883758630),(1872,391851654649405465),(1873,436900846203625504),(1874,9408848383424473071670),(1875,7932928701997742456968),(1876,968378385838825638),(1877,1842007985816510510),(1878,240188478282967622498522669102),(1879,3800267998004716560388),(1880,3800484189480675614761),(1881,25993934493259411985842180),(1882,238717171281231877),(1883,436884902143983641),(1884,19663372334),(1885,2140056525022383349764),(1886,68726725238869),(1887,7932955736791659626649),(1888,999917878962077849),(1889,328789163828871193),(1890,4649083970761202810926),(1891,1035941177416278183),(1892,34156250045217882583433274),(1893,563003285440045109),(1894,4612194981816908029993),(1895,69827377856572),(1896,4685981954812271992864),(1897,255045269358156281734655688708),(1898,314474553005990655443782434874),(1899,34156176249234388490338350),(1900,14647043587536429703177),(1901,2140070035820258713604),(1902,563003286044237904),(1903,563005485268770889),(1904,32989308690468),(1905,572024229798355023),(1906,454910296508039221),(1907,8302025743299115614368),(1908,68725584339012),(1909,563005484866117705),(1910,25993897608793307228454916),(1911,4095641094160554164232),(1912,37480242610805455710265348),(1913,454917444138770437),(1914,463926292795170823),(1915,2271810629665761323893946283327497),(1916,69826370871355),(1917,824258248752439446),(1918,436901396496424985),(1919,572025879535263803),(1920,8389091381),(1921,40134926082070),(1922,549493036112338963),(1923,360328106927792153),(1924,68010268698602296885641361),(1925,283753167957860360),(1926,17531453733448356548722692),(1927,490945691066671136),(1928,508942496182009897),(1929,423386199433338905),(1930,68726725271643),(1931,15053106176229332729888),(1932,68726724976693),(1933,1783495279011291194),(1934,855784546662424726),(1935,4575224926977527496780),(1936,314474250221097398578958753868),(1937,454907547997511750),(1938,4575224926977527496773),(1939,436895898468458528),(1940,38388006882170751781756986),(1941,4169459600602197123105),(1942,508966137762521136),(1943,563017031214809165),(1944,52232104517700),(1945,563012083211083856),(1946,1013431976379195575),(1947,3763397025106588131334),(1948,222109872169023),(1949,572019281995808830),(1950,563017029469773901),(1951,508946893221715985),(1952,12684025909),(1953,92364815900697),(1955,67627347927078),(1956,572019281996005414),(1957,558481542260146222),(1958,360328107062009873),(1959,508950742586228783),(1960,14647106637931078631428),(1961,56631426015279),(1962,65289853400911829846261893),(1963,77078319199900433156407486),(1964,2398355985748178935849),(1965,7969898772232433369169),(1966,105014568083509),(1967,815242802288050230),(1968,139100301328436),(1969,47831507476487),(1970,98531217785703672605704233),(1971,9408924975959052632247),(1972,4575080789796601577508),(1973,62128782958640),(1974,140204712927415),(1975,2069028635076703945660931598630918),(1976,310774765319159813),(1977,9408852888123545190424),(1978,1148557008301703358),(1979,123616465476733266517180420),(1980,52232909922372),(1981,21103725745757153064187737400039448580),(1982,9335065921172810563638),(1983,454917444139106381),(1984,91269532467254),(1985,1148550411634614455),(1986,441403896880578610),(1987,76171219006820383447810102),(1988,31133160620332525237379111),(1989,68725584339004),(1990,572025878461669447),(1991,572025877991931983),(1992,1012661249297608006050383077380),(1993,48855051561269917769169213553247305732),(1994,4888635183343634662821144357437576),(1995,14610258207224705490976),(1996,12839492374438441771084),(1997,508958989997170729),(1998,2089311044680208033113542966165508),(1999,4549524899728990187664782655207882526489198596),(2000,274849892356520640150032039990),(2001,88255274414896243317981188),(2002,14905252968024146075666),(2004,123616428434603792144596998),(2005,88859811120683203371794438),(2006,319778115947659271),(2007,15053115173532311601228),(2008,88255274414892394825711620),(2009,2535578529251835695787277539573806),(2010,869294243952181302),(2011,30225949715258441121996806),(2012,68726724984891),(2013,20771459311631945009433520053399593006),(2014,2028476196176672308781893372026902),(2015,37935298846725),(2016,450407797197316118),(2017,11658900736126696726579),(2018,133406474241062875926597203564614398312454),(2019,37480242588286357860892741),(2020,6641395388264651079732),(2021,4575224925327924543566),(2022,855784546662293654),(2024,4575224925328058785870),(2025,98964368818228),(2026,6678288876409251594264),(2028,68726725025851),(2029,72542190500184229759320105),(2032,9408740297033415983158),(2033,2069053397503233977329353310126084),(2034,14942105907280298000390),(2035,11419096709591488517494840943821032655660850921477),(2036,2069053395691210442093899534450694),(2037,1825632291587963895034968969199622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2703233,get4 s2703233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2703233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218c278855d1a29 0x1e9442c885310c2 0x330400c81ef049e 0x312c07989371f6e) (w 0xe4209850f0df6 0x1bee46c84a30992 0xe2c00c8eef077d 0x10ec3c58db50f02)) (q (w 0x128c26480391252 0x3ed4411495391b2 0xdfc6c4837c92eb 0x25d449b890e965f) (w 0x104c28780e712a6 0x145446c84a30992 0x25d2487cf430df6 0x2ae4079843b1252))) (q (q (w 0x243c00a83df1f6e 0x20143b286fb0a2a 0x12dc20980e71e86 0x128c2648039096a) (w 0x120a183c30711b2 0xee47c444838dda 0x1d966a7873e8df7 0x3da487c2e90cf1)) (q (w 0x2f9c55c870f0006 0x3dc249bc5110826 0x19ec4184953802a 0x2aa61668aa89933) (w 0x1464661cb8d1045 0x1f0607387c09a9f 0x128c25a8d4f060d 0x3d2454d8988860f)))) (q (q (q (w 0x36260eb85c29537 0x366619a833b0425 0xb2443a4db5857e 0x3f9460d4e49903a) (w 0x3d167af88049ddf 0x3eaa2e2c5cf0b89 0x10ec3274f5f8e62 0x13c444b4f718866)) (q (w 0x3e9e01c8c8e9f13 0x3ed646c84a30992 0x239a7e7c2530e7d 0xa8415181ef06ae) (w 0x104c24180150032 0x1a342004fd7896e 0x1acc358843b1fbb 0xd1e1a683469fbf))) (q (q (w 0x19ec4404fe5857e 0xd5c3a28fde9fdb 0x10ec78f4fef84a2 0x3fc635886b30d1a) (w 0xf7c1d981c903d9 0x1cfc3bc8733072e 0x3fbc7f883231e72 0x6447f68fef973a)) (q (w 0x3ed414782a1053e 0x1a4c46c84c90072 0x128c25a84b70826 0x3fac19289809fdb) (w 0x24ac0c88cc111d2 0x132401c828b01e6 0x12d425b841311b2 0x3fb67f689818946))))) (q (q (q (q (w 0x22143998a2d1f55 0xbe41138d430e7e 0x21fc4408671051a 0xa8415181ef03d6) (w 0xe4c00a8fd71256 0x143c7f68003031e 0x132401c84b5096e 0x3d0c18388d90946)) (q (w 0x3fb629584089a87 0x13c424b85d507dd 0x3fd62f987c29fe7 0x2606495818f1301) (w 0x21bc46082cd14d1 0x3fde36781890cf6 0xb347fcc33d06f1 0x64417c867b10de))) (q (q (w 0x3ed414782a1053e 0x7227fdc1890d9e 0x1cec7fb8731145a 0x19c414682f9044e) (w 0xa8415181ef03d6 0x3fec0c78393002a 0x12dc46c84c90072 0x1aca7fbc9810946)) (q (w 0xecc7d54ffb8c32 0x2dc10e4ffd87be 0x1c027ffc1ef016f 0xa2c4744701864a) (w 0x3d0c7fb8bb891d3 0x3ed26a1c3071a86 0x6441c982a1051e 0x23a27fbc4a3096e)))) (q (q (q (w 0x350c41748e98322 0xe47f788869a87 0x12dc20988d90992 0x3fbe14f84a3096a) (w 0x400628a82ff1e51 0x3ed4147829f1fde 0x104c264818f0322 0x3fbe25184b5096e)) (q (w 0x3f5c44385151e51 0x3fbc150828f051a 0x104c46c84c90072 0x3ca625184b5096e) (w 0x13c1ef8f890271 0xaec12781af03da 0x2404166833d06ea 0x3e261aa881d10ea))) (q (q (w 0xa3c14f82f92002 0x104c26488d901ce 0x3ca425184b5096e 0x16b449483049fdf) (w 0x1b9439987591f56 0x7bc14682270e7e 0x5415082a303d6 0x23642648039031e)) (q (w 0x22ea801c4a3096e 0xa3c14f8fef2002 0x3ca41aa90031f6a 0x132425a84b70826) (w 0x2840264f298946 0xc1c4c08f28809b 0x1e1a6a1cf431a86 0x239c3568fa50876)))))) (q (q (q (q (q (w 0x1ccc7d54f298ce2 0x7ac39f86fb1f4b 0x23544698ab89fdf 0x1a3c17186b0a003) (w 0x3ce411986b2a00b 0xf7c5c5830503da 0x39ec3c389550ec6 0x146428b851117ce)) (q (w 0x3dec6ca5007a00a 0x4014803843b075e 0x3ed4147829f2002 0x23642648039031e) (w 0x3fdc28b8511096e 0x365625184b50a32 0xa3c7eb90031f69 0xe425a8d950542))) (q (q (w 0x260446c84a30992 0x26066a18f43060e 0x9540f682330ca5 0x172431485bc8ca7) (w 0x22d47b688c49a87 0x12442044d9590de 0x3ed62c38f7b890a 0x3f5e01c818f191d)) (q (w 0x3e9c00a8eef03dd 0xe47eb82a1051a 0x207455488869ddf 0x145464c88d110ea) (w 0x63c0c88cc11fd6 0x1a641824fa78826 0x1cc47fe8cc10f86 0x104c4e686df0eba)))) (q (q (q (w 0x132401c84b5096e 0xa3415188d90946 0x14541824fd78542 0x89c3728fef0eb2) (w 0x3f5c00a81eb03de 0x3e9c15082a3051a 0x12dc20980e71dde 0x128c2648039096a)) (q (w 0x19ec6ca4fa791b2 0x38447c388cc9b2b 0xf7c1ee88c903da 0x359c3284f878766) (w 0x1de47f987cd119a 0x3fa41cb88970b4e 0x22ec40e88c31f0e 0x128c28086791b2a))) (q (q (w 0x6441d684130702 0xe5a7c3c2510602 0x1ea43a98777075e 0x1ea620985230f46) (w 0x1e443ba83b3072d 0x14047c386790e7e 0x128c17d83010f52 0x1e7a7c3c1910826)) (q (w 0xebc1d98fd78f0e 0x1dc41dc858e9fd3 0x19e47f483971572 0x3fce20987a90d2e) (w 0x365445d8f89110d 0xbe42518ff30a2a 0x3fa43c386909f13 0x3e1c7c44691875e))))) (q (q (q (q (w 0xa3c150829f0322 0x12dc0738fa70006 0x128c2648039096a 0x26047a1830711b2) (w 0x3e2616681349f0f 0x1cfa7d3c4f10269 0x105c2fa4ff784aa 0x147428a878a9ffb)) (q (w 0x89c10e81eaa007 0x3f3e4e6873f1f9e 0x3e62770c2ff1dc1 0x2cc1354f9987f6) (w 0x2de05b81ec8167 0x401e5758fcf03d1 0xecc20087390391 0x25d44135009875e))) (q (q (w 0x3fac3cf8f8492eb 0x12d425b81910826 0xecc251828b1256 0x2c9e59381e8a017) (w 0x12d425b84131981 0x140417487bca01b 0x1ef60c7892a8a03 0x128c5cd900b2019)) (q (w 0x2ca805c7bd0dd2 0x1a82059cfff03ca 0x3cc8054fff882a 0x8e439f500b81ea) (w 0x403e14882ab055a 0xbbe15882ef0cf1 0xc1a808c6710d35 0x3e1c46c84c92016)))) (q (q (q (w 0x36442594f878946 0x1a44487829e9b23 0x128c7f48feb051e 0x144428b84b70d23) (w 0xe46c890138946 0x405625188d90992 0x132480a85191b21 0x163c3d04d918946)) (q (w 0x1dc43bb82fb06b2 0x10ec1cb829f0af6 0xc14788d50866 0x132401c8eef126e) (w 0x145c28888d90946 0x128c26488d92016 0x3edc75a47779b22 0x40043cf47a19982))) (q (q (w 0x1d8c18282e90cf2 0xe5c14f877b0ef2 0x3fba75ac003051e 0xa840f5828d044e) (w 0x3edc3d0818f0f7a 0xe43bb8eb51982 0x364446c84a30992 0x128c25b85170a22)) (q (w 0x26047c384a3096a 0x3e1c2518e6f1e86 0x38447fa4777860e 0x1e143e789ad1aee) (w 0x1ba480387431f9e 0xe24147828d0dda 0xa8428b85190726 0xe40c884b5096e))))))) (q (q (q (q (q (q (w 0x3d0c25188d90992 0xa9a3bbc7771f0e 0x1ddc18347a185a6 0x225c22c8f4c860f) (w 0x33ac4a585871002 0xed434847778d8a 0x21bc5cc88c08d23 0x10c0ed49818cf6)) (q (w 0x14dc4c0883699d7 0x234433d88c49303 0xed47f549819302 0x13c466c4d918706) (w 0x26064c0830699b3 0x1f3429e87ab1f31 0x337460285f3173e 0x64425184b50f86))) (q (q (w 0x3ad601a8fac980b 0xc1a777c03103d5 0xdc7774c05980a 0x260275aceb5099a) (w 0x3c9425b4981980a 0x150c2a28fca980b 0x128c4c083070a7e 0x233433d88c09303)) (q (w 0x1b2c366887e9ddf 0x195c2b78f1e9e9b 0x12dc66e8413162a 0x3e1e12f8f6b096a) (w 0x3cb27d6c4150cad 0x207a796cf1f082e 0x3db4412475b8eb6 0x3dac27e8f2c9feb)))) (q (q (q (w 0x2bd47d684009e5b 0xc1c2518f869f5b 0xcfc5ac49819302 0x400657585b09f0f) (w 0x2d62803cb9710c9 0x209a5acd0071666 0x14dc41c8b590d86 0x26064c08307106e)) (q (w 0x14fc2a185451fa1 0x1bb24c0c981060e 0xa841c984bb051e 0x64425a84b70f86) (w 0xa3c21c8e9c96b3 0x12dc1508b590726 0x64475a81910946 0x3d0c251898116b3))) (q (q (w 0x3cc36d4981860e 0x148c3d487a3099a 0x3cc0634fd18826 0x1a4407984cca00f) (w 0x14fc7318ab9139a 0x33742098fd10a7a 0x35d43de84b5096e 0x260418384a30516)) (q (w 0x17c2348c9811736 0x9443e384011ed6 0x63c3ef86db0dda 0x260614f828f0546) (w 0x255402b8c1b1885 0x1b92621cab90f0e 0x17c40f687c704a2 0x13346958031006e))))) (q (q (q (q (w 0x310c21c8435087e 0x19c4146869d1302 0xc04151829f031e 0x33047f58e9c9303) (w 0x16d2621c4a3051e 0x1ec40da8549148e 0x1e2c3aa89550f22 0x16d40f183e89d3b)) (q (w 0x3f463bd879b072e 0x402e0f381e30471 0x1dc42c781b50b69 0xcb480583e9072e) (w 0x15147e8876d0e8a 0x3a7421a8441087e 0xbfc34b8ff30cf2 0x146462182a1053e))) (q (q (w 0x337425a851d1302 0x11ea196c4a3096e 0xfa40f6825504a6 0xed402b87950366) (w 0x6ce55c875512aa 0x1dd43e68ff71b1d 0xfa40f683970ef2 0x10d42668031006e)) (q (w 0xa3414d81b30872 0x1e7a14dceb50ce2 0xfa42da83970ef2 0x10d421f8031006e) (w 0x3fcc0d98679099a 0xa6c14f82ff0d2e 0x12d428e8519065a 0x6ce25184b719ba)))) (q (q (q (w 0xa341138fef1f89 0xa840f581ef0cea 0x6cc000818f002a 0x12d425b8cdd0a3a) (w 0x18a473a41b38946 0x94412f8fb28537 0x3ce42a4432d8a3a 0x1d543d8832d06be)) (q (w 0x147427e85190f0e 0x5cc1998360865b 0x1d0c10587210ed2 0x17c43c887ca8a93) (w 0x6ca4c0c6790d3a 0x2d6434883071e86 0x6ce1838f430946 0x10d421f86ed1fa1))) (q (q (w 0x19e42668e9d01e6 0x147417f86971fe6 0x24ac66e829f0a32 0x35d43de84b5096e) (w 0x16d25acc4a30516 0x2d641834c438372 0x6cc5cd81b30d22 0x29fc1ef8f928367)) (q (w 0xe5c37680c3099a 0x205427b881a8d23 0x22ec33f885889ef 0x363e3bc872a96b3) (w 0xdc1f48fb1072e 0x10e421a84cd0062 0xdc2664e758002 0x1cac1da80571f62)))))) (q (q (q (q (q (w 0x473a87871572 0x12dc66e8fc69ceb 0x312a7c9c3070946 0xc1c7a18f930a8a) (w 0xd445504c4b8366 0x376433f8fd29f27 0xc1c7a18c4b0a7e 0x3a9440a4c4b8366)) (q (w 0x4140be8fa69d4b 0x21b436588729f4f 0x203456388889f67 0x2c760798b1c9f8b) (w 0x133274ac2931d2a 0x540f583bf055a 0x19e437680190716 0x1514251879f1d2a))) (q (q (w 0x6400a81ea9d2b 0x3d827e3cde90dda 0x8f44f84f618cfe 0xb4c1a2896306f2) (w 0x34ac44386c90f4a 0x13343bb80e7119a 0x378c21c8435087e 0x22ec0be853711a2)) (q (w 0x218440e8f21047b 0x337428784131ec2 0x1dde25184b5096e 0x3ec23d2c29b1199) (w 0x3d40db84cd006a 0x195a790c7270dbe 0x2fe435d4f6184be 0x310c2d9860f0cea)))) (q (q (q (w 0x6cc3bb4fb18372 0x3e7a7a1cf43060e 0x2d561908b1d16aa 0x218a177c29105dd) (w 0x1332567c851159e 0xb4c4054f9f877e 0xb4c4c14fd1858a 0x269634589a49307)) (q (w 0x20527e2cfc510c9 0x33627e9c17b0306 0x6244174cd98d8a 0x402e3688a8e9fdf) (w 0x6e474a5015906a 0x22f274acfc70f02 0x253a752c8591d4a 0x4c409a804f07d2))) (q (q (w 0xa2280bcfef05a6 0x9341bc80a7061e 0xd144b18a4b12b6 0x20bc41c800f0d92) (w 0x39c80b80d701a2 0x378c21c8435099a 0x3fbc28e830719ba 0x77c25184b51b1a)) (q (w 0x8c4402882705a6 0x77c0d9882303be 0x37b470a8ba6814f 0x3f1c1bc87d90372) (w 0x2f9c5f58e750f0e 0x12d425b856f0a2e 0x14f429c817b068a 0x2074468877705a6))))) (q (q (q (q (w 0x128c0538c4b10c2 0x77c11881b3060e 0x25ca053c8271932 0x2014412824d820a) (w 0x3a52144c8231fa2 0x27e480187871cea 0x15142a181b30946 0x147434381df060e)) (q (w 0x23dc25b828912e7 0x209c0d982310946 0x14fc3bb81df014e 0x6cc1838231014e) (w 0x10e46f140a783be 0x1c443834289899a 0x3a4c39f471181ee 0x2fae17e86970eef))) (q (q (w 0x1a2c0b987211835 0xabc5f5898106c2 0x5cc1b14e95855a 0x7a4033822f1fa3) (w 0x1c8c3bc819b072e 0x1e6c3cf82510e5a 0x1a5c33c8fe317d6 0x19c0f28fd097d7)) (q (w 0x1da41cb833307d2 0x1d0c105877b0e42 0x2fac2da81b50e8a 0x10fc2668c8f0186) (w 0x39d46f18439086a 0x9742a4433385fa 0x19c1cb454984a2 0x1cac390877902e6)))) (q (q (q (w 0x2fae0f481ed0336 0xd945f5822f0ec9 0x2604345854906be 0x7940b983649303) (w 0x1de41cb83e900ce 0x17c43e787cd0e46 0x16bc2da866d0d3a 0x34ac64780c31302)) (q (w 0x10e421a843f099a 0x6cc1998e751bc6 0xc1c66e84b70462 0x128c25a851d1b1a) (w 0x1c420f2c1df014e 0x7bc266825104be 0xc00c80151fce 0x147425b8e751b1a))) (q (q (w 0x6cc0538cdd096a 0x128c0ef8231060e 0xcb417e8e9c8667 0x1dd434886791fd2) (w 0x1e2c55c872d0e72 0x7942a2868713f2 0x12dc0d98e750666 0x14746c6830719ba)) (q (w 0x77c05384a3096a 0xcb618f874283cb 0x26940b98c1b06c6 0x37c438e879f00ce) (w 0x39d48068f210dd2 0x3cc21f8c430366 0x25cc6f18439099a 0x14746c68cdd096e)))))))) (q (q (q (q (q (q (q (w 0x29c1838231096a 0x5ce0f284a303be 0x7ac128825d1d29 0x5cc00c801503de) (w 0x10fc2668c431a56 0x25cc6f18439086a 0x14746c68cdd096e 0x29c0f284a3096a)) (q (w 0x29e0ef8231060e 0x37b44648e150f49 0x234446181af0372 0x3f1a0b9c7870fb2) (w 0x2f9c0b984b71cea 0x14e447b856f0a2e 0x312c7a1853d0a7e 0xc1c2518c99014e))) (q (q (w 0x1a82053c1df0366 0x5ce2f38adb1482 0x378a0f2c6fb1b65 0xc40f6433389fa) (w 0x8cc11789388d23 0x1a1c5c381e90df7 0xa540f287428e23 0x16342ce86950cf2)) (q (w 0x1a5634a8b2483cb 0x10e426680e712e9 0x128c28e83070666 0x77c0d988f70a32) (w 0x1a742cc81e48f4b 0xa540618303099a 0x1d0a4b9c58d0cf2 0x7a41308e651dfe)))) (q (q (q (w 0x1c447d581c900da 0x1a5433c869d0b2e 0x25cc73d84cd0186 0x1e1c3ec8687000a) (w 0x1a7417282968393 0x3ad42cb85990cf2 0x1be43b181c90dda 0x151434389f90e72)) (q (w 0x12dc1c983890f4a 0x128c47b84fd0a3a 0x77c11881b3060e 0x34fc43141c9814e) (w 0x7a40d78f45109e 0x3e9237ccc1b052f 0x94412e873f00da 0xbf437c86f7052e))) (q (q (w 0xe4c2ce866d0d3a 0x3364439406d8712 0xa5e405887710ce 0x207c40d86c509ed) (w 0x217c3628b9689ef 0xa5c27b8fcd10c6 0xd7c1b2831902ce 0x19e434586970a92)) (q (w 0x1a54484806d0b2e 0x3ccc75280e70186 0x10e421a843f099a 0x12fc25880050666) (w 0x14dc0d982310946 0x36340ef8be1060e 0xe240e488f70a1e 0x3ee42a4406d814e))))) (q (q (q (q (w 0x1a5c5ee873e852f 0x1664128829705fa 0xc475a81ed0b2e 0x10e42668c8f006e) (w 0x128c1c9806d1bc6 0x29c5f082310366 0x72447b84fd1b1a 0x128c25b81df060e)) (q (w 0x1e1c0f28e7a80db 0x2f5434e41e5800a 0x79426680c30d2a 0x3dba0f2c6870e22) (w 0x1abc14a80c3148e 0x7942cb8f390cf2 0x1e1c34384a30712 0x13f40538be10a8a))) (q (q (w 0x12dc00281df060e 0x72403688f70946 0x1a7417e873c83cb 0x3ad42cb85990cf2) (w 0x79425b8393139a 0x1b42a286870f16 0xc1c25188f709fa 0x7240538be10366)) (q (w 0x35746f1406d83be 0x13340f2c4390393 0x2f8425180f3163a 0x13f428c80a700da) (w 0x403a14ac1df060e 0x164c34a89a51f9e 0x2cc6e24297939a 0x1a7418180950412)))) (q (q (q (w 0x1d743a586ff0c9e 0xa5c2ce866d139a 0x110421f84cd02ea 0x1c7c8018439086a) (w 0xc1c2518eb5139a 0x6cc28c806d17c2 0x23dc14a81df0462 0x2ce05383890726)) (q (w 0x8a415886710d39 0x11040d88175016e 0x1cfc04a8303086a 0x1bfc38f875d2006) (w 0x14645f08307139a 0xa540ef82310366 0x16641c4839311ee 0x29c0598597134a))) (q (q (w 0xada04ac4a300da 0x3d40db84cd03ca 0x1b45f084a3012a 0x23dc27e8519014e) (w 0x128c25b81df060e 0x2ce7e78b26812b 0x2de4e68593134a 0x2da059c9cd0165)) (q (w 0x2ca05bc5991d6a 0x1674336869d05fa 0xc7c11c40b39d6a 0x306c220843f0362) (w 0x273437490030e7e 0x3d45aa828882eb 0x2cc2cb89a502ea 0x128c1c98389016e)))))) (q (q (q (q (q (w 0x29c0368be10462 0xc1c27e8519012a 0x12dc47b829503be 0x3e747cf406d8946) (w 0x1d0a04ac00501e6 0xa4415b8f650452 0x35d40db8ef5099a 0x1e0404a89cd01ea)) (q (w 0x14f429c8e630f0e 0x2e345678860812b 0x1b429b81b30a7e 0x3e72059c1df060e) (w 0x30cc77a8f7f1de6 0x2de05384a30b1a 0x5d633f806d106d 0x218468a84f114a9))) (q (q (w 0x6cc0ba88591012 0x1b42c885370462 0x2cc05388f70a1e 0x2ce41381df060e) (w 0x1af435f860f1fb5 0x213c4318351172e 0x376447b856f0cfe 0x1b429b81b30462)) (q (w 0x77c183853f0166 0xe4c1c7809482eb 0xc1c25189c90966 0x6de0ba81df014e) (w 0x128c1c983890129 0x5d405381df060e 0x128c25b81b70a2e 0x39247d38896812b)))) (q (q (q (w 0x218440e88751176 0x6de33f881c82eb 0x8c40d9806d1fa9 0x1b40d98fc903be) (w 0x12da0f2c1df012a 0x29c2518f1f071e 0xa2627e809500da 0x77c183854511ee)) (q (w 0xa2418341e583ca 0xfec11e428983be 0x23dc28784fd0512 0xc1c2518861103a) (w 0x77c03682310366 0x19fc404406d812a 0xa2633f806c847b 0x116430786291fb5))) (q (q (w 0x1b040be85871b76 0x8f4144886310ba 0x143c27e80b7105e 0x6cc118806d11ee) (w 0x77c05983070a6e 0x2d52036c1e5012a 0x29c1c9838f1d0a 0x2c7418385450a86)) (q (w 0x77c059806d0642 0x1b625184b703ca 0x256413817f0fd5 0xdf41bc826d13e1) (w 0x2082053c3450d92 0xa2c6ba40b380da 0x378c21a8b6a816f 0x2aba0d9c5e71e2a))))) (q (q (q (q (w 0x7963688283157e 0x32da118c9c91131 0x2cbc136827713e2 0xa260c1882e847b) (w 0xde41bf82770671 0xa5e02883e8852b 0x5c2183c081001d 0x17ec2d1433384b6)) (q (w 0xfa227bc5d70342 0xccc39f45498062 0xc2c4a043338e3e 0x1b0c0bd895b052a) (w 0xce46fc46f985ae 0x1b0c14a83130616 0xde419a8940852b 0x250456a46ff86fe))) (q (q (w 0x1c4637f830b1566 0x40c0548d6f02c5 0x1cf65828d5e8153 0x1a823d2c5990331) (w 0x19c414e485d8602 0xb241638bb890bf 0x25ce2d581c490c7 0x3a4bac2fb0e85)) (q (w 0x217c34f4981821e 0x2344af485f8b32 0x5a43f5495f89e2 0x20a40be842c9483) (w 0x2b3e125816294ab 0x37fa56ac35319cd 0x29447f6435386a6 0x98c0354adb8b0a)))) (q (q (q (w 0x1ae0368f6b1be2 0x2b02592c60f0d75 0x5f44174ac195aa 0x2c9e0bc87ea95ab) (w 0x2cbe0b3857d08ea 0x23da5aac011001d 0x128c66f464b8c96 0x209466f880496d7)) (q (w 0x13f42518de30872 0x3f025eac8f70a3a 0x1a643284ba19742 0x2f565ea883697bb) (w 0x30125f5c413096d 0x128c4028b6b0872 0x209434988f709fa 0x378a5eac64b17aa))) (q (q (w 0x13f42518beb97d6 0x209a602c64b11ee 0x1c34410882f014e 0x37c2053cad500da) (w 0x312e52a8131009e 0x161c103865f0b45 0x1ac41a86c50bae 0x1b7c41886f3034a)) (q (w 0x240c4a7838b0712 0x2584007838100ea 0xb5462580d101ae 0x3d40798821105e) (w 0x1b40538d5b01ce 0x2b5408e850f0a6e 0x192c47b8c050872 0x356a035c82517aa))))))) (q (q (q (q (q (q (w 0x378c48d843901ce 0x23dc28e886309fa 0x3bea035c06b0c96 0x13c409b40a783a2) (w 0x1ac5c64bd5811a 0x146428e8de280d7 0x2dac21c88f709fa 0x2e860788ba096d7)) (q (w 0x1ac4114c059012 0x2576084895c80d7 0x312e47b8519105d 0x401a65bcefd1015) (w 0x644e68b1d05da 0x2dc14582a1096e 0x2a72176c7190946 0x164c12c82a1051a))) (q (q (w 0x385432786550b32 0x1afc307880d1036 0x2e5c1a886bd0d86 0x128c25b8efd103a) (w 0xbb465b853d0a6e 0x15bc28b8e6317ce 0x1ac47b84fd0a7a 0x32de33d88b4953b)) (q (w 0x12dc45d8ef10726 0x312c54e88150946 0xa7c17d8d78953b 0xe4c2c689cd051e) (w 0xbb44124cd9896e 0x14f45f385170f16 0x339e47b84fd00d6 0x212c443876f001d)))) (q (q (q (w 0x20cc51e8e149a2b 0x20d40d781d30c1e 0xd4435f89170d7a 0x20dc4b48b97020a) (w 0x1e2c1768ce71042 0x14f42b7851717ce 0x23dc27e853700da 0x339e54e8c4b00d6)) (q (w 0x2a7443682cf1579 0x2a76673806d108e 0x1e9a5f5c4fd17d5 0x2fac7cc87ad05da) (w 0x2a74176c4a309fa 0x1ac47b8c4b19ce 0x209c165891a953b 0x128c26680e7104a))) (q (q (w 0x14746f184391772 0x2a742b688f709fa 0x166439281989897 0x19c400c869d0db6) (w 0x3ac573829f0546 0x2014673c06d01de 0x10e462583011ab6 0x15b403584fd1bc6)) (q (w 0x312e47b851d153a 0xa8415187631f85 0x12dc7cc80190f5a 0x23dc2518ef117d6) (w 0x356e54e856d00d6 0x8e23adc75b1039 0xd6439786e5038e 0x1e8c14685af06ba))))) (q (q (q (q (w 0xa8c21c8441087e 0x148c09382a10f72 0x5400c80011e3e 0x12dc6ad8ef10826) (w 0x1b42518c4b0eb6 0x15b403588f709fa 0x2af441241c7953a 0x1e8e0c488268eb7)) (q (w 0x21e23dcc7e31105 0x2faa625c9351a96 0x25a43ad4beb9e62 0x3db441b475b80da) (w 0x71e3ad81c69ab7 0x1b44258f6d1079 0x640d98cc08eb7 0x1b1449584b7110a))) (q (q (w 0x13c409c858505ae 0x15b429b83db011a 0xe2c722892a8367 0x6cc4148beb0712) (w 0x10e426680e701e6 0x13f4287806d1bc6 0x147425180b70ada 0x71c5b588050f46)) (q (w 0x2cc54e88f700d6 0x6ce03581c71a1a 0xbb241ec9730cf1 0x2a742b688f70366) (w 0x357a035c06b038e 0x1ac41c41b38b1a 0x218c168886480d7 0xbb66a788f6838f)))) (q (q (q (w 0x71c42782cb10a1 0x332c7df84b6838f 0x10cc5f349738946 0x15ea54ec9730af6) (w 0x332c6f087851aee 0x3fac0b38127002a 0x3ac25184c901de 0x249414a883696d7)) (q (w 0x201446c84b716d6 0x14642888bb90946 0xa5603588f70a2e 0x3d6a5b5c2cb1049) (w 0x2fae093857b009e 0x174c1c98de11105 0x353e43c84a3123a 0x22c093816b0fe1))) (q (q (w 0x21e46a783f5009e 0xe046c883ad16d6 0x3bc07584b70992 0x145c14a892111b2) (w 0x1b425188f70a22 0x12fc27a8bb900d6 0x404a14ac56d0962 0x2a7425a4b6b8712)) (q (w 0x2364264880502da 0xa5603584a3052a 0xa5454ecf131009 0x59c50b429580d6) (w 0x165c2808678942f 0x6480685018dda 0x35be49588df096e 0x20da5b5cb6b096d)))))) (q (q (q (q (q (w 0x2cc47b85190df2 0x128c5b546f9852a 0xa2c6b74b6b8a32 0x1be637c88269adf) (w 0xa8414f8db70a01 0x19fc4114501896e 0x23dc28c88369aeb 0x35e618c89a89aef)) (q (w 0x17162e28f5d1b5d 0x39ec3c58cd9126d 0x35cc1ae86550876 0x146428880390aea) (w 0x1a8a49bc4b70a2e 0x9ec2ff82070436 0x20c26d9c6bf0bb6 0xfcc73d85d919b2))) (q (q (w 0x15ec7cb84590866 0xe046d98835126e 0x20944b484b7154a 0x143c1d680e700da) (w 0x35dc28b85190a22 0xe45b58829011a 0xbb425184c911b2 0x47403586f911ee)) (q (w 0x35ba14ac0b3052a 0xbb45b5829501e6 0x132401c88f70a32 0xa5603584a311b2) (w 0xbb642c86831169 0x209237ccff5106d 0x1ac46c80e71236 0x2dae4318824926f)))) (q (q (q (w 0x1ac54e89371046 0x20a41d98832926f 0x20845ea88251a92 0x29c0074cd980da) (w 0x336406880d7104a 0x39c03689671042 0x12dc7f58828814f 0xe407384a317aa)) (q (w 0x29c07985150a3a 0x1d44a7890292cf 0x35c25b800f1fd6 0x128c059896701a2) (w 0x145428e803901ce 0x2532053c0a701e6 0xb54410494d849e 0x1324036882f014e))) (q (q (w 0x208c47b88d90946 0x1ac14a8937171a 0x6480640a79046 0x22dc3f188b4926f) (w 0x19e42cb8ff292cf 0x132400c86970a2a 0x24ac14f84b5096e 0x1a742cc900c97ab)) (q (w 0x19c414780191b22 0x128c14f82a3096e 0x336601c83011f16 0xafa6b7c295105d) (w 0x209407389251666 0x20941658826924b 0x1ac46c8805124a 0x24960358a9d1772))))) (q (q (q (q (w 0x2ee656187e31191 0x128c2648cd91ab5 0x35bc492882511b2 0x1ac54e806b014e) (w 0xcfc13b837c924b 0x32fc55288270d92 0x247c3d188251042 0x24946b7806b00da)) (q (w 0x247c1458bd4923f 0x29c14a806b0946 0x642808e44923f 0x24ac25a84b70a03) (w 0xa2c05b88d901e6 0x1b4251891f0df2 0x247e6b780a700d6 0x128c2648cd90eb5))) (q (q (w 0x35bc48f806b11b2 0x353444b475b814e 0x2f6a5eac11d1c66 0x13c4709858514a2) (w 0x39c5ea88290d82 0x2f6e25184b50a1e 0x36545dccbb910e9 0x2f6c1ed83b30712)) (q (w 0x1d6c25184b7075a 0x23642648cd915aa 0xa546b7892500d6 0xa56053891f0946) (w 0xa2c07985011255 0x336425a84b7052a 0x247c46c84c90072 0x1ac03684a3014e)))) (q (q (q (w 0x2a8c559406b9072 0x25cc5f340a78dfe 0x195214ac16d0af2 0x9641b145018c2a) (w 0x8bc0e246ff863e 0x247e6f48b1d0eb7 0x14fc3e0c7c111b1 0x2a74411806b1b1a)) (q (w 0xaf2492c06b0a7e 0x25ce419833d03a6 0xc0a54ecccb13f1 0x20c452d8d1705c6) (w 0x402c341883512e6 0xa24343882f104a 0x15143c387610166 0x1ac2a186871e7a))) (q (q (w 0x2e844024973924a 0x25ce411882712e6 0x208c0368ba11265 0x24ce0598973038e) (w 0x24024b9c18310d9 0x43c68a4bdb8cfe 0x68c33f88751b6a 0xaf265fc2a7033a)) (q (w 0x27c443a833b0396 0x6dc5d08cbf0622 0x93c796433b80da 0x402c4668b5f11ee) (w 0x32468a4b5f8cfe 0x25040e58ab51ada 0x19fc5af830913e2 0x2f6c0368b591806))))))))) (q (q (q (q (q (q (q (q (w 0x2cc49289330676 0x209c49981b71742 0x2e84388884e8677 0x202443086cf0306) (w 0x2cc19d885910a2 0x20f219dc933124a 0xacc15a86a9064e 0x30141688826907b)) (q (w 0xcee059833b038e 0x1e7a499cf13036d 0xbac34a86790b4e 0x1a1c35690051f72) (w 0x19e42d38e7a85d7 0x3e8435646959b22 0x1a5255ac4a30992 0xbac55a80f30556))) (q (q (w 0x1ab401c843b0f0e 0x147428a84b70992 0x1a1c46b88f711b2 0x1f04155c06b0946) (w 0xcec15589330676 0x1b3c0c187108d2b 0x213c15588610f83 0x21444048f13038e)) (q (w 0x249419d869510b2 0x4146da41c78166 0x405219dc2a7033a 0x1a7441788310bce) (w 0x5ec341833b05f2 0x260a19dc6870a7e 0x67468981f911fa 0x269234ac2a70346)))) (q (q (q (w 0x35747138d170f3e 0x20bc0f288350bce 0xbe44f8869d044a 0x1e1c0bd84a30d2a) (w 0x15142a186871e7a 0x1ac29f833b104a 0xcee7f4867883cb 0x1bb40798293099a)) (q (w 0x20944a7838b0712 0x40c3b784b71216 0x3c4fc802f00ea 0x23dc06880d70a3a) (w 0x1b4251868703ca 0x2e3403585430a7e 0x1b40e3870d0166 0x71e03a8e008207))) (q (q (w 0x40e4118103104d 0x35f41bf8277066d 0x73403a81fc83cb 0x40c1558b8c839b) (w 0x13c469e41039046 0xa4401d8f368557 0xacc15b85ad0466 0xc8425184cd11de)) (q (w 0x12da34ac06d00d6 0xe2c733470d8716 0x1d541c886de8edf 0x16b411981c50e62) (w 0x1acc74f868d0876 0x1b4190893b01e6 0x236425184c90072 0xe4c7c8439180d6))))) (q (q (q (q (w 0x150c7de806d0946 0x1a1c79e84a313f2 0x3524419479f80d6 0x21663418830909f) (w 0x218668b861f1f75 0x13343cf83df0245 0x20c23cfc4a3096e 0x332c34188ef8726)) (q (w 0x104c20088050f3e 0x12dc2a2854311ee 0x205a3cfc06b0946 0x3c7a492c8190fc6) (w 0x23dc209853f0f3e 0x128c25b85450a86 0x1aba3cfc10300d6 0x10b443349338c32))) (q (q (w 0x4146a4493b90da 0x2ad61c488589307 0x260c45b842d1125 0x4c2216cad505aa) (w 0x2fc08282d5060e 0xe4c21683bb0dda 0x2ad449d8cb910b2 0x2b5416a84a3099a)) (q (w 0x37bc55a8a54885b 0x12dc56a842d01ce 0x128c25f84b113f2 0x2cc16a806b0a7e) (w 0x19fc561442d8f3e 0x5d242cc3db0d06 0x10b425b88590cfe 0x474035853f0946)))) (q (q (q (w 0xe2443041758f3e 0xc6441488330d5e 0x4144ae82ab1a92 0x2b544178825001e) (w 0x12dc20982d50d0e 0xaae03588f70946 0x10b633f86831185 0x21662518859096d)) (q (w 0x19fc45d817d17a9 0x13c46584861820a 0x219c007817d011a 0xaac42c886110da) (w 0x40c0ba80d101ae 0xb5403585450a7e 0x12da0bac79f0166 0xc8458e84a30ede))) (q (q (w 0x216607a810300d6 0x2b54414894f1a95 0x1a54073885910c3 0x15143cf82d502ea) (w 0x1ac081853f0a86 0x145419d41758166 0xc1a19dc4a30d0e 0x5f416a8131038e)) (q (w 0x4740738c8f017e 0x15ea0e3c03905da 0xf740e3856d142e 0x12c425b838b0712) (w 0x39c25184c9097e 0x2cc16a817511b2 0x3984155842c838f 0x12dc1c480d701a2)))))) (q (q (q (q (q (w 0x10b2155c06b0946 0x12dc1c482ab1b1a 0x2cc08184a3038e 0xb540738860838f) (w 0x2cc0e3864b11b2 0x213c41241c782ea 0x23641d980e716d6 0x5d405984a30992)) (q (w 0xbb62c68f7e8557 0x169c33c80c31e51 0x10ec47b85151cf6 0xe434389291e7a) (w 0x1ac46c84a30992 0x352433f88c8860f 0x2b2a1eec8d901ce 0x3e443a08de10f0a))) (q (q (w 0x1a0c0db83dd11de 0xe45ce80b300da 0x71c46c84a30992 0x104c0ba82ab060e) (w 0x2584035810311ee 0x5d415583071806 0x28b43468f1e87bb 0x218c601442d8772)) (q (w 0x5d4155830707ba 0xf7407581b687bb 0xaac18381c711b2 0x40c0ba839102ea) (w 0x291471e41039046 0x5b475141758fc6 0x6de25184c9052a 0x23220e3c17b1941)))) (q (q (q (w 0x22e214ac8830f82 0xd7a0e3c8bb038e 0x1a7479c86af0c92 0xd7a155c6870602) (w 0x161a183c6af1cca 0xa8a1c8c6cb090a 0x26321eec3010332 0x192e413833d0da2)) (q (w 0x6bc0e98ab11065 0x192c41a88271c1a 0x40c035806d07ba 0xe2c167817d020a) (w 0x1b2c44343dd8712 0x1f8c14a464b8da2 0x3c7a14ac3ad0766 0x1004396853f07ba))) (q (q (w 0x1ac2a285430826 0x41443043dd92c2 0x1ac29f83dd059e 0x1a565c3835e87bb) (w 0x14fc41783dd11ed 0x150c79243dd80d6 0x1d06035853f0a8a 0xe246c8828f0675)) (q (w 0xf761ee88248677 0xcec2668a9d1009 0x1a1c79e85430716 0x3384081433b8946) (w 0x1e7e402806b0a7e 0x43c3cf8b55072d 0x3cf43a98771022a 0xcec2a185450d0e))))) (q (q (q (q (w 0x1e92087c06b0206 0xc0434e82a30032 0x1e9630c86508f3f 0xa8433a8d5f109d) (w 0x3f040008019098e 0x43c4028ce1072e 0x1d4c3b887390a7e 0x27e42a185451e7a)) (q (w 0x25841ee833b0d0e 0x12d4036806b0206 0x13dc1a3410f8946 0x220c0e981750586) (w 0x389c33a82251abe 0x3bc00c82ff0542 0x39c2638a9d19ce 0x24846708fc11102))) (q (q (w 0x40c352806d0f3e 0x1ce439683810a7e 0x1ac3438f3d13f2 0x43e08782cb12c2) (w 0x23dc087874112c1 0x43e0368821104a 0x1d9c175879f0651 0x400c3aa87870e52)) (q (w 0x8dc3438f3d0a2a 0x1324494843b096e 0x128c46b84b50946 0x43c081806b00da) (w 0xbae0e9883282eb 0x312a19dc189014d 0x15b41678bd5014e 0x323c1478776814f)))) (q (q (q (w 0x3fc43d483230d1a 0x2e7401c84130946 0xf761d983890716 0x1e1c07b828f1595) (w 0x3ce41dc86eb0f06 0x2b540e98d4d1126 0x3fc41ee83190576 0xb3c08e856d0826)) (q (w 0x128c264803901ce 0xbac34687d481ef 0x28ea27bc56d0f52 0xa561ed84a3052a) (w 0x2ee414a86cf0675 0x39c16783db0766 0x1b3c6254295875a 0xb3c2b68bd5014e))) (q (q (w 0x220c3f2891c814f 0x257c6a483f5110a 0x62443c8935011a 0xeb407b8295014e) (w 0x128c46c80e70992 0x43c081806b00da 0x15b44b0838102ea 0x328441a40a7859e)) (q (w 0xf74075848281ef 0xe4209806b0716 0x43c46c84a30992 0xd6415142958206) (w 0x3edc80681270032 0x104c25185a101d6 0x156c204433b8072 0x3fc419d880487bb))))))) (q (q (q (q (q (q (w 0x1ac14a856d0826 0x128c264856d0206 0x28ea241c10f11b2 0xb2c27b45a18f72) (w 0xe2c1c483b30b42 0x13241d680e707b6 0xa2407b44f78946 0x15b441382cb106e)) (q (w 0x370c7b88e2481ef 0x220c3f188810726 0x40c035880d01d6 0x128c2648039075a) (w 0x1864583474191b2 0xc6435986b11fbe 0xbac3a082cb0576 0x104c03580f7085a))) (q (q (w 0x132446c80e70ada 0x8bc5ae40f78946 0xee47a48a2d0802 0x104c03587411312) (w 0x43c25184c912c2 0x1cec3b3832885d7 0x120c27b80f6885b 0x5d4087806b11b2)) (q (w 0xa82053c0a712c2 0x120e14780f78332 0xa545f38c8f0e5a 0x236401c810300da) (w 0x1ac73083890716 0xa5608784a30992 0x59c27bc57b116d 0x4e23a0cca11a92)))) (q (q (q (w 0x5ec05f8a611b92 0x39c167811d191e 0xecc27982950b42 0x12fc25883db0716) (w 0x474053896102ea 0x128c2648039075a 0x1aca14ac10f11b2 0x104c3c38f39148e)) (q (w 0x1dde288882e8b43 0x13da2d0c3b90b41 0xa7c15d835903a6 0x1ab435986710632) (w 0x168473d84330876 0xb3c2098b9d0eee 0x213a27bc03901ce 0x328441b4777859e))) (q (q (w 0xfcc22c857b02ce 0x20d404682cf0bb6 0x14440e3479f9e3e 0xee441488270f3e) (w 0xb3c20983810eee 0x1dda0e3c0e7075a 0xa5427b81c71536 0x128c46c80e70992)) (q (w 0x5d4087810300d6 0x71e16780a712c2 0x259c2888ac91249 0x132473083ad0766) (w 0x104c1c583890946 0x205419d8ff0852b 0xd646b9433b8826 0x10cc21d857b0d66))))) (q (q (q (q (w 0x14440db85a11cf6 0xe42098b9d0676 0x6de46c84a30992 0x22e414186cd06ed) (w 0x22dc4b78a9b1566 0x21fc1658d49067a 0x1d0219dc0e71176 0x220c46488c70866)) (q (w 0x22c3f844f79cf6 0x353c5f58f9502d6 0x12fc258880d110a 0x132401c83ad0702) (w 0xca22d0c8d90946 0x19d414688e71ea6 0x20146f080190542 0x13dc1dc8be70eda))) (q (q (w 0x144401c80e71a92 0x236425184c90676 0x1ac14a8175036e 0x258420981c7014e) (w 0x16841658103021e 0x13d4209806d1052 0xcec28884b1097e 0x23644b08295036e)) (q (w 0x5d405381c70206 0x1b4a27ac06b021e 0x25bc1be83751566 0x19540b38319049e) (w 0x10cc21d857b0d66 0xbac1658a9b1cf6 0xcec28884f50c8a 0x104c0ba86a5036e)))) (q (q (q (w 0x128c264803901ce 0x71c081829511b2 0x1ac0878961014e 0x327a053c8f7104a) (w 0x29c059410f9566 0x19e472f879a814f 0x20f415987390d52 0xa2c25184c70766)) (q (w 0x5d620783e48167 0x3cc376876f0802 0x1b405984cd0e1a 0x40c05384a3016e) (w 0x2ce03585450a86 0x1e0c33c85ab077d 0xad415987370d52 0x6de2a284c7107a))) (q (q (w 0xa8420980190629 0x6dc26680f3096e 0x1b42a185450166 0x1ac25180b70516) (w 0x3f7a036c0a70206 0x1bb44e6873f064e 0x35cc15090050032 0x236407989610826)) (q (w 0xa2c0368f13135e 0x40c03584a3016e 0x1ae25184b5014e 0x4d2036ca2706f5) (w 0x16fa053c10502fa 0x8dc57f40b3948a 0x40e31685be816f 0xf920dbc4210b0d)))))) (q (q (q (q (q (w 0x184452641c78822 0xbae4f68a0a852b 0x1e9219dc1dd1ad9 0x6fc2d844a3970e) (w 0x17ac4aa44f58c2a 0x2abc10d837e89ef 0x3844718421b8306 0x195c21b86508b43)) (q (w 0x1c363198dba8c5b 0x1d062fc839d0b45 0x1a52284c5090a65 0x9643d246958646) (w 0x1e7e02a81228eef 0xfd41fc844707b1 0x1ea630785c087b3 0x1af23dcc63307a9))) (q (q (w 0x2b9a3eac1630496 0x28fc00747e38032 0x8ee11d81dc8fcb 0x255241ec2070406) (w 0x12da427c51d0a2a 0xbe457748598b2e 0x218e1178b6690c3 0x23be73688d9856a)) (q (w 0xb0a47bc1691331 0x12442c5491d869a 0x2496246866a8b17 0x377a49ac4850c85) (w 0x7044d1493b8776 0x1ea61d687a8929f 0x6624aec4750ca9 0xc9c3af495f9d72)))) (q (q (q (w 0xc7c4d1475f860a 0xc6c19649618636 0x259e02c8cca865b 0xa8a4c1c3470585) (w 0x3d2a49bcae7126e 0x11c41f4498d85c6 0x26be2338f1e9333 0x23a24f6c35d0cad)) (q (w 0x39c54d48e9831e 0x11c454349f98996 0x1adc22986b8942f 0x28fe0b58bb09477) (w 0x29561518d930f85 0x19a2543c5ff0671 0x5ec7fc4a9d8c56 0x36bc54386629563))) (q (q (w 0x812543cc2d0c52 0x18d46554ab59282 0x5ec0828aa29597 0x8fe11f8c1e9547) (w 0x2b2a059c0b30b85 0x2b2e55983130672 0x17da3e0c2cb0f81 0xa3c80645f7892e)) (q (w 0x2c1e0cc892a95df 0x28aa240c4811539 0x6bc3d4427584ea 0x1ab418e8a468f53) (w 0xd2c4884a2b8d62 0x244631f86b68697 0x49a54ec1050271 0x25d25aac06302d2))))) (q (q (q (q (w 0x1e1c79c4b598dd2 0x2d7e029812496bb 0x23c62c28a5111e1 0x25525b5cc951ba6) (w 0x28ec4884b8d851a 0x7560ea891c9223 0x25d248ec05713c1 0x184c7644a3b84b2)) (q (w 0x4145678a0c9773 0x15c0f64acf86a2 0x2f6e2728e2097ab 0x32a25f5c55f09b9) (w 0xb1c6a44c0389c6 0x1d062ea8740980b 0x28e20c3c6c5030d 0x1b2c6d64a398d92))) (q (q (w 0x30b62718e98983f 0x8f22fbc6cb0bed 0xb2c388423d85a2 0x2a1e3638a868e23) (w 0x932054c00d0151 0x5ec0f2424d859a 0x17de2fb8d0083cb 0x247a625c1bf1b8d)) (q (w 0xed4804491f800a 0x327e01a8fb6991f 0x792054c4070151 0x18418a41e585ae) (w 0xc84736431588ce 0x32e603281269957 0xc541f34cbf82d2 0x275c313431587ca)))) (q (q (q (w 0x33660c782a08c4f 0xeae09d83ab07e1 0x4ca670c16d1009 0xd644f34ce780f6) (w 0x345623f8d1a9a03 0x170a68dc1490a19 0xa7a4d3c9a7075a 0x64452a4d4985f6)) (q (w 0x352e14782a094ab 0x353615181950fb9 0xf3408a80730099 0x9c25e404d83ae) (w 0x1ce07382be804f 0x222a6a7c67d1085 0x19f44154d5b8cfa 0x20c26b7c06b1adb))) (q (q (w 0x94460e4d738f86 0xd8451d8362983b 0x20e26bbcf391477 0x3eaa6bec82f1eda) (w 0x1ac4154d8d831e 0x365634088309b23 0x58a6d6c2a10322 0x370e2ad8db3814a)) (q (w 0x2940b184490179 0x371e24583f8814b 0xc6430786dd0b81 0x269c33788dd0d5a) (w 0x5b476846dd8a7e 0x150c2548af6934f 0x36dc1c6896495ef 0xcf415e4965832a)))))))) (q (q (q (q (q (q (w 0x376600a859e9b93 0x171a0a1c7030285 0x133c6bd83ad0c1e 0x3a341718f368b8f) (w 0xad46e788df045e 0x377e078828b1cda 0x1b3c2b68fd316d5 0x3786223840896d7)) (q (w 0x3d7a6f4c16d06c1 0x3bc5af4ded8dbe 0xd8418e8c1a96bf 0x11cc14b4def86ca) (w 0x37c625484ca852f 0x3c6c32a4df98a86 0x37fe3c58ff708ce 0x26a2700c4ab1d2d))) (q (q (w 0x4e2706c3270362 0x6441514e13859a 0x2fee3a28bfa9c43 0x2ac2712c17b1a89) (w 0xa2c5694ab1859a 0x38f608289169c67 0x36f2724c0d3001d 0x11947914dbd8516)) (q (w 0x399e33b88d29cc3 0x266273ac2271755 0x153c6764e7b80ca 0x15ae1a2856a9d0b) (w 0x1fc2746c54f0d71 0x36145124e959972 0x6e41d98e8e9b0b 0x289418c8b249d1f)))) (q (q (q (w 0x37a592c0f11d42 0x122c2c04e978192 0x6246a24e9989d6 0x1c362ac870c9a8b) (w 0x3c45928537099d 0x3a761398ab2964b 0x237274fc3250e85 0x29f447288d3055e)) (q (w 0x3a8e5b8880494fb 0x2092752c50f14a9 0x1a144114eb59c4a 0x12062e784808d0b) (w 0x1822551c2cd1545 0x19bc4fc421f843e 0x19bc46949f9945a 0x6e47a44ec9945a))) (q (q (w 0x3bc619683609da3 0x2dc277dc05d1995 0x8dc3114efd82da 0x19bc46e8eff8d5a) (w 0x3c6e3088e229e27 0x214a123c2471565 0x40147144f1f9fc2 0x277e19689de9e43)) (q (w 0x20943f581051a05 0x3c8e0798f509a07 0x29b43aa82331905 0x541cc4c839b9a) (w 0x398a794c3e907ca 0x3bc2798cf290eea 0x208a799c78712ea 0xecc59242d585aa))))) (q (q (q (q (w 0x49c0ca8dd8964b 0x3cf61d989d09bb3 0x3d4a7a1c183107d 0x60c6cf4f458cea) (w 0x13ac0c188f09b3f 0x29fa478c52f0d9e 0x6bc5394b35966a 0x298472481349ea3)) (q (w 0x30be02f8c2e9eb7 0x3d7e07783bb099d 0x3b4a6edc4ab1bb5 0x16d2769c3b31b82) (w 0x372a7b2ca25055e 0x3dbe30886af0cda 0x3a8451286ab099d 0xa346a44a2581e2))) (q (q (w 0xbde19a82f69a93 0x16f42df804b07a9 0x74c16382bc9d43 0x3e4607381229eff) (w 0x35027cacba904d1 0x5bc6294f978302 0x3e760b787ea98a7 0x65439d82fb0539)) (q (w 0x3d40e28e310e62 0xa2c4d48b1d0566 0x3e7e1c48c5a853b 0x360619f86c71b01) (w 0x1a7a7d0cec70575 0x3145854fa58a32 0x3eae26f84d29f4f 0x1aca50cc16f1431)))) (q (q (q (w 0xaec26b83190a6e 0x3e467c884dc9f6f 0x3a7dcc62b0b79 0x266c25a4fbb81ba) (w 0x123432182149337 0x3c3210ac20d0806 0x17946454f0d8362 0x154429485829f7b)) (q (w 0x3f0620a85f09f7f 0x320421a86730991 0x3f1e2f386509f87 0x2afc5298a89155d) (w 0x2abe36082489513 0x14340a684d71059 0x2afe29585851ade 0x21ea304c67b0c11))) (q (q (w 0x315c1f44fc98cfa 0xa2c7764fcd824a 0x49c14f803100be 0x7547634eed8242) (w 0x2afc273882c9f9f 0x20b27e8cd6d00d6 0xc40934fd380d6 0x3f6e7e98d6c9fab)) (q (w 0x3f7e0c1833d043d 0x11cc2c381810fe1 0x26dc44283e508b2 0x3f7e2ff8fdf10f2) (w 0xc4c42889b715cd 0x21467ef86a305f2 0x2b9c3f68f9707c9 0x3e5c1c488309f2f)))))) (q (q (q (q (q (w 0x3b9440b4f97997e 0xeb44148f971012 0x117407089549f2f 0x20d4418877713ee) (w 0x216a6bec2fb1afa 0x20a242dc9d319aa 0x17942ff885b1afa 0x21447cb82f90d46)) (q (w 0x14ac2b6840509f6 0x13741d68abf09ca 0x19ec7e88d6d0232 0x34740a4867f0426) (w 0x3f3c16148519fb6 0xd34272811909ba 0x1ac55f8407105a 0x24da428c8511ada))) (q (q (w 0x20b242dc677051e 0xc4c35149378232 0x15344284cd58bfe 0x1ac42b48518d9e) (w 0x153c5e2485590aa 0x35bc428882c978b 0x35f61e284d290a3 0xb2c1b3896f1565)) (q (w 0x25be1c48bfe86cf 0x35f27cbcf470d5d 0x17826bec55309ca 0x273a2f0c3ad0c1e) (w 0x12e44e98fcf8322 0x35b433f88211062 0x20224e9c50f0f82 0x2026403881714aa)))) (q (q (q (w 0x2d5c2ab81831a81 0x19fc4048a5510a6 0x1f047ed8d6d13a6 0x155c2c348098d9e) (w 0x2026404883090a7 0x1a8c25b85e50ddd 0x35061c48ae705f2 0x202441d88411092)) (q (w 0x274c33f8d6d0d9e 0x1022404c67b0f82 0x29543f6483b9afa 0x19fc7a18bb10ff6) (w 0x62c33d883b0a62 0x2144367835502ce 0x1f067ed88090f82 0x1fb627285531925))) (q (q (w 0x1f0452888418812 0x202427288510d9e 0x20242728b6b1fb6 0x2ce41d547c19fb6) (w 0x984226c589089a 0x22bc3fb847f1c7e 0x13c4422840910ae 0x21060c488409013)) (q (w 0x13c4528806b1011 0x11fc0c8844c9013 0x1024421889f1556 0x21546a28a751012) (w 0x21442788a511082 0x1b3c33d867f0a5e 0x1c443e082cd0312 0x11363e081890d9e))))) (q (q (q (q (w 0x29442268d9b0811 0x62442886cf09e2 0x2a8c087444d8f82 0x1b3c6a2871114ea) (w 0x43e3e08189059a 0xe2423fc67b1155 0x1fdc446806714ca 0x11340358845115e)) (q (w 0xb343888a751a8a 0x226c3e081890d9e 0x2026087852f1ade 0x4347c48a611939) (w 0x29d433f880909ce 0x1134087852f0e22 0x1b3c3e08189059a 0x16246f08ec0821f))) (q (q (w 0x14c429581890d9e 0x154c204444d89ce 0x11362958531089a 0x11343e0c5570b09) (w 0x113636784e70312 0x2afa404ca850811 0x2ca447f48418a9a 0x185c35948518fda)) (q (w 0xf3c2de48558a82 0xbf471345bd8c66 0x274e5f1873e90af 0x46416181f3057d) (w 0x15547ba41f3868e 0x49c0188bd894a3 0xcda53acc870242 0x12c14d4a858626)))) (w 0x144c200404b9a86 0xc400a8adc9547 0x48409384b9096a 0x1557))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(5,116560313385109),(13,8412530502476195242009),(16,7969880750134456926341),(19,8117540287062857785477),(22,505138779740014902056903049349),(34,1035941177416278159),(35,999917878961823879),(37,1148550411634647175),(38,1040442027123286151),(53,712789),(54,77380144655278989490208928),(57,104465954168855),(62,761188611106349190),(63,7969916788280344584325),(73,247720521641435143),(74,10805051408),(77,118761685901462),(82,62568921720526574835605640),(83,8302007711856162185364),(84,999912927468396679),(89,9372026980913873535142),(91,4095465449378382561332),(101,999887088206897294),(106,117110136283270),(110,8560262142083443769477),(112,55531042119757),(114,68726255394893),(123,10773348928149529100292),(129,1085495069048692902),(135,139103321989303),(139,123709488177287),(161,216060075130907),(165,119859586490514),(174,7010483406423381401742),(185,55617266090229096805867612),(186,418877101442646084),(195,9408924968811555397777),(213,8707908163811694452869),(217,88859848225856477404135430),(219,77379997225459182223335584),(227,490934695480574020),(228,29017724957491957525372983),(230,55617081744409742328144007),(234,127005875363990),(242,1153027620096778393),(249,968374537078276265),(261,26911129646),(266,628946386297930151885490462885),(269,9445746381770670342309),(270,21761550277852453192908804),(271,633897844408075202315341512864),(272,131957302001805),(277,77078319199900433626169534),(280,76774168810667520975085650),(282,30239925592079),(285,1035927981732978822),(286,9445881489759290073248),(287,1044962119425335471),(289,62266801009150399167463567),(291,1139516821416157327),(292,9445881515601102094542),(293,131957436235919),(294,12953510041),(312,106115355779217),(314,8892267488468502978696),(318,14646962506250328260612),(324,12953329760),(330,572024780225306694),(331,508946894765039623),(333,1148550411634647206),(334,2069055869756940962659333069717544),(341,14905541237437054328885),(362,101716168220724),(373,4612194984565687418948),(374,463926292661289037),(375,441397847418920998),(379,869298094726373530),(387,7423676388582859890083266424193084),(390,139100905971886),(394,2292135137996457148764911801876486),(406,222105711403063),(408,4501460462632102674469),(409,119687825394271211932098584),(411,12953575596),(412,140200686117036),(413,4665409825786960047547857780129925),(419,12819292332),(421,17114325164),(423,1153061704688918703),(425,140203236507823),(435,76471679385118693416771734),(456,76473450434700800018735264),(469,37887480827245477927309364557297950856),(480,4501496501875354517541),(492,574473699433001609407595872390),(494,123710025187532),(512,224306412503116),(524,454889953395154949),(526,8560262140434176327816),(531,1153060606586691772),(534,288265014660743214),(542,38387453479846891496267846),(546,572019280922140745),(550,1139534415212847257),(555,8781650092015966797969),(566,563003284902903825),(575,139102583029846),(576,9445818460256972906672),(577,10773348928148857839620),(583,8191327264457543311495),(585,123709689569425),(593,572024230469533743),(599,14351972260597132320786),(605,1837528577726980174),(621,1040449725718405270),(634,508963389318815791),(635,37783101318059662709833774),(640,508963388110798895),(644,1008928926910283980),(676,360328107061862407),(677,12913288357382778961998),(693,1153061708514320577),(709,77380144799410672119685280),(711,213861857525859),(720,279805279438555332391464910852),(731,1482836),(734,1148545463832207567),(738,631425893486005651049986580533),(739,8523143429417253658646),(752,72544146260428394725236807),(763,5132046386948807711423298992128176),(772,1139542663026540716),(774,77078319244940828349309135),(787,4649079462213773115438),(790,62129655373872),(805,1157557610485874752),(809,4169450593401734242312),(816,77380587593335931865243849),(834,1744948),(840,216195324652478471),(842,572024227247915055),(851,4685972948162437439538),(877,213856219611140),(878,70126220757660545743331415),(879,216055242866692),(880,1787951593732325385),(881,105559626096665),(882,26105823278),(883,3285263),(884,222652312633348),(885,3318039),(886,224851335888900),(887,59380406575172),(890,3252489),(891,3318025),(892,140202833051702),(893,69827377356839),(894,3219725),(895,508942495712141344),(896,69825297080375),(897,3219739),(898,3186967),(900,3252503),(902,1148557008704381135),(903,3350807),(904,9445872482560169549984),(905,7969822186296669438016),(907,3318043),(908,3350811),(912,3318049),(913,3350817),(915,3219749),(916,3252517),(918,3350821),(919,3186983),(921,3252519),(922,3285287),(924,3350823),(925,26374258734),(926,88859848212345678522023959),(927,26575585326),(928,1085493418036633764),(929,27112456238),(930,27448000558),(934,3285297),(936,3350833),(937,213861052039244),(938,216060075294796),(939,220458121805900),(941,10847144917140509089798),(943,38387969853559771127824439),(945,3350845),(946,3763397029505037295622),(950,3350847),(951,27203967239142594794635270),(953,1148557009375387838),(954,3252549),(955,572019282331312175),(956,3318085),(958,3187015),(960,3252551),(961,3318087),(963,222657145061452),(964,14942268070955837972498),(965,217709342736460),(966,14647120165776485146642),(967,14757800630218742456338),(968,218259904036963),(971,360328107062009881),(972,3318097),(973,224307217989731),(974,216060880781411),(975,40133852315655),(976,7121289988698641997972),(977,123705863905344),(978,572019282331172911),(980,1044962114592628775),(981,3318109),(983,69826370846779),(987,3318111),(988,77077839584549018143350918),(990,30240126869509),(991,3187055),(992,9445746396616225120416),(993,59380406329385),(994,486444289657053225),(996,8892371098750474723463),(1000,959377234770149510),(1002,77077876473537963310186646),(1003,138542827675701),(1006,270245117787422724),(1007,270245117787709446),(1008,8892362091551219982469),(1009,382838957232398341),(1010,896317493198602372),(1011,117108257235078),(1014,9445746393866841956512),(1028,68010047315149916877668502),(1053,1013429777355866313),(1054,574473698252265855907775185030),(1056,9445872500154771898583),(1063,4612104899927212507182),(1064,9445746393866841956377),(1065,9445746396616157954208),(1066,572019281593229374),(1067,314474552415622775944287592494),(1068,454917993894920229),(1069,30226281761150422068125702),(1070,563009333223759925),(1071,37782953708079374922121269),(1072,7121271971551084273725),(1073,567488741649129511),(1129,463922444504809545),(1130,463924093772251215),(1131,69827377741886),(1132,38083524784862569146236950),(1133,563009333223923780),(1134,69825297276990),(1135,4026982453),(1136,1148536666665377990),(1137,463909248217432086),(1138,463922444504735766),(1139,69825297104947),(1140,314454301432251563378183651334),(1141,47832447057945),(1142,572024230469492798),(1143,2555799030972009993923365389410326),(1144,1139534415078695105),(1145,423386197419933718),(1146,34088551882774),(1147,508942496047505425),(1148,140202229817497),(1149,69827377725500),(1150,10268893316),(1151,1013428127551529110),(1152,1134995625105686592),(1153,8302007711854148894856),(1154,16979230772),(1155,7969862735735947444360),(1156,60480052568134),(1157,534845713204365852970920181800),(1158,192970331111500),(1159,441397847553171506),(1160,9445881515601101832366),(1161,140202229817494),(1162,977365238222078024),(1163,1148519072331514006),(1164,454910297179234340),(1165,140200082071702),(1166,4169401049959085973511),(1167,10847144930335655264275),(1168,833201119059836952),(1169,1044962121573015718),(1170,77380144848956864352297136),(1171,1040450275608436886),(1172,69827377872990),(1173,3691421732),(1174,15101255833),(1175,69826371108947),(1176,77380144655278989490192553),(1177,572024230469156911),(1178,76775681952659250477670574),(1179,12282159190),(1180,69827377872958),(1181,31133160660864922755940356),(1182,84122639433780),(1183,3172948079714691497988),(1184,106115355779241),(1185,106115288473640),(1186,101715093749800),(1187,30240126607365),(1188,8117540287063462060180),(1189,77380144799410671112683673),(1190,105015239254048),(1191,31131979925112522446880772),(1192,7379386762146062336052),(1193,37936372719621),(1194,405366852517576750),(1195,968384434159108228),(1196,101167351906367),(1197,9445881489759491457177),(1198,508967237542346769),(1199,3689610048811749908484),(1200,2398360486596543823876),(1201,1148541612990840974),(1202,55530236583941),(1203,15089828479207433445385),(1204,101715093667880),(1205,9445872508950931939516),(1206,571992890495336480),(1207,486445391383535689),(1208,1153061707239055532),(1209,869294794445946934),(1210,1819489987679658030),(1211,7822144650911939199040),(1212,72846340790327503502999688),(1213,56631627382820),(1214,1153060607593250925),(1215,1013428677844189334),(1216,100615448477828),(1217,100616858026134),(1218,77380587521269540660576461),(1219,5704810547),(1220,572019281996005438),(1221,77379554463061318557016224),(1222,558481542394388526),(1223,77380587593332631719485609),(1224,100615582834820),(1225,7969898747490334834833),(1226,65289410679057909309161617),(1227,571992890495352870),(1228,436889300727111688),(1229,50583239622709),(1230,201766424133708),(1231,33854018585810625662386222),(1232,32989040255012),(1233,261234068362936324),(1234,563003834994483255),(1235,38387564173822132165812249),(1236,34088551882790),(1237,486444291267928132),(1238,454892702644117542),(1239,307043285439372167850207330377),(1240,69827377856604),(1241,571992890495377446),(1242,454910296507981865),(1243,8412616123095850721344),(1244,9445602264932790042685),(1245,8855464076159572877366),(1246,508960090381426720),(1247,633898146676441616215547707565),(1248,562985691106377760),(1249,4685909891719534927897),(1250,83015275585544),(1251,508960090515308561),(1252,454914145604223049),(1253,8255144021),(1254,218254266122244),(1255,50583239565348),(1256,328801260268757017),(1257,1783494178090000430),(1258,68725651284021),(1259,24629428270),(1260,10133700633),(1261,8412616117598292582454),(1262,563017029805252677),(1263,1819551560599265312),(1264,508960089106333704),(1265,4169401049959085973529),(1266,1026930671908069381),(1267,8254881845),(1268,495452588020785190),(1269,68726725247061),(1270,4169450593402942365729),(1271,10804731912),(1272,106115557138606),(1273,68725651431484),(1274,563000536661000252),(1275,454910296977907782),(1276,55617339782623201728381015),(1277,46733808017444),(1278,900799097895395409),(1279,140203706245310),(1280,122602056810528),(1281,247715573369208839),(1282,38387896282777701094899777),(1283,30240126844950),(1284,391851654179504150),(1285,563017031214735452),(1286,140203706269879),(1287,3726571094801937383449),(1288,140203706269883),(1289,8523260544995784310824),(1290,4649007398023202455628),(1291,436889300593090577),(1292,436884902009708561),(1293,8302025743298780012704),(1294,4021795574920730066990),(1295,9445818464106941358256),(1296,328789163828887577),(1297,60480052420678),(1298,4685936913317299150873),(1299,132504104681649),(1300,508946894765105169),(1301,38387896242240906133602369),(1302,572024230469492830),(1303,1013428677844263110),(1304,1013430327178879174),(1305,972895730301067411),(1306,1153061707440644286),(1307,1148541614467588279),(1308,17114603713),(1309,14905478154053499658272),(1310,60480052568102),(1311,53329065615377),(1312,79169199546393),(1313,5192920848324896149784143857320140),(1314,1144046262788087982),(1315,4685972950911753486394),(1316,56630419439654),(1317,9408924951217289207968),(1318,67627347927110),(1319,77379554481080115515695264),(1320,1148557008301646014),(1321,9445818439364976771232),(1322,9445872497398072647721),(1323,9445746394417134698656),(1324,77380144799408473029337248),(1325,563017031214735420),(1326,130857386434599),(1327,101167352037399),(1328,7969822190145161576581),(1329,972894627433259077),(1330,508946894630821896),(1331,508946894631018513),(1332,77380144655277889710121120),(1333,1153027620096901265),(1334,463926292795432998),(1335,56630687752199),(1336,121504558719036),(1337,109408319979558),(1338,3726656680789526446105),(1339,1148524020201087142),(1340,1013431976379195542),(1341,846777897163235461),(1342,4685936917166730846263),(1343,463918595878494230),(1344,127558852092039),(1345,572025879736934494),(1346,139101174489277),(1347,9408979020804318355649),(1348,77380144799395826565030048),(1349,508966136420106257),(1350,1040432681274491015),(1351,9445818439364641202336),(1352,495452589698654246),(1353,7674750854956036792455),(1354,824258249356419222),(1355,70126220906302428157116551),(1356,1148541614534877334),(1357,55617339886213690410459230),(1358,7969822202790015082632),(1359,572019282331623472),(1360,140202632265839),(1361,15053106167432971141196),(1362,1148519072331563158),(1363,56631627399206),(1364,1148524020133732502),(1365,3394583758416938008601),(1366,72846304040972138493558920),(1367,77078356133924276428062926),(1368,1153027620096893081),(1369,139101174472878),(1370,70124818818631641123307656),(1371,72846304040972138493051015),(1372,30226466255621554296102916),(1373,309519165997544756919897989124),(1374,140200082071705),(1375,9445872500154973249752),(1376,9445881505701604622486),(1377,9298185943824139460677),(1378,1148524020133961878),(1379,140200014946457),(1380,232759931426677612220204130308),(1381,1148557008704118973),(1382,77380144799411771899838671),(1383,77077876473537962840424601),(1384,140754602877121),(1385,454896551270432809),(1386,10805780576),(1387,4612194980714644938793),(1388,4169401060404647960601),(1389,633901772974240077091308118176),(1390,3136320334185749331972),(1391,508960089106317320),(1392,508960089911697440),(1393,21408202798),(1394,118210788769887),(1395,46733808074805),(1396,68725651243061),(1397,3800290510505160884228),(1398,558479892791328814),(1399,247613700556333182251805229060),(1400,572024229395554336),(1401,69825498669118),(1402,1837530776884428881),(1403,572007736318550042),(1404,155037179535383),(1405,563003285440167968),(1406,123315119582654135588864081),(1407,288263915149099054),(1408,508967237811044429),(1409,141303418986622),(1410,56631425687559),(1411,10773348929249242054660),(1412,495452590638030889),(1413,3173083187703512612868),(1414,567488191557713966),(1415,972895723387936791),(1416,508942496047636512),(1417,118207835963539),(1418,4575283477620974010444),(1419,59929558425677),(1420,30238717452307),(1421,567488741649104942),(1422,47832917008403),(1423,34088551653395),(1424,118210453504183),(1425,118210453495989),(1426,77380660758732454326886425),(1427,10805780496),(1429,53332421550148),(1430,572010485097603104),(1431,725163660230271068),(1432,140754602877118),(1433,106115690905654),(1434,3800421132488084480022),(1435,3136297815087563980804),(1437,14429642884),(1438,140204712845505),(1439,972895730905170070),(1440,4575211414528975290444),(1441,4575220423377497473100),(1442,463924642386993193),(1443,1148536666665377993),(1444,4169419068205819101221),(1445,68725651243067),(1446,69822679752751),(1447,563012082607079492),(1448,122060287959063),(1449,118210990497894),(1450,35736879570961),(1451,3726625152843020312601),(1452,19647295310230786880356356),(1453,1148550409084174481),(1454,4685878361574743744575),(1455,391835709717291015),(1456,869299193969549462),(1457,436889300592959505),(1458,68725181653069),(1459,567488741649129518),(1460,563012082607030357),(1462,1787959290313760772),(1463,1004420927289540672),(1464,40134926139417),(1465,118210855485512),(1466,572019282331623504),(1467,161079661477892),(1468,572025879736918076),(1469,563012082607071317),(1470,5111761499046045117776241871945888),(1471,4612194980717128228900),(1472,37783433282877501158621230),(1473,1026889442101305429),(1474,1135032458007027797),(1475,69827176046639),(1476,9408839381170336399440),(1477,69825296998447),(1478,3320765255823653232686),(1479,633898146602546530435076145214),(1480,4132561619851944771660),(1481,33853465129440271045066768),(1482,33853243727977340482420752),(1483,140754602934455),(1484,1148557009375445175),(1485,55529028624425),(1486,69825297129531),(1487,4575296993367658446924),(1488,47834460512281),(1489,37782953708079925550268453),(1490,9445602263833278513312),(1491,1157494381789184064),(1492,20468678702),(1493,4132358934776217190416),(1494,1040453574210543817),(1495,981902929958609095),(1497,999917329072070806),(1498,4612194980716322824252),(1499,1148557009375576286),(1500,4169464116847886041146),(1501,572025876515348512),(1502,22542136057861),(1503,1148557009375445182),(1504,1004420926618452022),(1505,436892599463755784),(1506,9445881507354026451127),(1507,1148550411030372535),(1508,4685936903971114770473),(1509,118209782145156),(1510,12147720276),(1511,9408974517205159870566),(1512,30239858483222),(1513,59380540940324),(1514,328789163828887559),(1515,247725470584791078),(1516,3726656680789526233092),(1517,1040455223679312073),(1518,4612194985664661921840),(1519,161085299392611),(1520,68726255427661),(1521,68725651284027),(1522,463924644199129120),(1523,1837521980522930254),(1524,572024229395554366),(1525,1148538315932745878),(1526,140754602877111),(1527,9445701345220747591734),(1528,1071984270166909129),(1529,1085498367583903945),(1530,108312969494662),(1531,1135029716073300092),(1532,105007051849766),(1533,4132570628149905670190),(1534,77380661380308928101482672),(1535,59380540940356),(1536,454917444675936324),(1537,999917329071923353),(1538,1040432131384615062),(1539,787368252881775604444546121774),(1540,9445881516150925017278),(1541,118210252169382),(1542,490947890895298597),(1543,1148550411634532553),(1544,56631627014151),(1545,563003286044188704),(1546,4021795576570601488430),(1547,68725651497020),(1548,1148550411634417830),(1549,1819489987478298665),(1550,571992889958408224),(1551,9335137996365679403184),(1552,1085495069048758447),(1553,1040453574143320214),(1554,972895730301067399),(1555,972895730502393991),(1556,38386863166017186210258990),(1557,50583642480708),(1558,7933059319581075726472),(1559,454903699236659205),(1560,9445818439365111021713),(1561,463926292258414633),(1562,77380661380308376600780976),(1563,9408924972109419585729),(1564,1040453574143418569),(1565,67103352950408152362049574),(1566,70126220906306276918108296),(1567,53332488609824),(1568,140754602934444),(1569,495452588557656105),(1570,1824027674583752780),(1571,1783495277937418316),(1572,1004420927826411592),(1573,56628540219439),(1574,14967038156),(1575,140202162454711),(1576,563012082606932016),(1577,436900845800923153),(1578,122060220317767),(1579,122060219670551),(1580,9297978721614351212598),(1581,4612194980717128228932),(1582,486444291670548557),(1583,68726725247067),(1584,8523395679932774949014),(1585,574473094970082794893887996036),(1586,574473094970082798742581878982),(1587,65289669010057028514799751),(1588,67103352950434537419497510),(1589,436892599463739424),(1590,3800484178484821090336),(1591,463924644064911433),(1592,563005485335814217),(1593,12027664488512367419431),(1594,2990405),(1595,13466573575556983988228),(1596,33853944789819434585333764),(1597,463906499438460975),(1598,463901001544548359),(1599,255033179546539802132117340164),(1600,56631426162767),(1601,2555860939762476901350322098241609),(1602,1148538315999994054),(1603,55531511914501),(1604,631416522428858306711823810598),(1605,563017030878896181),(1606,4132561619851005083694),(1607,222855504012178968679329153063),(1608,571992890830938144),(1610,9445746394416597770400),(1611,905307647540011140),(1612,2072676),(1613,65289410679069454651039877),(1615,3689691127350883926025),(1616,9335137974922451017888),(1617,55531511914569),(1618,454910296508121096),(1619,69521536635570077278847113),(1620,999917878961954969),(1621,4685864843627626668057),(1622,508960090515644448),(1623,508960090381090833),(1624,7969822190145161461895),(1625,508963389319012425),(1626,84122774061188),(1627,139103254118496),(1628,40134322102289),(1629,122606351818844),(1630,463918595744276548),(1631,40136536694801),(1632,30225949719762040749342724),(1633,1015860),(1634,455617247499303311754627047497),(1635,572025878663045180),(1636,572019281391935567),(1637,1842020078028251140),(1638,161084493905996),(1639,7121298999747664085137),(1640,508946894630887441),(1641,77380144848956865694474416),(1642,9445872508950931841197),(1643,563003285842878496),(1644,29140413915141),(1645,77380144799411771564171424),(1646,6376087637),(1647,391858252256043033),(1648,83569393803297),(1649,53330676228118),(1650,9445881516150320775343),(1651,65287897906426778783719557),(1652,77380144799411771899830473),(1653,1035923583082487951),(1654,1153061708514517214),(1655,441397847553171511),(1656,140202162692249),(1657,1085491219885859020),(1658,9445881514501254799550),(1659,9445881516150522241214),(1660,77380661380287484470304921),(1661,7969862735735947444372),(1662,64987179224159199817810068),(1663,1153061708313141438),(1664,553978492522766369),(1665,6789163011584712687632),(1666,436884902143926289),(1667,4686035998007800373303),(1668,9445881507353825247377),(1669,122060287959175),(1670,68723839262773),(1671,328780366661992465),(1672,508960090515251217),(1673,7121289990348714901657),(1674,8302025743848468717728),(1675,572025879736934462),(1676,968373436022988947),(1677,122060556427451),(1678,1139534415481462938),(1679,1153061706366836926),(1680,8781695141207319584934),(1681,77379554490087314971697305),(1682,571992890495352854),(1683,571992890495377430),(1684,508967235931734033),(1685,508967236401635369),(1686,562985691106394148),(1687,77380661380308926490812592),(1688,1062977070777794597),(1689,69521425955105635424600198),(1690,100616455241791),(1691,120411020517526),(1692,72846340934460285912645768),(1693,65289410679057909309161607),(1694,65289410679070554162667655),(1695,140200014823574),(1696,77380587498685013277876277),(1697,1148550411634647238),(1699,13503584177088541343783),(1700,4362559541),(1701,3557064723),(1702,454896551270400006),(1703,139099495890984),(1704,9445746397716005126337),(1705,9408663718793965224006),(1706,4612122903329531928601),(1707,99516071190662),(1708,1144046262788145329),(1709,139101643374664),(1710,4685878361574743728183),(1711,88859848212345678522023942),(1712,34155954870293305093595161),(1713,140202833797313),(1714,563003285440069692),(1715,901253294632539205489865859109),(1716,123709689569481),(1717,855785096552431769),(1718,2072660),(1719,2072663),(1720,4543789653634645879776375574003857),(1721,125351573757993),(1722,2072628),(1723,14905541230836763238432),(1724,105007051874342),(1725,572017632124526614),(1726,123709488226505),(1727,140754602876991),(1728,1148550411634352311),(1729,490936345016475718),(1730,633902376145341804362129260566),(1731,77379554359468630516039833),(1732,1044962120432017543),(1733,572025879535558743),(1734,727939572700690847966047551493),(1735,2662693),(1736,1736791),(1737,1153060607592603709),(1738,1744996),(1739,18777313057047181392524342728432074756),(1740,106115691372716),(1742,12839492372788973043793),(1743,77380144799410671918325953),(1744,114905475432480),(1745,122609573044256),(1746,436884902009765913),(1747,65289115463598735545761925),(1748,1040449724912705683),(1749,633902075796053850299794063534),(1750,117101545537577),(1751,1148557009375518910),(1752,463926291520200745),(1753,8191286718314249896081),(1754,869295895434592406),(1755,55528894382085),(1756,463893304023654407),(1757,1148557009174143198),(1758,463901001746030614),(1759,2990417),(1760,463918595274121235),(1761,8301967182756507205777),(1762,33539064520742),(1763,70125999545371894375547016),(1764,106115221610662),(1765,495452590436966473),(1766,495452590638293065),(1767,47832447000584),(1768,106115154485398),(1769,139103322218702),(1770,77380144799411771899814089),(1771,6644531285),(1772,3726683684792017559557),(1773,51682885181459),(1774,116560313360519),(1775,3763527634444456624153),(1776,119860794851527),(1777,4649011904371877331020),(1778,508962289807368260),(1779,508962288800735305),(1780,436884902144081945),(1781,563017029335531597),(1782,252556090025577527100190015492),(1783,14905541204448148529184),(1784,51683154124822),(1785,1747451634491105284),(1786,65289927187903518518485139),(1787,68009936535594184767242373),(1788,69825095983126),(1789,140202699505868),(1790,72240106916522971331068040),(1791,980486898678163469707078221865),(1792,51682885427219),(1793,1080973868241920017),(1794,110016824881920224040419396),(1795,563003286044188752),(1796,309519165997522238921828179974),(1797,1148541614467629206),(1798,571987392802971689),(1799,53332421533776),(1800,62127776063527),(1801,65289115526649130328965256),(1802,307043285955912527111399260236),(1803,14757823148216879308818),(1804,84023517582450822507331602),(1805,999917878961578119),(1806,122060287959187),(1807,123709555400851),(1808,55529364168745),(1809,69826371084375),(1810,1139543209829392537),(1811,4685900884520682864686),(1812,4027015221),(1813,1148557008301703351),(1814,53332622811168),(1815,29319771904421381364203566),(1816,30829305680793252013326340),(1817,454896551404675113),(1818,117662039179350),(1819,1071983720276877513),(1820,463924642588205063),(1821,7896107245602079424593),(1822,1148519072331514009),(1824,563009883046584356),(1825,21762140573662811898560516),(1826,3689528979069178265604),(1827,2140065532221638107142),(1828,959350843269759108),(1829,508967237542551600),(1830,60480052158502),(1831,495452587550908438),(1832,572013781216305199),(1833,55528894382121),(1834,8560118009301034123397),(1835,3542193746401240399948),(1836,65289410719601851297374341),(1837,314474552341826793549437788213),(1838,572024230469533775),(1839,55531042127945),(1840,454916893846347846),(1841,1783478785128718412),(1842,13503521126143398363185),(1843,463922444504735795),(1844,990909029500002437),(1845,66498890031625530464845957),(1846,391847256133115929),(1847,68725986992210),(1848,572025878663061566),(1849,963883583378350217),(1850,4132358934776217133072),(1851,454892702644117512),(1852,391853303446970393),(1853,436889300727177233),(1854,968375087236694169),(1855,4095641109555126394930),(1856,463904850171043881),(1857,463901001410486280),(1858,9445881516150925041883),(1859,508960090381033489),(1860,29017540449518823783596048),(1861,68723436609589),(1862,1153061707440677054),(1863,3800421132487614603289),(1864,549493036447842323),(1865,14647264289761727758386),(1866,7084198282787278815257),(1867,810731505945059460),(1868,77379554490089514330595529),(1869,65289927187904618030112904),(1870,1139543209829441713),(1871,1819524072674353198),(1872,8781695141207252517064),(1873,83567782993952),(1874,9445872431976593924137),(1875,7932928701997742456968),(1876,968378385838825638),(1877,1842007985816510510),(1878,240188478282967622498522669102),(1879,3800267998004716560388),(1880,3800484189480675614761),(1881,25993934493259411985842180),(1882,1139543209829146678),(1883,436884902143983641),(1884,19663372334),(1885,2140056525022383349764),(1886,68726725238869),(1887,7932955736791659626649),(1888,999917878962077849),(1889,328789163828871193),(1890,4649083970761202810926),(1891,1035941177416278183),(1892,4685981958111276752969),(1893,563003285440045109),(1894,4612194981816908029993),(1895,69827377856572),(1896,4685981958111276490793),(1897,2089330851720652032669765043535876),(1898,314474553005990655443782434874),(1899,34156176249234388490338350),(1900,14647043587536429703177),(1901,2140070035820258713604),(1902,563003286044237904),(1903,563005485268770889),(1904,68723436593188),(1905,572024229798355023),(1906,454910296508039221),(1907,8302025743299115614368),(1908,68725584339012),(1909,563005484866117705),(1910,3173168776439746789401),(1911,131949717749860),(1912,1819489987612565536),(1913,454917444138770437),(1914,463926292795170823),(1915,2271810629665761323893946283327497),(1916,69826370871355),(1917,15089828488003660734473),(1918,436889300391763993),(1919,906210496653181138927253831743),(1920,8389091381),(1921,40134926082070),(1922,549493036112338963),(1923,360328106927792153),(1924,68010268698602296885641361),(1925,283753167957860360),(1926,2140070033072419127300),(1927,490945691066671136),(1928,508942496182009897),(1929,110621398472192531379150926),(1930,68726725271643),(1931,15053106176229332729888),(1932,68726724976693),(1933,572019281995980887),(1934,855784546662424726),(1935,9408740281634817228852),(1936,69825297080373),(1937,1787976884513071108),(1938,4575224926977527496773),(1939,436895898468458528),(1940,97926681115946059326627910),(1941,4169459600602197123105),(1942,4575301489820795904048),(1943,563017031214809165),(1944,2028481149447986733830678185058374),(1945,222852783929048798170506969120),(1946,1013431976379195575),(1947,3763397025106588131334),(1948,222109872169023),(1949,572019281995808830),(1950,3800421132488487018521),(1951,508946893221715985),(1952,12684025909),(1954,56629077106735),(1955,67627347927078),(1956,572019281996005414),(1957,558481542260146222),(1958,1157564208629153856),(1959,508950742586228783),(1960,109412614987874),(1961,56631426015279),(1962,65289853400911829846261893),(1963,77078319199900433156407486),(1964,2398355985748178935849),(1965,65289853400915678338400390),(1966,105014568083509),(1967,463922444504342535),(1968,508966136890007593),(1969,47831507476487),(1970,4058747614811174461495),(1971,9408924975959052632247),(1972,4575080789796601577508),(1973,62128782958640),(1974,140204712927415),(1975,4685981958110806876222),(1976,62129655373895),(1977,9408852888123545190424),(1979,123616465476733266517180420),(1980,52232909922372),(1981,132506252427473),(1982,9335065921172810563638),(1983,1040435979809628329),(1984,91269532467254),(1985,1148550411634614455),(1986,441403896880578610),(1987,1148557008100139191),(1988,65289115526649130328965268),(1989,68725584339004),(1990,572025878461669447),(1991,572025877991931983),(1992,999917328063995912),(1993,140202632208495),(1994,4132331908230449266704),(1995,572017632728301606),(1996,1567320846489067599),(1997,508958989997170729),(1998,79171347292193),(1999,4612194980717128228937),(2000,569514685130579030131716055190),(2001,88255274414896243317981188),(2002,563017030140862524),(2003,3173213809135472132100),(2004,123616428434603792144596998),(2005,1013431976379195590),(2006,123314603001751481291939888),(2007,15053115173532311601228),(2008,77380661294669605875671081),(2009,9482765964655509372982),(2010,77380144799411771899855008),(2011,534855083523314634201018392686),(2012,1085495069048955078),(2013,70125667467947571359662214),(2014,1067421839351357493),(2015,8302021240249244057760),(2016,1639371844329701445),(2017,463918595811434566),(2018,7084364945110549839896),(2019,563012083211083824),(2020,139101106503744),(2021,4575224925327924543566),(2022,67103315448891718815129608),(2023,454914145603985449),(2025,1753173),(2026,17593863954439),(2027,3763586205431351590988),(2028,68726725025851),(2029,2072790),(2030,1837538475210555468),(2034,101167352086678),(2038,1139534415615606988),(2043,1783487578738401321),(2045,572019281391763503),(2046,1639378441399468125),(2047,563000536124137532),(2048,33249260510066138543177732),(2049,1783494178157273166),(2050,69825297096763),(2053,8892344059559316725920),(2054,30226281806193013062418436),(2056,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2703233 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49401980350b65 0x44c0674b299822 0x150c2a28e56819f 0x21ac03588689673) (w 0x2ec6035887c96d7 0x1f3c2fa4c939f92 0x11ac5804c9d8e8a 0x35165dc864e9603)) (q (w 0x366e254854311a5 0x6343388fbd0b45 0x38fe18082a3053e 0x3d0e035867d1139) (w 0x2b743bf82ef0e75 0xa4439d42ef877a 0x189458287d3056a 0xd7a177c06b05de))) (q (q (w 0x13f42644f758602 0x104c0ba4fbd8952 0x179c3268f2882eb 0x395e20b8e569fa3) (w 0x36ea486c90d0a8d 0x97c7e34dbb8aaa 0x32041d883e49fbf 0x331e1808cc69fc3)) (q (w 0x16d27f1c43912a9 0x12d27f3c1c1076e 0x1d8c1824fe9894e 0x58a7f7cbe71fd7) (w 0x14b45274ff188a2 0x3fce4f984b4949f 0x3b660908ed9024d 0x1eba5d4cba904c9)))) (q (q (q (w 0x17ac46d4ff5864a 0x31cc2d748db8706 0x144c62f4c738b62 0x19c434b829e98bf) (w 0x3fe628c89ea8d2f 0x295a803c55514f1 0x107c2c250098306 0x403e2948584883f)) (q (w 0x46469f50138a9a 0x405e0198122a02b 0x4066287897d0b35 0x25fa80dc4991435) (w 0x236a4bfc4e7020e 0x1a1c50548db8a3a 0x40762f387c29417 0x132280fc6111b95))) (q (q (w 0x342a810c4a91e2a 0x153468550238aa6 0x409e33784cca04b 0xbcc1068343062d) (w 0xc5e3608abe85e7 0xd0e7b586171251 0x2afe79c8ffb0e85 0x31b62c68f5318d9)) (q (w 0x3b4a259c9190965 0x15f248cc05f00aa 0x40a62328ed38a36 0x9a7dcc3cf1f71) (w 0x97c0f440278056 0x40ae12f8f748057 0x34b2816c67114b5 0x114c26a4d2d8516))))) (q (q (q (q (w 0xdc0924453889e 0xf3c517502f80aa 0x24241198ec4945f 0x162a762c58d0b66) (w 0x404c204458b8a5a 0x280a52cca590b16 0xbfc7864a0380aa 0x40c61178b0ca027)) (q (w 0x15f42bc843508f1 0x40d646c82b2a067 0x26ba81bc40d0731 0x153426b49af88ba) (w 0x14645b2857ca073 0x24963008924a077 0x28b281ec1510b11 0x1e043aa8c470d1a))) (q (q (w 0x2cec26b503f8efe 0x410e28b8adca083 0x2962822ca710b0d 0x411e0c18a5989be) (w 0xf4c61250498da2 0x412e1488f0c984b 0x2bfa68fcd1f0b11 0xb0a826c325064e)) (q (w 0x46426e4335866a 0x17c02a89cca09f 0x414e2748ca8a0a3 0x350e6a1804b07a9) (w 0x19dc2538f0d0569 0x415e3638ceca0ab 0x2382826c3212099 0xc843574447888e)))) (q (q (q (w 0x41662f38f6091c3 0x31f2794c7751e51 0x9ec0f94c7d960a 0x416e083899283e7) (w 0x19cc26983ad0b5d 0x172c12285c2a0bb 0x91631d86410792 0x325a31dc555155d)) (q (w 0xa441784aaf8106 0x18bc2b28bb6992f 0x3ee62e48fb88c5f 0xf9277fceff0d61) (w 0x150422d86ad0876 0xfac01a83c2a0bf 0x116c2bb506187ca 0x2dc49450638a82))) (q (q (w 0x2de46b88fb05c6 0x3242832c3d309b1 0x5b405b4c9182da 0x41a608982c0a0cf) (w 0x2c4a835c5d70cc9 0x3d4c3574b13828a 0x419e8338578a0db 0x24a411b900512a9)) (q (w 0xd8a837c6870d62 0x343a838cf391716 0xd145c44d0f82d6 0x30263638c089713) (w 0x5c2839d0510f15 0xc84682507580ce 0x41de3088f969a0b 0x9601284290751)))))) (q (q (q (q (q (w 0xe242f386ef1cbd 0x10a601e800e8753 0x3f0a83cc107120d 0x12ac18a4fc38866) (w 0x251c09343158952 0x3f0463a9036a0f7 0x275a63ac0190b32 0x235c77f9005046e)) (q (w 0x41f634385431c46 0xe5283fc11909ad 0x19cc39e5081802a 0x17ba39ec4cf0992) (w 0x14822f7c6e50f8e 0x3622290c52707fa 0x1ac44e43cd879a 0x420e81d89548a4f))) (q (q (w 0x22cc842c06b114d 0x36261e98d88a10f 0x11641f189ef0b0d 0x4226834800e93df) (w 0x204a2e6c5cd1041 0x20aa845c81100d6 0x14647f9508d9fa6 0x42463e78fc0a11f)) (q (w 0x75e02481d71a7d 0x267a4d5c3891355 0x8b4324843f09fa 0x105c1af86b10d5e) (w 0xc0447d86871916 0x18640728856a127 0x4166343905914b6 0xfe284ac17d1f7d)))) (q (q (q (w 0x42661cd9097891a 0x305284dc8fb1071 0xd941b086a10452 0xcc5044c1597c6) (w 0x105c4ce4a09806a 0x1a1c47d869d060e 0x10fc343869f09fa 0x2422183c93911ae)) (q (w 0x38ba4cecaa71a8e 0x38b42bc857b0a26 0xacc3ad82b49a8f 0x3dac233890c8eb7) (w 0x427681c84929c5f 0x275a84fcc9d0c9d 0x71a4ebce65169a 0x5d437489b1070e))) (q (q (w 0x71e30f8a470e86 0x130c1488e7f1349 0x2c7459a8543038e 0xe1e53783b311ae) (w 0x380446984a9038d 0x29bc1c383250d56 0xe341f241c78766 0x1e1c22284370be2)) (q (w 0x26c42088d82870f 0x15244e6438d82ea 0x12ac4aa8387086e 0x24a426784c90952) (w 0x1d1439f8e270f9e 0x8dc49443878e86 0x41470944ab91ae 0x1526363856a8987))))) (q (q (q (q (w 0xc5a2b5c5571e69 0x6046e143178a9e 0x2c762968e988a9f 0x130a59ac1812035) (w 0x1b4454444c382f6 0x12ce1c484b29513 0x3a1248cc0691231 0x4fc57b4d838d8a)) (q (w 0x370e7eb867895ef 0x3f743ed8faf1dfd 0x1a2427e869e9c27 0x3a166b490089cff) (w 0x22ac74cc06b113d 0x3c9e2328f269e6b 0x17c02a8b190dd9 0x2ec443d4b19824e))) (q (q (w 0x2f5e5eb81e89763 0xaca7d7c10b001d 0x248a7ebc2e505c6 0x35c3d049238b96) (w 0x406e2aa8d0a9fbb 0x107e2ab841f14ad 0x4286035867d1141 0x22b2851ccdd1219)) (q (w 0x10e47c650a1a142 0x10dc21a89289f1b 0x429633e8836886f 0x353c42550a79056) (w 0x8bc11b85b49097 0xfa481b83e69a9f 0x15462a8900ea153 0xfbe1f7842518c9)))) (q (q (q (w 0x35ea212c98b1a71 0x3c4512853f0b5a 0x28962748c609317 0x416a630c569020e) (w 0x3ae407b4c6589d2 0x158e2b186b89af7 0x2ff2504c0311411 0x35a406e4bfd8d8e)) (q (w 0x2f241d68c6881bb 0x35c06887e49793 0x1294253876e8fcb 0x386a3b7c4b9096a) (w 0x31a627381390aae 0x34ee08584e91a75 0x403e69d8df5001d 0x396627482d31cb2))) (q (q (w 0x416e27381011531 0x2412855d07b16b1 0x1d543ed8e6515c2 0x2fa40e287310e72) (w 0x2bb41748dc51df2 0x3b48558af3106e 0x2c7c4b68b4d19c6 0x16940b68c910642)) (q (w 0x13dc28d869a920b 0xbf45f489d712aa 0x169448286871272 0x25b41908af3169a) (w 0x24164198c9102da 0x12e472f841715b9 0x14745c949d78712 0x17541d54c918a2a))))))) (q (q (q (q (q (q (w 0x35743878e188757 0x19dc25284a70802 0x48477d81269ccb 0x100457a8ed29df7) (w 0x3b4e78b853d0a72 0x3c5e24b84e52011 0x14fc25550098da2 0x37563628dd4a157)) (q (w 0x1ad24cac1851329 0x5b457d50ad8ad2 0x3bec3bd9080a15f 0x3dc426450b1824e) (w 0xe1407283eaa167 0x2f0e1d78bc2a16b 0x1a6a1d2c3a50979 0x1d1484850b7909e))) (q (q (w 0x10042f88ebca123 0x1a1c5c050b98f9e 0x367e3688d9e9703 0x7b42b980b108f5) (w 0xf0c01c803b024a 0x1f643c087931dfe 0x10cc3c3878b0ea6 0x1a45ab8eeb13a2)) (q (w 0x4965f086870712 0x1af23ecc6c91789 0x41aa5e2c4dd0b76 0x15a45d9506b8bf6) (w 0x30542be50bb8232 0xfa48288e62982b 0x42f656c846f0a36 0xd8c113822d0b69)))) (q (q (q (w 0x104434d50bf9a9e 0x1b2860c51b0aee 0x126c549406d8d9a 0x315c2d94a93850e) (w 0x430e33b8673056a 0x2bd2862c31f0dc9 0x15e42be874519ba 0xc9464b50c78dfe)) (q (w 0x15246a150c98d1e 0x350e2b184088a93 0x1992479c98b11e5 0x14ec27b45f98bf2) (w 0x432e29e85769317 0x2f2262acc5513ed 0x42e25e4c3210372 0x17c1f550cd9dd6))) (q (q (w 0x1e7e076879ea19f 0x27b434e50d18ede 0x9224f6c4670bd6 0x2ea432a50d3880e) (w 0x41c7f88dd29753 0x11622880449fe3 0x108c24f84490151 0x28403880bd0172)) (q (w 0x11260d88bd68153 0x114641182d31495 0x22b24f8c9f11045 0x10e42d74bd79b5e) (w 0x1a0e3418822a1ab 0x2772188c3111045 0x14a467949dd8826 0x435e2ab8a7899e7))))) (q (q (q (q (w 0x42c286cc0e918fd 0x167e2cf859d082a 0x408e81290230811 0x26127b3c6291ecd) (w 0x21c16c49858d96 0x3a62812c133026a 0x27744aa4e998cfa 0x23746648d5ca163)) (q (w 0x381e2378e069993 0x28b286dd065001d 0x14b41d24295852a 0x41960859064874b) (w 0x32c2149c2932095 0x32d665a8cb180ee 0x36aa825cfc10971 0xdac19b83410bf6))) (q (q (w 0xdae49a86628683 0x24aa331c24103b9 0xc9407480ed11d2 0x23a60dc89a91b7a) (w 0x8e249ac18d1255 0x8d430f81bf1896 0x41ec5b64dab864e 0x437e5a68238a1bb)) (q (w 0x438633e806b1145 0x1e1c3b58e8b065d 0x19bc25483b92182 0x6fc73684cb099e) (w 0xcbe14580f1056a 0x3d2a3b5c2ff1695 0xad41598fd7045e 0x438e20a8c789697)))) (q (q (q (w 0x166463c50e58b32 0x24ac4f584b90032 0x249e083892698f3 0x23d415a822f129d) (w 0x14b44a4494f8516 0x326e64d900e9293 0x403e16984e902f6 0x33f253acc3f14e9)) (q (w 0x208a61fc0d10202 0xa3c74850e7858a 0xf242ef83f89d23 0x14b41d28e6b003a) (w 0x177e1d084e50916 0x207a4b8c55512e1 0x18c3fa50e98246 0x43b613f8924a1d7))) (q (q (w 0x367a877d0092119 0x34c2877d0ef0a5a 0x334a698c5e50702 0x2a3c4114cd38baa) (w 0x13ac3688c94951f 0xfc01e82ba992b 0x10240c18c94807b 0x14a46cf4c95a11a)) (q (w 0x325641a908d192a 0x32526cfd0390811 0x252264ac8352012 0x43bc64a494989d6) (w 0x2e4264ac829106a 0x40e625c89dd094a 0x27ac4e78191096a 0x2c8c41150ef8d0e)))))) (q (q (q (q (q (w 0x43ce4a98aeaa1e3 0x24c287acf1912a9 0x36fc2f849318596 0x20b26dfc41108f2) (w 0x208c833853f1646 0x43de51f87ea9647 0x208c59185190b6d 0x6a47ee45b7906e)) (q (w 0x2c8e28c882a8353 0x218646b886111f5 0x20140828dd11045 0x16de64a882f0b6e) (w 0x2b12293c5271151 0xb145258bc702a6 0x208c41a85b71072 0x13720a9c8230cfe))) (q (q (w 0x3a944e742c5975e 0x64433e889d0b6f 0x19fe3668847116a 0x1fda525cf431151) (w 0x2b164228813147e 0x16340c8816b0b3d 0x3a6442588110fea 0x292c562867d00d6)) (q (w 0x48a2cfc6932142 0xe54840800301f6 0x1f1c3e687050ef2 0x36e45e984150be6) (w 0x210c44f81911b62 0x1fec0c885b6872b 0xe5441085b7947e 0xe5641a86cd0d26)))) (q (q (q (w 0xa7c4e6875d0609 0x12d400c8677094e 0x10bc28789cf0972 0x1a4c24685fd084e) (w 0x10242b382c4884f 0x240178097084e 0xbdc19a814903b6 0x1b341aa820f05c2)) (q (w 0x10ac04c40978232 0x6340ed82230012 0x1a8c28789cf0586 0x25c51382130bfe) (w 0x1b3449881191862 0x24c433d8c310b3e 0xe5445040978d9a 0x19fc33e80971022))) (q (q (w 0xaa4618859f097e 0xcf44988153192a 0x20d4414867b0d9a 0x2ac204bc8351c4a) (w 0x53417b40998d9a 0x32841bb8a27057e 0x16dc44d42c58d9a 0x2fc4525908b108a)) (q (w 0x173c36682870cb2 0x1f0c45542879ade 0x53c26e4335908a 0xcd41e485c30572) (w 0x19f42f2828706f6 0x19ec36689310d46 0x2641628d6f0b9e 0xa1e49784b48133))))) (q (q (q (q (w 0xa1c42689ad1189 0x53c1bd824f1056 0x6bc15c84dd0a6e 0x19f45f885c30c1e) (w 0x1b34498867b0792 0x20b428782c50b9e 0x2666b782f70132 0x1424285893702c9)) (q (w 0x126c1e680ab0a66 0x43b4351866b0cfa 0x289c10984810bfe 0x173c3668d6f0132) (w 0xcf40a98c95012e 0x308204bc8351052 0x3f3c44e40998b9e 0x2042055c847116a))) (q (q (w 0x53e40388171f9e 0x21220b2c5b721d5 0x49c0b2884314ea 0x5fc33e814f0156) (w 0x59c0a98c950a1e 0x8440368377059a 0xcf4498809704e6 0x1b641a867b0d9a)) (q (w 0x20c40c88bd31065 0x25c04c81531042 0x20a433d833d1262 0x1b3403686a30bca) (w 0x3884410406d906a 0x199a04bc2f91062 0x25c03640999b42 0x260204bc67b02a6)))) (q (q (q (w 0x72c55a8e5500f2 0xb2c2ed871106ce 0x2acc1858273012e 0x20d4366882900da) (w 0x25e28d8ed480db 0x1022055c42d11ad 0x25d46f7414f9a2a 0x3b2c4514165983a)) (q (w 0x112c24f4211919a 0xa1e3388c8a84e7 0x12da15ccc451aed 0x276c37782c593b6) (w 0x108c13942f790de 0xa1e143829e84e7 0x155c08c909d0b05 0x21ec4da8878866b))) (q (q (w 0x2f2c86d43679102 0xf364da8830872b 0x109200dc01b1045 0x40bc6f64423892e) (w 0x28141d78386884b 0x18ac1e785c0870f 0x10ae765801a884f 0x2552240c0e70eb5)) (q (w 0x14e46f8449f96ca 0xbae2f382ea8a13 0x3d607a83b5099d 0x1372267c5692081) (w 0xa4c15b450b81ce 0x18cc67a42938566 0x167e7d784d68a67 0x167e2cf810109ad)))))))) (q (q (q (q (q (q (q (w 0x2a5a2dbc107167d 0x2d0c2bd45c19502 0x2ec10b809c8c67 0x1a34486409d817a) (w 0x85e70187fe8177 0x13da32cc5391db9 0x60c20f467f8c2e 0x1c465b688f48ddf)) (q (w 0x2523ffc5410edd 0xd540b3812700ca 0x111c81e8452900f 0x111e2aa863b1b76) (w 0x1ad4201844b1485 0x22aa229d0d30492 0x103c5dc463b8aae 0x38fa421c6510cae))) (q (q (w 0x100c52148458702 0x40b414f4407880e 0x59c7848a409097 0xae0dc802a909b) (w 0xf62497c31b2189 0x8640d543d98742 0x24c62b08d1a8357 0x33ea304c6090d45)) (q (w 0x2f447a74937820e 0x289e02f81229303 0xf161e284e90b6d 0xde22dbc5cf1a41) (w 0x15da521c37d1d3a 0xa82540c4370a82 0x216633a867310b2 0x2a5e30c8b8b0ca9)))) (q (q (q (w 0xe34558cb911361 0x2ad62a0853b0a32 0x2612562c68b1d21 0x15a462044918922) (w 0x2cfe6e09072930b 0xa7a5a1c17919cd 0xd841b28229171a 0x2f2e2898578971b)) (q (w 0xe9627680d90749 0x2f4630c8b870ca9 0x208a610c6cd19a9 0x50c37942d385a6) (w 0x277423383ea8287 0x370c06184cc8de7 0xf8c4e68d4f062a 0x37fc7978fc707c2))) (q (q (w 0x18645c3893317a2 0x18402b84450d0e 0x1f143cd8e90862b 0x18447b08aff0e8a) (w 0x27344ee8f2f08ce 0x13dc7678dff12aa 0x15c2228687062a 0x179c3c8431580c2)) (q (w 0x30c19486791ec2 0x82c3748f230ed2 0x132c1f087430e7e 0x132446b8ec90956) (w 0x1a1c18a84a90a86 0x136a030c06100ae 0x1b8c09043158216 0x6760ce8822888b))))) (q (q (q (q (w 0x208a184c3091045 0x36c411430f861e 0xa9e153882281b7 0x38a06fc29901bd) (w 0x34441140e38532 0x35e06b882281a3 0x208a168c2d11045 0xb1c41141a38346)) (q (w 0xb261648822858f 0xb7a0d2c1a51045 0xa6416e42df8532 0xb6e14c82da85bb) (w 0x6b216cc29905b1 0xa9441141ad8532 0x133653d8822854b 0x208a3b4cac71045))) (q (q (w 0x2f34411430d861a 0x29ee5b088228f8b 0x208a06ac0d51045 0x355c4114ac79a32) (w 0x2f366fa882296c3 0x2a620c2991bb9 0x2a54411400b8532 0x335678e8822952b)) (q (w 0x208a0b9c1731045 0x30144114ce79f8a 0x8f611e8822980b 0x208a67ad00b1045) (w 0x2a244114cfb9efe 0x345614c8e969513 0x208a3d0c7a11045 0x396441147e58fca)))) (q (q (q (w 0x326e64d88229a33 0x409268dd00f1045 0x6a441142998532 0x208e61f88228353) (w 0xe4e1c989871b6d 0x261e00a801313f5 0xfda61fc26103dd 0x125c368894b0756)) (q (w 0x128c87a43ab8312 0x1a1c2f38e5d1d7a 0x10fc48644a397c2 0x252e34386af11ae) (w 0x355e21b8f8d07d1 0x2aea6e8cb6d0245 0x1f8c1514abb92a6 0x6bc2f085a28fc7))) (q (q (w 0x6342f2865507d2 0x2a2c23981ed0702 0x9840338a65187e 0x17860ef83db0c8a) (w 0x29760f68a5d07d1 0xa2c15a8e0d1db5 0x2a2e0c789a9064a 0x156419f86c91a3d)) (q (w 0xb8c5c389548ab3 0x3b3c72e86511e2a 0x1a1c79789291272 0x1b042728446987f) (w 0xe3c175444794a2 0x179c75e884f12aa 0x30f62728c3c85d7 0x347e5dc818f2001)))))) (q (q (q (q (q (w 0x336c6b48bdb21a5 0x1d126eec5550b12 0x15a47604def85fa 0x179c75c819a9be3) (w 0x2d1e2708b469beb 0x30fa6ffc2c9057d 0x28c46b44e038bce 0x28c2712c4e51cd6)) (q (w 0x35f420484e516a6 0x32421483f09463 0x20cc26d83c91c4a 0x28c4245839b1292) (w 0x319c26c442989ca 0xb6c19d4a318796 0x181c0c1820d0432 0x8c2ef842f1dce))) (q (q (w 0x1a04064800f1cd2 0x19f421485a50ad6 0xe6c51886851292 0x20e219dc4e50916) (w 0xcec86b45df852a 0x181e7348e488677 0x8c1fc865d085d 0x2c7453c8d15003a)) (q (w 0x181c19d86850aae 0x1394245839b1462 0x143420440239292 0x8c6be8a79029a) (w 0x21240dc886e829b 0x183c41e89090b6a 0x169451c89ff05b6 0x253c82e80c68677)))) (q (q (q (w 0x23d47eb88630d56 0x14dc14588df11c6 0xcec36a8355104a 0xfb4286813d02ae) (w 0x9c204801d092e 0x160c2c2867d0022 0x5341d680e71a2a 0x13946be8fab14f2)) (q (w 0x8c214856b0d02 0x45c06a81170a6e 0x139447f8808827b 0x23fc6cf439b8796) (w 0x8c27280c9085f 0x122e08b80d48193 0x55c19d85df1069 0x160c286849707da))) (q (q (w 0x5340138409003a 0x3eac1d6848b01be 0x45c2ab8d7d14f2 0x1a04272813d0192) (w 0x32601184290ad6 0x34c007810b0735 0x32606480231cd2 0x32481187d10979)) (q (w 0x1432064c4e50046 0x10242a684d7019a 0x13940118d7d0192 0x14b4294883a8047) (w 0x30bc2f840238046 0x1d0c78a87c70dd2 0xa441c68a470dca 0xadc15985ad0382))))) (q (q (q (q (w 0x235c58f89390c3e 0x3b3c73f8e568193 0x19d45a240cd91f6 0x364444d40df8562) (w 0x4f66ae8938822f 0x151a0a6c55f0d69 0x1ac4281878d0f66 0x5a47a5433b8cf2)) (q (w 0xf9c290841b08fa 0x4c00b85ef096e 0x1eac83d8db70032 0x1d0c63f8a470f32) (w 0x184414588df1256 0x1a1c337861f0c3a 0x2d21cdc68f0d1a 0x5dc13384b9081e))) (q (q (w 0x640098017013e 0x1b9c3918eab20f6 0x1ed43dd86df0e9a 0x129448685470f62) (w 0xcec35888df0542 0x16b42d4839b0cf2 0x26a47368e810382 0x187c30e86110516)) (q (w 0xcee0878fc8813f 0x12fc7a1867d16d6 0x22c42b588748737 0x21a21f6c8a51176) (w 0xfb4417833b0cfa 0xcec1cd88368677 0xde416e8d748737 0x1b3c22689731566)))) (q (q (q (w 0x103e258908d021e 0xb34667820f1b69 0x1a403388150ff2 0x13a4261420f83da) (w 0x12dc25386da8853 0xe5c214881500a6 0x17d43e387cd0ef2 0x1954027818f0822)) (q (w 0x26b40f681e90ca2 0x29ec107806d111e 0x21b44238ab30232 0x1ac352840f1152) (w 0x9dc1448374841f 0x2acc08c82cb1b6a 0x2b6a207c8a910da 0x219a214c4e50fda))) (q (q (w 0x21cc3f784291a52 0x2acc1bd82830502 0x43c36789730aae 0x12c4107840f211a) (w 0x83e1cd883700d6 0x161c3f8854f1ba5 0x221432a845908e6 0xe9c052802c881f)) (q (w 0x7d42988dd3001e 0xafc7da804303e2 0x514005867b0586 0x58c66a82130292) (w 0x24b42ab811902c2 0x263a005cbb103e6 0xafc50981f706d6 0x17fc0ef88650586))))))) (q (q (q (q (q (q (w 0x1a9420781f30016 0x2ec408c855710f2 0x428c7a4400b90ca 0x10441618a131106) (w 0x2214328865508ba 0x21fc035800b0c96 0x2ec408c81df10f2 0x2e43284b1106e)) (q (w 0x5f40c08e951019 0x21e443f800b02ce 0x139c7f883348017 0x20343f8817d12fe) (w 0x20fc0f6806900ce 0x21fc2ab88790016 0x219425888371762 0x2c27284d68017))) (q (q (w 0x2ec443f85570232 0xe6c258820f10ca 0xc9c114822f046e 0x2e18c82250646) (w 0x2d3a016c6830035 0x38da021c881136e 0x277463c40a5848a 0x51634385190972)) (q (w 0x5864f58b1718f1 0x129c15a8c7d127d 0x6e406f41f18cee 0xc143b187ce81bf) (w 0x105473241f38be6 0x290a0fac4b50972 0x105c2f841f78d9a 0xc0434f8c8b041f)))) (q (q (q (w 0xdae0dc89b2866b 0x28aa1cdcaf112a9 0x2f444c543a7921a 0x290c5428a52881f) (w 0x19cc0f8447d8d9a 0x8cc11b89a88917 0x130e12a8655097b 0x83a286ce3b0af9)) (q (w 0x83e7708f190322 0x2a22290cadd1cbd 0x954280454f8306 0x160e011882e8a03) (w 0x13222efd0c120dd 0x14f430983b91446 0x181e28987548bdf 0x375232ec6c519ed))) (q (q (w 0x1a1c1c346e78aba 0x132c07883288f6b 0x267c70984a90eda 0x144c5dd839a8997) (w 0x23ec0b686950a36 0x2f2a1cdc6870602 0x12f4357476d8a76 0x16066b485808fdb)) (q (w 0x391a404c46f1c21 0x213c60b483b8076 0x2114573483d92aa 0x4144093483f8602) (w 0x211e1918ffa908b 0x2eb2424c31911e9 0x193a471c55509ca 0x117432748ff88de))))) (q (q (q (q (w 0x262e2738ca892e7 0x3c124c7ce41139d 0x1dfc83049ff894e 0x2f447088f469447) (w 0xedc3b74a318c22 0x290e2a08519156a 0x1cec336877f18e5 0x3d1a529c7af0d5e)) (q (w 0x33a253dcb87044e 0x187c49c4a858d96 0x2ace79c87431513 0x3332089c11309b9) (w 0x640cc84a50706 0x2ad64e784b50972 0x3f5c15b81bd15fd 0x6f44d44adb81da))) (q (q (w 0xdc47a41bd864e 0xe0c25c4aff9352 0x12e42068aaa962f 0x217442f8d64963b) (w 0x31ca42fc5190602 0x397417546258c4a 0x179c3438fd90eee 0x2d4e1d68ca485d7)) (q (w 0x26ba511c7551445 0x417c3c549af88de 0x31ac1ae8654982f 0xf944eb8ae70876) (w 0x11bc1f2803508de 0xfac2198ca498cf 0x329634c84b898f3 0x155436083170b01)))) (q (q (q (w 0x10c4204431789ca 0x143c298852b0ede 0x155c36784288b03 0x25ae298896a999b) (w 0x1b3c27288411d09 0x4232478c8f1211a 0x2014667c67d089a 0x12e4600852099ef)) (q (w 0x30061c48859032a 0x27c0f0838b1c61 0x26a458f8cd10c32 0xc643fd864f0cae) (w 0x87c22c84870bca 0xe442c386a31182 0x300446290d10a1e 0xa7c49582f90f3e))) (q (q (w 0x100c14586cf0ada 0x19ec59e81830aa6 0x35b47e9843119ee 0x1a8a04fc8f11052) (w 0x1b3c29885fd1e82 0x161c32f8ba48723 0x155c7f68c210d46 0x1b3c46f82f90306)) (q (w 0xe446b68fd3013e 0x2e4020807c8723 0x87c0ab815909ba 0x51c0a482710442) (w 0xdfc25082dd00fb 0x181410c81830b0e 0x153468e86a30c12 0x1b3c15484090a56)))))) (q (q (q (q (q (w 0x237c17c8391013e 0x18ec6a8414791e2 0x14c435186030842 0xbe425f86cf028e) (w 0x6dc351414791be 0x1f425041498a62 0x14ac68e86a30b0e 0x60c2ab81490812)) (q (w 0x164472988210d9e 0xa2c46f82f9028e 0x1f64788391013e 0x19f403e81171fa6) (w 0xa9a03ecd75199e 0x300204fc2d10346 0x31f41c4892b1fc2 0x2a208bc28b0b1a))) (q (q (w 0xc9c3f640a982f2 0x2ef43748164828f 0x23340b689c08293 0x55e442881b1172) (w 0x3cbc77c83231c4d 0x1a1c3088d171506 0x1e2c5c98f2882b3 0x18742a2843c836f)) (q (w 0x3f6485b4219886e 0x886180884a843f 0x424a201c2fd1c51 0x3b436d44218642) (w 0xcc3ad443181d2 0x1cbc2188a070246 0x3a7a21ecb070e4a 0x31644344487864e)))) (q (q (q (w 0xb5e16b89788943 0x170a295cb23106d 0x2212298c5bf0f72 0xa2c21e42118422) (w 0x161e6dc81488a9b 0x9c6138817f06f9 0x180e03e810f10d5 0x182607d800300dd)) (q (w 0x24da32fc1791b65 0x1cbe06d82d309c6 0x24da103c2071041 0xb4c06b882f09ce) (w 0x2f3400747b9905a 0x139c16981890fdb 0x1ee641687b9105e 0x31a2425c1a51041))) (q (q (w 0x1ee4085882f0312 0x200a3dcc82d05a6 0x15e42bb88610162 0xb4c34280711646) (w 0x2d8449b48f1849e 0x24da478c2d311e2 0x14dc70d800f01ae 0x23c61698bcd11e2)) (q (w 0x133417c8b232135 0x1efc311497985a6 0x7ac13581b90e8e 0x1b4c0c686af0c8a) (w 0xdd41bf82a70632 0xd5447d906305f2 0x1a1c12786930ada 0x20e45918829169a))))) (q (q (q (q (w 0x13c169808f015a 0x23c42718979025e 0x2b9443040ad9042 0x20e434982d30a56) (w 0x138c09680ad0082 0x2b60bd824f11e2 0x15dc1d6810115c9 0x4b623789e1001e)) (q (w 0x4b4135c4511069 0x4b6027807100f6 0x4b413582610fd5 0x14aa096c17b1052) (w 0x2b4349812d0d0a 0x5ec3f640ad9042 0x2b404184e900ee 0x2b63dc882d05a6))) (q (q (w 0x3c340c98ff3113d 0x1a0c591869f0d16 0x34439787a105f2 0x1f5205fc18d017e) (w 0x25e4228856906a6 0xc3c4f88685066e 0x41c0bd82d3099a 0xbe42b4909a825b)) (q (w 0x64e08387a109ba 0x37c429b80b71071 0x2c8c0c9812f09aa 0xd5404786850082) (w 0x3a020c12d020e 0x4b40208071017e 0x7bc0f6818d1a36 0x13c3dc882d015a)))) (q (q (q (w 0x36a400740419042 0x23e878882480e3 0x1352020c82d0082 0xc3c0d440ad9402) (w 0x2fe47d88c4816f 0x41e2056c9570159 0x20b4169812d89d2 0x116c3b741938082)) (q (w 0x3c4508893005e 0x381c6518fc08353 0x41bc624426b8972 0x32043c387cd04d6) (w 0x19bc33984a50d36 0x15dc7f984b516ca 0x15dc0d4893d0a6e 0x64c06880d7105a))) (q (q (w 0x14dc3dc80db1646 0x312421b8e648353 0x328c22d8b9084d7 0x12d4252826b1c0e) (w 0x14dc2bb89eb0822 0x219c0858a8c84d7 0xd4e06880d7001e 0x116c3b7802f001d)) (q (w 0x24f42bb826b06a6 0xb4c08e85370352 0x64c06880d7105a 0x6a63dc80db1646) (w 0x42c16987e509b9 0x9ae5b0882d104a 0x224a1a9ca811cc9 0x13741d683d3168a))))))))) (q (q (q (q (q (q (q (q (w 0x3e47eb905488a3 0x11441c580070e16 0x12e408e802f0216 0x3c25a84a70ce6) (w 0x12d4337869f105a 0x2c8c06880d704d6 0x6a449e87b901b6 0x85a0c9c1931042)) (q (w 0x5ec75341a993fa 0x20b416980410326 0x37f435e40419986 0xce426889f106de) (w 0x68c0408da7013e 0x404085800f016e 0xf5a05bc23d05a6 0x1af426e86350c72))) (q (q (w 0x34644f883690ad2 0x7e419c83748327 0x1d40c982a7033a 0x8f416980b70262) (w 0xf441e9863e816f 0x9b42b486bd09ba 0xdbc0e6419386ea 0xd140c989f1054a)) (q (w 0x35c068800f0216 0x2de169823d016e 0x59c0c9c1a90af9 0x35c09480ac839b) (w 0x13a4169882302ce 0xdb46fe86b6815b 0x68c04f89f106e2 0x2b467e810b001e)))) (q (q (q (w 0x734411808d068a 0x20dc59180b7030a 0x2de34282d31aea 0x1a0c0d1895718c5) (w 0x13a404685db05ae 0x33e2094c2d31046 0x1ee405b86c705a6 0x229a05bc82d0082)) (q (w 0x23ec4f988c50462 0xbe42eb8b23039b 0x35c0d1809f05ae 0x328c41841f98d0a) (w 0x2b7210bcb231056 0x2f84771802f13ca 0x3c25a84b90d0e 0x254444c88911126))) (q (q (w 0xbe415380d1042e 0xb5c2e885d7039a 0x20b409481f905a6 0x1043428b23016e) (w 0xbe468941f98f72 0x85e59182d3039a 0xa0c0fc819d034a 0x2dc41686850252)) (q (w 0x69666187b90082 0xa0c3d0819d042d 0x34434186850252 0x7e4187821683f3) (w 0x1a1409482830d06 0x1ee405b800f106e 0x6940408075105a 0x14aa094cd750082))))) (q (q (q (q (w 0x33f20d2c6851aea 0x27e169809f1f5e 0x64e0b381850325 0x1b4c4a0830903c9) (w 0xdfa0f2c56d1aea 0x426a0c9c2d30326 0x6940f2819305f2 0x35d441b856d0da6)) (q (w 0xbe40b980be8327 0x1a0c0568835013e 0x20dc0c988231a32 0x2dc09481a51aea) (w 0x1ee441682d30082 0x27e0868a948083 0x2b67938a150af1 0x10602086851b21))) (q (q (w 0x22d205bc6852119 0x5ec65840bf8d02 0x1d603a88208253 0x415a0b9c2031041) (w 0x253450f41938ad2 0xb3475f41a58d6e 0x7e617187ae83cb 0x3aac1b0831d0e89)) (q (w 0x9fc1114203983a 0x88e21f8bfa842f 0x8c633888e711c2 0x2ea11ec00b1265) (w 0x1abc135ceb70822 0x8bc12c87771c22 0x9fe21c803b1c8e 0x3382152c5eb16e9)))) (q (q (q (w 0x1da440242d38ed2 0x33540518cea85af 0x3e042ae835102c6 0x1a940b382a91482) (w 0xb5c0b6882f05ae 0xb5e275884c8147 0x28c184c119016d 0x20d47c98fde8147)) (q (w 0x3d9c3418831106e 0x33ec4108f6d0aba 0x20ba187c0a306a2 0xc3c3b4833999c2) (w 0xda606d908c861f 0x41401fc03f0581 0xda4098436d8592 0xb240b3892d06da))) (q (q (w 0x139c8464369820a 0xda45b080a709da 0x3e7441743698592 0x59c06b813100f6) (w 0x1ee08283690592 0x235a1b6c369105d 0xafc41483190ffe 0x24f4164802f1a76)) (q (w 0x20dc295893d1fa6 0x34441c800f1aea 0x414187816701b6 0x14ac47d402f80f6) (w 0x7b46ba835d106e 0x13c6b89069035e 0xda403d803f001e 0x4c47ce830f1072)))))) (q (q (q (q (q (w 0xb240b38105005e 0xaa468188210d0a 0xb241b6802f02de 0x1fa40b687f8805f) (w 0x5a40b7881480f7 0x57c2ab80b681b7 0x28408a800d0296 0x101401f809c801b)) (q (w 0x28408a8009001a 0x3be4695827e801b 0x3dbc79d90770d66 0x126441a88290c22) (w 0x3401fc459093a 0xaa452088391066 0xc3c18c833902ce 0x20140178115151a))) (q (q (w 0x3608a82bf005e 0xafa04ec309057d 0x2fcc41440a18232 0x20c41758835024a) (w 0x20840ed85a50d06 0x3bac4144115897e 0x19945f085db121a 0x87c83585e51062)) (q (w 0xfc68b861f106a 0x45460282791066 0x24e446b860f087e 0x20ac6ba88370d0e) (w 0xaa425f856b0582 0x4641a3834d0632 0x290441c809d016e 0xbc19c8ce1061e)))) (q (q (q (w 0x360178805001a 0xbac01fc6831061 0x27618788391056 0x14744a5831d1919) (w 0x3b3c47d8f8b0d2a 0x151a05bc4bf0d0e 0x87c646811587fa 0x235c3db861f0c3a)) (q (w 0xbf41ac8ab30d5e 0x2de25f8687016e 0xd6446b8cdd1295 0x2cd463788288297) (w 0x3e2c2878a2b074e 0x16345f0814b11f6 0x12fc3438a41016e 0x13942e783ee816f))) (q (q (w 0x4944148b73166a 0x2dc41986831062 0x20ac04e8835093a 0xb1c41084bf0ad6) (w 0x20e4520833919c2 0x276017800d061e 0x156c1e3862b08ad 0x3547df89490812)) (q (w 0x13624e804d09d6 0x2e743da83591d9d 0x288205bc8d70956 0xd7442b86af0466) (w 0x2dc2a280cd06b2 0x1344148069216a 0x29046708167106a 0x208419c806b211a))))) (q (q (q (q (w 0x20cc3418831058e 0xbc006809d105a 0x13618788390d0e 0x3f7c82c835911ad) (w 0x1a0c418804d14b6 0x20b434382c71042 0x341878839013a 0x17b44ee8bfe809b)) (q (w 0x187442b80cc816f 0x1a1c35788d70c3e 0x10646ed89cc819b 0xd6c18e8e270e7e) (w 0x3bd405b80cd0646 0x1ac0268d950d0e 0x208404e882d211a 0xc3c41c8ce1058e))) (q (q (w 0x2014661802f001a 0x155c827400d805e 0x13666e8546805f 0x2daa04ec6cb12d5) (w 0x41441f440cd8cfa 0x1dbc5828f0281ab 0x328c6eb8cb3156a 0x52e5828122824b)) (q (w 0xe0c3c5876f20a2 0x12e466e8cb3094e 0x427a0afcdd7096a 0x31ac21f82590712) (w 0xae450a82fb1ed6 0x11bc0b6857b1dda 0x35244aa421f80d6 0x144428b83e51ee2)))) (q (q (q (w 0x11bc32b864f045a 0xbae57f876e84ff 0xc2625c8cbf1921 0x30a2187ce7f1795) (w 0x25ba1a3caf10eda 0x176c410434d93ae 0x1f3470284b686d3 0x2cac7938c6b0f0e)) (q (w 0x104402436d8712 0x1ee06d807a86df 0x2a4a06dc06b214d 0x13ac527437182fe) (w 0xf462b28bac874f 0x326a1e9c4e51bb9 0x1b144b843ef89d2 0x106601185f6880b))) (q (q (w 0x19fa228c22d14f5 0xc0414344578c32 0x127628c8c90850f 0x862266c6870d29) (w 0x17ac7e842198772 0x156e2c68b2889a3 0x20822b2c3ff20f9 0x9e4410427784ee)) (q (w 0x9ee13d882084f3 0x20820cfc19f1041 0x9b4410419d833a 0xa06140882084db) (w 0x2082141c2831041 0x176441045d78bae 0x17462e888208bb3 0x20822e9c5d31041))))))) (q (q (q (q (q (q (w 0xb4441042cb8596 0xa16142882085a3 0x2082137c26f1041 0x22c4104087810e) (w 0x23604688208117 0x2082040c0811041 0x68c410407980f2 0xb3e16788208347)) (q (w 0x2082163c2c71041 0x73c41041cb8396 0x74e0e98820839f 0x20820d0c1a11041) (w 0x21441041a7834e 0x7ee0fd8820810b 0x20820e8c1d11041 0x7fc41042d585aa))) (q (q (w 0x7f60fe882083ff 0x2082102c2051041 0x77c0ec42018402 0x76e0ef81da83b3) (w 0x178a0d6c1df0359 0x77c16f45db83be 0xb760ef82dc85bf 0x13720efc1df05b1)) (q (w 0xa0c10242d98ad2 0x17de0e985c28bc7 0xfd6274808d07e9 0x3a315c61f20d9) (w 0x311477f463583a2 0x76612081d88c73 0x263c2cc8ca515cd 0x74c16582ba8483)))) (q (q (q (w 0x1a642ce463f867a 0x19fe15082a30cea 0x7be0f78e7503d5 0x52234ac2cb06f9) (w 0x2d7c3ef46b796be 0x2e1c7ca472f8602 0xa4411982308edb 0x3052118c2b3056e)) (q (w 0x1e862be84351cfe 0x3ddc3ed47af8af2 0xecc641899d0952 0x10ec26547b59b82) (w 0x362c4e190c10e02 0x14fc6838e712156 0x8c447044cb8d0e 0xa82118c6870642))) (q (q (w 0x8023dcc1230026 0x42223dfc1d30ba2 0x422200fc01f03f6 0x178a0fdc2cf0102) (w 0x19dc57745e38596 0x12dc20983968fcb 0x1fb604682048fd3 0x49a3ffc4971879)) (q (w 0x304480b407b80f6 0x208e1678e7c9043 0x2d2a426c3b10699 0x74c0fe48578862) (w 0x34fc1a88bc491e3 0x25067f486e8927b 0x2f9a1bbc2d106ed 0x25262be857b0a82))))) (q (q (q (q (w 0x15042b78bd112a9 0x24224a6c6870a36 0x9bc10949518c3a 0xc0cc426f84f6) (w 0x1bac37280f90e4a 0xa7c150897505f6 0xa2c15882b30382 0x7062b487d481f3)) (q (w 0x23242ec51910b9 0x25ae09a813303be 0x2600484ef07b1 0xad44d4803912c1) (w 0x2341b483f687b3 0x74c1658a7687ef 0x25c62ab889a92c3 0xb2c1ea8049057d))) (q (q (w 0x25ca4bcc5f71b32 0x16ac50349738c26 0x16ae33980f119be 0x214e2b6890110a5) (w 0x37da069c0d31f11 0x3fc069499d8102 0x2a7401e800e81a7 0x275e5248a7e807b)) (q (w 0x171e0e98a5f0b8d 0x2a744f0c075001d 0x27ce780873a93cb 0x3e824fec1a703fd) (w 0x3eea500c4d90136 0x172c122844b0b82 0x37b2122c3c91c6e 0x48c1478eaf006e)))) (q (q (q (w 0x1a40c88e5312ca 0xe4091444b941e 0xcfc34a4035806a 0x17061808e208073) (w 0x208a34ac0e7140d 0x11c0ed496583a6 0x76e24781da808f 0x8aa247c10d1401)) (q (w 0x2fe435e4a018632 0x310c5a2860f0cea 0x2047aa4a2b8372 0x1d44a1890a9493) (w 0x250c046890a949f 0x14dc0d78c3a9217 0x297e3088a9b1f6e 0x135453bc04502c5))) (q (q (w 0x6b610a81ac94f7 0x425a10ac7e7026d 0xa9a1cec39d0baa 0x7ea06bc0d70346) (w 0x3d0c45d41fb83a6 0x2a3603a87e69503 0x5ca549c1350272 0x81a11dc2070476)) (q (w 0x3d9449c4a9584f6 0x812559c3b3038e 0x26b255ac1d30ba2 0x2bbe12a8fc70466) (w 0x2c6a594c0191255 0x193a5a2c5e71e32 0x5d434d4b5f8c4e 0x2aa25b2c1c90bd6)))))) (q (q (q (q (q (w 0x17342e14b7581fe 0xc8c5444b9383a6 0x2e9600287dc9513 0x3f8a5e2cdc120a1) (w 0x1abc48489291ea6 0x2f2e343858d148e 0x22f443f8193116d 0xd141bb41939172)) (q (w 0x3f845cf43778506 0x2faa5f9c58d12de 0x157c829810d07ae 0x2fbe1548bee97d7) (w 0x39125fcc6292159 0x7442f14bff8716 0x4b2600c07906d2 0x2922096c943011a))) (q (q (w 0x7f400781af0d2a 0x40a34ac4e3185a 0x27a2081c5d1039e 0x23d47be41cf8372) (w 0x24241d68e0b01ce 0x294418c88911126 0x3a0a448cdbb0c1e 0x154c566490984ba)) (q (w 0x27a63398b048aa7 0x292603e810f10cd 0x21ec03e810f10d1 0x12d44f4876e959b) (w 0x19aa4f4c0690246 0x19ae2eb85fb04f6 0x168a242c485080d 0x34ca602c5d71096)))) (q (q (q (w 0x8ea616c5552036 0x14d45f584d70256 0x255c69c8bf5073e 0xda41fb808d0796) (w 0x416c24b84e50aaa 0xfa47e187b48257 0xecc48c8c71185e 0x113c616439f8b1a)) (q (w 0x155426f8fab0d76 0xf41d284088797 0xb340c48b750ab2 0xe963ec833f09da) (w 0x382a1fbc9431b0d 0x3ec415b83ad01ce 0x33b229ac5550372 0x13b469145598aaa))) (q (q (w 0x162c67985848f6b 0x1ed627681890f6a 0x34c166899d13c9 0x2b223ecc4ed0312) (w 0x234c33b84a919b2 0xf762a883dc9233 0x62427687b50b16 0x16142948d688aa3)) (q (w 0x1574294c4eb0b12 0x2f413980b88b0b 0x183c1258655049e 0x1d4040800e8173) (w 0x9ce1678c4e80eb 0x18d6160819f0c69 0x9ce84682731049 0x1ed62b483510fa9))))) (q (q (q (q (w 0x87a4f2c6e91475 0x13e44894beb99ba 0x9cc5fac8250232 0x32b45708bea985f) (w 0x5b4457888d1136 0x14e40ba8b4097d7 0x222c6568ad90766 0x2fac03590e10bde)) (q (w 0x422c850816d0d26 0x30bc5258c931683 0xb02139c2730db2 0x46e16381d10236) (w 0x74636c82731ae9 0x2a9410683511221 0x2094167810d04e7 0x4141394beb83a2))) (q (q (w 0x7445f580cd059e 0x21d425089d484e7 0x2af2617c86517d7 0x9cc6178c3b859e) (w 0x30be33a80f684e7 0x255439f8cb30e52 0x9cc61d886c987b 0x9cc3b4882484e7)) (q (w 0x146428688ae84e7 0x7445f6450d80d6 0x3b2c44d41d1904a 0x35846e090bc98b3) (w 0x222c40888a10766 0x84441b8c5900d6 0x149c108cbb11682 0x313a139c27303a2)))) (q (q (q (w 0x6bc4eb4b41858e 0x226c15e80e70766 0xd4448d888b1142 0x2ec400685270a1a) (w 0xb1c6ba81d1106e 0x237a0e8c82504e6 0x25cc2c68c9d05f6 0x15f427e8f3317ca)) (q (w 0x31ec793846f195a 0x16b44fb42738516 0xd6472589a901f2 0xa2c63d846f06ba) (w 0x149e13988348a1b 0x20a248dc5dd0401 0xd32293c8330a4e 0x16341c483931fc2))) (q (q (w 0xd361458c7b01f2 0xd3446388091e6d 0x9e42c8891a9013 0x1fcc63d80f9010e) (w 0xbec0c688091126 0x2bfc0d788df1256 0x1f5418c834b1352 0x15a4293816702de)) (q (w 0x12fc145811d020e 0x744413882b0d26 0x202676588368a4f 0x209c4048d0d1149) (w 0xfaa293c1d10a4e 0x12dc00984a5135e 0x246e594892b0972 0x149e8468527105d)))))))) (q (q (q (q (q (q (q (w 0x7f4102884b0bb9 0x177405486628bbb 0x21c05c82790d76 0x59c0838ac11f3a) (w 0x11bc703857d0a6e 0x1b6441a851905aa 0x20b41548cc30d26 0x149c415882900d6)) (q (w 0x2a6417882703a2 0x15f440c84fd043d 0x3c9c2378273195a 0x31ec13e873e8173) (w 0x3524501907b0242 0xa2c05c881b118e 0x206428688de8173 0x12fc05c816d1036))) (q (q (w 0x41ec86c81208173 0x203c63d816d1a92 0x2e210fc28b1126 0x279205cc21f1d96) (w 0x2e44154273963e 0x2c1c42b87248173 0x45c28c891b04f3 0x221440688df024a)) (q (w 0x2e443d888310f2 0x74414580a90422 0x45c48d8d7a8173 0x22e463d8d0d1a92) (w 0x227445b888f10fe 0x2e60e8828b0172 0xc6435c42119986 0x11bc19c857c84fb)))) (q (q (q (w 0xe2485c450d8a32 0x42bc79384350972 0x206c0b68b191826 0x2a410885190a1a) (w 0x3bc2108c82903a2 0x25cc26886990ef2 0x2c9450a8f6b0872 0x1f14349851b0db2)) (q (w 0x2b640b68cad09fa 0x222c40888a11146 0x2a40e886a50422 0x2a641788270172) (w 0x212c1428087040d 0x2e643787ef0bae 0x208c2bc8ec715c9 0xd8417c86a30a1e))) (q (q (w 0x2a942ff82bf0632 0x18bc35f82cf021a 0x1eba0e8d08d104a 0x20dc108c3010a32) (w 0x3b7c01f41d183a2 0x7446ba88371e3e 0x3b7c05c41d18152 0x1afc5f688248173)) (q (w 0xb3c0438a9c8a1b 0x143427980cd0fee 0x1f2a279c16f02ce 0x3c7a293c1990e52) (w 0x20dc16a82d30172 0x7440b784f31012 0x20c205cc0a900d6 0x19ec349864506da))))) (q (q (q (q (w 0x74676f882882df 0x22fc63d8d7f01f1 0x2fcc41940f98516 0xe2434986450a2e) (w 0x3e41c48b2b1946 0x3e6035867b0d7e 0x2e408e80a9211a 0x202405cc8291aea)) (q (w 0x17941c08c0485a7 0x3fe425c883106db 0xb4c41b81d10a32 0x423205cc0a90172) (w 0x5b407c42d38a1a 0x11fa07cc21f02de 0x87c07c88ad022e 0x2e403580a905a6))) (q (q (w 0x46448940f99aea 0x87e63d90d882df 0x23246a4812120f6 0x8461458211103a) (w 0x8440b68ecb1039 0x5bc62c88368423 0x1ac27c821117d6 0x21d2108c0f90172)) (q (w 0xdb443742d39682 0x28547758ee91d7a 0x15e421a903b00d6 0x1a945a085190afa) (w 0x13cc5a0886689e7 0x5b4006880a89e7 0x205a169c2d309e6 0x3bac7748ebd06da)))) (q (q (q (w 0x2b21b6c06b142a 0x19141b68b19219a 0x15e421a903b00d6 0x203a1b6c5190afa) (w 0x15e421a836d1556 0xce428c903b0afa 0xb4e35282d3106e 0x2b43418eeb1155)) (q (w 0x304c8578519086a 0x204c446883702da 0x1ac07c821105a6 0x2a605c80a90d4a) (w 0x20aa056c4ff1f09 0x37bc77840a98152 0x1d2205cc4010f0e 0x2704114826913e6))) (q (q (w 0x209a07cc16d1aaa 0x34c425c40a98152 0x1464108c9cf1ff2 0x2a6054882e85a7) (w 0x2b3a1b6c2cf1d35 0x1be405444f38aba 0x14367b688c889ff 0x352408b891b12bd)) (q (w 0xa2c63d88351256 0x20da27fc4ff1066 0x3d4c61e45dd9fb6 0x3e2c780829f0cea) (w 0x186c32a46638602 0x1d4c372845d04b2 0x352415181990e4a 0x3e2c4638bb511b6)))))) (q (q (q (q (q (w 0x9647ba461b8602 0xea446d8663187a 0xc047c588351e02 0x1f8c30d83010fc6) (w 0xcaa27fc4ff0602 0x1a646eb432b95c6 0x209a30dccb312e6 0x330c27fc82909fe)) (q (w 0x1be649680a88cc7 0x1a3d7c5550fa9 0x47c38a83eb0716 0xbc432682b30282) (w 0x3e2c3458fd90522 0xec406a4007963e 0x195206acc4b0e7e 0x3e2c5dc883d08ba))) (q (q (w 0x117406a42f191b6 0xc7c18d82f081ab 0x1c3248fe685e3 0x35441e40079fb2) (w 0x2c7c1b088db000e 0x2762003c35f04b2 0xc6417887af06b6 0x6045a08825000e)) (q (w 0x20cc41a88f70fd6 0x2d044124007900a 0xd6476c873e81ab 0x211439f4181863e) (w 0x3af442142f18dfe 0x1e7c30d8e090ede 0x60458f82f106ba 0x20d406a883305fa)))) (q (q (q (w 0x2a437c8805000e 0x209c846866309fe 0x13ca003c82b1052 0x15544c542f182fa) (w 0x1b6c02a814a89e7 0x19d414781990e4a 0x3dcc772829f0546 0x52e28687e309e6)) (q (w 0x2a40a588df1049 0x225c33d88908297 0x20b405486a50296 0x374c351414b80d6) (w 0x13fe362862f0bfe 0x102410982f51a39 0x18bc04e84ff0c62 0x1f5c27fca511b76))) (q (q (w 0x2a4003814b05f2 0xcd20a5c06b105a 0xa8c34b83358a4e 0xc043f18ee513aa) (w 0x20a40a580070c8a 0x1b1432e8d428297 0x149e0a58cc28a1b 0x1b1427384851859)) (q (w 0x1a4c0548555000e 0x32944b744858a4e 0x19760a580d48c37 0x325a242c4851009) (w 0x1c0c39d81410d16 0x1ae20a0c2690e92 0x312c0a046638d8a 0x2c7c1b0835f02d2))))) (q (q (q (q (w 0x3e2c41986630632 0x2a42aa80070c8a 0x1e24285270cba 0x20cc41883890c35) (w 0x149c0a580070d06 0x1e415908d1052 0x209a054c2331c8d 0x41c0e04007800e)) (q (w 0x506003817b068a 0x2c820a5cb3d1039 0x1c0e0c8250596 0x13541a28a76890b) (w 0x39c59e86a517ee 0x237c1aa8b4b100e 0x2cf444b45278516 0x12140a58cc30a4e))) (q (q (w 0x52e0a084f9000e 0x20d428c815f1c0d 0x20cc414882f100a 0x20da0a0c1410296) (w 0x18d4103414b9932 0x1b1c5684485954a 0x50600381410a4f 0x9e646f828b04f1)) (q (w 0x16c532461b9236 0x1c6b1814080b7 0x93c5508e4a800f 0x251c56f414186ea) (w 0x1a646a246359652 0x20aa32ec5130a36 0x1e4158fd3000e 0x32f41f489dd167d)))) (q (q (q (w 0x198e1d9846f0bde 0x1c37cc4e911f1 0x19542198ab88e2b 0x2c341ab8c6d217e) (w 0x1f16131895c8867 0x1b645f68ecb10e9 0x1bdc2198a3a8fab 0x1bc14f84b70a22)) (q (w 0x1f1414784a71fd2 0x261c018860f1616 0x49c6a48a0d15c2 0x111441a83391066) (w 0x1a942b48805104a 0x1c41384bf07b6 0x20da219c82f0e2a 0x15a44128ecb1732))) (q (q (w 0x1a945d38bee888b 0x90444047c58c8a 0x1f1428c89eb05a6 0x20bc1b4844510ca) (w 0x2f62219c0070866 0x163463e8be517ce 0x231a222c28b01ee 0x1bb439f84450dfe)) (q (w 0xc40748b6d0e4a 0x352409381210862 0x1116402816d20f6 0x3a410386e913bd) (w 0x4840c6804f0062 0x5b483d892b024e 0xb6c2228369100a 0x14640b044458552))))))) (q (q (q (q (q (q (w 0x1c2228826900f 0x211686e8120888b 0x1c542198445105d 0x11163eb88de8867) (w 0x16641cb8d8f0331 0x1f8c1518ae70a3a 0x20dc18089d5050e 0x215e223871587b6)) (q (w 0x1c54448c62f1ba5 0x215c2aa86c519d2 0x10ce41380070866 0x125c2c484070255) (w 0x1b14674889109ca 0x1b645f6412b8aaa 0x10ce219882a880f 0x1c567808c8d050d))) (q (q (w 0x27cc3a4826908da 0x5b46d283610452 0x1f6c31248578602 0x20ac2198fd28c4b) (w 0xa7c7a28b0c8867 0x1d1c13448919e02 0x156c1de8d5e91f3 0x68c00749478b1a)) (q (w 0xb5408581010476 0x42e0ce8a948203 0x35d20d1c43301a9 0x25be41b895d8866) (w 0xfba4b9c01512f5 0x262e28c82d5165e 0xce428c8be3218d 0x13d475d498b9316)))) (q (q (q (w 0x13d62c68b4f0032 0x1c4b7898b105d 0x23024b7c1a30866 0x33745c8498b8d06) (w 0x15e42be8ff9086a 0x40409c81672076 0xaa404684e905aa 0x1a0c40b49d78a32)) (q (w 0x262e4c5836913ae 0x42bc60984351639 0x262e28c898b02da 0x135a37cc6f91035) (w 0x275e04684e90202 0x274c3a287810c49 0x275c40c858d18da 0x15e42be8537086a))) (q (q (w 0x14645f1806b07b6 0xaa437c83690d4a 0xb5408081388c4b 0x59c402808d09d2) (w 0xaa437c83690c4a 0x5b453a41019316 0x330c28c898b0202 0x9a402c8b6c8203)) (q (w 0x1b943a381270242 0xd841b2831b0e7e 0x54009897a8c4b 0x1cfc093812116da) (w 0x1896636862505fa 0x1c4b78101105d 0x3792080c1a30866 0x40441341a3871e))))) (q (q (q (q (w 0x111c00341019fa6 0xb540be83ee92df 0x10cc0808007100a 0x145434c884287df) (w 0x18b424f865692f7 0xe0425c449f9d7a 0x127c2f285a31317 0x23dc13182fd12f6)) (q (w 0xfe4287898a91ef 0x139424c808b166a 0x1fac37f88f68933 0x212c41984991482) (w 0x3f6427a44998bb2 0x20cc41885e717a6 0xfbc06a88370932 0x404322896f000e))) (q (q (w 0x201206ac8270866 0x4ae00386f90256 0x18944c2866b1061 0x209441b88271066) (w 0x1b141e981671682 0x25740958835092e 0x404219800701aa 0x84206ac82b211a)) (q (w 0x2cf4080c8750942 0x66463e8b768257 0x12d47f48b290ce6 0x24ac33d852b0972) (w 0x164406a812b0516 0x20bc41980070bb2 0x21d44dd8ff88257 0x205a108c86d167a)))) (q (q (q (w 0x20da1e9c81d16f6 0xfbe418852b16d2 0x20bc06a8835167a 0x114a095cfd30256) (w 0x4234223855509ca 0x354003812b0d92 0x17947fc88368257 0x63425c83810b46)) (q (w 0x2cf4417852b139e 0x10ce00380d50bb2 0xcfc361834f1221 0x20d4219882f07de) (w 0x28dc09580d50596 0x4ae846812b01aa 0xd3e140808b040d 0x14ac4028e870fd5))) (q (q (w 0x212c33d834f105e 0x10400388350bb2 0xd3e06a812b05a2 0x35d44178b851069) (w 0x3546b1812b069e 0x482095c82b1fa6 0x259c093407380e6 0x3c044af434f8242)) (q (w 0x24844ad43ef9256 0x1b1c14183551016 0x81a219c0d50256 0xda4402808d126a) (w 0x250c40244538506 0x1c21984530933 0x1022219c0d50256 0xd144c28563124a)))))) (q (q (q (q (w 0x1c1b486c71a5e 0x114e06a812b0506 0x114c4168ba116d5 0x43424244338866) (w 0x2014165808d16ea 0x1c7e9828306d2 0x1cc06a84330256 0xcfc165837d02ce)) (q (w 0x4ac36382830866 0xeaa039c82b01aa 0x250c27881890846 0xdda1bec369011a) (w 0x287c6fd43778d8e 0x27c4179863119ca 0xddc18886c71a5e 0x4ac03983690506))) (q (q (w 0x26aa003c00701aa 0x3152039cc6704fe 0x1cc1f540d588de 0x205c31a846f0712) (w 0x203c406881b102a 0x12e425289ae80e7 0x9fe62a812b9cbe 0xbce413867b1011)) (q (w 0x1cc08380d51061 0xbcc41a88290ad2 0x338a039c82f104a 0x4426742f396a2) (w 0x13e42b482f28623 0x2d4447a4377823a 0xddc44781810ad2 0x47427c88df1a92)))) (q (w 0x2d2c0738c5486ef 0x21fc021846f0ad2 0x21641bb8879110a 0x237c188854d0b22) (w 0x47427c88250516 0x3f4c00385a500e6 0x87 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,140203169316904),(4,574473699359210129510244614277),(5,572025328839942191),(6,100609676443681),(13,8412152194057900466201),(15,64986515060305552884154408),(16,7969880750134456926341),(17,123709488275657),(18,116561655931021),(19,990910679572848773),(21,4169428067157797052452),(22,436896446344929305),(23,123709488152759),(26,4764934151),(28,77380661164109204261437480),(30,534847527736942039470343078020),(31,819252),(32,12953264180),(33,42374010698610287897562956561350303784),(34,126457260597391),(35,69521425955105633276846121),(37,1148550411634647175),(38,12913153249393488076878),(45,508946894630821893),(48,314474553079705560948094083081),(53,712789),(54,9372085506265330876488),(56,8523364146484884848772),(58,84122438541352),(60,110510113611816),(61,8264825971334438920200),(62,139103321989175),(63,7969916788280344584325),(64,84121834528808),(66,110510113595432),(67,84122371432488),(69,110510650499112),(70,110511187370024),(71,118210452439092),(73,247720521641435143),(74,10805051408),(75,38388006958739093682102330),(76,633898146676459607517467230240),(77,118761685901462),(78,1139543211977056444),(79,968374536943902772),(80,118210252177591),(81,9408875406115842981921),(82,76775645023141755612676297),(83,8302007711856162185364),(84,4095438422831406571526),(85,38388006882156456922497070),(86,53882311630898),(89,9372026980913873535142),(91,563017030543646797),(92,309512213530320782689401421856),(93,38387933104204405648506956),(95,123159597318240),(100,2576175538527306796195688103485462),(101,999887088206897294),(102,139102583701558),(103,968374535534575763),(104,84122639949876),(105,65289853441460719838240915),(106,549710362740045312775957422153),(107,6936804518167793008680),(109,1015895),(110,70125999554385140944257157),(111,463909248687333417),(112,55531042119757),(113,954845044417790005),(114,68726255394893),(122,423386198628032519),(123,10773348928149529100292),(124,309518863323255391756847620112),(128,5111741693517274775415497819602997),(129,132506654728232),(133,72846340749789057327202344),(135,139103321989303),(137,999917328065290387),(138,12913153249393488019533),(139,3800484189480675631157),(141,968374534258720808),(146,34155954847770358214729753),(148,7969898769482849132679),(149,37480869827124459819573316),(150,968384433756512296),(158,38388006954228345953943607),(160,42373645538478490197035969347823870025),(161,145691330953243),(162,314474553042857115394958090293),(163,572024226576769071),(164,314456416978594864540265103366),(165,1015908),(166,1153061708313092311),(167,68010194902618802994356384),(169,869295340913229876),(171,623994323614014656020375576624),(172,4686036006804967317569),(174,7010483406423381401742),(175,34155954861285006193008665),(176,37783064348007572443684917),(178,14905541204447678767136),(183,140202229817527),(185,8560118003803140194344),(186,51132458672198),(192,22065294568456880201850905),(195,9408924968811555397777),(201,67707778565886061436469312),(206,95118829191208),(207,95118829854760),(208,125905692565544),(209,508962289807433805),(210,633902378027517761154663850016),(211,125905155432488),(212,1080973871396167761),(213,8560320682279919001733),(214,42207877501359258044382718646785843241),(217,88859848225856477404135430),(219,18611220419660878860834362446597111824),(222,571987392802971655),(224,118210452439080),(227,38388006958739093010849847),(228,29017724957491957525372983),(229,100617059360808),(230,76775202215699644704063548),(231,495452588020785193),(232,900788651729625173),(233,127005875298344),(234,127005875363990),(235,1148544911928647815),(236,860287595594170409),(237,4665503919507254170815735641989161),(239,864792845494951977),(242,7932969250889076621465),(247,33852284393682372506288136),(248,2089330851418863430236513182613508),(249,37480832969660160476160058),(250,314469716601659354334378778648),(251,9335137974922853679264),(252,69826370838587),(253,69823399006939383589814312),(254,6789194543930004275240),(255,8560118009300832780328),(256,8560081975006121230376),(257,15090008645184774283296),(258,8560118009300832550952),(259,8560118009300698333224),(261,26911129646),(263,110016861775403971802210345),(264,5172608729067069768397420466184246),(266,65289853400911829846261894),(267,72846488364282292471103628),(268,572025879065714767),(269,9445746381770670342309),(270,21761550277852453192908804),(271,255035295277427112372590534660),(272,563012082606809141),(273,4132570628151046520878),(277,77078319199900433626169534),(280,38388006963242141405863958),(282,30239925592079),(285,574473698252265853157117050920),(286,4686031508153813434415),(287,1044962119425335471),(288,563009883583717429),(289,62266801009150399167463567),(290,628946084029577262529404018834),(291,1139516821416157327),(292,9445881515601102094542),(293,131957436235919),(294,12953510041),(309,172883881487289813921330340642348712984601),(310,106114751782952),(311,132503634845736),(312,9445602264933461328017),(313,2292073236158125441925010654543876),(314,8892267488468502978696),(315,106114751766568),(316,307039355249695642458421141508),(317,132503030833192),(318,140754602934335),(319,4503227291566857084675659364114500),(320,106114751537192),(321,132504104607784),(322,132503030603816),(323,68726725025845),(324,12953329760),(329,279253416218378244),(330,572019281996005446),(331,508946894765039623),(332,4381475898375874837300598340198453),(333,1148550411634647206),(334,2069055869756940962659333069717544),(338,4686036006804967260237),(339,846777896022474804),(341,14905541237437054328885),(348,314470925711986937148620578848),(354,8412616117598292688950),(355,101717106917416),(356,101717107744820),(357,106115288719400),(359,101717107744808),(360,106115287646248),(361,8560320643241886785589),(362,101715093651496),(363,557140121178936505281915658265),(364,140202162569366),(365,864792845495762997),(366,833265996822650921),(367,864792843481686057),(373,27808430148949908912529461),(374,463926292661289037),(375,94294625376784096517971699047349349416032334577451012),(376,9408920467961378431129),(377,8191327264450563022873),(379,8412616117599836217398),(387,38388006963242141405921340),(388,20771459301725099706393151908239384601),(390,139100905914420),(391,563003285842657312),(394,8523364153085175996551),(395,9408979012007419896009),(405,4648867771589467750446),(406,222105711403063),(407,20937876489857849469331680205572841497),(408,4501460462632102674469),(409,119687825394271211932098584),(410,2535603291679657026567956121034756),(411,12953575596),(412,123155503390753),(413,4575224923128834031670),(416,5192925804921125558695575422492857),(417,572025879736737840),(419,2576175541549400078886665953067040),(421,17114325164),(422,140210626096566909996003918473421469712390),(423,1842020078498029585),(425,21104029974474172029588672571012210712),(435,68916594038346598693904425),(436,132506789158952),(437,4685936901221664596009),(438,65289927183388373549121576),(439,12952436760),(440,1085478024068079751),(446,77380144799400225215291432),(451,11602063208965356537582268313438129229308996567086),(454,572025877320769606),(456,9335137992515239993397),(457,55531041890309),(458,8523368657783106977924),(461,4686035998006323879961),(462,8892362086603686486152),(463,2555893128923655251886275522117657),(466,9408852904618971553945),(467,9445746392767196111008),(468,563012082606973001),(480,4501496501875354517541),(482,118211393167513),(485,633902377621630835392587038910),(486,1026867449184034857),(488,9408879927867479810249),(489,76170739035628521839566872),(492,175807132652473303138406907908),(494,77379554494590914934702240),(502,9297717512285738139702),(503,37782621459499023270739972),(506,70125630542932577147363368),(507,77379554359468629978980392),(512,224306412503116),(513,68723839295541),(514,9408924968811555643564),(515,77078319240432829802741943),(519,21104030036377521703014940302641840186),(524,626470506219336878835113705648),(526,8560262140434176327816),(527,9445746394417134674080),(528,4686036000755102965813),(530,138847336004556071919163742092154506379268),(531,8892375605649576943782),(532,77380587521269540593410208),(533,564538440425052069116923682841),(534,288265014660743214),(535,8302007728900002095254),(536,1751930493294796804),(539,69827377635407),(542,252569993189088508187565563908),(546,138542827626549),(547,77078356133924276428005577),(548,247725470450524196),(549,3726571095352498528281),(550,1139534415212847257),(552,69825900978223),(555,38388006967750691788636218),(566,563003284902903825),(574,1139543209829400736),(575,139102583029846),(576,88861619117782906542817286),(577,10773348928148857839620),(579,222109872152631),(581,255041643134230372695291396100),(583,569517707998534892515566739609),(584,9335137992517187469517),(585,123709689569425),(588,106115287547928),(590,37783064352511172675223568),(591,37783101313553312961134638),(592,9298113876332685008950),(593,4686036006804833083445),(597,69827377741871),(599,14351972260597132320786),(601,454914145604149284),(605,1837528577726980174),(606,61026586763311),(609,4169324478868675223593),(613,314474553042879639991171342361),(614,572025876515356719),(616,802222928558244474498472001585),(621,1040449725718405270),(633,1148541614467506329),(635,37783101318059662709833774),(639,9408979020803848462524),(640,508963388110790697),(644,53332421566486),(645,122060220710935),(646,1148550411231789246),(656,30528513243084474560856068),(659,140203907539137),(660,9445746397715535306912),(661,138552692973661),(664,77077581330131986209357958),(665,9445881510652964102334),(666,633902377437118297076432035881),(676,77077913371533560258298049),(677,12913288357382778961998),(678,30831297996714905113403396),(679,1085491218207932468),(680,9445818456958840610969),(681,77380144799410672119767247),(684,9445881516150925041879),(685,463926289104052231),(690,38388006963242143150956605),(693,123709488275639),(704,9335065932714931200006),(705,118211795820640),(706,9445881507353623863456),(707,2576121054958855040454845513539602),(709,77380144799408472895103136),(711,213861857525859),(719,999917878961709188),(720,279805279438555332391464910852),(725,3800475183379724541977),(731,8892402627247341117606),(734,1148545463832207567),(736,563005483121025065),(738,631425893486005651049986580533),(739,69822255308792517060386856),(742,128108608659496),(744,132506789404712),(745,128108608430120),(747,132506789388328),(748,128108474212392),(749,1080992018976014377),(750,1753212),(751,314474553411792001818159595581),(752,1031386441974095889),(753,72846340790326953545629736),(759,508963389251969103),(763,1044962120432017448),(764,72846562326921515114274992),(769,1139534415145738326),(771,14499703845221684592716),(772,46196027622608640038666204618059489286),(774,77078319244940828349309135),(781,20605326094565108893022676701401120793),(787,4649079462213773115438),(789,572024229798363183),(790,62129655373872),(791,1148557009375387855),(793,307038449625372706996845379616),(794,4169401049958079438853),(796,8215282099975579702837564225994828),(797,1026944425064693846),(799,1040437629076815912),(805,1157557610485874752),(809,4169450593401734242312),(812,563003285842878544),(814,309519165776215361479648976954),(815,8191286718313780134033),(816,77380587593335931865243849),(817,2535603291981999306071587867402265),(831,563005485000073252),(833,1876020),(834,1744948),(840,216195324652478471),(842,292678229979794023500957958566930932998184),(843,68727731888181),(851,4685972948162437439538),(859,314463066513378650913555816466),(877,213856219611140),(878,70126220757660545743331415),(879,216055242866692),(880,1787951593732325385),(881,105559626096665),(882,26105823278),(883,9408924968811891433673),(884,222652312633348),(885,3318039),(886,224851335888900),(887,9445746394417134674113),(889,4612235519709502054408),(890,3252489),(891,3318025),(893,69827377356839),(894,3219725),(895,508942495712141344),(896,69825297080375),(897,3219739),(898,3186967),(900,3252503),(902,1148557008704381135),(903,3350807),(904,14646994047942407692292),(905,7969822186296669438016),(906,37783064384031421190545454),(907,3318043),(908,3350811),(912,3318049),(913,3350817),(915,3219749),(916,3252517),(918,3350821),(919,309511306356237132563342426137),(921,3252519),(922,3285287),(924,3350823),(925,26374258734),(926,88859848194340626935234600),(927,26575585326),(928,1085493418036633764),(929,27112456238),(930,27448000558),(934,3285297),(936,3350833),(937,213861052039244),(938,216060075294796),(939,220458121805900),(941,88859811125191751070040070),(943,38387969853559771127824439),(945,3350845),(946,3763397029505037295622),(948,140200014716980),(949,68725651234869),(950,38387896282753508818878480),(951,414377900197355526),(953,1148557009375387838),(954,3252549),(955,572019282331312175),(956,3318085),(958,3187015),(960,3252551),(961,3318087),(963,222657145061452),(964,14942268070955837972498),(965,217709342736460),(966,14647120165776485146642),(967,14757800630218742456338),(968,218259904036963),(971,360328107062009881),(972,3318097),(973,224307217989731),(974,216060880781411),(975,40135865606151),(976,37782510959200007860224032),(977,123705863905344),(978,572019282331172911),(980,1044962114592628775),(981,3318109),(983,631421964071236519981839810710),(986,77077876473534114549727382),(987,3318111),(988,238718269719232517),(990,30240126869509),(991,72846303851798961427906600),(992,9445746396616225120416),(993,59380406329385),(994,77077913299455623174258752),(996,8892371098750474723463),(1000,959377234770149510),(1002,347129889809557424583486112519817592750133),(1003,138542827675701),(1004,8301994206005082398760),(1006,270245117787422724),(1007,270245117787709446),(1008,8892362091551219982469),(1009,46733271146501),(1010,30226281761146573642842116),(1011,117108257235078),(1012,97926681156481205154676740),(1014,70125113957525222973448232),(1023,72846340961486832418758792),(1027,37783064370525570580537397),(1028,1134960438116098101),(1040,463926289573814279),(1041,968374536339922984),(1053,2619698896935045103655),(1054,37782068160772248737103918),(1055,8560320643241081315381),(1056,9445872500154771898583),(1057,34156139364755090398724144),(1058,1787959292192882713),(1059,572019281391788079),(1060,105007051874326),(1062,31133566480225695843794948),(1063,4612104899927212507182),(1064,9445746393866841956377),(1065,633901470742776165685137473600),(1066,572019281593229374),(1067,309518863434079977985123090457),(1068,55531981676597),(1069,30226281761150422068125702),(1070,4612172460519162650677),(1071,4612140935321771057205),(1072,477900472245833618766617624668),(1073,567488741649129511),(1096,38085775467784646653558837),(1129,463922444504809545),(1130,463924093772251215),(1131,69827377741886),(1132,38083524784862569146236950),(1133,563012081533165641),(1134,69825297276990),(1135,4026982453),(1136,572024230267854903),(1137,1148544913673740489),(1138,463922444504735766),(1139,69825297104947),(1140,4685936895723972141081),(1141,47832447057945),(1142,572024230469492798),(1143,2555799030972009993923365389410326),(1144,69822255308819459793289256),(1145,314467903397433403022699077654),(1146,34088551882774),(1148,14315177831297999765520),(1149,69827377725500),(1150,10268893316),(1151,508967238280945737),(1152,1134995625105686592),(1153,8302007711854148894856),(1154,38387158345440414719606809),(1155,7969862735735947444360),(1156,3800322043399268081672),(1157,534850852614852259537140318248),(1158,3542202753600629358668),(1159,441397847553171506),(1161,140202229817494),(1162,977365238222078024),(1163,1148519072331514006),(1164,2089320948200522316165638569402393),(1165,37480869755060266966884357),(1166,4169401049959085973511),(1167,10847144930335655264275),(1168,833201119059836952),(1169,1040457422434017446),(1171,1040450275608436889),(1172,69827377872990),(1173,3691421732),(1174,15101255833),(1175,213859374194743),(1176,120960977658043),(1177,572024230469156911),(1179,7969961819877632319636),(1180,69827377872958),(1181,31133160660864922755940356),(1182,9408879931166014496918),(1183,3172948079714691497988),(1184,1824008432324231172),(1185,106115288473640),(1186,101715093749800),(1187,443777057683087131073410541561476171431961),(1188,15053115174631689027616),(1189,38388006891177951707627582),(1190,314474553079750609041344905274),(1191,31131979925116369596727300),(1192,572013784303525958),(1193,37936372719621),(1194,405366852517576750),(1195,968384434159108228),(1196,101167351906367),(1199,3689610048811749908484),(1200,1148544911525994536),(1201,1148541612990840974),(1202,1040449723704746024),(1204,101715093667880),(1205,4381498184319708211448209474748469),(1206,571992890495336480),(1208,1013432525932642388),(1209,463926289372356613),(1210,1819489987679658030),(1211,7822144650911939199040),(1212,4706091021030469692809835504304168),(1214,1153060607593250925),(1215,123709488152729),(1216,4169324483266855952406),(1217,100616858026134),(1218,140754602877100),(1219,46732801024005),(1220,572019281996005438),(1222,558481542394388526),(1223,563009882509713444),(1224,100615582834820),(1225,7969898747490334834833),(1226,65289410719603500095029393),(1227,571992890495352870),(1228,436889300727111688),(1229,50583239622709),(1230,68009936535594184767217704),(1231,33854018585810625662386222),(1232,32989040255012),(1233,261234068362936324),(1234,563003834994483255),(1235,38387564173822132165812249),(1236,34088551882790),(1237,486444291267928137),(1238,454892702644117542),(1240,69827377856604),(1241,571992890495377446),(1242,454910296507981865),(1243,8412616123095850721344),(1244,9445602264932790042685),(1245,8855464076159572877366),(1246,508960090381426720),(1247,633898146676441616215547707565),(1248,562985691106377760),(1249,4685909891719534927897),(1250,83015275585544),(1251,508960090515308561),(1252,454914145604223049),(1253,8255144021),(1254,218254266122244),(1255,50583239565348),(1256,328801260268757017),(1258,68725651284021),(1260,10133700633),(1261,8412616117598292582454),(1262,68727664648261),(1264,689131016531509288),(1265,4169401049959085973529),(1267,8254881845),(1268,31133234438835117985439769),(1270,37783433377460240830177313),(1271,633893310382813228819611688985),(1273,216062423900206),(1274,563000536661000252),(1275,454910296977907782),(1276,55617339782623201728381015),(1277,46733808017444),(1278,70126146975193350708174888),(1279,549493036313665555),(1280,77078319199900433626169407),(1281,328793011515498503),(1282,38387896282777701094899777),(1283,30240126844950),(1284,47832446869511),(1285,572025879736918108),(1286,140203706269879),(1287,3726571094801937383449),(1288,140203706269883),(1289,8523260544995784310824),(1290,4649007398023202455628),(1291,436889300593090577),(1292,436884902009708561),(1293,8302025743298780012704),(1294,4021795574920730066990),(1295,9445818464106941358256),(1296,328789163828887577),(1297,252566972018359216770139103300),(1298,8523395679382079217814),(1299,40133852315653),(1300,508946894765105169),(1301,9408839333338694475817),(1302,572024230469492830),(1303,1040455223477985487),(1304,572019281995890735),(1305,972895730301067411),(1306,1153061707440644286),(1307,1148541614467588279),(1308,17114603713),(1310,60480052568102),(1311,53329065615377),(1313,2576175538527306917812122180821065),(1314,1144046262788087982),(1315,4685972950911753486394),(1316,1139534414206214216),(1317,139103255052384),(1318,67627347927110),(1319,534848433287459985336807456808),(1320,1148557008301646014),(1321,314470019238942623764589297710),(1322,9445872497398072647721),(1323,9445746394417134698656),(1324,9445818456958974992544),(1325,563017031214735420),(1326,71939609023160595293478920),(1327,534855083523314625403381751911),(1328,7969822190145161576581),(1329,972894627433259077),(1331,508946894631018513),(1332,77380144655277889710121120),(1333,1153027620096901265),(1334,463926292795432998),(1335,56630687752199),(1336,121504558719036),(1337,109408319979558),(1340,1013431976379195542),(1341,569519521424225362099119063190),(1342,4685936917166730846263),(1343,463918595878494230),(1344,123153624596567),(1345,572025879736934494),(1346,76473450434700800018800841),(1347,9408979020804318355649),(1348,572025879065534511),(1349,38385424153325907137044505),(1350,959350843269783592),(1351,9445818439364641030196),(1352,495452589698654246),(1353,65289853400915678338400296),(1355,572019281391910959),(1356,1148541614534877334),(1357,55617339886213690410459230),(1358,7969822202790015082632),(1359,572019282331623472),(1360,140202632265839),(1361,15053106167432971141196),(1363,56631627399206),(1364,1148524020133732502),(1365,3394583758416938008601),(1366,72846304040972138493558920),(1367,110511187443849),(1368,314474553042870630043339046988),(1369,4686036001306335322167),(1370,72846303856306410151280680),(1371,72846304040972138493051015),(1373,2535581007851886648687804327264297),(1374,140200082071705),(1375,14905541230838709493818),(1377,9298185943824139460677),(1378,4612127419023585878035),(1379,968358592548855860),(1380,232759931426677612220204130308),(1381,1148557008704118973),(1382,1139534415010627648),(1385,454896551270432809),(1386,10805780576),(1387,4612194980714644938793),(1388,4169401060404647960601),(1389,19345100784849024108929031),(1390,3136320334185749331972),(1391,508960089106317320),(1392,508960089911697440),(1394,118210788769887),(1395,46733808074805),(1396,68725651243061),(1397,3800290510505160884228),(1398,558479892791328814),(1399,4612194980714175127593),(1400,572024229395554336),(1401,69825498669118),(1402,1837530776884428881),(1403,85233956170207278378991634),(1404,155037179535383),(1405,563003285440167968),(1406,123315119582654135588864081),(1407,34088551882759),(1408,508967237811183693),(1409,141303418986622),(1410,56631425687559),(1412,495452590638030889),(1413,3173083187703512612868),(1414,567488191557713966),(1415,972895723387936791),(1416,508942496047636512),(1417,118210050556051),(1418,4575283477620974010444),(1419,50583239761993),(1421,567488741649104942),(1422,3394583760066339667993),(1423,34088551653395),(1424,118210453504183),(1425,116556621946973),(1427,10805780496),(1428,37936842579973),(1429,53332421550148),(1430,572010485097603104),(1432,140754602877118),(1433,106115690905654),(1435,3136297815087563980804),(1436,38386936975519726260879436),(1437,14429642884),(1438,140204712845505),(1441,7969682573058819367045),(1442,311998673001197845845612339246),(1443,1148536116775346377),(1444,4169419068205819101221),(1445,4575080794194916556822),(1446,69822679752751),(1448,122060287959063),(1449,896271856888782856),(1450,35736879570961),(1451,3726625152843020312601),(1452,19647295310230786880356356),(1453,1148550409084174481),(1454,4685878361574743744575),(1455,311995046039276073617719771182),(1456,84122639843380),(1457,436889300592959505),(1458,170161456479554950114239618793991834165303),(1459,567488741649129518),(1461,117661972742198),(1462,1787959290313760772),(1463,1004420927289540672),(1464,40134926139417),(1465,118210855485512),(1468,572025879736918076),(1469,563012082607071317),(1470,5111761499046045117776241871945888),(1471,4612194980717128228900),(1472,38388006873149258003284014),(1473,1026889442101305429),(1475,69827176046639),(1476,9408839382819603841104),(1477,69825296998447),(1478,27203708975713964955967520),(1479,633898146602546530435076145214),(1480,4132561619851944771660),(1481,1040457421293019176),(1482,33853243727977340482420752),(1483,140754602934455),(1485,55529028624425),(1486,69825297129531),(1487,4575296993367658446924),(1489,37782953708079925550268453),(1490,270245117787529220),(1491,1157494381789184064),(1492,279807697290302658488111005712),(1493,4132358934776217190416),(1494,1040453574210543817),(1495,981902929958609095),(1496,117661972824128),(1497,999917329072070806),(1499,1148557009375576286),(1501,572025876515348512),(1502,22542136057861),(1503,1148557009375445182),(1504,1004420926618452022),(1505,436896997912944648),(1506,14647178713120658104329),(1507,1148550411030372535),(1508,549710667369639997507639894057),(1509,38388006922709196681609274),(1510,65289927187891973176582196),(1511,9408974517205159870566),(1512,572024230469304367),(1513,59380540940324),(1514,328789163828887559),(1515,77078356138419077612617814),(1516,3726656680789526233092),(1517,1040455223679312073),(1518,4612194985664661921840),(1519,161085299392611),(1520,68726255427661),(1521,68725651284027),(1522,463924644199129120),(1523,1837521980522930254),(1524,572024229395554366),(1526,140754602877111),(1528,1071984270166909129),(1530,77077286110168113306861622),(1531,1135029716073300092),(1532,1153061708514517207),(1533,4132570628149905670190),(1534,77077913376038258994585776),(1535,247613700224278270978386182150),(1536,8892235973168259457064),(1537,999917329071923353),(1539,787368252881775604444546121774),(1540,9408924972110560370878),(1541,118210252169382),(1542,490947890895298597),(1543,1148550411634532553),(1544,56631627014151),(1545,563003286044188704),(1546,309514329667076999896604573728),(1547,980486899010236394828512960580),(1548,1148550411634417830),(1549,1819489987478298665),(1550,571992889958408224),(1551,9335137996365679403184),(1552,1139543211641413805),(1553,1040453574143320214),(1554,1040450275608289415),(1555,972895730502393991),(1556,38386863166017186210258990),(1557,50583642480708),(1558,77077507516135194125517000),(1559,10773348953438497865732),(1560,9445818439365111021713),(1561,463926292258414633),(1562,77380661380308376600780976),(1563,9408924972109419585729),(1564,1040453574143418569),(1565,140200014716968),(1567,572025879736991852),(1568,116558232870965),(1569,495452588557656105),(1570,1824027674583752780),(1571,1783495277937418316),(1572,1004420927826411592),(1573,56628540219439),(1574,14967038156),(1575,140202162454711),(1576,563012082606932016),(1577,436900845800923153),(1578,67103315764159089451073609),(1579,122060219670551),(1581,4612194980717128228932),(1582,486444291670548557),(1583,68726725288027),(1584,1148544913002537113),(1586,968384431072116881),(1589,436892599463739424),(1590,463926291318824992),(1591,463924644064911433),(1592,563005485335814217),(1593,98531513046213137300832328),(1594,4132561611055247695909),(1595,13466573575556983988228),(1596,3726625152293264719880),(1597,463906499438460975),(1598,463924641380319239),(1599,255033179546539802132117340164),(1600,56631426162767),(1601,2555860939762476901350322098241609),(1602,1148538315999994054),(1603,55531511914501),(1604,631416522428858306711823810598),(1605,563017030878896181),(1606,4132561619851005083694),(1607,222855504012178968679329153063),(1610,123708011053128),(1612,2072676),(1614,4575283477620034322478),(1615,3689691127350883926025),(1616,9335137974922451017888),(1617,55531511914569),(1619,69521536635570077278847113),(1620,999917878961954969),(1621,4685864843627626668057),(1622,508960090515644448),(1623,508960090381090833),(1625,508963389319012425),(1626,65289410679057909309169796),(1627,139103254118496),(1628,40134322102289),(1629,122606351818844),(1631,40136536694801),(1632,30225949719762040749342724),(1633,1015860),(1634,455617247499303311754627047497),(1635,4686035998007666155573),(1636,38387564160312983222321207),(1637,1842020078028251140),(1638,9335065929424181928096),(1640,508946894630887441),(1641,77380144848955216427032752),(1643,563003285842878496),(1644,29140413915141),(1645,77380144799411771564171424),(1646,6376087637),(1647,391858252256043033),(1649,53330676228118),(1651,7084117213045512896536),(1654,1153061708514517214),(1655,441397847553171511),(1656,140202162692249),(1658,8892344059559316553780),(1663,1153061708313141438),(1664,553978492522766369),(1666,4685909879623900274705),(1667,4686035998007800373303),(1668,9445881507353825247377),(1669,122060287959175),(1670,68723839262773),(1671,436889297707253777),(1672,508960090515251217),(1675,572025879736934462),(1679,18777434771314564161862141452050800658),(1680,8781695141207319584934),(1682,571992890495352854),(1683,571992890495377430),(1685,508967236401635369),(1686,562985691240636452),(1690,100616455241791),(1691,120411020517526),(1692,72846340934460285912645768),(1694,65289410679070554162667655),(1696,77380587498685013277876277),(1699,37782510954685962402512928),(1700,4362559541),(1701,3557064723),(1702,454896551270400006),(1703,56629546967087),(1705,9408663718793965224006),(1706,4612122903329531928601),(1707,572025877454987272),(1708,1144046262788145329),(1709,139101643374664),(1710,4685878361574743728183),(1711,88859848212345678522023942),(1712,34155954870293305093595161),(1713,140202833797313),(1714,563003285440069692),(1715,901253294632539205489865859109),(1717,855785096552431769),(1718,2072660),(1719,2072663),(1721,125351573757993),(1722,2072628),(1723,14905541230836763238432),(1724,105007051874342),(1728,1148550411634352311),(1729,1148550411634614491),(1730,633902376145341804362129260566),(1732,1044962121572868231),(1733,572025879535558743),(1734,727939572700690847966047551493),(1736,1736791),(1737,1153060607592603709),(1738,1744996),(1739,18777313057047181392524342728432074756),(1741,572013783632502857),(1742,12839492372788973043793),(1744,114905475432480),(1745,122609573044256),(1746,436884902009765913),(1748,1040449724912705683),(1749,572013781216280623),(1750,117101545537577),(1751,1148557009375518910),(1752,463926291520200745),(1753,8191286718314249896081),(1755,55528894382085),(1757,1148557009174143191),(1758,463901001746030614),(1759,33853944789822183767080976),(1760,463918595274121235),(1761,302088200883787143912926838834),(1762,33539064520742),(1763,70125999545371894375547016),(1764,106115221610662),(1765,495452590436966473),(1766,495452590638293065),(1767,47832447000584),(1768,1787959290313637892),(1769,139103322218702),(1771,6644531285),(1772,3726683684792017559557),(1773,51682885181459),(1775,3763527634444456624153),(1776,119860794851527),(1777,4649011904371877331020),(1779,508962288800735305),(1780,436884902144081945),(1781,563017029335531597),(1785,1747451634491105284),(1786,309519165997400627436425879556),(1788,69825095983126),(1789,140202699505868),(1791,855784544783220788),(1792,51682885427219),(1793,572025879736991845),(1795,4612194978517903646793),(1798,571987392802971689),(1799,53332421533776),(1800,62127776063527),(1802,307043285955912527111399260236),(1803,14757823148216879308818),(1804,84023517582450822507331602),(1806,122060287959187),(1807,123709555400851),(1808,55529364168745),(1809,69826371084375),(1811,4685900884520682864686),(1812,4027015221),(1813,1148557008301703351),(1814,53332622811168),(1815,279803466603453438483109584944),(1816,30829305680793252013326340),(1817,454896551404675113),(1818,117662039179350),(1819,1071983720276877513),(1820,463924642588205063),(1822,1148519072331514009),(1825,21762140573662811898560516),(1827,2140065532221638107142),(1829,508967237542551600),(1830,60480052158502),(1831,495452587550908438),(1832,572013781216305199),(1833,55528894382121),(1835,4021822604766240997454),(1837,314474552341826793549437788213),(1838,572024230469533775),(1839,55531042127945),(1840,454916893846347846),(1841,1783478785128718412),(1843,463922444504735795),(1846,391847256133115929),(1847,68725986992210),(1848,572025878663061566),(1849,963883583378350217),(1851,454892702644117512),(1852,391853303446970393),(1853,436889300727177233),(1855,68725852823612),(1856,463904850171043881),(1857,463901001410486280),(1859,508960090381033489),(1860,29017540449518823783596048),(1861,68723436609589),(1862,1153061707440677054),(1863,3800421132487614603289),(1864,549493036447866899),(1865,14647264289761727758386),(1872,8781695141207252517064),(1873,83567782993952),(1876,968378385838825638),(1877,1842007985816510510),(1878,240188478282967622498522669102),(1880,3800484189480675614761),(1881,25993934493259411985842180),(1882,1139543209829146678),(1883,436884902143983641),(1886,68726725238869),(1889,328789163828871193),(1890,38085295852459622134235194),(1891,1035941177416278183),(1893,563003285440045109),(1894,4612194981816908029993),(1895,69827377856572),(1896,4685981958111276490793),(1897,15053106176229332672544),(1899,34156176249234388490338350),(1903,563005485268770889),(1904,68723436593188),(1905,572024229798355023),(1906,454910296508039221),(1908,68725584339012),(1909,563005484866117705),(1910,3173168776439746789401),(1911,131949717749860),(1913,454917444138770437),(1915,2271810629665761323893946283327497),(1916,69826370871355),(1917,1842020079102066713),(1918,436889300391763993),(1919,110621398517234025747955790),(1920,8389091381),(1921,40134926082070),(1923,360328106927792153),(1925,283753167957860360),(1926,2140070033072419127300),(1927,490945691066671136),(1928,508942496182009897),(1929,110621398472192531379150926),(1930,68726725271643),(1931,9445818456958974894273),(1932,68726724976693),(1933,572019281995980887),(1936,69825297080373),(1937,1787976884513071108),(1938,4575224926977527496773),(1939,436895898267099168),(1941,4169459600602197123105),(1942,4575301489820795904048),(1943,563017031214809165),(1944,2028481149447986733830678185058374),(1946,125358688600164),(1947,3763397025106588131334),(1948,222109872169023),(1949,572019281995808830),(1950,3800421132488487018521),(1951,508946893221715985),(1955,67627347927078),(1957,558481542260146222),(1958,1157564208629153856),(1960,109412614987874),(1961,56631426015279),(1963,77078319199900433156407486),(1964,2398355985748178935849),(1965,65289853400915678338400390),(1966,105014568083509),(1967,463922444504342535),(1968,508966136890007593),(1969,47831507476487),(1972,4575080789796601577508),(1973,62128782958640),(1978,562985691710398512),(1980,52232909922372),(1981,132506252427473),(1985,1148550411634614455),(1987,1148557008100139191),(1988,65289115526649130328965268),(1989,68725584339004),(1990,69827377619015),(1991,572025877991931983),(1992,999917328063995912),(1993,140202632208495),(1995,572017632728301606),(1996,1567320846489067599),(1997,508958989997170729),(1998,79171347292193),(1999,4612194980717128228937),(2001,88255274414896243317981188),(2002,563017030140862524),(2003,3173213809135472132100),(2004,123616428434603792144596998),(2005,1013431976379195590),(2006,123314603001751481291939888),(2008,77380661294669605875671081),(2009,9482765964655509372982),(2012,1085494519158989007),(2014,51133398310982),(2016,1639371844329701445),(2017,56630687965263),(2021,4575224925327924543566),(2022,67103315448891718815129608),(2023,454914145603985449),(2025,1753173),(2026,17593863954439),(2029,2072790),(2034,101167352086678),(2036,6174711827),(2037,1842040421610922042),(2039,307038449625377209496021475386),(2042,69826370822199),(2043,1783487578738401321),(2044,68726725288021),(2046,1639378441399468125),(2047,563000536124137532),(2049,1783494178157273166),(2050,69825297096763),(2051,1148541614467752086),(2052,1085491219684466881),(2054,30226281806193013062418436),(2056,68726725247027),(2057,309503447969474753250602401796),(2058,140202162446502),(2059,21442154643463),(2060,77380587354569826074599492),(2062,563012082606710825),(2063,4685981958111545188425),(2064,563009333156831302),(2067,67625804152854),(2068,563003284903239712),(2069,4612194960923569856553),(2072,567488191557713959),(2073,831929559901807477600748306448),(2074,4648867770489754763286),(2075,11953940565911451246596),(2076,2535603291679989225608713347948622),(2077,563003285440143392),(2079,98834371735454046510235724),(2080,122060287959172),(2081,29319882602904070756810756),(2082,633893310382759229058416877628),(2083,9445818456958974992577),(2084,1085491219684565185),(2085,13429734148748914425941),(2086,571991791386419252),(2087,122060220711095),(2088,1787969185918369801),(2091,1148550411634589889),(2095,4686022487208381456452),(2096,98531217821736868141146180),(2097,572010485164662857),(2098,1040450275608043655),(2099,38388006895683750760710169),(2100,968375087236694163),(2103,38388006882170751916015677),(2104,14905541220391402725408),(2106,87045352525140980528250889),(2109,247727118711201797),(2111,122060287959223),(2113,309514329593267505603159638048),(2114,139652204838999),(2115,139652339761278),(2118,1753300),(2119,68725986992188),(2120,4132561619850535321646),(2121,4686036000755103023157),(2122,8302021240249244057753),(2124,72846340893926240267346056),(2127,307043285955912521613572522030),(2128,139103657705574),(2129,3542202751401538994252),(2130,1745020),(2132,97926681115942210632744964),(2133,572025878663061551),(2134,140754603065559),(2135,4612122914325856264217),(2136,37783433273877998887977006),(2137,4169450601101000327247),(2138,563005483926495240),(2140,123315045791168742759710796),(2141,1148536116775297207),(2144,563017030140936269),(2145,8191322699277344890918),(2148,571990141984759834),(2149,436899747228942415),(2151,360328106927661061),(2154,495452590437032015),(2156,255033179546539802132117381124),(2159,38387453335714109019439118),(2161,4132561619850736738308),(2162,4132561604457372360708),(2163,106115288719412),(2164,1143997876691714056),(2167,314474553042834597397223874601),(2168,118210453495860),(2169,31132385766994042585145362),(2170,37782916765043935490252846),(2171,79171347095577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2703233 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4052039c9651009 0x10c003831183a6 0x41c54c40439fa6 0x10c402837789ce) (w 0x108e68688cc8757 0x1534073838904fd 0x35240c0891b11ea 0x209441488df1a1a)) (q (w 0xeac41a85550b4a 0x42344138043000e 0xeae08c893c84ff 0x10c13f80070aaa) (w 0x170c0eb85308087 0x75e00381d30b9a 0x75c45582210bb9 0x9fc0218bb1115e))) (q (q (w 0x1074204404380d6 0x2342748c8507a2 0x20140ebc3c90ba6 0x2f04285812084ff) (w 0xf461e4886d02da 0x1ee027808b00f5 0xd64219c8450e7d 0x5cc0d789a9063e)) (q (w 0x237c495818d00f6 0x9fc2e98d4907a2 0x17dc0eb86a505b6 0x221a03dc3c90ba6) (w 0x9fe2e982d30cf6 0x5cc26e80851675 0xc12169c3c90ba6 0x8a43ae86510482)))) (q (q (q (w 0x37145b38b6d097a 0xb4c0d789a9140e 0x2dbc13f88811b6e 0xa2c46f892b031a) (w 0x221435282db10ca 0x21fc2fb81d7101a 0x10c2e983c900f6 0x423203dcfd3000e)) (q (w 0x1c021807b11c6 0x1ee765882e8087 0x42b2120c67b106e 0x18a441b827f8d7e) (w 0x12844fa42d3800e 0x1cc349886d13b6 0x90416983011a1a 0x1ad2039c0070086))) (q (q (w 0x1a9443a86bf1782 0x22ec5fb82f28483 0x1ec31486a504fe 0x10c039811d09f2) (w 0x2dbc35e4073800e 0x284c14582b10632 0x18a4352829b035e 0x2fe2169c0070086)) (q (w 0xbce32286a5174e 0x21fc16988811dbe 0x1c021807310f2 0x2fdc0738c2280e7) (w 0x1a94120827f140e 0x1cc2db81d3035e 0x90600380430c52 0xc0446f8ecb10d9))))) (q (q (q (q (w 0x18a42db81d30482 0x906003804300e6 0x21fc509880705e5 0x1cc1ed85b70482) (w 0x1c02186290c8a 0x19a42448ea080e7 0x14dc62987f7050a 0x22a444686bf0d6a)) (q (w 0x1744314806b106e 0x9bc55a4241800e 0xaf407f834900ea 0x9fe0e982cf0582) (w 0x10c4178ecb0481 0x74c60c424180e6 0x17141e38dfa857b 0x1ad433082bd10d6))) (q (q (w 0x18a403588370d7e 0x90403d80070ba2 0x1cc5d880730086 0x1ee362855880e7) (w 0x1c02180731fa6 0xb2c0e98ea88087 0x10c0038825067e 0x18d423785a080e7)) (q (w 0x10c59e88368483 0x50417c908e857b 0x15f40b38e070a6e 0x9020a0c51908de) (w 0xb4e4d48aff1fd2 0xb4c18c84990281 0x16947cf86350a9a 0x20d428c8043000e)))) (q (q (q (w 0x20bc41482bd00e6 0x19ec2fb887480e7 0x174c1e489610422 0x506003804300e6) (w 0x2d2a15ec67b106d 0xa2c46f8bf70a16 0xd543528141167a 0x1c03980430792)) (q (w 0x10c4b088248283 0x2ca421e42d3800e 0xad407382d88693 0xa2c1e48923035e) (w 0x12e42f3834885b3 0xd2614585191ff2 0x1a4c16982d907a6 0x75c41a85a50282))) (q (q (w 0x4234417800700e6 0x22bc1a4881280e7 0x5342de84088283 0x415a169c6290d8e) (w 0x20dc28c85770a6e 0x20bc5fe8a8708b2 0x1c03982830ba2 0x374c4be40738086)) (q (w 0x21d417b870d1596 0x120462a42d98d92 0x2b7436f845d0e62 0x12dc6db84a71bce) (w 0x225c1458ac31186 0xbdc2c8861a85ef 0x207446688970f3e 0x1cc6b1908c85ef)))))) (q (q (q (q (q (w 0x1ce66180438086 0xd2641281d30b7d 0x1e603c8085001d 0x18b20e8c1d11061) (w 0x1c943a986e504b2 0x179c00c8ebd032e 0x205c5f08b7f18b6 0x2c720cbc51917c6)) (q (w 0x65c0b690af08be 0x7440eb88350a32 0x65e02180070d06 0x75e18187290eb9) (w 0x22143418b7b1101 0x20bc0398043032e 0xa9c17c87a0832f 0x135c7ce812f0af2))) (q (q (w 0x84c0ce810b010e 0x41c2b48a110206 0x18a428c85d105aa 0x203c65188168207) (w 0x280475b412f8a32 0x3af42f28665049e 0x116429b8435142a 0x5b485785792076)) (q (w 0x14642e886290d4a 0x1a0c081812e87a3 0x35d425f83d1181e 0x65c02188271986) (w 0x40e7e9882f000e 0x20d403986831705 0x287c169412f8086 0xa0c36386290ba2)))) (q (q (q (w 0x65c097882e832f 0x40e7e980070206 0x20d2021c0430d05 0x238c41488310752) (w 0x1cc00381030086 0x1ec8464043a11a 0x20ac08180070086 0x9647808744800f)) (q (w 0xc040b68da51da6 0x1ce1da82968087 0x40e399891f1399 0x4be8148e631959) (w 0x1cac0cc833318a1 0x3804374892b1e02 0xf465a283ee852f 0x3c8c1e9c8f51302))) (q (q (w 0x14c402482c088a7 0x1260e985cd0b86 0x1b14314855d0d69 0x12160dd8bd48903) (w 0x184c7558be70edd 0x392c23784850a02 0x2834438448984be 0x1af418c8f110912)) (q (w 0x15a412f8e4b0c1e 0x1c41788351052 0x2094274816e8913 0x313c412416f8912) (w 0x1c0b7848985be 0x5be035882d06aa 0x126664e83fb0c4d 0x1f1c2888ffd1085))))) (q (q (q (q (w 0x63c1ec892f1fd2 0x3a040158a2b0636 0x1a4c14581b91736 0x1bfc39f43d984be) (w 0x5b40908bbd16da 0xf6441944cf9a92 0x4234003816f0ad2 0x3a021ecc82f106a)) (q (w 0xf6440444f584fa 0x142e68688ba8a03 0x5be0b783d90a02 0x209a1ecc3b71239) (w 0x14c60b78501967a 0x20b22accb3d1105 0x2192298c06b0a62 0x381c6244563880e))) (q (q (w 0x347a2d0c53717ee 0x3fa42f58673094a 0x3fe47808e6f139e 0x1ed2250c4a110ea) (w 0x32bc04a45b78232 0x20dc28c85b702ce 0x1c298816f0942 0x5be419806b105a)) (q (w 0x16848618e6f106d 0x244a250c1b90d4a 0x36f407384a109d2 0x16f627c84d68943) (w 0x40322d0c6a50b42 0x207466c80e901da 0x36f48618e6f0516 0xf6c2b481b91736)))) (q (q (q (w 0x36f407384a10b42 0x20cc0b780070a62 0x39bc0c7848a8943 0x122e03581b91256) (w 0x3b425c85eb1981 0x122c7fc812519b2 0x14647668dbd1fd2 0xa2c2508837115a)) (q (w 0x14c4003806b02de 0x38aa092c82f106a 0x49441288370aaa 0xc04448902a82df) (w 0x1c0b788270d4a 0x1eba0b7c1251ac6 0xc6407384d70afe 0x5bc7408dbd09ea))) (q (q (w 0x49600381250aaa 0x20d20b7cb511b79 0x4968468833024a 0x1af43078e4b105d) (w 0x122e12f8f110632 0x1c12f8f931c95 0x209c4148825105e 0x43451288251f0e)) (q (w 0x12862b48125104a 0x12845fb810d1279 0x128641281250d4a 0x1a4c203810d1551) (w 0x3d82250c8250942 0x392c17d84c30932 0x1a9406a848b08de 0x97c25081250b4a))))))) (q (q (q (q (q (q (w 0x4945128829000e 0x78c49540d5820e 0x35606a882e8917 0x40ac24cc6d904f9) (w 0x1c1aa80d50d26 0x19ec1e640d58ad2 0x20a22bfc0070a63 0x20dc092857f18c2)) (q (w 0x16863458fa48aff 0x95434845c385fe 0x26a45038b1b127e 0x14647f485c31e1a) (w 0x47425f86a50afe 0x1c25087bd01aa 0x27343b5873e81ab 0x35441744a19fd2))) (q (q (w 0x3541aa848881ab 0xb7c6274489800e 0x20dc59e88650aff 0x122606a80070912) (w 0x171634983550fa9 0x402309d07f1049 0x158c5fa82110b96 0x35424486930b8a)) (q (w 0x2fd41e4904f024a 0x20bc06a81250ad2 0x1c26788048203 0x20dc280810101aa) (w 0x1a4c1aa849881ab 0x87408f8aaa8423 0x117c23584750062 0x9542618e4b03da)))) (q (q (q (w 0x281c1088b1b097a 0x3fa478685691352 0x1a9406a85190b86 0x35600381010f7a) (w 0x288478180e91e19 0x288407490128203 0x35441742119e06 0x238c43340d5906a)) (q (w 0x122649680d4843b 0x97c7888d930ca1 0x28dc03e82d88933 0xc5c33d849906ce) (w 0x29446e9860f0632 0x494360870d1b76 0x21d216cc00701aa 0x155409282d90756))) (q (q (w 0x40c4510431781aa 0x1a94405821d1c52 0xc0416f902b189e 0x876003835504be) (w 0x209a1d5cd6310c9 0xc5c10e83ab146e 0x87624480d5024a 0x352408088e3112d)) (q (w 0x33646b1888704be 0x35409282d9103a 0x1c10e84890516 0x3fda092c21d1a1a) (w 0x846781821116da 0x3540928d63104d 0x356035882d106a 0xc6455041259986))))) (q (q (q (q (w 0x8760dc82b71c9e 0x2caa15bc62d08ed 0x117c58a85f518ee 0xb6632a8e4b0ca2) (w 0x285218bcbf70d75 0x15f421a83ab99ba 0x12fc352903b0af2 0x37d424f44778a32)) (q (w 0xac74186150026 0x2094419825f039e 0x3413e851917c6 0x1a4c1aa86d908ee) (w 0x15a400380d5024a 0x6e48618e6e8057 0x1a4c441856308ef 0x122406a808e8913))) (q (q (w 0xae00381250056 0x1c01584771065 0x2aea015c569024a 0x14647fc84b90c9a) (w 0x34412408f88de 0x10fc2f583aa8913 0x14646958f610aee 0x39bc252808e8757)) (q (w 0x12fc35283ab08be 0x3e7c3418880811f 0x1040838a2510f2 0x49400380d5011e) (w 0x12fc01688050056 0xae2b480d5000e 0xcb424f86991281 0x1bfc588836305fa)))) (q (q (q (w 0x23e5de809304be 0x276a015c02b105d 0x24e4338a670bc2 0x135c07385550439) (w 0xddc01541258aaa 0xeae2db882486ef 0x20a451081af2029 0x43c4413449984be)) (q (w 0x1c40288250932 0xeac47180d506ee 0x1a474143ab8056 0x209c12f88331052) (w 0x39c7274499900a 0xc6435d860f0f5e 0x1b2441985550a6a 0xac1d583770932))) (q (q (w 0x4944194499800e 0xeac24c849f89ca 0x1ea21d5c0070056 0x28843cb86550bb6) (w 0x98613084730bc2 0x35d441b83a9007d 0xeac471882901aa 0x2dc441440d58056)) (q (w 0xddc06a880502ce 0xddc40243ab800e 0x13942aa861286ef 0x135224cc02b0756) (w 0x2322267c3c913b2 0x59c2238883011e 0xeac272812501aa 0x1264003802b06ee)))))) (q (q (q (q (q (w 0x59c2aa8377099e 0xac1d584e501aa 0x20d401580d50306 0x23e5a8821c8057) (w 0xe245ab8c790611 0x213c4f440d580d2 0x37c158843b0522 0x9445b8835b039e)) (q (w 0x2d0a06fc1b91442 0xac7e94125820e 0xfa421d8d2a8057 0x20aa10ec06908ba) (w 0x298401e402b8056 0x384432c8c8e807b 0x2b1436d430988de 0xe643b886e50b1e))) (q (q (w 0x28840f58255031e 0xecc0348309141e 0x194c5af4309876a 0xecc18485eb1e32) (w 0x1a44f18f071786 0x145c1cb430988de 0x3fa414784b71ca6 0x27ea1bbc003094e)) (q (w 0x12da1d5c18f12a6 0x2f5c41b443b872e 0x20b43b98836888f 0x133e35f8bec8933) (w 0xc6424cc4990055 0x1f14432450180d6 0x14022b1c06b105a 0x2c322dbc82f1d96)))) (q (q (q (w 0x1a0c437858d1ea6 0xc6411586a510e2 0x14645f183550d26 0x3e8a2e2c6a51782) (w 0x2c3485c822f0e5a 0x304c2c8903b086a 0x10ac0b68bbd15f6 0x4392215c51917c6)) (q (w 0x2cac75e801307c6 0x8bc50a81e903da 0x40ec2bc8b0d086a 0x2f8c2e2800d0afa) (w 0x1c01586450d4a 0x14042db84bf0a32 0x10ac3b488128b8b 0xac32286a500d6))) (q (q (w 0x14042e2800716d6 0x39ba215c82f0b6e 0xcac7a985b78ce6 0x104405432b8b86) (w 0x32ec54745c590ca 0x172e01586c7178e 0x30222edc10d1bfd 0xcac41988270ad2)) (q (w 0x1a9421583190056 0xb4673432b8a02 0x1c35288250b96 0x10ac195802d897e) (w 0x20bc7e985010a32 0x15ec21f8c428657 0x12dc5f383e307be 0x129c7f4835906ee))))) (q (q (q (q (w 0x1d1449f87dd0ee2 0x3a0c6de8031125e 0xdde3de831f0636 0x20da1efc7731191) (w 0x1c1bb83df1b5e 0x12fc19583190056 0xddc0b6843286ef 0x330c195831f0636)) (q (w 0x21748488d6486ef 0x37ca215c30110be 0x6e40f48013125e 0x3f0435044339d06) (w 0x20ca280c5191aca 0xd5418c84331eae 0xc7c1bb842b0d26 0xac322832b0636))) (q (q (w 0x3bcc1774433800e 0x2c24619858d154e 0x33744aa42ef8372 0xd642bc857d086a) (w 0x146418f831b211e 0xcac1bb843317c2 0x2e6c0a5431f9fa6 0xdde66180070656)) (q (w 0xc449f806902c1 0x281c0f68fe90f7a 0x1ef42e18fe91e1a 0x412c7fc44338a32) (w 0x75c0cd45f58a32 0x423c171886303d2 0x75e4a984b88337 0x1a2c2cc84491635)))) (q (q (q (w 0x1a7c6b286a10ce2 0x30347fc44498a32 0x218c0f486138a32 0x75c219819b0892) (w 0x191435284bf0a32 0xc7c19580070056 0x32320cdcfd306ee 0xc7e34f869d0a3a)) (q (w 0x28d20cdc19b105d 0xdde015832b8d8a 0x66e7e9819b0632 0xac41683190655) (w 0x28d4416432b80d6 0x10ce01586c500d6 0x1264224c3010911 0x1ac0cd836306be))) (q (q (w 0x1a945d38b308c37 0x16ca312c02b0c8a 0x19bc33989dd193e 0x26b40f684b50972) (w 0x3fa41d585c315d6 0x1c01683ab8a32 0x8ac441402d8a32 0x1894349887f005a)) (q (w 0xeac419402d8c36 0xeae0158c09000e 0x14641d585cb1049 0x186c312802d105e) (w 0x3a041ef402d8ad2 0xac41b8daf1aea 0x20ca1d5c0070336 0x1a4c1aa84770456)))))))) (q (q (q (q (q (q (q (w 0xeae01680070756 0x20ba1efcaa1039d 0x1aea1d5c5690756 0x15a45df83df179e) (w 0xac32286a5174e 0x3fa4786461b800e 0x189e28c89a90b86 0xac44186c70d71)) (q (w 0x18b4604822a8c5b 0x1a4c003802b07be 0x66c01683ab0c36 0x2e5c437402d8ad2) (w 0x20cc1c98aea8757 0x143c7f483ab135a 0x19ec2ff8ced0d46 0xbec17c802b0d7e))) (q (q (w 0xeae0cd800706be 0x35d21efc35110e9 0x15a41a583df0756 0x158c01543ab805a) (w 0xeac2b1c6a51666 0x11241af43ab805a 0xd44432444986c6 0x11242ffc6a51666)) (q (w 0xeae016819b0756 0x33b430781cf1065 0xac35f8007176e 0x12c0ec41cf8ad2) (w 0x308c0e8804b8536 0xaa401584771066 0x66c00381cf106e 0x75c149856901ce)))) (q (q (q (w 0xb40e788370a32 0x20bc1d5819b000e 0x3a042ac88c8805b 0x330c01582f3000e) (w 0x7461a28882839f 0xb6035802d1059 0x20b40ebc5630c49 0x73c41641d980d6)) (q (w 0x2efc41b41cf80d6 0xf7a14dc5550056 0xa6c1af82f909fe 0x20b4016819b0056) (w 0xa6e0cd844900d6 0x1b1429a807b1065 0x1c016829b0056 0xd144138fd30336))) (q (q (w 0x3232016c02d0866 0x205a0cdd0111bd6 0x1ac24c429b8082 0x2094267883685e7) (w 0x2f8c848435f8056 0xc0428c885d1aca 0x1f743368e388757 0x1f8c1288403063e)) (q (w 0xeac417431f8602 0xd7c12885910c8a 0x330c003802d0056 0x40cc22d90b886bf) (w 0x14041ae903b0afa 0x1b943a287990f8e 0xeae28c8be30e86 0x19142c88251105e))))) (q (q (q (q (w 0xb4003825d0056 0x1f1c2fa435f86be 0x1dac01586450dca 0x16dc2d844038a32) (w 0x100c419822d044e 0x172c413422d805a 0x14642c8822d104a 0xd7e417835f03ae)) (q (w 0x100e412835105e5 0x306c3cc84892065 0x2f8c42f8be11dbe 0x94412e85190756) (w 0x1c201882f0893 0x11de016802b0c8a 0x14640038fcf0459 0x1a942e58ce6845b))) (q (q (w 0x122600d85c50a32 0x20bc0358007045a 0x20b41af847703ae 0x15a427a41d780d6) (w 0x8b45cd88be845b 0x2e6c461422d800e 0xac11686bf06bf 0xaf4661822d800e)) (q (w 0x2c6a23bc1d71fa6 0x170c31382290856 0xbbc419442b8f7a 0x9441d58be11dbe) (w 0xac322802d04ba 0x66a24cc6a5000e 0x66e33886770522 0xac458d8b670b41)))) (q (q (q (w 0x14640dc8c4b0336 0x3bcc0f889c88337 0x2f842c6801b05de 0x6e4625819b0b22) (w 0x146421584991066 0xb401586450d4a 0x11dc417806b000e 0x9441d5419b83ae)) (q (w 0xf7c17941d784ba 0x12544da87fa83e3 0x17f461a86671052 0x1afc317814d0812) (w 0x18a4016824f000e 0x9740cd81f10056 0x330c15e8007005a 0x2620ecc1d9211a))) (q (q (w 0x10247ac85fd06ba 0x2edc0a683190a6e 0x1afc3178daf1aea 0xac41b8629049e) (w 0x1c0ec819b005a 0x3cd45cd8d748133 0x26422388370096 0x1ac0cd85a50056)) (q (w 0x26600381d90552 0x20b418c8daf062d 0x1a9404c8ba7039e 0xac0cd86290c8a) (w 0x26641781d900d6 0x15dc20484590bf1 0x8aa0a6c5370abe 0x53434988251b02)))))) (q (q (q (q (q (w 0x18a428c85c91f72 0xac016824f0336 0x5341a8804a829b 0x1ac0038099105a) (w 0x20c2025c02b0336 0x1c04c85191f9e 0x112402584890096 0xb40158645000e)) (q (w 0x423a025c09900d6 0x1e6476f903306ba 0x75c5f1874317c2 0x53628c825d04a2) (w 0x12c352842b0d05 0x1914003802d0132 0xa6c44041cf8056 0xac41148baa83af))) (q (q (w 0x285c0f086771b8a 0xe2425989c91aca 0x303c43c41d98a32 0x30dc2e782d283c3) (w 0x7640f08041101e 0x20b40e7801b03ae 0x1a94025842b029a 0xb40158645000e)) (q (w 0x20bc04c806b0336 0x2666e8873e8097 0x5363148dbb106d 0x100c33d822d1ae9) (w 0xac025814d106e 0xc7c419414d8bba 0xb401586451052 0x334a0cdc14d000e)))) (q (q (q (w 0x10140cd88310bf6 0x1b14016824f104a 0x3a8a0cdc04b0056 0x66c41280a309e6) (w 0x334c41480070096 0x209420286c50bf6 0xac016824f0096 0x35440240a39062)) (q (w 0x5342b6802b0c8a 0x1faa06ac0070096 0x20a424b84e51a12 0x1b1441284f301aa) (w 0xb4003825d0056 0x2092051c0a30096 0x28c015804b1f06 0x139c04787fc8147))) (q (q (w 0x1554003802b030e 0xec44278c88811f 0x3ec418c831b06ae 0x94440c81b90a6a) (w 0x37c41940d58aaa 0x53401586c501aa 0x1c12e80a3011e 0x127c414804b005a)) (q (w 0x1ec003804b0146 0xb67e9804b0056 0x1ac41685ff06ed 0x14d2047c04b005a) (w 0xac41686c50656 0x1e003804b00d6 0xb400381d10865 0x20b2003c08f0096))))) (q (q (q (q (w 0x12c035802b00f6 0x1cba003c82b000e 0xb60b68da504a2 0x2122025c34519fd) (w 0x23e35c84d701ce 0x1a051ccf1000d 0x436467140d58cfa 0xbec83d828b18f6)) (q (w 0x137206fc8df02da 0x5361d683e1138a 0x1b620c3c0651ded 0x28c402419b81aa) (w 0xcb45d286e8839f 0x1aec3078e4b06ae 0x14dc13986ff0632 0x14920e8c16d195a))) (q (q (w 0x1cfc2a582fd07f6 0x414412c87a70f66 0x1a9458f8de91d6e 0x32b427e80070962) (w 0x3f34412827d02da 0x2b642378cad0a6e 0x73c0b6819b097e 0x209c4178829106a)) (q (w 0x1b642b482488337 0x66c0038b470cfa 0x138c167848e8337 0x76606a840683af) (w 0x343440e419b8336 0x1c33e80a31016 0x20320f0c0070d0a 0x78400381f199e2)))) (q (q (q (w 0x545d2818683c3 0x5622d8c6b1f9a 0x61e46480df10e9 0x3c642cc8b6301f1) (w 0x219c58688571dc2 0x5b44e08d550452 0x191435281871a1a 0x66c003867d105e)) (q (w 0x35441b40f983c2 0x15f40a68ec4830f 0x2f9405c851317c6 0x40a43528c6d0b1a) (w 0x2094322803f02da 0x66c0c388331052 0xfe41780f903c2 0x201205cccf11039))) (q (q (w 0x3c0432e40f99806 0xc6435e414d91be 0x401c073882511ea 0x137c6168fab089e) (w 0x1c2b580070336 0x78600386850336 0xfa408f814d1379 0x11bc07384dd075a)) (q (w 0x11bc35283d2829b 0x534419422b8c6a 0x7840e783550456 0x20d40c38825105e) (w 0x23c599422b9052 0x8ac26f86c90d72 0x23e0f080070d4a 0x28619f82cb0141))))))) (q (q (q (q (q (q (w 0x1c342808f03c2 0x2dcc6a783d0811f 0x1a9441b882511ea 0x66c41a83550cfa) (w 0xeb41ed80070046 0x342c088800f0022 0x2ecc07384e109a6 0x23c85d808f000e)) (q (w 0x23e0038685000e 0x2142ec81a7040d 0x7860b58cb88337 0x81e4058d0d1019) (w 0x3524586422b903a 0x35541808da504b2 0x1a94439887510ca 0x8b606a80a30456))) (q (q (w 0x18d40b68a0303a1 0x26a457f824083a3 0x16945008249963e 0xc6c00a895484bb) (w 0xc04114830f2052 0x23340ab816d1aaa 0x55e047825d110a 0x225c13ecd0d10f1)) (q (w 0x30e4115822d02ae 0x354051808f000e 0x21fc285886c82af 0x1ae206ac0d502ae) (w 0x23d434a831906e6 0x20942be850f004e 0x39c8328c390352 0x4ec0c2816709ae)))) (q (q (q (w 0x167c06c89430102 0x20bc00384e3011e 0x1a0440b40d981aa 0x203c2378b890bce) (w 0x19f440e80071872 0x55e40d8007011e 0x19541148b67053d 0xd5435286bd0c1e)) (q (w 0x92418c846f0516 0x20a404785a50457 0x20d404780071872 0x36406a882502ae) (w 0x1114413408f905e 0x209400380d58cfa 0x36436486b881b3 0x39c41288f50632))) (q (q (w 0x23e003808f200e 0x13c0fe40d983b2 0x766319857c82af 0x15ac04780a101b1) (w 0x1c3428007011e 0xfe01f8826811f 0x26141a5865b0d79 0x2141fc823b033e)) (q (w 0x44416d89570742 0x2ecc68584d319e2 0x23c01f836909c2 0x149c047403f800e) (w 0x314c47c403f807e 0x8a400a8a150ea6 0x35546d2830f2052 0x2194405830102da))))) (q (q (q (q (w 0x191435284bf10ce 0x34344134015811e 0x65c0c38015010b 0x23c0038cf11872) (w 0x2db45034015807e 0x22ec68681928143 0xfc2d2801510da 0x23c33e86450d4a)) (q (w 0x1a140034015800e 0x3c6200ac015007f 0x1a0446140d99722 0x19f44648d530b1a) (w 0x1c08c904f075a 0x64e7808b0c8223 0xd941b081978452 0x59c15486a50602))) (q (q (w 0x25473d8828833f 0xeb4601819f100a 0x1c827804502c6 0x20bc088811906a2) (w 0x5400390bb002a 0x1c34280150622 0x1ec0a883ca802b 0x1b14011900714b2)) (q (w 0x56003808f002a 0x22dc6de8c571455 0x315c4f1407b90da 0x232446688971b7a) (w 0x1ec33e881d10ea 0x1ee00a80a3000e 0x2194180816d1621 0x744441408f90e6)))) (q (q (q (w 0x23c27a88c71126 0x22da047c015040e 0x1b64047886d09ea 0x1ec34980150146) (w 0x1a41d68f90811f 0x219c405811193c6 0x2d9c3ef415190e6 0x3a041ec846f0986)) (q (w 0x67e40d8819101e 0x546de814d1051 0x5340888892829b 0x83c3b5414d802a) (w 0x2db46258c7f0f96 0x36f403481ed01d2 0x53446388950372 0x544145819f19b2))) (q (q (w 0x20bc1aa80150d4a 0x1ee051807b011e 0x23e412816f1065 0x54003807b09c2) (w 0x5408881ce80f7 0x1ec0038c391052 0x413a03dc82f106a 0x1a051c9e3075a)) (q (w 0x28c41440f981f2 0x20d400a807b01f2 0x1ee03d80072176 0x20ba051c7712151) (w 0x3bf400a407b80f6 0x9f443340f9904e 0x13d441940f981f2 0x415c3638015104a)))))) (q (q (q (q (q (w 0x1ec0c381cf01f2 0x30e4047801481f3 0x23e00380f909c2 0x23c601857f0029) (w 0x23c03d8bc7000e 0x2dc201fc03f105e 0x19f443a407b801a 0xc6452880b8811f)) (q (w 0x401c073808f11ea 0x28a047c007007e 0x34b4497818f03c6 0xeb40f884b10b82) (w 0x209447a8a071f56 0x1c80380e7011e 0x1022047c015007e 0xf2c74685330dde))) (q (q (w 0x23d418c808f0d92 0x39c26f8023104a 0x3c0c003803f200e 0xfc80380e7002a) (w 0x20a40038685000e 0x15ac003803f0046 0x562b4803f000e 0xfe1b4808d2131)) (q (w 0x20e2047c301104d 0x27dc64c40a3802a 0x79205cc52b08de 0x20aa07cc1d3067a) (w 0x41c26e83ad0172 0x11bc656857d0a6e 0x44a05cc805106a 0x13c03a83e9075a)))) (q (q (q (w 0xd8c2288eaa8223 0x20a2089cf3906c2 0x148424140b98172 0x1cb44c3805520a2) (w 0x2b844a48127188e 0x536656854108de 0x1484394848320a1 0x1544c38541188e)) (q (w 0x5be1f18b3682a3 0x7020c3c57b08b6 0xae4623887916da 0x67e44a80151132) (w 0x67c4e38d970af5 0x2cb409389870062 0x226444a812115c2 0x135a0cfc0151116))) (q (q (w 0x4840738cad0a6e 0x47427c819f106a 0x27fa05cc56d0172 0x19c43b6419f8b52) (w 0xe241b1825701ee 0x3ce417d89750716 0x10040898b8d20c2 0x712089cf27165a)) (q (w 0x3fd470c8aff033e 0x3574104868f1b8a 0x67e14588df060a 0x6e66518199139d) (w 0x4c6167810d0261 0x116c3c390711851 0x73e7938b2d0af6 0x5420e8cf4b11bd))))) (q (q (q (q (w 0x5460c381271e4e 0x209c0cf8eb51009 0x15f4089852b1646 0x1d8439b872b0c8a) (w 0x15043ab870b0f0e 0x3c9c62387810a76 0x1e1c39581b88227 0x3c9c3b780010a76)) (q (w 0x5ec23e41878a82 0x150476f8ab0833f 0x15bc0c341b98a76 0x2e405184bf0226) (w 0x7dc123837e8227 0xa140c286cd017a 0x209c4a28837010e 0x116c24e88050fd6))) (q (q (w 0x15e40e7845908e2 0x191405181130af6 0x54441c40b98172 0x49c02f80551e4e) (w 0x67a05cc0150172 0x2e441540bd9286 0x1e1c55f40b99052 0xd3425e8f368227)) (q (w 0x26cc19080370d66 0x5465ce828b1a4a 0x61619384bd0d65 0x444098418783a2) (w 0x2bc1c18ade8223 0xc9c32a8ba91aba 0x1e0c83040af864a 0x3b7c2438a430706)))) (q (q (q (w 0x1b7a098d0630372 0x386438384b91652 0x67e7f4828b15fe 0xfac1c5838904f1) (w 0x15d428c8b4b023e 0x6e646f828b02da 0x3fa425c8ca317fd 0x14643808186839f)) (q (w 0x30412041878ae2 0x1a3c17d90c911da 0x34944d980370642 0x184412440c18516) (w 0x20ca0f2cff5064a 0xe0c4b286af148e 0x12e41ac82fb0cde 0x15c429d899b096a))) (q (q (w 0x3caa0f8c56d0672 0x20d408988550c2e 0x34043594113973a 0xa1455a41f78d5a) (w 0x145c52381131066 0x3e7404385750a22 0x7dc5ce856d0672 0x12d41ac88dc810f)) (q (w 0x20940f880871336 0x15b419c882912d2 0x259444140878146 0x1ff432f83d68227) (w 0x16cc08980f9067a 0xeb41f480510066 0x31046eb876f209e 0x4642de81190222))))))))) (q (q (q (q (q (q (q (q (w 0x150429b81670ada 0x21c2b88573104a 0x14641480b90146 0x20d454d80f91065) (w 0x2014413810d1942 0x256446e40f98a56 0x59c07c810d096a 0x21c4908051104a)) (q (w 0x14640280b90146 0x2e402881c10dc5 0x5442b8819e80a3 0x5b441c88290642) (w 0x14405c8015097e 0x1440518187010f 0x2f441b40f98172 0x2bc09880bd906a))) (q (q (w 0x14ec2a08573097e 0x209c0cf88290d56 0x14404380a301f2 0x2f2057c4bf0172) (w 0x11bc41a828310c2 0x250c05785771052 0x28c07c882702ce 0x21e40280b9010e)) (q (w 0x6e4057c79f039d 0xa2c04382a11052 0x14641580b900a2 0x68410b80250b45) (w 0x103c70340258bf6 0x418c877868708de 0x21e28c85c31362 0x20da05cc1f91e95)))) (q (q (q (w 0x20a441c867b010e 0x20c205ec01500a2 0x2f441988291d62 0x1c8c20040bd80a2) (w 0x44669a88e681f3 0x15c0b8825f14b9 0x1d4c3b7860f0e36 0x15dc58b853b1c2a)) (q (w 0x11bc2c890630afa 0x144428b8b1480af 0x3d84695861700ae 0x15e2f0859108de) (w 0x21c02b86e316e1 0x3d2c14f4057904e 0x14dc1478a971e42 0xd41c584d51616))) (q (q (w 0x278c7838119075a 0x93427c88051e06 0x20942b6805706aa 0x2f42378839010e) (w 0xf3400a8051097e 0x15e414883500a2 0x2932043c1910965 0x2f6771861d0762)) (q (w 0x14aa089c305053d 0x52a098c0510a62 0x4c4043906321de 0x14402b88390c8a) (w 0x2d6202bc829002a 0x38341908f5915fe 0x10545458352810f 0x12d40e88ff92026))))) (q (q (q (q (w 0x383446f892b0972 0xc943de8fe9010e 0x4c441c906305d6 0x14402b8015097e) (w 0x95472540579052 0x263414f41318c32 0x546780842c8297 0x2e443bc839920bd)) (q (w 0x3b8456987cd031e 0xa3478c82ff041e 0x61e289851b0d0e 0x3ea0d0c1d3122d) (w 0x2b429141b9960a 0x73e1c583348383 0x10220f8c4971435 0x1b2c24888410aa6))) (q (q (w 0x81e12d865483fb 0xa84107c0190731 0x3c6ac89fc842f 0x362483485bf079e) (w 0x433a116c1d30bee 0x1734116423b8716 0x9061d88546845b 0xc9c11a8e1121bd)) (q (w 0x93617f873e848f 0x438a12bcd370811 0x12e434d867719b2 0x10ba12dc9cb096a) (w 0x6ac305427989ca 0x66e2ec819b0b46 0x210460f8baf0831 0x24da0d5c4e50d96)))) (q (q (q (w 0x9f60838907151a 0x190c300827b0cc9 0xb3c41181cb1fca 0x72e1e2810706d2) (w 0xe743a080830359 0xbfc27b41ad8baa 0x2c7c6a48c7e8537 0x11440f642b18516)) (q (w 0x236458f42bd836a 0x328c44e42d381d2 0xb16162886885d7 0x25fc52b841f1bc1) (w 0x2bd415242ef82fa 0x20e2179c53b188a 0x2312187c10714be 0xc4644c88a7136a))) (q (q (w 0xc5e45b856b10e1 0x16fc106863712f1 0x8362e681d30166 0x10b218fc1771df5) (w 0xcae2a188d70956 0x23ba196c57111d5 0x16fa19ac0f10516 0x31fa19cc1d30b9a)) (q (w 0x395c34e433f9d22 0xa8a1a5c68711f6 0xc045738ee5039e 0xd360e98982839f) (w 0xb021a8c2cf0b8d 0x4ea1a9c2cf03a6 0x293c7ad413b8fce 0xdde364858486e7)))))) (q (q (q (q (q (w 0x5f40538a8d1539 0x1d2053c4ed059e 0x684178407581fe 0x66a07fc2cf020a) (w 0x17641d181a71b8e 0x686368837c8337 0x3e24121815d0079 0xf608282cd067a)) (q (w 0x237a0aec68d0f0d 0x14ec2a090f50536 0x2a0c728846f054a 0x1ee4284893a834f) (w 0x376c14580f11386 0x92c67f42438a7e 0x92e43b8b3312c6 0x77214dc53f11e5))) (q (q (w 0x23120eec20104ea 0x13343ef42758d02 0xbc62b78f30854b 0xdf629c853d1905) (w 0x305a1c1c32712bd 0x144c5d185990f1a 0x23ec76786870a36 0xe0a1c5c9a10516)) (q (w 0xa84124863503ca 0xad401d90a88707 0x1dd44e68b6d20a2 0xe0c462403b8e7e) (w 0x20bc14586811182 0x8240e28dc4856b 0x1d6436f83050e62 0xc165a5843101d2)))) (q (q (q (w 0x934050cf370141 0xc1434382ff028e 0xe0e145879f1b6e 0x8a472542b5856a) (w 0x233c1248b67097a 0x28439f42b5856a 0xad615a882e8143 0x91e14584bd048d)) (q (w 0x146c2898e5d0f0d 0xbfc50585e70e86 0xad440243998d0e 0x91c0a542b591be) (w 0x226c23782490282 0x1441458ddf115e 0xf6c028908707b6 0x12946644141856a))) (q (q (w 0x410425b84670a6e 0x15340088b290476 0x1ac46f83831152 0x50445c889d117a) (w 0x461ed82b509f2 0x204403580571025 0xf6c15a8011102a 0xc6c50180a08023)) (q (w 0x41ec1b283610452 0x92657f8f368283 0xc844d9896d169a 0x1bfc05042b582da) (w 0xbec15a88cf1406 0xad60b6907b0282 0x61470885051c5d 0xbec79b823d169a))))) (q (q (q (q (w 0x26cc2108aff053e 0x22e445e83211956 0x92215ac28b056a 0xc8406089b3048e) (w 0x206c40a881f08de 0x3d2a008c011056a 0xa2c6d581a703ca 0x37c41c88df106a)) (q (w 0xa2c6d581d08183 0x85a0d3c6111fea 0x179c34c8cd102be 0x2a0c61f81771e5e) (w 0x237c42281a70d0e 0x1d0c390873f0eea 0xa2c6d586111fea 0x44060882e82bf))) (q (q (w 0x3061798a828023 0x3ea008c0111009 0x14fc09183e9006a 0xa7c14788e720a2) (w 0x3eb20d3c70908de 0x10b40d341e584ca 0x99432b41a78e7e 0x418458585991a1e)) (q (w 0x1b7c3bf874908de 0x232416585c6842f 0x35bc29f8875110e 0x19e470784ae856b) (w 0xc6e0cc87250b1e 0x1ab20d3ce29034d 0x2f421cec6170a82 0xe8e23781a713ce)))) (q (q (q (w 0x20cc41883391049 0x21ac10688aa8757 0x1c921e5c87d115a 0x5d40cc83c30efa) (w 0x49c4de81d900be 0x6456f417588de 0x79483043cd80be 0x5d43be874b02d6)) (q (w 0x14392872d0e52 0x144258831b0332 0x186423783db0796 0x5d615083cd0c2e) (w 0xf0c13287510f09 0x7642f48e610cae 0x1864237814d1972 0x314198414d8c2e))) (q (q (w 0x41820f2c12315be 0x1d3c3c082651692 0x31c6f387870f16 0x5340b581e5023e) (w 0x185c30c846f042e 0xfa20a6c2a1079a 0x5d20f2c055006a 0xb941738af3029a)) (q (w 0xad47a5868f05c6 0x186423781e50746 0x39c48589060829b 0x934216878115e6) (w 0x185c0a6868705fe 0x53623783a30c32 0x1054392877d20c1 0x288a0bacb150332))))))) (q (q (q (q (q (q (w 0xf340ba8b010b32 0x14ec2a086710542 0xad47a58a9717a2 0x5d60fc88ff08de) (w 0x1a1c49c8bd10859 0xe8c0a681f902ea 0x46431f414d88de 0x6340ab812682eb)) (q (w 0x53441a41578542 0xb2c116414d8022 0x104c830420d841a 0x35dc15c85410f06) (w 0x11bc56c89a7195a 0x20e40a6883502da 0xedc02a83e8829b 0x11bc51881a6842f))) (q (q (w 0x3d2c2168d16834f 0x184451881a703f2 0xae20d3c83508de 0x2b6465688ff082e) (w 0x69c41a816d0c22 0x20bc008814d1072 0xcdc1384011900a 0x536535830b0626)) (q (w 0xeb403485371f21 0x1c040e841a793c6 0x35bc4168131034e 0x8420d3c011106e) (w 0x18d40d388df05fe 0x20aa0d3c8250022 0xf6c33e822d80ae 0xad68028f4a84e3)))) (q (q (q (w 0x20dc6b782711059 0xb960a888d684e3 0x3c044aa42e78262 0x1bcc7c682e70a76) (w 0x69c15482710d0e 0x44098806913c6 0x4477e88351072 0xdc3ef4011905e)) (q (w 0x3c2c49941319442 0xc0441e41a784aa 0x1cec38e8177043a 0x1a1c0d386f31e02) (w 0x44402427180d2 0x20dc33e802a8023 0x8ac12e42e78022 0x1a4c00a88ad10d6))) (q (q (w 0x32b2115ccad0a6e 0x8ac41289bd065a 0x20b2115c01105ce 0xcd446f425d802a) (w 0x44352825d104a 0x209a115c22b02da 0x10c419830b92c2 0xb9c115801104ba)) (q (w 0x42844644043906a 0x237c169803a8457 0x11bc26186350516 0xec184886a8077) (w 0xaa4184882c8077 0x2dc40b68f010076 0x12c435282e7203a 0x10c00880150056))))) (q (q (q (q (w 0xed40c78fa88077 0x144c1f48ac90802 0x2f0c2b885750a36 0x20d2021cb7100d2) (w 0x2c6c388403b8076 0x409a169c76b0e7e 0x2f14331812f023e 0x11bc6b083e90a72)) (q (w 0xb9c41688350766 0x4601d8011002a 0xee00180fb144d 0x1e5a008c011105d) (w 0x2d92173c3af08ba 0x23948138cb30952 0x3c473685ab19be 0x361447243098766))) (q (q (w 0x4440243138766 0x17ac19986568023 0xa5c2b88e630ed6 0x114c38f817100e6) (w 0x237a039c46f0c6a 0x222414bc54d0706 0xa5c468431b80fa 0xcda14bd07b0636)) (q (w 0xdec35182c50c0a 0x3bb458582f9094e 0x17c02a812107b6 0x1fbc0c58281024e) (w 0xb1665c86cf021e 0x5be22e846702dd 0x49c02a85810589 0x55a162c011159a)))) (q (q (q (w 0x12dc40086770502 0xb2c1068ac31972 0x232443a88a503a6 0xf6c14b8827058a) (w 0x6020abd0a50022 0x41ec0a0827305f6 0x1eac0e041419406 0x664392872b0b1e)) (q (w 0x3fa425b8e5f0826 0x2c2c1478d4b094e 0x5ba0c0c23b03ca 0x49c0c0805500be) (w 0x55c0a0882b0242 0x50685280110ada 0x55e566891b0635 0x55c452855705ed))) (q (q (w 0x20920abc01107b6 0x5d443a416f821e 0x55c413816f1192 0x117429041578022) (w 0x26a442c81a31c22 0x1e7c1ac80a1087a 0x352414588df1236 0x32620e0c8250303)) (q (w 0xeb401742738712 0xbe0e0827307ca 0x20e41d5860f03ed 0x7041c4812a8383) (w 0xbc22e84672146 0x20dc2b6882b0302 0x44852814102ae 0x19ec1b3402f905a)))))) (q (q (q (q (q (w 0x1fba095c3db00fa 0x1b3c16e8093029a 0x2b340958827021e 0x24e1ed80110cfa) (w 0xba095c60310f9 0x19ec18840938126 0x1dbc3b28f2d108e 0x3c0c6a480370202)) (q (w 0x8741ed856d1056 0x97c761818f1442 0x349c07480868203 0x24c33e8100810f) (w 0xbe41b8011005e 0x41ec0a38f010141 0xeaa049c6871406 0x2e1c3d286410bce))) (q (q (w 0x2092080c687044a 0x20e404981418ad6 0x2ca402d8176829b 0x1e7c3a180a10e42) (w 0x55e34381471e02 0x3eaa0c0c56d1072 0x5dc29b8a29075a 0x1d0c216872111ae)) (q (w 0x28bc0808f010ada 0x15b40a68181062e 0x5d443b410189be 0x15b40c083170202) (w 0x282080c827029a 0x143c3e041818f3e 0xc0436a883911f6 0x137c349810106aa)))) (q (q (q (w 0x24a2080c14d02ce 0x19243a28f8d0976 0x133447d877909a2 0xaac64589c11776) (w 0x20b20a6c6870602 0x10840ab41018202 0x20cc0ba882482af 0x6645ef867882eb)) (q (w 0x2c2c1478d4b094e 0x484093805500be 0x209a0e0c6870752 0xbc049821d82ea) (w 0x24c0e0814c84e7 0x21da049c02f04e6 0x153441f8827041a 0x49c462805f0b9a))) (q (q (w 0x24c46588a70752 0x44017810107b6 0x3e3442784a08127 0x28a411d8bd103ca) (w 0x536780868708e6 0x24c413815702e9 0x55e01780110ada 0x1fd427d84932089)) (q (w 0xd0c41e834b12e2 0x1b54266835b063a 0xc040b4909313da 0x15b4343815706aa) (w 0x4401781010d26 0x3e20abc09302ce 0x8ec774817708ba 0x21dc2a68b2900b6))))) (q (q (q (q (w 0x173441f8889041a 0x229c46d83a9118a 0xf6c04981571196 0x4401781010ada) (w 0xbc0088101211a 0x24e780809880b7 0x50404cc28b19b2 0x440348687034e)) (q (w 0x3e641c802f00b6 0x15b4415814d04e1 0x84446f41018022 0x5da0a6cf010f7a) (w 0x1d0c58687212056 0x1a5c1478e9282af 0x1dbc585900315ba 0x63c708803708ba))) (q (q (w 0x55c12a8ec31442 0xea446d83db04c2 0x229c874814d1e02 0x2dc407c81011196) (w 0x1a401780110ada 0xc04098402f80b6 0x1d0c390817704be 0x16e0348f010246)) (q (w 0x3da017c02f1059 0x41440e1828f147a 0x1cfc3948733108a 0x3bb402a805f03f2) (w 0x262207cc611024e 0x8f422e84670176 0x3e405dca310016 0x17c3ee40f98ada)))) (q (q (q (w 0x42080c12700aa 0x229207cc02f01f2 0x257c1514131959a 0x10b4357414d9c52) (w 0x2e414f8671051a 0x5d6308815f02af 0x238479d868d0481 0x16c20e0c6110642)) (q (w 0x23b20e1c5af1076 0x19d4336829f06b2 0x1d0c3db81c10386 0x5d40e0cef903ee) (w 0x5d62b680bb0c22 0x420e0c6110381 0x3e607c802f02ea 0xa7c33a828d0385))) (q (q (w 0x4ac45841758172 0x1f408788768257 0x3e607c883883cb 0x10b451883e11a9d) (w 0x49c776830102be 0x662106cd171e02 0x1c9c382803b8076 0x5dc150871d0e36)) (q (w 0x353c2398675076e 0x57c2168a311ea6 0x184461f85e71a2e 0x7020afcf01041a) (w 0x20e40af820d1512 0xbc00880f90ada 0xedc0dd85b481f3 0x6ee05c87de82bf)))))))) (q (q (q (q (q (q (w 0x15b405d861102be 0x2a7c2338d668383 0x352c0e0825f1a56 0x1d1437587cf01f6) (w 0x48c3ef81f90e86 0x18440af88e900d2 0x4441c856d0176 0x10b205dc0f9005e)) (q (w 0x2dc4780805b02d2 0x345c4748687034e 0x3e405d883900d2 0x97401780110ada) (w 0x96432481c2805f 0xa7c33a88911eea 0x2ee06d802e80b7 0x3e63998d8d1399))) (q (q (w 0x12fc843867d11a1 0x209c1658dc88383 0x377c419882503a6 0x414432383ea841b) (w 0x1cfc107851f1c46 0xaac26687790f56 0x17ac2f3830100d6 0x83c13a9086841f)) (q (w 0xa7c15185e7051e 0x834180828713aa 0x83e78084bf0ada 0x3fdc0bb8f3f1441) (w 0x3dd2108c71f0e7e 0x3fdc1088a21045e 0x48c07580f90e7e 0x8465b88e791ec6)))) (q (q (q (w 0x3c042b6820f00d2 0x345c6a7842c841f 0xecc41c823b9e02 0x9062b6820f0612) (w 0x32cc80f8de311a5 0x17ac7de86750cee 0xc0414389d5053e 0x83c120825d8766)) (q (w 0xbc008856d0176 0x12e364804a841f 0x377c41289611065 0x3652120c20f005e) (w 0x23c14f867114b6 0x83c015824104c3 0x3c04108402b8176 0x442b6802b00d2))) (q (q (w 0xc4a015c0bb005e 0x1a941a2824b01ce 0x2ec01583090b4a 0x83c364856d005e) (w 0x62c14080390022 0x4410786c90fd6 0xbc01583b31452 0xe412e88268073)) (q (w 0x2ec01780110ada 0x43cc54840398056 0x3ef4323864d0ed6 0x119c48c8de32042) (w 0xe479e82e70f2e 0x2ec01583b31b82 0x15b4017820f0d4a 0x262008c8350022))))) (q (q (q (q (w 0x88c49c402b9c1a 0x1f2a017c42d11ae 0x105c2f880eb01f2 0x275414381230896) (w 0xe673c80691ec6 0x291c4aa8d4f1271 0xecc10c8d9b071a 0x4440240bb9e02)) (q (w 0x1d6c26283e68023 0x459480130cf2 0x24ac14583ef0f22 0x62e46f824d0e66) (w 0x1bcc0d38e270155 0x22ea030c68700c2 0xc140b58db7196e 0x237c1458065024e))) (q (q (w 0x1fe2032ccbf0f3e 0x1d7a055c7f1120a 0x6bc4cb89a91b8a 0x194055828503fe) (w 0xa2c46f892b031a 0x14445640ab8ba2 0x14444d420f916e 0x1443fb4211913a)) (q (w 0x11fc45842418ff2 0x92e1ed80510706 0xcdc175850f1841 0x3d3433d8c31116a) (w 0x441aa824b1176 0xb6c055424b85f2 0x237c03282410496 0x441ed90a5041e)))) (q (q (q (w 0x411c4164065904a 0x3f6c45840ab8da2 0x13740278b52841f 0x39c0d788c30402) (w 0xcdc15989a9004a 0xbe40c6837b0632 0x240446f892b0aae 0x1b4414183910262)) (q (w 0xa2c2b683db06aa 0x216480c40258ba2 0x4c44db88810972 0x1024498826e8403) (w 0x6bc21381ff1ba6 0x27433d8201132e 0x174414583db0d96 0x63446f82f9004a))) (q (q (w 0xa140ff409d9256 0x32fc4cb8801035e 0x24ac0c6809d110e 0xb6c01285d10516) (w 0x83c8528833004a 0x9641280650022 0x19646580151159 0x21da04ec0a31059)) (q (w 0x83a100c86b002a 0x7a012c0250146 0xb2c2f181ff1b12 0x7e0e985d10506) (w 0x9ec1a6420f904e 0x352c120c18d0f7e 0x15402f80e71616 0xaa40938121009e)))))) (q (q (q (w 0x20cc107882f02da 0x92e41680250022 0x1b2c4158d411061 0x74c2138dd30cf6) (w 0x15ac41b80110ba2 0x20b4012824b1066 0x234400a88b0804b 0x9760e986dc8497)) (q (w 0x2282012c0db0049 0x2ef4212427180ae 0x6446a58a0f00d2 0x20c44da882a84e7) (w 0x96012867d0cf6 0x20da13ac0571149 0x14ec09e4025804a 0x40a45788eff0c46))) (q (w 0xffc789413d8d0e 0x60213dc78d1c2e 0x1e4433c827b0006 0x237c17f824d0416) (w 0x51c14589f30fa6 0x2978d0e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,2089172),(4,574473699359210129510244614277),(5,572025328839942191),(6,100609676443681),(8,131951596478517),(10,2089175),(13,8412152194057900466201),(15,8892371093252379959336),(16,7969880750134456926341),(17,123709488275657),(18,5608368700841490030617),(19,990910679572848773),(21,38388006706510023000006664),(22,309514329482496959272414683161),(23,314474553042879621847283318830),(26,4764934151),(28,2535578529856077190615363714621465),(29,48522460603633246981032435677359448070),(30,65289595187043687904518288),(31,72845750584600684364242984),(32,12953264180),(33,20771256480107361341237302683884658713),(34,126457260597391),(35,69521425955105633276846121),(36,631419243951199351076136869928),(37,140203706294465),(38,12913153249393488076878),(40,7933054824773782511656),(43,7933054824773782773813),(45,171523084407769312169496096991046057500712),(48,2576175538828947955290086404702249),(50,126452293746774),(53,712789),(54,9372085506265330876488),(56,8523364146484884848772),(57,1405117107468202776765604948573063637773852696),(58,824242854582886440),(60,110510717607976),(61,6751837129488111837209),(62,139103321989175),(63,7969916788280344584325),(64,84121834528808),(66,105561505325109),(67,38385793097221177853812740),(69,110510650499112),(70,110511187370024),(71,105561505374261),(73,37780961243521340456108036),(74,10805051408),(75,38388006958739093682102330),(76,37780961243521341529989128),(77,118761685901462),(78,1032278),(79,968374536943902772),(80,2068949397241713069115047063633924),(81,1761406),(82,76775645023141755612676297),(83,1013427026428895272),(84,4095438422831406571526),(85,1085491219550183510),(86,53882311630898),(87,27808430126422013694484505),(89,9372026980913873535142),(91,563017030543646797),(92,4686031501553455046702),(93,4686036001306335322165),(94,572013784035090505),(95,123159597318240),(96,123325376035417760293773409),(100,2576175538527306796195688103485462),(101,999887088206897294),(102,139102583701558),(103,968374535534575763),(104,84122639949876),(105,65289853441460719838240915),(106,117110873710645),(107,6936804518167793008680),(108,309518863434048459936100737077),(109,1015895),(110,70125999554385140944257157),(111,3800466164085841895449),(112,55531042119757),(113,954845044417790005),(114,68726255394893),(122,423386198628032519),(123,10773348928149529100292),(124,982955220793479184595938246662),(127,9408920465209780543528),(128,2693494879879382171673),(129,119989651124386389173518340),(133,72846340749789057327202344),(135,139103321989303),(136,6752256010987735072819),(137,11658900736126495399986),(138,12913153249393488019533),(139,3800484189480675631157),(141,968374534258720808),(146,7969961797884983779461),(148,7969898769482849132679),(149,1013427572224737344),(150,968384433756512296),(151,119688268336826805729697824),(152,1013426472713093184),(157,65289853400915678338285702),(158,60814756982698428455359972986881163296),(160,123709488275510),(161,145691330953243),(162,314474553042857115394958090293),(163,572024226576769071),(164,314456416978594864540265103366),(165,4575080795294293966894),(166,3689619059859698024452),(167,68010194902618802994356384),(168,4611974283441780203566),(169,869295340913229876),(171,38387970060725903272878126),(172,4686036006804967317569),(174,1824027676328443980),(175,495452588758867975),(176,37783064348007572443684917),(178,14905541204447678767136),(183,139103321989174),(185,8560118003803140194344),(186,2576173062042765275091028890992680),(192,2068986536349659813739057689862148),(194,572008833413980207),(195,21104030011613884623674507038061666345),(197,20771662140680950387683910528713211944),(201,4649142491166468907054),(203,4649142491166468907057),(205,41875550212574274437327923065841033256),(206,95118829191208),(207,27808467073957205939494936),(208,8892344063958034096168),(209,508962289807433805),(210,633902378027517761154663850016),(211,4686022496002326732808),(212,1080973871396167761),(213,76473450466227646342176944),(214,42207877496407196061632697702633873449),(217,88859848225856477404135430),(219,18611220419660878860834362446597111824),(220,84024144933895957916082194),(221,314474250737466599061191991302),(222,571987392802971655),(224,139646433460311),(225,33249260510066139415822376),(227,38388006958739093010849847),(228,29017724957491957525372983),(229,42207877496402964526116141323183661096),(230,76775202215699644704063548),(231,309521886191296833530412572712),(232,4575080792545649139758),(233,127005875298344),(234,127005875363990),(235,569517405693293012563367501864),(236,37480279454750158468251680),(237,4665503919507254170815735641989161),(238,2687555616678966790126412044116633841499684904),(239,864792845494951977),(240,53331213099025),(242,1144053408674095230),(247,33852284393682372506288136),(248,8892344074404871348384),(249,37480832969660160476160058),(250,314469716601659354334378778648),(251,4685968442362645880865),(252,69826370838587),(253,69823399006939383589814312),(254,76473450434700800018809047),(255,8560118009300832780328),(256,100064014549046),(257,15090008645184774283296),(258,8560118009300832550952),(259,508967236401487889),(261,26911129646),(262,3763527639392258949145),(263,8892371093251707895848),(264,67707668218673696745103400),(266,65289853400911829846261894),(267,463914746983424007),(268,572025879065714767),(269,9445746381770670342309),(270,968329999273082920),(271,255035295277427112372590534660),(272,563012082606809141),(273,4132570628151046520878),(277,126458199507046),(278,968390481539768373),(280,38388006963242141405863958),(282,30239925592079),(285,314474553079777616893267329077),(286,4686031508153813434415),(287,1044962119425335471),(288,72846303851784665896910885),(289,314467903397401871777993760793),(290,628946084029577262529404018834),(291,4685981945464275509295),(292,252558508504491642501588123687),(293,138546921832534),(294,1783494176009527342),(299,972895730838110358),(301,309518863434057470983377690665),(302,70126220757639103253241896),(304,959372282135715893),(309,172883881487289813921330340642348712984601),(310,106114751782952),(311,132503634845736),(312,69521167682665951664021557),(313,252570296084630703747365077017),(314,76170259690546413601300533),(315,106114751766568),(316,1013428127350202518),(317,66469452812068939642549872732802801682),(318,65289927318514506392608808),(319,9408924972107942797352),(320,106114751537192),(321,132504104607784),(322,132503030603816),(323,68726725025845),(324,12953329760),(329,279253416218378244),(330,572019281996005446),(331,1416267479901416033101647350232995206502088729),(332,4381475898375874837300598340198453),(333,38387195238940656766492694),(334,2069055869756940962659333069717544),(338,38388006751549868369846278),(339,846777896022474804),(341,14905541237437054328885),(344,255035295425001066612943691780),(346,4686031492757362024494),(347,6815169433920379027678899676250128),(348,314470925711986937148620578848),(350,572013780679335944),(355,101717106917416),(356,101717107744820),(357,106115288719400),(359,101717107744808),(360,106115287646248),(361,2555893122877587100591103934668804),(362,101715093651496),(363,557140121178936505281915658265),(364,2515298598550835453624528776069124),(365,864792845495762997),(367,864792843481686057),(370,38388006882156456654053422),(374,463926292661289037),(375,9445746395516713492633),(376,2028481149448208108272560605044806),(377,1010281480482142292326591766623),(386,20605102898920531677037100417308213252),(387,38388006963242141405921340),(389,1148544910853931048),(390,139100905914420),(391,628938829884161084266315128935),(394,8523364153085175996551),(399,1012721998336620028675001360400),(405,38388006868658302826790966),(406,3579096243397382823961),(407,20937876489857849469331680205572841497),(408,4501460462632102674469),(412,1071983720276615208),(413,4575224923128834031670),(415,166074910855755261218143567635769282732036),(416,5192925804921125558695575422492857),(417,572025879736737840),(419,2576175541549400078886665953067040),(420,1071984270165590056),(421,38388006891177951573426236),(423,1842020078498029585),(424,69822218280196380820168744),(425,1040432129505411112),(431,9298185902038066831401),(436,132506789158952),(437,4685936901221664596009),(438,65289927183388373549121576),(439,12952436760),(440,1085478024068079751),(441,35893476517338778029709387245050921000),(443,9408852904619508506784),(446,2555860939762476932879918140325961),(449,21103563488951065146043953465862193177),(451,11602063208965356537582268313438129229308996567086),(453,172884213632034435081353002667330240946194),(454,572025877320769606),(456,9335137992515239993397),(457,55531041890309),(458,8523368657783106977924),(460,314474553079768624537218228270),(461,4686035998006323879961),(462,572024230469443663),(463,2555893128923655251886275522117657),(466,9408852904618971553945),(467,9445746392767196111008),(468,563012082606973001),(469,1071912793118523432),(480,4501496501875354517541),(482,118211393167513),(494,77379554494590914934702240),(495,1148556456263385142),(502,9297717512285738139702),(503,37782621459499023270739972),(506,70125630542932577147363368),(507,77379554359468629978980392),(512,224306412503116),(526,8560262140434176327816),(528,4686036000755102965813),(529,9298239938637196615733),(532,77380587521269540593410208),(534,288265014660743214),(536,1751930493294796804),(539,69827377635407),(541,97926681120450758465617924),(546,138542827626549),(549,3726571095352498528281),(550,1139534415212847257),(552,69825900978223),(553,540389336546964893607262754428975304736772),(555,38388006967750691788636218),(566,563003284902903825),(576,140203907670241),(578,463910897015136263),(579,222109872152631),(581,247727119315296265),(593,4686036006804833083445),(597,69827377741871),(605,1837528577726980174),(606,61026586763311),(613,314474553042879639991171342361),(614,572025876515356719),(621,1040449725718405270),(635,37783101318059662709833774),(646,1148550411231789246),(660,9445746397715535306912),(661,138552692973661),(676,77077913371533560258298049),(678,30831297996714905113403396),(679,1085491218207932468),(680,9445818456958840610969),(685,463926289104052231),(690,38388006963242143150956605),(693,123709488275639),(705,118211795820640),(707,2576121054958855040454845513539602),(709,77380144799408472895103136),(725,3800475183379724541977),(736,563005483121025065),(737,563003285439995957),(739,69822255308792517060386856),(742,128108608659496),(744,132506789404712),(745,128108608430120),(747,132506789388328),(749,968378385771470900),(751,314474553411792001818159595581),(753,72846340790326953545629736),(759,508963389251969103),(763,1044962120432017448),(771,14499703845221684592716),(772,46196027622608640038666204618059489286),(774,77078319244940828349309135),(777,563005485268770853),(789,572024229798363183),(794,4169401049958079438853),(796,8215282099975579702837564225994828),(797,1026944425064693846),(805,1157557610485874752),(814,309519165776215361479648976954),(831,563005485000073252),(833,1876020),(834,1744948),(851,4685972948162437439538),(859,314463066513378650913555816466),(877,213856219611140),(878,70126220757660545743331415),(879,216055242866692),(880,1787951593732325385),(882,26105823278),(883,9408924968811891433673),(884,222652312633348),(885,3318039),(886,224851335888900),(890,3252489),(891,3318025),(893,69827377356839),(894,3219725),(896,69825297080375),(897,3219739),(900,3252503),(903,3350807),(905,7969822186296669438016),(906,37783064384031421190545454),(907,3318043),(908,3350811),(912,3318049),(913,3350817),(915,3219749),(916,3252517),(921,3252519),(922,3285287),(924,3350823),(925,26374258734),(926,88859848194340626935234600),(927,26575585326),(929,27112456238),(930,27448000558),(934,3285297),(937,213861052039244),(938,216060075294796),(939,220458121805900),(945,3350845),(949,68725651234869),(951,414377900197355526),(954,3252549),(955,572019282331312175),(956,3318085),(960,3252551),(961,3318087),(963,222657145061452),(964,14942268070955837972498),(965,217709342736460),(966,14647120165776485146642),(967,14757800630218742456338),(968,218259904036963),(971,360328107062009881),(972,3318097),(973,224307217989731),(974,216060880781411),(975,40135865606151),(977,123705863905344),(978,572019282331172911),(981,3318109),(987,3318111),(988,238718269719232517),(990,30240126869509),(993,59380406329385),(996,8892371098750474723463),(1000,959377234770149510),(1003,138542827675701),(1004,8301994206005082398760),(1006,270245117787422724),(1007,270245117787709446),(1008,8892362091551219982469),(1009,46733271146501),(1010,30226281761146573642842116),(1011,117108257235078),(1012,97926681156481205154676740),(1014,70125113957525222973448232),(1023,72846340961486832418758792),(1040,463926289573814279),(1054,37782068160772248737103918),(1056,9445872500154771898583),(1058,1787959292192882713),(1059,572019281391788079),(1062,31133566480225695843794948),(1063,4612104899927212507182),(1064,9445746393866841956377),(1065,633901470742776165685137473600),(1066,572019281593229374),(1068,55531981676597),(1069,30226281761150422068125702),(1130,463924093772251215),(1131,69827377741886),(1134,69825297276990),(1135,4026982453),(1136,572024230267854903),(1138,463922444504735766),(1140,4685936895723972141081),(1144,69822255308819459793289256),(1146,34088551882774),(1149,69827377725500),(1150,10268893316),(1152,1134995625105686592),(1153,8302007711854148894856),(1154,38387158345440414719606809),(1156,3800322043399268081672),(1157,534850852614852259537140318248),(1158,3542202753600629358668),(1159,441397847553171506),(1162,977365238222078024),(1164,2089320948200522316165638569402393),(1168,833201119059836952),(1169,1040457422434017446),(1171,1040450275608436889),(1172,69827377872990),(1173,3691421732),(1174,15101255833),(1177,572024230469156911),(1179,7969961819877632319636),(1180,69827377872958),(1184,1824008432324231172),(1185,106115288473640),(1187,443777057683087131073410541561476171431961),(1189,38388006891177951707627582),(1190,314474553079750609041344905274),(1191,31131979925116369596727300),(1192,572013784303525958),(1193,37936372719621),(1194,405366852517576750),(1196,101167351906367),(1200,1148544911525994536),(1205,4381498184319708211448209474748469),(1206,571992890495336480),(1209,463926289372356613),(1210,1819489987679658030),(1211,7822144650911939199040),(1215,123709488152729),(1219,46732801024005),(1223,563009882509713444),(1224,100615582834820),(1225,7969898747490334834833),(1226,65289410719603500095029393),(1227,571992890495352870),(1228,436889300727111688),(1229,50583239622709),(1230,68009936535594184767217704),(1231,33854018585810625662386222),(1233,261234068362936324),(1234,563003834994483255),(1236,34088551882790),(1237,486444291267928137),(1238,454892702644117542),(1240,69827377856604),(1241,571992890495377446),(1244,9445602264932790042685),(1245,8855464076159572877366),(1247,633898146676441616215547707565),(1254,218254266122244),(1255,50583239565348),(1256,328801260268757017),(1258,68725651284021),(1260,10133700633),(1261,8412616117598292582454),(1264,689131016531509288),(1271,633893310382813228819611688985),(1276,55617339782623201728381015),(1282,38387896282777701094899777),(1283,30240126844950),(1284,47832446869511),(1289,8523260544995784310824),(1291,436889300593090577),(1292,436884902009708561),(1294,4021795574920730066990),(1296,328789163828887577),(1298,8523395679382079217814),(1299,40133852315653),(1302,572024230469492830),(1304,572019281995890735),(1305,972895730301067411),(1308,17114603713),(1310,60480052568102),(1311,53329065615377),(1314,1144046262788087982),(1315,4685972950911753486394),(1316,1139534414206214216),(1317,139103255052384),(1321,314470019238942623764589297710),(1322,9445872497398072647721),(1324,9445818456958974992544),(1325,563017031214735420),(1328,7969822190145161576581),(1329,972894627433259077),(1332,77380144655277889710121120),(1334,463926292795432998),(1335,56630687752199),(1336,121504558719036),(1337,109408319979558),(1340,1013431976379195542),(1341,569519521424225362099119063190),(1342,4685936917166730846263),(1343,463918595878494230),(1344,123153624596567),(1345,572025879736934494),(1346,76473450434700800018800841),(1348,572025879065534511),(1349,38385424153325907137044505),(1353,65289853400915678338400296),(1358,7969822202790015082632),(1359,572019282331623472),(1361,15053106167432971141196),(1363,56631627399206),(1364,1148524020133732502),(1366,72846304040972138493558920),(1367,110511187443849),(1369,4686036001306335322167),(1371,72846304040972138493051015),(1374,140200082071705),(1379,968358592548855860),(1382,1139534415010627648),(1386,10805780576),(1387,4612194980714644938793),(1389,19345100784849024108929031),(1392,508960089911697440),(1394,118210788769887),(1395,46733808074805),(1396,68725651243061),(1398,558479892791328814),(1399,4612194980714175127593),(1401,69825498669118),(1402,1837530776884428881),(1403,85233956170207278378991634),(1404,155037179535383),(1406,123315119582654135588864081),(1407,34088551882759),(1408,508967237811183693),(1409,141303418986622),(1410,56631425687559),(1413,3173083187703512612868),(1415,972895723387936791),(1416,508942496047636512),(1417,118210050556051),(1418,4575283477620974010444),(1422,3394583760066339667993),(1423,34088551653395),(1424,118210453504183),(1425,116556621946973),(1427,10805780496),(1428,37936842579973),(1429,53332421550148),(1430,572010485097603104),(1436,38386936975519726260879436),(1445,4575080794194916556822),(1446,69822679752751),(1450,35736879570961),(1451,3726625152843020312601),(1453,1148550409084174481),(1454,4685878361574743744575),(1455,311995046039276073617719771182),(1456,84122639843380),(1461,117661972742198),(1462,1787959290313760772),(1464,40134926139417),(1465,118210855485512),(1468,572025879736918076),(1470,5111761499046045117776241871945888),(1472,38388006873149258003284014),(1475,69827176046639),(1477,69825296998447),(1478,27203708975713964955967520),(1479,633898146602546530435076145214),(1481,1040457421293019176),(1482,33853243727977340482420752),(1485,55529028624425),(1486,69825297129531),(1487,4575296993367658446924),(1491,1157494381789184064),(1492,279807697290302658488111005712),(1493,4132358934776217190416),(1494,1040453574210543817),(1496,117661972824128),(1501,572025876515348512),(1502,22542136057861),(1505,436896997912944648),(1508,549710667369639997507639894057),(1509,38388006922709196681609274),(1510,65289927187891973176582196),(1512,572024230469304367),(1513,59380540940324),(1516,3726656680789526233092),(1517,1040455223679312073),(1518,4612194985664661921840),(1520,68726255427661),(1522,463924644199129120),(1524,572024229395554366),(1528,1071984270166909129),(1533,4132570628149905670190),(1536,8892235973168259457064),(1537,999917329071923353),(1539,787368252881775604444546121774),(1541,118210252169382),(1544,56631627014151),(1546,309514329667076999896604573728),(1550,571992889958408224),(1554,1040450275608289415),(1555,972895730502393991),(1557,50583642480708),(1559,10773348953438497865732),(1564,1040453574143418569),(1565,140200014716968),(1567,572025879736991852),(1569,495452588557656105),(1570,1824027674583752780),(1571,1783495277937418316),(1573,56628540219439),(1574,14967038156),(1577,436900845800923153),(1582,486444291670548557),(1583,68726725288027),(1586,968384431072116881),(1591,463924644064911433),(1592,563005485335814217),(1593,98531513046213137300832328),(1594,4132561611055247695909),(1596,3726625152293264719880),(1598,463924641380319239),(1599,255033179546539802132117340164),(1600,56631426162767),(1603,55531511914501),(1605,563017030878896181),(1606,4132561619851005083694),(1610,123708011053128),(1612,2072676),(1614,4575283477620034322478),(1619,69521536635570077278847113),(1620,999917878961954969),(1626,65289410679057909309169796),(1631,40136536694801),(1634,455617247499303311754627047497),(1635,4686035998007666155573),(1636,38387564160312983222321207),(1637,1842020078028251140),(1638,9335065929424181928096),(1643,563003285842878496),(1644,29140413915141),(1645,77380144799411771564171424),(1646,6376087637),(1655,441397847553171511),(1658,8892344059559316553780),(1666,4685909879623900274705),(1667,4686035998007800373303),(1670,68723839262773),(1672,508960090515251217),(1675,572025879736934462),(1680,8781695141207319584934),(1682,571992890495352854),(1683,571992890495377430),(1691,120411020517526),(1692,72846340934460285912645768),(1694,65289410679070554162667655),(1699,37782510954685962402512928),(1700,4362559541),(1701,3557064723),(1702,454896551270400006),(1703,56629546967087),(1706,4612122903329531928601),(1707,572025877454987272),(1708,1144046262788145329),(1709,139101643374664),(1711,88859848212345678522023942),(1717,855785096552431769),(1718,2072660),(1719,2072663),(1721,125351573757993),(1722,2072628),(1724,105007051874342),(1729,1148550411634614491),(1733,572025879535558743),(1736,1736791),(1738,1744996),(1741,572013783632502857),(1742,12839492372788973043793),(1744,114905475432480),(1745,122609573044256),(1746,436884902009765913),(1748,1040449724912705683),(1749,572013781216280623),(1750,117101545537577),(1752,463926291520200745),(1753,8191286718314249896081),(1755,55528894382085),(1758,463901001746030614),(1759,33853944789822183767080976),(1760,463918595274121235),(1761,302088200883787143912926838834),(1762,33539064520742),(1764,106115221610662),(1765,495452590436966473),(1766,495452590638293065),(1767,47832447000584),(1769,139103322218702),(1772,3726683684792017559557),(1773,51682885181459),(1775,3763527634444456624153),(1777,4649011904371877331020),(1788,69825095983126),(1792,51682885427219),(1793,572025879736991845),(1798,571987392802971689),(1799,53332421533776),(1800,62127776063527),(1803,14757823148216879308818),(1806,122060287959187),(1807,123709555400851),(1808,55529364168745),(1811,4685900884520682864686),(1812,4027015221),(1814,53332622811168),(1816,30829305680793252013326340),(1817,454896551404675113),(1818,117662039179350),(1819,1071983720276877513),(1822,1148519072331514009),(1825,21762140573662811898560516),(1827,2140065532221638107142),(1830,60480052158502),(1832,572013781216305199),(1833,55528894382121),(1837,314474552341826793549437788213),(1838,572024230469533775),(1843,463922444504735795),(1846,391847256133115929),(1847,68725986992210),(1848,572025878663061566),(1849,963883583378350217),(1851,454892702644117512),(1852,391853303446970393),(1855,68725852823612),(1856,463904850171043881),(1859,508960090381033489),(1860,29017540449518823783596048),(1861,68723436609589),(1863,3800421132487614603289),(1864,549493036447866899),(1865,14647264289761727758386),(1878,240188478282967622498522669102),(1881,25993934493259411985842180),(1883,436884902143983641),(1889,328789163828871193),(1890,38085295852459622134235194),(1891,1035941177416278183),(1894,4612194981816908029993),(1895,69827377856572),(1896,4685981958111276490793),(1897,15053106176229332672544),(1899,34156176249234388490338350),(1903,563005485268770889),(1904,68723436593188),(1905,572024229798355023),(1909,563005484866117705),(1911,131949717749860),(1913,454917444138770437),(1916,69826370871355),(1920,8389091381),(1927,490945691066671136),(1930,68726725271643),(1931,9445818456958974894273),(1933,572019281995980887),(1936,69825297080373),(1937,1787976884513071108),(1938,4575224926977527496773),(1943,563017031214809165),(1947,3763397025106588131334),(1950,3800421132488487018521),(1955,67627347927078),(1957,558481542260146222),(1958,1157564208629153856),(1960,109412614987874),(1961,56631426015279),(1966,105014568083509),(1967,463922444504342535),(1969,47831507476487),(1972,4575080789796601577508),(1973,62128782958640),(1980,52232909922372),(1981,132506252427473),(1985,1148550411634614455),(1989,68725584339004),(1990,69827377619015),(1991,572025877991931983),(1995,572017632728301606),(1996,1567320846489067599),(1997,508958989997170729),(1998,79171347292193),(2002,563017030140862524),(2003,3173213809135472132100),(2009,9482765964655509372982),(2014,51133398310982),(2016,1639371844329701445),(2017,56630687965263),(2021,4575224925327924543566),(2023,454914145603985449),(2026,17593863954439),(2029,2072790),(2034,101167352086678),(2036,6174711827),(2037,1842040421610922042),(2039,307038449625377209496021475386),(2042,69826370822199),(2044,68726725288021),(2047,563000536124137532),(2050,69825297096763),(2052,1085491219684466881),(2056,68726725247027),(2059,21442154643463),(2062,563012082606710825),(2064,563009333156831302),(2067,67625804152854),(2068,563003284903239712),(2074,4648867770489754763286),(2075,11953940565911451246596),(2076,2535603291679989225608713347948622),(2079,98834371735454046510235724),(2080,122060287959172),(2081,29319882602904070756810756),(2083,9445818456958974992577),(2084,1085491219684565185),(2086,571991791386419252),(2088,1787969185918369801),(2098,1040450275608043655),(2099,38388006895683750760710169),(2103,38388006882170751916015677),(2106,87045352525140980528250889),(2109,247727118711201797),(2113,309514329593267505603159638048),(2114,139652204838999),(2115,139652339761278),(2118,1753300),(2121,4686036000755103023157),(2122,8302021240249244057753),(2127,307043285955912521613572522030),(2129,3542202751401538994252),(2130,1745020),(2132,97926681115942210632744964),(2133,572025878663061551),(2137,4169450601101000327247),(2138,563005483926495240),(2140,123315045791168742759710796),(2144,563017030140936269),(2148,571990141984759834),(2149,436899747228942415),(2154,495452590437032015),(2163,106115288719412),(2167,314474553042834597397223874601),(2168,118210453495860),(2171,79171347095577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2703233 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xace07483830715 0x289c47a83250301 0x12c414b41818566 0x51c21084b10302) (w 0x146405741818d0e 0xf6c0c082111256 0x443228025105e 0x83c41640af904a)) (q (w 0x83e1cd81819066 0x21fc84983191815 0x22dc45481d3003e 0x9400880af041e) (w 0x2094034802a815f 0x7b2015c0af004a 0x83e3438b870df6 0xbc3b585c3030d))) (q (q (w 0x846034820f0736 0x83c14bcf01005d 0x2562159c64500d2 0xacc1aa909305be) (w 0x4401282a90232 0xac15482111152 0x940088645015e 0xdec79b8d788057)) (q (w 0x1b441448a58815f 0x2ba108c56d104e 0xa24780879f05f2 0x209c46f86d10506) (w 0x1a1c0a3856d0022 0x940158421004a 0x60400840af904a 0x1a1c0e740af815e)))) (q (q (q (w 0x353401a83e68303 0x3234147859920a2 0x133414f82a30e7e 0x23ec3438c8b082e) (w 0x39fc50241cf8602 0x1d143d6851f07fe 0x105c0c09093063a 0xc0464588fb099a)) (q (w 0x1a1c0088645015e 0xae015856d004a 0x83c3228099052d 0xac03480250022) (w 0x2be68688248133 0x9ca0c0c0250132 0xc746468e7706b6 0x322c84988fb082e))) (q (q (w 0x60415480990602 0x19140158069041e 0xae01286870022 0x2660158ddf1049) (w 0x20bc419853f0b8d 0x174436e41818596 0xaa4441887f1426 0x264008802b0302)) (q (w 0x74c10d81fe8303 0xa0c16588330ba2 0x2640c088270da2 0x39e415940998022) (w 0x4401580250132 0x26678081ce8057 0x94008802b0c8a 0x222400a887c8057))))) (q (q (q (q (w 0x73e015809c8303 0x9ce45480151179 0x17443148ddf0691 0x20e40e780111066) (w 0x6440f742978056 0x209c2a488308567 0x1dac159801107b6 0x1a45b8804302d6)) (q (w 0x12fc4198839105e 0x191401581cf1cf2 0x10e0088025052e 0x18a47c1804b10c9) (w 0x39e402188331072 0x73c14b802b0022 0x940e782970072 0x142012c0110c8a))) (q (q (w 0x20bc41683db214a 0xdec1a0837e8057 0x237c46182f90bae 0x2ac48088a5022e) (w 0x15b435285a50722 0x20da01cc2830c96 0x94008803902de 0x14bc0fe402b8056)) (q (w 0x27401588268073 0x19e42568bca8057 0x253c1f7858d18e2 0xa2c6d58687144e) (w 0x15d464689b08087 0x2ca46db83eb08ca 0x21140218b6d023e 0x3a2c1458dab0e7e)))) (q (q (q (w 0x24a42d380ac8097 0x1e1c6468f151362 0xf9c1f583b108d2 0x47c0bb8b291b6e) (w 0x10c390884516da 0x36ac78087430e7e 0x12e02580438516 0x11942f682170075)) (q (w 0x235c04b8c451362 0x10b437587291272 0xee78087430e7e 0x1bac82881b90245) (w 0x19d431587430e7e 0x2092055cd4b0542 0xa7c17c83750596 0x18ac49c86750632))) (q (q (w 0x254055803b0c3e 0x191402582830d0e 0x9478081e10022 0x10a01dc82f0056) (w 0x2e3a021c56d0c8a 0x13ec78a85e51ef6 0x235c3db861d0a8e 0x1a1c21687431272)) (q (w 0xa244dc404b8ada 0xc647a98675053e 0x15b4025861f1272 0x10c1418f010da2) (w 0xac01280110076 0x1edc30e804c8057 0x10b43a1893911ae 0x27401588268077)))))) (q (q (q (q (q (w 0x11ec08a81f68057 0xfac1f383b10b5a 0x1edc42290511652 0x37c39f8c7f0f32) (w 0x26cc58f82fb12ea 0xa2c6d5832111be 0x1a9c75b4043997e 0x3dc134858d147a)) (q (w 0x1cec72387290e92 0xc8c75b404b8e7e 0x314025404d88a2 0x40458582fb051e) (w 0x1540908043197e 0x1340b6812700be 0x30446178b048097 0x414409180fb0002))) (q (q (w 0x35b41f640958e52 0x3dc0d9884d0157 0x2540018005051e 0x1cfc37587290e66) (w 0x2aa04ac0250e86 0x19bc3468c6f1f96 0x2c35986af0cda 0x191402580430c3e)) (q (w 0x25401580250022 0x44322804b0086 0x264012802b1a92 0xae00886450056) (w 0x272021c28b043d 0x33443a402b8056 0x25605d80da8097 0x1b6c3bc80552151)))) (q (q (q (w 0x2a202ac7250e56 0x372c2d98a7f006e 0x66415086750cee 0x289c4a740378766) (w 0x2667808dc101e2 0x19d46e580a90b65 0x17c1f380190542 0x17e78083b30002)) (q (w 0xe7c02f8055006d 0x1ac1d98f010132 0x25432280db1b82 0xae01280110056) (w 0xa8c14684511e95 0x5b40c78cd91d86 0x169c487403796e2 0xa7c02ac0b91e96))) (q (q (w 0xdc585828f018a 0x1a415e88e90246 0xde1db8b7102da 0x10b40f685ad1271) (w 0x23a401b8f011756 0x5b40f08069057a 0x401414f403796e2 0x12145828bab0cea)) (q (w 0x17c15a87de80bf 0xdc3cb857305ca 0x48c5b881e102da 0xde03482bd11d2) (w 0x15202fc68d0a8d 0x3d2c1468cd91f4e 0xaf41db87df0246 0x1aba02ac8e900d2))))) (q (q (q (q (w 0x28842d681f700be 0x25d41ac835d0f6e 0xedc1d887df00aa 0xdc03482bd16e2) (w 0xa7c33a8b0480ab 0x2c40f6405f8fbe 0x19e439185a902ee 0x243481b85030ef6)) (q (w 0xba48028cd92146 0x2e47a5861d051a 0x17c01b844b16e2 0x1a409188e9057a) (w 0x1544e88797081a 0x11ec7cc8fe88133 0x12144a989cd2152 0x1cfc3bc87990f56))) (q (q (w 0x32fc6a4897506ba 0x1e5c4e8840d0132 0xdc2258b7100aa 0x48c47482bd00be) (w 0x323478a405580d2 0x1edc30e854707fa 0x1d0c21686b10d5e 0x15418082ff0d0e)) (q (w 0xaf4225803700be 0x274034812311d2 0xac01280110c8a 0x14b41ef850c806f) (w 0x70409889ef0cfa 0x1563228a81174e 0x32343918253063d 0x31d43e78ec31e02)))) (q (q (q (w 0x191402a90211f82 0x36a02ac40d00d6 0x378c7de805513aa 0x3a3c5b885730896) (w 0x3cf420689190a6e 0x2541d987971f86 0x44012802b006e 0xe1431c4011900a)) (q (w 0x1a1c4cc83eb1f1a 0x14fc0e4402588e2 0x3d457f90b50a8a 0x1cfc2b281031412) (w 0x3c0446f818b032a 0xae34381471256 0xde3438e27070d 0x399a02ac61d2171))) (q (q (w 0xecc574829f05e2 0x3ffc1f2405f80d6 0xd2a04ac4650a36 0xc0403582191b36) (w 0x5c403380248133 0x1d0c38e87d3027a 0x6447708e0d0e76 0x2e1c37d89ac804b)) (q (w 0x61c3b540a98d0e 0x2f0c38e90748157 0x2ac6a38bfb0e76 0x1ac855853f1b16) (w 0xc7420b80368163 0xc1c76788fb099a 0x42ac0558742806f 0xaf44aa40bb80d6))))))) (q (q (q (q (q (q (w 0xe340db80d900ce 0x6447708bca80cf 0xe343c380bb00ce 0xecc0358d9b0432) (w 0x21ac71b886e80cf 0x10b205dc86710e2 0x195c57a8af303a2 0x32746228d1104ca)) (q (w 0x1cec3a487450e86 0x193c25d8e86819b 0xeaa06ccba90d66 0x10b406c80f58c1e) (w 0xfec2358f4b11be 0x33ba066c745019a 0x15c43ce84b90f12 0x41ec59487310e6e))) (q (q (w 0x26a457f8e31038a 0xc9446f853b163e 0x3d405c40d98e02 0x33606680d91c52) (w 0x40664e82b70cad 0x40e45a810f1185 0x118c4aa868d180d 0x3274327865104ca)) (q (w 0x45639d87670e92 0x45e19485470d65 0xce4464810f116d 0x45a05dc0bb0206) (w 0x183c08a83fb07fa 0x1eec3b381d10176 0x45606687450e76 0x19e42a384a51c2d)))) (q (q (q (w 0x1cdc39a879d0f6e 0x26a457f81c50e62 0xc947fa843f163e 0x45e347828d0e02) (w 0x2ec30781f9053d 0x33408a828d022e 0x19442358b14819b 0x2d34123868d0a82)) (q (w 0x45630c8147030a 0x29144128b931061 0x191408a88330756 0x45606682250d4a) (w 0x19447b584111219 0x45e30c8b4d048e 0x40a08fc0fb0f71 0x18f452288251726))) (q (q (w 0x1a3435981170176 0x186408a823d0016 0x1a9432280cd044a 0x52c57f83048177) (w 0x33614588df1b6e 0x3b5c081caf50cad 0x9942098e86822b 0x255476b81150b36)) (q (w 0x45639d87490e8a 0x19d408a832915e5 0x1cec7a58767053e 0x76442c8678822b) (w 0x1bc07d8475018a 0x36dc09081270062 0x3140378122827b 0x1633c878f000a))))) (q (q (q (q (w 0x195c2cc85950972 0x5ac2b8857304ca 0x1bd43848747027a 0x36dc3c587530eae) (w 0x174c5f8413d8542 0x23c20b7c86710d6 0x49c027816f0596 0xe3c2cb800482df)) (q (w 0x1bf437b80910836 0x9943a4874f0e9a 0x93c0b7816b0ae2 0x4f423585e90cae) (w 0x20cc802818d15e6 0x36dc14f82a10296 0x33408a828d0d1e 0x4430b860f0176))) (q (q (w 0xa341ce8114800b 0x1405c829f0ce2 0x1600880bb019a 0x482048c3c10541) (w 0x174c69041159faa 0x43c44788a9027b 0x183c41281d3106e 0x4ae09588a882df)) (q (w 0x2ec066816f1065 0x2272002c0050022 0x140ab416f8262 0x1600880bb019a) (w 0x3ea0abc475040d 0x1d8408941878006 0x24cc57987870ce2 0x37620d9c20910aa)))) (q (q (q (w 0x19c433a86ad0ae6 0x45403741b79b6e 0x311c2b986f5024e 0xa7c7f58af48373) (w 0x6e435686710d1a 0x6cc1148655036e 0x18640ab8b010412 0x166425b833a836f)) (q (w 0x193a0e4c4350c9e 0x24320e7c5e918ba 0x73c05d82a10392 0x19bc34686b3022e) (w 0x8f400586710cda 0x2ec0028619036e 0x79445e40058022 0x2ee125812b002a))) (q (q (w 0x134a002c0050139 0x45e1e484e50aae 0x1822002c005104d 0x6de0908127022a) (w 0x193a0e4c68d15e9 0x1d1464e82b915fa 0x3c3c32741cf9df2 0x3d607a81cf08d6)) (q (w 0x20a20e7c1d31049 0x20cc0e7882d027a 0x7242bd413d8c1e 0x2c043a282b90d5a) (w 0x241407a813d1df2 0x9244d940f582da 0x118c0ae41c98642 0x195407b85e90122)))))) (q (q (q (q (q (w 0x16414780c50ca2 0x1bdc0db80fb04c6 0x45409381210dd6 0x30e441440918e52) (w 0x73e4158e3502bb 0x151c1fd8435213d 0x73e29b81cf19ba 0x576415815d1059)) (q (w 0x148c7b5835d1335 0x21640d18cdd0f0e 0x7dc29b81cf02ba 0x1eec0e4813d0122) (w 0x1d143a1873f0f5a 0x24607a88331a92 0x27207ac003023d 0x9ac49940918122))) (q (q (w 0x211c19186551ed6 0x27412c87770c32 0x1600880050122 0x24606680d903a1) (w 0x6f418281951061 0x24ac46f867b0122 0x7c43340cd8516 0x39c57240d990f2)) (q (w 0x22c45a581850792 0x33446f8091112e 0x1b441340918516 0x33604886a5104a) (w 0x22c4443801f10e9 0x20d44198091019a 0x22da048c0050022 0x33644988832012)))) (q (q (q (w 0x22d208fc211105d 0xc141c988810722 0x237c33d8b4b01da 0x47e145811f02de) (w 0x22ec443864b1e2d 0x21c208fc11f112e 0x4f6464888300da 0x45c43f801f10d9)) (q (w 0x47c09e80d9003f 0x20d435280910256 0x24604e80050022 0x21cc2e983c90bed) (w 0x47e44a88c7115e 0x137209ec9d909b5 0x12dc1c083f31b46 0x261c0738b0b018a))) (q (q (w 0x49c0908115009e 0xf242e8813d1056 0x47c419882d1052 0x22e208fc16d120a) (w 0x4f644a88af022e 0x1fdc3fc86cb0851 0x7fc14287f31002 0x59c0b4892b031a)) (q (w 0x6145a6853706c6 0xa7c0d782fb0392 0xa2c19089b305b6 0x5761aa80110552) (w 0x1ffc6a5824110d9 0x39c02789871616 0x17440908127022a 0x6162ab8cda82d3))))) (q (q (q (q (w 0x59c2fb886d1f66 0x20ac1e485d102d2 0x4f441488370cfa 0x4f42e8815d105a) (w 0x14008811f1066 0x3322002c09d0122 0x12dc25c85170ae2 0x1534594907b1656)) (q (w 0x47e5c988688123 0x4f643d806d10d1 0x209c00a806d1049 0x47e08f889e82bb) (w 0x20a2002c0db0009 0x43c41341698022 0x3364043410f905e 0x2b9438040878516))) (q (q (w 0xa7c5a58f4b01ce 0x20cc1458e0d0792 0x140438169000a 0x159c6d940878146) (w 0x6f602b888a8347 0x7267e7867b10dd 0x19c4146839d1fdd 0x394c7e781cf8546)) (q (w 0x68c05288310322 0x1fac08c833d02fe 0x28fc32280151056 0x11542b3816282ff) (w 0x1b2052ce37014a 0x209c00a801102fe 0x29544374163904a 0x724367850f0cf6)))) (q (q (q (w 0x5bc087886510da 0x3672087c67d02c6 0x15ec71685790876 0x3adc33c868d0d52) (w 0x31472981e70f36 0xc40a4828f1a96 0x80c5de8121024e 0x5b40b287ab0ef2)) (q (w 0x5a4002810f0022 0x9e20a4c0871066 0x28cc1ca807f0232 0x20bc3f583c909ca) (w 0x43c0a4882516aa 0x21c002883302d2 0x1b444040058146 0x1441b408790de))) (q (q (w 0x73c4e740059fb6 0x1441b410f8542 0x281c2458dce800b 0x376c35b414981e2) (w 0x2f620b1c53f02da 0x19e441883932086 0x2bfc5f4867b0b52 0x52c05c868f1b8a)) (q (w 0x36ac415829f03a2 0x20e433e80050516 0x18440ba414b802a 0x353c01a83bc82d3) (w 0x11ac22f81b3207e 0x1400881691462 0x21e33d808682eb 0x52c008817502b9)))))))) (q (q (q (q (q (q (q (w 0x35bc41680151072 0x1d6417181128297 0x36f466c843111be 0xb620aec28b1d02) (w 0x1844570812703ce 0xb620bac18f0322 0x2e412a8a3108d6 0x15c4516417f8c22)) (q (w 0x5fc14f899b0ce2 0x43c0c8818f02ea 0x43e002814b1ada 0xa8c1c7828d03e5) (w 0x6446d88e530f86 0x1c087813d010e 0x140a5867d02ba 0x19f400388390022))) (q (q (w 0xd8417d8042810f 0x41ec41c83211a4e 0x251a021c01502da 0xa3c07b858d17ca) (w 0x1ccc0db80fb00b2 0x1bdc37587830e52 0x49c08a87430e7e 0x1340b68d490242)) (q (w 0x140438043097e 0x3f6c00a88390022 0x13600390868087 0x352c2c3410fa14a) (w 0x4f40c88c98827b 0x10c043800502da 0x10c051810e8087 0x21e4524888e8087)))) (q (q (q (w 0x22d2087c583010f 0x1ec433d86df0726 0x33742a383690356 0xb84380883504de) (w 0x3b407486110c3a 0x36ac5a580b91e96 0x12fc043828b11be 0x3da074c10f02de)) (q (w 0x3334436413d8fca 0x61443f414b90ca 0x52c41a806d1e9a 0x3143f4406d810e) (w 0x1cac36d87791282 0x1aca09ec13d0e4a 0x254421c8f4b0016 0x2b4792868f148e))) (q (q (w 0xa7c25b82ed0cf2 0x163414780c51fd2 0x4544c3813d1616 0x428a056c121024e) (w 0x1acc3368c810822 0x2c11e8a310f4a 0x1b4308816908a2 0x2a9a0a5c4bf0d4a)) (q (w 0x52a0aec0351042 0x12fc07480ad02ce 0x4c2056c10f02de 0x292c095806b0cfa) (w 0xe5a056c0ad01d3 0x10b43bc8a5307f6 0x3d1c11e410f8e86 0x428c790412b836a))))) (q (q (q (q (w 0x1d8c3d381131f32 0x104c1cb877b0eea 0x2c2c0628fe9096e 0x48408a8bbd0fca) (w 0xaf40dd411391d2 0x4c6308800100ba 0x43e05c810f15cd 0x43a095c6110255)) (q (w 0x4c409580b91c52 0x23a4352806d0c22 0x19f40b7811302ce 0x1b607484bf015a) (w 0x187c0da800b1f2d 0x6447b48e528017 0x1b6056800b00da 0x12fc03680bb0301))) (q (q (w 0x19b486a406d81d2 0xc844708a530d66 0x357c30e83bc815b 0x1ee433a80b98386) (w 0x1bac001800101f6 0x1cec39887430f06 0x405c2d940bb9a92 0xa3c3748035160a)) (q (w 0x1c9405d80f70cea 0x2ee6a487430dca 0x1cc43a187830171 0x1e043d940b98e76) (w 0x16bc21c8c730a8e 0x1abc359866d0d1a 0x2372074c61f0646 0x1edc25b84a50a8e)))) (q (q (q (w 0x2b43a180190c3a 0x3a4190892b0562 0x352405c40199a92 0x3a405d815d0b1a) (w 0x1b46b6806b0032 0x6600880050086 0x49c4c380310279 0x8c41540b98242)) (q (w 0x3a64178d5b0177 0x2a7c32a84110201 0x18ea07dc25f0c22 0x21446e98a850cf6) (w 0x20a407d88350d96 0x20bc3a18799097e 0x1b40058b551a92 0x5746a586e881f7))) (q (q (w 0x3ec0c8858d1de6 0x2c0748d490e86 0x10c00c8fdb00da 0x229a002c011000a) (w 0x5444c88bd0046 0x2c33e804c8017 0x13600388388033 0x10c00280190962)) (q (w 0x1ab2002c8370022 0x6630f81b51e8e 0x13ac29483a707b9 0x24a432389b08087) (w 0x1e3470b85131c1e 0x6643c880030cf2 0x93410583990e52 0x237c495828b1e02)))))) (q (q (q (q (q (w 0x281a036c687028e 0x2840498b6d0066 0xce46f824d1e02 0xc6db827b1d25) (w 0x82c03687d30066 0xa2c780824d0e76 0x1b6343814711be 0x237c03683990121)) (q (w 0x1b40a28687028e 0x26c2036c0050022 0x235c5798457129a 0x1c240c340919272) (w 0x311c0dc81150242 0x3cbc49481570ae6 0x244216861917a2 0x20b2050cf010d0e))) (q (q (w 0x1b603680e9843a 0x377c29f90ab05c9 0x141cd800500da 0x223400a889880db) (w 0x406036809c81f7 0x377c41c830b1049 0x43e03681011066 0x3552089c007114d)) (q (w 0xc046d28ddf032e 0x140368101021e 0x31f4037809280db 0xa2c6d5858d1b6e) (w 0xdc424d81dc8203 0x21ec3fa82830116 0xda408088310d02 0x59c0b58835028a)))) (q (q (q (w 0x1bc442280c1031a 0x1cfc3a287431256 0x36ac15485a50dca 0x2744148e8b0516) (w 0x1362050c0a10117 0xb2c2c682bb1ea2 0x20c408c84e1067a 0x1a044168825104e)) (q (w 0x1403688290116 0x184c81c408b8022 0x2c8c7378ff9131e 0x3b8c00880a11056) (w 0x1b404580050d0e 0xe6c0c9408b813a 0x35546d280df0452 0x1b4002808b0602))) (q (q (w 0x430412181508117 0x42ac29f839b11ae 0xcb416940a18d0e 0x6fc14587b9065e) (w 0x30605080f1140e 0x16c42bc822717b9 0x1d146af8615098e 0x4c15182a10cea)) (q (w 0x49c08a87391996 0x4067808ed30242 0x4fa087c51b1545 0x12a434485071bb6) (w 0x13dc08141158a72 0x1d1c132810f022a 0x1d143a186e50e2e 0x3844726829e8207))))) (q (q (q (q (w 0x185478085750cba 0xb2c1408b7c8257 0x1a4c41288270fd6 0x40c0958ae905f2) (w 0x3c042f786450ada 0x304080816b02ce 0x406002806d0116 0x40e29e8fc30af5)) (q (w 0xa8426386751abd 0x1e4c23c80130af6 0x1d4c39c834f1996 0x49c28d8513021e) (w 0x4ae081812101de 0x4c6df90110541 0x11b4200413180b2 0x3b140988ccb1c86))) (q (q (w 0x15e42be8539098e 0x3c0405081030256 0x48407580ef024e 0x65433f40eb8182) (w 0x40e08786ed1b2a 0x1cc42d786210e75 0xee446a873d0ce6 0x15c47af8ddb0206)) (q (w 0x30403580a10226 0x25ca060c0eb1e02 0x50c0634103832a 0x40c721806f051e) (w 0x14e426384c10246 0x1c0c3ca406f8776 0x3945ca8479022a 0x284762806f0aee)))) (q (q (q (w 0x3204865406f9e02 0x3046ca858d00de 0x5ac03580a10226 0x44002810101d6) (w 0x65a037c06d0116 0xc046aa8da501be 0x1b404580a100de 0x51c019406d800a)) (q (w 0x1407480338d0e 0x1bc83d80e880df 0x1b240c1804280df 0x44c45488b30087) (w 0x4102005c0fb0016 0x13941e4855701ba 0x1c45e88b317b6 0x6042e9800b0962))) (q (q (w 0x1bc005c06501f6 0x20c2032c01100da 0x20cc4168829014a 0x71407389a90632) (w 0x1cfc00087b90e66 0xa2c0a380331b6e 0x2c78086870d4a 0x14074864502ce)) (q (w 0x1be032801100da 0x22e44680d91125 0x24a2050c0cd1159 0x10dc05a84410886) (w 0x99c13d81611cb6 0x1c843a3867902ee 0x4c00b87db0f36 0x1cfc372820b0006))))))) (q (q (q (q (q (q (w 0xcc6db87450e86 0xa2c46f892b028e 0xe0058f010d0e 0x20b4001801f0115) (w 0x19403788350142 0xe008806d000a 0x21ea005ce1f0489 0x3e341de4017a012)) (q (w 0x1ee43c182af0b6a 0x36ac1f784870002 0x3d40cc40018516 0x1e1415087270e1e) (w 0x3d4c1de86750efe 0x8ec0a88f8d006a 0x30fc2f38d170002 0x5a000c09d0c22))) (q (q (w 0x5e41788290046 0x7e14186d106f5 0x20bc00f81f110f1 0x21144a581670632) (w 0xbe428785150a3a 0x36ac46f81610e7e 0x20b400b8f010516 0x209a00fc001106a)) (q (w 0x20bc4148cdb0da2 0x14dc51e80b902ce 0x187c49c8929045e 0x3c0400b801f0076) (w 0x5e0008835105a 0x3ec0c090091179 0x20d44168017002a 0x1400880030002)))) (q (q (q (w 0x325443c400180da 0x5e64a88268007 0x20ba00fc20d0001 0x1ee419f4033802e) (w 0x3c42d58e51064a 0xd6343828b1cda 0x131c33a87b901ed 0x1ca43a2823b1ea6)) (q (w 0x179c3c584011e02 0x18445418c3f1e5e 0x8643438d171e36 0x20e2019c033006a) (w 0x20a4413828906ee 0xcc0358113105e 0xe001888e8067 0x440008033003d))) (q (q (w 0xefa000c06d000a 0x12a46fc84c901de 0x53200fc3ff0a86 0x1eac00f851f0fc6) (w 0x3b3c15585eb0f06 0xc0426688fb16f2 0x44c1aa8260803f 0x16a00fc01f00d6)) (q (w 0x56418082871a92 0x281200fcd0d003e 0xa7c71386771f1e 0x13343439093063a) (w 0xc0447d8ecf082e 0x120441a4033803e 0xcc41788391066 0x140368001003e))))) (q (q (q (q (w 0x3d7c3ee40338022 0x32340ca89550a86 0x8645448d490546 0xc0447d8ecf082e) (w 0x1b9c41a4035803e 0x275428788291072 0xd4417806b0226 0x1b4008801f0066)) (q (w 0x20b200fc0050002 0xd641580338046 0xa8c2cc84cd0299 0xc043f1828715ce) (w 0x15ac46f886680b7 0xc0401a888d1116 0x4008801f00b6 0x274036882f000a))) (q (q (w 0xcc4144001803e 0x97c1a1401f8022 0x13340c88715109e 0x275428e8d490546) (w 0xd641580338602 0x252c029820f0859 0x3e2c28e819110b6 0x3c0457482a3053e)) (q (w 0x4464a808e80b7 0x8ec4194065800a 0x46426a83ad0792 0x428a036c4e50aae) (w 0x2a0c01d8f2f1f36 0xee78086870c22 0x1b4437800b10e1 0x19432284a30076)))) (q (q (q (w 0x13942b686a500b6 0x7c4158035211a 0x2e00880050002 0x24ac04981e31515) (w 0x2c3de8147006b 0x2e00280010d0e 0x1edc66e86170a8d 0x10b43a188d71272)) (q (w 0x24a479790a28077 0xec12a86190686 0xe78086870006 0xd63de8e0d0069) (w 0x2c44580330006 0x4008856d003e 0xe6c4174003800a 0x7bc370824c8017))) (q (q (w 0x6440548e211a96 0x1a044178a3f1062 0x370a00fcf010016 0xef414780c50476) (w 0x15cc3c089cd0242 0x24a4797853b188e 0x18645e8805d00a6 0x3c04048842d041e)) (q (w 0xce343839d203a 0x2e005801f105e 0x7e56b8aef0731 0x2872005c0350015) (w 0x3b8c6d88bd315e6 0x2a4770802f085a 0x96a01dc6870322 0xe6c01d882b0a32)))))) (q (q (q (q (q (w 0x2c417839b0066 0xc00280110002 0xe0028001006a 0xbc19585ed1795) (w 0x170405487c31dc2 0xc04152400b8322 0x1a0464a8880805f 0x133420b87148067)) (q (w 0xcc18088fb1916 0x3e2005c6870016 0x1e6c74886e900ba 0x1d0c3a2873f1a2e) (w 0x3d8c0178f0102a2 0x3cbc74440338d0e 0x18645e8854500c6 0xcac01984ab034e))) (q (q (w 0x1a1c7b18f01005e 0x5242b6800b203a 0x1400080031b22 0x544738400b8022) (w 0x20bc8558163006a 0x400280030016 0x5a005c09d0007 0x1ac0898d950b82)) (q (w 0x1400080030016 0x143c4ea40178022 0x2c4441c855d05ae 0x1400b80010602) (w 0xc005806b0226 0x20e40218826802f 0x2c00b806b0226 0x4600888290006)))) (q (q (q (w 0x1a04180802d1169 0x2c00080050b82 0x2d6c87b40178022 0x388417c8827105e) (w 0x4400180011072 0x1a044188017106a 0x5e00390848023 0x46001800b0022)) (q (w 0x4400b901d1b29 0x1400080030016 0x2adc3e84001900a 0x13ac1b480791a72) (w 0x36f45878c428007 0x1f841ea40059da2 0x2e1a989910212 0xbba008c92d0001))) (q (q (w 0x4141a940179082 0xbe3688550805b 0xf92008c0111059 0x20ba019cf8d086e) (w 0xc045bc40118022 0xee0968000806b 0x35aa021c17b0001 0x12202dc2cf03a6)) (q (w 0x13b484a4049859e 0xfc1e3840900bb 0x13b40468497155a 0x16c00040638002) (w 0x16c01b886680b7 0xc0403190930632 0x21d202dc011105e 0x20bc02d8063814e))))) (q (q (q (q (w 0x21ca02dc67d0002 0x4417805b014e 0x16c0168b6a80b7 0x16e0088001097e) (w 0x5cc013808f14e1 0x1f644c888870102 0x47449081d306a6 0x441784ed0cfa)) (q (w 0xbc43240278ba2 0x9e000882f004e 0x9c43987d91109 0x178a013c001105e) (w 0x17440e9835300ea 0x9c4518b6b1762 0x403584bf00b6 0x3f44b540278022))) (q (q (w 0x40be84ed0006 0x16e33e84448007 0x1f240d087e70005 0xac43c40038002) (w 0x2015c0270022 0xc0154065805e 0x20bc02d8065110e 0x20d433e80270552)) (q (w 0xae21080da8007 0x3d740ff40658022 0xa0c368821b07ee 0x17440328bb11286) (w 0x12fc01380031146 0x44000882f00d6 0x3b3c05389ba8007 0x1914000882f0602)))) (q (q (q (w 0x4417867d00c6 0x14dc0be8588804f 0x26cc708884708b2 0xc8421088c3053a) (w 0x1a941aa86d5004e 0x20bc276867d0c8a 0x2013c0010022 0x23f41b94063814e)) (q (w 0x21940c48065933a 0x47449084ed00c6 0x32d448540638002 0x250c032406d9286) (w 0x20bc276817d104e 0x423400180270002 0x20e2001c011097e 0x692013c00104fe))) (q (q (w 0x1834204858b02ce 0x21dc6c186c50c52 0x44c27685d1004e 0x3fc43940658002) (w 0x1960008065119e 0x1942408d0d0381 0x1ac00181130cfa 0x1942118011105e)) (q (w 0x1ac00181130cfa 0x21ba032c011105e 0x1be25f804b0442 0x403580a70225) (w 0x204222806e8103 0xc089867d00ca 0x196008882f00d6 0xc035811300c6))))))))) (q (q (q (q (q (q (q (q (w 0x221a031c011105e 0x18c41c8a39010a 0xc089867d00ca 0xe008882f00d6) (w 0x8fc10240638d02 0x2e4c059844f1ce6 0x173416781d30672 0x2a4c00040498092)) (q (w 0x2040c8fd00cb 0x2e19c844f0016 0x2c0248d590fd9 0xb3c0e98339089e) (w 0x16440008b6b023e 0x229a005c0070b9a 0x18c00580070056 0x12fc417806b0006))) (q (q (w 0x66c036402b8022 0x250c04681a109e2 0x222c0a3818a80db 0x25dc5d8868700da) (w 0x2c0158acd02de 0x16440318007114e 0x20bc03584bf0006 0xe41980110002)) (q (w 0x21aa003c99d0101 0x1c2005c001005a 0xf2418a83f50742 0x2e000800b0ba6) (w 0xb3c08681fb026d 0x1fbc0bc82988057 0x41c26b853718a6 0x41943f3802b10ce)))) (q (q (q (w 0xd54000882d09c6 0x2e2d280030016 0x209400080270091 0x2092013c00b097e) (w 0xc2e6802704ba 0x20e2013c00b0b4a 0x74c00082cf1c7a 0xd401b402b904a)) (q (w 0x21bc433804b0602 0x9c015853f06a2 0x169400184bf0002 0x1f5c1b2400b8016) (w 0x2a741028167049e 0x19f441282cf03a6 0x174c000808d09de 0x138c26b400b8016))) (q (q (w 0x2e02d800a804f 0x11bc0398453025d 0x18d40018001023a 0x2c413402b8006) (w 0xa0c581837e805b 0x20d40158828806b 0x237c17c817b006a 0x42942d2800b013a)) (q (w 0xae000802d1286 0x481a80e70e25 0x237c41389430516 0xac000808d09de) (w 0x38f4432402b8016 0xac49088891426 0xd6000811d0016 0xd441289611071))))) (q (q (q (q (w 0xa0c369402b8056 0xc6417c837506f2 0x15b446b88df02f6 0x44a1853f0d4a) (w 0x19f400190a5006b 0x1694005802b104e 0x126094813a806f 0xac29f85c71049)) (q (w 0xdc49085a50006 0x2e000811d0016 0x20b4015c4e304f9 0x401689430016) (w 0x13bc0bd80488017 0x42748926805b 0x13a46268bac806f 0x174c1e4841d0002))) (q (q (w 0x12602884e9011a 0x95a02dc00b2119 0x18e2748107078a 0xc005804900b5) (w 0x220a005c0010b4a 0x353c11c40499a1a 0x6fc11a8c4b097a 0x2c419405b8516)) (q (w 0x2ca40d483e480db 0xdd479186c70502 0xbe4126903506f2 0x44a183550516) (w 0x237c41c83450086 0x20a403683b300b6 0x18d417089a280e3 0x9b413b8ba70426)))) (q (q (q (w 0x40d41ba837901e6 0x250c1aa828b05f2 0x16c53788df0002 0xecc1a2800102f6) (w 0x1b4038889711a2 0x1a02dc0d50cfa 0x20bc0c4800789da 0x3544a1805b00e3)) (q (w 0x232202dc09d0002 0xb2024c00b0092 0x23406a802d9286 0x19202dc00100b6) (w 0x1ce0008a9d00ea 0x23948138a5b06f9 0xa3472340758766 0x8cc03a8b05053e))) (q (q (w 0x16346e68a6d18e2 0x17a03ac3011052 0x1d441483b3012a 0x16c413806d0602) (w 0x4053882480bf 0x17e02d805f105e 0x19f44688c3b0001 0x206053882e80eb)) (q (w 0x16c02f80750095 0x4744908abc80bf 0x402d888910ca 0x16e02d882480eb) (w 0xc0460a851b1719 0x15ec2308b26810b 0x59c66b80850a7a 0x416784ef00e6)))))) (q (q (q (q (q (w 0x17c03a808100e7 0x17e852800100b6 0x455481050001 0x27402f805b1072) (w 0x21940e3887880b7 0x255202fcd8b1106 0x2e7443382191b36 0x430402f8d0700da)) (q (w 0x1a1c005853f2156 0x2acc43c405f80b6 0x105c59c407590ca 0xc0476788fb11ae) (w 0x1d425880858642 0x264433408b8006 0x17c00180750116 0x1114443400380b6))) (q (q (w 0xe33e80030096 0x1cf43988d9b0ea9 0x24a41d9861d071a 0x14fc01a887110ce) (w 0x19f402d80710016 0xd600080031286 0x20ba02fc53f14f9 0x225c0bd805f000e)) (q (w 0x250c01a822b0096 0x16c00580010006 0x1c5c57b40038cfa 0x121c771809720de) (w 0x12470088df0e02 0x14fc34386b11b16 0x2e7404b88fa800f 0x1c43888650602)))) (q (q (q (w 0x2c29f8d8b2182 0x209a003c6870cfa 0x16c00384b1010a 0x5f402e814e806b) (w 0x23ec01f84970a1e 0x2194037830110e6 0x16c003882f006a 0x4001868109de)) (q (w 0x4001808d005a 0x33144144003a14a 0x20400082cf000f 0x4001805b00da) (w 0x2040398826805b 0xb60008003005a 0x4167800700d9 0x244c88214800f))) (q (q (w 0x27e441a83691802 0x1c277808d1066 0xb43ec882f0a7e 0xc167805b0016) (w 0x423441690a50002 0x429405788268007 0x67c75688de800f 0x36ac056861d1056)) (q (w 0x1441ed8001023a 0xc19084bf0516 0x209400580071066 0x209c00184bf013a) (w 0x1e00184bf0022 0x142004c03b0005 0x250c00180090056 0x20da008c001000e))))) (q (q (q (q (w 0x20ba015c82f089a 0x32c071402d89ce 0x155c4818045003a 0x25fc49b827d020e) (w 0x250c001800b105e 0x24016800102f6 0x1c00880030002 0x20d424681ca800f)) (q (w 0x2c419830f00c6 0x427482cf002a 0x300a004c003000e 0x138c03281d702aa) (w 0x434167800b00a2 0x460018001000e 0x1c086800b194d 0x20ba005c0030002))) (q (q (w 0xdb200ec0090022 0x1c00e800b15aa 0x2400880030002 0x40048011005a) (w 0xdac41940038006 0x1e0018825104e 0xfc2004c4bf013a 0x4dc07180211b42)) (q (w 0xc0ef813902ce 0x14dc1e48da909b6 0x41c0048001144a 0x36a400340098002) (w 0x240418077001e 0x2424401400b8002 0x2c46582010302 0x20c03b800f1b52)))) (q (q (q (w 0x4004804f0112 0x260018015097e 0x22dc4918b9b1169 0x21fc4d9836b035e) (w 0x12fc004886d04e6 0x341459340098006 0x2c9a005c0030002 0x14dc005886718a6)) (q (w 0x41943f38027026a 0x2e00081070002 0x59c2bc8a6307cd 0x4d429b83ad009e) (w 0x1f9c01384d9026e 0x21e4083800120ca 0xc0ef80010016 0x241168009000e))) (q (q (w 0x8b2003c0151072 0x1c004c4e309d2 0x2002003c001105e 0x1f5c50c87fb0b82) (w 0x309c3f3867d18ca 0x2e00080030d02 0xc76381111b59 0x14dc086809b09b2)) (q (w 0x2e00580011806 0x2302008cb270001 0x644127825f137e 0x16e42dd81eb03da) (w 0x84c0ad82c3035e 0x7540018b13019e 0x1faa00ec001021a 0x13c00e800f024a))))))) (q (q (q (q (q (q (w 0x1f5c50c80110266 0x34dc33e86810dae 0x540058c250fce 0x43426c8c030006) (w 0x2e41380070002 0x15ec3c384610fd5 0x594622882b165a 0xc08689931f3a)) (q (w 0x4600080630816 0x1f3c0d685f31ae5 0x6414a8745106a 0xeb44158cc71066) (w 0x5465484d90a6e 0x35242058001021a 0x1c00080630006 0x3e746d040198016))) (q (q (w 0x38c014807f07e2 0x2abc29b80630022 0x646d483c9144a 0x2c0008007021a) (w 0x20bc005822d104e 0x2400040078146 0x4496882f000e 0x18440028002800f)) (q (w 0x261af8002800b 0x2e0018b9b1061 0x5400181ad00c5 0x2094005800109d2) (w 0x13a400288328017 0x2c41288350002 0xf2005c0370146 0xf1400582cd132a)))) (q (q (q (w 0x4274810702f6 0x1a04004400b800e 0x2c11640098cfa 0x24000802b0023) (w 0x9c445b4009800e 0x2c13a88ba802b 0x6600084e309ce 0x10244d8840b1919)) (q (w 0x1d142b38561021e 0x3b8c18c832514f6 0x38340058e811736 0x5ec08386870006) (w 0x5c200ec0070002 0x744194021942e 0x29ec2ab80be8053 0x2c7408b9b0632))) (q (q (w 0x40bd81070006 0x22da016c029000e 0x1c014802d2092 0x7413840298c8a) (w 0x102c02a40358016 0x155c6268929113a 0xc9453d87450a6e 0x2c7408b9b0632)) (q (w 0x5ec08380031c1a 0x20cc01bc0070002 0xa63228029006a 0x32347e080212051) (w 0x1c843e3810f1362 0x2e6c3a186e50e8a 0x9c402b80bd0156 0xd54000811d037a))))) (q (q (q (q (w 0xc706800b000e 0x3e3430e8c428043 0x213c87740358006 0x22dc7408325006a) (w 0x139c2718021113a 0x19140008e0d0052 0x2605180030012 0xc5cd80051ddd)) (q (w 0xda014c0091066 0x20cc002801d005a 0x19ec44f40058052 0xc5cd800b00ae) (w 0x1c00084e30056 0x2c00a40198032 0x2e00084e309ce 0x121c01082f31459))) (q (q (w 0x3a0419287450d0e 0x1dba00ac0031c1a 0x22e4427861102be 0xd400a8915113a) (w 0x2c7408019064a 0x383400284e709c6 0xc00484bf0002 0x38ca002c8250146)) (q (w 0x19f434088c31e96 0x41c01385370e02 0xc00383551c1a 0x19f412540098002) (w 0x92004c4bf0012 0x4744188b73203a 0x400383550006 0x41c26c8681013a)))) (q (q (q (w 0x142d284bf0012 0x20ba002c00109c6 0x440008005125a 0x2094000892d105e) (w 0x1c1668b20800b 0x20b4002c0050002 0x267108002800f 0x2e0018b9b1b29)) (q (w 0x2c2008c02f1069 0xc000811d00ce 0x2e0058824802b 0x1600580052119) (w 0x42946ca85c10005 0x5600a80068017 0x2d7c339853d2165 0x2bbc7668ee10b3a))) (q (q (w 0xc0c8801f0bce 0x3a00cc46f000e 0x34c54e8d3d0106 0x5ec00ec4ef059a) (w 0x209c00080051052 0x2c0c534401f8016 0x6417c8835002a 0x10c34088310012)) (q (w 0x429441382cd003e 0x2c0028001105e 0x2400888268013 0x182008c0010016) (w 0x441d288391e02 0x4294413801d1052 0x400580090f46 0xc00380050552)))))) (q (q (q (q (q (w 0x6003806b1056 0x1a12001c5371791 0x434140058002 0x26000854e800f) (w 0x209a005c00106dd 0x132a008c0010082 0x1ea00ac0f10536 0xc46b40198002)) (q (w 0x184413440038642 0x1d3c09381c500b2 0x311c6228733139a 0x2bb43808ff51b8a) (w 0x7600085190a2e 0x15e42be85411639 0x2d34076801d003f 0x25b40908361163e))) (q (q (w 0x439a00ec16d0642 0x415340218002 0x9e00080d0804b 0x35d2014c0010605) (w 0x4186402b8002 0xbe0008aec805b 0x2b1a00dc0010035 0x45e640358002)) (q (w 0xee0008cf4806f 0x419a01ec0012099 0x45c0403f8002 0x10e0008b608083) (w 0x43c2022c00102a5 0x416440498002 0x13e0008ada8097 0xb42028c00105a9)))) (q (q (q (w 0x400640558002 0x15e00082c6801b 0x27a02cc0010339 0x406b405b8002) (w 0x17e000810a80bb 0x176a030c0010235 0x139c00b40018002 0xbf411140178d96)) (q (w 0x18e18388d71272 0x24a2004c0550011 0x147428a890d133e 0x3492020c04100ab) (w 0xbf4864871915f2 0x1964aa84010522 0x20aa033c087112d 0x1c418406d800a))) (q (q (w 0x1c6015883680df 0x146434d8be903e9 0x1b419080710d0e 0x2f844a54073904a) (w 0x1cc41740759dd6 0x6c00e882480e7 0x1b4039882f000e 0x13c4e6401b904e)) (q (w 0x23ec5f0803d188e 0xf458f401d990e 0xba00ec8fb003a 0xd845ce88d71716) (w 0x46415f831906c6 0x10c09b402f801a 0x15c08684e9011a 0x164109404380c2))))) (q (q (q (q (w 0x9c01a802505ea 0x732007c05d001e 0xbe401688370a56 0x402d8043001e) (w 0x1a9402b8061100a 0x2012007c0070962 0xb02012c02f0096 0x16c2748a2503b6)) (q (w 0x9429b88050096 0xbf484140278232 0x1c2588519039a 0x9c012854100e2) (w 0x1a940078c1d165a 0x14ac00f400f801a 0x1b4258800f0056 0x12da007c01b001a))) (q (q (w 0x48425380c30662 0x7b40f48053139a 0x209c007882e8037 0x7e005800f905a) (w 0x3e9400e803d11ad 0x20dc41886870a32 0x3c015800706aa 0x209200ec06d003e)) (q (w 0x20bc007801d0092 0x1d744d28028801f 0x140c7bc8b6d0b26 0xf446b894b0526) (w 0x1a1c47d8c870d36 0x3c416401d97c2 0xd1a00fc0db001f 0x14fc34390c12156)))) (q (q (q (w 0x940068824804b 0x7c413800f1a0e 0x22fc0e98dc8804b 0x2282013c0070042) (w 0x14fc0138edf0b8e 0x181a013c021198a 0x188c01f87d3216a 0x24a46ab889f046e)) (q (w 0x9c03488d700d6 0x2dac0108045198a 0x54003853f097e 0x3c002801f0016) (w 0x317c2ef400b804a 0x1a1c29f8e5d16f2 0x2c007806f0bce 0x2782005c82f003e))) (q (q (w 0x41c01b813914c2 0x2c273805102fa 0x2c00b8834801f 0x564168837100a) (w 0x20b200bc31900e9 0xc4759400f801e 0x7b40f489970026 0x18c11882510362)) (q (w 0xe00a83210006 0x18c29b85a5008d 0x16c160831911ae 0x4340258c1d0002) (w 0x209400584e7001a 0x5400584e70006 0x44402882d001e 0x2f848514001900a)))))))) (q (q (q (q (q (w 0x235c21f800b0ada 0xe190806f1272 0x19e426a82ad14e5 0x194064850301ce) (w 0x163454480b71052 0x24e446b843f0a6e 0x137c03783210d0e 0x4001882b0046)) (q (w 0x39c53c400f8016 0xc415800f0462 0xc8400588d70a6e 0x2ec005400380e2) (w 0x1e402f8fe4801f 0x15c2ab81191c3a 0x2c2728369104a 0x2c0a088688023))) (q (q (w 0x3bac0198b5c8027 0x15b443389db00ea 0x1e0038be10016 0x46415f80171051) (w 0x44036800700ae 0x1c4037800b0ada 0x14544a040118006 0x565f0855b1796)) (q (w 0x155c08c84d516e6 0x2eec60e8bbd0e86 0x13940078825001a 0x222a007c00b07b6) (w 0x2c009856b0032 0x2d5c41440138002 0xd5c41e8017886e 0xc6460581af0036)))) (q (q (q (w 0x1d0c39f801500c6 0x345dd8c1d177a 0x3c0098be1000e 0xc03780010022) (w 0x209a001c0710d0e 0x1e00580032012 0x296448085570071 0x192c2b6816f09be)) (q (w 0x30ac5cf400d8016 0x384429850f1356 0x1a45ab8c7908b2 0xe24413807d0012) (w 0x15b43258067001a 0x1bc00180010016 0xc945e5400d800e 0x2dc005856d1296))) (q (q (w 0x411c415400f8d0e 0x2c00188270da2 0x2600488788023 0xc9c019800f0081) (w 0x2403a83891dd6 0x26037800b0ada 0x3c193801700a9 0x15b400e85151296)) (q (w 0x1bc0008be10016 0x1c00680110012 0xc41340018006 0xa2401d88248007) (w 0x4005856d0006 0x4232000c835105a 0x4001c4bf000a 0x1844701806e8003))))) (q (q (w 0x2a003c0710002 0x20a2004c833022e 0x4004806d0752 0x20b4038800700de) (w 0x1402640018006 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h22 h28 h44 h52 h58 h59 h60 h64 h78 h79 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2703233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3916,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2795⟩,⟨⟨Z181,Z4071,Z181,Z181⟩,Z1225,Z2043,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z542,Z1513,(R u37 Z2284 37),Z3384⟩,⟨(R u79 Z812 79),Z1712,Z2482,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3943 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),(R u101 Z1934 101),Z2825⟩,⟨⟨(R u79 Z331 79),Z4117,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2060,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1560,(R Z2352 u14 14),Z3473⟩,⟨Z922,Z1753,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3704⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4022,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R u37 Z1973 37),(R Z2856 u117 117)⟩,⟨⟨(R u1 Z417 1),Z4144,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1391 u89 89) u123 123),Z2181,Z3293⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1587 79),Z2390,Z3522⟩,⟨Z956,(R Z1789 u33 33),(R Z2643 u113 113),Z3769⟩⟩,⟨⟨⟨Z157,Z4048,Z157,Z157⟩,Z1201,Z2020,Z2906⟩,⟨(R Z508 u78 78),Z1447,Z2251,Z3321⟩,⟨(R u79 Z773 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2421 79),Z3603⟩,⟨Z990,Z1825,(R Z2698 u124 124),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3923,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2802 u117 117)⟩,⟨⟨Z185,Z4078,Z185,Z185⟩,Z1231,Z2047,(R u57 Z3111 57)⟩,⟨Z546,Z1527,(R u101 Z2304 101),Z3425⟩,⟨Z822,Z1726,Z2486,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3949 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),(R u101 Z1938 101),Z2837⟩,⟨⟨(R u79 Z344 79),Z4124,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1341,(R u57 Z2076 57),Z3227⟩,⟨Z592,(R Z1574 u15 15),Z2356,Z3491⟩,⟨Z926,(R Z1760 u97 97),Z2607,Z3746⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),(R u101 Z1986 101),Z2863⟩,⟨⟨(R u65 Z434 65),Z4152,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1423,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3300⟩,⟨(R u79 Z660 79),Z1592,(R Z2406 u15 15),Z3546⟩,⟨(R Z962 u17 17),Z1799,Z2674,Z3811⟩⟩,⟨⟨⟨Z161,Z4054,Z161,Z161⟩,(R Z1205 u22 22),Z2024,Z2910⟩,⟨Z515,(R u21 Z1456 21),Z2258,Z3325⟩,⟨Z794,Z1636,(R u79 Z2427 79),Z3610⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2765,Z3895⟩⟩⟩,⟨⟨⟨⟨Z35,Z3929,Z35,Z35⟩,(R u85 Z1066 85),(R u37 Z1908 37),Z2811⟩,⟨⟨(R (R (R Z268 u5 5) u14 14) u22 22),Z4106,(R (R (R Z268 u5 5) u14 14) u22 22),(R (R (R Z268 u5 5) u14 14) u22 22)⟩,(R u57 Z1248 57),Z2051,(R Z3129 u53 53)⟩,⟨(R u79 Z551 79),Z1539,Z2330,Z3441⟩,⟨Z898,Z1730,Z2541,Z3670⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3953 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1141 21),Z1958,Z2841⟩,⟨⟨Z373,Z4131,Z373,Z373⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2117,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z612,(R Z1578 u15 15),Z2369,Z3500⟩,⟨Z941,Z1771,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨Z148,Z4035,Z148,Z148⟩,Z1187,(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z488,Z4167,Z488,Z488⟩,Z1431,Z2203,Z3310⟩,⟨(R u79 Z756 79),(R u79 Z1598 79),(R u79 Z2412 79),Z3551⟩,⟨Z970,Z1809,Z2680,Z3818⟩⟩,⟨⟨⟨Z172,Z4058,Z172,Z172⟩,Z1216,Z2029,(R u57 Z2925 57)⟩,⟨Z522,(R Z1470 u157 157),Z2267,Z3351⟩,⟨(R (R Z798 u14 14) u15 15),Z1648,Z2439,Z3632⟩,⟨Z1017,Z1866,(R (R Z2776 u22 22) u53 53),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3933,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R u37 Z1914 37),Z2815⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4113,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1288,Z2055,Z3178⟩,⟨(R u79 Z557 79),Z1553,Z2341,Z3449⟩,⟨(R (R Z906 u17 17) u22 22),(R Z1737 u33 33),Z2560,Z3694⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3960 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1154 u151 151),(R u37 Z1969 37),Z2852⟩,⟨⟨Z400,Z4137,Z400,Z400⟩,Z1375,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R Z3260 u123 123) u125 125)⟩,⟨Z616,Z1583,Z2383,Z3506⟩,⟨Z945,Z1782,Z2630,Z3756⟩⟩,⟨⟨⟨Z152,Z4041,Z152,Z152⟩,Z1191,Z2011,Z2889⟩,⟨Z500,(R Z1442 u124 124),(R (R Z2220 u105 105) u123 123),(R Z3316 u124 124)⟩,⟨(R u79 Z764 79),Z1609,Z2416,Z3598⟩,⟨(R Z983 u81 81),(R Z1817 u97 97),Z2689,Z3824⟩⟩,⟨⟨⟨Z177,Z4067,Z177,Z177⟩,Z1220,Z2034,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z534 u15 15),Z1500,(R Z2275 u124 124),Z3359⟩,⟨(R u79 Z808 79),Z1655,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3639⟩,⟨Z1027,Z1870,Z2791,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3917,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1039,(R u101 Z1889 101),Z2796⟩,⟨⟨Z182,Z4072,Z182,Z182⟩,Z1226,Z2044,(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u79 Z543 79),(R (R Z1521 u14 14) u22 22),(R u37 Z2287 37),Z3386⟩,⟨(R u79 Z813 79),Z1723,Z2483,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3944 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,(R u101 Z1935 101),(R Z2829 u53 53)⟩,⟨⟨(R u79 Z334 79),Z4120,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u57 Z2067 57),(R Z3208 u125 125)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1562,(R Z2353 u14 14),Z3475⟩,⟨Z923,Z1754,(R Z2590 u113 113),Z3742⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),(R u37 Z1974 37),(R Z2858 u117 117)⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1393 u89 89) u123 123),Z2183,Z3294⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1588,Z2394,Z3524⟩,⟨(R Z957 u17 17),(R Z1791 u33 33),(R (R Z2644 u113 113) u123 123),Z3773⟩⟩,⟨⟨⟨Z158,Z4049,Z158,Z158⟩,Z1202,Z2021,Z2907⟩,⟨(R Z510 u78 78),(R u21 Z1449 21),Z2253,Z3322⟩,⟨(R u79 Z775 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2424 79),Z3604⟩,⟨Z992,Z1831,(R Z2699 u124 124),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3924,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u22 22) u53 53),Z1905,(R Z2803 u117 117)⟩,⟨⟨Z186,Z4103,Z186,Z186⟩,(R u57 Z1239 57),Z2048,(R u57 Z3112 57)⟩,⟨Z547,Z1530,(R u101 Z2311 101),Z3427⟩,⟨Z823,Z1727,Z2487,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3950 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1132 21),(R u101 Z1940 101),Z2838⟩,⟨⟨(R Z349 u69 69),Z4125,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1353,(R u57 Z2080 57),Z3231⟩,⟨Z597,Z1575,Z2358,Z3495⟩,⟨Z928,(R Z1763 u97 97),Z2610,Z3747⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),(R u101 Z1987 101),Z2869⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1425,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3304⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1595 79),(R Z2408 u15 15),Z3547⟩,⟨Z967,Z1800,Z2676,Z3813⟩⟩,⟨⟨⟨Z162,Z4055,Z162,Z162⟩,(R Z1206 u22 22),Z2025,Z2911⟩,⟨Z516,(R u21 Z1458 21),Z2260,Z3326⟩,⟨Z795,Z1637,(R u79 Z2428 79),Z3611⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2767,(R (R Z3896 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3930,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1910 37),Z2812⟩,⟨⟨(R (R (R Z271 u5 5) u14 14) u22 22),Z4107,(R (R (R Z271 u5 5) u14 14) u22 22),(R (R (R Z271 u5 5) u14 14) u22 22)⟩,(R u57 Z1251 57),Z2052,Z3158⟩,⟨Z554,Z1541,Z2332,Z3443⟩,⟨Z899,Z1732,Z2547,Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3954 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),(R u37 Z1959 37),Z2849⟩,⟨⟨(R Z375 u136 136),Z4132,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z613,(R Z1579 u15 15),(R Z2377 u78 78),Z3501⟩,⟨Z942,Z1773,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3753⟩⟩,⟨⟨⟨Z149,Z4038,Z149,Z149⟩,Z1188,(R u101 Z1998 101),(R (R Z2882 u52 52) u184 184)⟩,⟨Z489,Z1432,(R (R Z2217 u105 105) u123 123),(R Z3311 u124 124)⟩,⟨(R u79 Z757 79),(R u79 Z1599 79),Z2413,Z3557⟩,⟨Z971,Z1811,Z2683,Z3820⟩⟩,⟨⟨⟨Z174,Z4061,Z174,Z174⟩,Z1217,Z2030,(R u57 Z2926 57)⟩,⟨Z528,(R u85 Z1475 85),(R Z2270 u124 124),Z3352⟩,⟨(R (R Z799 u14 14) u15 15),Z1652,Z2444,Z3633⟩,⟨Z1020,Z1867,(R (R Z2777 u22 22) u53 53),Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3936,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u85 Z1107 85),(R Z1931 u166 166),Z2816⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4114,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1293,Z2056,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z558,Z1554,Z2343,Z3469⟩,⟨(R (R Z908 u17 17) u22 22),Z1749,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3697⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4017,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R u37 Z1970 37),(R Z2853 u117 117)⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,(R Z1388 u89 89),Z2161,(R Z3261 u125 125)⟩,⟨Z617,Z1584,Z2385,Z3517⟩,⟨Z946,Z1785,Z2639,Z3757⟩⟩,⟨⟨⟨Z154,Z4042,Z154,Z154⟩,Z1192,Z2016,Z2893⟩,⟨Z501,(R Z1443 u124 124),(R Z2221 u123 123),Z3317⟩,⟨(R u79 Z766 79),Z1614,(R u79 Z2417 79),Z3599⟩,⟨(R Z985 u81 81),Z1818,Z2692,Z3825⟩⟩,⟨⟨⟨Z178,Z4068,Z178,Z178⟩,Z1221,Z2035,(R u122 (R u121 Z2977 121) 122)⟩,⟨(R Z538 u15 15),Z1501,Z2276,Z3372⟩,⟨(R u79 Z809 79),Z1656,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩,⟨Z1029,(R u37 Z1873 37),Z2792,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3918 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1040,(R u101 Z1891 101),Z2797⟩,⟨⟨Z183,Z4075,Z183,Z183⟩,Z1227,Z2045,(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u79 Z544 79),(R (R Z1524 u14 14) u22 22),(R u37 Z2290 37),Z3422⟩,⟨Z820,Z1724,Z2484,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3945 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u101 Z1936 101),(R Z2830 u53 53)⟩,⟨⟨(R u79 Z335 79),Z4122,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1331,(R u57 Z2070 57),Z3211⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1566,(R Z2354 u14 14),Z3488⟩,⟨Z924,Z1756,Z2594,Z3743⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R Z1983 u167 167),Z2859⟩,⟨⟨(R u1 Z421 1),Z4147,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1421,Z2185,Z3298⟩,⟨(R u79 Z656 79),(R u79 Z1589 79),Z2399,Z3525⟩,⟨(R Z959 u17 17),Z1796,(R Z2645 u123 123),Z3774⟩⟩,⟨⟨⟨Z159,Z4050,Z159,Z159⟩,(R Z1203 u22 22),Z2022,Z2908⟩,⟨(R Z511 u78 78),(R u21 Z1452 21),Z2254,Z3323⟩,⟨(R u79 Z776 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2425,Z3606⟩,⟨Z995,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2753,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1906 37),(R Z2804 u117 117)⟩,⟨⟨Z187,Z4104,Z187,Z187⟩,(R u57 Z1242 57),Z2049,(R u57 Z3117 57)⟩,⟨Z548,Z1533,(R (R Z2325 u105 105) u125 125),Z3428⟩,⟨Z883,Z1728,(R u57 Z2490 57),Z3666⟩⟩,⟨⟨⟨Z87,(R (R Z3951 u14 14) u78 78),Z87,Z87⟩,(R u21 Z1133 21),(R u101 Z1941 101),Z2839⟩,⟨⟨Z353,Z4126,Z353,Z353⟩,Z1355,(R u57 Z2083 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z600,(R Z1576 u15 15),Z2366,Z3496⟩,⟨(R Z930 u81 81),Z1765,Z2613,Z3749⟩⟩,⟨⟨⟨Z139,Z4033,Z139,Z139⟩,Z1180,(R u101 Z1995 101),Z2875⟩,⟨⟨(R u65 Z443 65),Z4163,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1426,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3305⟩,⟨(R u79 Z751 79),(R u79 Z1596 79),Z2409,Z3548⟩,⟨Z968,Z1801,Z2677,Z3816⟩⟩,⟨⟨⟨Z163,Z4056,Z163,Z163⟩,Z1213,Z2026,(R u57 Z2923 57)⟩,⟨Z520,(R u21 Z1461 21),Z2262,Z3327⟩,⟨Z796,Z1646,Z2435,Z3612⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1850,Z2770,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3931,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u37 Z1911 37),Z2813⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z4110,(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,(R u57 Z1254 57),Z2053,Z3166⟩,⟨(R u79 Z555 79),Z1544,Z2335,Z3446⟩,⟨Z903,(R Z1734 u33 33),Z2548,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3957 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1143 21),(R u37 Z1960 37),Z2850⟩,⟨⟨(R Z376 u136 136),Z4133,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u125 125)⟩,⟨Z614,Z1580,(R Z2380 u78 78),Z3503⟩,⟨Z943,Z1774,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨Z150,Z4039,Z150,Z150⟩,Z1189,(R u101 Z2000 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z495,Z1434,(R Z2218 u105 105),(R Z3312 u124 124)⟩,⟨(R u79 Z760 79),Z1606,Z2414,Z3560⟩,⟨Z980,(R Z1813 u97 97),Z2685,Z3821⟩⟩,⟨⟨⟨Z175,Z4063,Z175,Z175⟩,Z1218,Z2031,(R u57 Z2927 57)⟩,⟨Z532,(R u85 Z1487 85),(R Z2272 u124 124),Z3353⟩,⟨(R (R Z800 u14 14) u15 15),Z1653,Z2450,Z3635⟩,⟨Z1023,Z1868,(R (R Z2778 u22 22) u53 53),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3938,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),(R u101 Z1932 101),Z2823⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4115,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2057,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z565,Z1557,Z2346,Z3470⟩,⟨Z920,Z1750,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3701⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1158 85),(R u37 Z1971 37),(R Z2854 u117 117)⟩,⟨⟨Z404,Z4140,Z404,Z404⟩,(R (R Z1389 u89 89) u123 123),(R Z2165 u105 105),(R (R Z3263 u123 123) u125 125)⟩,⟨Z618,(R u79 Z1585 79),Z2387,Z3519⟩,⟨Z953,(R Z1787 u33 33),(R (R Z2641 u113 113) u123 123),Z3765⟩⟩,⟨⟨⟨Z155,Z4043,Z155,Z155⟩,Z1199,Z2017,Z2896⟩,⟨Z505,(R Z1444 u124 124),(R (R Z2222 u105 105) u123 123),Z3318⟩,⟨(R u79 Z771 79),Z1620,(R u79 Z2418 79),Z3601⟩,⟨(R Z988 u81 81),Z1819,(R Z2694 u124 124),Z3854⟩⟩,⟨⟨⟨Z179,Z4069,Z179,Z179⟩,Z1222,Z2036,(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u79 Z539 79),Z1504,(R u37 Z2278 37),Z3373⟩,⟨(R u79 Z810 79),Z1657,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3642⟩,⟨Z1036,(R u37 Z1875 37),Z2793,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3922,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1041,(R u101 Z1895 101),(R Z2801 u117 117)⟩,⟨⟨Z184,Z4077,Z184,Z184⟩,Z1228,Z2046,(R u57 Z3106 57)⟩,⟨(R u79 Z545 79),(R (R Z1525 u14 14) u22 22),(R Z2299 u173 173),Z3424⟩,⟨Z821,Z1725,Z2485,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3946 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u101 Z1937 101),(R Z2832 u53 53)⟩,⟨⟨(R u79 Z343 79),Z4123,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1335 u89 89),(R u57 Z2074 57),Z3226⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1571,(R Z2355 u14 14),Z3489⟩,⟨Z925,(R Z1759 u97 97),Z2606,Z3745⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1169 85),(R u101 Z1985 101),Z2862⟩,⟨⟨(R (R Z429 u10 10) u137 137),Z4150,(R (R Z429 u10 10) u137 137),(R (R Z429 u10 10) u137 137)⟩,Z1422,Z2188,Z3299⟩,⟨(R u79 Z657 79),(R u79 Z1591 79),(R Z2404 u15 15),Z3545⟩,⟨(R Z960 u17 17),Z1797,(R (R Z2646 u113 113) u123 123),Z3810⟩⟩,⟨⟨⟨Z160,Z4053,Z160,Z160⟩,(R Z1204 u22 22),Z2023,Z2909⟩,⟨Z512,(R u21 Z1455 21),Z2256,Z3324⟩,⟨Z777,Z1635,(R u79 Z2426 79),Z3608⟩,⟨Z1001,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2764,Z3872⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3928,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1062 85),(R u37 Z1907 37),Z2806⟩,⟨⟨Z190,Z4105,Z190,Z190⟩,(R u57 Z1245 57),Z2050,(R u57 Z3118 57)⟩,⟨(R u79 Z550 79),Z1537,Z2329,Z3430⟩,⟨Z897,Z1729,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3668⟩⟩,⟨⟨⟨Z88,(R (R Z3952 u14 14) u78 78),Z88,Z88⟩,(R u21 Z1140 21),Z1957,Z2840⟩,⟨⟨Z370,Z4129,Z370,Z370⟩,Z1358,(R Z2086 u33 33),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z606,(R Z1577 u15 15),Z2367,Z3498⟩,⟨Z936,Z1770,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3750⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,Z1182,(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4164,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1428,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3306⟩,⟨(R u79 Z754 79),Z1597,Z2411,Z3550⟩,⟨Z969,Z1808,Z2679,Z3817⟩⟩,⟨⟨⟨Z164,Z4057,Z164,Z164⟩,Z1215,Z2028,(R u57 Z2924 57)⟩,⟨Z521,(R u21 Z1462 21),Z2264,Z3328⟩,⟨Z797,Z1647,Z2437,Z3613⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1865,(R (R Z2775 u22 22) u53 53),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3932,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1105 85),(R u37 Z1913 37),Z2814⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4112,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R Z1256 u17 17),Z2054,Z3168⟩,⟨(R u79 Z556 79),(R Z1550 u78 78),Z2340,Z3447⟩,⟨(R (R Z904 u17 17) u22 22),(R Z1735 u33 33),Z2551,Z3692⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3959 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1144 21),(R u37 Z1961 37),Z2851⟩,⟨⟨(R Z377 u136 136),Z4134,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3259 u123 123) u125 125)⟩,⟨Z615,(R u79 Z1582 79),Z2382,Z3505⟩,⟨Z944,Z1775,Z2627,Z3755⟩⟩,⟨⟨⟨Z151,Z4040,Z151,Z151⟩,Z1190,Z2009,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z499,Z1437,(R (R Z2219 u105 105) u123 123),(R Z3313 u124 124)⟩,⟨(R u79 Z762 79),Z1608,(R u79 Z2415 79),Z3561⟩,⟨Z982,(R Z1814 u97 97),Z2686,Z3823⟩⟩,⟨⟨⟨Z176,Z4064,Z176,Z176⟩,Z1219,Z2033,(R u57 Z2928 57)⟩,⟨(R Z533 u15 15),(R (R Z1496 u89 89) u125 125),(R Z2273 u124 124),Z3357⟩,⟨(R (R Z801 u14 14) u15 15),Z1654,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3637⟩,⟨Z1024,Z1869,Z2790,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3939,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),(R u101 Z1933 101),Z2824⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4116,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2058,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z570,Z1558,(R Z2351 u14 14),Z3471⟩,⟨Z921,Z1751,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3703⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4019,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R u37 Z1972 37),(R Z2855 u117 117)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,(R (R Z1390 u89 89) u123 123),Z2170,Z3292⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1586,Z2388,Z3521⟩,⟨Z954,(R Z1788 u33 33),(R (R Z2642 u113 113) u123 123),Z3767⟩⟩,⟨⟨⟨Z156,Z4046,Z156,Z156⟩,Z1200,Z2019,Z2901⟩,⟨(R Z506 u78 78),(R Z1446 u124 124),Z2250,Z3319⟩,⟨(R u79 Z772 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2420,Z3602⟩,⟨Z989,Z1822,(R Z2695 u124 124),Z3866⟩⟩,⟨⟨⟨Z180,Z4070,Z180,Z180⟩,Z1223,Z2042,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z541,Z1507,(R u37 Z2281 37),Z3375⟩,⟨(R u79 Z811 79),Z1658,Z2480,Z3644⟩,⟨Z1037,(R u37 Z1879 37),Z2794,Z3914⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
