import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s2744255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 876611) (lf 57349) (lf 57349)) (lf 1532067) (lf 6376005711) (lf 16846119099)) (node (lf 1207006484530044932) (lf 1532083) (lf 9003002018649834291348) (lf 3195157)) (node (lf 5838659591) (lf 139100906021045) (lf 69825498701903) (lf 3244363)) (node (lf 1843361) (lf 1613893) (lf 1925347) (lf 14227767331))) (node (node (node (lf 1597587) (lf 123159664394326) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 1712209) (lf 9335178535360133824700)) (node (lf 44533509398541) (lf 9002857885867424759956) (lf 123709622509781) (lf 3309861)) (node (lf 2147647496) (lf 11732696719620923932718) (lf 14967070935) (lf 3342685)) (node (lf 1859747) (lf 14430036103) (lf 17114718383) (lf 17046683683))) (node (node (node (lf 13221666949) (lf 16912449636) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 14027432081) (lf 9445881518900173848766)) (node (lf 1204243) (lf 12886417588) (lf 1810525) (lf 3260721)) (node (lf 12684796045) (lf 1564847) (lf 8302034753247350751392) (lf 3285391)) (node (lf 94569074278532) (lf 876621) (lf 679987) (lf 12080144436))) (node (node (lf 11208351879) (lf 106114751783057) (lf 14430134419) (lf 3227907)) (node (lf 5704425491) (lf 9224227824150620029082) (lf 16980353243) (lf 3277119)) (node (lf 12819030159) (lf 106115557171377) (lf 61029808365607) (lf 9664495632)) (node (lf 26391030824968) (lf 5436448837) (lf 16980549813) (lf 12885721152)))) (node (node (node (node (lf 155655) (lf 16912449603) (lf 155655) (lf 155655)) (lf 4094042157) (lf 5302181903) (lf 68727732019261)) (node (lf 13758505101) (lf 33538661834789) (lf 51682885648406) (lf 3227927)) (node (lf 14429642899) (lf 139101174472885) (lf 12913288357932669026382) (lf 3178833)) (node (lf 12953329809) (lf 11953940561512599404548) (lf 68726792429613) (lf 15033172003))) (node (node (node (lf 2483101701) (lf 15772336214) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 1513254010252525584) (lf 69827243663423)) (node (lf 2951695242168969052168) (lf 12819308695) (lf 123159866687700) (lf 3227943)) (node (lf 1269907) (lf 12953575611) (lf 17114587351) (lf 3277151)) (node (lf 29139809902597) (lf 1712327) (lf 17248936173) (lf 548904))) (node (node (node (lf 1543577607) (lf 16912449638) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 15101206673) (lf 141304359002305)) (node (lf 5570207763) (lf 4094124059) (lf 53332555767885) (lf 3195187)) (node (lf 990895282853200020) (lf 1581121) (lf 9445746396616225063072) (lf 3187075)) (node (lf 56627600613383) (lf 876635) (lf 2007267) (lf 123157382692916))) (node (node (lf 13356032135) (lf 12953460909) (lf 51132995624981) (lf 3318163)) (node (lf 5704687637) (lf 68723570860085) (lf 139103322218701) (lf 3195205)) (node (lf 999887088542466190) (lf 9445602264933595480224) (lf 60480052543526) (lf 138548129792016)) (node (lf 876589) (lf 7315497029) (lf 2023639) (lf 138551351017536)))) (node (node (node (node (lf 548883) (lf 117661971955796) (lf 548883) (lf 548883)) (lf 4094009357) (lf 14027448519) (lf 68727664902204)) (node (lf 1216014783430647814) (lf 32988906012692) (lf 135804250415303) (lf 3162395)) (node (lf 14429642887) (lf 12685058221) (lf 15101321435) (lf 3293521)) (node (lf 1335331) (lf 117111747289221) (lf 16980484269) (lf 835619))) (node (node (node (lf 4630683653) (lf 15033221216) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 15101206735) (lf 69827176546366)) (node (lf 114908697043081) (lf 16577454247) (lf 8255152219) (lf 3162411)) (node (lf 14698373275) (lf 1581247) (lf 53332690051153) (lf 3178861)) (node (lf 55528894341157) (lf 1777861) (lf 2105521) (lf 15033172008))) (node (node (node (lf 2617368583) (lf 17046683755) (lf 2617368583) (lf 2617368583)) (lf 26941189333009) (lf 5704933395) (lf 17249050849)) (node (lf 3025491222364862709779) (lf 8254906427) (lf 12839366271999406669900) (lf 3178813)) (node (lf 10805797007) (lf 35738221944865) (lf 55531981545509) (lf 9664004112)) (node (lf 95668720124038) (lf 1794253) (lf 2023635) (lf 15772057652))) (node (node (lf 2751537159) (lf 1466419) (lf 46734747664404) (lf 3227913)) (node (lf 14295408787) (lf 68723570810925) (lf 14832804045) (lf 3342661)) (node (lf 1318945) (lf 565315) (lf 495452590436827174) (lf 12080021539)) (node (lf 483363) (lf 14832738501) (lf 8389615675) (lf 14362001475)))) (node (node (node (node (lf 1597573) (lf 14227955796) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 14966972615) (lf 9445872513900345131228)) (node (lf 13892722831) (lf 101716973625493) (lf 9076798002144061571222) (lf 3326241)) (node (lf 2214764553) (lf 1564735) (lf 140202833862863) (lf 3178845)) (node (lf 811043) (lf 56630687883271) (lf 69826438291503) (lf 1335403))) (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 1712333) (lf 9445881521099734106334)) (node (lf 7674638247921714299016) (lf 1107986675349635222) (lf 14967087323) (lf 3309867)) (node (lf 14832328853) (lf 17114341567) (lf 53332622835744) (lf 3342701)) (node (lf 88255274414894044026257412) (lf 972891882010476680) (lf 1007699) (lf 1925160))) (node (node (lf 2582715319200744800263) (lf 35737416605713) (lf 14430150867) (lf 1157564759124213952)) (node (lf 10403111059) (lf 12685107379) (lf 139103322218715) (lf 3309885)) (node (lf 14966595727) (lf 292768064666468384) (lf 55531914428452) (lf 13087408144)) (node (lf 26940786647049) (lf 1794243) (lf 1859795) (lf 13087801408))) (node (node (lf 9740061023700435124228) (lf 11289668610479358230546) (lf 8117540287063797563540) (lf 3260685)) (node (lf 14295670933) (lf 106115557187765) (lf 53332690034775) (lf 3293511)) (node (lf 53330676293649) (lf 1614019) (lf 876643) (lf 548899)) (node (lf 1532077) (lf 15906480269) (lf 16980599003) (lf 819267))))) (node (node (node (node (node (lf 155653) (lf 1925187) (lf 155653) (lf 155653)) (lf 1053944579064430754) (lf 7449747535) (lf 9372081034554964132026)) (node (lf 9731940485) (lf 1466515) (lf 1761367) (lf 3227925)) (node (lf 1252047976952643590) (lf 16980091067) (lf 69825364451415) (lf 3260747)) (node (lf 12953329809) (lf 55531042086981) (lf 2056427) (lf 14228414548))) (node (node (node (lf 873787397950718084) (lf 14362116182) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218125) (lf 53331750412305) (lf 9445872510601273245884)) (node (lf 44533509398537) (lf 9002839869819446395028) (lf 14564384981) (lf 3326245)) (node (lf 155035032051730) (lf 1432213955031851066) (lf 17114587355) (lf 3162463)) (node (lf 1351717) (lf 118211393151111) (lf 16040714415) (lf 17046986878))) (node (node (node (lf 13221798021) (lf 17046683748) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 1843409) (lf 9408965512754617893054)) (node (lf 1543675923) (lf 1531963) (lf 53332555817045) (lf 3309873)) (node (lf 14832607373) (lf 17114325167) (lf 9445746397716005191840) (lf 3309935)) (node (lf 98967120789636) (lf 745551) (lf 67076786634802) (lf 13087703092))) (node (node (lf 13355835527) (lf 12953460911) (lf 14698569875) (lf 3252619)) (node (lf 46732801122323) (lf 1548349) (lf 123709890928845) (lf 3309887)) (node (lf 14966841495) (lf 7121298999747529801888) (lf 56631493189671) (lf 9664512016)) (node (lf 385069) (lf 6241787981) (lf 16443416757) (lf 12885737536)))) (node (node (node (node (lf 286727) (lf 16913031292) (lf 286727) (lf 286727)) (lf 7315267629) (lf 7449862223) (lf 68727731888189)) (node (lf 13758472325) (lf 29140480991253) (lf 47834259308566) (lf 3277079)) (node (lf 1237127) (lf 12953559213) (lf 12913288357382577635406) (lf 3211601)) (node (lf 15100813457) (lf 14295867589) (lf 13429720636300764741676) (lf 15033720928))) (node (node (node (lf 4630585349) (lf 138552827412566) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 15101206735) (lf 69827243532351)) (node (lf 2951695242168969035784) (lf 16577454265) (lf 1794139) (lf 3260711)) (node (lf 1532059) (lf 12953575611) (lf 17114587343) (lf 3293535)) (node (lf 55528894308389) (lf 1777863) (lf 2105583) (lf 1597480))) (node (node (node (lf 2617319431) (lf 17046683750) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 1728595) (lf 17249067233)) (node (lf 1812127763) (lf 8254890043) (lf 68725987057749) (lf 3227955)) (node (lf 990895282853200012) (lf 35738356260913) (lf 6913040483) (lf 3219847)) (node (lf 10846892702916925472774) (lf 12175328519692063703106) (lf 2007251) (lf 12080414772))) (node (node (lf 7305658333200028598407) (lf 11879686289) (lf 51132995510293) (lf 3326211)) (node (lf 46732801122309) (lf 35738221977645) (lf 15101305037) (lf 3227973)) (node (lf 999903581619568790) (lf 9445602264933327044768) (lf 495452590436827174) (lf 139647641436176)) (node (lf 385059) (lf 7315628109) (lf 2056315) (lf 139650862661696)))) (node (node (node (node (lf 9518817198302440767492) (lf 123159530176596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315365933) (lf 14966989007) (lf 68727664771132)) (node (lf 9731956871) (lf 29140413874196) (lf 118211661586583) (lf 3195163)) (node (lf 2214780949) (lf 139100905971885) (lf 123710025162959) (lf 3342673)) (node (lf 303139) (lf 954875284410613892) (lf 15906480301) (lf 1335398))) (node (node (node (lf 4630814725) (lf 15033262176) (lf 4630814725) (lf 4630814725)) (lf 4228243471) (lf 123709085573265) (lf 69827176415294)) (node (lf 114910844559501) (lf 855785096216887446) (lf 6376087635) (lf 3195179)) (node (lf 12550627475) (lf 17114341567) (lf 53332690051105) (lf 3195245)) (node (lf 55528894275589) (lf 14564237449) (lf 1712305) (lf 819240))) (node (node (node (lf 2617434119) (lf 17047576702) (lf 2617434119) (lf 2617434119)) (lf 35737416622097) (lf 6107619411) (lf 17249050817)) (node (lf 10134659219) (lf 3959840795) (lf 12839492374438441861196) (lf 3195197)) (node (lf 14966595739) (lf 292768064666468384) (lf 59930162274341) (lf 98965710602256)) (node (lf 26940786663461) (lf 1925325) (lf 2023603) (lf 138550545711156))) (node (node (lf 1140924421) (lf 3959857203) (lf 50583239688212) (lf 3293449)) (node (lf 117110136283283) (lf 11658630518499585720364) (lf 16980353237) (lf 3162439)) (node (lf 4362346513) (lf 581699) (lf 1925227) (lf 12080930868)) (node (lf 876603) (lf 15906480325) (lf 8523833435) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 15772319828) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 16040845519) (lf 9445872513900345131196)) (node (lf 13892968591) (lf 103915996881045) (lf 9076770979996205891734) (lf 3178789)) (node (lf 2147663892) (lf 69823350956091) (lf 15101321423) (lf 3195229)) (node (lf 1351843) (lf 12027664488512300269574) (lf 13503516619794991923246) (lf 1925283))) (node (node (node (lf 11074117765) (lf 835684) (lf 11074117765) (lf 11074117765)) (lf 11879702671) (lf 14027432081) (lf 9445881521099734106302)) (node (lf 7674638256168252850316) (lf 1107989974287171734) (lf 14832853147) (lf 3326251)) (node (lf 12684845197) (lf 1564859) (lf 53332488618016) (lf 3162479)) (node (lf 99517413499013) (lf 647245) (lf 1007667) (lf 16912449576))) (node (node (lf 10134560903) (lf 35737416572945) (lf 14698586323) (lf 3162371)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 15101305051) (lf 3326269)) (node (lf 10403111055) (lf 35738289045536) (lf 486444291670442020) (lf 116557896908816)) (node (lf 26391030841380) (lf 1925339) (lf 1728691) (lf 116561118134336))) (node (node (lf 9731907719) (lf 1482931) (lf 9003002018649834406036) (lf 3293455)) (node (lf 117110136283269) (lf 12953559227) (lf 69825498701915) (lf 3342663)) (node (lf 1297089473536073744) (lf 1630403) (lf 1007723) (lf 1597475)) (node (lf 1925293) (lf 8707854109071898083468) (lf 16980598971) (lf 1597540))))) (node (node (node (node (node (lf 286725) (lf 1597547) (lf 286725) (lf 286725)) (lf 1417261) (lf 6375989319) (lf 2072701)) (node (lf 112709673787525) (lf 12550824083) (lf 52232641372183) (lf 3277077)) (node (lf 1237139) (lf 106115557138605) (lf 69825364418639) (lf 3293515)) (node (lf 15100813457) (lf 55531042021381) (lf 1941613) (lf 14362001443))) (node (node (node (lf 1089541) (lf 14362132566) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 53331750395921) (lf 2089087)) (node (lf 2951623176328392572936) (lf 9002857884217955877012) (lf 15101272279) (lf 3162407)) (node (lf 155037179535378) (lf 1432213955031851054) (lf 140202699579599) (lf 3211615)) (node (lf 29140078370853) (lf 963883583311200390) (lf 140203773255855) (lf 12080021544))) (node (node (node (lf 7231862348606289805445) (lf 876646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226767) (lf 15101206673) (lf 17249067261)) (node (lf 1812111379) (lf 4228358203) (lf 68725987057755) (lf 3326257)) (node (lf 846764701211852940) (lf 2089151) (lf 9445746397716005126304) (lf 3342703)) (node (lf 1368103) (lf 876623) (lf 2023669) (lf 116560312827956))) (node (node (lf 11208417415) (lf 11879702673) (lf 1744981) (lf 3260675)) (node (lf 3556941829) (lf 35738222026805) (lf 139103322218709) (lf 3350935)) (node (lf 14966841487) (lf 9445602264933595545776) (lf 61029808136231) (lf 9664552976)) (node (lf 368675) (lf 7315529805) (lf 17114783959) (lf 12885778496)))) (node (node (node (node (lf 548871) (lf 17046683715) (lf 548871) (lf 548871)) (lf 4094009381) (lf 7449731087) (lf 68726792364093)) (node (lf 13758734477) (lf 33538661720085) (lf 51682885550102) (lf 3293463)) (node (lf 14429642887) (lf 139101174472877) (lf 123710025195735) (lf 3244369)) (node (lf 15101075617) (lf 13758931077) (lf 13429788191944845393964) (lf 819235))) (node (node (node (lf 1409392645) (lf 139652339056726) (lf 1409392645) (lf 1409392645)) (lf 7449485359) (lf 1712335) (lf 69826438225983)) (node (lf 97316511015053) (lf 16577405079) (lf 6376104027) (lf 3309863)) (node (lf 1794203) (lf 140200686117051) (lf 9371954918371161194702) (lf 3318163)) (node (lf 55528088969221) (lf 14564253833) (lf 17248936113) (lf 14227767336))) (node (node (node (lf 4764803079) (lf 16912449643) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 5839167571) (lf 17249067201)) (node (lf 3422740499) (lf 4228341811) (lf 68725987057741) (lf 3277107)) (node (lf 990895282450497676) (lf 35738356260897) (lf 59930162520133) (lf 9663963152)) (node (lf 10847144907794593103878) (lf 1695949) (lf 2007219) (lf 12080431156))) (node (node (lf 1122313) (lf 12953460881) (lf 50583239802948) (lf 3350935)) (node (lf 10182981059645083369476) (lf 68723839311925) (lf 16980386013) (lf 3260741)) (node (lf 999903581619568782) (lf 9445602263833815416992) (lf 56631426072614) (lf 327715)) (node (lf 483375) (lf 6241755149) (lf 8523849851) (lf 14227767363)))) (node (node (node (node (lf 1106053) (lf 14227898452) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 16040730831) (lf 563017030879117372)) (node (lf 96216999387271) (lf 32988905898004) (lf 9076798002144061571270) (lf 3293467)) (node (lf 1543675913) (lf 16980091061) (lf 140202833862871) (lf 3162451)) (node (lf 319523) (lf 1630279) (lf 1957999) (lf 876579))) (node (node (node (lf 2508919334607006007301) (lf 15772418144) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 7449600047) (lf 14027448465) (lf 69826371108926)) (node (lf 6493974569610265067656) (lf 1107989974287270054) (lf 8255168603) (lf 3244331)) (node (lf 14698111123) (lf 12953575599) (lf 53332622934096) (lf 3244397)) (node (lf 88253503491431971867082756) (lf 1777873) (lf 1153052362329948336) (lf 835624))) (node (node (node (lf 4764917767) (lf 139654889193596) (lf 4764917767) (lf 4764917767)) (lf 35737416605737) (lf 5839151123) (lf 141304224555201)) (node (lf 10403094675) (lf 4501284810151336230938) (lf 12839492372788973043788) (lf 3244349)) (node (lf 12819112087) (lf 35738289143856) (lf 59380406698052) (lf 105562780467216)) (node (lf 22542605918217) (lf 1695939) (lf 2056403) (lf 139650057355316))) (node (node (lf 2751537157) (lf 3557187603) (lf 121510330785989) (lf 3326217)) (node (lf 12147925125) (lf 11658900736126696767532) (lf 16980353229) (lf 3211591)) (node (lf 6509830161) (lf 680003) (lf 893035) (lf 12885426211)) (node (lf 10994736881380318609442) (lf 13758931085) (lf 8523833403) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 138552693194836) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 16040714383) (lf 9445872513900345000124)) (node (lf 927837190414786694) (lf 6936804533563976614036) (lf 9076798002144061472918) (lf 3227941)) (node (lf 1476558856) (lf 69823350956079) (lf 17114603743) (lf 3277149)) (node (lf 1368227) (lf 12027736546106338197510) (lf 13503584176538449985582) (lf 16912449571))) (node (node (node (lf 13221601413) (lf 876644) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 15101206733) (lf 9445881521099733975230)) (node (lf 7674638256168252850312) (lf 1107989973884518550) (lf 14967070875) (lf 3178801)) (node (lf 14832328845) (lf 17114325179) (lf 141302345490653) (lf 3211631)) (node (lf 810742502000967812) (lf 630851) (lf 811091) (lf 17046683688))) (node (node (lf 11208302727) (lf 11215841098488869093392) (lf 14295916691) (lf 3187075)) (node (lf 1220629) (lf 12819325083) (lf 139103053766869) (lf 3162431)) (node (lf 14966546583) (lf 35738154827808) (lf 59380406452260) (lf 117657408552976)) (node (lf 22542538801160) (lf 1053962173398220994) (lf 9224480056518695862450) (lf 117660629778496))) (node (node (lf 9731907717) (lf 12550840499) (lf 9002984002601856041108) (lf 3326223)) (node (lf 1237015) (lf 139101174472891) (lf 53332690001999) (lf 3162443)) (node (lf 1319057) (lf 1728707) (lf 1941739) (lf 1335363)) (node (lf 1532079) (lf 1695823) (lf 17114816731) (lf 835651))))) (node (node (node (node (node (lf 548869) (lf 1925315) (lf 548869) (lf 548869)) (lf 3288703013) (lf 7449731143) (lf 68727732019293)) (node (lf 11611021453) (lf 1482805) (lf 51682885648454) (lf 3162391)) (node (lf 14429642899) (lf 12953559221) (lf 12913153249393756520526) (lf 3342667)) (node (lf 15101075617) (lf 11953868503918561476612) (lf 68726792429645) (lf 14362632278))) (node (node (node (lf 1409359877) (lf 14362173526) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 1513262256791076940) (lf 69827243663455)) (node (lf 2951695242168969052172) (lf 9002857885867424645268) (lf 15101272277) (lf 3211559)) (node (lf 155037179789339) (lf 1432213954964701230) (lf 14967038159) (lf 3244383)) (node (lf 55528357437477) (lf 1630405) (lf 1144045712696787118) (lf 12885426216))) (node (node (node (lf 1105927) (lf 1925222) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 1712273) (lf 141304359002337)) (node (lf 3422724115) (lf 4094124083) (lf 68725718605909) (lf 3162419)) (node (lf 990879889287708812) (lf 17114325167) (lf 9445746397715736690848) (lf 3252619)) (node (lf 56628003282983) (lf 745539) (lf 2056437) (lf 117659824472116))) (node (node (lf 13355901063) (lf 106114751766673) (lf 51132995625029) (lf 3293443)) (node (lf 5704425477) (lf 68723839311931) (lf 15101305045) (lf 3178821)) (node (lf 855771900466610318) (lf 9445602264933595545760) (lf 60480052543558) (lf 15771762704)) (node (lf 483373) (lf 6241755205) (lf 2089207) (lf 15772155968)))) (node (node (node (node (lf 286739) (lf 17047249022) (lf 286739) (lf 286739)) (lf 7315234853) (lf 4058707078566841466894) (lf 68727664902236)) (node (lf 918828891648401540) (lf 32988906012708) (lf 122610110881991) (lf 3326231)) (node (lf 1761431) (lf 16980123837) (lf 140202833862875) (lf 3260753)) (node (lf 123708011454609) (lf 14295801989) (lf 16980484301) (lf 1335396))) (node (node (node (lf 2483200005) (lf 15033204832) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 14027448465) (lf 69827176546398)) (node (lf 97316510998665) (lf 12013854871) (lf 6241869907) (lf 3326247)) (node (lf 14698111123) (lf 12953575599) (lf 1843297) (lf 3342687)) (node (lf 29140078338053) (lf 1630345) (lf 2105581) (lf 14362001448))) (node (node (node (lf 1543626759) (lf 16913358972) (lf 1543626759) (lf 1543626759)) (lf 35737416622121) (lf 6107603027) (lf 141304358772929)) (node (lf 5570224147) (lf 4228341787) (lf 68725718556749) (lf 3309875)) (node (lf 990895282853150860) (lf 35738356162593) (lf 59930162520101) (lf 10939924496)) (node (lf 11745419399) (lf 1679555) (lf 2056439) (lf 12080472116))) (node (node (lf 1140924423) (lf 864788446912544912) (lf 50583239802900) (lf 3178761)) (node (lf 12147925139) (lf 68723839311917) (lf 139103053717709) (lf 3293509)) (node (lf 999903581619536014) (lf 1597507) (lf 60480052314150) (lf 1335336)) (node (lf 876591) (lf 14832771277) (lf 8389615707) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 14227914836) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 14027448463) (lf 68726725247036)) (node (lf 11745239183) (lf 134702859493557) (lf 8191327264458147414166) (lf 3326235)) (node (lf 2214780937) (lf 16980091053) (lf 15101321431) (lf 3195219)) (node (lf 417827) (lf 56630687948871) (lf 69826438291535) (lf 1925155))) (node (node (node (lf 10000343173) (lf 138553498501216) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 15101206733) (lf 572024230268092478)) (node (lf 7674566190327676371080) (lf 1107989974287270038) (lf 4501428942933745877018) (lf 3260715)) (node (lf 10403094669) (lf 140200686117039) (lf 53332622934048) (lf 3309933)) (node (lf 88255274378863047984037892) (lf 1777801) (lf 1007715) (lf 876584))) (node (node (lf 4765048839) (lf 26941055115281) (lf 102157552558725185994768402) (lf 17248821441)) (node (lf 14161191059) (lf 12819341499) (lf 123709890978005) (lf 3277117)) (node (lf 14966595735) (lf 35738289143840) (lf 59380406698020) (lf 9664225296)) (node (lf 26940786663433) (lf 1925327) (lf 2056371) (lf 12885450816))) (node (node (lf 2751602697) (lf 3959840787) (lf 9003002018649834406084) (lf 3178765)) (node (lf 14295408773) (lf 11658900734477227950124) (lf 1826911) (lf 3227975)) (node (lf 6510092321) (lf 811075) (lf 909419) (lf 12886237248)) (node (lf 1433773) (lf 15906611405) (lf 17114833147) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 139652204838996) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 8781650092566125265038) (lf 9445872513899808129212)) (node (lf 1187857) (lf 9002857885867424759972) (lf 9076798001593970114710) (lf 3260709)) (node (lf 2147663880) (lf 1432179870104240174) (lf 140202699612375) (lf 3293533)) (node (lf 1466531) (lf 14430101703) (lf 17114718415) (lf 16912769148))) (node (node (node (lf 11074183301) (lf 1925220) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 123709085556881) (lf 9445881521099197104318)) (node (lf 7674638256168252833928) (lf 12953526453) (lf 9224371956933029675162) (lf 3211569)) (node (lf 14832607387) (lf 17114325179) (lf 9445746397716005191888) (lf 3244399)) (node (lf 98967590576290) (lf 745549) (lf 811059) (lf 105565196386356))) (node (node (lf 13355786375) (lf 11215908654132681342992) (lf 14698602707) (lf 3195139)) (node (lf 3556941843) (lf 16845889723) (lf 14832853205) (lf 3211583)) (node (lf 14966546575) (lf 106115691421857) (lf 61029808365639) (lf 123154966773776)) (node (lf 26391030841352) (lf 1679437) (lf 16980549845) (lf 123158187999296))) (node (node (lf 79174032212100) (lf 12148170899) (lf 9003002017000365523092) (lf 3178773)) (node (lf 5838659603) (lf 12685107381) (lf 69825498701911) (lf 3195211)) (node (lf 1581217) (lf 1859779) (lf 1958123) (lf 1597603)) (node (lf 1925295) (lf 5436465223) (lf 17114816699) (lf 1597542))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215e1cb84fd090d 0xaea42cc4f30c41 0x46a159c2b30ba6 0x173415342bb81d2) (w 0x6ec188829d853a 0x9ec15b485b81ea 0x217e2f6863290bb 0x512430c44d0911)) (q (w 0x11b2431c21b043a 0x80a432c60f0b72 0x18ca196c32d066e 0x19c20f43378b72) (w 0x8e411e851b02de 0x219e1fa808e847b 0x187a434c5e30725 0xa4230fc6230b8e))) (q (q (w 0x149424a462381d2 0x92404e486b8bca 0x17442ea86388493 0x146c28883dc90db) (w 0x21c62e0848890df 0x11e624085cb08f1 0x1862240c5d508f5 0x11ba439c5df0bee)) (q (w 0x179424c4875889a 0x4a4077814490ef 0x125c2e8849c90f3 0x1276289839f092f) (w 0x21ee2e282ad0541 0x3ec43ec38f08f9 0x1aae3a086aa90ff 0x220641b81870fd1)))) (q (q (q (w 0xcae19583350405 0x1872441c54b0acd 0x1bfa442c5f70c92 0x110c29f48878e96) (w 0x222e2fb861c9113 0x223618485e11109 0xaca447c3a100d5 0xd1415b4891868a)) (q (w 0x16e431748938bce 0xe2c23b4895890e 0x22662fb861a912f 0x222a44dc3a1092d) (w 0x1d2c349488b8c8e 0x22762e982a08d27 0x1a3244fc38b08f1 0x1cb438246698cd2))) (q (q (w 0x1a360fa83cb0d72 0x22862bf85a10405 0x1026204840d1129 0x187244ac3a10045) (w 0xc2430e48a38bbe 0x1aea453c5e1114b 0xada35dc1f50cda 0xce40b748a98bce)) (q (w 0x22b62df85589157 0x22be18a85e10c39 0x1a22458c5fb0405 0x177c23d46898e8e) (w 0x19b434748b389e6 0x22d610a82028d1f 0x22de27a858f0c3d 0x11e245cc3a10935))))) (q (q (q (q (w 0x22ee1c584f101e2 0x80a45ec3150541 0xdec44a433d867a 0x22fe2c2861e912b) (w 0x125a460c44d08e1 0x17cc31948c38a2e 0x17442ed82b8918b 0x23262fc84be918f)) (q (w 0x7d2465c5c108e1 0x14742a346b98d72 0x233e27688ae919b 0x4be231812f097d) (w 0x22ae0c3851d1155 0xae2468c3370911 0x234e0ce819f0bd2 0x22f613d85e11179))) (q (q (w 0x184a46ac4f1113d 0x12f429648d78bda 0x5bc0b3841911b3 0x23762dd861291b7) (w 0x121a46fc5c10521 0x221c39e48e189fe 0x76a471c59b0796 0x17dc31c48e58346)) (q (w 0x23a63a3866091cf 0x80a475c0130d6a 0x1c02180c3010626 0x23a61e5801311d2) (w 0x1842476c17d02dd 0x1d1c38048ef8b0a 0x23ce2db855691e3 0x23d609684e1097d)))) (q (q (q (w 0xc0e18183170405 0x19aa47bc1ab0ab1 0x1d2437e466b8cda 0x19b604083cb0cee) (w 0x155233bc5850c1d 0x76a47cc46d0b7a 0x31409148fb8356 0x48e07a814e818b)) (q (w 0x14da47ec2ed0c25 0xd1431d48ff82ee 0x240e2ff82029203 0x1d5a482c2ed06b9) (w 0x148424c490782fa 0xdac185832a9213 0x108429d490b86da 0x243e2f6860e921b))) (q (q (w 0x4a488c5b908dd 0x11ba330c6630cc2 0x8dc1b246638b82 0x198c1494913847e) (w 0x245619882b68cc7 0x5aa48bc1770241 0xb8c30949198256 0x247603b811e9237)) (q (w 0x46a48fc6bb0e89 0xfa4307492181fa 0x249613d829e9247 0x18c2493c0e908e5) (w 0x23ac0fa49298632 0x3a42dd829091d7 0x7d247ec8fd05da 0x16e430746b58d6a)))))) (q (q (q (q (q (w 0x16dc2aa492b88de 0x24be0b88120925b 0x80a380c7010795 0xbfc10142f985f2) (w 0x24c63f382ff8622 0x24ce23685b90c25 0x148c49ac12d097d 0x232c14949378bfa)) (q (w 0x24ee0be80be9273 0xa4a49ec21b0541 0x5dc29c493f81d2 0x250e13882a49283) (w 0x11b24a2c5bb0c65 0x196c00949478992 0xcc41b1465b8cba 0x252617f82a08cbb))) (q (q (w 0x252e26580e910e9 0x13dc4a6c3450c85 0x240e2c18902929f 0x25460c98197127d) (w 0x14da4a9c5230c85 0x60c1b1495589ee 0x256614082e092af 0x18ea4adc0dd0235)) (q (w 0x1134245495d8bee 0x166c18d891e92bf 0x247e3178633046a 0x4824b0c7490d35) (w 0x4a40a4496381ca 0x259e04380ba92cb 0xa424b4c8dd0521 0x1d24348496b85da)))) (q (q (q (w 0x25b613580ba8d23 0x25be3d784ff0f79 0x25c6078812901b5 0x190a4b9c45d0506) (w 0x5c429c4975867e 0x25e6096814892ef 0x184a4bdc0d502d1 0x116424c497d8996)) (q (w 0x260612d835c92ff 0x221e1e588870e49 0x17fc4ba49838a16 0x2616120809c92eb) (w 0xa5217cc30505f1 0x261e17681ab01d2 0x11e24c4c5170a81 0x16fc2ab498b8702))) (q (q (w 0xa7a4c7c293131b 0x86430d85d7042a 0x264e131836a9323 0x9ec492803f10f5) (w 0x25c05e49958b8a 0x129422183b8932f 0x6e44b086b09333 0x118424d496183ea)) (q (w 0xbe24cdc5e90212 0x80a4cec309109e 0x18f217dc2fb0616 0x9a41b6499f8a3a) (w 0x1ba63a586e89343 0x70414f49a38e16 0xae24d2c1f904fa 0x1a324d3c06700d2))))) (q (q (q (q (w 0x7424d4c5970b32 0x176c46382b7047e 0x26b613182f89357 0x15224d0c3051341) (w 0x26c627489af886e 0x21be3e187d110dd 0xd9c1b682690655 0x26d628b85469367)) (q (w 0x26de21885130a8d 0x26e60e280fd0571 0xa824ddc0970495 0x130406e861d0bae) (w 0x80a4dec46d08e2 0x4ac17049bf8652 0x179c19982b485c3 0x25fe250897e9383))) (q (q (w 0xa724e1c3810ab1 0x5224e2c0370072 0x186c42749c78256 0x22d611c88b49393) (w 0xdb415082a704fa 0x272e1968992854f 0x125a335c66b0025 0x17415c49cd8a2a)) (q (w 0xdac19782f8939f 0x25c0b749d186da 0x275604980bc93a7 0xad219ec3430679) (w 0x8fc15c49d78486 0x15a24ecc27b10ba 0x24f415149db8a96 0x21de28a8876927b)))) (q (q (q (w 0xd04159824102dd 0x277e2a5856c93bb 0x278619985e710b9 0x2d24f1c099083d) (w 0x11ea4f2c05d00c2 0xcbc4c949e789ca 0x264e18682fd0406 0xbf618682fd0405)) (q (w 0x18c24f4c3310565 0x168448149eb8bda 0xf724f6c6410c7a 0x23c437549ef8ffe) (w 0x27c61c488f18796 0x26b64e889ad1365 0x240c101833f0c79 0x175c2be861a93a3))) (q (q (w 0xc241b382a1054e 0x18fc2e78640854f 0xec10e81c08c7f 0x92620e82488c83) (w 0x2612433c03d10cd 0x66c320498580c2 0x180e2c186028c83 0xe922d3c57f0b4d)) (q (w 0xde41c943a586f6 0x21a61bc88688727 0x74224ec4a50939 0x66c0e041d1833a) (w 0x6f60cd81bc8383 0x6fa0e1c19b0385 0xafc4f041bf8336 0x22d60cd88b493c3))))))) (q (q (q (q (q (q (w 0x162a2c6c5750b19 0x174c43d458b8aea 0x72e0ca81ca90f7 0x9e20e6c1950399) (w 0xdd422b4279832e 0xe261b8838888af 0xe721cdc3730735 0x64c0da439d86e6)) (q (w 0x16762bb859c836b 0x166a1c3c371070d 0x64c0db459b8aee 0x6e60c981b8836f) (w 0x2652498c7771261 0xc4c4c84995855a 0x80610089a49323 0x10224d2c5d11355))) (q (q (w 0x15dc4d444098a0a 0x8ee11d823c9353 0x4a11ec5e11379 0x197c00946678cce) (w 0x4e33280128cbf 0x7d2332c6b103e9 0x1adc0fa46b18d66 0x1ace365827883eb)) (q (w 0x9e235bc6cd04f1 0x1b3c13c46c98d92 0x9e636382788d97 0xf2a363c6fd0795) (w 0x1c0c1e546cd8dfe 0x1bf638283ca8d9f 0x115a1e5c7070795 0x1c5422b46ff8e2e)))) (q (q (q (w 0x1b763a486dc88af 0x1a92343c7490d0d 0x1d2437946a58e92 0x1c0e3a487228de7) (w 0x1992382c7490e75 0x1d2413c46658e92 0x1b1e3a486c684f3 0x1a0222bc74908ad)) (q (w 0x1d2c36946818e96 0x1c1e3a5871a8da7 0x197a38ac74b0e65 0x1d2c358465f8e96) (w 0x1b263a586c88d63 0x1bfa366c74b0d99 0x1d1c33846ff8e96 0x1a0e3a386828ce3))) (q (q (w 0x1aa234ec7470d39 0x1d1c37546a98e8e 0x1bde3a386f68dd7 0x1a7a359c7470d65) (w 0x1d04376469f8e82 0x19e63a086788ddb 0x1c3a360c7410d81 0x1d04009470f8e82)) (q (w 0x7d63a081f48027 0x19ca367c7410d9d 0x1cb433d46738e5a 0x1a5639686948cf7) (w 0x1be2377c72d0ddd 0x1cb438846f98e5a 0x1c5e396871e8e23 0x199a38dc72d0e55))))) (q (q (q (q (w 0x1cb437e46678e5a 0x19f6372867c8dfb 0x1a5a351c6e50d45 0x1b9435746978dca) (w 0x19d637286748d5f 0x1a6236dc6e50db5 0x1b9436246998dca 0x1b9640380228d8b)) (q (w 0x8a1eac3d50045 0xde4011437d86fa 0x1c7e3bd802286f3 0x8a391c8050045) (w 0xdec011436f86de 0xdfe1bf802286f7 0x8a1e7c3cf0045 0x1eac01143d987b2))) (q (q (w 0x1cb63fd80228e57 0x8a399c7ef0045 0x202c011473b8fb2 0x1d1e40780228e83) (w 0x8a3a4c7f30045 0x1fdc011474b8ffe 0x1eae3e180228ef7 0xf72011c7590045)) (q (w 0x1dfc1ee40218042 0x6600c83dc8eb3 0x1d6200ec01d07b9 0x1e6c37243dd8f36) (w 0x1c7e0c8871e8dcb 0xdba391c7990e45 0x6841bf436f8efa 0x1cae3b7872a86ff)))) (q (q (q (w 0x1cca396c78f0e59 0x1ddc39d47338f06 0x1d063cf87408e77 0x1d223a3c7a30e8d) (w 0x1e4c3a547498f0e 0x1d663c5877a8e97 0x8a3bdc7730f55 0x17844c840238e9e)) (q (w 0x1e6e0d5898e8eff 0xa3a3d5c1ab0ab9 0x23aa3e1c1ab115a 0x6a43ecc27504e6) (w 0x7023f7c2950522 0x1fce151893d0072 0x15d410583e90d19 0x14fa3fbc5570ab2))) (q (q (w 0x1ffe28c87fb8862 0xd9c1308267137d 0xcbc1b5480586da 0xdae40282fd04c2) (w 0xae2402c38108fd 0x201e2f4811113ca 0xa7a405c5950c61 0x80413e880f807e)) (q (w 0x1dfc11c82030403 0xa9e153836d06ce 0x53a456c6e7070d 0x264614e898f8c82) (w 0x26ae2ab85b70c1d 0x26f6228844f11d1 0x22c24dfc8cb0521 0x22c630f861d0432)))))) (q (q (q (q (q (w 0x23ae0e381c911d5 0xa9a4f9c5f70c79 0x702153c3090bc2 0xa7c150803f043e) (w 0x27d630f861d0bae 0xa824fbc1c503b5 0x80a100c27d0402 0x2fa133c26704c2)) (q (w 0x68c32081e100da 0x27ee27a814a93f3 0x1cca462c4fb1189 0x32c09249fd81de) (w 0x9f613e82e08197 0x27fe1b482670bf6 0x28060ca819303b5 0x17e4290845f11e9))) (q (q (w 0x118408380da91eb 0x3bc094827f1407 0x281e041872d140b 0x282608180130d15) (w 0x2452505c0e10235 0x17a413d82bf021e 0x24860b88920922b 0x14da32ec1710cb9)) (q (w 0x46a506c4c309f6 0x27ca4dcc1db1372 0x28462f28a0f8a52 0xc92509c5e513e5) (w 0x170a191c32303da 0xafc49243258aa2 0x28560d182a48aa3 0x286613d8a1781ba)))) (q (q (q (w 0xddc3fc84710ab2 0x1b5a50dc37506e2 0x284a50ec2f703ea 0x287e32485290672) (w 0x9fc24c810d06f1 0x8540e04a218ba6 0x288415289f91447 0x13041c7853709ee)) (q (w 0x128c22c847b08fa 0x155c0d683869443 0x3744dc4a258aaa 0xafc49282a10346) (w 0x1d524dcc5e904f6 0x128c23d4a2782fa 0x13cc515c0f91453 0x2872516c4590bc2))) (q (q (w 0x3ec1b74a2f8426 0x3e423d4a3181e6 0x21aa519c5e109e6 0x13bc44b4a35873e) (w 0x74010873a946f 0x743a34a398032 0x2fa51dc8530032 0x275251ec08300fa)) (q (w 0x24c44749d580f6 0xce41b44a3f80f6 0xd8a521c6491483 0x10bc05f4a45857e) (w 0x292615f82b6948f 0x1972525c9150fc1 0xcc4522465d857e 0x90612081d0949b))))) (q (q (q (q (w 0xd1415e816f0126 0x293e2f2810f0a52 0x1d407383850069 0x155c3c64035835a) (w 0x2492528c1930332 0x1fe42ac82bf0346 0x1d1a529c37106ee 0x43444d4a558222)) (q (w 0x295e265853a9137 0x15d42bd86111099 0x296e36882f294b3 0x51252ec2cb0cca) (w 0x89252fc0b502b6 0x3d40a781bb07ee 0x1cb450382030032 0x26404b812d0256))) (q (q (w 0x1e3c0b7816b0126 0x2972503ca05107e 0x297630b860f0af6 0x28aa530c57b0c1d) (w 0x260a531c4590bc6 0x299646b86130bde 0x260c35c82c50c61 0x43445c4a678dfa)) (q (w 0x29a603a83869173 0x184a535c1e10aba 0x178c43f4a6d8be2 0x8ac116863090ff) (w 0xdd41b8846c94df 0x8ac116863494e3 0x223c04389e494e7 0xcac03d8093021a)))) (q (q (q (w 0x111c51e89ff0e8e 0x1e8c429876b0ca6 0x226253aca05062a 0x275439d4a778c92) (w 0x1d542238a3d140a 0x5c41268a79922a 0x202a53dc17502ee 0x14c32d480b8bd6)) (q (w 0x154c08f81dd032a 0x11b403b80e701c2 0x1c44227842908de 0x163439887370d8e) (w 0x14ec29b83e50802 0x1d0253ec57514e2 0x28142238a3d13aa 0x29ec53e4a7f8ed2))) (q (q (w 0xe7c4f14a7b8416 0x163c2c8832b07ba 0x111c32985b50afa 0x2a06329836894fb) (w 0x290e18a8a4314e9 0x5d40bb817114f1 0x18c42ca85b494eb 0x15ec2bb863094f3)) (q (w 0x2a160bf8a4c9507 0x29dc2c8832d1425 0xa9406e8120950f 0x1fdc13d81a303b2) (w 0x1b340f981ef0af2 0x9ec50a4a898e16 0x19ac02981dd142b 0x1f9406e80e10796)))))))) (q (q (q (q (q (q (q (w 0x1dc12d8121023e 0xa92544ca890852 0x14c0ee4a8b84f6 0x47a546c071023e) (w 0x1c4c21480770206 0x2a34009866b0d16 0x3740708a8b0346 0x2454544844f08de)) (q (w 0xe0c5288a71062a 0x178453d88f9070a 0x29d429d85370802 0x5d453f4a8f849a) (w 0x5fc5204a7f82e2 0x5f45274a918c9a 0x1b34506885504f6 0x96c3b484290e16))) (q (q (w 0x14dc20089150fd2 0x2a3c4268a7f0a76 0x93453d88f90706 0x1c5435f4a4f94e2) (w 0xf9453dc25f0b1a 0x1cc42c64a8f8416 0x82c1f28a938d8e 0x1d40ee4a958aea)) (q (w 0x2a4e2ba8a92952f 0x1d6c18c880b14f9 0x194c51683690c36 0x290c18485e111ea) (w 0xcaa405c17502e2 0x164451683690f06 0x202c2be83090ca6 0x28b43ed480b82e2)))) (q (q (q (w 0x5944b34a7d82ee 0x1d6c3c1881b0656 0xc243298a2d06d2 0x202c27b85350842) (w 0x29fc0ba817114fa 0x29f61058a929017 0x18ba520c64d1481 0x16dc2a58a998b36)) (q (w 0x97c0f382070fee 0x2a6e36686bf0e7a 0x2a7612f86650d79 0x202a54fc0310ab9) (w 0x1c22405ca4f049a 0x2892550c4290d8e 0x1c2c37486cd06ee 0x82c2c64aa38852))) (q (q (w 0xe1c33586f0954b 0xa82553c3710062 0x3b2554c27b057e 0x2892555c65b0cfe) (w 0x1c545528aa30af2 0x2ab6214870b0dd2 0x2abe22c84a30931 0x205a4ddc3411375)) (q (w 0x3f4558c5e9155e 0x15742a581d9023e 0x2ab41f083e50aaa 0x3f42f48aae9567) (w 0x1dc12d811f0fb6 0x100427b84fb1566 0x2ad632288e69567 0x191455bc34513e5))))) (q (q (q (q (w 0x43c557881f1573 0x48255dc4f70bd2 0x17945574abd8062 0x24545598aba957f) (w 0x202c29b853b149e 0x170c0d189429567 0x2aee34280ec9287 0x40c2bc868f0795)) (q (w 0x155a347ca8d0aae 0x19145094ac18af2 0x2b1635986b49587 0x90c1804ac7859a) (w 0x18c2564c19d0afe 0x43c5574acb8b36 0x2b3640e84f70bd2 0xccc1b2830513d9))) (q (q (w 0x2b32567c64d057e 0x293c40585371566 0x293e36283ca9017 0x8242ba858704be) (w 0x13ec280860f14de 0x2912559c5ed11ae 0x2b361988a45860e 0x111c51e80930e75)) (q (w 0x43c1a28a0502de 0x5c456687550fd6 0x170a568c17502ee 0xddc54e8ad3858e) (w 0x8241ba87791002 0x17b446b8ab314de 0x2b560d681dc9567 0x2b42530c57514c1)))) (q (q (q (w 0x9340bb81751566 0x29845504ad789ee 0x161c27d853b0802 0x166a56cc5ed0c1e) (w 0x154533854f0ada 0x40c0058a8d00a6 0x1dc090811f01c2 0x235c1048a6f15b2)) (q (w 0x1bf43a186cf0d16 0x183c2c384fb14e2 0x298429d84010bda 0x1ad435985c294cf) (w 0xdd43bc801106ee 0x29845598ad905ce 0x235c10485ed14de 0x40c00080ec9567))) (q (q (w 0x1b1c367867f0d16 0x178c5294ad98186 0x47c56c87ed0fae 0x2acc03b825b0242) (w 0x14ec2008a61050e 0x161c46b82e309f6 0x294e53385ed0c1e 0x166c533c54b0b85)) (q (w 0x6540c981dc9567 0x183c2c3842895b3 0x2a7436185f10e22 0x100456dca6104be) (w 0x2b7e104861695bb 0x1c3c2144ae18b12 0x2b8e53282f30dae 0x29c429d840114c2)))))) (q (q (q (q (q (w 0x161c1c188f895cb 0x2b740f68ae495cf 0x2b76573853b15c2 0x1b0c572c7110851) (w 0x2b8456e81eb04be 0x2b76573853b0802 0xb9c574cae50d71 0x29c42008a6114ca)) (q (w 0x2bb61738a6c95d7 0x1e42575caeb0a75 0x1c141cd859d0ad6 0x66421487090de6) (w 0x93c57581950016 0x14ec2008ae115ba 0x2a34504456b95ce 0x2974227846d0aa6))) (q (q (w 0x2b6401a80e11306 0x2841288121023e 0x2b9c2b5807704b6 0x10045708a6114e2) (w 0x2b8456d40358a76 0x170a050c53b0802 0xa1c571456b8d92 0x290252ec40114c2)) (q (w 0x203417c8adb8306 0x1df440187d70eae 0x183a52ec53b14ba 0x2b762c383e1125a) (w 0x28411381ed14b9 0x14ec56e8ae1049a 0x1bbc36140a195ae 0x7ac2ac825f070e)))) (q (q (q (w 0x28400281930332 0x2b5c29d8add15c2 0x10045308ae88143 0x1b0e576853b15ba) (w 0xe1c4d1c9a30851 0x140c981990ab2 0x2b84050824f0d86 0x2b5c29d8add0802)) (q (w 0x29762a785c28143 0x1faa571ca911095 0x2afe12d87db157e 0x170c1ba84b31305) (w 0xb8c1638ae30a96 0x2b8e53085f10c26 0x142c1e382f314c9 0x1ae4332871b0da2))) (q (q (w 0x2afc530828715c6 0x94408f8ad901fa 0x2b74050807704b6 0x14ec2008a53006a) (w 0x93414384f715ae 0x1dd2050c80b15c2 0x29cc1628a9d122a 0x1faa1e3c8d710be)) (q (w 0x2b44566871b8a52 0x93455fc17702e2 0x5d41e38abe95a3 0x2b84050853702ee) (w 0x286126880b14c2 0x276a1e3c0550ad9 0x290a405c22d0452 0x290e42a876b0306))))) (q (q (q (q (w 0x2afe03a80e70241 0x26f256bc54b0aad 0x29c423784730706 0x234c4ce829c95c3) (w 0xc24543499d857e 0x102c2b34a878bc2 0xe1a574c40515c7 0x1d455e4aeb8de2)) (q (w 0x47c061866a957b 0x2bbe0ec81ad0242 0x2bc62f083091551 0xf1a579c03f0381) (w 0x14a431e43c780a6 0x1fac2fb83450bca 0xc42ac4af58fd2 0xf841c34af7835a))) (q (q (w 0x7ac5478a5095f3 0x2bf62a5855495f7 0x2a5a54fc1ad153d 0x1cc439c865b15de) (w 0x178418082a4952f 0x26743f487770fce 0xc24492499d84f6 0x1f94577c2bf0bc2)) (q (w 0x3744ce4aff909a 0x267608f812101fa 0x2c061e183bf0851 0x2c0e2d0834312b9) (w 0x1a0436684c901d9 0x89c061825f0d7e 0x2bfc4ce811f0242 0x68c10381d9035a)))) (q (q (q (w 0xfac5494b05850e 0x2c1e3fb855703ce 0x2c261f383eb0ab9 0x1c74585c0e109a9) (w 0x2c3638086cf0cc2 0x166c0f3831f0c61 0x1b143a18a6f04be 0xf2c37e85b70dc2)) (q (w 0x2b5c2ab85790d9e 0x14cc5828b0914fa 0x1f5a362c501095a 0x19b2582c8090ca6) (w 0x282402780a507da 0x30c0d181ad15fe 0x2c2453e868e8cdb 0x48456c80c30cda))) (q (q (w 0x1b1403b8257023e 0x14cc29884ad0a02 0x12bc06484568cdb 0x38432d446988d2) (w 0x103420384d500b2 0x152c2cd83bb0786 0x1c1408e84690b86 0x1036043820280b3)) (q (w 0x3d439d81cf13ca 0x178418a8a051516 0x6743f487e70eaa 0x3f442e82bd057e) (w 0x18bc18c82cd00b2 0xb0c2fa87070c66 0x97c54e86bf0d7a 0x7640e981ad15fe))))))) (q (q (q (q (q (q (w 0x9340d18193040e 0x166539827b0bd2 0xaf2347c20b14f5 0x27962f486c5821e) (w 0x34432f4a7b84f6 0x97c54e86bf059e 0x3442618126859f 0x1a4c374865f070e)) (q (w 0xb3c0f3831f0dbe 0x1c408c811714a2 0x29ec0e281dd00ea 0x16f42bc86330632) (w 0x155c2ae85bf0b6e 0x5d402c8b090d1e 0x2aca02cca7302e2 0x18cc3178ac70806))) (q (q (w 0x17d4061870508d2 0x2a7408f81210d7a 0x81c0ec8aff04be 0x34653982870346) (w 0x1cf426186e915f1 0x18bc201859b1536 0x15742db8579157a 0x2bec0688ad70aae)) (q (w 0x14e41f18a73151e 0x49e22c8a2881a3 0x1784167c3151515 0x276415f87e90d1f) (w 0x47c07e85e9133a 0x1a4e03b812101ba 0x231431985b7160d 0x7740e282bd0632)))) (q (q (q (w 0x2b6407e86930346 0x34403b8423023e 0x19b453980590a72 0x16605085e904f6) (w 0x1bb41c340d1960a 0x1552336c4d50e3a 0xcaa349ca2508d6 0x175c30e499d8b22)) (q (w 0x1a1c0814a25854a 0xc2445f4a9b8e62 0xddc40487d70aaa 0x1304068805906e2) (w 0xfac53e40598142 0x2ace2358ab081a3 0x1a340fa84c91575 0x276c55985550af2))) (q (q (w 0xb8c1ab862d0636 0x3f406e80c31516 0x74c0d6811f0242 0x5dc14381a303b2) (w 0x13dc2f08255049e 0x2b2a559c501095a 0x1a34366831b0e7a 0x155c56b85b70af2)) (q (w 0x29445598abb9612 0x284256850101a2 0x2ace02c8255049e 0x15d455286bb0e71) (w 0x15ec2bb862e9597 0x2bee26180ec95b3 0x1a4c57fc5b70c5d 0x1bc457d868d0806))))) (q (q (q (q (w 0x2b2c0fa86bb0d0a 0x2a2c17183570636 0x47c09080dd0186 0x68c0c981d9035a) (w 0xf8c12a824f050e 0x2c3e56c81770a72 0x2b2c068831b1189 0x2b5c2db891e9623)) (q (w 0x2c4656c8b110aae 0xc6c2db8acb0aad 0x2c4420186350c5e 0x40c08d4b1187c6) (w 0x1a1c377838708d6 0x156455287310e6e 0x14007819914a2 0xf8c5878a8d1622))) (q (q (w 0x2842f08ab30a72 0x16412a824f02ee 0x166c2a58692801f 0x1bac18d85f50c62) (w 0x1b34380868d0e7a 0x20742f181268d0f 0x48406e86870992 0x14040688abb03b2)) (q (w 0x93c0bb84c1095a 0x3463ce884d04aa 0x2ace18d85f50c65 0x1a342aa840315fd) (w 0x28342358ab31596 0x2c3c09085e3103a 0x14e41f18b1103b2 0x3c426879d01a2)))) (q (q (q (w 0x95412781770142 0x2a6c08f400f80b2 0x15642aa81d9154a 0x441b88377077a) (w 0x1640bb800f001a 0x1f944468850801f 0x194c3f54059909a 0x12b44c140d18c8a)) (q (w 0x2a6e2358aa6877b 0x3443f4864d10a9 0x2bfe53187da81a3 0xafc589c3070539) (w 0x34448a8af4962b 0x2c661f58554962f 0x2072512c5e11449 0x11ac3364b1b8bc6))) (q (q (w 0x2c5e0078b168cdb 0x178458ec3150549 0x212a58fc0dd1092 0x9ec58f4b218c8a) (w 0x2c8e2a583c6963f 0x1a4a592c3151449 0x2bec55286cd0af2 0x1c2c34086e90e2a)) (q (w 0x2c8c58f46818852 0x6b40d180c31412 0x5dc0ec811f0242 0x15e45834693962e) (w 0xef658484ad077a 0x1c541c38aa50ab9 0x10a4070870b0dd2 0x2c241de85390d02)))))) (q (q (q (q (q (w 0x1a0608f80750236 0x1cdc54b87171615 0xf0c336855d154a 0x46c03a81d70d02) (w 0x19b65848a8d023e 0x2be42bc84c30d99 0x1c54552855d0aae 0x2c24214870b0dd2)) (q (w 0x1ba656b81cc8d03 0x197c39c86a7154a 0x77409080c30cd6 0xef43408538952f) (w 0x1a065908848877b 0x187418c82e306ad 0x178442585f71426 0x10144ef86811092))) (q (q (w 0xaf257dc4c109ee 0xd5c18c895d1592 0x212c2fb861d05c6 0x9ec34088490bc2) (w 0x14e41ff89df0bd2 0x2a5c0eb83bd15f6 0x3f45848a8d0982 0x5dc12d824f0cda)) (q (w 0x1a940e643bd850e 0x1564552854b0e62 0x1d455e81dd0aba 0x1a4c5468b09077a) (w 0x93c0bb800f0142 0x191450743bd962e 0x161430c466d8bca 0x1a062f086450bee)))) (q (q (q (w 0x1a4e3ce87a114a2 0x202440686810aa9 0x1a4c1de837106ee 0x3e05084c1001e) (w 0x115c23480cf0239 0xb14308854f0b86 0x2b6435e8a9d059a 0x5d4299825f10be)) (q (w 0x17b453784c50996 0x108c54c43bd840e 0x20412f80a50a62 0x1a1438286790d82) (w 0x3b40278b230cfe 0x47c09080c31556 0x81c0ec81ad077a 0x17b453784cd0996))) (q (q (w 0xc645228afe877b 0x9340b8853310be 0x40a234c4cb0982 0x152c0e686ad0cd2) (w 0x2aac55e86818ab2 0x77408f81210186 0x1a4e54685ed14de 0x140429c84030c5d)) (q (w 0x283e2ba8ac08d4b 0x29162c482090c21 0x1af412f80770d25 0x283c23486a50d8e) (w 0x13342658287077a 0x17b45228a6f098a 0x15e413c85c2877b 0x19fc22b86c703e6))))) (q (q (q (q (w 0x47c09080c301da 0xd5a234c1d9035a 0x1a3430686938636 0x1a942348a0f1576) (w 0x132c14383bd02ee 0x291453784c5099a 0x116451543bd8bda 0x1af653187ec88d3)) (q (w 0x178c22c80f91009 0x6643c085591457 0xef45684a978326 0x130426586bd152e) (w 0x2bfc4f088509533 0x2b0605284230d8e 0x184252ec60714b9 0x9ec524492d925a))) (q (q (w 0xe1c52e892c9493 0x97c0f6827905e6 0x1b0436a80811582 0x13c22b86ed0cf2) (w 0x2aac33f86850d06 0x48407e80c301da 0x13341438a99023e 0x1af454b83bd098a)) (q (w 0x76410384c10996 0x10a429c404f835a 0xb3452e40818a16 0x19941738357125a) (w 0x13341c38081078a 0x13042658a97098a 0x115c376870f0e06 0x30c076867f0d0a)))) (q (q (q (w 0x96c127811f0242 0x7640d6804f02ee 0xef42628287040e 0x130426586bd152e) (w 0x2060618aaa809f 0x1a424b84a3102d 0x9e6021837884bf 0xe1c1ab860d0ab9)) (q (w 0x199436f86e7064e 0x212a22bca0f0d62 0x299c33ccab10a52 0x33c06684570be2) (w 0x2a5c35e84cd1412 0x5dc54684c10996 0x1a040ee468381fa 0x1a0c0018075157a))) (q (q (w 0x19e2340c177151a 0x299a33cc4cb021e 0x31c22b86790be2 0x46c03a8aab0192) (w 0x13341438681023e 0x13042658a970d7a 0x93c12a8177151a 0x132c35e8a97077a)) (q (w 0x284007804f0982 0x32648a8afe809f 0xef62c488f31489 0x3c265804f0191) (w 0x2052007c0a10982 0x130400784cb14c6 0xe84079872c809f 0x128c24d887f08f6))))))))) (q (q (q (q (q (q (q (q (w 0x37451440a188b2 0x70222bc4590236 0xfc30f86798b22 0x1a065778af10ca6) (w 0x28f405e80930e59 0x384090806d02fa 0x285c09046838182 0x1a0a342c071151a)) (q (w 0x1fe43c68a09088e 0x190449d4683957e 0x37415284470d83 0x1a0c08f811b00da) (w 0x93412d87610d0a 0x9ec42083150bc2 0x1a0c34087e08d07 0x205442083150982))) (q (q (w 0x27fa340c841145a 0xc54329861f133a 0x5dc0ba87e10ec2 0x13c420868102e2) (w 0x3c41f878f0982 0x1cb4251887e809f 0x1a0622c81110212 0x1a0e40a85e9155e)) (q (w 0x11ba376c02f03b9 0x2a3249dc0e1019e 0x1ad4333869d0372 0xc54342499d8d72) (w 0x2bb442085e11412 0x20f4143893b133a 0x5dc55f87f90f1a 0x15b441d499d84f6)))) (q (q (q (w 0xe6c1f0846d0b7a 0x19ac38686fb0852 0x1c40eb80e10cc2 0x1e344ce811f0236) (w 0x954127825b0ff2 0x1a0c0bb8abf0802 0x5dc29b853b09ee 0x8400e872c8d07)) (q (w 0x82c56f483b8032 0x13c3418a4a933b 0x1a94193400f801e 0x1a3435886df009f) (w 0xd6c1628a010d07 0x97c0e849ff86ba 0x179412fc27b057a 0x10144ef884b142f))) (q (q (w 0x97a514c4f71306 0x2a2a12fc5e50a52 0x28b640f85e301f2 0x2a8c1ff89df04be) (w 0x1dc12fca290a72 0x8bc0ed81df0346 0x3f44ff8227063a 0xd6c18c835d05c6)) (q (w 0x43c0d1825e93ff 0x89c18e822f03b6 0x27fc08f80770d06 0xb1418c82e31402) (w 0x97e1ae82ef06b6 0x15e440c8a2b0aa9 0x1314306860b04be 0x97e1ae84c1099a))))) (q (q (q (q (w 0x84c0ed8a8d0dd1 0x1b8435886ab034e 0x2872305ca010dbe 0xd6c1ae82c51402) (w 0x73435786f08d07 0x2c245468ad714d6 0x1a0c0d3821303b6 0x1d40f0468386ba)) (q (w 0x1af412f46e9835a 0x128c23b425f8982 0x15542f084590702 0x15d42bc884d1032) (w 0x12b4580853893ff 0xf8c28585389453 0x1c5c51484d50776 0x1b5c36c87030e1e))) (q (q (w 0x77c03b82f70da2 0xa1c0f1831d045e 0x1a0c1ae835b058a 0x1304143825f13fe) (w 0x1a9c02786cc84bf 0x155c2db8a8d039a 0x69c10981db15ae 0xb14500860b143a)) (q (w 0x13e26184c90996 0x196c08d80cd0b85 0x1b4423584670d0a 0xbdc2aa85e104f6) (w 0x15ec0f48579109a 0x2804143804f0aea 0x132c37482c505c6 0x20242f08a1a809f)))) (q (q (q (w 0x182e322861c88cf 0x27fe2f086858bee 0x8bc4ed884b1092 0x119c0278235063a) (w 0xd741ad82e30982 0x97e007825f0996 0x47c09080530101 0x322233ca0103be)) (q (w 0x178458d40c98982 0x28a60e281de9437 0x322515c1a303c1 0x24c39940c984be) (w 0x19341b44a45940a 0x2f451e8a449497 0x53a533c44704da 0x13045458641144e))) (q (q (w 0x132c3f483150bc2 0x16c44584a6b80ee 0x223e44780bd039e 0x1f9c3bb8a270126) (w 0x1cec07e8755088e 0x37407a80ef0236 0x1784036807714d6 0x130426587e9062a)) (q (w 0x48450c81e094d7 0x178418a8a6b1433 0x29ae265800f0fd2 0x2fc19783290819) (w 0x624223826d06c6 0xd8e3cf884f0ed2 0xafc1b185e11371 0xd8e183806d00ee)))))) (q (q (q (q (q (w 0x48406e8a2b1629 0x3c5358363081b 0x32606484cb04be 0x9b4131874f0405) (w 0xd8e0bb8afe84bf 0x11a43a7ca670eb5 0x28ac2f1874e9457 0x3e423f474f80da)) (q (w 0xd8a533c4591457 0x3242608363922a 0x2a364c78a8a94d7 0x43403d8447111d) (w 0x2a3407a873b0126 0x1fa450285e1062a 0x5c43bb87e70eaa 0x29fa447c17502ee))) (q (q (w 0x29fe0ba876904da 0xda454bc3190c65 0x17ec12f83071486 0x22bc2be85910bd6) (w 0x5c418386530c3e 0x5d41838a7f110a 0x132c4478a7f0bc2 0x1304064853314d6)) (q (w 0x97e234875a8193 0x97a13cc19b04f1 0x1af4233807702fa 0x5ba521c2870dd2) (w 0x3d408d80fd148a 0x2a3412f80dd01f2 0x1dc52184f70632 0x1af429b82e308ce)))) (q (q (q (w 0x2bfc1ae835b0dd2 0x97e064800f050e 0x1af63f686e908cd 0x205a51cc7e71471) (w 0x1ac411a822f13b6 0x2b7420084290e16 0x1dc1ad853b0a6e 0xd7417782e70d7a)) (q (w 0x286c3c088190fb6 0x3c143825f0bc6 0x6243a7425f8192 0x1ba423380770eb6) (w 0x11a435ec7ed050e 0x1af2234c25f001e 0x3c12f84690bc6 0x384330870c84bf))) (q (q (w 0x1c403b8ae10852 0xb8c532446994e2 0x298423486bd9432 0x10045388abf15ce) (w 0xf841f288f88e9f 0xd7436982f691f3 0x7cc0f487e50e16 0x1b4e03b84690852)) (q (w 0xb8c1ae83150fd1 0x2afc14386d31432 0x14dc200874f11f2 0x3c369ca010a76) (w 0x183a3a7c25f0192 0x1c0423684b50aa6 0x24ec0298661137a 0x11a408f81e103be))))) (q (q (q (q (w 0x10045388abf14c2 0x8bc0d38a1c9277 0xd6c0f081df058a 0x21343f4846906ba) (w 0x14dc47c84011276 0x17845008abf0a76 0x3c143874f1487 0x26e23a7c25f0192)) (q (w 0x11a442689b98612 0x23e449d8401157e 0x2132522c53b0a6e 0x10342348a450bc2) (w 0x14dc47c84011276 0x10365008abf0a76 0x11a61b480870659 0x97c064800f0819))) (q (q (w 0xd8e1b1825f8e9e 0x47439d80fd147d 0x103650280dd01ea 0x19643a7c26b0b69) (w 0xd041a285a70406 0xbcc0e282c314f6 0x84c2a986d503b6 0x183c30986610b0a)) (q (w 0x11cc1fe85b908a2 0x1c408c8ae108de 0x1f943ba87d7050e 0x1ba430287e70eee) (w 0x1cec0878a3e8b4f 0x1b56502814f0106 0xb8c49985530c2d 0x77c0e2840d0daa)))) (q (q (q (w 0x223c22385a703c2 0x5dc3aa81710a5e 0x9b43b5440d82ea 0xd8c48a840c8dab) (w 0x97e064800f04be 0x68c516810f142d 0xc7411789db03b6 0xc643588227046a)) (q (w 0xd6c57682e305de 0x14dc27b8a0106ba 0xb8c510436394c2 0x178c532817d01f2) (w 0x1f6c3eb87770eaa 0x2984210800f06c6 0x100456e84290e16 0x1dc064853b0a6e))) (q (q (w 0x1ad4344810286c7 0x28041ad8aed045e 0x30c0ef805314c2 0x1af2029c11f0242) (w 0x14c3ed87d70bc6 0x10040f081a714c2 0x103629d8add0a6e 0xd8e064800f06c6)) (q (w 0x1a2657c83e11345 0x283c2ae822f145d 0x1af61628a0103b6 0x142c1e0831d1439) (w 0x1c0c3878b010852 0x69c17b86d10dae 0xb142008a010d7a 0xb8c50c80770d12))))))) (q (q (q (q (q (q (w 0x1ba4143835d06b6 0x286c29d85370802 0x41c08683d48a17 0x28e443f839f092e) (w 0x116427784dd0946 0x142c3ed87770fd2 0x97c007853709ee 0x15521b1c3630192)) (q (w 0x18c2344c5750af2 0x24541b146bd8bea 0x1c3e2cf88e686c7 0x1b4e1438a430da5) (w 0x178418985911131 0x32400786d28627 0x17844dc436386c6 0xd8e48a8362911f))) (q (q (w 0x1b40d183f10089 0x77c0ed873b1472 0x26425d8139027a 0x5bc0b581c500c2) (w 0x2814087834514f6 0x1d540b8871b0fd6 0x27e2022c17502ee 0x5bc545833b116a)) (q (w 0x149c04c843505c6 0x13c43f48a3911ae 0x178c27980f909be 0x1d3a09cc10f0fce) (w 0xd0431882030b2a 0x71453d83190676 0x196430781df0b0a 0x1ddc30285ed0b4e)))) (q (q (q (w 0x5ba2d3c6250fce 0x80c29380990676 0x138413582651472 0x169c3f48a7509ea) (w 0x43c09c87db088e 0x1f9c3bb81710a5e 0x1140ba81770eaa 0xd8c12f80c9001e)) (q (w 0x26421a80ba808b 0x11648a80448193 0x178c22b80fd0141 0x28f4086872c8143) (w 0x4e60be8a05140e 0x240c4f685ad0c85 0x1d8409c826b04ca 0x108427b805300ee))) (q (q (w 0x132c177853b0a6e 0xd6c18c82e30f1e 0x14e2f2817706ba 0x21042f280a1102a) (w 0x5dc1ae82e313fe 0x3f40e282bc8273 0x286408f81df0b9a 0x841bd425f8632)) (q (w 0x28d424a801d06c7 0x128c26f84f110fe 0x1e3c029881508b2 0x14dc27b85e5107e) (w 0x14e0bb81390982 0x13dc0298ac31081 0xc6409c84c10a6e 0x1f84007817706b6))))) (q (q (q (q (w 0x8344b04053808a 0xaf403a81c503b6 0x17a413d810f04be 0xb140298843063a) (w 0xd74171835b0632 0x3c14387e102ee 0x14e022878d107a 0x4e61f083e510c9)) (q (w 0x5fc4f6826906d1 0xc1c12fc64d0672 0x1e3c265853709ee 0x115c050881488af) (w 0x2862f2888d1082 0x115c40a868113c1 0x2a1c42044578bca 0x130429b84f708ae))) (q (q (w 0x20fc3c7864d0142 0x1bf439b858a8143 0x183c09c821308af 0x2834265853b11ae) (w 0xf9422b45a78bda 0x235c30784fb0426 0x298c260853b0a6e 0x17b435285a7102a)) (q (w 0x28442187f9107a 0x169e3a2859a8143 0x286050888f1081 0x1cb22d6c6f70e01) (w 0x1a062238a3d13aa 0x5d43b08a0504da 0x11402980a102e2 0x17ec170400f801e)))) (q (q (q (w 0x14e0be8680808b 0x1562050c5ef0c25 0x2045538681835a 0x47c09083c70186) (w 0x101c478474f8a96 0x15644ef89db070e 0x1d3c03a81d903ae 0x1e1414388250a96)) (q (w 0x75e23288270fe2 0x2a2c0d18ad71049 0x75c1ae82e30c1a 0x1f7426684c501f2) (w 0xc644ae41d78bc6 0xc0417185a106ae 0x75c41589ff0c8a 0x75e3ee87871052))) (q (q (w 0x191447385a10601 0x954361474f93fe 0x219629b825b049e 0x3e411788e51515) (w 0xb8c17780770d86 0x21941ae835b081a 0x13dc3a7882b081b 0x20a42f381d70a6e)) (q (w 0x11943ee87850f0e 0xb9c34941d78bc6 0x93c12a86b88d27 0xbbc18e868c8d87) (w 0x1b0c1ae886586b6 0x131435286fd0d26 0x2c42447c5ed099a 0x9541278539161e)))))) (q (q (q (q (q (w 0x764343812091e3 0x9541278a7d1576 0xb3e07c82ce8d0f 0x24ce2f18b090346) (w 0x23c425685010d0d 0xc743414687911e 0x20ac499868706b6 0x1fc43c28287111e)) (q (w 0x178c23287dd104e 0x223e18e835a8d07 0x2bb456e8a5310c9 0x209c3f8878511ae) (w 0x14dc27d853b0802 0x2092432c00f1046 0x2ab41f085550a96 0x2194285825b152a))) (q (q (w 0x14dc29d840109f6 0x11940eb882d0d06 0x3c41187dd0fe2 0x20ac18a89fe83af) (w 0x1d3c415450b8996 0x1b4c29b84f7006a 0xa1c31285e70a16 0x204441187871052)) (q (w 0x13a341c00f03ae 0x1a1c1ae835b063a 0x132c264882b0bc2 0x13e41387f10f0a) (w 0x23e412d84011541 0x13c36985370a76 0x2044341882d141a 0x1f7441387f103ae)))) (q (q (q (w 0x1032027c00f1046 0x11943ee85370f0a 0xcf44f941d78bc6 0x179c32287871052) (w 0x103641586450626 0x130429b84f703ae 0x75e0078823009e 0x1032341c6450625)) (q (w 0x75c40886d3006a 0x14dc27b82870c4a 0x3c411804f0982 0x75e279882a806b) (w 0x1b4c47c83151511 0x17840eb8811157e 0x20b443284fb1056 0x14dc29d8401006a))) (q (q (w 0x1e143ee804f0982 0xd600788230fe2 0x53a027c24d1521 0x1d74136818908d2) (w 0x13c374846700ee 0x142c408830701f2 0x1e1c41482870982 0x2a420ebc64d0fe2)) (q (w 0x11a6126840d860e 0x103403b826d0eb9 0x1194374828708ce 0x9a44f6440d8fe2) (w 0x19342f38333159e 0x142e49d881088cf 0x14ec56e8469081a 0x208c0eb87850a6e))))) (q (q (q (q (w 0x6400e874883af 0x14ac206c8290042 0x119a343c4b908d3 0x29dc1fb86870f0e) (w 0x20ac2f08309111a 0x3e455441d783ae 0x1b4e2f183070d0f 0x1a1a3a7c4cb1022)) (q (w 0x2b7428585e305c6 0x14dc29d88d714a6 0x75c41687850e9e 0x75e0078823006a) (w 0x142e15f833106c9 0x2bbc285877f15e5 0x194c18482bf15e2 0x3c01a81d71056))) (q (q (w 0x9b4183865c806b 0x5dc3ee81750eba 0xc9a007c00f006a 0x17a445c40358dc2) (w 0xc4c19e863c83af 0x135232ec5f70c8a 0x772343c6c70e32 0x2acc346474f838a)) (q (w 0x2196227846c8eff 0x27b245ccaa10a71 0x1562478c64d065a 0x1d0c2cd49338a96) (w 0x25861f2860e9277 0x268e136818306d1 0x14da4dcc0830175 0x91c4e849f98802)))) (q (q (q (w 0x27461898a1311ce 0x80c18085910c35 0x140427d86fc940f 0x140427d8700942f) (w 0x214c0108a3a9433 0x28860e985589437 0x14da516c529103d 0x43c4494a2f8996)) (q (w 0x28fe212853a9477 0x290e13482630405 0x29162c1863910a5 0x294e0cf819b053d) (w 0x1d9a522c57f1489 0xe841b14a6584da 0x99405d4363873e 0x21fe22c887e94d7))) (q (q (w 0x29d61cf85270929 0x269253bc0f308f9 0xa82249c49311a6 0x29dc1bd480f901e) (w 0x21fc22c83a1074e 0x29de1c983b891a7 0x53a53dc5ed0c5d 0x13bc4394a7f8112)) (q (w 0x25c05d4a878b1e 0x3e44a44a8984ca 0x2a5604980b49293 0xd72527ca4f04b9) (w 0x3e41524a9985de 0x2ab6405835a9547 0xe6a558cae90a71 0x1bbc39b4abb80ae)))))))) (q (q (q (q (q (q (q (w 0x14ea55ec58b0712 0xffc2b349f993f2 0x2ac65588ac18806 0x1672564c59d13b5) (w 0x9641ae4acf8e7a 0x2b7e28f849495a3 0x11ca574c1070e59 0x15a2579c38501ce)) (q (w 0x16dc3218af98b2a 0x184257dc6130bd6 0x19444574aff85da 0x10ac2a34b0789da) (w 0x91404e4b0b8a36 0x257204ec16b02d2 0x194430c42458bce 0x264e4c989b2961f))) (q (q (w 0x1caa30ac5870c29 0x2c4601089b38032 0x74258bc1cf0565 0x257258dc0690486) (w 0x194c4c94b1f8c92 0x8400e89b29327 0x268419683669367 0x2c9e32987a69643)) (q (w 0xe22594c38f0381 0x702595c65b0dce 0x2fa596c2a3127a 0x116c23f4b2f810e) (w 0x275e12389d69663 0x2cce082810b0e55 0x1caa59ac4590935 0x2ca423c4b3781de)))) (q (q (q (w 0x2cee03281d09673 0x221259ec1c50565 0x103a59fc30f09e6 0x24544b744098812) (w 0x2ce62538b38881f 0x8dc0e84b418546 0x2d16272861e9687 0x2d1e159806102dd)) (q (w 0x2cd21b5c18f06d5 0x3d459b4b358222 0x55c0ae8146966f 0x131427c853682bb) (w 0xbbc4ce835c9693 0x129422185469697 0x12b4259846e969b 0x230408a848a8967))) (q (q (w 0x23061b8837506e6 0x1fd432b818d1359 0xafc401877d0996 0x20241b8837508da) (w 0xdd40748470969f 0x2d3c3e04b5186e2 0xc2411e4b4f96a2 0xdd415f8b4f0ca6)) (q (w 0x8f65a887c106e2 0xdb41b382dd1169 0x63428b8b4c85bb 0x17b42e143678cae) (w 0x11dc020847a86db 0x22d62658a708083 0x14fa5a7c5a10c7d 0x11e25a9c443094a))))) (q (q (q (q (w 0x18725aac0f7071e 0x11242a24b57861e 0x23825adc65116b3 0x15025aec37506e6) (w 0xdcc2454b5f8862 0x146431f4b6186ea 0x105c0b74b638b3e 0xddc1b888f6882f)) (q (w 0x2d9e187861e96cb 0x1fc25b4c6570a89 0xb7414e4b6b8916 0x2db628e863e85bb) (w 0x2dbe2cf852b0c7d 0x267a42cc5df10b1 0x177c4f34b718c96 0x2dd65a887ec96e7))) (q (q (w 0x2d743fa4b778f82 0x11ec1f8847c96f3 0x2df612d835a96f7 0x15125bfc5950acd) (w 0x6142a34b81831a 0x10f4218801c9707 0x2e1e1d18496970b 0x128c51bc5df146d)) (q (w 0x17845bb4b8988b2 0x161442c4b778bbe 0x145c252889a9717 0x2e3e21b8540971b) (w 0x15125a6c5151699 0x1dc0904b918886 0x2e5622e847a9727 0x15025cbc2390b69)))) (q (q (q (w 0x19544524b998a36 0x2cfe2ef8b3e914b 0x105620984150c7d 0x2e6e27581810a81) (w 0x12fa5c1c51d1705 0xbb41474b9d89b6 0x2e8626588fc973f 0x2e8e2208089017d)) (q (w 0x2c0e2f286451605 0x15524e8c64513a1 0x24225d2c37706e2 0x117c24c490988be) (w 0x2ea62f482bc974f 0x121c2e187f104e2 0xdcc18c862d0c52 0x16725d5c37706ea))) (q (q (w 0x179c4a64bad8462 0x13dc2ca85f7129b 0x121c2b38809101a 0xdd41b988b511c2) (w 0x177c23b4baf86ee 0x179c55c4bb189ca 0x1c3e28c870e9573 0x6f25d9c6a90399)) (q (w 0xb441ab4bb5843a 0x9cc14885c30226 0x72c35386b105ca 0x159c2ac82310362) (w 0x1fe45b287fd13be 0x1de41ba83730916 0xddc1b8800d1002 0x25344064bb78fe2)))))) (q (q (q (q (q (w 0x165427b85eb0c4e 0xd5c1638ac49773 0x444008779158e 0xd6c5d58326958b) (w 0x1aac36f81cb04aa 0x2b140f386b70d92 0x8c40e28011001a 0x11c425387ec801b)) (q (w 0x340bb81130fea 0x159c2b68bb90b86 0xddc1b8837506e6 0xdcc245848701fa) (w 0x365db87f106ea 0x2b162f383450579 0x128c006c00d0ff9 0x9ec5bb8b1c9757))) (q (q (w 0x22d425287f496ef 0x15640d18b771012 0x1f0400683770ff2 0xdc423880dd16a2) (w 0x365d587ed06ea 0x2dde1bb83710ab1 0xacc07e811116d5 0xbe4518832f039e)) (q (w 0x2ddc0d189250546 0xdcc13d85e3057e 0x1fe41ba88030efa 0x1ea2088c23d0fda) (w 0x1fe408887c116ca 0xd5a006c00d0fae 0x1f41dc411185da 0x640108732847b)))) (q (q (q (w 0x9f23bec81b003a 0x240c17f827d867e 0x28c613582650406 0x2dae1f584ad0795) (w 0x159c2b682310395 0x278e21789e296ef 0xa8a5d5c1170a71 0x34c4bd4bb781f2)) (q (w 0x91619e824492f7 0x186411082d70405 0x1f641484bb98c3a 0x179422f8ade8fb3) (w 0x2eee178861295bf 0x185a44bc4e3112d 0x2ef6178828f041e 0x2e7a5dfc3ff0739))) (q (q (w 0x21825e0c193032e 0x2f043b84bc389fe 0x2f1618387749783 0x11fc5e3c4c111ad) (w 0x1b41c089989793 0x3c0ee83950f12 0x15643b687910ada 0x170c22687850f1a)) (q (w 0x6640c98197032a 0x114c1cd49998bda 0x15a42b685970d8e 0xe1c37386f30f22) (w 0x1e3452885590b0e 0x140cb81950b86 0x1de40cc81930016 0x26645e5c5ed0f2a))))) (q (q (q (q (w 0x1b9c382859c9333 0x277c4ed8387072e 0x29443c885590b0e 0x64c00281950f1a) (w 0x266a382c1eb0332 0x234e2f184a311a6 0x128c46981d70e3d 0x644382878508b2)) (q (w 0x21fa38fc7811332 0x2664382487f8946 0x1c7c3c0887f0f0a 0x1c7e241800e8e0b) (w 0x16d432587890952 0xe042ca83950772 0x15642c285690ada 0x111c3c68a510f22))) (q (q (w 0x93412d806d0e9a 0x1dd4254ca0103ba 0x64c0ca82bf0eda 0x11944cc87a10332) (w 0x65425448d38e0a 0x1e8423281990326 0x12a63b687051332 0x244c0e84705978a)) (q (w 0x194382864d1382 0x278413d88d31382 0x26643d084a90eea 0x1c1608782b88953) (w 0xc4c1228af90f21 0x1e5c0c881950c8a 0xc4e254879d0332 0x1e443888ab10851)))) (q (q (q (w 0x5dc29c858d0e6e 0x77403b81e50332 0x25da469c193032a 0x1e5c0c88993151e) (w 0xafc3ba879d03d6 0x1dc1f488d30eea 0x7742ac855709fe 0x1e843c6800f1402)) (q (w 0x64c0ca876d0626 0x772189c4a90332 0x1d340c9819500ee 0x1e5c0c8865506d6) (w 0x12a43ce82bf0eda 0x16d20c8c3130f12 0x155c2c2879115f2 0x6640c981950f1a))) (q (q (w 0x93412d874d0892 0x12a43ce86511402 0x6443ba83130f12 0x172c06d41918eda) (w 0x12a62c285568627 0x166c21487110e85 0x14dc1f1862f0d4a 0x1e5e27f81770a72)) (q (w 0x234e2f684ff0c5d 0x2552489c58b0c21 0x272c17c495582e2 0xe1a4bbcb211342) (w 0x142ac85570b0e 0x2f02002c1990326 0x5d429b49938322 0x2686089848c9333))))))) (q (q (q (q (q (q (w 0x6245e58a410f41 0x77412680770e9a 0xa3c3b682e31402 0x6443b88193032a) (w 0x1d364c98775032e 0x292a3b6c2e31521 0x25443b849938312 0x1d363a689cb8322)) (q (w 0x22fa500c4cb08dd 0x65c14948bf85c6 0x292e0c887710326 0x294617184f30c39) (w 0x262a547c5d508fd 0x177c528498b81ba 0xbf62d082fc94a3 0x170a57cc4130a91))) (q (q (w 0x6640cb84530be6 0x13561f184d49643 0x279a47fc4ff11fd 0x1e042ef844b094e) (w 0x2f063a6879d1396 0x170c2f5865114a1 0x272c3c081991782 0xa3c06e874d0f3a)) (q (w 0x1dc452581970326 0xd040b741998322 0x6643c44095812a 0x1522528c8ff0333) (w 0x61c5e0c443094e 0x1e042728655178b 0x2f2e3a6879d1396 0x122436e831f066d)))) (q (q (q (w 0x14dc17a81130da2 0x1e2427f8a4b051e 0x65c52887751796 0x7c40f581e50326) (w 0xcde0c887710e9a 0x14e4089831f11a1 0x1b6436e871709aa 0x7ac0f282f50da2)) (q (w 0x13fc4e5874d03e2 0xffc2dc88e083cb 0x1c6436381eb8d4a 0x5dc29c84d507c6) (w 0x292c590828f03ca 0x1de40c9819709fe 0x1dc44e5874d0f2a 0x6660cc83370322))) (q (q (w 0x182a0f2c28105c1 0x17dc14782e309e6 0x64c0cb81990f42 0x1e744e587810bbe) (w 0x6660c887710e9a 0x25a20f8c17706b9 0x25443c043378996 0x177c25089e68c17)) (q (w 0xc3c45b46dd88b2 0x1e14251860a8e9b 0x182e0c887710332 0x101c1cd86f30dcd) (w 0x6544ed89df000a 0x1e743c881990016 0x1e0422c88b30f1a 0x65c14980dd1396))))) (q (q (q (q (w 0x182c0cc87850326 0x1d32002c1910ee2 0x192c3ff400b8ca6 0x64e2f18a668323) (w 0x2cd20cac26d15b5 0x178445241978bd2 0x182e2ba8b6a8333 0x26b23a6c4cf15cd)) (q (w 0x179c32e4771857e 0x1dd62f189488cbb 0x25da3bcc5e113e9 0x19541b547818c9a) (w 0x1e162f08a0686d7 0x2d021dec2070779 0xf8c47c4789927a 0x1e461f18adc8f1b))) (q (q (w 0x274209cc4cf0271 0x178c3c447958bca 0x130c26483ca8f13 0x1e862a588f68f3b) (w 0x87c23f80430381 0x22bc512861f0baa 0x177c27980f9062a 0x1ffe0d98292843f)) (q (w 0x22960e4807103b9 0x2d62459c0051655 0x138445748d18c96 0xfcc30f48af8bf2) (w 0x23de222854887e7 0x23e622a80ff0915 0x20ea4a4c5e7156d 0x179c2ee483b907e)))) (q (q (q (w 0x1364274883a92a3 0x8845dc89ec92ef 0x20ec28788e70b42 0x25dc44586190b1e) (w 0x17dc3c7883f0e1e 0x110c253853e8e1f 0x47c0618aa692ef 0x12224d6c0050242)) (q (w 0x6342a449cb81fe 0x195c22184a709ce 0x3fc1cb88e893a3 0x23a60028861090e) (w 0x279e36687250a11 0x27d6267892308d9 0x1632503c2070371 0x16f42ac8555041e))) (q (q (w 0x640108022944b 0x150a525c767003a 0x13ac2a24a5195f2 0x12845d84a67887a) (w 0x10ac28c8544956f 0x2b7619c899e95b7 0x184a573c0e90f35 0x5cc5684af985de)) (q (w 0x8f61c7823c95a3 0x29de00a807b14ed 0x2c862f985030c5d 0x1a32595c6fb0739) (w 0x2cd600285030a0a 0x625a0c2730c45 0x25225b5c43f0866 0x176423f4bb18c8e)))))) (q (q (q (q (w 0xf8c29b45c98b92 0x1448f43e38a72 0x247e00289a88bb3 0x23aa3f7c0050fdd) (w 0x143fb48eb800a 0x196e002865a8fef 0x197a009c0050025 0x144de465f800a)) (q (w 0x19ae002866a9353 0x199a330c0050cc1 0x1435c4667800a 0x1aee00286ba8d73) (w 0x199235ac0050d69 0x143584665800a 0x7d600281f48d63 0x28224dec00515c1))) (q (q (w 0x143bf4a09800a 0x1a36002868c8eff 0x1b0a563c005158d 0x1454e46c3800a) (w 0x28760028a1c953b 0x2c3254dc0051535 0x145554ae1800a 0x20600280809557)) (q (w 0x2b2a553c005154d 0x143ec4acb800a 0x1f66078872a800b 0x135626a86cf0e39) (w 0x1a3238ec6670d71 0x1eba586caa104b2 0x16325dcc8230356 0x152c3d0855707d2)))) (q (q (q (w 0x196c3374bcb8356 0x1aa40e5466f80f2 0x743ac4bcd8d6a 0x2f3e41a80210032) (w 0x12625e8c66b0795 0x2f4e23085e90212 0x54e0a68153029d 0xa4a1f8c3f107e5)) (q (w 0xbf458f43f38356 0x88c110814e85fb 0x1b1c38c84d08447 0x88410c8368963f) (w 0xd60fa80348433 0x2f5627e84f90e01 0x190a5ebc22d0b35 0xdc1dc4bd9867a))) (q (q (w 0x11fa01bc38f08f2 0x198a07dc5e301f6 0x19943734bdb8356 0x1c0437b839c97bb) (w 0x17142e9880e97bf 0x160c2f0861a97c3 0x2f6c41d4be38afa 0xf5c1e9861f0982)) (w 0x5edc57d07b6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(5,16980222145),(6,1777731),(7,99512312578089),(9,1805979735667294212),(12,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(26,4649056922773817245740),(27,8117540287063663362181),(32,9003002018649834406021),(34,1139515171947372722),(39,140200686092337),(41,96766822326372),(44,8117382613242311696448),(64,25389877416324768745963524),(74,8191142586632828493959),(78,67102983767830900373586054),(80,68725651497020),(98,155035032051733),(100,932341890627543180),(101,155037179535383),(104,141295700901952),(125,8117526774614708363397),(136,562985691710398496),(145,8117414168678689243269),(147,1098999269787607188),(151,1126021967399051411),(156,68725181653069),(169,1004423675800354956),(174,1004423673317326988),(200,1148541614803321039),(201,990910129817288885),(202,140200686092433),(203,972895731307823239),(204,9335178524913699397813),(218,10773132750418941878276),(219,10773348923201055662084),(220,10773348927599370608644),(222,98967590576260),(223,12081004709),(224,11544076420),(225,12080947332),(229,1324083581899038726),(230,1324114368627269638),(232,11678310534),(235,118761685926023),(242,137451705696443),(245,4685909891720273322016),(248,53330676514864),(250,1806001728584532012),(256,1098981675722277045),(268,9445800424966601416864),(271,140754468642997),(273,1067474069577007252),(285,68009752131199995640807559),(286,7969952820925654245509),(288,11208351878),(290,77380661434355422365843618),(292,131401304367238),(303,9408947485158948700322),(307,8633945523490613641361),(316,108312969494662),(318,1148555356550946997),(334,846777897163456660),(339,633901773306150848435022217376),(345,104465954029718),(349,46732801212438),(359,1139544860438995108),(366,5192876272810820787438569567510676),(368,1126004373065261234),(380,8633945525140149616802),(381,1053948428361777314),(382,631425893670486598187381924002),(383,1053946228801650850),(384,9335106447525834768546),(385,1139539361270186146),(393,9039706321523815121043),(401,174830805057599),(402,4501460462632102674469),(405,1053948428495978658),(406,9408893426020367302818),(411,4612122914324513988628),(414,1148546560659128482),(433,70730204196258027511496836),(435,15101255873),(437,76473192180267822750122129),(438,572025878730129458),(439,80273342496835),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(451,1459212463857246212),(452,1459221259950268420),(457,116561924366468),(461,1468220762757849094),(462,1468229558850871302),(466,117661570228358),(478,68726255132717),(483,56631425687559),(485,15053020595190753755202),(487,923326993851793540),(490,932334193106534532),(492,986377388634980484),(494,119860593524899),(497,53332622811168),(504,1153060606586691772),(505,454892702778335252),(516,38387453479846891496267846),(518,981902380337037398),(519,9371815283684847378472),(522,1153061706366836926),(523,8191295734861366821014),(555,269902968788186869195566759980),(563,1148539963723653282),(564,9408843900169905340502),(572,990910679573102740),(576,9261364524272049627284),(585,968389931717558406),(587,999917878962077846),(590,123709488226454),(596,130298906689572),(601,52232909922324),(618,2515281262251981731508037960171586),(645,1153027620096876720),(680,1098984424568430756),(693,118781463224089148897263634),(709,1639370194458083372),(710,1639378441399271468),(717,1648378493358686254),(718,1648386740299874350),(723,1837529677708247086),(726,12064648055249806393410),(740,1022438075987951764),(748,314473646127153998484904353836),(769,1144052860663316666),(773,15053034108739421585474),(778,4612235513113438953532),(783,1153060608667254972),(785,46733271146546),(799,1153061708313116862),(800,1351821),(813,1751936540138848260),(814,9408979016955356160162),(815,1769950938648330244),(816,1787965337157812228),(817,414377898519330836),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,140204712845502),(823,19948751844240868136501252),(824,3252489),(825,3318025),(826,3350793),(827,130300517498972),(828,139104127066244),(829,3318031),(830,3350799),(832,454917442997919749),(833,140204712566957),(834,1148557009576755388),(835,307041169708493863709275947074),(836,7181475908),(838,262470492037476332793191841836),(839,139100368961684),(840,3186971),(841,572025876515348512),(842,3318043),(843,3350811),(844,3350817),(846,3252517),(847,3285285),(849,3350821),(850,572024229395554336),(852,3252519),(853,3285287),(855,3350823),(856,1769972931565568044),(857,1787960941393371154),(858,1783483730447679532),(859,1801471740275482642),(860,1819512527466643500),(861,1842030525603495980),(862,69826370846779),(864,936845490590457992),(865,14905446628855839596585),(866,1108003718585270438),(867,14352044320389790793794),(868,1769946542883889170),(869,1819486138784964626),(870,14499618272979467206722),(871,14794766178158820032578),(873,14295769269),(874,1144020420103487504),(877,3350845),(878,1139534415213011092),(882,129202415255684),(884,55528558764037),(885,3252549),(886,184668476852469765),(887,3318085),(889,3187015),(891,3252551),(892,3318087),(894,14942340130748496445506),(895,14499546213186808733714),(896,14610298737421724516418),(897,3187039),(898,1108003718182617254),(899,3219805),(903,77380661434359821083877476),(904,3318097),(906,3219821),(907,3318109),(909,1004420927289540672),(910,262463237744553761983627837444),(911,118209647484969),(913,80273342496875),(917,80273342496808),(918,80273342496868),(921,954843394345042004),(925,864771401797632064),(928,1134987379439861884),(931,1143994578694602878),(932,963850593599782998),(933,80273342496870),(934,68726255427661),(935,91811972677640),(940,1008886589873487968),(950,140200685994045),(952,9445786914167115235488),(954,70730019589193056174588066),(956,9445872497403912192181),(957,810728206269186100),(958,981901280825409620),(959,21103644601263457654040081686669410348),(960,77077654945955001257967776),(962,633901773896631307477961785506),(964,68010194880083211127767188),(966,55531042119757),(968,68726255394893),(970,77078356106898279945904290),(971,314473645979557524047927820304),(973,486444288650321940),(974,123314344747336099095494722),(976,463926291520200745),(981,486444289657053225),(993,454900949786730537),(1004,959348643239854120),(1015,2150098844208105591415721020260358),(1017,9002839869819446263945),(1019,2048766033420227578026672261546020),(1021,9445746397716005191887),(1023,454892702778163205),(1026,9003002017000365129797),(1027,532369834048249402894339637383),(1029,56631627227183),(1031,9002857885867424759941),(1053,119860593524836),(1067,463924093772251215),(1068,1139548160517644476),(1069,101167217877125),(1070,1107989974287294614),(1071,69827377741886),(1072,51682885672982),(1073,779213455983067284),(1074,50583642480708),(1075,108313439240333),(1076,1103494072113733764),(1077,9408812373322977894598),(1078,1153061708313116883),(1079,1013432525396541492),(1080,51682885394454),(1081,9445881522748330311893),(1082,50583374045204),(1083,9408852906269715611798),(1084,846776246486589580),(1085,1112492474201464980),(1086,9002984002601855647877),(1087,118211795656837),(1088,1134995625105686592),(1089,60480052568134),(1090,9408979022452780179644),(1091,12950091770787864870978),(1092,1153045214564942040),(1093,9408979022453115945148),(1094,1148557007965921461),(1095,571992890025566240),(1096,140200081932438),(1097,140200082030742),(1098,968383332164452484),(1099,9003024536647971258573),(1100,9445881522748867313852),(1101,122060287959175),(1102,9113790554088039424148),(1103,990910679573176468),(1104,1148549309102653602),(1105,9445872513898734330044),(1106,56627600588807),(1107,9445872513898734166197),(1108,1148522370933604502),(1109,1148541612990840974),(1110,1747442840008957956),(1111,140754468692149),(1112,5192923329947815094563755007525026),(1113,30225949706249592599789572),(1114,68725986992195),(1115,140754468577468),(1116,2150175606767775954911349197504528),(1117,118761551667347),(1118,139100570427540),(1119,1153060607592603709),(1120,47834460610569),(1121,1013428677844189334),(1122,69825498669118),(1123,116010826121366),(1124,9335052421375286984858),(1125,46733808001044),(1126,9445881507353825247392),(1127,1153060609606820021),(1128,9408852909568585629841),(1129,572025879535558743),(1130,118761551667348),(1131,69827377725500),(1132,9371954918370892693659),(1133,628941247698974383220416757902),(1134,68725651243059),(1135,45633759518740),(1136,572010484829143110),(1137,274854729019115366590001463342),(1138,90712930852902),(1139,9445881522749001547998),(1140,144296839291692997547935750815164783443972),(1141,2150190453584585897409895756611588),(1142,999903580948406414),(1143,130300517498940),(1144,77078097852481246535712930),(1145,67627213692964),(1146,16980336855),(1147,9445746396616224669841),(1148,5839044627),(1149,454892702644117542),(1150,563000536660975669),(1151,572010485164728385),(1152,1153061709118619886),(1153,1148555905367113890),(1154,562985691106377760),(1155,10805075984),(1156,1108005919353659542),(1157,77379886400858658216100000),(1158,114905475416096),(1159,69827377856604),(1160,67626139820052),(1161,110016861820443817507520556),(1162,14429986997),(1163,53330676187144),(1164,999903583431557270),(1165,103912238432348),(1166,22542136033297),(1167,314470321470415540720478142508),(1168,10805764116),(1169,563017029805252677),(1170,1098981675520925860),(1171,50583239688245),(1172,105011884277870),(1173,563009333223923732),(1174,563009333827764284),(1175,10804690952),(1176,864795044452089920),(1177,56631627382820),(1178,1126021967399051474),(1179,140202498285778),(1180,382843355278901268),(1181,1819515279198765102),(1182,9002839869819446468756),(1183,46732801359908),(1184,53332622835777),(1185,604171565363175416226478964773),(1186,69825297104947),(1187,436895898602676292),(1188,140754603188446),(1189,563003285574426677),(1190,140204511707358),(1191,1148555360443678815),(1192,9408965511654300860594),(1193,9408965512754617868478),(1194,122606351818844),(1195,7121298999747529801873),(1196,1126004373065261210),(1197,9999482902),(1198,9445881522749001547966),(1199,47834460635158),(1200,563017029805285453),(1201,29139205685253),(1202,990895282853150867),(1203,7674638263316085088398),(1204,563000534983155732),(1205,562985691106394132),(1206,7674624745369370738828),(1207,1144031959606616104),(1208,959382181297438867),(1209,14295416979),(1210,1148553160883421371),(1211,1153045214564942037),(1212,990912327162527892),(1213,999887088206897294),(1214,563017030140862524),(1215,9076811516241478590614),(1216,292766963879641105),(1217,311992929939422362203222278210),(1218,113260906021007),(1219,4612140928723359014953),(1220,8302025743849005645984),(1221,990910679572062229),(1222,59380406312996),(1223,990895283188793492),(1224,8117414170329366134932),(1225,9408708776786176376977),(1226,1112492474201464965),(1227,7674638264415596716168),(1228,53332622934033),(1229,118761685827731),(1230,68725651152941),(1231,9445881521099733999806),(1232,423386198426525717),(1233,1153027620231151761),(1234,950360687317794950),(1235,1107994922089595015),(1236,262468981064678267941168398340),(1237,563009333827960868),(1238,3099395315890183536646),(1239,9445746396616225038496),(1240,9445872500154570481824),(1241,1053962173398220840),(1242,9445746394417134698656),(1243,9445746394417134690464),(1244,7674638256168252850309),(1245,1071953480082833553),(1246,262473817100029646078455365636),(1247,382843355748802580),(1248,1148524020201046182),(1249,108308674134052),(1250,846777897163235461),(1251,990895284665188500),(1252,77380476926381189179605116),(1253,51682885648403),(1254,9408852906269715513494),(1255,9076626844463137890439),(1256,15101239489),(1257,8191210148874247389329),(1258,936845490254913671),(1259,1108016912322150575),(1260,1107986675551035542),(1261,60480052568102),(1262,999900284091367574),(1263,56631627399206),(1264,140200686035094),(1265,1071978770998018193),(1266,118210252128422),(1267,311992929976338370547801489474),(1268,106115221471382),(1269,69827377872958),(1270,77380661402821425928437922),(1271,1053962173398220902),(1272,262473514794756239832709087236),(1273,9445881522749001416894),(1274,563017029335531597),(1275,91812442480676),(1276,53332488609824),(1277,9334975842585475760268),(1278,7822234720708013883476),(1279,1148557007965880501),(1280,563003285440184340),(1281,968371786755506323),(1282,14429888659),(1283,10773348927599706152964),(1284,3173137230899041058820),(1285,46731391844371),(1286,572010485097603104),(1287,7181475876),(1288,1153061709319692478),(1289,9445881522747390746814),(1290,1098981675319328805),(1291,122408425186410819356295234),(1292,119688342092277903713206338),(1293,1144034165945630846),(1294,37480611392548597437677612),(1295,140204712845505),(1296,3726683693039495749671),(1297,11879620740),(1298,13429788187545255379012),(1299,105563921317904),(1300,91812442480648),(1301,9003002017000365523125),(1302,1004420928631717972),(1303,563003286044188704),(1304,9408893419422357930129),(1305,1139529467276443829),(1306,1148536666665402575),(1307,1139529467276443853),(1308,981897982156210240),(1309,140202162454706),(1310,936845490254913669),(1311,436899746557460497),(1312,1148524020469465248),(1313,1053948428160475298),(1314,1153056760309465214),(1315,7637744768020833730696),(1316,1107991623957389462),(1317,981897982155816976),(1318,869298094323663008),(1319,17614096554156082120596519043035627536),(1320,9445746396616225054880),(1321,1098981675520925859),(1322,9371914346387263750270),(1323,563003285440167968),(1324,16912310332),(1325,14314961665113761153068),(1326,37782953708079925550268453),(1327,465518653411004255550139629704),(1328,8389484636),(1329,120960709206197),(1330,129205569724432),(1331,1153045214564819104),(1332,11953868503918561271817),(1333,7674633752568625479820),(1334,68725651243067),(1335,69827176046639),(1336,6174711875),(1337,69825296998447),(1338,1108004270019068111),(1339,65289816615538114251858055),(1340,77379960255384546129690686),(1341,69827377872990),(1342,37480722203628425615786033),(1343,8117490733720645304465),(1344,9334921800491338170528),(1345,8523702334),(1346,106115490029744),(1347,1153061709319676109),(1348,936844940499099788),(1349,1098981675319459988),(1350,9003002003254523723924),(1351,9261364524271848161428),(1352,140200686092464),(1353,37480722203628425615786028),(1354,6493974569610130817159),(1355,105011884277854),(1356,562985690770808864),(1357,3431436709216217350150),(1358,32038895664264827462058000),(1359,486444287844851717),(1360,32039854998555396720312336),(1361,9002970478057132277924),(1362,1639378441399271473),(1363,3099395315889445421062),(1364,1098984424568430740),(1365,25389877416323669033009156),(1366,3800484178484821090336),(1367,1108007568553975958),(1368,463924644199129120),(1369,69825297129531),(1370,1148557009711120606),(1371,9335065929424987373764),(1372,17114833118),(1373,1468220762757849127),(1374,4021840609817492029444),(1375,46731995906053),(1376,56631426162767),(1377,1148557008100319422),(1378,140199679279254),(1379,32038858743756181790359570),(1380,110621361538171436483854374),(1381,37480722140567033904218156),(1382,106115020226720),(1383,1765480330611507246),(1384,35738154803217),(1385,549493036112388155),(1386,454886104902991877),(1387,59380540940324),(1388,8523702366),(1389,9445881507354093674656),(1390,9445881521099733999809),(1391,1148538315999994054),(1392,20605184100368234123130393486312914948),(1393,463924644064911430),(1394,1824002384541089808),(1395,486444290797903913),(1396,968356942006222948),(1397,1837514832556367876),(1398,68725651284027),(1399,139101174407332),(1400,139101174407316),(1401,55531511914501),(1402,9445701345220748083264),(1403,454917441185816581),(1404,563017029805154349),(1405,5172623582532897679568312717508646),(1406,59380540940356),(1407,563017030878896181),(1408,184724061036560),(1409,140204712845487),(1410,141295566217280),(1411,139104999973045),(1412,55531578957860),(1413,1153045214162182304),(1414,17614096561584327188230061121174118446),(1415,9335178535360133865692),(1416,8634058124478225891368),(1417,869295895300309140),(1418,106115020128404),(1419,855785096015429767),(1420,454917444675936324),(1421,16040648871),(1422,9335151479123860553876),(1423,262472305979671137239970709570),(1424,69826371084375),(1425,56631627014151),(1426,9445872497403442266260),(1427,141304223236136),(1428,117111210213541),(1429,1837524728295251974),(1430,9002839869819446263940),(1431,7674638263316085088392),(1432,9003002020299101733012),(1433,10134519848),(1434,2576128491667288936085707345477676),(1435,99515802632232),(1436,8302025742196852170900),(1437,11678310551),(1438,104465953898535),(1439,140204712829121),(1440,46733271195701),(1441,11879637126),(1442,9445872506202488479932),(1443,8191210153822049714311),(1444,563003285842878496),(1445,563000535318634528),(1446,1153061707440644256),(1447,1153061707239112879),(1448,5704802357),(1449,1153045214564942039),(1450,120960776315013),(1451,9445872513900345000129),(1452,9445746397716004733073),(1453,9335065933273747423377),(1454,69825498636355),(1455,8302034753247350743200),(1456,5839020054),(1457,1153061707440578750),(1458,55529833930793),(1459,1153060608667254977),(1460,8302034753246813757600),(1461,8634089656273022886021),(1462,1153061708313141438),(1463,140754602811582),(1464,1148555360443572414),(1465,9335065929974743187604),(1466,14227628085),(1467,10847149439983603220486),(1468,123153825849411),(1469,9002984002601856114836),(1470,292768063391268881),(1471,131398552535110),(1472,9445746397716005126337),(1473,9445881507353825247377),(1474,1053966022494265479),(1475,8191327264457945694343),(1476,139102651064525),(1477,1139548158973935725),(1478,15101255815),(1479,8302034753247350726816),(1480,1153045214564941984),(1481,22542136016913),(1482,9003002018649833898131),(1483,9445804952206936891567),(1484,8302025743848535875744),(1485,1013431976446263501),(1486,9224385468831423414426),(1487,562985691106394148),(1488,563003285440045109),(1489,923334691372802184),(1490,7248584771),(1491,9076798003793396162710),(1492,968378385436033174),(1493,436900846270341129),(1494,1648386740299874343),(1495,463924093772275779),(1496,140204712927454),(1497,1787985130246430726),(1498,98967120617604),(1499,9002970475858109022372),(1500,117653515968549),(1501,563017029805056045),(1502,563000534513369133),(1503,1468229559052197894),(1504,1153045214430666912),(1505,572010484829167638),(1506,1153045214430666945),(1507,121504558719036),(1508,604179122219675351011686326332),(1509,110016824841387825380556841),(1510,32038674249289998237229062),(1511,1008926177124515936),(1512,262470492037476332790507159556),(1513,122060287959187),(1514,119687567288493311217205314),(1515,1648378493358686257),(1516,631424986976139924156146090146),(1517,633901773343021764149887967252),(1518,1463728156904374316),(1519,262474119257666047147430658054),(1520,1112492474403037317),(1521,1153060608599883957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744255,get4 s2744255 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744255 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x472532c07714c9 0x15fc5b64be581d2 0xcc42f3863a96db 0x2f9e32685830afe) (w 0x7825f4c0df154d 0x29943dc4beb94ca 0x1f440748bda94cb 0x15f45a28be31036)) (q (w 0x6ac15f87d097b7 0x1ee41268a6503c2 0x2cec15b4a65907e 0x9345f54bed856a) (w 0xa7a5f7c7b917d7 0xad25f8c1a3060e 0x2cee13d8a491676 0x7025f8c27b17e1))) (q (q (w 0x2fc45f74bf397c2 0xcc40ff8b3b0b8a 0x20fc0d58bea97df 0x29945f787d10f72) (w 0x11642f485dc94cb 0x178c13d85810b06 0x2fbe00787d097d7 0x169a595c66b1655)) (q (w 0x216442745a78d76 0x2fd622a85c297e3 0x11342ee85e31035 0x16062c085830896) (w 0x253e2bf8583129d 0x20d25fbc4e70a89 0x5dc1ad4bf982ee 0x2ade22c8ab697f7)))) (q (q (q (w 0x13942ef84590081 0x188429e861a97fb 0xd5442f82e3109e 0x1f9c126857d0b06) (w 0x11fa29ec4f714ca 0xbb45f8461b9386 0x270e2be858305c6 0x155a5f8c4a50931)) (q (w 0xaca5ffc20d0426 0xbac35d4c01821e 0x43c24b4c0385ca 0x23b618c88ec980b) (w 0xacc603c27b0581 0x302e106835c9813 0x15fc2c185e71201 0x1a7435a49018b62))) (q (q (w 0xd144cf4c0d836a 0xd145b64c0f8bce 0x300618c8c0096db 0xa7a608c17106b5) (w 0x2fe2609c5c50ba6 0x1f9c126835b094a 0x26d45fc4c1594ca 0x5c42d985b1182a)) (q (w 0x29943f3824d06b6 0xb8c17689c8936b 0xaf24e4c57d0b06 0xc64600810f180e) (w 0x26d62f48a65136a 0xb8c492880f0381 0xae418c85c506aa 0x1f9c12681fb0566))))) (q (q (q (q (w 0x5745c8492594ca 0x213c2d888d70982 0x1d9c18a80f50106 0x5c40bb8173106a) (w 0x1b945f082e306ba 0x1f9c126810b020a 0x2494480885314ca 0x2fe604180b682bb)) (q (w 0x20d43b389c5088a 0xd540bb817305c6 0x42c08286e506b6 0xad418c815502c2) (w 0x1f9c126892502ba 0x3845e8415594ca 0x206c236846f0706 0x151c2a284a70982))) (q (q (w 0x9441a883f030a 0xe5c27b84ff0a06 0x122c24486e50732 0x15cc07e810b020a) (w 0x27d440d415d9006 0x13dc281891f17ee 0x217c17782e713d6 0x20d45f1884f0bda)) (q (w 0xd540b8817705c6 0x57415e831906b6 0x211c12688030b02 0x7ec2d985b104de) (w 0x1f9c4da882903fe 0x1606480885314ca 0x68c57c88eb03b5 0x213c54585ed15da)))) (q (q (q (w 0x37407088cf027e 0x11b4237883f070a 0x160c0b585450982 0x211c12688030ae6) (w 0x6142d985b10f72 0x9bc3f3890110a6 0x206c0ff81fb14ca 0x78408b835c924b)) (q (w 0x198435a81a717fe 0x15441f854b0dd2 0x2acc243831d01fe 0x249427b853d0912) (w 0x211c12688030ae6 0x1f9c4da88290f72 0x14f6480885314ca 0x14f4492c4e71781))) (q (q (w 0x299413781850b62 0x206a29ec1ff03f6 0x61429e844d124a 0x16c44da882904de) (w 0x14f60ff8a6503f6 0x2b417181230dc9 0xd7426081290126 0x5dc47f816b02de)) (q (w 0x14f40be88350a5a 0x16042e282ab055a 0x7fc0fd815504de 0x1f9c12683db07ae) (w 0x20a4480885314ca 0x6ac41f40ad936a 0x5742e08123851e 0x1d9c3dc82c10566)))))) (q (q (q (q (q (w 0xd541ae831902e6 0x1f4412685c51392 0x240442985b3108e 0x29943f389b51052) (w 0x2f6c41a41558b62 0xbb442781770f72 0xc641ad835505c6 0x9340aa82c1056a)) (q (w 0x29943f380ad0fa2 0x272409140ad8b62 0x1ee42d8827b0fa2 0x17341388a650fce) (w 0x1740e840ad815a 0x74403481968247 0x57628b849482ab 0x28720cbc4a302a9))) (q (q (w 0x2acc1ae82ab8c1a 0x15cc27f817711fe 0x14f653287e7049a 0x14f441a81851249) (w 0x276c0d385550b32 0x16c441f854b0f42 0x111c09183b90702 0x74403481fb04de)) (q (w 0x76c0ff81971052 0x299412680ad038a 0xd6a034c8470f72 0x20d4296817711da) (w 0xf5c3128069094e 0x7ec137824d07b6 0x1840328a650fce 0x7fc056819703a2)))) (q (q (q (w 0x48e3258b6c80d3 0x1a6034890110a5 0xe541378a7703a1 0x29941e981fb13be) (w 0x7fc05681c5108e 0x9be41f844300d2 0x2cd433380ff10c1 0xf4e40185730d72)) (q (w 0xf4c173831b06a9 0x16c4467884f0e9a 0x6ac0d385990fa2 0x206c423858313b6) (w 0x76c014804700d2 0x1ee40ef84a51052 0x1f9c137824d038a 0x2b40ff81d114ca))) (q (q (w 0x48c429426f907e 0x1f9a091c83504de 0x14da137ca6502ee 0x1d143ce859d0c5a) (w 0xd6c11a82c50d76 0x76c0d3826f06ba 0x93440185730f72 0x276c20380691036)) (q (w 0x29943f3812313be 0x2b40e28847107e 0x2b62f6861080d3 0xa3a091c4c5123d) (w 0x3a44df426f8356 0xf6e0748be887a7 0x13dc27f84971051 0x5d408f853901fa))))) (q (q (q (q (w 0x111c3dc876700ee 0x16d421083a9076a 0xea6034857d0afe 0x1f9c5f38853106a) (w 0x15f42bf85b50886 0x131429a43b580d2 0x200c2b98a190e02 0x16060e289da8a7b)) (q (w 0x1b922d8c2bf1675 0xa3a2d9c0c10126 0x165c31748cf84e6 0x3941c348ed8a02) (w 0x2a72480c93f0526 0x258c374817514de 0x9cc13a866100ea 0x200c2b986eb1202))) (q (q (w 0x6ac3f38be710a6 0x10a426289989203 0x1c3429e8a190e02 0x22942c385891202) (w 0x15cc0d587a115ae 0x214c2f688ed1006 0x304a29ec7e717ce 0xc6415f8b3b17e6)) (q (w 0xc1c00784ff10be 0x1ee4423853d0fa2 0x194c41a884f107e 0x2f9c42983b50cae) (w 0x7ee0ff81fb0fce 0x2aaa1dac0310101 0x14f651781c515aa 0x139c28b84a10a81)))) (q (q (q (w 0x240626388648fcf 0x235a492c6650e61 0x199c3614999963e 0x69c12a81e0936b) (w 0x1f4418c81109393 0x160c2f28a630c86 0x12145bb4a658afe 0xc9a53bc54b1646)) (q (w 0x77c1ad82e7038e 0x2b5612d807706ba 0x2c8c55386810cd5 0x200c08f81210186) (w 0x16cc33546818a96 0x1b403a8071017a 0x20fa2d9c0691006 0x5f451e85b30d02))) (q (q (w 0x1b8c56a8767088e 0x20a427e86fd0796 0x133427b881b14ca 0x14e426084c50996) (w 0x1a440185730a76 0x1e82340c62502ee 0x47c5918ba1135a 0x14f45624a6582ee)) (q (w 0x1f442f3827b129e 0x3f459180c314ca 0x5dc401811f0242 0xbb45f7453d907e) (w 0x131429b861309f2 0x14f403b8aa10bde 0x20fc2a587911562 0x5dc40185730d02))))))) (q (q (q (q (q (q (w 0xd242978659108e 0x77a29ec7b90c0a 0x15cc33388eb0d86 0x2c8c0618af71006) (w 0x152c08f81211392 0x29966008356929f 0x2fac3e882c105da 0x5561a481ff02aa)) (q (w 0x2e3408781d10579 0x2b562f481ff0632 0x226c0c58a3d0dc9 0x2b5442f84f717a6) (w 0x206c4c387d104f6 0x1d9c03484a502aa 0x1ee4349894f00ee 0x4144b84155908e))) (q (q (w 0x1b944b8c45d0506 0x11ba11ec4a7047a 0x21c44748115098e 0x2b5622688030ae6) (w 0x1bf436580ff1415 0x170c56a85030a0a 0x206c3a6844d130e 0x2f404983a5047a)) (q (w 0x1d9c0aa8829030a 0x1b403a807100ee 0x15cc1eb8693129e 0x17b43dc80691006) (w 0x1f420aac8470a96 0x206c3728987140a 0x1a451e87e7171a 0x8f60b9876702e2)))) (q (q (q (w 0x121c08b856503bd 0x161c58f84af0912 0xd342cb88d70c22 0x13dc42f862f069e) (w 0x206c25384e70a82 0x5c42f688030ae6 0xf5e41a823d1052 0x218418e80ff158d)) (q (w 0x472372c57310be 0x15623f3c0ff01c2 0x277a505c1ad070a 0x1c0257bc1c90732) (w 0x1b9433085030a0a 0x200c2b989c90fce 0xf2a372c9870e9a 0x2b5425989878a0a))) (q (q (w 0x2bdc37281190b66 0x1d3422685c31416 0x28f411e882907ae 0x5540b881730ece) (w 0x1ee403488030ae6 0x211c2a585ed106a 0x110c3258853107e 0x5560fd853d106a)) (q (w 0x5cc41a84490ecd 0xea4429423d82ee 0x110c42388350d02 0x15f42bf85b50842) (w 0x7ec0aa87b900d2 0x5f451e85b282ab 0x1dc3b384290e26 0x2acc29c83e3129e))))) (q (q (q (q (w 0x20fc2a58ab109fe 0xf5e0bb8069108e 0x1c0408d80cd0cc1 0x2afc50680e9127e) (w 0x299229ec8030ae6 0x14f440d81971386 0x1e8456b88a507d2 0x3c3e882c10356)) (q (w 0x152c55883d71052 0xd240ff883f108e 0x5dc32288530f72 0x213c328883503f6) (w 0xfb4570419782aa 0x77c0908051005a 0x96c03b80a90156 0x14e43b384ad0a02))) (q (q (w 0x65c21084470a76 0x214c3dc88030ae6 0x20d40fd81770c8a 0x1460aa884f0ca2) (w 0x15fc02884430b69 0x2912054c0690afa 0x13dc30c85c50752 0x20d429d85390982)) (q (w 0x16d4210823d0152 0x15f42bf858300a2 0x55442781fb00d2 0x1a62ef812680a3) (w 0x1af2054c02f0ab1 0x12944c440ab8636 0x5562228540824f 0x183a0cbc22f03bd)))) (q (q (q (w 0x19aa0fdc5ef095a 0x18420ffc0ff0202 0x44211ec5f105d2 0xc6c35c411182ee) (w 0x2c8c4af43a9863a 0xfb620383ca87af 0x14f632a84ed16cd 0x15a22b9c64b0b69)) (q (w 0x133451f457d8b6e 0x160e27c83ca8aff 0x16ce11782350ad1 0x472340c17916f9) (w 0x77a372c0710202 0xe74389c04d00ae 0x1bd40ff848b0ecf 0x2ec23dcc6cd0796))) (q (q (w 0xcc0f047d18a3a 0x2184202848a9007 0xb1410686b89037 0x77c0f08667045e) (w 0x454080835b06ba 0x302c0dc48298226 0x20d60ef81db0232 0x7fc33583990915)) (q (w 0xe242568864907f 0x257a423c6f10796 0x7241cc81df0092 0x5bc03082408393) (w 0x9060c08ac5068a 0x1b2c16682c706a9 0x11b43058554909f 0x101425a87010706)))))) (q (q (q (q (q (w 0x113441488610916 0x170c2bd80e101ce 0x20fc3338661109e 0x72407080e7089a) (w 0xb1415541c98a96 0x27240e3835b06ba 0x23045d289df0226 0xdcc4008a7116c2)) (q (w 0xb4c25b41c98392 0xe0c58c846c8557 0x20e432e883685a7 0x1ade35b85c28aab) (w 0x1672429c57b03e6 0x74c4ed89df080e 0x1ce43a28aa515ae 0xc5430f48659016))) (q (q (w 0x2e9440484c10b0a 0x140c55948c194e2 0x15dc2cb86b90796 0x2a9456b81d313b6) (w 0x20fc333873910ca 0x253e57b824f04aa 0x1fd440486511181 0xb4c07080e7129e)) (q (w 0x276a460c44d0a96 0x1c0447481d30816 0x2bb423584c70ab2 0x93c12a844d0d72) (w 0x39c33086670a96 0x1134009885301c2 0x257e2a580e101ce 0xdcc1b88a2113bd)))) (q (q (q (w 0x2bdc16988c112be 0x2306143844d0a96 0x262632884ed1649 0x1c041ab81131035) (w 0xb9c2e184c7059a 0x198435c85f115da 0x384073844d0cce 0x270e25885c29037)) (q (w 0x199c390884f09a6 0x7544ed4a21907e 0x1b1c51fc577141e 0x12cc20284d30e32) (w 0x3fc3f388610916 0xf9c1b882871442 0x1134238838508de 0x2b8a510caf70a96))) (q (q (w 0xf2c522c8e9072e 0x199c42785c30af6 0x2b5a532c44d107e 0x71c0ea868d0b12) (w 0x76c0d3891e954b 0x283c5524ad593b6 0x170c13b8ad503aa 0x1b32552c54b0bda)) (q (w 0x2a942848725147e 0x1f9c430848b080a 0x11342638a6501fe 0x2884552caf70a96) (w 0x11bc1f38371050e 0x28862268471070a 0x2e4445b851b13dd 0x6043288315115e))))) (q (q (q (q (w 0x147412049ef80a2 0x2b8e2038a7a8483 0x212c57cc505090e 0x212426387b90482) (w 0x2114260844d13de 0x146c4d949ef84f6 0xc544578b91116e 0x26ce02881810ca2)) (q (w 0x1e21ebc39907ad 0x46c33a8b1982e6 0x141407f87e70796 0x131c1eb88e914ca) (w 0x9043de89b30f76 0xf9c1b884c1050e 0x1134238838508de 0x1ed42a5827b0f6e))) (q (q (w 0x101453e8ad694cb 0x218424581d90966 0xdc44a780ff0fce 0x11c41c2846f07ce) (w 0x29143804b25889a 0x1134009866110a6 0x181c13b85c2948b 0x7642028ad70fee)) (q (w 0x3fc3f388610916 0x2bdc59284c7148a 0x11bc1f383710a96 0x93c2268471070a) (w 0xf9c1b889ee964b 0x1134238838508de 0x26d24f7ca211062 0x212c07f81011566)))) (q (q (q (w 0x211427b851d10c2 0x4d407780da936b 0x2243a5802108c6 0x2f405f80930106) (w 0x16ac1db83ab13c6 0x26d45c8854100a2 0x20c4221818504f6 0x93412d8b250ec6)) (q (w 0xdc4260828713de 0x1134238838508de 0x12cc39084d2826b 0xdc4245848703fe) (w 0x1134237847107ce 0x118e3c58554876f 0x155626983c30739 0xc9c2db854b0f2d))) (q (q (w 0xb1417b81e317fe 0x1e5e0bb8bfb06ba 0x26d629c8bbf090d 0x2c940ec8a0f17aa) (w 0x11bc26583e70f2e 0x1bec330812100ee 0x1b6432f86df03fe 0x4041b880ff0cce)) (q (w 0x11c41c281770236 0x75456a4797889a 0xe7428481f3141e 0x101437987030d8e) (w 0x2a9442287b88e07 0xdc4381871909a6 0x11c41c2846f07ce 0x10142598797089a)))))))) (q (q (q (q (q (q (q (w 0x283c2d6470380e2 0x1c0c59281d9073a 0x11c423783e706e2 0x1c420284b3089a) (w 0x21842d6c48b023a 0xa1c3cb813501fa 0x19d403c4135889a 0xf5c20281730796)) (q (w 0x2184245811d0236 0x29943dd80fd098e 0xf9c1b884c11366 0x11c41c287b708de) (w 0x4d43d88135089a 0x1e5e28e88d08e07 0x1c0e09a87030f69 0x46c1cb8173149d))) (q (q (w 0xf5c52280ff0916 0x26cc3dd84c7077a 0xa1c3da854b1016 0x11bc1f383710982) (w 0x1edc2268471070a 0xf5e38181350f62 0xf2c5ea88571369 0x4040ff86610df6)) (q (w 0x5dc261811b01fe 0xe1409a87b707ae 0x11bc238837107ce 0xa1c0e48135889a) (w 0x122a1ebc1351182 0x1c0e0ff866b0e26 0x1c4e24584050739 0x1ee624584050ecd)))) (q (q (q (w 0x20a242bc44d10c2 0x197c35381cd03de 0x215c08a810103be 0x39c22687030df6) (w 0x342a0485781c2 0x110c27b81811183 0x29c43fa84870982 0x26ce42b844d06e6)) (q (w 0x20c44c4c9891091 0x218408a81dd0346 0x2f5c35e49b581ba 0x28861d4850513df) (w 0x118e028898908c5 0x214a4c4ca210d69 0x68c23148538af2 0x1c4c06e811503ba))) (q (q (w 0x26d427b88531312 0x1bec3a286a7039a 0x198432f86670026 0x39c143844d0cd6) (w 0x1c4e127825501c2 0x262639f89ef0d69 0x2f5c16985b70c61 0x1b324dac7450796)) (q (w 0xb5439e85bf05a6 0x49435e85f50b36 0x4964da86970d76 0x68c23185031506) (w 0x15c1a7835103ba 0x122c08f84f7080a 0x1c4c080807110c2 0x95407080dd089a))))) (q (q (q (q (w 0x1842231c9b3049e 0x7742db854f05ce 0x214c0e6881b0d6a 0x198432f80130d4e) (w 0x39c22681150202 0x153e127825501c2 0x1c0435a84c715d9 0x1c4e26380a08d2f)) (q (w 0x1c4c52c812513cd 0x1c408f834f06a2 0x218424584051656 0x118c302874d0a9e) (w 0x3840738287089a 0x4964d9824f04aa 0x110c0c584f71181 0x1fd43ab84870982))) (q (q (w 0x96c092837314e2 0x2852092c44d1366 0x20a2231c5e1062a 0x4042a7801310a6) (w 0x1d3407080e7089a 0x4d41eb81248a9f 0xb4c4af894e824b 0x2ebc2a58af70392)) (q (w 0x72607080e7089a 0x14dc1ff84c30e01 0x113429c848707c6 0x1e743c6853a87af) (w 0x214c1eb84fd17aa 0x4040ff86610026 0x2caa3c6c177089a 0x122c08f84fd00e2)))) (q (q (q (w 0x5dc226878d10c2 0x156423188089037 0x206c1b88377116a 0x37414381250392) (w 0x49609a80e101ce 0x2acc2f986cb0b85 0x1a9c1208a770f7a 0x40432f8667148a)) (q (w 0x152c16987a901fa 0x1a5c3dd41c9889a 0x1b2c5d881e703da 0x12d428185c30f7a) (w 0xe641e586610cce 0x218424584f7072e 0x152c41f82d30392 0x7263db87a9089a))) (q (q (w 0x1ed2231c5890c21 0x39c14387b10392 0x49413d813501c2 0xf2c1c1846c8393) (w 0x13f427c866b0f3a 0x47c430848b009a 0x1edc0e481770f1a 0x39c07081250f52)) (q (w 0x496143844d026a 0x38407384051655 0xacc1268a28826b 0xafc1838a4d0662) (w 0xafc3f541c98fd2 0x15940d18637053e 0x28e214fc1df03c2 0x18de5c888b70a36)))))) (q (q (q (q (q (w 0x222c14f894510c9 0xa7e2f08271062a 0x2bbc52680f51445 0xa7c3ef831515e2) (w 0xa7e09081710392 0xc543bc82bf0c6d 0x18cc3f546378302 0x222c31b86550d2f)) (q (w 0x293231bc3150bc2 0x1f7c133831502fa 0x14431b878b0ebe 0xc1c1368a4c8c6f) (w 0x18dc44087e90ed2 0xb34161829f00ee 0x12c426385c30d96 0xa1c23784c10986))) (q (q (w 0x218407f80fd024a 0x11342a582d3090e 0x250c2ac429f8956 0x18de06e846b0962) (w 0xaae2dd82ab0d95 0x9ec0d1874f1589 0x17cc5788a8b0fd6 0xc5431b82ab0b86)) (q (w 0x218407e82870bc2 0x72231bc0dd089a 0x170a0e4c7e902fe 0x72426385ef0556) (w 0x291414f81150c6e 0x282c16981ff0cce 0x494143844d0a96 0x218408080ff01fa)))) (q (q (q (w 0xa7e4ff87ea8393 0x178414f88851095 0x29cc0cb429f862a 0x14e42fa831f022e) (w 0x134c14f862f0c6a 0x1faa08bc6050982 0x1b2a0cbc7df0fa2 0xcc4524429f859a)) (q (w 0xf9c09281168557 0x1b7c0ff872108de 0x101c1ff83c30cbe 0x40423883851656) (w 0x121c0e4886101fe 0x27844254117889a 0x11145c282488c6f 0x5ac2a2863f025a))) (q (q (w 0x61c28e864f1156 0x18dc3f1424980a2 0x45c424874f94f6 0x11c41c28b2b080e) (w 0x3f42268487024a 0x724430810101fe 0x78411481cc822f 0x374347478d83ba)) (q (w 0x197c353878d0346 0x45c08a80ff01ce 0x206e43081010392 0x212459584070e9d) (w 0x72408b80e71036 0x121c07e80ff0202 0x45e092844d10c2 0x5ea0e4c44516d1))))) (q (q (q (q (w 0x14cc51f83cb0d32 0x122c08d8077080a 0x12cc52280ff0fce 0x45c092828708de) (w 0x152c1698a0b15ee 0x2aa40cb474f889a 0x1fa23f3c5e1062a 0xc1c43d47138e26)) (q (w 0x206e15f82b3056a 0x206e40d81c51591 0x206a432c07703c1 0x7b43f387130662) (w 0x170c13886cb058e 0x13e425a85030e7a 0x291432f86670786 0xb4c3a780dd01c2))) (q (q (w 0x11342a58af71416 0x1c4e08b8125050e 0xedc38c84050d8d 0x11c41f384b309a6) (w 0x1e723a7c44d08de 0x14cc27e811b03fe 0x4723f3c44d08de 0x206e0ff866b00e2)) (q (w 0xe720cbc505032d 0x206c37a848b0012 0x261e586cd03fe 0x141424580fd0c6d) (w 0x2114004844d080a 0x12cc1f383850fc6 0x26226846f08e2 0x1c4245805703b9)))) (q (q (q (w 0x4543c646378202 0x4d432f848b0d4e 0x384073844d0c6e 0xb1452e861090f7) (w 0x1ae42cd86bd053e 0xa7e0d385ed14de 0x221638981250fc5 0x1c6439e829f09a5)) (q (w 0x1b1c36686fd0e06 0x1a2428185050796 0x384073844d08d6 0x154c487429f90f6) (w 0x21ec226829f08da 0x2c54442429f8e9a 0x2406e887b0346 0x2609281170e26))) (q (q (w 0x156406e81a31625 0xddc3eb82bf08e2 0x494226800906e2 0x1ec40cc87ba8013) (w 0x7fc522879d098e 0x11bc23884c1070a 0x1edc3d48287089a 0x152c2e7810101fe)) (q (w 0x3f41988a490f6a 0x6661838aa8822f 0xe5c169811701ba 0x29242e287b50a96) (w 0x218424380fd0662 0x2409287a7089a 0xcc45998b46822f 0x6344c880f5166e))))))) (q (q (q (q (q (q (w 0x4943d382bf060e 0x1ec423784c109ee 0x113423883850fce 0x243d481170f6e) (w 0x51432b82dc86ef 0xc1c14e8641031a 0x119c4b742dd80a2 0xddc06e82dd0f62)) (q (w 0x120c15f811709ee 0x2409287a70ede 0x19542768b908013 0x1c642694117831a) (w 0xb7607f88b2824b 0x121c1bbc3730202 0x17ac317471387ce 0x2b14421487b8c42))) (q (q (w 0xd3c31a888584f6 0x7740f081c50aca 0x22cc0158033157e 0x95435a488b86e6) (w 0x1e340f082290d52 0x1c4c015803303ba 0x1aa60808ad91566 0x1ab438386f90aa9)) (q (w 0x2afc3c681770d4e 0x222c389802b0066 0x3f422684870c0a 0x15561f3810101fe) (w 0x1cc4445c5f11225 0x22d626386c70d1a 0x2154460c27b1589 0x18d452c88b51287)))) (q (q (q (w 0x71c2b28255069e 0x7740f08351038a 0x22cc0158033157e 0x253e1f38373072e) (w 0x134c4c8c5f10c21 0x162c1ce86b10786 0x1c1c38a86f910a6 0x1a9c35686ab04aa)) (q (w 0x7840bb83510452 0xcc55f81dd0f1a 0x15544a787130056 0x11bc23883e70fc2) (w 0x3f42268487050e 0x1556430810101fe 0x6e40ef81e30399 0x20a2383c78d140e))) (q (q (w 0x4043338ab30d86 0xc9c1a9494f81fe 0x6e40f381e3041a 0x7144424353940e) (w 0x1f844a7835303ba 0x4c36f86a110a6 0x44c08a865f0cce 0x24143855501ce)) (q (w 0x218408080ff01fa 0xd4e226848706e6 0x7740e282bf13d1 0x1c4c01580330aab) (w 0x218407e846f08e2 0xafc14e49b3889a 0x934542429d8346 0xa76183829d03c2))))) (q (q (q (q (w 0xd4c4d980dd022a 0x22ca1a9c00910c2 0x1b1a4d9c0ff06e2 0x1b1a0cbc7e5032e) (w 0xd3c44285051506 0x18142698719032e 0x15842e141978a66 0x26d616386bd0ac3)) (q (w 0x95c45a8b35058a 0x17b41e5869902f6 0x9ec12087eb0a0a 0x11343f287df0fd2) (w 0x7140cb82290a66 0x1b1c45a812493cf 0x199406582d4824b 0x18442c587310d22))) (q (q (w 0x159c4a185bf0b6e 0x2964092840b0a0a 0x279c1a88255069e 0x14cc24280fd032e) (w 0x7741b88229038a 0x2afc015803303c2 0x12cc37283e71366 0x1134237800908e2)) (q (w 0x23043f540cb86a6 0x1b342828884832f 0x1e3435386ab10a6 0x3fc07e83710196) (w 0xac01981dd038a 0x1b9423783e71366 0xa1c00483530966 0x27aa065c44d08e2)))) (q (q (q (w 0x49416282c70ac2 0x142412b85ed0d1a 0x1a64394878d02f6 0x11341e586cf0d5e) (w 0x7840ee82290a66 0xcc2aa80ca82f7 0x2407e89b30056 0x11bc23883e70dca)) (q (w 0x20f44f840cb889a 0x122c08e840500ea 0x12cc1b883e70196 0x24226846f08e2) (w 0xb9c44540cb86a6 0x65c41486c304aa 0x102c282856f038a 0x3f45ea884709a6))) (q (q (w 0x1c6439b86610cd6 0x113400988530cb6 0x1a9c33386a10e0e 0x40407380e10cbe) (w 0x121408a84ad050e 0x80c04a808e85ab 0x874094812b0e76 0x53c34781490076)) (q (w 0x1f7c3f48181062a 0xd5a04ac0510eee 0x77418d85f5136a 0x15564148a070d86) (w 0x133c2648509012a 0x12b416a83bb07be 0x3741a984f70982 0x214c392811301fa)))))) (q (q (q (q (q (w 0x1a84383844d0026 0x38432f86a70cce 0x40406580e7022a 0x26ca16ac2870012) (w 0x13b43f445618202 0x243c2aa87df012a 0x3f406e84f70a12 0x4c42987250226)) (q (w 0x1a9c33386a10e0e 0xa1c08081150cbe 0xf7c1f083e90a76 0x11b42b083bb077e) (w 0xd4c004844d05aa 0x32c08980e101ce 0x32c08a80dd053a 0x18da04ac0090ff2))) (q (q (w 0x1a8c381866b140e 0x4c0dc8636853b 0x4e0f488530d3e 0x7742fa85650c61) (w 0x1a8450386c3069e 0x834315835483d3 0x213c2b181b90b86 0x1a840f481df03c2)) (q (w 0x6e620286671656 0x281c1a7869d1311 0x18dc3b38207049e 0x101408f81b90732) (w 0x4c14e86fb0916 0xd5c2af8ad28373 0x1b0c1d485f50d7a 0x158c2e141e984aa)))) (q (q (q (w 0xd6c41a884f0c56 0x199c59586a103d2 0x6e60dc80710232 0x4c39785090fc2) (w 0x39c0708b61053a 0x122c20282870012 0xd4c256844d012a 0x1014009879d0196)) (q (w 0x2d8414e83530916 0x32c07380e1012a 0x7a622682870012 0xb5628483bf108d) (w 0x6e21ddc0090fc1 0x2d84009848b080a 0xb5422680e701c2 0x1cbc24584050026))) (q (q (w 0x39c0708b61053a 0x2541a983bb089a 0x6e614380090196 0xbcc106820903c1) (w 0x281c3b342d58be2 0x196c34f83990c6e 0xa7437d86d10dae 0x14ec1f083888aab)) (q (w 0x1bc40dc83bb02ee 0x38404a8b61053a 0xa1c00480cb01ce 0x6e622681e908da) (w 0x7a641781171081 0x13dc00983cb099e 0x12b42268287053a 0x11345b0848b080a))))) (q (q (q (q (w 0x7a2009c0e701c2 0xefc1f48509121e 0x122c20284f70712 0x2d8414e872f0de2) (w 0x4c226846d050e 0x77a009c0e701c2 0x1620f4c1dd140e 0x166260879d0996)) (q (w 0xb521ddcaf11081 0x14ec30786170232 0x15541f083e90776 0x1bc424580dd0712) (w 0xd241438b61053a 0x4c27f805908da 0x101414e81b90692 0x38404a8b610916))) (q (q (w 0x11341a980cb01ce 0x22ca009c009050e 0xac459405987ce 0x101401589f0812b) (w 0x482065c48b023a 0x11bc3f385330056 0x32a0dcc44d08e2 0x11c41f388610966)) (q (w 0x1eca16ac44d08de 0xbd2004c0090026 0x6ac14a827317fe 0x159447d40138f7e) (w 0x1b0c3658b2106a7 0x2f2a1ddc3c91566 0xefe0d5829505d6 0xefc2aac8930fa9)))) (q (q (q (w 0x170c13880130776 0xf0c2588b2b0a96 0xdcc33386d909a6 0xeee30682948027) (w 0x2e421dfcae70356 0x29ec3ea864b0a3a 0x1f241e58181080e 0x4c26383bf0f9e)) (q (w 0xf9c260810101fa 0x1ce4390846f08e2 0x113424383731036 0x1f92009c86101fe) (w 0x157e2ba857b15fe 0x11c443080130e25 0x1f52009c44d08de 0x15863e987c90fa2))) (q (q (w 0x158e17a81f50dad 0x24fc14a82730412 0x18d2315c7e50f7e 0xa542b086a90aca) (w 0x18ac243834f06a2 0x1134238846f10c2 0xc6434b462b8452 0x24fc15988910b76)) (q (w 0x1e5c3a9468f8f7e 0x217c14a87d50f92 0x1a3c0b9834f06a2 0x7840b881c50c56) (w 0xac0198abf03ba 0x11c42608013070a 0x218407e844d08de 0x175c1a28b708027))))))))) (q (q (q (q (q (q (q (q (w 0x253c2aa87d50ba6 0x39c3e787bf0f92 0x3f4160801301d2 0x1134243837310c2) (w 0x146c1ee40138012 0xb0c0058b911486 0xda42a585c30d96 0x12ac258830f1656)) (q (w 0x199c22684d30786 0x61c19884c106e6 0x1443e487d30caa 0x3fc08081ff0e42) (w 0xf9c243837310c2 0xb0e226847108de 0x6ac14a82130b19 0x7fc39c82c315ce))) (q (q (w 0xf9c430848706e6 0x1c4c226846f08e2 0x1134237847110c2 0x92453d87d48587) (w 0xf2c198862b880e 0xdcc1df87cf0f92 0x22cc26383e70982 0x11bc23883e70586)) (q (w 0x7fc08080ff01fa 0x1134243837310c2 0x290c00b808e8587 0x53c09583f904da) (w 0xc3c10c83690292 0x1f4c32a84ed0a7a 0x144198817f0f92 0x1a3e12487d48433)))) (q (q (q (w 0x1304263862b0795 0xc7a315c7cf06e6 0x29ec42f82c5046a 0x643bd469191ae) (w 0x136c0948697803a 0x5ac31f841d09d6 0x193c28e88ab0492 0x1d3431586910faa)) (q (w 0x1a4602883310692 0x179c56e85d71589 0x159453d87d50c9e 0x1a440f48707038a) (w 0x4543e4817f0432 0x1a8416180dd01d2 0x197c33386a70dbe 0x40407f80fd03fe))) (q (q (w 0x1134243837310c2 0x1954187836883d3 0x5c43e487d30662 0x1c5c1e484d28433) (w 0xbd436886d90cca 0x24fc14a82730412 0xb0e12683490432 0x1abc53d85650f19)) (q (w 0xcc4124862b0faa 0x3f422684870f92 0x18ae0ee84c110c2 0x29ec56c84070d19) (w 0xe5c346469186e6 0xaf42f388511096 0x9cc17886910662 0x18ac49f829504e2))))) (q (q (q (q (w 0x71411482c3098e 0xf9c01981dd03c2 0x1d455f846f08e2 0xdcc00981e901ce) (w 0x218424380fd0202 0x1d3a009c009089a 0x113423883710f9e 0x2b9c2ba874e83d3)) (q (w 0x7a4226847106e2 0x1f3c4d980ca83d3 0xeda065c3710dca 0x9d42e142c3890a) (w 0xb5404a857b0af2 0x32c16183b7823a 0xdc425986e503d2 0x1134237847107ce))) (q (q (w 0x18603081d083d3 0x175c321816f0486 0x15542f383451122 0x7fc1e585050faa) (w 0x16b43e784f701fa 0xefc3df87c90302 0x11c41f383710966 0xb040f4844d08de)) (q (w 0xb720f4c0090026 0x32c1db83710dca 0xf9c1b884b30dca 0x32e226846f08e2) (w 0x1f3c0ff89870ac1 0x5c45ac87528487 0x90c08e811b00ee 0x13dc3e487d30caa)))) (q (q (q (w 0xf9c1b884c10966 0xb0e226846f08e2 0x2ffc40d87390b19 0x153449f829504ea) (w 0xdc41618ae70356 0x1134237847107ce 0x141434742c38196 0x7fc1e5833105bb)) (q (w 0x1d4a1dbc7cf01fa 0xedc08e80770392 0xb0c1df87c9031a 0xdc41f380cb03d2) (w 0x11bc23884b30982 0x4c27b8009089a 0x93c2a589888197 0xea4121882905a6))) (q (q (w 0x15844e485030a0a 0x40408a86670cc2 0x1f3c3e080e1089a 0x140c2b041c981d2) (w 0x1b0c510856083d3 0x20fc381873d04aa 0x1f041e586cd0dfa 0x2d6a0f4c1e90f9e)) (q (w 0x96c08f875302e2 0x152c09a885700e2 0x122c20281e905a6 0x11343e984ed0392) (w 0x1f243e080e109ee 0x257c414413581d2 0x38407481010a9e 0x199c36541c98e9a)))))) (q (q (q (q (q (w 0x154c2e1863703d3 0x7ec2368aed0a9a 0x7ee22684ad096a 0x9543618a210a11) (w 0x20fc38187290e7a 0xf2c36786cd0dfa 0x724245840503f6 0x38422681350e9a)) (q (w 0x4d607487cf0f82 0xaf41ee82671309 0x4fc2eb841d06d2 0x9244cf863f09d6) (w 0x140c3ea864f0bce 0x5ac095812d02de 0x14427b818d0662 0x9242758696827f))) (q (q (w 0xf2c1fe85050faa 0x5ac0968129027e 0x13dc07e81ff0662 0x1440c687cf0f82) (w 0x97c18589ec8393 0x4143bd801703f7 0x4fc32785e70216 0x13dc28183310faa)) (q (w 0x1ca414f8508827f 0x4fc1e586cf107e 0x1d340e4848b080a 0x4d43df81170fa6) (w 0x1f0407084f7089a 0x1f2c07487c90f9e 0x4c00480cb01d2 0x1f5428281248197)))) (q (q (q (w 0x1efc448825506a2 0x5ea08bc7cf0582 0xd2410c833105ba 0x1c3e787c9022e) (w 0x4c55f84b30002 0xe1423783e70982 0x9340e2811d01fa 0xcc0ee81e10452)) (q (w 0x2422680e708e2 0x1e3208bc0cb00ea 0x1ac420586a70ace 0x7740f082290d1a) (w 0x15dc2b38844824b 0x16fc1398209024a 0x78408b893f052a 0x4741f38033090a))) (q (q (w 0x1d423784710966 0x32c003800101ce 0x1f32003c44d0026 0x121c1b9810111d2) (w 0x132426188610f9e 0x2a02009c44d08de 0x1efc1268331061e 0xcc0b8817703c2)) (q (w 0x1f4c0098075157e 0x113423784710996 0x1f3c08983d68027 0x40400980e70cc2) (w 0x1134243837301fe 0xe0c4a3401390c2 0xffc5d5878c8197 0x15d43ce86a711d2))))) (q (q (q (q (w 0x2b9c0d581ff0cbe 0x218408080ff070a 0x130c238848706e6 0x1134074846f0992) (w 0xc3c0ca8850822f 0x1f944268ad90eca 0x8241148562824b 0xa540ee81e104e6)) (q (w 0x4941bb8033127e 0x254090817702ea 0x11c426484cb022e 0xdcc00980e908de) (w 0x218424380ff0202 0x20fc3e64013889a 0x13e427e844d0796 0x1f3c0dc80e101ce))) (q (q (w 0x113406587c10026 0x45e0bb853a8197 0x1d4a092c6491291 0x14ec1718175032a) (w 0x1efc09287d30c2e 0x11b41f083e9022e 0x32c14e83cb0f3a 0x1f540dc80e701c2)) (q (w 0x13dc22687c10f9e 0x4c27c84ff09fa 0x224a065c0070012 0x49407e82710582) (w 0x2134428811b0b86 0x132c299857b0af2 0x2d44074846f0372 0x4c27b84ff0196)))) (q (q (q (w 0x1e004844d000e 0x4e17581b10529 0x18cc31a84b107d9 0x9c44b540cb8752) (w 0x45e3e888930f76 0x4c0ff86670195 0x3fc1f380e9070a 0xf9c1bb40cb8202)) (q (w 0xa541a68944826b 0x48409a8033127e 0x45c3de80cb012a 0x1edc3d487a70582) (w 0x3a4237847107ce 0x3f422684870f4a 0x24430810101fe 0x11452140cb800e))) (q (q (w 0xc3c2e1836904e2 0x2cac3dd854b0caa 0x1ea41e184b1098e 0x3fc243846f0ede) (w 0x32c19881870202 0x3a4238838510c2 0x2422680070f4a 0x29ec269404580a2)) (q (w 0x1edc02283cb080e 0x1ec4243846f07ce 0x11c41c281ff0e42 0x218422687a501d2) (w 0x11600387a90012 0x130402282490f79 0x11343d280e908de 0x1ec4065833101fa))))))) (q (q (q (q (q (q (w 0x1ecc003800910c2 0x13458c4045800e 0x7fc245811d0236 0x3f408b40cb8cea) (w 0x1014282848b0f7a 0x1ea41c280cb0796 0x11bc23883e70f6e 0x11425987b1089a)) (q (w 0x1e9407487a70582 0x134a065c0070012 0x1c64019829505da 0x14141e586c703fe) (w 0xb5407e81170f7a 0x1ea43d382c10196 0x11bc23883e70f6e 0x11425987b1089a))) (q (q (w 0x2400387a501d2 0x152c1b6874e8197 0x134335839d04ea 0x7fc37b848b023a) (w 0xf9c28283cb0e02 0x11c41c284b308de 0x2c4208bc44d01d2 0x2b6c2a28437170a)) (q (w 0xccc31e85fd031a 0x45c3de864f0bce 0x11bc26087b70f52 0x2422687a501d2) (w 0x11427b80070f62 0x1ed208bc0510196 0xcc49f85bf16ee 0x4043d486af03fe)))) (q (q (q (w 0x1ef43278b90826b 0x61c09a83cb0a0a 0x32c08b82d5090a 0x1ec402284f70966) (w 0xf9c26087b70f52 0x1e94074846f08e2 0x116004844d000e 0xf9c1c288e90f69)) (q (w 0x113423784c308e2 0x1140dc88610202 0x1ea43db87a501d2 0x1c3d980070012) (w 0x261778462800f 0x200a022cbb30d69 0x2a5c15b40cb8056 0x80a08bc5cf0bd6))) (q (q (w 0xae4194832f033a 0x1bb209ac051056e 0xbc0f0413f804e 0x15e42e1417b804e) (w 0x94435a41958af6 0x69417582948373 0x866049806a8393 0x90e2fa82c50c65)) (q (w 0x92641787d11085 0x1dda12fc5e70579 0x179c4ae82450666 0x95c0dc426780a2) (w 0x95e17488ce8373 0x166237805908e1 0xf72119c2330121 0x6045c8429d8a46))))) (q (q (q (q (w 0x194432987de853f 0xb5633087348587 0x162a16ec03b1769 0xccc31e432987d2) (w 0x1974428432f8bce 0x1914328883886db 0xede32887c886ef 0xdb6028879906d9)) (q (w 0x80a196c0510659 0x144195420380a2 0xc0e02883028657 0xbe217fc05105fd) (w 0x14417d42f980a2 0xefe028890a85f7 0xcf21ebc0510ee1 0x144180433d80a2))) (q (q (w 0x6602880188603 0x22c2153c051054d 0x14400e43ed80a2 0x860288020803b) (w 0x1e52203c0510cb9 0x1443c2441d80a2 0x113602888f0886f 0x290a231c0510ee9)) (q (w 0x1443c044b380a2 0xd8e028836289a7 0x9121b5c05106d5 0x144518424580a2) (w 0x14ce0288b848a13 0x2f622a6c05116d5 0x14417e454f80a2 0xbf6530884c80a3)))) (q (q (q (w 0x1dea2d6c65707ad 0x7a42e145f58032 0x197606385c28c57 0x19d6118822f13d5) (w 0x1842347c66514b5 0x294c15346918b76 0x2d6a34bc3090bc2 0x843a04699830a)) (q (w 0x8400e874a8d3b 0x5fc513469f8032 0x16b60c385ac8d43 0x17d6010801d0be9) (w 0x1a8e00c80210e55 0xc04354c347169d 0x1af62e2889c8603 0x1a72365c5bb051d))) (q (q (w 0x1ae234ec019003a 0x1f22368c2e505d6 0x1b2c30946ed81d2 0x220c5d689de8e07) (w 0x67c0cd82a28e0f 0x187c2708bce8e27 0x167c1818591116e 0xd0c322878b067a)) (q (w 0x191418089fe8687 0x1c66037811e8603 0x21c390c12b0405 0x1c96181814f0292) (w 0x1ca61a0833b0405 0x1cbe291852b1471 0xd6239ac5a10b69 0x17bc25b43599016)))))) (q (q (q (q (q (w 0x1d96094877a8e9f 0x2da351c01d0d45 0x42c3ac4767812e 0x39c3354771820a) (w 0x81c1ae477581c2 0x166e11a859a8f03 0xa3a169c54b05a5 0x10c42a24785841e)) (q (w 0x2464101478d8ca2 0x29bc1aa47958e52 0x200e25983688fcf 0x8d4347c2130d1d) (w 0x20a60b9811e9037 0x9f6101890304f9 0x3bc09483130541 0x194447b427f84fe))) (q (q (w 0xc4e28d878c8543 0x8241ac1750ed5 0x1efa41fc4db09d6 0x13a42fa4847861e) (w 0xc743f3484f89b2 0xce01989be8fcf 0x1a32429c9a706f5 0x162a42bc4cf098e)) (q (w 0x4b40a34861924a 0xe641cb8bd0910b 0xa4c17581b69117 0x164410141b78522) (w 0x22ae0398962913b 0x52a458c20d0ac5 0x174c06d48b38252 0x187c2c287aa916b)))) (q (q (q (w 0x233e17187c29183 0x27ca474c1ab0aad 0x23c62fb863b0836 0x2472481c1751725) (w 0x22fc3cd490b82ea 0x17ec4ac48bf852a 0x9d402c49198256 0xcac401405996a2)) (q (w 0x24961328996923b 0x12fa4a1c5110031 0x4c62e585c70262 0xc0c18b85a10489) (w 0x172e13a8292862f 0x2cf24a2c4c31525 0x247a4a3c1db0e52 0x253e319862f0636))) (q (q (w 0x14fa4acc72902dd 0x14e24aec42b0a36 0x5cc090495f8846 0x148c351496b80ee) (w 0x2626038811e930f 0x1a324cbc5230d3d 0x69414749b384e6 0x26fe2508bfc936b)) (q (w 0x1e5a4f3c3e71535 0xdd44d44797830a 0x1076294841c9353 0x153a4f4c20b1595) (w 0xdcc595454f8bce 0x2561b9809493db 0xc5a13ec2ff04f9 0x191438743178c8a))))) (q (q (q (q (w 0x27be1b98bde8e1f 0x45a445c3731115 0xce40fd41178bae 0x176656c85d883f7) (w 0x7ea04ac04d0129 0x13b43bc41fb8c9a 0x136429f4779862a 0x17ec44e49f18a22)) (q (w 0x27ce181861d0c3e 0x274e39489d30f29 0xa4a4ffc12d02d5 0x1dc4144a078352) (w 0x28560c085449053 0xa82215c42b1731 0x42c3a342a1830a 0x8400c837e9443))) (q (q (w 0xb944f4437f803a 0x22fe0d588be9447 0x4c14a81b30009 0x2efc2578486944f) (w 0x1222514c6f90dfa 0x28a42578a318202 0x12c0e64a3f8dfa 0x137427786a2839b)) (q (w 0x290e19988f089df 0xefa522c4f316cd 0xfc23c43bf8312 0xda413083ec949f) (w 0x296e17286c287db 0x29760cf819d0571 0x23da447c24f111d 0x3dc0a748f7894e)))) (q (q (q (w 0x153405b4a658106 0x51c2a6c12d02b6 0x29ce04c816e94e3 0x104c05e4a778a36) (w 0x80a540c09902de 0x148c2fa4a838472 0x2a5e4f48556950b 0x153604181810a99)) (q (w 0x140c22985f3096d 0xa540d88004896f 0x6c60158558800b 0xa4254dc25317f5) (w 0x3c43bd4aa584e6 0x259607889649597 0xa52569c4330ef9 0xd5a3c0c2eb0f02))) (q (q (w 0xdd42434ad582ee 0xcac1f64add86e6 0xc3c0a7822310ce 0xfb622584888447) (w 0x2a3a433c1011311 0x63429e861d0446 0x374279830f0caa 0x17e422d89348447)) (q (w 0xc6c361493589e6 0x824c4c35d06ae 0xc5c45b4ae7825e 0x2c461c5847e95df) (w 0x140c589c4530911 0x1c960be8724962b 0x11fa58cc093016d 0x263413743f587ea)))))))) (q (q (q (q (q (q (w 0x20bc2c281ab131b 0x37440246198c32 0x20162ef88bf0f86 0x23a62c288e9105d) (w 0x6ac3e1898b0529 0x2c9612d817a9317 0x187c2fd85911239 0x179c521491d8c3a)) (q (w 0xa5413a8aa69487 0x13cc0bf891c9657 0x16f4243491d8bbe 0x2476187891c966f) (w 0x186e22585bd0c35 0x2a040b388d902dd 0x87c3ea48d9812e 0x2dba59dcb3f1503))) (q (q (w 0x10dc51c833f867e 0x2d1e3a1859c967b 0x146186832d00a1 0x104c2c882170b69) (w 0xcb61148a9c861b 0x2d5e2ef84f316ad 0x177c40285d50c31 0x1eae1c087aa8c33)) (q (w 0x2d662ea858508fe 0x1864171861d0c3e 0x18662ef88bf01ba 0x17542df84a9161d) (w 0x13942ef880504de 0x2d6430e44a98356 0x37425482e3168a 0x12a627285df117e)))) (q (q (q (w 0x179c122830d11cd 0x143c49a430d8b3e 0x179c38748058f7a 0x177c40284a91086) (w 0x20ec25486a28e1f 0x13942538190900b 0x210c25487bc91cf 0x1c3c40288e7126b)) (q (w 0x21cc49a470f8b1e 0x256a387c70f09ca 0x129c5e08b7302e2 0xce45b748e789ca) (w 0x256e25487be926b 0xdf25a2c58515ad 0x2cac1374b5987ba 0x87c3e44b5b85c6))) (q (q (w 0x16145ad889896c3 0x2bdc3d08ad707d2 0x1e925adc0070356 0x14ac4cb4b67843e) (w 0x10dc19f869e932f 0x265c18086a909ba 0x2a1c2fb87930f9a 0x9163418244867f)) (q (w 0x186221bca450fd5 0x1faa4cbc7b109e6 0x87c3e54a459676 0x1e9c3b7891c9677) (w 0x2a9c26088c096d3 0x230600383e30a6e 0x26325b5cb3f0fc5 0x187443982e30b0a))))) (q (q (q (q (w 0x26362fb81ab0bbe 0x2d6e2ef8b5b16d5 0x30c4608aa7119d 0x37430d84890c6e) (w 0xf8c29b84c1117e 0x23060d585df000e 0x5d419886d506d1 0x1fac4608171061e)) (q (w 0x2d1421b46d596b6 0x1b5427b89491096 0x2cfc3df44378356 0x10de5b48437148a) (w 0x22343bb872f0601 0x1aa459e4301950e 0x17dc18084dd0e5e 0x291459f8777150e))) (q (q (w 0x1222180c437050e 0x22fc06e861b0226 0x230427981ab0bbe 0x87c3df443789fe) (w 0x87c3b9891c89bb 0x10dc26e8b69086e 0x2472180c30116d2 0xc0618087e10f1e)) (q (w 0x2d841808997105d 0x2dbc4c343018602 0x1ef454383451292 0x2b5c1f48700886f) (w 0x212c31b86610f42 0x37430d80e501be 0x13e4279898d117e 0x283c5b285df09fa)))) (q (q (q (w 0x5dc46044dd8356 0xc0421b84dd0c37 0xc34542894889bb 0xa7431f430d8ee6) (w 0x74c4ed8595048a 0xc645b7833f15ae 0x21cc2c2835706ba 0x177c30e830d05c6)) (q (w 0x13cc0bb8a870bee 0xc0426e84371502 0x27a41458ad683a7 0x187a122c35d144e) (w 0x9141718289168a 0x238424485c300aa 0x2ac426a84530be6 0x2d7400386050a96))) (q (q (w 0x14dc29c8ab315b2 0x89c3da84ff07c6 0x5dc3b785df13e6 0x91627f861b09e6) (w 0x7a4144c0751391 0x6c44e4428b958e 0x33456381e9034e 0x87c3e6854b0b86)) (q (w 0x2384244831d00aa 0x135422985f3118a 0x14e429b83e303d6 0x2b645ae80070c0a) (w 0x9145b384ff1566 0x74e18081d302ee 0x177c27983170c39 0x9162fb81d30f1e)))))) (q (q (w 0x14c1ae825b0ec1 0xacc30e823705c6 0x3f44b982c1022e 0x114c46284890632) (w 0x13040f584d513e6 0xa1c29b853907c6 0xd242ef80070c0a 0x1ecc3fc878f107a)) (w 0x210c59d84ff02ee 0x74e18081d3048a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150185501824502583400235148558340),(3,712789),(4,563017030409134125),(5,16980222145),(6,1777731),(7,99512312578089),(9,454899300049461268),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(25,3136216737647807332357),(26,4649056922773817245740),(27,8117540287063663362181),(32,9003002018649834406021),(34,32040297616812779986280454),(39,140200686092337),(40,9408979023550479835298),(41,96766822326372),(44,247613700556247612757293187076),(48,11678310543),(52,1139531666433941652),(64,25389877416324768745963524),(74,3689691127350883926025),(78,67102983767830900373586054),(80,68725651497020),(84,454917442997755909),(85,69826370871355),(86,69827377856572),(98,155035032051733),(100,932341890627543180),(101,37936372719621),(104,141295700901952),(125,8117526774614708363397),(136,563003284097843253),(139,1130504671607119966),(145,21104030009139818081447655068085469228),(146,140204712902849),(147,1013430876867526816),(151,1126021967399051411),(152,1103503969262198971),(154,9076667380160198443158),(156,68725181653069),(159,22542538678277),(169,1004423675800354956),(170,8302034753247350358161),(174,9076811512942943682758),(189,26391030702085),(200,1148541614803321039),(201,990910129817288885),(202,7181320242),(203,7084364967106554347584),(204,134153372082324),(216,454917440850173957),(218,10773132750418941878276),(219,722987208486467894123423760388),(220,14610298719827592028177),(222,98967590576260),(223,12081004709),(224,11544076420),(225,12080947332),(228,292763115857453076),(229,1324083581899038726),(230,1324114368627269641),(232,11678310534),(233,9445872499604612456535),(235,118761685926023),(242,137451705696443),(244,19949416080169151068422148),(245,4685909891720273322016),(248,53330676514864),(250,1806001728584532012),(253,1148553159809441954),(255,1842020080779714564),(256,1098981675722277045),(257,102266259734690),(268,7305658333200229924999),(271,140754468642997),(273,76473561115160292661411861),(281,1216014784571498502),(285,68009752131199995640807559),(286,68726724976693),(288,140202833494166),(289,69825297096763),(292,139096677449824),(299,68723436593188),(303,1148522370530853014),(307,9445881522748464136256),(311,454896551270432809),(316,108312969494662),(318,1148517422460141730),(319,846777897163341971),(324,454899299512557573),(325,1182076980565808563488401874859149711452028934),(335,140752589668572),(336,1139534415548579985),(339,77380587377133459514605728),(341,135252883710102),(345,104465954029718),(349,46732801212438),(353,141304223498304),(359,1139544860438995108),(361,463926292661289037),(362,1643850149081956356),(366,12080947341),(368,1126004373065261234),(380,869298644079460514),(381,106115557081250),(382,16912310364),(383,103915996954786),(385,139100905914530),(393,1139534415548506272),(395,140204712632482),(401,174830805057599),(402,4501460462632102674469),(404,1639370194458026028),(405,106115691282594),(406,32038895664264827327799312),(407,1153061709118423233),(411,4612122914324513988628),(414,140200551743650),(417,9408979019704269529184),(425,33551491978487742350098473),(428,31133566390147655244570656),(433,8043748802220791185540),(435,15101255873),(437,9335065917328412917905),(438,1139532763663155307),(439,80273342496835),(443,141304223744096),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124809201172684),(451,1459212463857246212),(452,1459221259950268420),(457,116561924366468),(461,1468220762757849094),(462,1468229558850871302),(466,117661570228358),(468,14905541226988472623148),(474,25389988159855548839403526),(475,1157564204535513140),(477,4612176961917619044372),(478,68726255132717),(479,9445602261634255175825),(483,56631425687559),(485,15053020595190753755202),(487,923326993851793540),(489,46733808074805),(490,932334193106534532),(491,1153027619626959008),(492,986377388634980484),(493,342311508388257798),(494,119860593524899),(497,53332622811168),(502,116004785676310),(504,1153060606586691772),(505,454892702778335252),(506,73752592523266994969149581),(515,1148557008100040866),(516,38387453479846891496267846),(518,981902380337037398),(519,9371815283684847378472),(522,1153061706366836926),(523,8191295734861366821014),(526,1148557007630278818),(533,1013430876934627488),(550,9408947485158948569250),(555,269902968788186869195566759980),(561,7859141737249454276770),(563,1148539963723653282),(564,9408843900169905340502),(572,990910679573102740),(576,9261364524272049627284),(585,968389931717558406),(587,999917878962077846),(590,123709488226454),(596,77380587521264585139462185),(601,106115355779234),(603,572007736318550042),(617,9408708773487171616928),(618,2515281262251981731508037960171586),(631,1139532216055480360),(644,1148517422661386385),(645,1153027620096876720),(665,123709689569415),(670,139104060448961),(678,8301732974134400450693),(679,9408965508355497230498),(680,1098984424568430756),(682,6789212564924643917876),(687,105561505751093),(688,810717210481524788),(689,37480611406061045989883948),(693,118781463224089148897263634),(697,9408911464060658778288),(702,67627347927078),(703,563003284902903825),(704,91816603738213),(705,1010191112170186332089059213378),(709,1639370194458083372),(710,1639378441399271468),(717,1648378493358686271),(718,1648386740299874350),(723,33551602663459632861003820),(726,123708011618466),(728,1107991623957389486),(729,56631426015279),(740,1022438075987951764),(741,29139474219027),(748,38387896237737305700835372),(762,981897982156111924),(769,1144052860663316666),(773,15053034108739421585474),(778,4612235513113438953532),(780,5192923323902669456083513682337833),(783,1153060608667254972),(785,46733271146546),(789,2474696632678618259810439525351428),(795,391858250309730311),(800,1351821),(813,1751936540138848260),(814,549493036112060435),(815,1769950938648330244),(816,1787965337157812228),(817,414377898519330836),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,140204712845502),(823,19948751844240868136501252),(824,3252489),(825,3318025),(826,69827377356839),(827,130300517498972),(828,139104127066244),(829,3318031),(830,3350799),(832,436884902143926289),(833,140204712566957),(834,1148557009576755388),(835,307041169708493863709275947074),(836,7181475908),(838,262470492037476332793191841836),(839,32947139582506186584784942),(840,68726724984883),(841,572025876515348512),(842,3318043),(843,9445872482560236757152),(844,1139534415682830481),(846,1135026966690889852),(847,119860593524838),(848,10805051408),(849,119860593524776),(850,572024229395554336),(853,3285287),(855,3350823),(856,1769972931565568044),(857,1787960941393371154),(858,1783483730447679532),(859,120897083408414749952999442),(860,1819512527466643500),(861,1842030525603495980),(862,1112492474403037332),(864,936845490590457992),(865,14905446628855839596585),(866,1108003718585270438),(867,14352044320389790793794),(868,1769946542883889170),(869,67623992074276),(870,14499618272979467206722),(871,14794766178158820032578),(872,14905446628856040955950),(873,14295769269),(877,3350845),(878,1139534415213011092),(882,47831507435527),(884,55528558764037),(885,3252549),(886,1008905279020638229),(887,3318085),(889,3187015),(891,3252551),(892,3318087),(894,14942340130748496445506),(895,14499546213186808733714),(896,14610298737421724516418),(897,563000534983155748),(898,1108003718182617254),(899,13503584172140067930182),(903,9445872500154368507957),(904,3318097),(905,1098979476296196244),(906,3219821),(907,3318109),(908,17593662578695),(909,1004420927289540672),(910,262463237744553761983627837444),(911,118209647484969),(912,95669055668379),(913,80273342496875),(914,9335043388883439091857),(916,12819202210),(917,80273342496808),(918,80273342496868),(921,954843394345042004),(922,9445881513400602067119),(925,864771401797632064),(928,1134987379439861884),(931,1143994578694602878),(932,963850593599782998),(933,80273342496870),(934,68726255427661),(935,4612109407376003186714),(940,1008886589873487968),(946,810733154071511092),(947,7674633752568625463432),(950,140200685994045),(952,123155436830816),(954,1842018981268070406),(956,1153060607928762549),(957,810728206269186100),(958,981901280825409620),(959,21103644601263457654040081686669410348),(960,292763115857379348),(962,490925348289396781),(964,68010194880083211127767188),(966,9335065933273747808416),(968,68726255394893),(970,8191138089631076319382),(971,140202833838225),(973,486444288650321940),(974,123314344747336099095494722),(976,463926291520200745),(981,887268506998317097),(988,807167736727741344533778341910),(993,454900949786730537),(1000,17114833121),(1004,959348643239854120),(1011,572024227247915055),(1015,2150098844208105591415721020260358),(1017,9002839869819446263945),(1019,2048766033420227578026672261546020),(1021,9445746397716005191887),(1023,454892702778163205),(1025,77378373754336014845100192),(1026,633901772974222061043531218997),(1027,532369834048249402894339637383),(1029,56631627227183),(1031,9002857885867424759941),(1037,274855635860936928313903366196),(1044,35736879546385),(1050,1143993478645817377),(1053,119860593524836),(1055,123709890871443),(1059,1139514621653680180),(1063,9335065932723052249140),(1065,74356280539201229489848452),(1067,2535563671855448907461402672087084),(1068,1139548160517644476),(1069,101167217877125),(1070,1107989974287294614),(1071,69827377741886),(1072,32947139744644019507281964),(1073,779213455983067284),(1074,26391030824977),(1075,47831507533831),(1076,1103494072113733764),(1077,9408812373322977894598),(1078,1153061708313116883),(1079,1013432525396541492),(1080,51682885394454),(1082,50583374045204),(1083,9408852906269715611798),(1084,846776246486589580),(1085,626471413061253009550160543838),(1086,9002984002601855647877),(1087,118211795656837),(1088,1134995625105686592),(1089,60480052568134),(1090,990912325283381388),(1091,12950091770787864870978),(1092,1153045214564942040),(1093,262474421489161483201370275844),(1095,571992889958408224),(1096,140200081932438),(1097,140200082030742),(1098,968383332164452484),(1099,9003024536647971258573),(1100,9445881522748867313852),(1101,122060287959175),(1102,1139541010336301218),(1103,990910679573176468),(1104,1148549309102653602),(1105,9445872513898734330044),(1106,56627600588807),(1107,9445872513898734166197),(1108,1148522370933604502),(1109,29139205758981),(1110,1747442840008957956),(1111,140754468692149),(1112,37480611406061045989883941),(1113,990895282853142668),(1114,9113637413006729183379),(1115,140754468577468),(1116,2150175606767775954911349197504528),(1117,118761551667347),(1118,139100570427540),(1119,77380587498685011130130452),(1121,1013428677844189334),(1122,69825498669118),(1123,116010826121366),(1124,9335052421375286984858),(1125,46733808001044),(1126,9445881507353825247392),(1128,9408852909568585629841),(1129,572025879535558743),(1130,118761551667348),(1131,69827377725500),(1132,42207532655818064223487422742362464392),(1133,628941247698974383220416757902),(1134,68725651243059),(1135,45633759518740),(1136,572010484829143110),(1137,274854729019115366590001463342),(1138,90712930852902),(1139,9445872500154369196054),(1140,8744765551137371103273),(1141,2150190453584585897409895756611588),(1142,572024229798355023),(1143,130300517498940),(1144,9445881522749001294014),(1145,67627213692964),(1146,16980336855),(1147,9445746396616023343249),(1148,5839044627),(1149,454892702644117542),(1150,563000536660975669),(1151,572010485164728385),(1152,68725584339012),(1153,53329065574417),(1154,562985691106377760),(1155,10805075984),(1156,1108005919353659542),(1157,53329065590801),(1158,114905475416096),(1159,69827377856604),(1160,67626139820052),(1161,110016861820443817507520556),(1162,14429986997),(1163,53330676187144),(1164,139100973138107),(1165,103912238432348),(1166,1153060607123529890),(1167,314470321470415540720478142508),(1168,10805764116),(1169,563017029805252677),(1170,936844940499099784),(1171,50583239688245),(1172,105011884277870),(1173,563009333223923732),(1174,563009333827764284),(1175,10804690952),(1176,864795044452089920),(1177,56631627382820),(1178,140754602811585),(1179,140202498285778),(1180,382843355278901268),(1181,1819515279198765102),(1182,9002839869819446468756),(1183,46732801359908),(1184,53332622835777),(1185,1013432525530955909),(1186,2515288691101253948370709012561964),(1187,55616934111899904349904932),(1189,563003285574426677),(1190,140204511707358),(1191,2576168108166656024956687278940204),(1192,9408965511654300860594),(1193,9408965512754617868478),(1194,122606351818844),(1195,7121298999747529801873),(1196,8191129076934129139854),(1197,5192923324204642562037977912442921),(1198,1153045214430691535),(1199,436900846203306001),(1200,563017029805285453),(1201,29139205685253),(1202,990909028627644563),(1203,7674638263316085088398),(1204,563000534983155732),(1205,35736879530001),(1206,7674624745369370738828),(1207,1144031959606616104),(1208,1745043),(1209,14295416979),(1210,1148553160883421371),(1211,1153045214564942037),(1212,990912327162527892),(1213,999887088206897294),(1214,563017030140862524),(1215,9076811516241478590614),(1216,292766963879641105),(1217,311992929939422362203222278210),(1218,113260906021007),(1219,1148540514352070696),(1220,122106193731489567527477280),(1221,66498890031566697129222185),(1223,990895283188793492),(1224,68726724984891),(1225,9408708776786176376977),(1226,1112492474201464965),(1228,21104029996758301810114578389641216060),(1229,118761685827731),(1230,68725651152941),(1231,9445881521099733999806),(1232,423386198426525717),(1233,1153027620231151761),(1234,950360687317794950),(1235,1107994922089595015),(1236,32039670540121858879045636),(1237,563009333827960868),(1238,3099395315890183536646),(1239,9445746396616225038496),(1240,9445872500154570481824),(1241,2150158270771006118239079124811820),(1242,270245118056177705),(1243,9445746394417134690464),(1244,7674638256168252850309),(1245,1071953480082833553),(1246,262473817100029646078455365636),(1247,1139534415213011077),(1248,1148524020201046182),(1249,441403896880578610),(1250,846777897163235461),(1251,990895284665188500),(1252,454899299512557576),(1253,51682885648403),(1254,9408852906269715513494),(1255,9076626844463137890439),(1256,15101239489),(1257,8191129076934129139857),(1258,936845490254913671),(1259,1108016912322150575),(1260,1107986675551035542),(1261,60480052568102),(1262,999900284091367574),(1263,56631627399206),(1264,140200686035094),(1265,1071978770998018193),(1266,118210252128422),(1267,418872699906048006),(1268,4575283464424686755886),(1269,69827377872958),(1270,3763487110841554223108),(1271,32040297760945562395926534),(1272,9445872500154771898576),(1273,9445872510600199127202),(1274,563017029335531597),(1275,91812442480676),(1276,53332488609824),(1277,9334975842585475760268),(1278,7822234720708013883476),(1279,999919526551486614),(1280,563003285440184340),(1281,968371786755506323),(1282,14429888659),(1283,238718270792957957),(1284,3173137230899041058820),(1285,454917444138770437),(1286,572010485097603104),(1288,1153061709319692478),(1289,9445881522747390746814),(1290,1153045214564942032),(1291,122408425186410819356295234),(1292,119688342092277903713206338),(1293,1144034165945630846),(1294,37480611392548597437677612),(1295,140204712845505),(1296,1143997328278978686),(1297,307042075775556673538286297134),(1298,13429788187545255379012),(1299,2150185501824687082370019671310342),(1300,551275048751903001356574278560723528859654),(1301,9003002017000365523125),(1302,1004420928631717972),(1303,563003286044188704),(1304,51682885648391),(1305,1139529467276443829),(1306,1148536666665402575),(1307,1139529467276443853),(1308,981897982156210240),(1309,140202162454706),(1310,936845490254913669),(1311,67294317474597534345284946113369571394),(1312,1148524020469465248),(1313,1153061709319626945),(1315,7637744768020833730696),(1316,1107991623957389462),(1317,981897982155816976),(1318,869298094323663008),(1319,8117540287062857785477),(1320,9445746396616225054880),(1321,1098981675520925859),(1322,9371914346387263750270),(1323,563003285440167968),(1324,16912310332),(1325,122105418783588687511167017),(1326,135252279582870),(1327,465518653411004255550139629704),(1328,8389484636),(1329,120960709206197),(1330,8117526762517664243845),(1331,1153045214564819104),(1332,11953868503918561271817),(1333,7674633752568625479820),(1334,68725651243067),(1335,69827176046639),(1336,4564086902801515780616983267049605),(1337,8191286718314249896081),(1338,1108004270019068111),(1339,8301967182756507205777),(1340,77379960255384546129690686),(1341,69827377872990),(1342,37480722203628425615786033),(1343,8117490733720645304465),(1345,860289795288826018),(1347,1153061709319676109),(1348,936844940499099788),(1349,1098981675319459988),(1350,9003002003254523723924),(1351,9261364524271848161428),(1352,140200686092464),(1353,37480722203628425615786028),(1354,6493974569610130817159),(1355,307039658735623721469522329636),(1356,562985690770808864),(1357,436884902143975441),(1358,32038895664264827462058000),(1359,486444287844851717),(1360,32039854998555396720312336),(1361,9002970478057132277924),(1362,32989308690452),(1363,3099395315889445421062),(1364,1098984424568430740),(1365,25389877416323669033009156),(1366,3800484178484821090336),(1367,1108007568553975958),(1368,463924644199129120),(1369,69825297129531),(1370,1148557009711120606),(1371,1139534415213011140),(1372,17114833118),(1373,1468220762757849127),(1374,4021840609817492029444),(1375,46731995906053),(1376,56631426162767),(1377,1148557008100319422),(1378,140199679279254),(1379,32038858743756181790359570),(1380,110621361538171436483854374),(1381,7859123705255805616180),(1382,106115020226720),(1383,1765480330611507246),(1384,35738154803217),(1385,68010121088617062100770900),(1386,53330676531260),(1387,59380540940324),(1388,8523702366),(1389,9445881507354093674656),(1390,6308945987),(1391,1148538315999994054),(1392,20605184100368234123130393486312914948),(1393,572025878461669447),(1394,1824002384541089808),(1395,9224371956932157210771),(1396,968356942006222948),(1397,1837514832556367876),(1398,68725651284027),(1399,1153061709319610530),(1400,139101174407316),(1401,55531511914501),(1402,9445701345220748083264),(1403,463926292795170823),(1404,572025877991931983),(1405,5172623582532897679568312717508646),(1406,59380540940356),(1407,563017030878896181),(1408,184724061036560),(1409,140204712845487),(1410,141295566217280),(1411,139104999973045),(1412,55531578957860),(1413,1153045214162182304),(1414,17614096561584327188230061121174118446),(1415,9335178535360133865692),(1416,9003002017000365596820),(1417,51683154124822),(1418,69825095983126),(1419,855785096015429767),(1420,7674566190327542120583),(1421,16040648871),(1422,9335151479123860553876),(1423,262472305979671137239970709570),(1424,69826371084375),(1425,56631627014151),(1426,292756517176877061),(1427,141304223236136),(1428,117111210213541),(1429,207996898736437491427413622790),(1430,9002839869819446263940),(1431,7674638263316085088392),(1432,9003002020299101733012),(1433,10134519848),(1434,2576128491667288936085707345477676),(1435,54432134520902),(1436,8302025742196852170900),(1439,140204712829121),(1440,46733271195701),(1441,11879637126),(1443,1819523526139953198),(1444,563003285842878496),(1445,563000535318634528),(1446,1153061707440644256),(1447,1153061707239112879),(1448,5704802357),(1449,1153045214564942039),(1450,120960776315013),(1451,1153060609606721729),(1452,65894242622850078675615876),(1454,69825498636355),(1455,8302034753247350743200),(1456,9445872499604612448308),(1457,1153061707440578750),(1458,55529833930793),(1463,140754602811582),(1466,14227628085),(1467,10847149439983603220486),(1468,123153825849411),(1469,9002984002601856114836),(1471,131398552535110),(1472,9445746397716005126337),(1473,9445881507353825247377),(1475,8191327264457945694343),(1476,139102651064525),(1477,1139548158973935725),(1478,15101255815),(1479,8302034753247350726816),(1480,1153045214564941984),(1481,22542136016913),(1482,9003002018649833898131),(1483,9445804952206936891567),(1485,1013431976446263501),(1486,9224385468831423414426),(1487,562985691106394148),(1488,563003285440045109),(1489,923334691372802184),(1491,9076798003793396162710),(1492,968378385436033174),(1499,9002970475858109022372),(1500,117653515968549),(1501,563017029805056045),(1502,563000534513369133),(1504,1153045214430666912),(1505,572010484829167638),(1506,1153045214430666945),(1507,121504558719036),(1508,604179122219675351011686326332),(1509,110016824841387825380556841),(1510,32038674249289998237229062),(1511,1008926177124515936),(1512,262470492037476332790507159556),(1513,122060287959187),(1514,119687567288493311217205314),(1515,1648378493358686257),(1518,1463728156904374316),(1520,1112492474403037317),(1522,46732801130504),(1526,1107989974287270062),(1528,9076811516241478566038),(1530,549493036447842323),(1532,7674566190327676338309),(1533,53330676531248),(1535,55531914371117),(1537,15089914069593136472110),(1538,122060287959238),(1540,864795594073620630),(1542,262460819671553603842240454660),(1543,140754603163873),(1544,88515048620080),(1545,1112492474403037348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744255 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d8207dc38f01f5 0x74c41787b10c32 0x99410141d389e6 0xa760e681da848b) (w 0x9bc14a811310e1 0xc5442343018356 0xcfe5298772861b 0xf8c1d481eb15c9)) (q (w 0x95412d83570a72 0x1b8221bc4ff06ba 0x2c9c0e944dd83ea 0x3f445446198a5e) (w 0x22ac580461b84e2 0x5dc36887110cce 0x122407f88c5063a 0x944f6463f88a6))) (q (q (w 0x83410981c115ae 0x287407c8a8b040a 0x1ea4171863f0f4a 0x14e40f58ab30f6e) (w 0x154462831d02ee 0x114c24480ff11c2 0x26b457e46a98f66 0x1c51381150f6a)) (q (w 0x4560bb87b70f52 0x2b5c4d6802b13d9 0x3e454581a30aba 0x27a408a87a5062a) (w 0x2acc2ef86a906ba 0x238402a88c5063a 0x1354229848901fe 0x5dc1f1853903d6)))) (q (q (q (w 0x1ef430c88ff0f6e 0x25bc30280070f52 0x120c29781d30c8a 0x275439541158f66) (w 0x1a1a26ac17d147a 0x279c14a46199612 0xfea354c1ab0f86 0x2a7c51c85850716)) (q (w 0x544481841f1556 0x53c0a681530d42 0x1efc07c8a8b0c82 0x13cc3f085df061a) (w 0x45c5c58ad6829b 0x1aa416087e305c6 0x3fc0a682870356 0x16541ca805501fa))) (q (q (w 0x114c59088e10912 0x10840f586870956 0x1c1f185370a72 0x3443f287e109fe) (w 0x194c08a8605160a 0x2a320a6c52f03a6 0x177c18687bf01f2 0x45c42c415189e6)) (q (w 0x2b5c39d85850216 0xb8c3f1896514ca 0xa1c0d583010582 0x5c40ba875502a2) (w 0x1f8427f84f3029a 0x74c302865301a2 0x1f0a0a6c1150a5e 0x5460d5826f1656))))) (q (q (q (q (w 0x2b82180c07503fd 0x7fc08d811f00e2 0x1aa603a8962861b 0x14dc29a81751541) (w 0x14e236acadd0d0e 0xd4c514472f83d6 0xc7421b86d10696 0x21421a9c5390a6e)) (q (w 0xc341e5484795b2 0x14ec4858428861b 0xf2c186870903fe 0x181436a430d8d8e) (w 0x74c3228847000e 0xac16a46d58a5e 0x212c3d08bcb135a 0x1c302815105d6))) (q (q (w 0x21ce12d88648e13 0x19040a7817d0ed6 0xc5407c8a8b0346 0x1c262ef87090faa) (w 0x170c2a58a3f1275 0x2c8444783530516 0x3fc3848ab3118a 0x2b7429b84c10962)) (q (w 0x121c2448055108e 0x191436a894108a6 0x4540a6852f03a6 0x1c22145c14d02ee) (w 0xffc246810101fe 0x14dc29c81eb0982 0x74c3228115029a 0x7ae1458add0a5e)))) (q (q (q (w 0x177c07c83151519 0x5dc0f5428b89e6 0x5dc1f141eb829a 0x7ae0a681eb06a7) (w 0x1ba40908a7d153d 0x1f52186c30d00ea 0x177c0d181ab059e 0xf941f0855c859f)) (q (w 0xc3416786190a76 0x13e4406885102ee 0x19140f584ff09fa 0x14bc0e980070c0a) (w 0x1cba0f5c115029a 0x18fc21b42cf89fe 0x114c244810102ee 0x21cc3b0430d89fe))) (q (q (w 0xa2c545817d0346 0xc343e580f9062a 0x181429b85390d0e 0xb3c27f85df000e) (w 0x74c322884302ee 0x53441e87f90a5e 0x13fc1a981eb022a 0x14bc0e986451086)) (q (w 0x18ba08ac1eb029a 0x196c373414d8b36 0x10ec21786a283d7 0x39406f866a861b) (w 0xf865ff8ad086a7 0x6c64b181b30361 0x2882217c1250fc9 0xf8c3434437820a)))))) (q (q (q (q (q (w 0x256c3f044b18a6e 0x13dc1f688e68b37 0x18c21f6c4e512ee 0x17ac332831d0b32) (w 0xbac5e588590e62 0xfa40a882e305ca 0x1e8457b88e915ae 0x1c302854b0356)) (q (w 0x1f2441781151066 0x74c16183770f62 0xfa44d641d3822a 0x152c2ac817115ae) (w 0x2a2c417828b0346 0x177c003831501f2 0x5f414542c3822a 0x1ec416180770ebe))) (q (q (w 0x2bdc417428b822a 0x4543d8828b022a 0x74e08a883103a6 0x1d82145c6510b35) (w 0xb0e32887530952 0xa2a1bbc1870f4d 0x19445e08377030e 0x194410f81d309ca)) (q (w 0x1944387428b83a6 0x163c402459b8f4a 0x45c4ae89f1161e 0x166c16083ed01fa) (w 0x110c25385df0f4a 0x1394328897709ee 0x12a4124459b8692 0x92632886050ac2)))) (q (q (q (w 0xd7412d81850585 0x92408b861d05c6 0x166c16083ed01fa 0x2f040b881150bbe) (w 0x1394328897709ee 0x1944145821f0692 0x16fc2d9411583a6 0x74e22d8936822f)) (q (w 0x92621684390031 0xa2e08083990919 0x552161c4551395 0x2ffc50e41558316) (w 0x12a60bb811e87db 0x1eda2b0c10f104d 0x15d456b859b8356 0x9ec2c082b88c33))) (q (q (w 0x158441e86190f9e 0x209c42285e90aee 0x64c2cd87ce8ac3 0x15d456b86890702) (w 0x13042658819107a 0x2114413884d05fa 0x1bfc072856a8327 0x240c06187750cbe)) (q (w 0xf240f9857b1216 0xb020f9c8010af2 0x14e427b812506da 0x1c340e581f30852) (w 0x1bd437d86f70d5e 0x159c2b480570736 0x15dc1e081ef078a 0x211442881930af2))))) (q (q (q (q (w 0x14a421741f38ac2 0x21440c981f302ee 0x12944194193904e 0x15e42bb856683e7) (w 0x20cc0f989cd072a 0x21444138193021e 0x5e44c04193908a 0x15e42bb856883e7)) (q (w 0x3a436e881885fb 0x195c5c0436d81ba 0xf164948ba88783 0xaf40e285711089) (w 0x125c24c83950bb6 0x15dc4f58319021e 0xf2642685e90af2 0xf22217c10f12fd))) (q (q (w 0xf264138193094a 0x211417e81c50789 0x43c13d85770af6 0x15863cd883c878b) (w 0xdb43db87cf0aea 0x209c0c983c50f9e 0xdb641385170792 0xf16419800f0f6d)) (q (w 0x3a42ba85610f6d 0x13dc2f48aaf1032 0x1f3c3128847021e 0x209c1b68193078a) (w 0xf1646f846e86db 0xf2628884d70a81 0x105e28d84170a81 0x15865608401166d)))) (q (q (q (w 0xb822b5c26b0405 0x22222b8c5cf0ba6 0x171424c457989b2 0x1f6c08a87dc8af7) (w 0xa7e26c829e8b03 0x17722cdc0490241 0x15e20d0c19f0342 0x18662868655094a)) (q (w 0x18fe3e280070f8d 0x1cca343c50f065d 0x1abe08a8689800e 0x7c00b801b0f0e) (w 0x3a43cd87ae8dab 0x161436ec0071046 0x2d5c26c88a70c7e 0x195430c853d0bf2))) (q (q (w 0x1eb406e879a8dff 0xa7c40a84bd0292 0x2d5c2c2863f0dfe 0x1864187853d031a) (w 0x19542fc84d9114e 0x2b5c2c2853c853f 0xa9a30cc8170356 0x4543e242a7857e)) (q (w 0x1eb430c88148dff 0x45432a82a70dfe 0x186608a8782854f 0xa9e30c8187054d) (w 0x186632a82bf0ef1 0xf7237fc39f0929 0xc3c0c683f114a2 0x1e0c2508ab709ca))))))) (q (q (q (q (q (q (w 0xde21f8c6550f0e 0x2e240eb83631336 0x11642508ab7137e 0x177c1114709853e) (w 0x1f1c3d78823117e 0x88e32a84e50e12 0xfe43be85130f19 0xc3c29e818d029e)) (q (w 0x205432a88bf01ba 0x20443d687c509da 0xa9c30c83f10446 0x144c3fd4223853e) (w 0xfc62be8630854f 0x3740748af10f8d 0x5c45c943f9800e 0xafc1b586970eba))) (q (q (w 0xfe43d787870caa 0x208a1b5c223000e 0xdac3e387af0f36 0x1c29e83f90b0a) (w 0x129437f42238446 0x12944db436b8a26 0xd8c1be815c87f3 0xf7400e80210032)) (q (w 0x19540c689b107f2 0x88c25285e9053e 0x1034003877c82bb 0xa7e21e85f48447) (w 0x127229ec50d0af1 0x74a1fcc3f91242 0x9c08d41d389be 0x95454c4027823e)))) (q (q (q (w 0xbbc1738b348af3 0x2d2c57686b48c33 0x111c13580be8cab 0x48402489bc8d2f) (w 0x26d237fcaf30236 0x13141e5470985e2 0x13fc47f83e30e1f 0x1b7c19385ed0d4a)) (q (w 0x1cbe0bb86bb0d62 0x11bc024802b1351 0x1de608d812108e6 0x47c025804d0ad9) (w 0x94c55047fb9646 0x201600387dc84a7 0x1cca422c1731301 0x204a423c10b020a))) (q (q (w 0x18fa439c007022a 0xf72444c7c7022a 0x82c0ed488d89b6 0x682453c1a715ae) (w 0x22320d0c4590bbe 0xfac58f488d89d6 0x6862fb81a09153 0x682443c8870a0d)) (q (w 0x13ac5c741a18bca 0x2306202868c9157 0x38c467c45108dd 0x239e27189ae91bf) (w 0x1dcc18485e1067d 0x23a650b83a8867f 0x24860cd819f176d 0x1dca494caa30ee5))))) (q (q (q (q (w 0x67c06e80e9163a 0x2aec2b3493b8336 0x17843b949418ad2 0x24a249dc0e91276) (w 0x66c0cf82e305da 0x24a626b85428337 0x60421588ab07b9 0x256e0878ac49293)) (q (w 0x28c24aec19d033e 0x134433384530a06 0x1c5c07280e901be 0x138c26b83dc92ff) (w 0x2636025811c9303 0x17a408783310579 0x26be2228126932f 0x199a4dac10f13a5))) (q (q (w 0x11da4dbc0e101ce 0x21c0a249bd8bc6 0x178c2608a2a937f 0x254613d89509397) (w 0xed608f83b50241 0x27024f3c5e31661 0x9ec15f89e100ca 0x197e06f865e93d3)) (q (w 0xd662a585b306b1 0x1fdc0ec82071819 0xd641ae835705a2 0x462a580030022) (w 0x1a6c0da81d51591 0x1aec33285ed0e8a 0x6d61658003143a 0xb462a585b31559)))) (q (q (q (w 0x28740da86090aad 0x441658bff05a2 0x31c2e18195096a 0x152c08f811b01be) (w 0x6d603d8b188023 0x286a165c8dd04dd 0x2ac225ac433087e 0xb4434646098a96)) (q (w 0x27b6499884a91bb 0x5c427380f9131d 0x27c60c38b0a931f 0x291a507c043149d) (w 0x41c52a41898312 0x13c426f80189443 0x138c26b80189453 0x17141b54a2b941e))) (q (q (w 0x10c01f8a2b08fa 0xdae22c84a11442 0x286c48581890ed5 0xbb43f584f109be) (w 0x62626080fd0e06 0x8540c484f310a9 0x1ef40d187d5037e 0xe41b588390c82)) (q (w 0x6242518a0e8313 0xdac41c87bd0e3e 0x1c7e00781c28313 0x120c1b588390312) (w 0x120c38f41898f7a 0x13c450d436b8f7a 0x126c24c84b90832 0x1164507847d0b8a)))))) (q (q (q (q (q (w 0xdac251803f0086 0x15ea1b5c81f0312 0xfc515847d0a26 0x2e1a20cc4a108b2) (w 0x3cc50d87470a26 0x26f423e84e309ae 0x116420c81c30bc6 0x68c4f641c38942)) (q (w 0x20e40e183811086 0x62640f818906d6 0x2e605c8159017d 0xd720acc4f308ed) (w 0x207a0e1c2130416 0x1a8452f436b8da6 0x3f408f80770ed6 0x2d4485876a8833))) (q (q (w 0x514273815b1072 0x85420c8171029e 0x106607e87bd037e 0x36606980d90289) (w 0x1b401d803f0831 0xd2421b80fd023a 0xec01c84188943 0xd2425080dd086e)) (q (w 0x1c0c30586108833 0x10143de86370cd6 0x170413a88710916 0x68c406828f0b76) (w 0x3f4416811510aa 0xdac20c82e30faa 0x6f40c48025103e 0x207c1b584190436)))) (q (q (q (w 0x6fe10d81be86d7 0x104c29b80b71069 0x80c04d816f09ee 0x13c441c8a1b0256) (w 0x53c25d84c109ce 0x6f401c803f028a 0x2de16e87a30656 0x7fc0dec5830a6d)) (q (w 0x242c0ba857f12c6 0xff4064876b00ee 0x139c27888391436 0x218c0a784bb0982) (w 0x21540bf880d10a2 0xda220cc215022a 0x240c41c83310cae 0x12d429644378f7a))) (q (q (w 0x59c05d84bd0826 0x1dac198809302de 0xfc0788747086e 0x2dc10a841901ba) (w 0x1ef416e81bf02fe 0x1daa01fc82d0faa 0x11f4253807711b2 0x86c14d82f91652)) (q (w 0x774126806d149a 0xacc2e881c503b6 0x68c3d183311492 0x1ef401f82bf0bc6) (w 0x1dc0c1876a816f 0x8560b88121037f 0xacc0e281bf03b9 0x85406e8aa906be))))) (q (q (q (q (w 0x178c0d187bd016e 0x207c1b5803f057e 0x135c4f3403f8312 0x2ce410d898e816f) (w 0xbb40a841bf89ce 0x8bc1668bdc842b 0x76c1aa86e9070e 0x199413b865a8537)) (q (w 0x20e213bc3870dce 0x48410d8ad5131e 0x1d401881c1158e 0x214413b80250006) (w 0x20b440f8637101a 0xfc3f581a30312 0xa6c12787d50b82 0x8542df855910a2))) (q (q (w 0xfc3f585c10c6e 0x20b440f811510aa 0x29a20e0c1a30312 0xd4436183b50dde) (w 0xb0c37987b88437 0x7a437381c701fe 0x76c374838704ee 0x8540e082e70436)) (q (w 0x161c3de85590c6e 0x68c40688510b12 0x20b440f811510aa 0x16fc01f87eb0312) (w 0x263c3ea41c18b82 0xd6c17182ed1072 0xd20f4c35517f6 0x76c0f482cd045e)))) (q (q (q (w 0x210a10ac1a310a2 0x31c08d41c18382 0xd4435a86b301fe 0xb9c3de8215049e) (w 0x7043088aff05de 0x45442a88510b76 0x1fac0c4882d103e 0x8bc33241c1807e)) (q (w 0x15741c381e90dce 0x210c3748b0903b6 0xb9c17788510c1e 0x45442a81a30f7a) (w 0x624416803f0fd6 0x155c4214215903e 0x68c10a85b70437 0x16dc0d1821a842b))) (q (q (w 0x45442a82150c22 0x8560c4882d103e 0x6fe0bb81bf1071 0x1dc3b5817d0d2d) (w 0x1ef410e81e100da 0x139c59c421b8346 0x20e4173872e843b 0x6fc10e81c306ba)) (q (w 0x76c117880d10a2 0x21540d187bd03d2 0x3e4416821b022a 0x7045cf87d5042a) (w 0x207c08a88550346 0x624416803f0fd6 0x14dc200842883d3 0x27543a342158a76)))))))) (q (q (q (q (q (q (q (w 0x3f40be8973147a 0x1b4360421b823e 0x96c3b584470436 0x1fac40f81e9049a) (w 0x6fa0f4c7bd007e 0x2e7c3ea81e901f2 0x45442a81a30382 0x624416803f0fd6)) (q (w 0x129c2a0403f903e 0x6fe10084b28313 0x11ea0e0c50d174d 0x8dc10c41e989be) (w 0x80604988db11b2 0xa520c4c4e70311 0x14ea104c209040e 0x6210cc4cb0272))) (q (q (w 0x126c10dc363073e 0x11645c48aaf0a42 0x10c414f421d821e 0xa6e5e3854484ef) (w 0x7ea14fc5e9085d 0x165453d42dd8a52 0xd8e48d89a286bf 0x1f542f2877305b9)) (q (w 0x14d21b5c0070f8e 0x1cdc3638a170846 0x4821dac58b0e62 0x41c3bd441982ea) (w 0x43c2f4849e8853 0x43c0bf816a885f 0x12862f381fa886f 0x130448644b58faa)))) (q (q (q (w 0x111c3a944bd8f92 0x12f63e484bd02ea 0x9de25e84db04ed 0x295a25ec86d10d5) (w 0xb4090450d82ee 0x2222016c073014a 0x16a430e40a591ea 0x23d42fa45138c42)) (q (w 0x29605285f48a5b 0x156629085270be9 0x1f241db84a50a79 0xabc24f457b9112) (w 0x11145c142af8bb6 0xe3404583fa8b07 0x2c345ff835c871b 0x1f542618ab30efe))) (q (q (w 0x13dc29485370a72 0x2ac42b68231013a 0x49c3e481791106 0xe7c1ca87cf0f82) (w 0x1d4c3e587cd0a96 0x1efc5c487c507be 0x1dec09481070016 0x10e42c784f5071a)) (q (w 0xe843b988f50436 0x1dfc567409d9112 0x5e629b84c30d9a 0x2bf2118c5e51569) (w 0x28645498661070a 0x13dc11887d5141a 0xb442ca83e102f2 0x1f243fd88831562))))) (q (q (q (q (w 0x30404e81710302 0x1f143df838d0ef6 0x163c5c4800b09ea 0x23d410d83df0872) (w 0xe543b987cf0f82 0x22243e6854b0742 0x2763a987cb0c0a 0x110c252884f0a7d)) (q (w 0x30644487c9076e 0x17a40bcc10f174d 0x163c0bc821a87c3 0x5e644485e90ee6) (w 0x80c19d82810d89 0x17a43b9826504d6 0x5e61d581788677 0x2a821f0c3e11111))) (q (q (w 0x13040b8853b141a 0x2143e283fb017e 0xf8410d83df1712 0xebc1d38bd30ef6) (w 0x1f0419d81790756 0x27c1d087730f9e 0x15b40e2809d088e 0x8c43ea85970a96)) (q (w 0xe7c06088830b2a 0x22243e683950f96 0x9940e8833a810b 0x27e04e88890742) (w 0x5e644485590109 0x111c0bc80890171 0x27c1d78085013a 0xf3428b80c0810b)))) (q (q (q (w 0x1f2204ec8890f92 0x2742fa82a709da 0x1f2425283b70af6 0x4c444e409d9112) (w 0x17d427089f30c3e 0x91c3b98303116e 0x19144448ac30462 0x22243ea85290faa)) (q (w 0x283430488b8813f 0xf7c3e787c102ee 0x1a0418e83ec8173 0x1f342a580b903e6) (w 0x1f143e587cf1566 0x1e9404e88891712 0x152c14e40b98c0a 0xea41f6820d1392))) (q (q (w 0x96c340831b063a 0x1d940a540c18d5a 0x1d4c044817d036a 0x3063e782e30182) (w 0x2a243bd83031165 0x1d4c044817d036a 0x13d41c680c103e6 0x163c21c87cb0ee6)) (q (w 0x2e450b8605013a 0xf7c3e787c10f4a 0x10a204fc09f013a 0x10ba05cc4971136) (w 0x27c05240c188c2 0x27c00587be813f 0x250204fc8890a5a 0x278c2ca87cd0a96)))))) (q (q (q (q (q (w 0x10ba052c3fd0906 0x22242938889010a 0x1c2c5804131813e 0x5d416680c70d92) (w 0x28342e1853508de 0x17cc26184fb118a 0x1fec061810282f3 0x1d4c0ba890b1206)) (q (w 0x1a2c37b8559014a 0x1f3c3e086cf0e02 0xff41e680850906 0x112c16987a50a96) (w 0x222422c87c50f96 0x4c404f87cd013a 0x167c2928230810b 0x112c0bc8084814b))) (q (q (w 0x2943ea87cb0a96 0x11643e2809f0f9a 0x21604e88890262 0x26d204ec14d0c65) (w 0x206c53d409f82fa 0x217c46b82c50c1e 0x9dc2a141318bda 0x1794226414d8a8e)) (q (w 0x8c60bb813082f3 0x17a414181090571 0x79c121891284ef 0x13c423b429d8bda) (w 0x125c2e285590716 0x116425183a10936 0x3dc56542a7821a 0xb4e2788558859b)))) (q (q (q (w 0x280a19dc10d0851 0x227c2ac41338266 0x12ec45a42d385a6 0x2e419d821b0932) (w 0x1dcc153838f0ef6 0xcea05cc2d308b2 0x11ec2e28499071e 0x2e616984590172)) (q (w 0x11f42e2810f0931 0x2e616984590172 0xcea1c7c5b30c61 0x171424c84790722) (w 0x116405c8b7b05a6 0xb3205cc0b909e2 0x14da05cc0b9054e 0xbbc18f42318462))) (q (q (w 0x29ec11a82430d1a 0x1bf437185ed0c66 0xb4e04287d2854f 0x221219dc65711cd) (w 0x21c064439189be 0x26e4544856a8757 0x110405d43af8106 0xf8654482fa876f)) (q (w 0x1dcc166808902a6 0x24c05d43ed8306 0x2e625180b88853 0x2372230c5e505b9) (w 0x1914543447b877a 0x126e450854e88fb 0x123e24784910c85 0x152c40587fb0e39))))) (q (q (q (q (w 0x12ee072865e8923 0x2a0a261c3ff0ac1 0x6d210bc2d7042e 0x26140b3452d8876) (w 0x150e140812b057a 0x1a72015c02b070d 0x1fb22a7c42b0a22 0xd22acc809022a)) (q (w 0x1c3d74561849e 0x1d3a2bdc7ad0ad7 0xaf22d4c44f098e 0x102c319461d9812) (w 0x162c39886c713d6 0x135c27186a28c67 0x8ac1f2868c8cb7 0x2bb41ae83570c2e))) (q (q (w 0xb1434746179696 0x1a2e43386608cbf 0x116429f8a351301 0x128c28a84430c96) (w 0x1a862f187728d1f 0x1b0656a81110336 0x6843cf868f0f16 0xd5c0b888cc8343)) (q (w 0x1a3e32587770632 0x66e0cd82ed0d41 0x1e2c22184a70d1e 0x1e1c357879f0d82) (w 0x5c00f83190342 0x12f20d0c7770036 0x14fc446859f073e 0x192c2218515094a)))) (q (q (q (w 0x1a8600387868d1f 0x1e0c003895d0e91 0x6c00b801f0342 0x1b060c588d08343) (w 0x1b1642f823514f5 0x290a364c12b02d9 0x193449a46e38c92 0x1bce2f189208dcf)) (q (w 0xb3214fc517053d 0xa1409942cd81f2 0x1c060c28a768267 0x225a34cc4ed0d31) (w 0x17f4343471d894e 0x6160c289ae8d0f 0x10da38fc6531239 0x149425e44378662))) (q (q (w 0x14962ba865e897b 0x274a2d3c5770b4d 0x37c2e5465f82fa 0x2c340f782528b97) (w 0x94e530865483df 0x185a153cad9054d 0x3c444f461794c2 0x136c2888a148cab)) (q (w 0xce40d0833c8e9f 0x1d96218841e867b 0x1ee641787a11061 0x12b62f784ad0c25) (w 0x208c405c0071029 0x2342c983fa9037 0xafc19582b48b27 0x201640287da906b))))))) (q (q (q (q (q (q (w 0x52a296c0890a59 0xcd419582fb010e 0x21ae0788b94909f 0x205a442c44914d5) (w 0x1a6244bc007022a 0x225c41246998a2e 0x10f43c6869e912f 0x151444b88f509da)) (q (w 0x60428b865109da 0x10145714545912e 0x100c2008a7a8d3f 0x51410b816c8f1b) (w 0x1eb244ec97b0252 0x15ba450c7bb022a 0x24a2459c22f046a 0x269c24948b58a22))) (q (q (w 0x22e62738b548927 0x2e72466c8ab0435 0x21c34b48d1825a 0x17f4291863c8d2f) (w 0x123e58d848e91bb 0xc0608d83010241 0x129c0a6833b10dd 0x195c1b3863f030e)) (q (w 0x13fc2628130829b 0x243627f86c491cf 0xe3e2a5891f071d 0x1bf43a1870708ad) (w 0x244e32589768e0f 0xaa456c6c71159 0x2a9c4d683010de2 0x73c101402b90ce)))) (q (q (q (w 0x42c39482bd0a86 0x24864eb8bec923b 0xeaa122c26b0489 0x70c05643ab84d6) (w 0xf8c39784c5054e 0x2434352885f0a6e 0x13fc2f681770d26 0x24a632b8bc48e5f)) (q (w 0x2b249ac08712d9 0x1f224aec8d71152 0x115c487496d8e5e 0x283447682191696) (w 0x25ce2f681770996 0x1f042a587fb0c55 0x17bc22787cb0f9a 0x1de44c180e701c2))) (q (q (w 0x132c10c840115da 0x1f3c0bb8a2f0a1a 0x2b0c3e980070f82 0x18fc3ea8529068a) (w 0x129443b440188ca 0x1f24325899f0baa 0x17a43ea83450802 0x1006232863f021e)) (q (w 0x1f242328bf10c7d 0x17a416084928a1b 0x124e232863f0bb6 0x124c2f7c4a5092d) (w 0xd243e485170a1a 0x119431f810f0bd2 0x1a4c476847a8927 0x28342f689730e9a))))) (q (q (q (q (w 0x2fec23dc2d302ee 0x1f3424987c10f9e 0x1f3c23d450d8802 0x100424987cd0f82) (w 0x28bc17788e888f7 0x1f3c23d835d05a6 0x124c0bb84010f82 0x86416944018a1a)) (q (w 0x86624981770802 0xb4e28186191331 0x13dc200c1810311 0x2e444487d310be) (w 0x17342c9891c88f7 0x21bc38e838b0a5a 0x2d540c484170ef6 0xc6427389710302))) (q (q (w 0x1dcc253844308f6 0x1cba249c2190f8a 0x1f4c3e387cf0f82 0x8643e280b91112) (w 0x1c7443781888a1b 0x124c2e281810886 0x8643e2850d0f92 0x186625388b88927)) (q (w 0x1f1408581050ef6 0x25b4249862b8432 0x2e43e388890fa6 0x8643e287c10f9e) (w 0x43c2948aae8927 0x16ac31e471d8bce 0xb042aa85d7129a 0x1f541a283490bce)))) (q (q (q (w 0x2d1c4ed45ab8926 0x7143e586fd05a2 0x1f043e7861d0986 0x1f1c1a285e70692) (w 0x13141f187d50e3a 0x2143e985390a6e 0x13dc10c87c50f9a 0x124c3e481770b56)) (q (w 0x115400887ca8b57 0x1f3408d802701da 0x3b630b853a8023 0x1d4c04c817d17f1) (w 0x1b1c1ef857f0bea 0x440e9867f0492 0x1f143e087cf09fa 0x5dc08f806d1692))) (q (q (w 0x2aaa008c0850fa6 0x1dec00882c30516 0x42c08280270236 0x1c743e385ab01fa) (w 0x8643e287cd0f82 0x1f240bb84930faa 0x8a4116856e8023 0x15be459835b0493)) (q (w 0x8643e284e71225 0x147400884930faa 0x4600884930faa 0x124e00a82c11349) (w 0x1dec02e82c1118d 0x11741a487730926 0x18ac10c87c50022 0x1f540c885f48927)))))) (q (q (q (q (q (w 0xee423d84750716 0xb0415b88530632 0x176c2e883490ee6 0x14cc24984a70c56) (w 0x4422d845d0ef6 0x129c45c82190f8a 0x155223ac2190f8a 0x122407e850d0582)) (q (w 0x1f1c22585db0692 0x8643e2801108b2 0x248223dc4750f92 0x1f541a2894d0582) (w 0xd2423d84f709fe 0x1f1c2ed85d50ba2 0x8643e2801108b2 0x14d2008c4750f92))) (q (q (w 0x123a10cc4cd12c2 0x5fc3df44758bae 0x194c401447b8022 0x13dc27f84b4891f) (w 0x9b422389d48927 0xbc49987ca896b 0x1d4c0ba89030056 0x943bd87a5096a)) (q (w 0x443df87cd0f82 0x132c3e28971099a 0xfb2015c0850fa6 0x10e43a9802f8a5a) (w 0x74c3d285f51206 0x23b43ea85e703f6 0xf2c24383fd0b72 0xac335888b1556)))) (q (q (q (w 0x1f3c3b9828b0586 0x443df87cd0f82 0x131426684c108f6 0x2143e984cb0f8a) (w 0x443df87730926 0x17ac48d8a408057 0x1934226832f04d2 0x13dc27f87d50bce)) (q (w 0x11ec00887bf0ee6 0xcbe01580850fa6 0x443df87730941 0x184c47382a687db) (w 0x1f3c3c685ed0432 0x2143e980110f82 0x13c4017444d8a6a 0x17d431f81750ea6))) (q (q (w 0x193437383ed11ba 0x108422687d50bce 0xac19785370a6a 0x443df83310906) (w 0x14a41f6402b88f6 0x184c2cc8524805f 0x17b453d885f121e 0x132c3e6802f0faa)) (q (w 0xac3e380b90f8a 0xbe04287d30022 0x111c0498a3d0ef5 0x5d43a9812904da) (w 0x170c3fd89a8865f 0x2bcc4a0891f058e 0x28641da86f70a96 0x243c30982131542))))) (q (q (q (q (w 0x132c27d85010bda 0xcbc1b58a570272 0xbc27b816b02de 0x1f1c05c810f0f8a) (w 0x1f343e087cf0056 0x11ec00887bf0662 0x1efa015c0850fa6 0xac3e48011029a)) (q (w 0xae26288e28023 0x2332017c51d0801 0x17840df4085894a 0xf9c49140b98612) (w 0x5363c382fa8273 0x6fe28785190819 0x2aaa163c4c31541 0xc4456413f827e))) (q (q (w 0xcbe32785828063 0x5f40b6813b1511 0x454405436b812e 0x116c16c80da876b) (w 0x24c41d82030e5a 0x1e3c0b38099012e 0x25c4085872c85b3 0x74c295883a87db)) (q (w 0x5041f682d8889b 0x4ec0be80870106 0x146c41d41418112 0x43457442d98a22) (w 0x149c290883a88f7 0x1e3c39481408927 0x2c420f4141810e 0x8fc123806b0163)))) (q (q (q (w 0x43400e816f0746 0x25940a4872d025a 0x25c0a0808302fa 0x5a21d1c0890926) (w 0x124c1d1813d08f6 0x25c041808902fa 0x4f41f681688747 0x10cc11d80bc827b)) (q (w 0x92c059841e8477 0xfb2059c8430b4a 0x17c058424b8106 0x1ac20880bc80bf) (w 0x8fc123823900be 0x4b400e824b02de 0x4f44b281490e5a 0x504041808902fa))) (q (q (w 0xfb4100405f812e 0x1ae041817d0472 0x26ea058c4df12f1 0x2f2057c0af00ba) (w 0xe8c04b80af00d6 0x104c20d82d9089a 0x5f40a080b11076 0x1cb202fc05f0112)) (q (w 0x17e041805f12e2 0x59a035c78f0e51 0x4ac03580af87da 0x21c3c7805f0406) (w 0x2c441d80990106 0x17e044817d0282 0x24c09b817d015d 0x20c02f80f10e5a))))))))) (q (q (q (q (q (q (q (q (w 0x17e043878f0e52 0x22424988231016 0xa140a182e080d7 0x80c3968601025e) (w 0x26404b80931076 0x20c04480870f1e 0x2f0c05940af80d6 0x194411823b105e)) (q (w 0x1cb4086805b00ce 0x4a410180fd1076 0x5b4364816f025a 0x21c0be878f015e) (w 0x17c40a80830112 0x1e3c043872900d6 0x20bc5d0884080bf 0xb7c0a588d109c2))) (q (q (w 0xcac10187e105ae 0x25c02f817d0f1e 0xcc43f0406782ca 0x2104417806b9742) (w 0x3bc00884e1107e 0x2bfa057c0f1102a 0x133c3fc883d0c66 0x21042f587e111fa)) (q (w 0x2324573884f1086 0x19c10280af126e 0x5f43c7883b0956 0x59404c83190252) (w 0x44078881501ae 0xecc1fd406781de 0xb5c05f82030442 0x10fc0a58541042e)))) (q (q (q (w 0x1ac00840af907e 0x210418189fa80d7 0x19c057882f00d6 0x1e3c07880ef102a) (w 0x264094805f02fa 0x2052033c165012e 0x20bc27880af9742 0x2ba06bc83f0167)) (q (w 0x210c06b883b03a6 0x1f84420882f11ae 0xc0c260883f0022 0x51c17182ff05f6) (w 0x26404b8067028a 0x4a402f817d0f1e 0xfbc209883a80cf 0x51c10b84b90176))) (q (q (w 0x208a057c78f028a 0x5a424980d7800e 0x2102086c81502fa 0x13ac27a882f00d6) (w 0xb62035c815021a 0x1b448b882f087e 0x85c3f080b50176 0x3bc035814b109e)) (q (w 0x5a405780dd01e2 0x17c0be878f00ce 0x10cc41f40678252 0x2be19a82fa80d7) (w 0x20bc05784a90fc1 0x2d405d806d00d6 0x34c06c889d028e 0x19c07e816102c6))))) (q (q (q (q (w 0x4a402f817d0f1e 0x20fc059883a80cf 0x4404c816b0972 0x25c181884105fe) (w 0x1e3c0be812902ce 0x20bc28b80d680d7 0x51c07888151742 0xc0c008884100d6)) (q (w 0x5ac0b3809705fe 0x17c0be878f020a 0x20ea035c0670252 0x104c0a384b907de) (w 0x5b40b380bb01a6 0x1f8417d809704c2 0x17c0be878f00d6 0x208a035c0670252))) (q (q (w 0x1e3429a40af90ea 0x11bc227892b08ae 0xbc405785291086 0x13dc3fc883d12d2) (w 0x2104417883b07be 0x20ec40a883f09ea 0x4406e80f10132 0x5ac0b384c10972)) (q (w 0x3640a58879028a 0x5f4094806700d6 0x163c1fd405f80be 0x1c40e40678882) (w 0x3dc43e406b9056 0x2ce0748336815f 0x7ea05dc32908e5 0x144446840d989ee)))) (q (q (q (w 0x2abc2e98a02821b 0x4f608380f10252 0x17f428f812f1129 0x5061748a6c825f) (w 0x11e20a1c3e91579 0x586260860d0f56 0x58e2f2851f174d 0x1bfa0b5c4e3113d)) (q (w 0x128c10e420193f2 0xf2c5ea895e842f 0x6a409c8abc843b 0x183c331847307e6) (w 0x132c2e085b9177a 0x9d45fa42219402 0x6ac56b88168473 0x161436e87ad102a))) (q (q (w 0x110c275838d0477 0x16b4008424786ce 0x24a2123c017048e 0x91e123824b89c6) (w 0xccc3438b630031 0xe9401b42618cae 0x54221801909ae 0x195c25389f1094e)) (q (w 0x151c5858942806f 0x3a43314285830e 0xb664088bb905af 0xa1622186570509) (w 0x20b416fc007103d 0xf0426082d88653 0x1d3c00c82d98a36 0x8e40f543358cae)))))) (q (q (q (q (q (w 0x152c57b8139070e 0x1eb440a88170f42 0xf5c0088335000e 0xca42f6800d030e) (w 0x98401b806b050a 0x5c0128367048e 0xde221865702ba 0x98c13488470f29)) (q (w 0x130430982e306d2 0xcc43be851b0782 0x7ae32b874f030e 0x7ac00382d90819) (w 0x61c2f683d70022 0x1d3c0ae806b0652 0x1e0a0f5c4430cae 0x7ae0f582478d42))) (q (q (w 0xccc3438b630445 0x1fa0f5c65703d6 0xde41bd83b9065e 0x2d8c1ee801d0042) (w 0x110c32b83330d0e 0x1304198836284c3 0xee403f818f11ee 0x842f6837906f6)) (q (w 0xf7400e869d1436 0x984221865702ba 0xf5c008418f894e 0x129c32b8b0a84c3) (w 0x17402d82b2850b 0x63c0c3828480b7 0x135c494418f83d6 0xd9c01b81eb031e)))) (q (q (q (w 0x5ae253816a831f 0xf3a0f5c4670021 0x92c123810b020a 0x168411d85b4850b) (w 0x440c6836905f6 0x91c221833313c2 0xd7c2da418d8cae 0x2b414d858509ee)) (q (w 0x6341b4832905c6 0x57403584430cae 0xbec2b88542831b 0x634131826d0966) (w 0xf341238331030e 0x63c1b3824b050a 0x1b7c18f4037806e 0x6361078294830f))) (q (q (w 0x271a0c7c2f1015a 0x5fc13184b305f6 0x88607482208477 0x134c233815713c1) (w 0x12cc2b885b0848f 0x3c207424b84c6 0x2b32142c4ff0c4a 0xc1c125c24b02fe)) (q (w 0x4409887990662 0xcc412541318692 0x4414281308497 0xc1c3c1824a8263) (w 0x4c426580110da6 0x2454369806a8263 0x2082098c0110262 0x1c409424b922a))))) (q (q (q (q (w 0x203a14dc5e3050b 0xa6c13d82bf060e 0x1d64069819885b3 0x20d4032829b05b2) (w 0x196125827b0f16 0xafc032885b0ee1 0xafc5f0877080cb 0x1960088065060e)) (q (w 0x3ec59680f30eb1 0x1c30988130982 0x17a41598821039e 0x4d419585c50ba2) (w 0xafc171830505f2 0x34e2f6878b04f6 0x1dc12689570ebd 0xacc0e281dd03b6))) (q (q (w 0x304c0d187b10662 0x19406982ab057e 0x4401b8131106e 0x34e5a1836480cb) (w 0xafc3c582471071 0xfc2f1855081e7 0x3c3de4131903e 0xc1c0798131000e)) (q (w 0x34c4e040f3806e 0x3cc199864d13d2 0x9ec15f8065060e 0x2e428540658022) (w 0x19419f86530612 0x127a032c011057e 0x6ac16b40b98436 0x3ce439882081a7)))) (q (q (q (w 0x2b5c48183e907b5 0x2ee43ae87a1114a 0x85a098c7af1046 0x246424741358bd2) (w 0x208a0ccc33102fe 0xc3c0cc4217876a 0x1abc4f287868333 0x67c00b801b033a)) (q (w 0x6661988199003e 0x48a123c3e9154d 0x1ac40c34123899a 0x13fc486885f030f) (w 0xa6e1728b408497 0xaae44786d11311 0x148c4ff42bf8cce 0xbe62dd8afe85b3))) (q (q (w 0x26ac3cd80dd02c1 0x11c51341618356 0xc2617786ba860b 0xb2a17cc2f90521) (w 0x42187c98b0982 0x136c00c400f801e 0xbfc0a7432f89d6 0xcde176830e866b)) (q (w 0x27f219fcba1001d 0x13e4589435f81ea 0x7a622d81e886c7 0x5b21b2c8f315fd) (w 0x26fa1a3c097068e 0x4a41a3827d05fe 0x20fc1bd434781de 0x645ac432f865e))))))) (q (q (q (q (q (q (w 0xe8e2058886871b 0x421d9c12d179d 0x741c642ff85fe 0xf062908bce876b) (w 0x10425f80d506f1 0x133430a40d588ee 0xbc43c28610879b 0xf6e28b882287af)) (q (w 0x228a1f6c4f316a9 0x107400843ef89de 0x103e3b782dc87f7 0x1a8a183c3070021) (w 0xb6c30144118a3e 0xcec58586a285b7 0xcee1a48377116a 0x18e42da85eb0ced))) (q (q (w 0x13c425186548827 0x10764e580108837 0x18ec2c285eb0c21 0xb8c17d85a10b6a) (w 0x9b4326876f1346 0x163c208857a8867 0x1dbc028861f07de 0x1b8c09285f70c92)) (q (w 0x2f42028c4c10bce 0x152c0ba81b11562 0xb0c3a887b30516 0x1a8c21c84330f6a) (w 0x1edc3d486e703a6 0x133426283330bce 0x132c3d686d30022 0x1dbc06c80510f76)))) (q (q (q (w 0x58c10d40d98bce 0x1cac084899b0836 0x116425181d716aa 0x132c3d680d90f5e) (w 0x1dbc26080510f76 0x3662f3840e80a3 0x261a092c8b70d45 0x2cfc2bd41638a56)) (q (w 0x1ebc4a5806487df 0x36606c83ef0f76 0x29ca1f7c4b31521 0x2241f0440f8a56) (w 0x5d421087511346 0x13dc35185370a6a 0x1dbc32681fb0dce 0x3643d681d302fe))) (q (q (w 0x1ef42f3833300a2 0x152428c865a80a3 0x171c54740d98a8e 0x36625380d887c3) (w 0x1eb40038b4d0f5d 0x193c1bb844301b2 0xd243de80510f62 0x1eb4253833a80a3)) (q (w 0xd9c32b87af000e 0xdde0cc87ba81b3 0x4cc10144118996 0x13544b385a312f6) (w 0x1d44136809913c6 0x3643d8876f02ea 0x95a099c39f085a 0x19ac032829d0366))))) (q (q (q (q (w 0x1b7c398828b063e 0x1b3436383cb11c6 0xb0c1a487b70f52 0x13fc2f6821910be) (w 0x1c450890d11a6 0xb24125429d80a2 0x131425b8bbb11ae 0x22842f6829d11ce)) (q (w 0x1441a487b7000e 0x1a341c787b48497 0x14dc1f284fb08ae 0xba40bf81330a76) (w 0x1ebc29387b70f52 0x84c2f683fd0496 0x1ec402888d7121e 0x41c395413381b2))) (q (q (w 0x128c43f889b092e 0xddc0998064820f 0x2d5444d872a8267 0x1eb209ec4a3027a) (w 0x1ebc293813d0822 0x3643d883fd0496 0x1a8a099c1330982 0x217c1bb413d91ea)) (q (w 0x2c09e429d80a2 0x16a40628a008017 0x1ae43468695089e 0x25f410c82430426) (w 0x2c3dd84cb121e 0x1edc3d4829d0c52 0x165c06c87b10266 0x192062c0510b32)))) (q (q (q (w 0x13ec3d4891f05d2 0x243c313897d0426 0x10da09ec0510996 0x4f41ef86a3025a) (w 0x1ec4062813309ee 0x2c3dd40c581b2 0x3163da8133018a 0x154c36b82d705e5)) (q (w 0x84c09c84570d9e 0x13ec1628065124e 0x29ec4be89eb0a02 0x1eec26585ed121e) (w 0x1edc3d480c50016 0x3643d881330692 0x1a32005c56b00a2 0x25bc48682190486))) (q (q (w 0x18943db87a90f5e 0x17b430786130426 0x2dec35140c580a2 0xb340bf80b10bc6) (w 0x250448f82e90022 0x13dc44d87b50a96 0x115c36686f5054e 0x4cc02887b70f52)) (q (w 0x1164241821305c6 0x4f600587ad0946 0x31409e85870f65 0x3643d8860f0c26) (w 0x2c02062c0510bda 0x8d4358870b02ea 0x29ec29b85350486 0x84c3db84fb118a)))))) (q (q (q (q (q (w 0x3643d8860f0c26 0x14d209ec0510bda 0x4f4062878d0a02 0x31602880d90f62) (w 0x5d43a8826d09a9 0x4f606c87b10872 0x1442f688ed0f69 0x36a14ec0d90f62)) (q (w 0x36e078886b0b9a 0x2c41c8830b011d 0x1eba047c3d102fe 0x46c03981ff03ae) (w 0x5d404780dd0242 0x36c39584b50ea2 0xa741e5845b025a 0x1edc26687a9098a))) (q (q (w 0x130406c87b102fe 0x23e00587ad018a 0xee403183a111b5 0x374195812100da) (w 0x23542c9813d0e56 0x1a8c21c838b0caa 0x144312876f011e 0x31426080d902fe)) (q (w 0x2ccc099800b0f5a 0x23e12587ae80c7 0x23c2518b5500c5 0x1ec406284c1053a) (w 0x18e00587ad01b2 0x17e4290889b01a9 0x128c5c480690d46 0x13bc2ef87af08b2)))) (q (q (q (w 0x1eb43b787bb1142 0x2e099800b00c6 0x14e43d884430ae5 0x220c20185950816) (w 0x18943db87a90e0e 0x17c411c40638b0a 0x18c1cb888b0d1a 0xd6412689330366)) (q (w 0x2bf41ae85890b0e 0x1edc3d487b50a96 0x42031c2ed0f66 0x1e9c176808f81f2) (w 0x16845cb863a818b 0x1d4418684d481ab 0x1ce3d4866100e6 0x1d44044817d1631))) (q (q (w 0x2f5429c84210146 0x1edc3d4824d00e6 0x3fc02383d107be 0xbb44b4407380da) (w 0x2dbc46e86a28147 0x36e29386a281b3 0x8ac3c089b30521 0x14da078c35706ba)) (q (w 0x3e419a4133898a 0x4f61a288dc81f3 0x6ce42681151031 0xd7457f82070d95) (w 0x1df20e1c2eb0386 0x24c4b3420794ce 0x92e21f8ad28473 0x4214ec3110021))))) (q (q (q (q (w 0xa8c00841bb8376 0xa9e42d80108547 0x42164c85d0021 0x21e400842a5854a) (w 0xbce4348010859b 0x4207ac0f50021 0xa6400840ef81de 0xc2e2f080108533)) (q (w 0x42188c5e30021 0x9ec0084297852e 0xb0614382c084f7 0x4218ac3150021) (w 0x24c4008432b917a 0xd664ca8010866b 0x421bbc9e10021 0x24f4008438f938a))) (q (q (w 0xe864ec80108723 0x421e8ca330021 0x1fcc0084411940a 0x101e20380108837) (w 0x42216c6830021 0x118c00844339516 0x113e5318010889b 0x4222bc7890021)) (q (w 0x22bc00844638a12 0x87e10f801088cf 0x4223bcbe10021 0x65c008447b960e) (w 0xa1e14386ec832f 0x4213ec27d0021 0x1af4008427f84fe 0x124e3898010891f)))) (q (q (q (w 0x4224bc6f30021 0x2dc008449f92a2 0x3ee07d8010816f 0x421afc35f0021) (w 0x41c0084347868e 0x4607c8010820f 0x3e61c288cb0ffd 0x17b431883a310bd)) (q (w 0x3ac0198294870b 0x42c08287488067 0xbec1b087348747 0xd860728a0685f7) (w 0xc22250c7910d19 0x136c360430985ce 0x128c51a44a98a1e 0x147448944ab88b2))) (q (q (w 0x12fe3258b82896f 0x235c05684ad1151 0x135e0c08a6689a7 0x192c3a7851d040d) (w 0xe545bf886c840f 0x129428a89cd10ee 0x147c31c44e18c96 0x7ea271c5e50bfa)) (q (w 0x13be3c1881f145a 0x120c439815d0b01 0x20dc14f882a8a13 0xa7c2c0450b903a) (w 0x204a286c15d0fb6 0x14343c587df0e3e 0xdc41b450b8a16 0x142c284850d8fd2)))))))) (q (q (q (q (q (q (w 0x1ac28b8bf08a13 0x176c0308ba88a17 0x43c28b816f0a16 0x1ac41b88810bd2) (w 0x186284819908ca 0x12642ed81d11751 0x17a408784a5171a 0x18440287df0a2e)) (q (w 0x89c18e850908ca 0x174c15140618632 0x1b6c39c42a38b8a 0x199a17ac58d05ea) (w 0xfac2c54509914a 0x1466352868c8a17 0x142a292c07103c1 0x79c12b823d0356))) (q (q (w 0x5fc0a6836883cf 0x1032285c64d0672 0x105622084150a46 0xa042ff814d05c1) (w 0xccc3c3850b0966 0xb8c47782fa829b 0x1e1c4d18415077e 0x192170c3330c9a)) (q (w 0x98c41082e10262 0x168431d85eb169e 0xccc3268037029a 0x99c41588250bce) (w 0x19340a681f70b42 0x139407941318fba 0x117422d83b4829b 0x25d404d820284c7)))) (q (q (q (w 0x26e2cf852b083e 0x2f52133c4190045 0xbe2170c5390afe 0x219c1a942f985da) (w 0x129c0aa42fb8602 0x241412684d48667 0x3621dac7bb0f4e 0x60428e864b14ce)) (q (w 0x1b3206cc3450bce 0xc2457683cd098a 0x167439e87450d62 0x165432185eb0012) (w 0x152c4ed82d11562 0x22843d487b70f6a 0x1ec40bb87af08ca 0x18740e287a701b2))) (q (q (w 0x189402885e7068a 0x224c160808e8613 0x171c2ea85d71622 0x1cc39543bf89e2) (w 0x3dc090811b120a 0x22840bb80dd011e 0xc4513407388ca 0x1d443d980630846)) (q (w 0x44448283b50456 0xf7c3d487b705da 0x11944508537098a 0x25c40bb85390842) (w 0x1443d38163022a 0x13dc3da828b0c4a 0x3643d885290f5e 0x9f404681528063))))) (q (q (q (q (w 0x9439581cf05fe 0x127c22584871116 0xe2c2e480310622 0xd1430e876f0f6e) (w 0xb0c27883df0bce 0x5dc27b8537098a 0x1cc1df84651142 0x58c29487af12e2)) (q (w 0x1443d380d90f62 0x2c7a018c7b50c4a 0x253c10581f1000e 0x2b41f587a90f6e) (w 0x29ec2cb85ed0c26 0x1ce00388a080c7 0x1ec422184010af5 0x120c42f84f709fe))) (q (q (w 0xb206cc073011b 0xf7c3a8842702e6 0x105c39586a30a5a 0x60427389710792) (w 0x110c25380251666 0x48c47f40258f62 0x1c443338233004a 0x1ecc00483a90cf6)) (q (w 0x1edc31682c30af6 0x1cc2f684830f52 0xc6c18c8399072e 0x110c0c4402581b2) (w 0x29ec27b8181005b 0x234c3d880070f5a 0x2f342b640d980e6 0x16f4229806305de)))) (q (q (q (w 0x18b4012828b090e 0x1edc18e831b01b2 0x96039808d00e6 0x2d8a031c6570675) (w 0x6045af408d8c96 0x23a06cc4e70a36 0x1cac06e80c5060a 0x25c445c816b0f66)) (q (w 0x10f45cd84f70d8a 0x3643d487b70d46 0x1e9c14f87af00e6 0x1444016406380c6) (w 0x1ef2031c18100c6 0x36432d8063096e 0x940154063894e 0x1a7c00587a711fe))) (q (q (w 0x243446987a90f6e 0x18c3d884ff0432 0x238a015c0730bda 0x1edc0bb8025059e) (w 0x86448688d30f52 0x9603985ed09fe 0x94062c00b0f4d 0x1ec401588e108a6)) (q (w 0xc4184402580c6 0x1234015c0fd0f66 0x120c27e853907fe 0x1443d381770f7a) (w 0xc603187b1004a 0xaa06cc3090f65 0x134335402b8906 0xac2468027023e)))))) (q (q (q (q (q (w 0x14dc1f184c50796 0x1cc3d487b70586 0x1443d381770f7a 0xc403187b1004a) (w 0xed423184d48057 0x1bc3a8830d12e2 0x74c3d381770ede 0x45403187b100a2)) (q (w 0x26a07bc0250f7a 0x1074514853b0842 0x9e424d85d508fe 0x179c27b87a702ee) (w 0x7f400a831112e2 0x1443de876f04fa 0x18c3d8802b004a 0x184c26080fa802b))) (q (q (w 0xb8c24d85d50bd6 0x9f40fe8015054a 0xac27b80730ede 0x9ec18880250f7a) (w 0x26e0dd82a4802b 0x9ec1888015053a 0x5459980d8802b 0x1ea455588f9072a)) (q (w 0x37401384f708ca 0x5dc08f80f70236 0x14401587bd0f4e 0x18c3d88483004a) (w 0x94c3058990802b 0x8ac330866b006a 0xbb40e1890501be 0x1ea43db80150222)))) (q (q (q (w 0x46c015803100e6 0x5dc08f80f7004e 0x1ec401280510f4e 0x3f406c401580c6) (w 0x1ef401584f7002a 0x187200ac483004a 0x28ec217849908ea 0xc642f28529021e)) (q (w 0x1443d382c10222 0x116403187b10f7a 0x1462012c0150f5e 0x1334262820b0d26) (w 0x2bfc0bb87e706ba 0xae2f682ed11ae 0x312018c4fb0265 0x18c3d880250056))) (q (q (w 0x36a012c7b70f52 0x13c453f40518a42 0x1ebc278844e80c7 0x86c0834073802a) (w 0x1ebc3b7807300a2 0x113a039c025002a 0x543d7807309be 0x13cc3dd4025804a)) (q (w 0x226c3ec4073804a 0x1cc034804100a2 0x1eec2ef84a3146e 0x543d78459004a) (w 0x9602b8bcc802b 0x2d4a020c2e51549 0x188c18a40518a2e 0x18bc43d85bb05c6))))) (q (q (q (q (w 0x146328805080af 0xb8c18a80e901e1 0x1a3442b80a080e7 0x20c07a814e8143) (w 0x3a41dd82d6818b 0x29bc114857c81b3 0x3de3288b5281b7 0x81412c809f0ea1)) (q (w 0x35418140fb8ede 0x35621c858f116e 0x1eea083c59d1281 0x38433083fb04a6) (w 0x2bcc10087fb01d2 0x1edc3da854b05a2 0x5dc3d987a90ede 0x543d6800b0f4e))) (q (q (w 0xea40f78bfa8247 0x2d2c5768a1702a7 0x1404506853b0e9a 0x1ed20b1c1770a6e) (w 0x1be037811f1646 0x1edc50c8aa10cc2 0x5dc50687b30f52 0x543d6800b0f4e)) (q (w 0x16f42ad41bb8a02 0x6ec1c183e508da 0xc5418584330346 0x3a407081630f76) (w 0x80429b853b01ba 0x130409187bd15e6 0x5dc3d987a90f6e 0x543d6800b0f4e)))) (w 0x39f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150185501824502583400235148558340),(3,712789),(4,563017030409134125),(5,1581096),(6,1777731),(7,53332085735465),(8,66498779175495411220709428),(9,454899300049461268),(10,1744936),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(18,32039153918680209994088487),(19,2147663877),(21,38388006936217794929762357),(22,123709958037664),(23,140202833780944),(24,572025878663094304),(25,46733271146501),(26,4649056922773817245740),(27,1843393),(31,139649050722388),(32,35738087759892),(34,32040297616812779986280454),(39,140200686092337),(40,139103322210519),(41,96766822326372),(43,626471413061252976013914914901),(44,247613700556247612757293187076),(45,104465953792135),(47,9866190948),(48,572025328839942191),(49,7859236316688711581841),(50,1581108),(51,9335043405928150999180),(52,1139531666433941652),(53,138552828133500),(55,454885554744598535),(57,42040669004583546942032786834334425120),(64,25389877416324768745963524),(66,68010268689594547740885152),(70,140202833731774),(71,14295408692),(74,3689691127350883926025),(77,73751411773999945809436724),(78,13503588686185123004494),(79,999917326320287889),(80,20771337580030681127386425495774412844),(81,563000535318700052),(82,140204712845519),(84,454917442997755909),(85,69826370871355),(86,69827377856572),(87,1098997070630109317),(88,986405429000274068),(89,563003285440004149),(91,8302021238598835273780),(92,609133602755144512689226924182),(93,110016271425549869557055508),(96,122060220711059),(98,8117414157132810461236),(100,932341890627543180),(101,37936372719621),(104,141295700901952),(105,454914145603985449),(106,77380661434362020241186978),(107,14362116181),(108,563009882509713444),(109,572017632728195119),(118,2535541388632694783153534759567392),(119,10000425012),(120,17614096554156082120668584334258864148),(121,139103255052384),(122,10000310324),(123,1139534415682830551),(124,454910295165534213),(125,8191322678384342179880),(131,906270640860240384722165415982),(134,137454054760658),(136,563003284097843253),(138,16980287575),(139,56629077106735),(145,1148536108989775912),(146,9445872496305608556584),(147,1013430876867526816),(151,77077138554231571340345476),(152,140202094542912),(153,563003286044237856),(154,139102651064482),(156,68727664648261),(158,140754603131099),(159,207993875794613579707081441286),(160,68725651234869),(161,490947339595644932),(166,1139532216122646624),(168,30528476340580330452099078),(169,4504923411159820272065034710632141875795410988),(170,1013431976714764433),(172,9335151498367663227076),(174,16980385985),(176,534854476883351220476549963817),(177,2576175536713844387900335248130113),(181,123709353992340),(188,9408839394919600980130),(189,26391030702085),(194,123709823836305),(195,3910998008641085620268),(196,1013431976244936864),(198,490925348289355796),(199,572025875709927444),(200,1148541614803321039),(201,8456593494),(202,7181320242),(203,7084297404314439647284),(204,2072769),(205,959356339216719933),(208,140200619008163),(216,454917441991213061),(217,68176902283348),(218,936836693155217543),(219,722987208486467894123423760388),(220,14610298719827592028177),(221,314466089934858451940622352388),(222,8275485590898055752009130818682912),(223,9408852910117939150934),(224,9076811514592278274198),(225,562985691106353184),(228,292763115857453076),(229,1324083581899038726),(230,1324114368627269641),(231,121510464069672),(232,11678310534),(233,17114554581),(235,118761685926023),(242,137451705696443),(243,13429792686745225437225),(244,1098998720098902164),(245,1148539963723497524),(247,2150158271677774314969489882955825),(248,53330676514864),(249,436884902009708561),(250,1806001728584532012),(253,1148553159809441954),(255,1842020080779714564),(256,32040260898990309553471508),(257,102266259734690),(259,77077322990143263223316564),(260,29140346839060),(266,12396648917279309037584),(267,16980295780),(268,563017030140936269),(269,981902929958592674),(270,67798659881706363680014104443079622673),(271,140754468642868),(272,563003285439946793),(273,981902380739707084),(280,38388006936217796809031732),(284,7674638263316085088391),(285,990898032773185684),(286,68726724976693),(288,140202833494166),(289,69825297096763),(290,102266460979345),(291,4021768548371941965830),(292,56629546852399),(293,8302016734450324480084),(297,14610384306913283522592),(299,68723436593188),(303,1148522370530853014),(304,1153027618351874100),(305,117112150016204),(307,44131105681782117572444168),(311,454896551270432809),(315,118209849376915),(316,108312969494662),(317,1466420),(318,1148513574035144756),(319,846777895082942516),(322,123159530176599),(323,1008859098793811989),(324,454899299512557573),(325,56631157776391),(331,134702859493428),(332,101715899752500),(333,46733606740021),(334,12684992564),(335,15101255893),(336,1139534415548579985),(337,1112490274037334068),(338,9002857882567748780084),(339,101166680678452),(341,122106193731489567057715232),(343,9076798001593164652711),(345,104465954029718),(349,46732801212438),(351,21103644531931258745191346492688875524),(352,12886417461),(353,6308945939),(355,262474421489161485950485282832),(356,1107989974287040564),(357,4612140932571314167849),(358,846764700742025268),(359,572010484829118496),(360,463926291318824992),(361,1416267478904373329426240374156226679968112686),(362,1643850149081956356),(363,50583239565348),(364,1148538314254712982),(365,1144052860663316669),(366,1148553159339679906),(367,139652204838999),(368,8032143720095996112946961548836881),(377,1103494072113332276),(378,37480722140570333244506156),(380,563009331411722260),(381,15089828501749435277344),(382,7181492262),(383,103915527094324),(384,15089828501748629897236),(385,139100905914530),(387,12953559092),(389,16980549684),(391,65289853135170858488602665),(392,16443416628),(393,1139534415548506272),(394,16980090932),(395,140204712632482),(401,174830805057599),(402,4501460462632102674469),(404,139652339761278),(405,139100570157108),(406,32038895664264827327799312),(407,8302030241950000758918),(409,1013431976714739857),(410,864795043981426740),(411,65289853135170858824146985),(414,17114325164),(415,4612122914875947622441),(417,9408979019704269529184),(419,77077212084472447358869556),(425,1842008535035191302),(428,1112492472188051508),(431,954845043612090420),(432,29140413915141),(433,53332421566486),(434,4612172462716843630628),(435,15101255873),(437,8191291221915823628433),(438,876630),(439,80273342496835),(443,140200685781044),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124809201172684),(450,2576175536713659888931101622157374),(451,1459212463857246212),(452,1459221259950268420),(454,8043730788922128744582),(455,846777894210412596),(456,9002839868169843277876),(457,116561924366468),(461,1468220762757849094),(462,1468229558850871302),(464,1107986675148177460),(465,117657878691926),(466,117661570228358),(468,14905541226988472623148),(469,113811064619153),(471,62871005538427247334113413),(473,1008919579920130144),(475,7563957791725995540620),(478,68726255132717),(480,8265145765950108827744),(482,414377898989232148),(483,56631425687559),(484,8302021240249244057760),(485,15053020595190753755202),(487,923326993851793540),(488,1139529467276443700),(489,46733808074805),(490,932334193106534532),(491,563017027187785773),(492,986377388634980484),(493,123710024220758),(494,119860593524899),(496,1130524467044843668),(497,53332622811168),(502,139102718173317),(503,1148524020469547170),(504,572017632728301606),(505,454892702778335252),(506,73752592523266994969149581),(508,1153045214095073300),(509,1148557007630123060),(515,1148557008099885108),(516,38387453479846891496267846),(518,981902380337037398),(519,9408771827179080302737),(520,14429610036),(521,5192928282312582728862953171296348),(525,9002839868168165466164),(526,959382182504931380),(532,7674638256168252833927),(533,1013430876934627488),(534,140204712501300),(535,122060220809414),(537,1098981674178478132),(539,122060220670106),(550,7859141735599918301236),(551,120960709206068),(555,68010194880083210926194740),(560,140202162528418),(561,1148515222631358516),(563,140754468692020),(564,9408843900169905340502),(571,1112492474402644020),(572,990910679573102740),(573,139104999972916),(574,140204712829133),(576,9261364524272049627284),(583,1112492474402766900),(584,17614360282423148789742580150055354372),(585,1098979475088113716),(587,117110337724468),(590,123709488226454),(592,20771337619648389346498925411229351980),(596,140202833830033),(597,140202162692303),(598,68725852823612),(600,2515281263461055152098503842873376),(602,106113610686599),(605,1769950940997263366),(606,77380661366789332052598982),(607,1148541614534819985),(609,56630687965263),(617,2576175536713659911448000381599804),(619,140752589668557),(622,1436706559140151340),(624,9408852905715596845154),(625,1153061708313092311),(631,9076766474746169638996),(644,122407539562520505917521924),(646,138546787385408),(649,9335178535360335151292),(658,26391030824967),(662,112710680453255),(670,9445872500154771898583),(674,16980385894),(678,8301732974134400450693),(679,623989790105423748993664680060),(684,68175560081475),(687,105561505751093),(688,311992928832496105195600969769),(689,37480611406061045989883948),(695,463909248888594464),(700,562985690569449504),(702,67627347927078),(703,563003284902903825),(705,1153061707440652433),(717,17593729712135),(723,4095636594410358423596),(729,56631426015279),(741,3557064723),(748,38387896237737305700835372),(759,1013431976379072662),(772,463926293466570784),(780,15101239429),(781,1148522370932563991),(783,1153060608667254972),(795,391858250309730311),(800,1351821),(814,549493036112060435),(815,999893686149103761),(816,1787965337157812228),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,140204712845502),(823,19948751844240868136501252),(824,3252489),(825,3318025),(826,69827377356839),(828,139104127066244),(830,3350799),(832,436884902143926289),(834,1148557009576755388),(836,954843394345042007),(837,119989097627480888594022404),(838,262470492037476332793191841836),(839,140202833797283),(840,68726724984883),(841,572025876515348512),(843,95118494408840),(844,139103322169489),(847,69827377619015),(849,119860593524776),(850,572024229395554336),(852,29139809861637),(853,3285287),(855,1139490979067232343),(856,1769972931565568044),(857,1787960941393371154),(858,1783483730447679532),(859,120897083408414749952999442),(860,1819512527466643500),(861,1842030525603495980),(865,14905446628855839596585),(866,69827377741871),(872,14905446628856040955950),(874,16980295843),(877,3350845),(882,47831507435527),(883,17114456257),(884,55528558764037),(885,3252549),(887,3318085),(891,3252551),(892,3318087),(894,14942340130748496445506),(896,1013423728363749521),(897,563000534983155748),(898,1108003718182617254),(900,562979093835259945),(903,1010196854899879905402200621122),(906,3219821),(907,3318109),(908,17593662578695),(909,1004420927289540672),(912,95669055668379),(913,80273342496875),(914,9335043388883439091857),(916,12819202210),(918,80273342496868),(921,954843394345042004),(925,864771401797632064),(928,1134987379439861884),(931,1143994578694602878),(932,963850593599782998),(933,80273342496870),(934,68726255427661),(940,1008886589873487968),(946,8781663611061588770958),(947,7674633752568625463432),(950,140200685994045),(952,123155436830816),(954,1842018981268070406),(959,21103644601263457654040081686669410348),(960,292763115857379348),(966,69827377635407),(968,68726255394893),(971,140202833838225),(973,486444288650321940),(974,123314344747336099095494722),(976,463926291520200745),(988,1008859097652961321),(993,454900949786730537),(1000,17114833121),(1011,572024227247915055),(1015,2150098844208105591415721020260358),(1019,2048766033420227578026672261546020),(1021,463926293533294599),(1026,117661972824128),(1027,532369834048249402894339637383),(1037,14363033700),(1044,35736879546385),(1058,35738154770449),(1065,74356280539201229489848452),(1068,1139548160517644476),(1071,69827377741886),(1072,32947139744644019507281964),(1073,779213455983067284),(1074,26391030824977),(1075,47831507533831),(1080,51682885394454),(1081,139103254085719),(1089,60480052568134),(1090,8301823051074750234764),(1094,123709890871459),(1095,571992889958408224),(1096,140200081932438),(1098,968383332164452484),(1099,16980295782),(1100,9445881522748867313852),(1106,56627600588807),(1107,463926289976598566),(1109,1013431976446238880),(1110,262470492258846274375257702404),(1112,37480611406061045989883941),(1115,140754468577468),(1117,118761551667347),(1119,77380587498685011130130452),(1120,2150170653798176453410861072367660),(1121,1013428677844189334),(1122,69825498669118),(1127,50583239294995),(1129,572025879535558743),(1130,118761551667348),(1131,69827377725500),(1132,42207532655818064223487422742362464392),(1134,1153061708849963198),(1135,50583239565331),(1137,274854729019115366590001463342),(1138,90712930852902),(1141,2150190453584585897409895756611588),(1142,572024229798355023),(1144,9445881522749001294014),(1146,16980336855),(1148,5839044627),(1149,454892702644117542),(1151,572010485164728385),(1152,68725584339012),(1153,53329065574417),(1154,562985691106377760),(1155,10805075984),(1156,1108005919353659542),(1157,53329065590801),(1158,572025878663061551),(1159,69827377856604),(1160,67626139820052),(1161,1148541614937571541),(1167,314470321470415540720478142508),(1170,936844940499099784),(1172,123709823819969),(1173,563009333223923732),(1174,563009333827764284),(1175,10804690952),(1177,56631627382820),(1178,936843840987472014),(1180,382843355278901268),(1181,139099160354837),(1183,46732801359908),(1184,12027772588649064611918),(1186,2515288691101253948370709012561964),(1187,55616934111899904349904932),(1188,8302034753247485034659),(1193,9408965512754617868478),(1194,122606351818844),(1196,8191129076934129139854),(1197,140202162405542),(1198,2576175536713659888930002244747324),(1201,29139205685253),(1204,563000534983155732),(1205,35736879530001),(1208,1745043),(1214,563017030140862524),(1215,8214690355266556165292224770646037),(1216,1013431426489106595),(1218,113260906021007),(1221,66498890031566697129222185),(1222,21441953300487),(1225,9408708776786176376977),(1227,118210453455014),(1230,68725651152941),(1232,423386198426525717),(1233,1153027620231151761),(1238,3099395315890183536646),(1240,9445872500154570481824),(1243,1824004582758588422),(1249,441403896880578610),(1251,990895284665188500),(1255,9076626844463137890439),(1256,15101239489),(1262,999900284091367574),(1263,56631627399206),(1265,1071978770998018193),(1266,118210252128422),(1269,69827377872958),(1271,32040297760945562395926534),(1274,563017029335531597),(1275,91812442480676),(1280,563003285440184340),(1284,3173137230899041058820),(1285,454917444138770437),(1286,572010485097603104),(1288,1153061709319692478),(1289,9445881522747390746814),(1291,122408425186410819356295234),(1292,119688342092277903713206338),(1294,37480611392548597437677612),(1295,140204712845505),(1297,307042075775556673538286297134),(1298,13429788187545255379012),(1299,2150185501824687082370019671310342),(1300,121510330744965),(1302,1004420928631717972),(1309,140202162454706),(1310,936845490254913669),(1312,1148524020469465248),(1317,981897982155816976),(1324,16912310332),(1325,122105418783588687511167017),(1326,135252279582870),(1328,8389484636),(1330,8117526762517664243845),(1331,1153045214564819104),(1335,69827176046639),(1336,4564086902801515780616983267049605),(1338,1108004270019068111),(1340,77379960255384546129690686),(1341,69827377872990),(1348,936844940499099788),(1352,140200686092464),(1354,6493974569610130817159),(1355,307039658735623721469522329636),(1357,436884902143975441),(1358,32038895664264827462058000),(1360,32039854998555396720312336),(1362,32989308690452),(1363,3099395315889445421062),(1365,25389877416323669033009156),(1368,463924644199129120),(1369,69825297129531),(1371,1139534415213011140),(1372,17114833118),(1375,46731995906053),(1378,140199679279254),(1379,32038858743756181790359570),(1386,53330676531260),(1387,59380540940324),(1389,9445881507354093674656),(1391,1148538315999994054),(1392,20605184100368234123130393486312914948),(1397,1837514832556367876),(1398,68725651284027),(1399,1153061709319610530),(1401,55531511914501),(1402,9445701345220748083264),(1403,463926292795170823),(1404,572025877991931983),(1405,5172623582532897679568312717508646),(1406,59380540940356),(1407,563017030878896181),(1409,140204712845487),(1412,55531578957860),(1418,69825095983126),(1419,855785096015429767),(1420,7674566190327542120583),(1424,69826371084375),(1425,56631627014151),(1426,292756517176877061),(1431,7674638263316085088392),(1434,2576128491667288936085707345477676),(1440,46733271195701),(1444,563003285842878496),(1445,563000535318634528),(1448,5704802357),(1449,1153045214564942039),(1450,120960776315013),(1454,69825498636355),(1458,55529833930793),(1466,14227628085),(1467,10847149439983603220486),(1468,123153825849411),(1476,139102651064525),(1478,15101255815),(1480,1153045214564941984),(1485,1013431976446263501),(1488,563003285440045109),(1489,923334691372802184),(1492,968378385436033174),(1504,1153045214430666912),(1507,121504558719036),(1508,604179122219675351011686326332),(1511,1008926177124515936),(1512,262470492037476332790507159556),(1513,122060287959187),(1515,1648378493358686257),(1522,46732801130504),(1533,53330676531248),(1535,55531914371117),(1537,15089914069593136472110),(1538,122060287959238),(1543,140754603163873),(1544,88515048620080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2744255 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f43a884250375 0xc2c2198641029e 0x37407480e1062a 0x80429b853b0f76) (w 0x1ea43db816315e6 0x2c3d381770f66 0x38600a87ad039e 0x8341098ad70f69)) (q (w 0x7bc36d81f105ee 0x1ecc3d487b70f3a 0x543d684c90996 0x1a8c2c7805682c7) (w 0x543d683fd0806 0x5dc506830b02c6 0x14c455984cb0f76 0x15e3d380150f5a))) (q (q (w 0xea20a9c6fd02a5 0x108c31a80790ce6 0x3e402481530806 0x3a415d81210026) (w 0x1edc2988ab300ae 0x5dc50687b30f52 0x543d684c90f4e 0xea454d8c0280af)) (q (w 0x3e4078804900f2 0x3a415d81210026 0x2f5a03cc177141a 0x7b405581cb13be) (w 0xea45fd835705ee 0x1ab40bb87b30f6e 0x29a055c7430db2 0x3ec3a881f10422)))) (q (q (q (w 0x8140f180910cbe 0x3f4024839b0156 0x13dc3b7811b0242 0x19c403c867d0dee) (w 0x140450b879d1432 0x1eec47a80570a72 0x5dc24181cf0996 0x2c3d380e10992)) (q (w 0x1ea400a87ad0f66 0x1bc3a840918f6e 0x10cc320814f02fa 0x24406e80e715c2) (w 0x1cc33880790616 0x140450b8a190f3a 0x1eec47a80570a72 0x283407084cb0992))) (q (q (w 0x5dc3d987a90f6e 0x543d6800b0f4e 0xc0c092400b839e 0x23d458180a50c8a) (w 0x1ef409184cb0f76 0x543d6876f0016 0x14627680508017 0x49c26d80851809)) (q (w 0x12943b785170302 0x2e00587b10886 0x1be10d859f0979 0x187a039c0eb01f1) (w 0x1eb203cc651062a 0x2c3d78015000e 0x1c08a881e8017 0x2baa00ac367105a))))) (q (q (q (q (w 0x1aa415f40858cd6 0x165c28284088123 0x130420940a78f1a 0x386265892a8157) (w 0x482073c45f0219 0x229404840f180ea 0x254c234864281f3 0x48e098882c81f7)) (q (w 0x24942318b2f04f9 0x49e0d58364824b 0x158c14985bf17fd 0x149c1e041539162) (w 0x6ee20585a682c7 0x72e0bb8c0f1041 0x73e25c83f70819 0x5bc0fb809303a1))) (q (q (w 0x5be1a28529013e 0x4404b8237076d 0x1f405a401189e2 0x9020f1c0970106) (w 0x4440941ed84f6 0x2f3c4108089000e 0x2b1416c840f02de 0x7b43c5875f068a)) (q (w 0x5dc0b9817104f6 0x5be23181e28023 0x5bc13e82ff0135 0x9ec00388130622) (w 0x20843b880f50f16 0x81a04dc75f021e 0x1e5c22484e7000e 0xd140118749011a)))) (q (q (q (w 0x135c46e801882df 0x5bc28e864b011a 0xd14087810b020a 0x5dc008809b0bce) (w 0x1d6a008c17102e6 0x2c5a04dc75d000e 0xa8c1a082790216 0x125c226897108fe)) (q (w 0x171413d84e7011e 0xe43b3416f8ba2 0x1ccc3ad824b0106 0x42c0b8800702e6) (w 0x29c404d41e3820a 0x1d240b980390076 0x5c4085810503c6 0x217c1a781da8073))) (q (q (w 0xacc00584f7038a 0xe201dc17113ba 0x68c394803b178e 0x124c03582e305fe) (w 0xcac24782a30722 0x173c08685c504f6 0x440b783290ba2 0x1c1af40398bd2)) (q (w 0x1d2201dc10b0746 0x7b61af81e3800e 0x7409b843f1631 0xac402e870102ce) (w 0x24c2e885cf021a 0x21c22281b483df 0x26c0f782b30e52 0xec0f6801b02e6)))))) (q (q (q (q (q (w 0x5bc01c80f501de 0x2c6201cc1710bd2 0xb34399810b139e 0x9ec153829d010e) (w 0xe3c2a6814482df 0x2a2417f41458106 0x1ccc0418145828a 0xb24085810506be)) (q (w 0x4163c1816f0e52 0x20c39481450591 0x5163c380f5054e 0x9fc3a4805d1631) (w 0xe8439482ff010e 0x5141d182c90572 0x9ec08280070f0e 0xe40b8809b0892))) (q (q (w 0x23c22b405d82e6 0x17613d805d09ce 0x1ca415388530bdd 0x145c2088a5d0592) (w 0x9ec01c805d021e 0x1760bb875e8073 0x5dc3ac826b100d 0xb2439482a7010e)) (q (w 0x17a4087841114ba 0x5cc02e817104f6 0x113414241058072 0x5163c5827b0742) (w 0x25c11b841b0169 0x1c4098311089a 0xa9c0418729056a 0x9ec0a2877101ea)))) (q (q (q (w 0x2f2440940b58f16 0xa8c00382e30086 0x17143b880f506b2 0x8dc46c40438ba2) (w 0x1ca417f841b0566 0x9ec07a82a708ee 0x16c46c40f58b8a 0x25c413283410eb2)) (q (w 0x9ec0038813089a 0x3cc41b804301ea 0x1e2c4108839016a 0x5cc02e810502ee) (w 0xe60b880110072 0x10e04b80831109 0x16e2c3813915f9 0x217c2cc859705a5))) (q (q (w 0x1982041c5ed0c62 0x2cd435a86e90586 0x20c18e834f0636 0x17b457b800900b6) (w 0xdec28b842e8107 0x641118021003a 0x17542fc858f043e 0x11ec03c86510626)) (q (w 0x1e1a03cc4ed02e2 0x6c35780230d32 0x5cc03c801f002e 0x24241c6849880f3) (w 0x2e3424e84a51156 0xdec21740b58a2e 0x43c20880b481eb 0x52205ac1710bd2))))) (q (q (q (q (w 0x59a077c12901de 0x23c0f6803b0126 0xee07780c50292 0x23c0f681370851) (w 0x42c380801c820b 0x1ccc188847e826f 0x1d241bc837d000e 0x4140a78089026e)) (q (w 0xec096812b048a 0xee07780c50892 0x9ac0a781050295 0x3bc01d8729010e) (w 0x177201dc449018a 0x59c010837d055a 0x22400e837f05b6 0x10c28d85110276))) (q (q (w 0x1ca41b58097110a 0x9ec14b829d05fe 0xaa40b440438892 0xebc1bd40ef82da) (w 0x1ca4094812b026e 0x2643b2893501de 0x217c2ca84f70446 0x17b4309834d13d6)) (q (w 0x13ac273806b0652 0x10c01d84c109b6 0x5c401c80790892 0xb201dc011016a) (w 0x2dc52540438a36 0x8c0a3808b007a 0x23c273810b02b6 0x17441fa403d92e2)))) (q (q (q (w 0x57c52582bd028e 0xf4016851102ca 0xc44273827b130a 0xd0417f403d811e) (w 0x292a03cc14902ce 0x5c403c812d02d6 0x1e60b9808f09ce 0x1e408586190045)) (q (w 0x26c4b88043007a 0x2d40b981710076 0x62428883dc8077 0x1c3c1808f02d6) (w 0xf428d8332807b 0x1c224878309ce 0x5c00d87870046 0x5c405a803b003e))) (q (q (w 0x1ec54a403b82e6 0x3142fd8759048a 0x13d42c780890c42 0xf618a830b0f16) (w 0x58c5e783ab013d 0x10443c588f5007a 0x2842cb8830807b 0x217c3a6831d069a)) (q (w 0x20dc2f6800914f6 0x5c40038821007a 0x20cc3fa817300ba 0xec00888391566) (w 0x113c410403d82ee 0x13441e185a70106 0x235c05684c107d6 0xea418e834d0e2e))))))) (q (q (q (q (q (q (w 0x17b40048a7b10be 0x2acc41987f50016 0xf440980111072 0x3ca021c1770076) (w 0x204c0218837026a 0x5dc01d878b007a 0xf60bb803b105e 0xa645e784f50e49)) (q (w 0x21c13582250192 0x23d404f81f70b22 0x10e3c5831501e6 0xa6443184410765) (w 0xd342c2822514f2 0xa742f688d7121e 0x5c413580870192 0x74220893480f3))) (q (q (w 0x52c3ac812d0126 0x32403c84c1018a 0x27c14e808704d6 0xd2432c878b0822) (w 0xf427b8043106e 0x20e40b8817300ba 0x5dc01c803b0022 0x3bc492872080f3)) (q (w 0x10d404c806d126a 0x2c40d18bcf03c2 0xb8c1a8843300c6 0x204c2698311011e) (w 0x1e441080070a0a 0xf427b8043106e 0x5cc02e800b02e2 0x20e4419878b0fea)))) (q (q (q (w 0x5dc01c803b0022 0x226447881ce8073 0xcf43428645080e 0x10b436a830b0bce) (w 0xf60e28ba88077 0x1ccc49d892f1361 0x10e3288b89079e 0x1d1a02ec7a1001d)) (q (w 0x1a3c1e589df0d3e 0x46c08f877503aa 0x1fec3a6836f0e46 0xa7c399874b0a96) (w 0xc641c2874680c7 0x18c07e8ba909c2 0x24cc3d0874d0072 0x67c1b787230a96))) (q (q (w 0x2c480852f033a 0xde424187770e96 0x1cb41c0829f0e66 0x282c03882d480c7) (w 0xf7c0218451144a 0x1cb41c984710a96 0x2c031879f1276 0x1d2c252838106de)) (q (w 0x10e1bc829f0e66 0x2c02187a100c9 0x10e396874b0702 0xf72031c1a10119) (w 0x60425383c90856 0x66c22188d70982 0xe2c1bc80370eee 0xde4031898080f3))))) (q (q (q (q (w 0x143c1ee4083806e 0xde404189130322 0x1e7a041c4a70716 0x20c3a38079022a) (w 0x1a241bc80430e92 0x2a021c0430e92 0x1cb41c0874b00ba 0x1a2403cc0430eb2)) (q (w 0x22e25681328107 0xa92050c7a10f25 0x284179808f060e 0xde40cf82790702) (w 0x286041838b0e5a 0xc635280310efd 0x278a058c5ed09fe 0xf741d3852b0b3e))) (q (q (w 0x8c05887a303a6 0xd5c105822b0b0e 0x66c0f8892d03e6 0xdbc39181150e82) (w 0xe2c03c872d0702 0x10c3ac81770106 0x10e1bc80a10eee 0x6740cf80fd04bd)) (q (w 0x10e021800a80f3 0x3c16085e90e09 0x67c2418ab70eb2 0x1b54021800b033a) (w 0xf7427481848107 0x194425283f90a7a 0x2863bb896b0046 0x1e6c3c083e91289)))) (q (q (q (w 0x3c02e82010c12 0x1d2c050875902ee 0x1ccc003893b0e92 0xdbc391800b0106) (w 0x6643bb87410e5a 0x4543a0405d8e82 0x1d2425181588107 0x1d0402185df0106)) (q (w 0x2a041c05d06fa 0x1cb416b80a18356 0x1304058c0830e66 0x14e41f98056816b) (w 0x2e450484f704ea 0x48410080fd0092 0x1cec0bb811b00e6 0xdf41b787230332))) (q (q (w 0x1ccc074872d000e 0x20c11180b50bd2 0xf541e7874107b2 0x22fc005405780ba) (w 0x15c3ac8651016f 0x20c39980e90e5a 0x2da02bc0b50e82 0x1d1c32280b10982)) (q (w 0x1d0439680e900ae 0x156202bc0830e66 0x1c0d940b1800e 0x17600f805c816b) (w 0x4f205bc515037d 0x145c0b140b98bce 0x3262e982ae818b 0x14b2077c1830969)))))) (q (q (q (q (q (w 0x192c56d410582fa 0x4a6446832e8217 0x14a095c57510c1 0x15dc471405380be) (w 0x4de1b888ac8267 0x36a09dc01f068d 0x84c17a40db845a 0x5162f687e6827b)) (q (w 0x1fea053c397014d 0x58418741478a96 0xf6407a82228293 0xdf41e7808307aa) (w 0x3c00540f580ba 0x1c07a80c50297 0xf541ec82230e66 0x15c02e83cf0106))) (q (q (w 0x1d2c16884a080af 0x14ec27e84f90e5a 0x5dc5768b4b0a6e 0xdf420e872306de) (w 0x20e3ac804300ae 0x15c0d580d915ad 0x3643cd40c58e5a 0x3143a540d98356)) (q (w 0x1c3410a40c58016 0xe1c4d686eb00ee 0x18343a587a1114a 0xc3c0a481ab0b0e) (w 0x1ccc35484a30e5a 0x3d60058057018a 0xa542df860d0aad 0xef4196414f8526)))) (q (q (q (w 0x7420acc1e103ba 0x9c42238997124a 0x564036811907e6 0x15c39181ab04ae) (w 0x3d40ba802302e2 0x3d6005873b0e5a 0x3b406f84cd17a1 0x51c55881b1144e)) (q (w 0x8ac045874b0a96 0xbb4396835d15aa 0x1c8c1b780f502ee 0xa7c3ac40f580ae) (w 0x3d6062873301ea 0x4ac513828b0bb1 0x1d1c0a28af9166a 0x9cc0c08bc10c96))) (q (q (w 0x83c30383eb0b82 0x28c17c8291052a 0xbb4273847901ba 0x1c8c1b789d10e76) (w 0x3d43a480570086 0x1dc1334119894e 0xb8c4d1800b0046 0x56e02b833112d2)) (q (w 0x93400588650045 0xb8c14683691346 0x1d640ad833102fe 0xb2c005415b8232) (w 0x56e02b815b0e5a 0x15a050c0a10e59 0x170431b414f829e 0x2a9a0afc28f02a2))))) (q (q (q (q (w 0x2a442ae824d0a4a 0x2c0af82e30c1a 0x284396814f01be 0x1194326815b099a) (w 0x1d6407a874900ae 0x21c41eb414f8232 0x1b7c25d86b10202 0x217c48685ed063e)) (q (w 0x63c0c3415b89fe 0x243412b815b02c3 0x53c3a384ff10be 0x1d2408c87590e76) (w 0xdbc391805701ea 0x219c04840a18142 0x1b0c0f382528123 0x1fbc06f86670cc2))) (q (q (w 0xbec43386a90e72 0x133410e414f85da 0x19ac35f825304ba 0x39406f84bb0cc2) (w 0x5dc176808b144e 0x1d2a0adc1110456 0x53c396815b028e 0x241408881c30456)) (q (w 0x1c8c1b780a102ee 0x1d2408c875900ae 0x31439940a181ea 0x145c4a440a18142) (w 0x70424e837b0252 0x3f446185e9094a 0x55207ac4a5023e 0x1dc0118517111a)))) (q (q (q (w 0xee41bd839f0016 0x1b40218443094a 0x28401c402381ea 0x8e1b3873b0046) (w 0x28407ac4830295 0x78c08cc0230eb2 0x133409b89328253 0x9c1ae80ed03b2)) (q (w 0x1e40cd8363023e 0x1d6404186090342 0x1ccc050872306de 0x4643a480570252) (w 0xe9203cc73b0016 0x18e08c837b00c6 0x18c1dc858300fd 0x1e425384430c96))) (q (q (w 0x1943a5873b0072 0x1ccc05080430e8e 0x1ada021c72d0252 0x1bf459a84530586) (w 0x17b42a580a700b6 0x243a581f50d72 0x1cec01c888f0d26 0x284391836f00ca)) (q (w 0x17b400581190e92 0x10e396804300ae 0xa4a02bc05f0ec1 0xa6072811d0052) (w 0xe2202cc5c100b1 0x25c4021405f87ce 0x2c8c0258be480c7 0x1e618882a48097)))))))) (q (q (q (q (q (q (q (w 0x1fe4db88cf0ccd 0x2042041c64515dd 0x1ba404240ed8a2e 0x13402a811c810b) (w 0x1565148b54809b 0x15456f84df025d 0x8fc0e841198956 0xa0c0848277056e)) (q (w 0x69412a89468213 0xba4552411f840a 0x122c2028488825f 0x29ec2d988c0826f) (w 0x152c48f86311106 0x13fc145414b8bda 0x17943c582dc82ab 0x138c1a18a1282b7))) (q (q (w 0x2f3a0b1c0f30a3e 0x2943c581630106 0x1720b1c83701e6 0x1ac23080170036) (w 0x84011405d88ca 0x13a426c8019003a 0x59e0ae87da82cb 0x64010801d0141)) (q (w 0x1454046863d0bfa 0x6402140a18bca 0x270a00cc021003a 0x19140b1401d895e) (w 0x15144244021906e 0x5a626e832082c7 0x192c04688dd0031 0x5be04c801882db)))) (q (q (q (w 0x39a0c4c59f0825 0x2ac08540e78bfa 0x39c00c84310b3e 0x1454325818109ae) (w 0x6c01140ab8bca 0x13ba011c01f002e 0x35400c40e78c4a 0x17dc32280a511ea)) (q (w 0x34457a40a58bca 0x4ac17c40d58c4a 0x1d14083410b825e 0x2ac43688c030df2) (w 0x1aa083c54b05a2 0x45c01a41918fa2 0x61208bc12f0522 0x1bc00c41858982))) (q (q (w 0x129401184eb09b6 0x8e28a864b16a6 0x7c00b801b0251 0xa4430d811a80df) (w 0x67629180188337 0x382037c06f0f05 0x296c1ab419f81d2 0xeb45e941a186b6)) (q (w 0x1f403d80c50182 0xba42f8897c8183 0xfcc2648388818b 0x237c13a81a388e2) (w 0x38e00180e308a2 0x6a407580cb1271 0x3ae1c484708197 0x23ec06b866d1081))))) (q (q (q (q (w 0x5dc3c08035045e 0x1894010829b01d2 0x2c003836d0632 0x20841fd883681af) (w 0x2c03780d7001e 0x35409840d7800e 0x1743f440d5800e 0x2bd450f805c8363)) (q (w 0x1c06b813101a2 0x35e5d0805d8c4a 0xb04143811f022d 0xd2403786251062) (w 0x174005883305da 0x208208bc0d7021e 0x35e06b8117000e 0x2c08bc007067d))) (q (q (w 0x5f411c411f80ba 0x1d7c0e88447048a 0x7e40e281df00ee 0xd44ad822704fa) (w 0xbbc17380071042 0x20cc13d803906ba 0x1bc31280d7023e 0x5a206bc05d0016)) (q (w 0x1c0c2db81a50b66 0xa34500411f8c26 0x23ac2d981db0b7a 0x31408f82f102d2) (w 0x47e26588df0196 0x19340f5895504c1 0x8bc0e6416980de 0x6ce0d588fb03c2)))) (q (q (q (w 0x67c07482f10175 0x2d4408f81b30166 0x1c54241836d0996 0xc8c37086ab0dbe) (w 0x174005862501ae 0x1c098405d81ea 0x208202ec0d700ba 0x47e3ef800702b6)) (q (w 0x212202ec0d700ba 0x2ec07040d78cda 0x135c00c40bb8996 0x179428a863d0bfa) (w 0x5b2046c08d0c96 0xc6428e80e189ae 0x1762f3805d0c96 0x820b6c0370fd1))) (q (q (w 0xbb401c419f97f6 0xd6c1aa819f0367 0x28440d8419f80ba 0x15b2068c62501a2) (w 0x16e42de8139012a 0x2bec146846f08e6 0x23ac47d81db03be 0x132c46f80cb018a)) (q (w 0xdb42f2800b01ea 0x1f7c3f187d7000e 0x184a062c19f01a2 0x18f42f584cb0eda) (w 0x56c0bc82690c9a 0x3442f2806f018a 0x1f7a062c529033e 0xcc406a40cb82b6)))))) (q (q (q (q (q (w 0xd6c0d9835481ab 0x3161a280c48273 0x3140988bfb1041 0x342062c00700ba) (w 0x1c09880d181aa 0x132c178870281ab 0x56e00581a501aa 0x7140ed820d15f5)) (q (w 0x43c38d87e3032e 0x1794005862502d2 0x47c06a815b0996 0x3140cf80070262) (w 0x304453340c5868a 0xd1428a864b0142 0xd6a050c0c500ba 0x28602e80a10072))) (q (q (w 0x1ac2fb81cb06b5 0x192c003805d0142 0x17602e8139018a 0x174003808d0261) (w 0x4a202ec345018a 0x27c49a8a3d0126 0x14a4223841102fa 0x2363af824d00de)) (q (w 0x199439880e90175 0x132c0a0805d133a 0xa3404a81dc8127 0x16f450089f508da) (w 0x237c2b4857d0492 0x25611682290996 0x2543b189930fc5 0x24c12880b305c6)))) (q (q (q (w 0x1c1b6805d049a 0x2102049c3450016 0xe0c54b4095814a 0x9bc3e185bf04e6) (w 0x229406b40a18356 0x1cc5a880e30cce 0x300c37886d10356 0x174005824f0142)) (q (w 0x2541a2800706da 0x2c010800f00de 0x11ac14a4021800e 0xbb43dc81ab0596) (w 0x96c0464073905e 0x45c039805d0016 0x24a010c00b0042 0x3c265800b01a6))) (q (q (w 0x34406580070016 0xd4408340218042 0x206c01d824f0142 0x1bc312806b062e) (w 0x2c003813100ba 0x4c44128821067e 0x2c003836d0042 0x644011c0230043)) (q (w 0x934055403b8042 0x62039c03b00ba 0x2e4453384c10312 0x112401d864b049a) (w 0x8c04d84a90316 0x8402e800b04b6 0x8e2f380210a3a 0x8c00380730261))))) (q (q (q (q (w 0x28f444a40218042 0x22440be82830192 0x1d6c223810f1476 0xb0448281f3049a) (w 0x20741a4806f05da 0x840bb800b1572 0x28b4010881301ea 0x53a011c0210c4a)) (q (w 0x5dc0f88579049e 0x1fb440c82ed0077 0x204c55c881d1022 0x176010800b0046) (w 0x10a039c2d11029 0x49451e808d80f6 0x9340be84470276 0x7cc1ae875b0127))) (q (q (w 0x15e4039803505ce 0x1bc312805d0022 0x2ae440e88171032 0x1ce010800b1026) (w 0x174008809306b5 0x1bc03986810eb6 0x176010800b1026 0x1bc47880830339)) (q (w 0x8440e86450bce 0x22c1634073868a 0xf7c0bb82ed0a72 0x7cc291852b0032) (w 0x205c3f6881905da 0x204402e807309ee 0x8c010800b1026 0x19ac5928aa08107)))) (q (q (q (w 0xf2c43382c30602 0x14e41f184c50986 0x1cc04180110a6e 0x1fb440c805d09ee) (w 0x8440888171026 0x57a008c00b0046 0xd1407040238356 0x147400885e70c96)) (q (w 0x39c3ed40118022 0x1762f380210022 0x8c04282e3009d 0xb0c14588150f42) (w 0x1fb403781fb09ee 0x2c00887db102e 0x13e1ef80211022 0x7ac130815706ed))) (q (q (w 0x1b9c05c8019009e 0x193403785e700ba 0x4601080110fb6 0x10a010c0370fb5) (w 0x5e00f80170036 0x46444a88bb0435 0x5c25584a300aa 0x11642f284a3092a)) (q (w 0x2f200dc5290022 0x7e0be8ba302de 0x2d02027c4350031 0x149c4ac405d8486) (w 0x43c21a8099126a 0x1d1a037c01702fa 0x4aa039c5e90212 0x582041c70904de))))))) (q (q (q (q (q (q (w 0x137c00c408b825e 0xbc435a409389e2 0xe04033409585d2 0x29d402a804280cf) (w 0x11642f4897103ae 0xd840a140558946 0x11bc239860f0b82 0x266074891101d2)) (q (w 0x129424e81c10031 0x28600b82028137 0x118a052c01705fd 0x5c39440ab802e) (w 0x2e600b83168167 0x91204fc017013d 0x5c09a40bb802e 0x32600b823a818b))) (q (q (w 0x492065c01707dd 0x36c0ef4017802e 0xfa434640d1838e 0x217c362818681a7) (w 0x171c24040d58a06 0xbe221802e81af 0x42a070c1750e31 0x186403140e38356)) (q (w 0x1b9c04980c880c7 0x23405e40c99482 0x3e2046c17d147a 0x5143f740bd8b96) (w 0x3d614080ba81cf 0x1f7207cc8971091 0x59c40e410782ba 0x159c0128568822f)))) (q (q (q (w 0x41e083882a804b 0x27aa08cc6910521 0x47e0c3885f0376 0x79c1f5897f0e6d) (w 0x6c4124125847a 0x6c41541299096 0x58c418412b90aa 0xbc42c480ac8263)) (q (w 0x1cfc50c809c826b 0x63c097811e813b 0x15dc46988328273 0x1fac00d87dc8277) (w 0x208400d88388283 0x53e18980188287 0x55e3f8801b1019 0x2e4279851301f5))) (q (q (w 0x17dc23e85e7068a 0x21cc41b40b9905a 0xbc40c6811881f7 0x56e10485628233) (w 0x17b4537867511f5 0x57e2cd811a82bb 0x204a083c1071041 0x13cc0344161822e)) (q (w 0x6c00a883880d3 0x208a00ac12b020e 0x1f8a0b1c8430036 0x1f6a0b3c8490332) (w 0x1a440b41698332 0x2792034c0dd01d2 0x33c0d140b38166 0x124081807f04ea))))) (q (q (q (q (w 0x48440b86690dde 0x31415586a90236 0x1a40b3813102ee 0x120c1b6800b0ffa) (w 0x13e21d804e8093 0x12624180490251 0x2122034c1990fc1 0x242024c0f90092)) (q (w 0x24627f81770586 0x7a07cc1990281 0x9cc54e412991ea 0x2ffc48183f301b6) (w 0xfa40a88aa7010a 0x152c45285cb15ae 0x1a45b281ab0f42 0x124005836d08ca))) (q (q (w 0x36e08a80f9022a 0xa541c182730279 0x6ac3d083f30f36 0x36c0b480e900d2) (w 0xdb206dc0490016 0x177c05c40b5816a 0x4419440b9822a 0x14a05cc0b901f3)) (q (w 0xadc14087610176 0x3f40ec835b0632 0x5dc4b5811b0242 0x205205dc5e90356) (w 0x6ac06280bb01d2 0x5dc1a482c1017a 0x2c06d8049016a 0x2ec0628b748177)))) (q (q (q (w 0x2f40d582168177 0x1fc2062c0b502ee 0x12405d80c50162 0x1ca05dc00b01b6) (w 0x116425180af03ae 0xfcc0b140738bbe 0xaec0af8a0904ea 0x6c039881f01d2)) (q (w 0x2e40bb86a90906 0x1cc058815680e7 0xd2400582c10176 0x12c4ef407381b6) (w 0x45a025c0e9009a 0x3cc0838007022a 0xa7c0cc87de8173 0x784139815a8177))) (q (q (w 0x6a41b0803301a2 0x17a019c0e900ea 0x1ae41e283d30dde 0x24fa02fc0e90ac6) (w 0x16607488a500b2 0x16640e3806107e1 0xa54139815280c3 0x2d403481ab07e6)) (q (w 0x2e405d816101d2 0x502034c00b00c2 0x2e42418069002a 0x2ddc2cb839a802b) (w 0xa42df8025804a 0x19a400180010206 0x1ac435386b90df2 0x15b2000c36d0082)))))) (q (q (q (q (q (w 0xe02683c7131a 0x6dc2df82750cce 0x1ae4332869b0002 0x472000c04106da) (w 0x6bc0018a090cde 0xa4414a85bf04ea 0x43c082eb02e6 0x1ae437c80248003)) (q (w 0x1c9a001c6b10d4e 0x10144a085070dee 0x18d42db85f30ace 0x962cc831d0c62) (w 0x152c02580130005 0x3a4012829b0002 0x1fc414f87ec8003 0xe0588b510fea))) (q (q (w 0x75c05781090085 0x128c2ef84590bd2 0x62009c0511026 0x19c3dc402580de) (w 0x23d401284f50112 0xf6c07b40258ebe 0x120c32883f902ca 0x4c074896b004a)) (q (w 0x172c3334025802a 0x6ac2a58a0b0096 0x72435c80250053 0xc00980e90536) (w 0x4e00a80b500c2 0x288c0424025842e 0x172c56b83e902a2 0x940d587a1114a)))) (q (q (q (w 0x960308003002a 0x72435c8029042d 0x4c01280e90536 0x2c1608061016a) (w 0x1cc00180150692 0xa7c40f40038092 0x2da009c01b1072 0x191c221853f08fa)) (q (w 0x4540a684a7105a 0x4e00980f901e6 0x13b43b584a50541 0x44194896b1072) (w 0x4c23280e90016 0x12403980150006 0xc02a881c8007 0x5651e80428027))) (q (q (w 0x1da413680ef088e 0x2443f4817f1206 0x2b5a00dc809109a 0x21040d587a1048e) (w 0xb0c00589710036 0x4c41584ff02aa 0x4e0248003103a 0x30421b812d003d)) (q (w 0x9b4232806b09ee 0x15f4317401b888e 0x17a012c599038e 0x12014c059034a) (w 0x94014804b02a6 0x1fa4019801b00ba 0x240c3b48809109a 0x33c075400581d2))))) (q (q (q (q (w 0x1fc33381ab0992 0xaac05e815f0dde 0x140bb82bb157e 0x12400980e90016) (w 0x16001884d1012 0xf7c05e83510109 0x6ac3d0898b0586 0xb442084f70a9e)) (q (w 0x139c0318181008e 0x129c415800b0a1a 0x2024024881d053e 0xc0028837109a) (w 0x11941b3806a8027 0x202400088370fd2 0x26a000c007109a 0x6e28b810f1736))) (q (q (w 0x5b44b58769088a 0x1ac25280010bd2 0x20dc009846501d2 0x60018049000a) (w 0x52002c02f106d 0x4e0c1826d01de 0x1da40e98971009e 0x563f480111206)) (q (w 0x6417183df0045 0x1c37380c91082 0x3740bf801103a6 0x2c42a87e9002a) (w 0x5600180010256 0x6453281050085 0xb8c0be840f0126 0x46c0cd876901fa)))) (q (q (q (w 0x444b881d31206 0x9cc1378840804b 0xa642686d1064e 0x93c0f8828d03b5) (w 0x1b7c0d08029038e 0x9406f84bb0cce 0x5dc16088670d52 0x20241a280150692)) (q (w 0x1240058855109a 0x1400180010256 0xc00088550022 0x1a7c4d082ce8003) (w 0x4440f400389fe 0x4e2238012800b 0x563f080570ec2 0xac5ba80550fe1))) (q (q (w 0x235a012c3490abe 0x19841e58095098a 0x86404580e506a6 0x13fc01582c310be) (w 0x2d74476813b121a 0xa629785ed02aa 0x14e2016c4cd0e1d 0x382019c4fd0986)) (q (w 0x106072835303fe 0x15fc020802d0379 0x11e4e887dc8083 0x62024c0370fb9) (w 0x10ac06b8263021a 0x60427384a702d6 0xdc01787ea8097 0xe72026c0070042))))))))) (q (q (q (q (q (q (q (w 0x114c58a84870202 0x12a027c3c30a06 0x15e002805181ba 0x60408788ab0135) (w 0x204407684a50bd2 0x208402a881280b3 0xa7c19b882280bb 0x40058047094e)) (q (w 0x5140714047853e 0x28c2678119052a 0x16602c82ed01d2 0x6e25285e90035) (w 0x164024805f8886 0x11e000800b008e 0x9601280551041 0x240c4b880130eb9))) (q (q (w 0x9402a88210fba 0x1ae4284811e8093 0x6ac0ae813504ae 0x1541b687f11046) (w 0x12406f80e5004a 0x20bc07480d8804b 0x34a024c0251026 0x23b43d08ad7118a)) (q (w 0x4d412b811f030e 0x1662f681ab02ba 0x3a426581190131 0x2dd40158059102a) (w 0x2c012804906da 0x52a012c0470002 0x95c08f80d50b0e 0xcdc0ae81350292)))) (q (q (q (w 0xbb4073402b8356 0x12601b87e0808f 0xfac02881190215 0xbb446b8aff028a) (w 0x129c2f6802b0092 0xac5b287f88057 0x298426089288057 0x11a015c02b0abe)) (q (w 0x2572023c6e50232 0x44c2e08b1515f2 0x494024c2ab0106 0x5141f5804712fe) (w 0x8417688d715fe 0x20645ba852f0bda 0x122010c02b000e 0x51409283eb12fe))) (q (q (w 0x17b417688d715fe 0x2c01080248057 0x52c08f40218002 0x4640ae879b0b0e) (w 0xa409c4049825e 0x354024882f121a 0x4ec08c812f008e 0x1ad457b8660808f)) (q (w 0x57409a8257023e 0x4ec015882f0356 0xae06f80e501d2 0x27409986f7009d) (w 0x13fc01480030432 0xac2f6890d11a6 0x845bc813b008e 0xe0058001004a))))) (q (q (q (q (w 0x129c41684bf0eb9 0x28a010c443053e 0x44194876b030a 0x15a010c96b0042) (w 0x48a012c00301d2 0x94010814106ce 0x86001800b0002 0x4440f881c30ac1)) (q (w 0x6ac12b82ed02ee 0x9402a8122804b 0x207a012c19302c6 0x50c01280110442) (w 0xc00580010042 0x129c19b804c8043 0x210a012c007000a 0x1c0028025005e))) (q (q (w 0xb2c1f58022804b 0x940104029824e 0x96000800b0006 0xea014c2ed0051) (w 0xa4176882f0ff2 0x94010800b0002 0x1334011402988ca 0x1244022402b8596)) (q (w 0x7840ee886704a2 0x1dac03b817512c6 0xac17889710026 0x2d9423288390fd6) (w 0x4e0d582570b96 0x6ac1658b090045 0x1b4223801e8047 0x1a2a00fc1590eaa)))) (q (q (q (w 0x1dc0ba81b912c6 0x172c5b2824d003e 0x7a015c1ab04ae 0x1dc15a875501ea) (w 0xac47d81e1038a 0x1f7c16081d3068a 0x95c00180130bce 0x9401480010356)) (q (w 0x79200fc00b0042 0xcc4015c0cb0bfe 0x4c01182e3003e 0x84001800b0002) (w 0x4e0148465004a 0x219c330842305c1 0x5d44b180df0082 0x1fe400a80771206))) (q (q (w 0x40148013105e 0x4e01280210016 0x214419c82e30055 0x1814009855f14b2) (w 0xb7a000c0030002 0xc01080010022 0x43c2f4809a8003 0x4e18c803c8007)) (q (w 0x56000831510b1 0xc541e885db00f1 0x5200fc001011e 0x404784f301ae) (w 0x8e000813e8043 0x5f400b4025838a 0x1f402140178002 0x4152402980f6)))))) (q (q (q (q (q (w 0xee000808e8057 0x9ea01ec0010621 0x418a40418002 0x11e00083348087) (w 0x1042024c0010149 0x4359404d8002 0x1460008ac6809f 0x2aaa02ac0011439)) (q (w 0x404040578002 0x3e000800e80b3 0x119a030c0010155 0x410f40638002) (w 0x1a6000819680cf 0x192036c0010461 0x401c40658002 0x46008882c8003))) (q (q (w 0xe60438029017d 0x111c02680290251 0x1ce007800a80df 0x1cc3ef405d80ba) (w 0x69c4fb80b280f3 0x1ee020820504aa 0xd743af824d00dd 0x441b8055108a)) (q (w 0x334192847080ab 0x26dc330811b08a2 0x1c60ef81db00e2 0x2b42c284470b69) (w 0x93412d834b0ebe 0x16545d481c500e2 0x217c53d86590632 0x1ad402a86050bda)))) (q (q (q (w 0x2acc087807b0d72 0x2afc3fa882f0082 0x1f63128001111e 0x93412d806f0ebd) (w 0x20dc02a831b06b6 0x27a02ac001111e 0x1d7c223817d0072 0xe6026824d04b6)) (q (w 0xe41ad801300e1 0x17b434986b90d6a 0x13dc087807b00aa 0x20bc1b6804100fa) (w 0x2c4478abf0fea 0x1e402e80730002 0x4c03988208027 0x19e400f401380ca))) (q (q (w 0x14200fc3ed0042 0x742438565114e 0x13fc22988c51642 0x1c258401d8a96) (w 0xa24330402182ee 0x2c8400e809d0b4e 0xf8c010801d8be6 0xb0c55982cf11fe)) (q (w 0x2134404888f10ce 0x860bb84ff1082 0x16bc1d883e10029 0xec03384f3003e) (w 0x1fa200ac0130042 0x2c0098015022a 0xf8c00e84b0802b 0xb0c47f888f059e))))) (q (q (q (q (w 0x1fb4559817710ce 0x5440d87db1032 0x2c27f8483000e 0x15e401840158026) (w 0x13fc2f68219121a 0x5dc0098b790276 0x152c4d680a8803b 0x4cc03b89030cd6)) (q (w 0x14e41678aa10796 0x7e27f82c310ce 0x1a5c02389c70141 0x1d542238029124a) (w 0x1f8400f817102ea 0xec4b887e50fae 0x130426284cd046a 0x1f94036885f14f6))) (q (q (w 0x2c27f8465003a 0x201200fc0150026 0x120c00a801f003a 0x56032800b0026) (w 0x7600a80fb0025 0x1ba42e184530fed 0x7e333804f035a 0x3fc22a865d0235)) (q (w 0x1fd42a580a7003e 0x223c35a86b910ce 0x20cc41785ed0012 0x543ef80010d26) (w 0x4dc1ce40218026 0x219c07f845511f2 0xe601180f08063 0x8402280310cce)))) (q (q (q (w 0x223c43386b90df2 0x2400086930016 0x119441987f5105e 0x543ef801d0bda) (w 0x4c14280650026 0x2e6c0014013802a 0x4c252844307b6 0xec02540039046)) (q (w 0x4c0038815002b 0x6c00940038006 0x1fa00dc0130886 0x1d340a3814b098e) (w 0x22dc0c0814e803b 0x1944276804300c6 0x6c41580130043 0x2afc00e88248087))) (q (q (w 0x4c3f880151022 0x24005888f0d72 0xc34988270bda 0x1f7400d80010086) (w 0x6e00980370036 0x1aa00ec0150025 0x120c009801d0042 0xb0c00f40218036)) (q (w 0x152c02d80a7166a 0x1ad400d85ed0006 0xe4330401f8d72 0x1ad402286fb0062) (w 0x1a4c00f88670d76 0x1fb40008867111e 0x17b4004801d1032 0xc00580070042))))))) (q (q (q (q (w 0xdc40240038036 0x120c0098003003a 0x8bc47240038036 0xb1417180350056) (w 0x2c12d868103e6 0xa400b40098006 0x111c0464013888e 0x1243b5809704ca)) (q (w 0x25c401d802b0012 0x21543f581770af2 0xf4007811500ca 0x2c001804110a2) (w 0x20e200bc003007e 0x560018017002a 0x242c12d817b00b1 0x2a00bc00b1206))) (q (q (w 0x4c3b4401b9052 0x5dc4338971002e 0x76005800f022a 0x199c242856f0d71) (w 0xb403a853715da 0xcc01183010242 0x5dc2bc886705fa 0x7e005800f01fe)) (q (w 0x7c00b80130ec5 0x3f44b88ac5038a 0x3c0bb88670082 0x5e0058015003a) (w 0xb400fc7910a75 0x170c2f886bb0d1a 0x6542bc854b05a2 0x133400f40218016)))) (q (q (q (w 0x7e0ca802113de 0x7c3b0806100a5 0x115406388f9026e 0x46c485802700ae) (w 0x5400e80171692 0x2c007817710ce 0x241c2078756802f 0x3f40048019068a)) (q (w 0x122c0f488d50af2 0xdd4400800d0162 0xf401d801706e6 0x5dc0078041002a) (w 0x9403440098016 0x242c06180fd0202 0x25c400987551206 0x24001800b0fae))) (q (q (w 0x2c0078065002a 0x6c37480588013 0x4c3af896b04b6 0x219c3fa801512e2) (w 0x1943ef8001105e 0xc00580090286 0x401780148003 0x50a000c003000a)) (q (w 0x160058003001e 0x12004c4650001 0x4402f8001000e 0xc0048001000e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h116 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4091,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1069 85),(R u37 Z1960 37),(R u121 Z3150 121)⟩,⟨(R (R Z272 u5 5) u14 14),(R u121 (R u91 Z1274 91) 121),Z2169,Z3413⟩,⟨(R u12 Z521 12),Z1533,Z2390,Z3665⟩,⟨(R u79 (R u78 Z807 78) 79),Z1712,(R u101 (R u85 Z2745 85) 101),Z3995⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4124,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),Z2011,Z3209⟩,⟨Z369,Z1337,Z2250,Z3495⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1575 u27 27),(R u79 Z2421 79),Z3749⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1800 100),(R u120 Z2841 120),Z4015⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4146 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),(R u120 Z2053 120),Z3262⟩,⟨Z406,(R (R (R Z1446 u76 76) u84 84) u124 124),Z2329,Z3548⟩,⟨(R u78 Z714 78),(R u91 (R u79 Z1596 79) 91),Z2483,Z3823⟩,⟨(R (R Z932 u84 84) u114 114),(R u37 Z1876 37),(R u57 Z2928 57),Z4036⟩⟩,⟨⟨(R u65 Z126 65),Z1216,(R u121 Z2106 121),Z3321⟩,⟨(R u12 Z463 12),Z1496,(R u78 Z2365 78),Z3610⟩,⟨(R u79 Z767 79),Z1643,Z2607,(R Z3910 u114 114)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R u121 Z2979 121),(R Z4071 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4099,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),(R u37 Z1971 37),Z3167⟩,⟨(R u78 Z288 78),Z1293,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3425⟩,⟨(R u91 Z554 91),Z1539,(R Z2406 u15 15),Z3689⟩,⟨(R u78 Z817 78),(R Z1735 u36 36),Z2771,Z3999⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),(R (R Z2034 u36 36) u56 56),Z3226⟩,⟨(R Z378 u136 136),(R u91 Z1373 91),(R (R Z2272 u76 76) u124 124),Z3501⟩,⟨(R u79 (R u78 Z645 78) 79),(R u91 Z1580 91),(R u79 Z2427 79),Z3754⟩,⟨Z897,(R u116 (R u100 Z1850 100) 116),(R u120 Z2887 120),(R Z4020 u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4152 u115 115),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),(R u120 Z2057 120),Z3294⟩,⟨(R u1 Z415 1),(R u21 Z1455 21),Z2340,Z3555⟩,⟨(R u78 Z720 78),Z1606,Z2487,Z3866⟩,⟨Z946,(R u37 Z1885 37),(R u121 Z2932 121),Z4041⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1223 120),Z2124,Z3326⟩,⟨(R u12 Z475 12),Z1507,Z2369,Z3633⟩,⟨(R u79 Z772 79),Z1656,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3916⟩,⟨(R u21 Z1048 21),(R u37 Z1911 37),(R u121 (R u91 Z3041 91) 121),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4114,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1084 21),(R u101 Z1985 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2204,Z3441⟩,⟨(R u91 Z558 91),(R u78 Z1543 78),(R u79 Z2412 79),Z3694⟩,⟨Z830,Z1756,(R u120 Z2794 120),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4134 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),(R u120 Z2045 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z392,(R u91 Z1385 91),(R u37 Z2284 37),Z3517⟩,⟨(R u78 Z654 78),(R u91 (R u79 Z1585 79) 91),Z2437,Z3810⟩,⟨Z901,(R u116 (R u100 Z1858 100) 116),(R u120 (R u116 Z2903 116) 120),(R Z4025 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4160,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1188,(R u57 Z2074 57),(R u120 Z3304 120)⟩,⟨(R Z429 u137 137),(R u21 Z1462 21),(R Z2351 u14 14),Z3598⟩,⟨(R u79 Z752 79),Z1620,Z2551,(R Z3900 u84 84)⟩,⟨(R (R Z985 u84 84) u115 115),(R u101 Z1891 101),(R u121 Z2937 121),Z4045⟩⟩,⟨⟨(R u12 Z149 12),Z1235,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3353⟩,⟨(R u78 Z492 78),Z1518,(R u78 Z2373 78),Z3641⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R (R Z2620 u59 59) u179 179),Z3983⟩,⟨(R u21 Z1053 21),(R u101 Z1936 101),(R u57 Z3112 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R u101 Z1995 101),Z3205⟩,⟨(R u79 Z335 79),Z1328,Z2219,Z3475⟩,⟨(R u12 Z576 12),Z1553,Z2416,Z3742⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,Z2824,Z4007⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),(R u120 (R u100 Z2049 100) 120),Z3258⟩,⟨Z402,(R u91 Z1391 91),(R u101 Z2304 101),Z3524⟩,⟨(R u78 Z704 78),(R u79 Z1589 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3817⟩,⟨Z908,(R u100 Z1866 100),(R u57 Z2924 57),(R Z4029 u84 84)⟩⟩,⟨⟨(R Z113 u131 131),Z1196,(R u121 Z2093 121),(R Z3313 u124 124)⟩,⟨(R u65 Z443 65),(R u85 Z1478 85),Z2358,Z3603⟩,⟨(R u79 Z759 79),(R (R Z1630 u64 64) u160 160),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3905⟩,⟨Z1001,(R u101 Z1898 101),(R u121 Z2942 121),Z4066⟩⟩,⟨⟨(R Z164 u36 36),(R Z1256 u27 27),Z2165,Z3376⟩,⟨(R u78 Z504 78),Z1527,Z2383,Z3649⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3989⟩,⟨(R u85 Z1062 85),(R u101 Z1941 101),(R u121 Z3137 121),(R Z4087 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4092,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),Z3155⟩,⟨(R u78 Z284 78),(R u121 (R u91 Z1277 91) 121),Z2170,Z3415⟩,⟨(R (R Z538 u15 15) u27 27),(R u78 Z1536 78),Z2394,Z3666⟩,⟨(R u79 Z811 79),Z1729,(R u101 (R u85 Z2746 85) 101),Z3996⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4125 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1112 85),Z2020,Z3210⟩,⟨Z372,Z1338,(R u100 Z2251 100),Z3496⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z1576 u15 15) u27 27),(R u79 Z2424 79),Z3750⟩,⟨Z883,Z1809,(R u120 Z2842 120),Z4016⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4147 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R u120 (R u100 Z2054 100) 120),Z3263⟩,⟨(R u1 Z408 1),Z1447,Z2330,Z3550⟩,⟨(R u78 Z717 78),(R u91 Z1597 91),Z2484,Z3824⟩,⟨(R (R Z933 u84 84) u114 114),(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4037⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1217 120),(R u121 Z2109 121),Z3322⟩,⟨Z469,Z1500,Z2366,Z3611⟩,⟨(R u79 Z769 79),Z1653,Z2610,(R Z3911 u115 115)⟩,⟨(R u21 Z1044 21),(R u37 Z1907 37),(R u121 Z2982 121),(R Z4072 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4100,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1080 21),(R u37 Z1972 37),Z3168⟩,⟨(R u78 Z291 78),Z1296,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3427⟩,⟨(R u91 (R u79 Z555 79) 91),(R u78 Z1540 78),(R Z2408 u15 15),Z3690⟩,⟨(R u78 Z818 78),(R u100 Z1749 100),(R Z2776 u56 56),Z4000⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4131,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),(R u100 Z2042 100),Z3227⟩,⟨(R Z379 u136 136),(R u91 Z1374 91),Z2276,Z3503⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1582 79),(R u79 Z2428 79),Z3755⟩,⟨Z898,(R u116 (R u100 Z1852 100) 116),(R u120 (R u116 Z2890 116) 120),(R Z4021 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4153 u115 115),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2064,(R u120 Z3298 120)⟩,⟨(R u1 Z417 1),(R u21 Z1456 21),Z2341,Z3557⟩,⟨(R u78 Z721 78),Z1608,(R u57 Z2490 57),Z3868⟩,⟨(R Z957 u27 27),(R u37 (R Z1888 u5 5) 37),(R u121 Z2933 121),(R Z4042 u114 114)⟩⟩,⟨⟨Z139,(R u120 Z1224 120),Z2135,Z3327⟩,⟨Z479,Z1511,(R u78 Z2370 78),Z3635⟩,⟨(R u79 Z773 79),Z1657,(R (R Z2617 u52 52) u179 179),Z3917⟩,⟨(R u21 Z1049 21),(R u37 Z1913 37),Z3105,Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4115,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1085 21),(R u101 Z1986 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z331 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2211,Z3443⟩,⟨(R u12 Z566 12),Z1544,Z2413,Z3696⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1763 u114 114),(R u120 Z2795 120),(R Z4004 u115 115)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1143 21),Z2046,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z395,(R u91 Z1388 91),(R u37 Z2287 37),Z3519⟩,⟨(R u79 Z656 79),(R u91 Z1586 91),Z2439,Z3811⟩,⟨Z903,(R u100 Z1859 100),(R u120 (R u116 Z2904 116) 120),(R (R Z4026 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4161,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1190,(R u57 Z2076 57),(R u120 Z3305 120)⟩,⟨(R u65 Z434 65),(R u21 Z1464 21),(R Z2353 u14 14),Z3599⟩,⟨(R u79 Z754 79),(R (R Z1627 u28 28) u160 160),Z2560,Z3901⟩,⟨Z990,(R u101 Z1892 101),(R u121 Z2938 121),Z4048⟩⟩,⟨⟨(R u12 Z152 12),(R u57 Z1242 57),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3357⟩,⟨Z495,(R Z1521 u14 14),(R u78 Z2374 78),Z3642⟩,⟨(R u12 Z794 12),(R u37 (R u1 Z1672 1) 37),Z2700,Z3984⟩,⟨(R u21 Z1057 21),(R u101 Z1937 101),(R u57 Z3117 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),(R u101 Z1998 101),Z3206⟩,⟨(R u79 Z346 79),Z1331,Z2220,Z3488⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1557,(R u79 Z2417 79),Z3743⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1787 u36 36),(R Z2829 u56 56),Z4008⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4141 u114 114) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1158 85),(R u100 Z2050 100),Z3259⟩,⟨Z403,(R u91 Z1392 91),(R u101 Z2311 101),Z3525⟩,⟨(R u78 Z705 78),(R u91 (R u79 Z1591 79) 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3818⟩,⟨Z926,(R u37 Z1873 37),(R u57 Z2925 57),(R Z4032 u84 84)⟩⟩,⟨⟨(R u65 Z116 65),Z1199,(R u121 Z2096 121),Z3317⟩,⟨Z455,(R u85 Z1482 85),(R u78 Z2359 78),Z3604⟩,⟨(R u79 Z761 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3907⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1901 101),(R u121 Z2944 121),Z4068⟩⟩,⟨⟨(R u100 Z174 100),(R u121 (R u91 Z1265 91) 121),Z2166,Z3388⟩,⟨Z505,(R u78 Z1529 78),Z2385,Z3651⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3990⟩,⟨(R u85 Z1064 85),Z1957,(R u121 Z3138 121),(R Z4088 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4093,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1076,(R u37 Z1969 37),Z3158⟩,⟨Z286,(R u121 Z1280 121),Z2188,Z3417⟩,⟨(R u91 (R u79 Z550 79) 91),Z1537,Z2399,Z3668⟩,⟨(R u79 Z812 79),Z1732,Z2753,Z3997⟩⟩,⟨⟨⟨Z35,(R Z4126 u115 115),Z35,Z35⟩,Z1128,Z2026,Z3211⟩,⟨(R Z375 u136 136),Z1339,(R u100 Z2254 100),Z3498⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1578 u15 15) u27 27),Z2425,Z3752⟩,⟨Z894,(R Z1817 u115 115),Z2852,(R Z4017 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z4148 u115 115),Z87,Z87⟩,(R u85 Z1169 85),(R u100 Z2055 100),(R u120 Z3292 120)⟩,⟨(R u1 Z411 1),(R u21 Z1449 21),Z2332,Z3551⟩,⟨(R u78 Z718 78),(R u91 (R u79 Z1598 79) 91),Z2485,Z3825⟩,⟨Z936,(R u37 Z1880 37),(R u121 Z2930 121),Z4039⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1218 120),Z2117,Z3323⟩,⟨(R u12 Z473 12),Z1501,Z2367,Z3613⟩,⟨(R u79 Z770 79),Z1654,Z2613,Z3912⟩,⟨(R u21 Z1045 21),(R u37 Z1908 37),(R u121 Z3037 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4101,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1081 21),(R u37 Z1974 37),Z3178⟩,⟨(R u78 Z293 78),Z1305,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3428⟩,⟨(R u79 Z556 79),Z1541,Z2409,Z3691⟩,⟨(R u78 Z819 78),(R u100 Z1751 100),(R Z2777 u56 56),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4132,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1133 21),(R u120 (R u100 Z2043 100) 120),Z3231⟩,⟨Z382,(R u91 Z1377 91),(R u37 Z2278 37),Z3505⟩,⟨(R u79 (R u78 Z648 78) 79),Z1583,Z2429,Z3756⟩,⟨Z899,(R u100 Z1853 100),(R u120 Z2894 120),(R Z4023 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4158,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,(R u57 Z2067 57),(R u120 Z3299 120)⟩,⟨(R u1 Z420 1),(R u21 Z1458 21),Z2343,Z3559⟩,⟨(R u78 Z722 78),Z1609,Z2547,Z3898⟩,⟨(R Z962 u27 27),(R u101 Z1889 101),(R u121 Z2934 121),(R Z4043 u115 115)⟩⟩,⟨⟨Z141,(R u120 Z1228 120),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3328⟩,⟨(R Z484 u14 14),Z1513,(R u78 Z2371 78),Z3637⟩,⟨(R u79 Z774 79),Z1658,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3981 u84 84)⟩,⟨(R u21 Z1050 21),(R u37 Z1914 37),(R u57 Z3106 57),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4116 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R (R Z3183 u58 58) u190 190)⟩,⟨Z332,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2217,Z3447⟩,⟨(R u12 Z567 12),(R u78 Z1545 78),Z2414,Z3697⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,Z2806,Z4005⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4136,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1144 21),(R u120 Z2047 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z400,(R u91 Z1389 91),(R u37 Z2290 37),Z3521⟩,⟨(R u79 Z657 79),(R u79 Z1587 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3813⟩,⟨Z904,(R u116 (R u100 Z1861 100) 116),(R u120 Z2909 120),(R (R Z4027 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4167,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1193,(R u57 Z2080 57),Z3306⟩,⟨(R u65 Z437 65),(R Z1470 u157 157),(R Z2354 u14 14),Z3601⟩,⟨(R u79 Z756 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3903⟩,⟨Z992,(R u101 Z1894 101),(R u121 Z2940 121),Z4049⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1245 57),Z2148,Z3359⟩,⟨(R u78 Z502 78),(R Z1524 u14 14),(R u78 Z2375 78),Z3644⟩,⟨(R u12 Z795 12),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3987⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R u57 Z3118 57),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4122,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R u101 Z2000 101),Z3207⟩,⟨(R Z349 u69 69),Z1335,Z2221,Z3491⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1562,(R u79 Z2418 79),Z3746⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1788 u36 36),(R Z2830 u56 56),Z4013⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4142 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),(R u120 Z2051 120),Z3260⟩,⟨Z404,(R u91 Z1393 91),(R u101 Z2317 101),Z3545⟩,⟨(R u78 Z706 78),(R u91 Z1592 91),Z2464,Z3820⟩,⟨(R Z930 u84 84),(R u37 Z1874 37),(R u57 Z2926 57),(R Z4033 u84 84)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1205 u56 56),(R u121 Z2100 121),Z3318⟩,⟨Z459,(R u85 Z1487 85),Z2361,Z3606⟩,⟨(R u79 Z763 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3908⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 (R Z1904 u69 69) 101),(R u121 Z2945 121),Z4069⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1268 121),Z2167,Z3390⟩,⟨Z512,Z1530,Z2387,Z3661⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3991⟩,⟨(R u85 Z1066 85),Z1958,(R u121 Z3143 121),(R Z4089 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4094,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1077 21),(R u37 Z1970 37),Z3166⟩,⟨(R u78 Z287 78),Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3422⟩,⟨(R u79 Z551 79),(R u78 Z1538 78),(R Z2404 u15 15),Z3670⟩,⟨(R u79 Z813 79),(R Z1734 u36 36),Z2770,Z3998⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4127,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R (R Z2032 u36 36) u56 56),Z3225⟩,⟨(R Z377 u136 136),Z1340,(R u100 Z2260 100),Z3500⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1579 u15 15) u27 27),(R u79 Z2426 79),Z3753⟩,⟨Z896,(R u116 (R u100 Z1847 100) 116),(R Z2858 u115 115),(R Z4019 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4149 u115 115),Z88,Z88⟩,(R u85 Z1170 85),(R u120 (R u100 Z2056 100) 120),Z3293⟩,⟨(R u1 Z414 1),(R u21 Z1452 21),Z2335,Z3553⟩,⟨(R u78 Z719 78),(R u79 Z1599 79),Z2486,Z3854⟩,⟨Z943,(R u37 Z1882 37),(R u121 Z2931 121),Z4040⟩⟩,⟨⟨(R u65 Z129 65),Z1222,Z2122,Z3325⟩,⟨(R u12 Z474 12),Z1504,(R u78 Z2368 78),Z3632⟩,⟨(R u79 Z771 79),Z1655,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3913⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),(R u121 (R u91 Z3038 91) 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1083 21),(R Z1983 u167 167),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z296 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2201,Z3430⟩,⟨(R u91 (R u79 Z557 79) 91),(R u78 Z1542 78),Z2411,Z3692⟩,⟨Z823,(R u100 Z1753 100),(R u120 Z2793 120),(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4133 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),(R u100 Z2044 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z391,(R u91 Z1381 91),(R u37 Z2281 37),Z3506⟩,⟨(R u78 Z651 78),(R u91 Z1584 91),Z2435,Z3757⟩,⟨Z900,(R u116 (R u100 Z1854 100) 116),(R u120 (R u116 Z2896 116) 120),(R Z4024 u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4159,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1187,(R u57 Z2070 57),Z3300⟩,⟨(R u1 Z421 1),(R u21 Z1461 21),Z2346,Z3560⟩,⟨(R u78 Z723 78),Z1614,Z2548,Z3899⟩,⟨(R u91 Z979 91),(R u101 Z1890 101),(R u121 Z2935 121),Z4044⟩⟩,⟨⟨(R u12 Z146 12),(R Z1229 u84 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3351⟩,⟨(R u78 Z491 78),Z1515,Z2372,Z3639⟩,⟨(R u79 Z775 79),Z1659,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3982 u84 84)⟩,⟨(R u21 Z1052 21),(R u101 Z1933 101),(R u57 Z3111 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4117 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),(R u101 Z1988 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z334 79),Z1327,Z2218,Z3449⟩,⟨(R u12 Z570 12),(R u78 Z1546 78),(R u79 Z2415 79),Z3699⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,Z2823,Z4006⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4139,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),(R u100 Z2048 100),(R (R Z3237 u59 59) u191 191)⟩,⟨Z401,(R u91 Z1390 91),(R Z2299 u173 173),Z3522⟩,⟨(R u78 Z702 78),Z1588,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3816⟩,⟨Z906,(R u116 (R u100 Z1864 100) 116),(R u57 Z2923 57),(R Z4028 u84 84)⟩⟩,⟨⟨(R u1 Z104 1),Z1194,Z2086,(R u120 Z3310 120)⟩,⟨(R u65 Z441 65),(R u85 Z1475 85),Z2356,Z3602⟩,⟨(R u79 Z757 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3904⟩,⟨Z995,(R u101 Z1896 101),(R u121 Z2941 121),Z4065⟩⟩,⟨⟨(R u12 Z158 12),(R u57 Z1254 57),Z2164,Z3372⟩,⟨(R u78 Z503 78),(R Z1525 u14 14),Z2382,Z3645⟩,⟨(R u12 Z796 12),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3988⟩,⟨(R u85 Z1060 85),(R u101 Z1939 101),(R u121 Z3132 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4123,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),Z2009,Z3208⟩,⟨Z353,Z1336,Z2222,Z3493⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R Z1574 u15 15) u27 27),Z2420,Z3747⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1796 100),(R u120 Z2840 120),Z4014⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4143 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),Z2052,Z3261⟩,⟨Z405,(R u91 Z1421 91),Z2325,Z3546⟩,⟨(R u78 Z707 78),(R u79 Z1595 79),Z2482,Z3821⟩,⟨(R (R Z931 u84 84) u114 114),(R u37 Z1875 37),(R u57 Z2927 57),Z4035⟩⟩,⟨⟨(R u65 Z118 65),(R Z1206 u56 56),(R u121 Z2102 121),Z3319⟩,⟨(R u12 Z462 12),(R u85 Z1488 85),(R u78 Z2362 78),Z3608⟩,⟨(R u79 Z765 79),Z1635,Z2606,Z3909⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1905,(R u121 Z2978 121),Z4070⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u121 Z1271 121),Z2168,Z3412⟩,⟨(R u12 Z516 12),(R u78 Z1532 78),Z2388,Z3663⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3992⟩,⟨(R u85 Z1068 85),(R u37 Z1959 37),(R u121 Z3144 121),(R Z4090 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
