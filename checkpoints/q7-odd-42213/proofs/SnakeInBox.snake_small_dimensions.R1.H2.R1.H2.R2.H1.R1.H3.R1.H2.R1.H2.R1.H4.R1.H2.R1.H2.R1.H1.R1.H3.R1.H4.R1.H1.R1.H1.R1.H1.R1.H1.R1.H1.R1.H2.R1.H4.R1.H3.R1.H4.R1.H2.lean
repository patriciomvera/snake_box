import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912711708) (lf 57349) (lf 57349)) (lf 385063) (lf 40136939708425) (lf 876643)) (node (node (lf 9731907717) (lf 125357211287616) (lf 9731907717) (lf 9731907717)) (lf 16040452263) (lf 14966972559) (lf 16980549813)) (node (node (lf 12147990677) (lf 2064619) (lf 12147990677) (lf 12147990677)) (lf 8254890043) (lf 119311441764553) (lf 3187075)) (node (lf 12684861581) (lf 35738356260897) (lf 14967070935) (lf 3162443))) (node (node (node (lf 1335443) (lf 14362001443) (lf 1335443) (lf 1335443)) (lf 57177155076104) (lf 647245) (lf 1957999)) (node (node (lf 9731956871) (lf 876611) (lf 9731956871) (lf 9731956871)) (lf 11879686289) (lf 123709085573265) (lf 8523833435)) (node (lf 1499287) (lf 35738221912093) (lf 16711885001) (lf 3178773)) (node (lf 1297089471455658000) (lf 565315) (lf 17248821457) (lf 3309933))) (node (node (node (lf 13221601413) (lf 105565196386356) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 1925339) (lf 1153052362329948336)) (node (node (lf 7674638247921714299016) (lf 136352864600136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 6107619411) (lf 69826438225983)) (node (lf 1319061) (lf 139100905971869) (lf 15101239501) (lf 3195173)) (node (lf 12953329809) (lf 97926090784102505085681668) (lf 130307497435301) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 109963377180726) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 1695823) (lf 2023651)) (node (node (lf 46731190509587) (lf 16913186902) (lf 46731190509587) (lf 46731190509587)) (lf 34088551759894) (lf 1761367) (lf 17249067257)) (node (lf 14698373275) (lf 140200686117051) (lf 53332690001999) (lf 3309875)) (node (lf 6778429477) (lf 47834058006599) (lf 7047258185) (lf 139647641436176)))) (node (node (node (node (lf 286727) (lf 12214255651) (lf 286727) (lf 286727)) (lf 3691372583) (lf 468414498119122952) (lf 1925347)) (node (node (lf 900799099506311300) (lf 16913006656) (lf 900799099506311300) (lf 900799099506311300)) (lf 8781505959783715618958) (lf 53331750412361) (lf 17114800375)) (node (node (lf 14295670933) (lf 139654620758136) (lf 14295670933) (lf 14295670933)) (lf 4501284810151336230938) (lf 15101272279) (lf 3260675)) (node (lf 14966841499) (lf 35738289143856) (lf 17114587351) (lf 3293515))) (node (node (node (lf 1409359877) (lf 15301640227) (lf 1409359877) (lf 1409359877)) (lf 368675) (lf 647235) (lf 17114718415)) (node (node (lf 13892968591) (lf 16643981379) (lf 13892968591) (lf 13892968591)) (lf 3691421747) (lf 114912724066449) (lf 16980599003)) (node (lf 14429905047) (lf 106115557187741) (lf 549490837693284378) (lf 3211543)) (node (lf 12953329821) (lf 1614019) (lf 827491) (lf 3244399))) (node (node (node (lf 7231862348606289805445) (lf 116560312827956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 7315529805) (lf 1007699)) (node (node (lf 1204243) (lf 123159530176596) (lf 1204243) (lf 1204243)) (lf 29140413874196) (lf 14295916691) (lf 69826371108926)) (node (lf 1777825) (lf 9298023808194401632412) (lf 15101173917) (lf 3326245)) (node (lf 303139) (lf 112713432342661) (lf 9003056068993060733092) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 125356540198966) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 6375989319) (lf 2056403)) (node (node (lf 46732801187861) (lf 15772418144) (lf 46732801187861) (lf 46732801187861)) (lf 9076653868811560468630) (lf 47834259308566) (lf 141304358772929)) (node (lf 33537319477275) (lf 140200686117039) (lf 69825364418639) (lf 3162431)) (node (lf 88255274414894044026257412) (lf 4899528711) (lf 860233) (lf 100066027552796)))) (node (node (node (node (lf 9518817198302440767492) (lf 548899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 95668720124038) (lf 128107668906183) (lf 16980484325)) (node (node (lf 86321394720901) (lf 14227767363) (lf 86321394720901) (lf 86321394720901)) (lf 4362477613) (lf 53331750363153) (lf 17114783927)) (node (lf 47832446984211) (lf 12550824091) (lf 123709622493385) (lf 3350935)) (node (lf 999903581619536014) (lf 12953575613) (lf 53332689952801) (lf 3293521))) (node (node (node (lf 4630683653) (lf 1925283) (lf 4630683653) (lf 4630683653)) (lf 483363) (lf 12175328519692063703106) (lf 17248936169)) (node (node (lf 2951623176328392572936) (lf 17046683715) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3691405331) (lf 15101206729) (lf 17249050875)) (node (lf 12282159239) (lf 139100906021021) (lf 14967070875) (lf 3326231)) (node (lf 1843361) (lf 1613893) (lf 55531981545509) (lf 3342703))) (node (node (node (lf 4764803079) (lf 12080472116) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 15906513101) (lf 679987)) (node (node (lf 10403094675) (lf 136353669906516) (lf 10403094675) (lf 10403094675)) (lf 16443154581) (lf 1744981) (lf 9445881521099733975230)) (node (lf 1270046982634954770) (lf 35738356211759) (lf 16980287645) (lf 3260715)) (node (lf 1351843) (lf 125908377247941) (lf 7449665575) (lf 109960827043856))) (node (node (node (lf 4899020807) (lf 16912924726) (lf 4899020807) (lf 4899020807)) (lf 7449468967) (lf 14027448519) (lf 1728691)) (node (node (lf 10182981059645083369476) (lf 15301697636) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 2039991) (lf 122609976533143) (lf 17249050849)) (node (lf 2213753419977885646860) (lf 17114325179) (lf 15101321435) (lf 3350935)) (node (lf 125906229436549) (lf 118211393167559) (lf 8121032777) (lf 109961632350236)))) (node (node (node (node (lf 1597573) (lf 13422362659) (lf 1597573) (lf 1597573)) (lf 3288653833) (lf 8560226109437932765320) (lf 16980484269)) (node (node (lf 112711552868493) (lf 15033172035) (lf 112711552868493) (lf 112711552868493)) (lf 11215908654132681342992) (lf 123709085573321) (lf 16712130793)) (node (lf 1237139) (lf 35738222026781) (lf 16711885013) (lf 3178765)) (node (lf 53328528777233) (lf 17248559281) (lf 53332622835744) (lf 3318163))) (node (node (node (lf 11074084997) (lf 2064547) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 1695939) (lf 15638077617)) (node (node (lf 97316511015049) (lf 123158724870216) (lf 97316511015049) (lf 97316511015049)) (lf 12148170899) (lf 1728595) (lf 16980484285)) (node (lf 1237141) (lf 139101174472877) (lf 15101288605) (lf 3211553)) (node (lf 10805813393) (lf 46734143692805) (lf 468429893160960036) (lf 3219847))) (node (node (node (lf 9597689991) (lf 139650057355316) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 13758931085) (lf 2007267)) (node (node (lf 14161240211) (lf 125358687682646) (lf 14161240211) (lf 14161240211)) (lf 34638307581975) (lf 5704810516) (lf 141304359002361)) (node (lf 12550643867) (lf 69823216672815) (lf 1135030266031079580) (lf 3244337)) (node (lf 1351717) (lf 7822338331541218279556) (lf 60480119423014) (lf 125353990062096))) (node (node (node (lf 9740205138888510980100) (lf 109964048269376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702695) (lf 14966972615) (lf 16712114389)) (node (node (lf 99516339626131) (lf 139653278580836) (lf 99516339626131) (lf 99516339626131)) (lf 2040001) (lf 9076770979996205891734) (lf 17249018049)) (node (lf 10537361549) (lf 17114325167) (lf 140202833862863) (lf 3342661)) (node (lf 1026919682161262724) (lf 927851487757353094) (lf 136355080077512) (lf 125354795368476))))) (node (node (node (node (node (lf 286725) (lf 139648446742556) (lf 286725) (lf 286725)) (lf 3691307015) (lf 44535120453641) (lf 1007723)) (node (node (lf 110510650499205) (lf 12885778496) (lf 110510650499205) (lf 110510650499205)) (lf 12819226767) (lf 16040714383) (lf 16443547861)) (node (node (lf 14295474325) (lf 17046683755) (lf 14295474325) (lf 14295474325)) (lf 4228341811) (lf 136903762043093) (lf 3195139)) (node (lf 6936696433977169445004) (lf 35738356162593) (lf 17114587355) (lf 3195211))) (node (node (node (lf 1597587) (lf 14362632278) (lf 1597587) (lf 1597587)) (lf 57177826181128) (lf 630851) (lf 8523735119)) (node (node (lf 11745239183) (lf 1925187) (lf 11745239183) (lf 11745239183)) (lf 12953460881) (lf 14027448465) (lf 8523833403)) (node (lf 1761431) (lf 33538661785629) (lf 9150593986187843240136) (lf 3227925)) (node (lf 1297089473536073756) (lf 581699) (lf 15101206689) (lf 3342701))) (node (node (node (lf 11074183301) (lf 12080144436) (lf 11074183301) (lf 11074183301)) (lf 1532067) (lf 1053962173398220994) (lf 1153052362061512880)) (node (node (lf 7674638256168252850316) (lf 16913072200) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661720085) (lf 5839151123) (lf 69827176546398)) (node (lf 1220745) (lf 139100905906333) (lf 16980386005) (lf 3227941)) (node (lf 15100813457) (lf 97926681079912863791333380) (lf 9003074085041039229124) (lf 9663963152))) (node (node (node (lf 13355835527) (lf 116560447045686) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 5436465223) (lf 2023635)) (node (node (lf 46732801122323) (lf 139652339056726) (lf 46732801122323) (lf 46732801122323)) (lf 12819292339) (lf 52232641372183) (lf 141304358969569)) (node (lf 981886983818403986) (lf 12953575607) (lf 69825498701911) (lf 3178813)) (node (lf 6778298373) (lf 5302198343) (lf 860261) (lf 10469269532)))) (node (node (node (node (lf 548871) (lf 12215148598) (lf 548871) (lf 548871)) (lf 3691307015) (lf 468418346611163144) (lf 2056427)) (node (node (lf 24740957921293) (lf 139650862661696) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 53331750412305) (lf 16712130775)) (node (node (lf 117110136283269) (lf 17047715966) (lf 117110136283269) (lf 117110136283269)) (lf 12819341499) (lf 136903762043081) (lf 3293443)) (node (lf 855771900466610318) (lf 35738289143840) (lf 17114587343) (lf 3342667))) (node (node (node (lf 2483101701) (lf 15302156388) (lf 2483101701) (lf 2483101701)) (lf 483373) (lf 745551) (lf 17114718383)) (node (node (lf 927837190414786694) (lf 16644595832) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959857203) (lf 15101206733) (lf 16980598971)) (node (lf 12282159251) (lf 139101174472891) (lf 1827035) (lf 3227927)) (node (lf 15100813469) (lf 1630403) (lf 1053967672365564066) (lf 3260783))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 7315497029) (lf 1007667)) (node (node (lf 1543675923) (lf 125358553464916) (lf 1543675923) (lf 1543675923)) (lf 32988905898004) (lf 14698602707) (lf 140203773386943)) (node (lf 1777801) (lf 1564735) (lf 16980385949) (lf 3162411)) (node (lf 319523) (lf 125908377215173) (lf 9003074083391570215076) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 12214689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228259887) (lf 7449731143) (lf 2056371)) (node (node (lf 46732801122309) (lf 136354475212896) (lf 46732801122309) (lf 46732801122309)) (lf 12953510069) (lf 51682885550102) (lf 17249050873)) (node (lf 15944730714125) (lf 17114341567) (lf 12913288357932669026382) (lf 3211583)) (node (lf 99517413499013) (lf 5839118407) (lf 66527500738633) (lf 105563585773596)))) (node (node (node (node (lf 1106053) (lf 1597475) (lf 1106053) (lf 1106053)) (lf 100066766635142) (lf 128106595147913) (lf 15906676941)) (node (node (lf 112709673787525) (lf 14228676692) (lf 112709673787525) (lf 112709673787525)) (lf 3288702993) (lf 12396644407632502292552) (lf 16577650871)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 15101272277) (lf 3178761)) (node (lf 999903581216882830) (lf 12953575601) (lf 6510329936) (lf 3342673))) (node (node (node (lf 4630814725) (lf 16643981347) (lf 4630814725) (lf 4630814725)) (lf 10994736881380318609442) (lf 1695949) (lf 17248919785)) (node (node (lf 2951695242168969052172) (lf 17047249022) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 92484965266054652776169490) (lf 123709085524113) (lf 16980598973)) (node (lf 14429642887) (lf 106115557138605) (lf 14698569883) (lf 3244315)) (node (lf 12953329809) (lf 46734412161093) (lf 59930162274341) (lf 3252619))) (node (node (node (lf 2617434119) (lf 15772057652) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 14027432077) (lf 67076786634802)) (node (node (lf 14161191059) (lf 16913170516) (lf 14161191059) (lf 14161191059)) (lf 9002857884217955877012) (lf 5704925252) (lf 9445881521099197104318)) (node (lf 1270064574820999186) (lf 69823350956087) (lf 16980222109) (lf 3309867)) (node (lf 1368227) (lf 125907840311429) (lf 60480119652422) (lf 116557896908816))) (node (node (node (lf 1140924421) (lf 139650191573046) (lf 1140924421) (lf 1140924421)) (lf 4228243471) (lf 14966989007) (lf 9224480056518695862450)) (node (node (lf 10537312403) (lf 15772450916) (lf 10537312403) (lf 10537312403)) (lf 1581237) (lf 9076798002144061571270) (lf 17249050817)) (node (lf 144131132739452940) (lf 12819292335) (lf 123710025162959) (lf 3178821)) (node (lf 810742502000967812) (lf 113812943986823) (lf 16712016101) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 13423108168) (lf 1204359) (lf 1204359)) (lf 3288637449) (lf 8560262138234951729288) (lf 139104127590605)) (node (node (lf 112711552966797) (lf 15033983072) (lf 112711552966797) (lf 112711552966797)) (lf 12953460911) (lf 14027448521) (lf 17249018089)) (node (lf 12282159251) (lf 33539064504349) (lf 136904298930377) (lf 3293453)) (node (lf 53330676293661) (lf 17248559265) (lf 6510215200) (lf 3342687))) (node (node (node (lf 13221568645) (lf 17046683683) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 1794255) (lf 1153052362330144976)) (node (node (lf 114910844559503) (lf 125357748158536) (lf 114910844559503) (lf 114910844559503)) (lf 12550856883) (lf 5839167571) (lf 9445872513900345131196)) (node (lf 1319063) (lf 139101174472861) (lf 16980336853) (lf 3244321)) (node (lf 12953329821) (lf 55530236715013) (lf 130307766132963) (lf 3277179))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 1941709) (lf 2007251)) (node (node (lf 7748434236364146507923) (lf 14362173526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34088551858214) (lf 14564368581) (lf 17249067261)) (node (lf 14698127515) (lf 11732417495893935570990) (lf 1826911) (lf 3260721)) (node (lf 3557138469) (lf 8412634141899923931268) (lf 60479716769830) (lf 15771762704))) (node (node (node (lf 9731907719) (lf 116561118134336) (lf 9731907719) (lf 9731907719)) (lf 12819243183) (lf 16040714439) (lf 16712114357)) (node (node (lf 117108525670547) (lf 16643981419) (lf 117108525670547) (lf 117108525670547)) (lf 136352328237236) (lf 9076798002144061472918) (lf 17248821441)) (node (lf 12684861595) (lf 9371810785588751548590) (lf 15101321423) (lf 3211591)) (node (lf 1368103) (lf 963883583311200390) (lf 1925227) (lf 10469859356))))) (node (node (node (node (node (lf 548869) (lf 12080021539) (lf 548869) (lf 548869)) (lf 450599) (lf 44535120437257) (lf 1941739)) (node (node (lf 13490004101) (lf 15772155968) (lf 13490004101) (lf 13490004101)) (lf 16040583343) (lf 8781650092566125265038) (lf 16443547829)) (node (node (lf 12147925125) (lf 17047576702) (lf 12147925125) (lf 12147925125)) (lf 4228341787) (lf 14564384981) (lf 3227907)) (node (lf 14966841505) (lf 35738221944865) (lf 140202699579599) (lf 3244363))) (node (node (node (lf 873787397950718084) (lf 15033172003) (lf 873787397950718084) (lf 873787397950718084)) (lf 57177826164744) (lf 745549) (lf 8523735087)) (node (node (lf 13892722831) (lf 1597547) (lf 13892722831) (lf 13892722831)) (lf 864788446912544912) (lf 123709085556937) (lf 13946306040904549089338)) (node (lf 12282159239) (lf 11658630518499585654812) (lf 1794139) (lf 3277077)) (node (lf 1319069) (lf 680003) (lf 9445746397715736690848) (lf 3162479))) (node (node (node (lf 13221666949) (lf 13087703092) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 1679437) (lf 1153051262549885104)) (node (node (lf 7674638256168252850312) (lf 139651399532616) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32988906012708) (lf 14430150867) (lf 69827176546366)) (node (lf 1777813) (lf 7084401006900703232156) (lf 15101239453) (lf 3260709)) (node (lf 15101075617) (lf 97926681115943859833552900) (lf 9003074085041039229092) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 6376005711) (lf 2023603)) (node (node (lf 29139004465157) (lf 125359358771296) (lf 29139004465157) (lf 29139004465157)) (lf 12819292327) (lf 51682885648454) (lf 17249067233)) (node (lf 1286173) (lf 140200686117047) (lf 69825498701903) (lf 3244349)) (node (lf 55528894341157) (lf 5839069255) (lf 8121032777) (lf 10940022812)))) (node (node (node (node (lf 286739) (lf 12885426211) (lf 286739) (lf 286739)) (lf 819750800901554310) (lf 468418346611146760) (lf 1941613)) (node (node (lf 9887797121270329483268) (lf 13422362691) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4362477615) (lf 53331750395977) (lf 16712130743)) (node (lf 7822230220957683957892) (lf 12685107355) (lf 14564384969) (lf 3318163)) (node (lf 999887088542466190) (lf 35738289045536) (lf 9371954918371161194702) (lf 3178833))) (node (node (node (lf 4630585349) (lf 1925155) (lf 4630585349) (lf 4630585349)) (lf 385059) (lf 745539) (lf 16040714415)) (node (node (lf 1187857) (lf 2064451) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 123709085556881) (lf 17114816731)) (node (lf 14429642899) (lf 103916399665309) (lf 1794259) (lf 3277079)) (node (lf 1319057) (lf 1728707) (lf 1876069) (lf 3285391))) (node (node (node (lf 1543577607) (lf 123157382692916) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 5167947789) (lf 811091)) (node (node (lf 3422724115) (lf 14227955796) (lf 3422724115) (lf 3422724115)) (lf 12148170917) (lf 14430134419) (lf 9445881521099734106334)) (node (lf 972865490509791368) (lf 35738356244535) (lf 16980287693) (lf 3195179)) (node (lf 417827) (lf 117111478853765) (lf 9003074085041038983332) (lf 9664225296))) (node (node (node (lf 1122313) (lf 15772074038) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 7449862223) (lf 1859795)) (node (node (lf 10182836931262867980292) (lf 16913268832) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1499317) (lf 122610110881991) (lf 141304224751841)) (node (lf 33537051025429) (lf 12819325111) (lf 12913288357382577635406) (lf 3244351)) (node (lf 125906229502117) (lf 5839052807) (lf 8121032805) (lf 10469531676)))) (node (node (node (node (lf 1204357) (lf 1335363) (lf 1204357) (lf 1204357)) (lf 3288653861) (lf 8560262142083443769540) (lf 15906676909)) (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 12396576851988690042896) (lf 2039929)) (node (lf 1252030384766599174) (lf 1548349) (lf 136903762026697) (lf 3211529)) (node (lf 1318945) (lf 17248559295) (lf 53332622835744) (lf 3211615))) (node (node (node (lf 9463472261) (lf 16644333688) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 1679555) (lf 17248886993)) (node (node (lf 2951695242168969052168) (lf 116561655005256) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 12282405043) (lf 14027399313) (lf 17249050861)) (node (lf 14429905047) (lf 139101174472885) (lf 15101288661) (lf 3277083)) (node (lf 15100813457) (lf 55530505183301) (lf 486445941139456068) (lf 3162491))) (node (node (node (lf 4764917767) (lf 136351522422836) (lf 4764917767) (lf 4764917767)) (lf 4094009357) (lf 1679557) (lf 2023669)) (node (node (lf 10403111059) (lf 139652204838996) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 5704925204) (lf 9445881518900173848766)) (node (lf 1270064576834265106) (lf 69823350956079) (lf 1135030266031145164) (lf 3326251)) (node (lf 1466531) (lf 125908377182341) (lf 60480119652390) (lf 117657408552976))) (node (node (node (lf 4899020805) (lf 12885450816) (lf 4899020805) (lf 4899020805)) (lf 7449600047) (lf 16040730831) (lf 16980582645)) (node (node (lf 12147925139) (lf 136354743648356) (lf 12147925139) (lf 12147925139)) (lf 16711688373) (lf 8191327264458147414166) (lf 141304224555201)) (node (lf 270233571774644236) (lf 140200551833775) (lf 140202833862871) (lf 3227973)) (node (lf 1026919682631049378) (lf 118210990497927) (lf 15638241481) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 14227767331) (lf 1335431) (lf 1335431)) (lf 26390829498376) (lf 8560262142083443769480) (lf 139104127590573)) (node (node (lf 918828892453707908) (lf 15301640259) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702673) (lf 114912858284177) (lf 9445854497302812360920)) (node (lf 14429642899) (lf 35738221977645) (lf 15101272265) (lf 3211535)) (node (lf 53330676293649) (lf 9445602264933595480224) (lf 15101321425) (lf 3178861))) (node (node (node (lf 10000375941) (lf 17046986878) (lf 10000375941) (lf 10000375941)) (lf 1433763) (lf 1925327) (lf 1153052362330144944)) (node (node (lf 6493974569610265067656) (lf 13422649416) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282388627) (lf 6107603027) (lf 2089087)) (node (lf 1237129) (lf 103915996946589) (lf 14698586269) (lf 3277089)) (node (lf 15100813469) (lf 55531042086981) (lf 128108474425541) (lf 3309947))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 1679501) (lf 2007219)) (node (node (lf 1220629) (lf 15772336214) (lf 1220629) (lf 1220629)) (lf 34088551858198) (lf 14295802005) (lf 141304359002337)) (node (lf 12550627475) (lf 11732696719620923932718) (lf 53332690034775) (lf 3309873)) (node (lf 6778363941) (lf 8412670172895966150788) (lf 1908841) (lf 136349106503696))) (node (node (node (lf 110510650499207) (lf 117660629778496) (lf 110510650499207) (lf 110510650499207)) (lf 16040468655) (lf 13893165199) (lf 16980549861)) (node (node (lf 117110136283283) (lf 16644923512) (lf 117110136283283) (lf 117110136283283)) (lf 4228358203) (lf 9076798001593970114710) (lf 9482770506747171569856)) (node (lf 88521223348365) (lf 1581121) (lf 17114603743) (lf 3293511)) (node (lf 3691372583) (lf 1646665) (lf 893035) (lf 15771861020))))) (node (node (node (node (node (lf 155655) (lf 12080930868) (lf 155655) (lf 155655)) (lf 319495) (lf 468418346611163204) (lf 1958123)) (node (node (lf 13490069641) (lf 136352327729216) (lf 13490069641) (lf 13490069641)) (lf 16040452239) (lf 1712209) (lf 16443416757)) (node (node (lf 14295408773) (lf 16913465464) (lf 14295408773) (lf 14295408773)) (lf 8254906427) (lf 123709622509769) (lf 3252619)) (node (lf 14966546575) (lf 292768064666468384) (lf 14967038159) (lf 3260747))) (node (node (node (lf 1089541) (lf 15033720928) (lf 1089541) (lf 1089541)) (lf 385069) (lf 876621) (lf 13503584176538449985582)) (node (node (lf 13892706439) (lf 1925315) (lf 13892706439) (lf 13892706439)) (lf 1466419) (lf 14027432137) (lf 17114833147)) (node (lf 14429642887) (lf 106115557187765) (lf 6376087635) (lf 3293461)) (node (lf 10805813393) (lf 811075) (lf 1859683) (lf 3211631))) (node (node (node (lf 13221798021) (lf 109963242962996) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 5436448837) (lf 1007715)) (node (node (lf 7674638256168252833928) (lf 117661971955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32988906012692) (lf 14698586323) (lf 69827176415294)) (node (lf 1319049) (lf 9298023808194401697964) (lf 16980385997) (lf 3309861)) (node (lf 1335331) (lf 125907840344261) (lf 8707908163813707907236) (lf 98965710602256))) (node (node (node (lf 13355901063) (lf 123157516910646) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 7449747535) (lf 2056419)) (node (node (lf 46731190509573) (lf 15033262176) (lf 46731190509573) (lf 46731190509573)) (lf 105015642742935) (lf 51682885648406) (lf 17249067201)) (node (lf 18143888236565) (lf 12953575599) (lf 69825364451415) (lf 3277117)) (node (lf 55528894275589) (lf 47833655336967) (lf 991337) (lf 98966515908636)))) (node (node (node (node (lf 548883) (lf 12886237248) (lf 548883) (lf 548883)) (lf 100067236438178) (lf 110514274869385) (lf 1639370194860736556)) (node (node (lf 9887797121271134789636) (lf 13423370312) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288719377) (lf 53331750395921) (lf 17114783959)) (node (lf 1237015) (lf 12819325083) (lf 16711885015) (lf 3326211)) (node (lf 999903581619568790) (lf 35738154827808) (lf 1843297) (lf 3211601))) (node (node (node (lf 2483200005) (lf 1335403) (lf 2483200005) (lf 2483200005)) (lf 483375) (lf 876635) (lf 1144045712696787118)) (node (node (lf 26940249612297) (lf 2064579) (lf 26940249612297) (lf 26940249612297)) (lf 3959873587) (lf 14027432081) (lf 17114816699)) (node (lf 118209782145171) (lf 139100906021045) (lf 1794203) (lf 3293463)) (node (lf 1581217) (lf 1859779) (lf 59930162520101) (lf 3309935))) (node (node (node (lf 2617319431) (lf 125356405981236) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 1712333) (lf 811059)) (node (node (lf 3422740499) (lf 15772319828) (lf 3422740499) (lf 3422740499)) (lf 12148056213) (lf 14698569875) (lf 9445881521099734106302)) (node (lf 1269787) (lf 69823350956091) (lf 14295867549) (lf 3244331)) (node (lf 811043) (lf 125907571875973) (lf 7449894983) (lf 13087408144))) (node (node (node (lf 1140924423) (lf 136351656640566) (lf 1140924423) (lf 1140924423)) (lf 4228243495) (lf 6375989263) (lf 1859763)) (node (node (lf 10182981046450943836164) (lf 139653010145376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1581239) (lf 135804653068487) (lf 141304224751809)) (node (lf 33537319477269) (lf 140200551866551) (lf 123710025195735) (lf 3309887)) (node (lf 125905692565637) (lf 98530627489893313900199942) (lf 7047258185) (lf 13087506460)))) (node (node (node (node (lf 1335429) (lf 1597603) (lf 1335429) (lf 1335429)) (lf 2617548809) (lf 7969930299079227113608) (lf 16980484301)) (node (node (lf 112710479126669) (lf 14362894422) (lf 112710479126669) (lf 112710479126669)) (lf 4362477585) (lf 12396644407632502292496) (lf 17249018103)) (node (lf 1252047976952643590) (lf 35738222026805) (lf 14564368585) (lf 3326217)) (node (lf 35736342732817) (lf 12953559217) (lf 6510329888) (lf 3277151))) (node (node (node (lf 10000343173) (lf 2064419) (lf 10000343173) (lf 10000343173)) (lf 1417379) (lf 1925325) (lf 17248886961)) (node (node (lf 79724190736521) (lf 117661166649416) (lf 79724190736521) (lf 79724190736521)) (lf 12550840499) (lf 15101206673) (lf 17249050813)) (node (lf 118209782145159) (lf 106115557073053) (lf 16980386011) (lf 3178785)) (node (lf 15101075617) (lf 55531042054213) (lf 486445941139456036) (lf 3187075))) (node (node (node (lf 4765048839) (lf 16912908340) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 15906480325) (lf 2056437)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 34638307680279) (lf 46734747664404) (lf 9408965512754617893054)) (node (lf 10537361555) (lf 69823216705591) (lf 1008926177527169180) (lf 3178801)) (node (lf 1859747) (lf 8412670172896167502018) (lf 57181181886502) (lf 123154966773776))) (node (node (node (lf 4899086345) (lf 13087801408) (lf 4899086345) (lf 4899086345)) (lf 7449468943) (lf 14027448463) (lf 16712114405)) (node (node (lf 14295408787) (lf 16913301604) (lf 14295408787) (lf 14295408787)) (lf 2039989) (lf 9076798002144061571222) (lf 17249018081)) (node (lf 10537361557) (lf 17114325175) (lf 15101321431) (lf 3293509)) (node (lf 1026915284114751620) (lf 118211393151111) (lf 16712016073) (lf 123155772080156)))) (node (node (node (node (lf 1597575) (lf 14228414548) (lf 1597575) (lf 1597575)) (lf 57177826181156) (lf 8560262142083443753096) (lf 130307497500845)) (node (node (lf 1216014783430647814) (lf 15302418532) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12953460909) (lf 15101206735) (lf 2056315)) (node (lf 1237127) (lf 35738221977629) (lf 16711950553) (lf 3244303)) (node (lf 1297071879269613584) (lf 1597507) (lf 15101272273) (lf 3195245))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 1794243) (lf 1071986469257216176)) (node (node (lf 7674566190327676371080) (lf 15772221512) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 6863008549520194945170) (lf 5704933395) (lf 69827243663423)) (node (lf 1777815) (lf 139100905971885) (lf 16980336797) (lf 3178789)) (node (lf 106113677893777) (lf 55531042021381) (lf 128108474179749) (lf 3342715))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 15906480269) (lf 2056439)) (node (node (lf 29139004465171) (lf 136353804124246) (lf 29139004465171) (lf 29139004465171)) (lf 30239925518358) (lf 9002984002601856041108) (lf 141304359002305)) (node (lf 14698111123) (lf 12953575611) (lf 69825498701915) (lf 3227955)) (node (lf 3557072901) (lf 1630279) (lf 8121032805) (lf 16912613392))) (node (node (node (lf 13490004103) (lf 123158187999296) (lf 13490004103) (lf 13490004103)) (lf 11745419407) (lf 16040845519) (lf 16980549845)) (node (node (lf 10537312389) (lf 2064491) (lf 10537312389) (lf 10537312389)) (lf 4094124083) (lf 123709622509781) (lf 3162371)) (node (lf 10537312397) (lf 35738356260913) (lf 140202699612375) (lf 3342663)) (node (lf 3154436103) (lf 44535120453701) (lf 909419) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1392352c6030d49 0x1584272490d87ca 0x15443ff490f87d6 0x244e25d84e69223) (w 0x245607f810103e5 0x245e12f82610305 0xd861b08369048d 0xb7a1b4c6490d8d)) (q (w 0x13aa48cc5d70c9e 0x19642e6491b87ca 0x7f416d45c78b8e 0x1d3c11983590b9b) (w 0x196600887050e0e 0x247633186690d99 0x110a48fc64b05b9 0x139a490c57b0ae2))) (q (q (w 0xaa416e49238ca2 0x249e25d84d4924b 0x48c494c68f09ed 0x55c07c81829257) (w 0x46408f8024925b 0x13d433184fa925f 0x13ee2b983f109eb 0x42e08583cd09bd)) (q (w 0x24c642b8611109d 0x24ce46986111195 0x24d647681b71111 0xd7e1af8367048d) (w 0x212249bc5a90ba5 0x24e642a88470a2a 0x24ee28c85211169 0x24ec460851711a1)))) (q (q (q (w 0x148428f88b89277 0x23ac28e88c0927b 0x12ec272493f927a 0x250e3dc87829283) (w 0x1a724a2c36b0315 0xde412349478cf2 0x22e428b88c89293 0x147428988b49297)) (q (w 0x1b6434e494b9296 0x22e428688d6929b 0x142428e88b6929f 0x19342dc494f929e) (w 0x254e30885c292a3 0x255643c851710f5 0x1b0a4abc57709ed 0x6bc4a249598c92))) (q (q (w 0x21e428e887e928b 0x257635386ba92b7 0x1b1a4afc3f509e9 0x15d44af496186a6) (w 0x2596394811492c7 0x45a4b3c1a50315 0x148442a49698e52 0x6940c6496b908e)) (q (w 0x25be15482c892db 0x25c6344868b11c5 0x19ee33d867510ad 0x1cba4b9c58909e9) (w 0x19ac35d470d8e1a 0x19fc468472f8cba 0x42446a49758cea 0x1e643c4497790b2))))) (q (q (q (q (w 0x25e611984310ea6 0x924bdc62b048d 0x1c443aa497d87ea 0x193c2dc47558466) (w 0x24ae2c4892a92ff 0x1caa4c0c1a50299 0x1c44398472b8f66 0x91a4c1c1150e63)) (q (w 0x22ac012498584b2 0xdbc12348ab906a 0x21340e28840930f 0x25f61d5897c9313) (w 0x262e46481c510f5 0x26360de81bb10fd 0x13d24c7c56f12bd 0x1a8436349918aee))) (q (q (w 0x2656308863a9327 0x8ca4cbc65109ad 0x15f42d247538ea6 0x11ec31749998362) (w 0x14ac22a84429337 0x139a4cec5a508f2 0x225c497499f86d2 0xb1a497c1231046)) (q (w 0x268e15489a1863e 0xb1a4d2c1e10595 0x21c0a649a78552 0x26ae09181909353) (w 0x21224d6c6690dad 0xbdc41f49af85ee 0xbc443149b185e2 0x26d61a9838c9367)))) (q (q (q (w 0x16324dbc35305b5 0x62c23c89b98a62 0xf2c2e449bb8322 0x26fe253841e937b) (w 0xb6a4e0c651058d 0x158c27249c38696 0x271e375869c938b 0x1a724e4c1d9043d)) (q (w 0x192c4b049cb8dc2 0xe3a4e6c563136e 0x6742cc49cf863e 0x274e35386cc93a3) (w 0x1d3c4eac7b30e09 0xcfc12349d78022 0x27543c249d9865e 0x8824eac4310022))) (q (q (w 0xaa416249db8066 0x277e3d9878493bb 0x27124f0c3b709a5 0x6742cd49e38976) (w 0x279e15482da93cb 0xcc61988343048d 0xdea4f4c1e10b71 0x27ae0c8818d061e)) (q (w 0x36a387c7110e1d 0x37426c47118572 0x134c32685b493db 0x134c1d885c293df) (w 0x27ce34f86c693e3 0x279a4fac1e1043d 0x1aa433949f786a6 0x27ee07484d493f3)))))) (q (q (q (q (q (w 0x18ea4fec1a90739 0x192c16d49ff8c1a 0x7842f785b89403 0x22041db88789407) (w 0x281e18a839c940b 0x91a504c3770d9d 0xa9c4db46af8d5e 0xe7418a82c49417)) (q (w 0x283e2c084f6941b 0x166a508c5ef0441 0x1c140084a13890e 0x194426a47058e0e) (w 0x285633b85c28e0f 0xb2250bc3b709b1 0x5640c747078e0e 0x286e1db84089433))) (q (q (w 0x213a50ec10f05c1 0x218250fc847076e 0xe32510c869076e 0xad44294a238516) (w 0x275e4eb8232944b 0x8ca513c4910b35 0x193c16d474f8e9e 0x1e163c284309453)) (q (w 0x91a193c327048d 0x2412515c33d065a 0x1bac4854a2d8dc2 0x18442e24a2f8dc2) (w 0x28ce37586429463 0x1b1a51ac0d7057d 0x1bfc0084a378c96 0x1be444446ff8e02)))) (q (q (q (w 0x28e61bb86d68e03 0x182c3574a3b8ab6 0x28f61d884d28d5f 0x1b3a51fc15b0885) (w 0x12ec2744a418d4e 0x29164fb88d49487 0x2842523c2a905bd 0x158c2cb4a1183c2)) (q (w 0x292e04a80c29493 0x30a526c55b1251 0x12444e84a4f8542 0x29460ab80da93a3) (w 0x3a449340fb81f6 0x295604080be94a7 0x62a52bc50f138d 0x43c16f4a5982ae))) (q (q (w 0x297607482c694b7 0xe3a52fc4c509ed 0x250c3ca4a61852e 0x29522b6c56d0862) (w 0x9fc05549438122 0x29960cd859694c7 0x1f82193c333064d 0x14644a34a67835a)) (q (w 0x29a62be86cc928f 0x6440c7847d147d 0x137a51fc3ab1242 0x193c2db4a6b898a) (w 0x114431e4a6d8592 0x19342e944518c86 0x28c0624a6f89d2 0x4bc26684f894e3))))) (q (q (q (q (w 0x24041934a738d26 0xcdc1234327866a 0x15f436843298652 0x29de1d885ca94eb) (w 0x29e6311862512f1 0x107a53dc64d0bad 0x14bc0b14a7d8962 0x2a0630686ba94ff)) (q (w 0x2482541c5f310d1 0x1692490c84510a6 0x15dc2d24a85893e 0x127c2b985a4950f) (w 0x2a2e2fb88b49513 0x13a2546c0a30511 0xf7c2eb4a8f94f6 0x2a4e0ac83129523))) (q (q (w 0x1aea54ac3b1082d 0x1aec4804a978c22 0x2a6e1f284e89533 0x137a4c2c27b1309) (w 0xec42064a9d8212 0x1a1c2628a9c953f 0x1c3e38780109543 0x1032551c57509e9)) (q (w 0x28c0c84aa580ee 0xdd61ba8986954f 0x24a24c3c5a90ba9 0x18442e54aa98aea) (w 0x2ab637888889557 0xf94557c5a90bad 0x2ace05284849563 0x91a55ac6af0d9d)))) (q (q (q (w 0x12255bc3390656 0xec26f4ab98762 0x1b4431586ae9577 0x277c3ba4abd8daa) (w 0x172a4efc3c30862 0xdc43684abf8cce 0x1b52560c6af048e 0x23da369c6d30cbe)) (q (w 0x7da36ac8c3076e 0x298a01fc03f04c2 0x74401f4a6380c2 0x84e0e98212807f) (w 0xafa107c1d3041d 0x181c31742bf83aa 0xfee1d583fa8c5f 0x16aa1fcc3ab07f1))) (q (q (w 0xea41eb45ab875e 0xf761d483dc87af 0xf6a1ecc3a907b1 0x141c27d43db8752) (w 0x8360e9820c89f7 0x7da108c1d30421 0x7440f941f783a2 0x7e60e881f883e7)) (q (w 0x266a0fac1d103e9 0xc4451a499b8c0e 0x28d62828aa08623 0x183a4c2c1d11309) (w 0x734159460f8bfa 0x24560e889148567 0xf0a1e2c3a10789 0xe8c1f743c38742))))))) (q (q (q (q (q (q (w 0x189e2ff862687df 0x7a21e0c3a10781 0x141c4b141e98392 0x26f634189bc92c7) (w 0x2a724a1c1b91285 0x17845584a9d8d0e 0x26761d4899c9543 0x29e20d5c1ab147d)) (q (w 0x72432c4a3f8bfe 0x1c2e38580108cb3 0x42381c7030021 0x1d2c11940118e12) (w 0x1d2e3a682328e13 0xaca119c7510465 0x1d84159474d8ebe 0x1d463c084308567))) (q (q (w 0x10c23afc7830861 0x1e2421847618f0e 0x10c63c584308f03 0x1a923c1c7bb0d49) (w 0x1ef435247878f7e 0x1a963da86a48f13 0x1e923b4c7b70ed1 0x1edc384478b8f6e)) (q (w 0x1d463db87508e13 0x1d02352c7b70d49 0x1ee43cf47418f72 0x1c0e3dc87028f3f) (w 0x1d7a3a5c7b90e95 0x1ecc391475f8f72 0x1d0e3d987428e47 0x1d323bac7b30ee9)))) (q (q (q (w 0x1eb43a2474d8f66 0x1e963d687aa8e8b 0x423adc7ad0eb5 0x1eb411940118f5a) (w 0x1d863d687608467 0x1c9a38dc7990e35 0x1e643bb47278f32 0x1df63cc877c8eef)) (q (w 0x1c2a3c8c7990f21 0x1e643c0470b8f32 0x1d263b887488f03 0x9238bc7710e2d) (w 0x10e40124771914e 0xeb61d680248873 0x921d4c3a90049 0x229401247999026))) (q (q (w 0xe7e1cf80248f57 0x921d5c3ab0049 0x10d401243af875e 0x10fe21f8024886b) (w 0x923d6c89f0049 0x224c01247b3911e 0x1ede43b80248f6b 0x923dcc8af0049)) (q (w 0x225c01247bb9166 0x1efe42f80248f7b 0x92409c89b0049 0x1f3c0124845908a) (w 0x963f780248f9f 0x110a011c0230885 0x6422147ef902e 0x7e00f84428033))))) (q (q (q (q (w 0x1dc2221c8310fdd 0x75c2d547719062 0xc460ea83108b57 0x1eaa3ccc1c70f31) (w 0x20541cf47ab905e 0xebe0eb83ae873f 0x1eca3d6c82b0f59 0x207c3da47b39036)) (q (w 0x1ede40787b68f6b 0x1eea3dcc8390f71 0x208c3de47bb907a 0x1efe40587be8f7b) (w 0x21123f7c8271025 0x1f143e74813900e 0x963f280248f8b 0xb123e7c1e114d9))) (q (q (w 0x21160f0881792fe 0x275a42fc31f1001 0x77c43bc2ad0556 0x107a447c2cb058e) (w 0x12c4449c5f50796 0x7c01188aa912f 0x107a44dc8fd0032 0x227e2fa84b1079e)) (q (w 0x25e2452c0e909ad 0x16e42fe824f0896 0xf9442348a78b6e 0x23e41db88c4915f) (w 0x9ec14180bc9167 0x12fc25e89d494db 0x29e64cb82c693ab 0x2ac6100820713ad)))) (q (q (q (w 0x87a561c6a70da1 0x264a562c1d903f6 0x19a427c49938abe 0x2b261028986958f) (w 0x87a549c2b71525 0x36a565c1cb0392 0xae4566c4cd025a 0xb7207cc0f902ae)) (q (w 0x37426b4acf8562 0x2b4e2af859695a3 0x1a3c56ac5891585 0x2b663478ac295af) (w 0xd8e1b1836b10e5 0x2b6256dc0a50185 0x2b7636f858906d6 0x16a456fc2050bad))) (q (q (w 0x161c2c0889a95c3 0x1a4c09a84f715c7 0x2b9626285010a9a 0x6400f80230f6d) (w 0x2ba610182de95cf 0x241400c801f0f75 0x2bb61b5839c95d7 0x7240e785b71051)) (q (w 0x257e099895e95df 0x194a578c0a10f71 0x161c27a4af3855e 0x42e343810a95eb) (w 0x2bde09681331155 0x2be6135826d0d89 0x2bee1d283a109a5 0x190257ec6df12b9)))))) (q (q (q (q (q (w 0x13e257fc6c50c42 0x183a580c693026a 0x1124581c7510f3a 0x2c0a582c5fd049e) (w 0x2c1e1278b038bfa 0x9ac1348a0115f1 0x2bb63738aec9403 0x2c2614c87090ead)) (q (w 0x12543c6c7510f19 0x2c361ab82da9617 0x183a587c21505b5 0xabc5864b11849e) (w 0xf043878778961b 0x13da589c3a10062 0x2a3258ac4c50a02 0x1b6c4e94a8d86e6))) (q (q (w 0x2c661bb8ac2962f 0x18042db4b1b8db6 0x2c7e36d8ad8963b 0xb6a590c64f0bad) (w 0x7241104b2384d6 0x6cc5764b258396 0x2ca602a85d6964f 0x2cae1368269130d)) (q (w 0x174a596c5a90b6d 0x2cc62348b2f88da 0x1b42594c0531651 0x1a9c1bb868f0b12) (w 0x2cce444888b10b6 0x242a59ac4470781 0x16a42da4b378b12 0x1a044ec82d29673)))) (q (q (q (w 0x21c4379885a9677 0x22b43798874967b 0x2d0609a82e8967f 0x1d543d14b438d26) (w 0x1b0a5a2c5fd1622 0x1b0a5a3c6030bfe 0x1a8c3634b498c8e 0x222a5a6c34f1697)) (q (w 0x242a5a7c6db0de6 0x2d3e5a788890dce 0x2b525a8c3150715 0x1b0a56ac68f0db6) (w 0x17f458e4b5388ce 0x2d5602383a8963b 0x1eb25abc02f0441 0x2d6600c8023003e))) (q (q (w 0x88a5adc44709a5 0xc9a5aec2e903f6 0x1b1a193c3351072 0x7445aa4b5f8696) (w 0x2d862ad84f496ab 0x27ba573c88515cd 0x2d825b1c4470892 0xa8c3e44b6187be)) (q (w 0x2d9e150864096cb 0x16d25b4c2a30fc1 0x15625b5c5fd0c02 0x274a5b6c4df08aa) (w 0x18644ae4b6f8c52 0x1225b8c681067e 0x18845b34b7388aa 0x2dd60bc80c296cf))))) (q (q (q (q (w 0x2dde05284a30185 0x1f7a0a9c1530611 0xba2184c7c10aa2 0x8c1d54b7983f6) (w 0x2af414f839c96f7 0x2df6373836b0352 0xb9e36b82e709f9 0x2dfe14682910ea5)) (q (w 0x2dc25c0c3550719 0x7c3de4b838db6 0x2e1646e80230032 0xe325c3c48d0b35) (w 0x4dc27c4b8986a2 0x1b425c5c69307ea 0x1a9c36d8b7106ea 0x2e3e18c838a971b))) (q (q (w 0x25e25c8c4b909a5 0x12f42694b93969a 0x154c29f889a972b 0x2bdc57184f4972f) (w 0x1b9c1b08abc9733 0xa6c1b08ab49737 0x16e255ac6e7053e 0x24742794b9d8b52)) (q (w 0xa8c0d9839c973f 0x2b2423585d68367 0x2e8610285a90bc6 0x226a5d1c3df09e9) (w 0xf6a5d2c49b094e 0x1aea5d3c4df08aa 0xa145604ba98d56 0x2dc65b88ad913a6)))) (q (q (q (w 0x27645d5c6190d75 0xec42044bad848e 0x2d525d8c4df175f 0xde455e4bb3803e) (w 0x2a4654884fc976b 0x2ede2b2855f0f01 0x1e125c4c28d1711 0x26da5dcc5650abe)) (q (w 0x12242cc4bbb8c96 0x2efe15782da977b 0x2bae482802315d5 0x22c25e0c58911a9) (w 0x161c5734bc38b12 0x178c5704bc58b02 0x2f2636c895c978f 0x91a5e5c48f0b35))) (q (q (w 0x24125e6c29f0536 0x2f3e303860b0d9a 0x2f4608783df09f9 0x2dee1f883f516f5) (w 0x13ca5e9c4c50215 0x110a5eac3f10b0e 0xebc1d581d513f2 0x12d4041841c93f3)) (q (w 0x72c0e689b697af 0x1f425a841c97b3 0x16ae30485aa97b7 0x2f7620e803b0829) (w 0x2f225efc205043d 0x287427a4be188b6 0xf242548416943b 0xc5454043c98106)))))))) (q (q (q (q (q (q (q (w 0xfd409b84f49503 0x18ac1bc86ce97c7 0x272e34489ca97cb 0xb4a5f3c2b905a5) (w 0x2cac1c64be989ba 0x2cbe1f18b2e97d7 0x1b5a5f6cafb1121 0x2cc42cc4bef8b12)) (q (w 0x2fc602b83ee9663 0x174a2e6c3510b99 0x2cc6598846708c6 0xe8c1d084071119) (w 0x31401a80c297e7 0x2fde2bf84f297eb 0x2725fcc47b07f1 0xd606180c5006a))) (q (q (w 0x16925fdc09d018d 0x2aa5fec57b0932 0xa0e0c7818d0506 0xf422e817f0139) (w 0x5fe05f80c504ba 0x29025ffc67909bd 0x17c1fc4c018d22 0x142409189569807)) (q (w 0x3016309864492af 0x301e2d4860d0b69 0x842604c12909ed 0x2902605c0690502) (w 0x156c2c94c0d8dbe 0x304603f83ac981f 0x304e27b847907f1 0x156c4af4c1589f2)))) (q (q (q (w 0x1bfc3b983c2982f 0x29ee53d890c8ee7 0x13e260cc4bb1219 0xedc2dc4c1b898a) (w 0x307e13c8210983b 0x165a09bc1371835 0x12c42d24c218aba 0x1352283c5071847)) (q (w 0x73416d45278a4e 0x81416f4c258396 0x30a6068839e984f 0xe9c1d185dd15bd) (w 0x30b637088b09857 0x22b2617c9c51161 0x158c5324c318dd6 0x30d631586d29867))) (q (q (w 0x1b4c61bc2870321 0x30a60838c289873 0x223261dc9c51129 0x30fe44e8c3d8796) (w 0xd3412582330f05 0xb141c7835106a6 0x204418f819b0716 0x3106154842d1142)) (q (w 0x184444e85eb0b69 0x310e1d383a10c1a 0x176a44fc085113d 0xe9c21483a30c4e) (w 0x22c19081708bb7 0x1e0c390823301e2 0xb5c3298c410d4a 0x20441d283a309d2))))) (q (q (q (q (w 0xe9c00780051142 0xd341a98351085a 0x66c2a887ec8117 0x1e0c3d285da82e3) (w 0x13a416b82d90ca6 0xe8c1a88353069a 0x10b621683a7074a 0x5ca2edc5ed0b71)) (q (w 0x1c6c393808d01e2 0x22844088b7f052e 0xc64211800f000a 0x9342a887ed063e) (w 0x13440a7838b071a 0xe941d189c48d4b 0x1a963528bec8e4f 0x21d45f68171085a))) (q (q (w 0x22b2216c8ad10ba 0xc0457946a58d4a 0x24aa3c1c3a7074a 0x2fb2579c4c50a0a) (w 0x3fc040814d0a0a 0x1fb43e68157073e 0x48c0ca819b033a 0x2f0c58f88ac988b)) (q (w 0x1a941a583531162 0x225443a8899188a 0xe9415486528d4b 0x10b43524bc3874e) (w 0x13a2216c85d1132 0x1022352c3a50746 0xe8c0368c458be2 0x15e43694c478742)))) (q (q (q (w 0x641cf4c498c52 0x1b944cc4c4b8046 0x313e2a188ac989b 0x3a44d0442d885a) (w 0x2fb2629c2a918a3 0x314c421442d885a 0x169423b819098ab 0x2a5e33e8a9698af)) (q (w 0x5340428c471119 0x311262cc39f035e 0x2bd2622c3a10746 0x22b42a6802316f6) (w 0x20540368c45111a 0x176a00ac0151146 0x176e1d383a103c2 0xf2c44680771889))) (q (q (w 0x176c44e868309be 0x540a681c10f9a 0xe7c06a84c51086 0x30a434184df07aa) (w 0x565f684c505e6 0x5462dc5db1139 0x10b429782f31086 0x317613181f2802b)) (q (w 0x1b426f8c451879 0x6bc62c814d01b2 0x13a444e810f0d06 0x30a41d283a30bb6) (w 0x5444a82f31086 0x174a00ac42d17da 0x1b9c3698c298c42 0x27142ad88b106d6)))))) (q (q (q (q (q (w 0x225444685f109ca 0x144c28285171132 0xe941d18bed002a 0x225200ac42d074e) (w 0x55c3f6442d89d2 0xe8c56f4c3d81d2 0xf2c26f4c59874e 0x31862be86d298bf)) (q (w 0x318e314858b0da5 0x194a632c3390d75 0x319e1d383a50d3e 0x2b045f0858b0031) (w 0x58c11c823f061a 0x1a2433a88a3102a 0xc7c1c5423f8db2 0x41c5aa82d31086))) (q (q (w 0x131461d4b55873e 0x22c41a98b5517fe 0x58c11f819b061a 0x41c28c85510fda) (w 0xe941d185431132 0x229211fc39f0cea 0x210a5aac3a1074a 0x1fb45aa8be185ee)) (q (w 0x30ee3538be496ab 0x2fb2634c3530711 0x544548875047e 0xc4211fc85d0a5e) (w 0x54454823f05ee 0x8fe00a88a905f2 0x13e2188c4a10b49 0x13da635c4f708f2)))) (q (q (q (w 0x31aa636c68b0a06 0x36445180230a1e 0x2fb2637c68b01aa 0x30ba637cc6f0a9a) (w 0x151c22d88991792 0x31c633a83a50746 0x272a639c1ad1351 0x16ec2d54c758bee)) (q (w 0x1b645e486730d3a 0xe8c4e288b10d12 0x35c06c8675074a 0x224417b8c548b77) (w 0x22642a585430fda 0x14642ab45bb8b76 0x147c63885bb02ae 0x21d463788950b76))) (q (q (w 0x2f0c5f045bb85f2 0x31562a6889097c3 0x16ee2dd869f17c1 0x22625f0c7271161) (w 0x2242637c5430e4e 0xaa418a8c6f14ba 0x16aa637c2f71086 0x14644a384df0b7a)) (q (w 0x1a9c3398a5d1122 0x31bc45886890db2 0x1fb417b88430552 0x364068867502ae) (w 0x3152068c31501ae 0x11e4011815716aa 0x1a2c28784f709f2 0x36445180d1112a))))) (q (q (q (q (w 0xe2a068c5bb01aa 0x34411f40d586a6 0x54454852f10ba 0x34622a84de802b) (w 0x22b206bc5e918b1 0xa5c1c64015802a 0x16ae3528894847f 0x16ee279806709ed)) (q (w 0x13d22decc2b10b9 0x1a72099c13307ee 0x1a2c4e34b558a1e 0x19d452b49c78cea) (w 0x295e2de868b115a 0x13e2618cc310d39 0x19d44564c5580ca 0x30b63938c2c98df))) (q (q (w 0xc3c0d8811f0321 0x7c0b1857b014e 0x2bec44885410a8a 0x226400d88a30a5e) (w 0x8144e64c71802a 0x1a743448be0939b 0x22b42fb8be18cea 0x14846388a57112a)) (q (w 0x35e06b888c98ef 0x31c4616885d18ee 0x252252bca57112a 0x644062825d061e) (w 0x1f340d680a1017e 0x1024243849100da 0x228c40a83a317e6 0x9762f8888d0742)))) (q (q (q (w 0x1a94272810f0ab6 0x30bc44683a50746 0x22b2352c3a50746 0x22c1c649498db6) (w 0x1c9c4a488b08117 0x30b63418c5e97e7 0x305e2808c170b2d 0x232617c587003d)) (q (w 0x22342cd81730922 0x1c6c18f80f1182e 0x93411987530e4a 0xe341c58a010f06) (w 0x3c00288a11022 0x22441a9814f0846 0x2bec44885510fda 0x15445f64005912a))) (q (q (w 0x1bf4002819b0fda 0x236458858f06fa 0xe841d28ad10299 0x13d42988c2e81e3) (w 0x5320b9c3f50a9a 0x23459f439b8736 0x5ce0938172811b 0x545f989490119)) (q (w 0x29fa046c85d14ae 0x223462186bb061a 0x22b433f855102e6 0xbcc4218bc30d3e) (w 0x2fb400d88a30a0a 0x22b40b8800482e7 0x2bcc458400589c2 0x2fb40b98875000a))))))) (q (q (q (q (q (q (w 0x217452b88a9002a 0xd2c61a4005811a 0x1fc12e888c811b 0x29c00f4171823e) (w 0xdac0c8852f0a9a 0xb1c18f88ad10ea 0x40c42187ed0552 0x228c0a680dd0212)) (q (w 0xa5c0454173823e 0x6b443a87ed0f9a 0x5cc0ca81af034a 0x22c40b88891029e) (w 0xe8c272855b138a 0x145c352408b874a 0x225457d88910116 0x295c4548015000a))) (q (q (w 0x121c2c9400590ba 0x142a18898802b 0x19a42dd400597da 0x3744d1408b8cbe) (w 0x43c09385aa82e3 0x534179810c82e7 0x12941e3841684bb 0x1600288ac8847)) (q (w 0x36a2d5c5f501ad 0x47407a82b9099a 0x13ec4c7801e8d4b 0x1aae3558bcc8e37) (w 0x2ea23c1c01f1895 0x313c5f648118c22 0x1e0e45187829143 0x4ca4a4c27b0c81)))) (q (q (q (w 0x108c38d498f8ae6 0x108e03f812707ea 0x30b238dc0dd0299 0xe8c2044a018992) (w 0x18444564a578742 0x11cc23a86d294ff 0x2ea60e285a495a3 0x16ea5f9c35305b9)) (q (w 0x3dc1cf45bb8996 0x30be1a5818e982f 0x17dc3458c6f1861 0x2f8444c4c318a16) (w 0x30c444a85f71142 0x35c45685210dd6 0x25c06340d790ba 0xd0454b4be1895e))) (q (q (w 0x126c3214c318d4e 0x317e39187649897 0x2dc261dc6db1875 0xf2c20a4b718db6) (w 0x31be1f8849b0bea 0x25bc2d581d90b8d 0x28d426f884301ba 0x31c6262850510ba)) (q (w 0xa6c63bc62d0c79 0x21d459f8a97156e 0xaa45e18c671882 0x228444c88a3102a) (w 0x21d25e1c85d0c22 0x13d4179855b14ca 0x210c352843902e6 0x226400288151786))))) (q (q (q (q (w 0x16ac42e41739142 0x2f0e0cd89ce8b57 0x1a941458b3f1086 0x11c41cf863f0c76) (w 0x16ac0b983f708f6 0x143088c7107aa 0x1fb433f88a11132 0x14ec3c185050aa2)) (q (w 0x66c4da41738a9a 0xa2c36d8b3f1162 0x2234621863f0c76 0x21741f8847b08e2) (w 0x35c45488a11132 0x22a42f58c588b57 0xe7a4dac85d01ae 0x176c4218bdd0d4a))) (q (q (w 0x223424d841d00fe 0x22a400285ab136a 0x5cc44e8c2b01ae 0x14ec3c1885d0a0a) (w 0x162a887ed0a9a 0x5ce36d86290c75 0x271420388b1090e 0xe8c2f58c430b57)) (q (w 0x228444c83a1074a 0x16aa42ec0d71152 0x22641d083a50746 0x217444e86111142) (w 0x16f406b88a90be2 0xe460b8c2c8b57 0x105420f866d07e6 0x145c1e585c30b8e)))) (q (q (q (w 0x35c2f688a887e7 0x19fc30883f281af 0x5cc45843f38936 0x35c2da89c50c1a) (w 0x223424d83f3113a 0xe941d185bd0b56 0x228444c83a70742 0x5ce0cd838a81af)) (q (w 0xfce052817f18e5 0x1e0c00280d71129 0x10e2002c54d0a76 0x1445640d780fe) (w 0x16ae5688640800b 0xe9400284d31121 0x35c20d40058742 0x20545bd878314e6))) (q (q (w 0x283a06bc0051146 0x1a4c06b85bd8996 0xba206bc0050252 0x26fc06b485d8696) (w 0xe341a58b5c81af 0x2262450c297033a 0xbbc43a88a112ae 0xe7c15e84cd0bce)) (q (w 0x1b4043807f0f9a 0xbc4454812901ae 0x13da06bc0050d26 0x1a4c2de48a18996) (w 0x1e0a507c005136b 0x106c2388a0f094e 0x140948085083e 0x4a44da40d781ae)))))) (q (q (q (q (q (w 0x11cc27a49b5800a 0x4a44da878308e2 0x250c3f649b5800a 0x311403b88a50f9a) (w 0x22441cf81f11086 0x13341fb847d0b92 0x13d432d866d098a 0x4a41d083a509ee)) (q (w 0x1434982f11152 0x170a1fbc0d7111a 0x13e432d866d14fe 0x1a4c09483f708f2) (w 0x6542cb43f7800a 0x1e0a53fc0f1141f 0x4a44da83f70b7a 0x22b21fbc0050d26))) (q (q (w 0x19b42e149b58a9a 0x13dc309865b15a3 0x26d44488a7f0ab6 0x14349812907ee) (w 0x70c03b87cc94ff 0x29fc44c8a5701e2 0x17c41fb89b51122 0x1417888a90252)) (q (w 0x223462380d7111a 0x1417888a901ae 0x172462e85c281af 0x135a078c65b0cda) (w 0x36c1d083a5187a 0xaf4500889101e2 0x2234042807f073e 0x1b40a1813d188a)))) (q (q (q (w 0xbc445482ed1086 0x6943f640db800a 0x374074810f029a 0xe941d184d709d2) (w 0x2f0c44c43f78742 0x179c2eb8543042a 0xe9c1d182cb115a 0x40c06e87ed063e)) (q (w 0xfdc448868309be 0x210c17888a901b6 0x14177887505da 0x15624dac0d7112a) (w 0xdd40d286d10d6a 0x313c44c89c51162 0x1394087855b029a 0x41c0f7845b09d2))) (q (q (w 0x131c07885c90b86 0x26d433186690cda 0x36c1fb88910d06 0x20541d182ed1086) (w 0x225400283a51146 0x3dc50040d781ae 0xfde2fa888c81b7 0x10b24dac5f501ad)) (q (w 0xe941d1810f0252 0xb2c10b85d6885b 0x37408187ed063e 0x1dc3e681ad029a) (w 0x26d44468c4500da 0x35c2ee83a70746 0xbb442182ef10ea 0x1f3600282f11152))))) (q (q (q (q (w 0x5340368c4507ed 0x1fb426b80dd034a 0xe943e68891114a 0xbb442180d70742) (w 0x10b400282f11152 0xbc445440d7800a 0x1f3634982e887ef 0x21d2452c2ed1085)) (q (w 0x9c4313487585de 0x1cb43d285d70ba6 0x10a41d184e9022a 0xe9c007800b074a) (w 0x27142f2800505aa 0x144c2828899112a 0xe941d18afb1122 0x3e3488a388017))) (q (q (w 0x22c42ad86210d4e 0x271427285d3115a 0x141d383a50746 0x143444c88950bce) (w 0x35c005888d0a3a 0x22a2005c00507ee 0xbb417888430bb6 0x2e005889d000a)) (q (w 0x2c6a06bc69314bd 0x156c45884298d22 0xe941d184e5138a 0x141444c8895000a) (w 0x30a436b47a58a26 0x165c1c5855b0696 0x15443f6819b063e 0xe9c1d186910d4e)))) (q (q (q (w 0x22b46278899000a 0x1e0c1e88c5a874f 0x131427b85810b0e 0x22c44e288950d26) (w 0x141d283a3074e 0x1e9462788990016 0x21d400288a5115a 0xe8e00283f7000a)) (q (w 0x22a42f685f1187d 0x2c00283a305e2 0x2902005c005085a 0x1b321d1c6910c42) (w 0x15e45b743a78aea 0x10b6183838887ef 0x1712005c00b17d9 0xc1c1c547838c2a))) (q (q (w 0x1a441bb82e88f4b 0x20e04184168fdb 0x10545ee845707b9 0x6401187b488af) (w 0x2a4a43ac8cf003e 0x4143da488d86e2 0x32c4eb48a581ea 0xb6c2e682df069a)) (q (w 0x26d61f589e28b9b 0xf7602284dd07b9 0x13761ab835912f1 0x1faa4f1c04703e5) (w 0x12745594a018682 0x38c075870e9473 0x132407e871094af 0x29fe187816294bf))))))))) (q (q (q (q (q (q (q (q (w 0x2a4e24c84a5003d 0xb1a559c3751801 0x132c5fb487790ee 0x47c4c04afb8d1e) (w 0x2c6e53f818c9303 0x2d76094850909e9 0x2ba230fc61f0b95 0x1d4c3858b6f8226)) (q (w 0xb7c02b84e89787 0x158c4cf4bdd8226 0x1b8441d499f86a6 0x2fde4db883a97db) (w 0x2022600c5631225 0x7340e582f1136e 0x2fb65f686f9101a 0x30260bc3e50bad))) (q (q (w 0x305a0bec0c502fa 0x2a7260bc1cf0396 0x143440c4c2b8a32 0x2f4e2808bd2987b) (w 0x1e4313878b0e25 0x17542eb829708d6 0x73c0e48c1c8f17 0x183c3cf8714987f)) (q (w 0x16e461f844b00f2 0x24001882915de 0x1c5611481cf0392 0x1e2a085c5170215) (w 0x1e2e5658221182e 0x3123cfc4bb09a5 0x20da577c4b70386 0x185c4ae4c418de6)))) (q (q (q (w 0xbb45ec88089887 0x311e0368b24988b 0x6400f80230f31 0x313e2f48c168f33) (w 0x316626285011859 0x20843c5c5e70f15 0x26dc1a5883b15ae 0x72c179880d184a)) (q (w 0x7240048003039a 0xbdc419822d039e 0x1e2a62dc2ed1012 0x72400480030396) (w 0x1f0a116c22d039e 0x121c25a8599033a 0x3116622883a8f17 0x311262ec6f318b5))) (q (q (w 0x316c62e880d0db6 0x316e2ad86d2988b 0x19a427e4c5d8c42 0x1e62638c6d718cf) (w 0x31e641685810b0e 0x17dc40c85dd182d 0x31166228836982f 0x164a63dc10f09f9)) (q (w 0xa2c5654c7d87fe 0x312e3148c4a98ff 0x30fa640c9f71075 0x3a43f14c838bd6) (w 0x3114402854b09aa 0x8b2642c4bb106e 0x1e1a116c9130ac6 0x242b1855d1306))))) (q (q (q (q (w 0x1c52004c231001a 0x17d45928acb052e 0x1e2c1ef84190bba 0x148c116800909ca) (w 0x12ec26884e1029a 0x1f0a004c833104a 0x17c414b8819010e 0x240368221043a)) (q (w 0xbbc4068121147a 0x73c32981cb05aa 0x20cc64284bb0392 0x31fc1ce4009839a) (w 0x30941a586f30bce 0x20dc004880905f6 0x20140e482c5062a 0x260e68833188a))) (q (q (w 0x20140e481cd0591 0x2406e821d988a 0x12ec4fd87e3034a 0x20a2004cc45100a) (w 0x22116c5ed152e 0x1a24640471585f2 0x313c40c85210d3a 0x203400486750396)) (q (w 0x20dc62288050e2a 0x202238ac009182e 0x1bac004871505e2 0x1f8a004c8370012) (w 0x202238ac31f0aa2 0x72c346868917ee 0x251c17c880d039a 0x20dc3758009103a)))) (q (q (q (w 0x5340d7880c8d1b 0x43c036837f01ba 0x2c9456582c9058a 0x7340e58c2505be) (w 0x177462288050392 0x146434682f11012 0x2832346c009103a 0x20140e481cd035e)) (q (w 0xb123c3c34b188a 0xa2c3c3880d06fe 0x311440281c9039a 0x20123c3cc251596) (w 0xb143c5cc450e2a 0x2440e88370392 0x260e0e68c45100a 0x8b2506c62b156d))) (q (q (w 0xb1418a839d0d56 0x72441681c70f0e 0x30941a58c45100a 0x7344c1880d035e) (w 0x8b63468833106e 0x20344fb86db1075 0x20dc0e5822d1882 0x2032116cc45100a)) (q (w 0x2440e82ef0f16 0x317c0774009906e 0x8a40068003064a 0x2416240038462) (w 0x311440281c9039a 0x20da004c22d1012 0x17bc61f400d8cea 0x17dc41488190453)))))) (q (q (q (q (q (w 0x1a2c287869d0be6 0x2fb400680091042 0xb1438a8836801b 0x311440281c9039a) (w 0x2032006c00d103a 0x1e62006c00d05f2 0xb7c404422d905a 0x7340e5810f0252)) (q (w 0x18ba118c0091042 0x1a3631e864508ea 0x1aae0d78c470299 0x1aaa38ac61715f9) (w 0x37400688330bce 0x179c11046ab843a 0x3740e5814d00da 0x3441981c9043a))) (q (q (w 0xb1418f87e3034a 0x311440281c9039a 0x1aae11886ab101a 0x154c3c3c04707b1) (w 0x1e2e33e85c50b86 0xa2c1bf89fd1019 0x1e2a1bfc34b062a 0xb1418a8a970cce)) (q (w 0x184410e80e90fc6 0x207440c8c831052 0x73435585050a1a 0x20cc00488210392) (w 0x1aae6228805001a 0x279c41d834b15b1 0x2441081cb17b2 0x175a3c5cc45100a)))) (q (q (q (w 0x73c0e582311746 0x1aac2ee80091042 0x1f8c19d8a968f33 0x203464180e91052) (w 0x1a4c404878b043a 0x208462288050cbe 0x20ee00688330012 0x20440dd8bcd0739)) (q (w 0xc5441487e30cfa 0xb14114834b01d2 0x1e2c4068c250592 0x72441681c7039a) (w 0x141440e8c45100a 0x20843cc850d1032 0x19a454841c78012 0x8a418a8829152e))) (q (q (w 0x71c4048129058a 0x73c0e481cd0396 0x1aac2ee8c45100a 0x207428688191076) (w 0x1e6400488210a0a 0x70c25b85a4838f 0x1f8c2a98c78839f 0x20846228805063e)) (q (w 0x87a114c1c70012 0x72c07487e306fe 0xb1416486ab0bba 0x73462288050392) (w 0xc0b7859686ff 0xbbc4048c2506fe 0x71c2ad8229101a 0x72441b82c50592))))) (q (q (q (q (w 0xe0e68c45100a 0x71c00185771049 0xe0048821106e 0x8b20e3c62113fd) (w 0x31c29f80a5012e 0x1f0c2cd8487018a 0x87c03b828b070a 0x20940a4814b164a)) (q (w 0xb140e580e90fc6 0x203410e81cd0392 0x142462288050de6 0x2084282881d0006) (w 0x3441985f10012 0x244108c3d106e 0x342f388328013 0x1f8c0dc87c2801b))) (q (q (w 0x534406831f052e 0x87c00482310736 0x2c9403682c50396 0x73400182c901ba) (w 0x340e48c45100a 0x2622a83dc8007 0x31b2006c6751791 0x42445241c9898a)) (q (w 0x36e28b80da8397 0x2aba0e6c511112d 0x177c4c3421d8bbe 0x8b61518b268453) (w 0x4da118c67d1021 0x147444f41378d26 0xe6e36d8c3086ff 0x2cb21eec50118dd)))) (q (q (q (w 0x143421145118bbe 0x1aae3488b8c8847 0x2b223c5c6811759 0x1a4c17347998bc6) (w 0x1f0e3478b7085cf 0x134a3f1c1e112dd 0x1234244807113aa 0xc07584070812)) (q (w 0x164c24689d4900b 0xfa427e855b09a6 0x3ac40283df07c6 0x16a44f448058006) (w 0x20360118bb29013 0x275a408c5df1011 0x9ac17e80cb1652 0xb7c10f82c9058a))) (q (q (w 0xc10282a913ce 0x87c12682c49033 0x206610282a91032 0xaa440c80290591) (w 0x88440cc2d5000a 0x16a410285e3103b 0x1e642ff882183c2 0x1e642ff8818904b)) (q (w 0x16a410285e30442 0x1ea63d486269033 0x2782414c1e70591 0xc3b9482d8976) (w 0x20ce36e89d28ee7 0x20de30c82a10c89 0x1faa41dcc3b1581 0x121c20548978a96))))))) (q (q (q (q (q (q (w 0x22961028aa0913f 0x260e2e284550f0d 0xb6a4ebc6911631 0x175217fc2fd05fe) (w 0x9b413589e99452 0x11c2df83da93ff 0xf942e945bf81a2 0x2d62557c5a91523)) (q (w 0x14dc2a38ac991e6 0x193426a4acb87ee 0x2c66176887095b3 0x4743dd4b2590ae) (w 0x4c0864b27824e 0x1e542b54b598036 0x132c27e4b718ebe 0x6940b14b8d8d1e))) (q (q (w 0xb7a5d1c1910326 0x2ece0888bad8562 0xc37f872101d9 0x2504232840a9793) (w 0x92c0f4494187c2 0x2fb639f81e897b3 0x1f125fbc1990b35 0x1f6c00f80190046)) (q (w 0x309636c89d2982f 0x30c608881131791 0x30f6347857509f9 0xb7416d8053022d) (w 0x16c02f84f4987f 0x20e1e680829883 0x311635085670d85 0x1b12623c1b50319)))) (q (q (q (w 0x15a44bc491f923e 0x275a627c0030ace 0xc51f4c5f8dba 0x223e001888e947f) (w 0x229a558c0031561 0xc37f48a78006 0x4600180108dff 0x2752381c0030e05)) (q (w 0xc38749d58006 0x1c1600187048e1f 0x1d4a385c0030e15 0xc3aa47538006) (w 0x1d3e001874e8eab 0x1d2a384c0030e11 0xc119474b8006 0x2e4e0018b928467))) (q (q (w 0x2dfa4bcc00312f1 0xc5844b7f8006 0x2c4e0018b129613 0x17325a2c0031689) (w 0xc26e45cd8006 0x21de001887689bb 0x2f0a52bc00314ad 0x141446f40038006)) (q (w 0x143c4634bc38a32 0x31be2fa89bc98db 0x25e263cc3e90bad 0x31b214acb0b052a) (w 0x2362636c6951786 0x12443ef4c7f83c2 0x120c0604c819186 0x320e30c82610c7e))))) (q (q (q (q (w 0x20242db844b0c1d 0x18fa642c1e10b52 0x1c4a643c26304b2 0x1a2461247138dfe) (w 0x6400f87ee984b 0x18ea644c8e90046 0x10c2645c617094e 0xd345bf4c8d8e1e)) (q (w 0x1752647c38b071e 0x13da648c2df0c9e 0x4be2668693025e 0x324e35d86a90aad) (w 0x303264ac1e10591 0x14cc0b14a0d941a 0x31040a640d981b2 0x4a406b4533824e))) (q (q (w 0x30361fc84f481af 0xb124b2c70312c9 0x14344d44c9783ca 0x32660658bc89353) (w 0x326e2b0855d0f09 0x64575868f179d 0x327e1d98c8c993b 0x3286164864f1405)) (q (w 0x181430384b10c75 0x182c33e86ba9947 0x1e1c2e24ca58c0a 0x182430284370b86) (w 0x329e2e388f28f0f 0x25ba654c0770449 0x1a0435d4cab81ba 0xb6a656c6050c16)))) (q (q (q (w 0x8141114caf840a 0x32ce1548cae9963 0x23cc65acca51201 0x1a0c2e14cb793c2) (w 0x32e630486050796 0x28542e282f513c5 0x181411d86770be6 0x76453b42f58c12)) (q (w 0x18243028225081a 0x22fc03b849114ef 0x328c2aa4cbb8796 0x329422084370f0e) (w 0x32f6177886c9947 0x1dc1118cbf840a 0x305c65185f5117e 0x328e21b8441087a))) (q (q (w 0x17d40ec8ca9117d 0x181414585c30b96 0x10f41518c170c12 0x1dc2654c4370882) (w 0x2e1427f813714e6 0x8141ef83e510da 0x10f421b82230812 0x23a445f80770882)) (q (w 0xec465d83cb07aa 0xe641cb8ca31952 0x10f41518c170516 0x23f42f384370882) (w 0x19f448042f585ea 0xbd647982f50733 0x214a27fc60718c1 0x3dc3b84ca385e6)))))) (q (q (q (q (q (w 0x32ee10289f49953 0xa2c0f08cbf043d 0xbd665182f50bc6 0x1ff2651c3e5080d) (w 0xf6a65fc9010aa2 0xc9c6564cc18076 0x170a193c9010482 0x8ec4f1c5c513c6)) (q (w 0x233a661c6090c0a 0x4442734cc581c6 0x19c0318ba2998f 0x1845d14cc98036) (w 0x2402032c01b00ca 0x12dc31d8ccb8de2 0xec41db8ca6999b 0xbb44294ca78c0a))) (q (q (w 0x181c3058a3a999f 0x64c0d381629477 0x3cc1d541938322 0x33460dc814d01fe) (w 0x334e3fe83411201 0x1ff266aca3705b5 0x152c3fe4cd78202 0x32a60838ca899b3)) (q (w 0x233a65fc31f197d 0x228c5814cdb8f3e 0xd4c5f7890499bb 0x338627182e099bf) (w 0xd2c66f4ce3843a 0x16da66fc6070c16 0x2412672c25104ae 0x337e66f83530d1e)))) (q (q (q (w 0x181c305868f074d 0xc5c18e8754874f 0x33a61b4890c99cf 0x107265dc5e31975) (w 0xbdc4294ceb810e 0xa2c4798ced9976 0x19dc17b8cc299df 0xab45584cef99de)) (q (w 0xbc44364cf18556 0x2c844db4cef99de 0x1a4c4ab4cf3840a 0x1c3c3bf4cf5898a) (w 0x2f6c1d44cf787de 0x29ce20a8bd714e6 0x23a25ebc0870831 0xa943028607199a))) (q (q (w 0x2f6e17a82410476 0x271410e84c31561 0x21b2666c8a30bf6 0x1ac0878131133e) (w 0x1d3a098c07d0142 0x2ac438289870c4a 0x4c41f687710192 0x7740f18ccd07be)) (q (w 0xf3447985a90b72 0xa9445185fb1972 0x158c5a682410476 0x2f6c67788fd0bce) (w 0x336c1d882f5110a 0x12d45eb41318762 0xbd4120823b054a 0x64a098c8dd0262))))) (q (q (q (q (w 0x6c05083690696 0xf7c1fd8067138a 0x23742c685630262 0xa94220843d048a) (w 0xbd435e82410476 0x1f32098cbdb0b1e 0x64e1a589cf144a 0x6540d3838d0ffa)) (q (w 0x4d417a88850516 0x66c0c9838c933f 0x64e17a88850516 0x3fc53983f50ee1) (w 0x1ff44d4850d01e6 0x21b409a899f0326 0x23f42f3883119e6 0x12d45ed888519de))) (q (q (w 0x90417a823b054a 0x143467541938262 0x4c40c983df144b 0x90411d82a5096a) (w 0xedc404413185ea 0x32fc47988cf0327 0x197415a88531986 0xe341a587cd14e7)) (q (w 0x22fc1458123071e 0x33bc47e85e70262 0x23ca5ebc2f5110a 0x330c1628cb983c2) (w 0xa9c32e82b510a6 0x33361a583810f9a 0x29ce17a8a731109 0x64c479867d0f0d)))) (q (q (q (w 0x214c65f8901119e 0x2f5c666838905da 0x4c445f828b0246 0x221467788fd0bce) (w 0x1c0c4b4478785ea 0x1c403a82b117af 0xd4c65882e1136e 0x13843c3886d040a)) (q (w 0x179c09888bf1146 0xbd44428cef11fa 0x77c11247878516 0xbb403a8853199b) (w 0x336e43688a312ca 0x33cc32684c31652 0x158c1f2890d09d6 0x4c445f878711ba))) (q (q (w 0x33bc47e85e717b6 0x4c617a88850516 0x19744298cc31971 0x214a3c3c2e905da) (w 0xbb41538a73058a 0xddc090878705d2 0x4c448286910bce 0x12dc372863a8f0f)) (q (w 0x23ca539c6050c0e 0x1a3c2e288dd1542 0x2f6e30486050caa 0x175c38183e512d1) (w 0xb8416d864f0562 0x25a643688a30696 0x237253dc3e514f5 0x1b5c2ad8a7b0b12)))))))) (q (q (q (q (q (q (q (w 0x1c403a8bdb12d2 0x81410f822303b2 0x181c305878710da 0x4c448285e70516) (w 0x1ff408089a88f0f 0x6540cd8853021e 0x337c1c689e705c2 0x2f6e17a88850516)) (q (w 0x2a3a389c71300f1 0x1c4c547c3ed0226 0x228c5ed88dd1766 0x2f6e01588bf015a) (w 0x18ec65cc6db1201 0x181c3c388bf096a 0xa9409889050c0a 0x1e1e120823b05ea))) (q (q (w 0x182c3448c0f0d99 0x1b8431d84870c0e 0x1e1c47e86070c0a 0x4c44828a7311d2) (w 0xbd4120823b054a 0x1c403a89688263 0xddc43682051962 0x81453d47878516)) (q (w 0x156c46e886d12d3 0x1b3c369868f0d22 0x1e1c539c6070c16 0x87a3c3c1310bba) (w 0x21b41028cb117b6 0xa94145869117b7 0x303e17a82410476 0x303c367837717b5)))) (q (q (q (w 0x182c11d82a50f0e 0xbd414582410c0e 0x335a3c3c1310bba 0x3cc3b84bdb8336) (w 0x4c431b8786981f 0x335e31b81308f0f 0xa2c1c483151969 0x318265ac2f5110a)) (q (w 0xb6a675c6070696 0x33e61028cef9642 0x19ca67dcceb10da 0x12ec467868305c6) (w 0x182430584e50972 0x33ec34886cd0ab6 0x13fc1f286070c16 0x17d445f83a711ba))) (q (q (w 0x23a466b81310bba 0x43c38d44ff8f0e 0x1c6e25d891309aa 0x17e431c851d1331) (w 0x23a466b81310d2a 0x29a227fc4ff0f0e 0x335c27f88fd0d12 0x181c305878711d2)) (q (w 0xbc4676886c89ff 0x4c42f988f30516 0x29a609184f48f0f 0x335266bc3531445) (w 0x32d42fc4ced8ab6 0xf7c2ad84f50a1a 0x81431b8cf319aa 0x4c42ee83530246))))) (q (q (q (q (w 0x241417a88850f0e 0x2a5c4804cb589fe 0x18dc305850d0bf2 0xa2c1c483150262) (w 0x33ee17a88850f0e 0x2e2c27c841319a1 0x1aec652865b0bf2 0x23a40cd87fd1202)) (q (w 0x182c09a8cfb150e 0x21b434986051062 0x18e431b82a5196a 0x65409882410476) (w 0xa2c1c48315071a 0x18e617a88850f0e 0x181430583151531 0x13e4601814c8f0f))) (q (q (w 0x141440288ce9533 0x172c45f8a990762 0x78406e88f31352 0x1e1c16282c703b2) (w 0xad4429895711d2 0xba4153865d0ce2 0x18e41a58135133e 0x90411d82a50c6e)) (q (w 0x182430285fb087a 0xbd409885dd1146 0x18e665a886d0d26 0xef44c989b50ea1) (w 0x321440488e90f3a 0x233c33e88f30a96 0x32fc3c389010ffa 0xd2c1c4831f063a)))) (q (q (q (w 0x237414588a30bf6 0x177417688530c72 0x13fc48282f5110a 0x48417481310c6e) (w 0x130c1038964900b 0x22fc48d890d14f6 0x5343b88517004e 0x55c05c80a10206)) (q (w 0x66c0c781910ffa 0x10f4474858d0ac6 0x18e446e88a30882 0xbd444281310bba) (w 0x2e60ca84ff120a 0xd2c05c85431201 0x2214145838f0712 0x38c4b240b985ea))) (q (q (w 0x135402a8031133f 0x156c48984e509a6 0x336a4dac4bb039e 0x174c1038ad901c6) (w 0x2a6c27286c10bb2 0x26d428e88bf07ca 0x18dc2ee828b1146 0x4c415284ff120a)) (q (w 0x12ec120823b05ea 0x1aea4dac63911ba 0x63c3fe890102f6 0x26d4474858d0336) (w 0x65415280b9119e 0x1e1c1c4838f0696 0x18dc09088050caa 0x10f4120860b0476)))))) (q (q (q (q (q (w 0x18e414586050882 0x4c4176885305aa 0x2e627f82f5110a 0xd4c6798ce119a9) (w 0x17d44794805840a 0x201443649b5917e 0x4c42ee80b915b3 0x13fc48282f5110a)) (q (w 0x246a05cc63911ba 0x176438286c10196 0xf94204821700e2 0x17d42e588bf0762) (w 0xd3c1aa88f30e9e 0x7640ef81e103b6 0x1e1c16282c70712 0x201443682b510a6))) (q (q (w 0x182430285fb0c6e 0x4c42ee828b1146 0x13fc48282f5110a 0x1974153863911ba) (w 0x1b941d340b98172 0xad602e82108263 0x8441078069026d 0xe9e0348c54826f)) (q (w 0x8341fc858905cd 0x904303860b074e 0x131434780b9087a 0x270c436420d8a0a) (w 0x181c3058a3b0dae 0xb9e2ad80b903f6 0x193c1738691041d 0x7ec1208a7b0bae)))) (q (q (q (w 0x23741f285e50172 0x642106c8bf041a 0x83c0da806105ca 0x156c47482a50422) (w 0x2a6c27289c5021e 0x8ec1f285d70c9a 0x241405c81fb0482 0x22fc2f282f5041a)) (q (w 0xb9e24889e4841b 0x83446e8505026d 0x333a106c0b90482 0xec41e588f31022) (w 0x12d410782b5082e 0x844034823b054a 0xbd405c8241041a 0xfe2106c20d0a2e))) (q (q (w 0xe642e542a580d2 0x87c00981d907b2 0x181421b82410422 0x2e40fd828b0c12) (w 0x83610688bf0bca 0x181434289c90b89 0x2e40fd828b0c12 0xbd633e8cc2856b)) (q (w 0x8342fa82b51202 0xa2c4fa420d8bce 0x23cc2ef80b903f6 0xbb4107420d841a) (w 0x2e4120820d10a6 0x904178820e841b 0x2e610688fd0172 0x2e430286070c79))))) (q (q (q (q (w 0x28b2107c6f9041b 0x21b4429820513ee 0x221410682f105ee 0x784162420d841e) (w 0x214c659886c841f 0x1b3c1a582f105ee 0x83434d8699120a 0xfe2106c6070c16)) (q (w 0xd4c65942b580c6 0xbe4442820d0733 0xbc443682f710a6 0xe9e1db84d6841b) (w 0x13fe2b286230d85 0x139231cc68f17dd 0x1a661f284c10ace 0x89237cc70b16fd))) (q (q (w 0x125a3c3c1dd0522 0x4ac07d478d8f1a 0x16e207dc4c9057a 0x8722dcc1e3077e) (w 0x1c124e4c20707da 0x1b4a516c74f0406 0x182c5044a3b8696 0x282648286910c0e)) (q (w 0x1cd435182ab02a5 0x228c2fd876112f2 0x1cd6223897882a7 0x172a601c1790319) (w 0x315630486050cfa 0x32161aa834f0ea5 0xc543ed81970715 0x1bc43208cad096e)))) (q (q (q (w 0x1ff405c86050c0e 0x1bd41934cb58a96 0xd4c65a43279202 0x221448082ed10da) (w 0x26944794327864e 0x1143fe8c55063e 0x32d606e80ff0086 0x1dc2fc867d14ed)) (q (w 0x1f6c45f820d052e 0x190424384b1096e 0x181430386f10c7a 0x23a448088850172) (w 0x8940ed8c84999f 0x336e14b80770712 0x214a670c2970711 0x255a67dc327134e))) (q (q (w 0xc5435d86550cb6 0x3a449388dd19f6 0xbbc436854b0ffa 0x182c37a8543119e) (w 0xc9e19388530c0a 0x240267dc07b1301 0xc9e4748ccf064e 0x21b467583e519f1)) (q (w 0x147445f86e5199f 0x22fa675c90505da 0xbb44cc84b1199e 0x241467589010dba) (w 0x1b32667c8e9064e 0x3a466c4ceb8dca 0x24042a188cf124e 0x333e667885311d2))))))) (q (q (q (q (q (q (w 0x2414667813111b9 0x18f2098c8e9064e 0x2e430286071996 0x4c609885dd11d2) (w 0x12d42cc819d0fb5 0x2b62193c131090e 0x2212474c90505da 0x1c4a474c8e905e6)) (q (w 0xb2c11282ad0062 0x6741c08383058a 0x2c0a56cc1311146 0x4c4451831d15a6) (w 0xe3c1488b449997 0xd5456c8b311996 0x27242d483fd169a 0x20440f085110896))) (q (q (w 0xc9c31f85f511e6 0x181430380b90ac6 0x2b6610688fd0262 0x243c162831d19b9) (w 0x2b641b48a371326 0x78440885110896 0xc9c31f85f511e6 0x23f405c86050c0e)) (q (w 0xc9e0988563041a 0x23cc0fa8ab91089 0x148c31a867f1986 0x204048814d018e) (w 0x55c0508771196a 0x6741c087fd0fb6 0x83405c823b0336 0x165c42981310b1e)))) (q (q (q (w 0x16341a58191031e 0x1384220843d0b1e 0x214c19381310ac6 0x33a22c6c90511d2) (w 0x211255cc1310ac6 0x543204ad9876e 0xc9c45f8ab90b1a 0x158c05c86050c0e)) (q (w 0x23a44298131120a 0x273a00ac9010242 0x1ff43ed8327852e 0x16360ca81a5035a) (w 0x8342c6801505f5 0x561be88e910a6 0x2eca55cc6470ba9 0x76c0018cc3840a))) (q (q (w 0x17ec4d382c5005e 0xd641ab82a91146 0x333e03b840a9997 0xe7466cc6f31201) (w 0xd2c665831519bb 0x23a442989050172 0x32cc00a8885035e 0x23a442982ef10da)) (q (w 0x282200ac015110a 0x23a600a86bd1972 0xd043fe819b0b35 0x1b6c3208cad090e) (w 0x5405c86050c0e 0x31ca504c13110a6 0x28244804cad8a2e 0x282642982f3110a))))) (q (q (q (q (w 0xbea62dc34b18b5 0x8345048ccb8582 0x7844da4cfd91d2 0x18f418a82c514e6) (w 0xdac0d786e715da 0xaa405c86050c0e 0x54474886d1412 0xe2410a89e6802b)) (q (w 0x26d632a86ba91d3 0x2a3a00ac01519f9 0x9d42ea4a098416 0xa9c5bc4a7384de) (w 0x1bf2576c2c5043e 0x1814303863d05ea 0x4c42c7820d0172 0x233c2828a988dfb))) (q (q (w 0x2ac43e680e30ce2 0x228c2fd843d03f6 0x2de606e86930252 0x53438285051989) (w 0x374451806d00e2 0x33f61c18596998b 0x4a45bc8cc50446 0x16341a5801511ba)) (q (w 0x214c0988b4d0e9e 0x22fc2fd835505da 0x193c1038c7896f3 0x22fc5bc82c7111e) (w 0x76c47986fd0bea 0x228c2fd81df03c2 0x24141aa82ed10a6 0x33f457646fd910a)))) (q (q (q (w 0x237434981290dfa 0x214c098834b002a 0x182c5f7888505da 0x5446e86930c0e) (w 0x2c142da46fd8696 0x31542468a9e960b 0x264c48086231726 0x4c445185fb0d92)) (q (w 0x181c3058bee953f 0x23cc54f88be96f3 0x7640f0821b1352 0x28dc16382c501ba) (w 0x4a45bc8a9f920a 0x65400a88dd0d26 0xa441c5819d0fb6 0x1bf40988389051a))) (q (q (w 0x2e4e44282ed10a6 0xa345c98377153d 0x6743ed83890522 0x4a4098838b032a) (w 0xbb4429801511ba 0x241237ec6fd110a 0x182c1028cd50c72 0x5446e8cdf0c0e)) (q (w 0x162465c8bce8c73 0x18e41bd86bd0d1e 0x5446e82450482 0x18e644286fd10da) (w 0x279c37ec2150589 0x1cb254fc2a90712 0x31ca5c9cc3f0022 0xbbc31c4bcf8206)))))) (q (q (q (q (q (w 0x1dc452c87fc97df 0x1fc04281990156 0x14344d4814d0fb6 0x654098843d0482) (w 0xd5c1ac874a94b3 0x2de40cf89050e72 0x2de6074834b0bf6 0x172c1ef806d175d)) (q (w 0x141434184f9029a 0x18145bc88cf098a 0x296445f81950c12 0x5446e834b01ba) (w 0x2c246628cb096f3 0x24141ab83590e9e 0x214c2fd8b790d1e 0x37452c88bf032a))) (q (q (w 0x2de600a88dd0696 0x22fc5bc84910b25 0x5446e813114b2 0x190252cc0dd0696) (w 0x2e4302860719b2 0x4c452c8599090e 0x76c47982f306fa 0xb140ec81df03c2)) (q (w 0x214c15489a70246 0x18e45f7886d05e6 0x165a52cc01511ba 0xbcc31c4b798332) (w 0x283e5078130975f 0x296431c8cb31979 0x165a31ccbaf10a6 0x4c252cc13117b6)))) (q (q (q (w 0x26a43ed4baf8b2e 0x2f6e0988195033a 0x29640988bef8b2e 0x8144364a5990a6) (w 0x1d45eb4c7985da 0x2ebc1c2822300e2 0x31e417082db0562 0x21b466f86391146)) (q (w 0x5446e885305da 0x5446e8a59117e 0x296600a88dd0246 0x32ca5d7c4b909a9) (w 0x14345c5886d19be 0x7841db8ca098f3 0xf6462a88f31943 0x1dc45d78c79117e))) (q (q (w 0x37465a80f3122a 0x245646784370476 0x4c400a8bef11b9 0x280c32684d297df) (w 0x264c51f4a03876e 0x123436d89050d92 0x32942cb85930702 0x31e609883151146)) (q (w 0xc7463c8a0311e5 0x32fc4678901062e 0x2fba63cca590c72 0x240400a88dd122a) (w 0x18e465f831f0ffa 0x48c63c88bf14b2 0x2456442801511ba 0x133415ec2bd14a1))))) (q (q (w 0x2fbe179891494b3 0x155a63cc2ef1229 0x4c42c78441086e 0x2e41a58cdc994b) (w 0x24545078639062a 0x214c63c886d1966 0x16a440e463997de 0xf7c590481d83c2)) (q (w 0x143410284f505b6 0x18e42ad801511ba 0x10dc0808556922b 0x4c4268858f0882) (w 0x5407c88dc941f 0x1643 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17614035677211269650723988750433665028),(2,1491011),(4,15302434965),(5,67),(6,1148557009912430780),(7,1148555359906676919),(8,1805979735667294212),(10,15771435095),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(26,515044718053547161499015979150),(31,15302172813),(50,8191336257911895941255),(65,65289853509024612403519621),(69,1130525566757953671),(70,1153061707238989887),(92,1925297),(104,9002984002601856114836),(106,571992890830938144),(107,999917878962200759),(108,116010960257179),(109,125908377215123),(120,8560320690527531335812),(124,118209647976595),(125,117110270566547),(133,959382182841196677),(151,999917878961954963),(152,1925216),(153,999917878962151559),(155,972895731307626663),(169,2620510439225141224584901227227488582950420498),(184,671072082297528349),(185,436884902144081949),(190,62870636581021727692275848),(191,7674566192526900969608),(201,468429892288585781),(213,70730462401132714161053846),(217,1153027620231151761),(227,1153049061915222125),(228,1121518367436087446),(229,99515802632276),(230,1031448024021803144),(231,1153045214564909201),(244,10773348927599370608644),(249,98967590576260),(250,125356406571173),(251,125355869642884),(252,125356406513796),(262,2040043),(263,55529364168754),(264,11678310534),(265,12215181446),(270,66527232049190),(276,66527836282918),(278,140200686092433),(280,1153060608197230779),(281,1806001728584532012),(287,35738288914449),(302,4381525419301992269962623283429508),(321,67102983767830900373586054),(330,144294679032498808326202026140991415001134),(338,113263121064103),(345,14905230450026009223186),(346,113263121064079),(350,7748456756011550802067),(351,837769598330101906),(371,53331213426705),(378,1139539913912131764),(383,33539064520742),(388,117107652263952),(392,77379554490087314904318097),(403,292763114984939537),(404,8633945525139679756445),(408,9335106447525364908189),(431,1053948428495978658),(432,9408893426020367302818),(433,106115690905654),(436,69825297276990),(442,9408893424920318804130),(447,125909182521477),(460,69823350890549),(461,1148557008569802909),(463,80273342496835),(465,9445881522745243000943),(467,454910297112125460),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(480,11953868503918762827780),(481,11953940561512800755716),(482,11953940565911115702276),(484,7969916788280344584325),(491,1026937276964864197),(492,954875284611965060),(493,1026932878649892996),(494,1031442526463713481),(503,12027664488512367419398),(505,534852968751761597485359964296),(507,9445881522749001441487),(508,113263121064070),(509,117661570228358),(529,8634107674520226177159),(532,140204712902839),(534,553978492321488944),(536,15053020595190753755202),(538,923326993851793540),(540,932334193106534532),(543,986377388634980484),(545,119860593524899),(552,1153052362061488304),(555,586853704731496090487578239174),(622,2576128490155799620174094440783916),(634,999917878962077846),(637,1013428127551529110),(639,69827176439887),(643,9445746397715669524640),(648,66527702065188),(659,52232909922324),(665,8191327264454791561351),(694,311992929939422362203222278210),(710,129203421323317),(725,77380661366800326631866544),(732,468429893161099269),(733,9076798003793396162695),(734,1108005919353659542),(735,4949484888639168088682494141178004),(739,1062977070777794724),(742,17613609744132806008215147602027528196),(749,66527232024629),(775,200118431744044),(783,73752924623204367514050724),(787,1648386740299874350),(791,139654017433774),(796,15771435102),(812,172881056005563541084852520398541734068228),(829,16712114228),(838,9445877009802585309358),(844,69825095983177),(850,118209647952019),(853,77078356106898277798420642),(855,1148555905367113890),(873,1153061708313116862),(874,1135032463845400645),(892,262463238002862224959869075460),(894,270245118056210471),(895,1751936540138848260),(896,141304157642816),(897,1769950938648330244),(898,1787965337157812228),(899,46732801245204),(900,1751958533056086060),(901,1823994134176776196),(902,3318039),(903,1842008532686258180),(904,7748447747163028619411),(905,21763099804354644795244548),(906,9408979022451773546684),(907,3350793),(909,7969714090556005212245),(913,3252501),(915,69825498636355),(917,3252503),(919,1153060608666992819),(920,3350807),(922,2150158271677774283444292021501996),(928,3219749),(929,3252517),(930,3285285),(932,3350821),(933,1769972931565568044),(934,14646976032994075500562),(935,1783483730447679532),(936,14352044320389790793794),(937,1819512527466643500),(938,1842030525603495980),(941,3285297),(943,14499618272979467206722),(944,14794766178158820032578),(948,3187007),(952,129202415255684),(953,247610980104290664207699984388),(954,3252549),(955,3318085),(958,3318087),(960,14942340130748496445506),(961,9003056068993060544676),(962,14610298737421724516418),(963,468429890946179080),(964,1819523526945357882),(965,633901773896631307477961785506),(966,262472305868950137102397882384),(968,3318097),(972,7382802487),(975,5839167556),(978,553978492321488928),(980,1783494729120989230),(981,80273342496875),(982,1026900988382969956),(985,900800198816596040),(986,954843394345042004),(987,864771401797632064),(988,138548264091780),(989,1143994578694602878),(990,963850593599782998),(991,819735405523927094),(993,77078356106898279945904290),(994,657604719426961424),(998,7932955736241568268438),(999,486445941139087380),(1009,55529028624404),(1014,1148518522240155798),(1015,1008886589873487968),(1026,572014333119701047),(1028,57181383196725),(1030,8634058124478226407589),(1032,66527232032821),(1033,810728206269186100),(1035,3837377668281373466660),(1036,55529028624420),(1038,3911178173516700098598),(1040,58280894718005),(1042,6778445877),(1044,454892702778163205),(1046,55531176370249),(1049,9408979023553500029150),(1051,9445872504002324045969),(1053,633902378470275648821365407906),(1058,468429891147628597),(1070,9076622340864584368191),(1071,1134992872366907445),(1082,981901280825409620),(1083,2150098844208105591415719610859524),(1094,9408965480865357799581),(1095,262463237818372264577114210310),(1097,8449581680390435315848),(1099,1139534413668286492),(1101,1117012568181407864),(1103,941309501624598536),(1104,9076798003793396162710),(1106,55531176271927),(1107,17282012711237326575327518455906025508),(1109,1116972980930379896),(1111,900818887359651892),(1113,9371972920119111884869),(1140,2398355985748178935845),(1158,51682885648457),(1159,53332153090127),(1160,1139547059461750812),(1161,51682885672982),(1162,8670875020638942642231),(1163,6383316631413488566420),(1164,468412847844802582),(1165,51682885574678),(1166,1153061708313116883),(1167,572017629976780822),(1168,1013432525396541492),(1169,51682885394454),(1170,34088551882774),(1171,5839167508),(1172,9408839395470833500310),(1173,140202229817554),(1174,6936791011218812985484),(1175,10134519894),(1176,130304208306228),(1177,130306355789908),(1178,138549270413376),(1179,60480119676998),(1180,8006697641899207491636),(1181,119305065365576),(1182,136903761068104),(1183,119305065463880),(1184,3837314627233714348040),(1185,936835043887792261),(1186,1148524018187550862),(1187,1153058410315186389),(1188,9445804952206936891567),(1189,119303454752840),(1190,77078356174465470442569944),(1191,119303454769224),(1192,468429892154327076),(1193,9335151507164830122180),(1194,977386677893398592),(1195,135255031472338),(1196,69826371108947),(1197,977386678698704960),(1198,9445881522748867313852),(1199,999917878962102407),(1200,572024229194113079),(1201,9408852905719019782279),(1202,2435213424755130548228),(1203,855770251199168654),(1204,468426044132106295),(1205,977380083239551028),(1206,999885439275024526),(1207,30240126828564),(1208,136905774579798),(1209,1148536666665304214),(1210,139104663568468),(1211,1143996227424780340),(1212,262470492037476332793191841836),(1213,9408915966558156980386),(1214,7933005284632488460420),(1215,468429891147554852),(1216,972863841108033671),(1217,604186074354943536047022735557),(1218,1053947328648847525),(1219,60480119676966),(1220,810736450055700532),(1221,954851638131720256),(1222,88521222914112),(1223,1013428677844263047),(1224,1013428677844189334),(1225,69825498669118),(1226,9445872507302470000848),(1227,46733808001044),(1228,1153061707440652496),(1229,139654017376430),(1230,633896030576569881606447734944),(1231,210469755947025351500909035524),(1232,292763116192899092),(1233,292764215905853460),(1234,55529364168724),(1235,32989040254996),(1236,7933005263191206428817),(1237,999917327528231054),(1238,9408947493956988068030),(1239,136903425425460),(1240,16710549556),(1241,136903425425462),(1242,9445872513900546457788),(1243,571992890495352870),(1244,9371954918370892693659),(1245,628941247698974383220416757902),(1246,8560320698775009566884),(1247,8560262140434176311432),(1248,45633759518740),(1249,105007051849766),(1250,572010484829143110),(1251,1139547610493419735),(1252,66527232188423),(1253,1148554810553598168),(1254,572010484829003831),(1255,292763116058705949),(1256,436900845800923153),(1257,9445881522749001547998),(1258,262468981064678267941168398340),(1259,1153061709319749815),(1260,9335106447525834768546),(1261,468412296947892229),(1262,32989040255012),(1263,2150183033198643116711202311913476),(1264,55531042127945),(1265,73753182904656193364852908),(1266,53331683188753),(1267,34088551882790),(1268,495453137776599078),(1269,628940642424331266672850813070),(1270,9999917124),(1271,486445941139349572),(1272,73753182904656193364074578),(1273,137997232881726),(1274,468429890140897318),(1275,571992890495377446),(1276,42041825443638678169279933591151755396),(1277,46734747541533),(1278,9445602264933595480221),(1279,468404601105014822),(1280,9334917296341484306460),(1281,55531042054197),(1282,8412616123095850721344),(1283,9445602264932790042685),(1284,57180443566087),(1285,806214156650209318),(1286,631425893670486598187381924002),(1287,129204764188757),(1288,454903698095915016),(1289,14026547232),(1290,9187541525778134745284),(1291,55531042054164),(1292,8191210155471317213334),(1293,3837377677628094857224),(1294,67103352950434537419497510),(1295,8412616116498780954676),(1296,8412616117598292582454),(1297,97311141642272),(1298,8560257638483816398993),(1299,53331213156369),(1300,54429986775078),(1301,8633927506343123763357),(1302,2150098843603716468584701136879620),(1303,17249017982),(1304,9335151507164830122148),(1305,9335174028461703037104),(1306,118211795779765),(1307,69825297104947),(1308,8781650092015966797969),(1309,1153061708313116735),(1310,13221142610),(1311,38387490355314592152240172),(1312,9445881522749001547966),(1313,47834460635158),(1314,76774611343354311962173478),(1315,30240126844950),(1316,69825498636320),(1317,62870636653085369849487502),(1318,9408812373322977427551),(1319,7674624745369370738828),(1320,7748434238013413949587),(1321,47834460495901),(1322,7674566190327676371077),(1323,15089819494550180372486),(1324,7932924196748646318227),(1325,83016819294246),(1326,382838957232504861),(1327,959366236768223379),(1328,35738154696721),(1329,113260906021007),(1330,53332622712861),(1331,139648782286864),(1332,122060287959238),(1333,9002984003701568995476),(1334,7047444454062500708488),(1335,495453139454443542),(1336,7674638264415596716168),(1337,57181181829167),(1338,9445881521099733999806),(1339,604185772012245137720372232200),(1340,382843355748802580),(1341,468426044132106278),(1342,8560302678878136598664),(1343,981889732597473426),(1344,9445872513900344090685),(1345,1121524412534521910),(1346,9445746397715736682656),(1347,9445746394417134698656),(1348,9445746394417134690464),(1349,1121524414547656776),(1350,8781474434586324025489),(1351,468422193693638663),(1352,495453140192780361),(1353,8634089656273023344775),(1354,7969930299079226622021),(1355,1153060609606852796),(1356,4990007617582793573218541529907348),(1357,47834259333142),(1358,972894631594852533),(1359,292768064666525749),(1360,55531176271910),(1361,9408852906269715513494),(1362,468418346611146769),(1363,8191210148874247389329),(1364,9408852906269715611798),(1365,9335151505515361108132),(1366,141302345236544),(1367,495453140394106953),(1368,32038969451238373051219972),(1369,633902378470239620021729198242),(1370,77078097870502242115002530),(1371,9335106449725394895010),(1372,67627347935270),(1373,73752444949314401467441285),(1374,77380661402821425928437922),(1375,9261364533069014925476),(1376,633902378211967181993612247202),(1377,9445881522749001416894),(1378,91820294733872),(1379,9261373529272213880982),(1380,1026940575633997924),(1381,77380661434359820010135652),(1382,968371786755506323),(1383,34088551628819),(1384,9003074085041039106244),(1385,69825498669088),(1386,140204712845502),(1387,1153061709319692478),(1388,3837377677628094775349),(1389,7674777876553801015436),(1390,140204712845505),(1391,57181181886519),(1392,57181383213111),(1393,1117015317564457080),(1394,76473708644076886601162872),(1395,981897982156210240),(1396,30239925387271),(1397,1144034165945630846),(1398,4989943235027130107794233244385316),(1399,1013406682913554568),(1400,1134987380178149508),(1401,17114521813),(1402,972895730905170070),(1403,1117010915222388856),(1404,69827176046639),(1405,1148538315999994054),(1406,9408979022453853921468),(1407,77379960255384546129690686),(1408,972895731106496695),(1409,4021795574921199894572),(1410,2109620692289712730232181590868017),(1411,4021795574921199894577),(1412,32038895664264827462058000),(1413,262470492148165809933201719312),(1414,69822948237350),(1415,279253416822579237),(1416,200118431744049),(1417,25390246441303524251942918),(1418,9076798001594171465878),(1419,1148557009711120606),(1420,16912916534),(1421,549711270947254737214635131022),(1422,58830852235300),(1423,1148557008100319422),(1424,1058445428771676264),(1425,247725470584791078),(1426,16911876148),(1427,1144032512986611838),(1428,57181181501447),(1429,57181383041071),(1430,59380608049188),(1431,468428243692281929),(1432,468428243826499616),(1433,9445701345220747591734),(1434,11953868506667541897220),(1435,138553432137854),(1436,59380608049220),(1437,626468388717372965990725599380),(1438,141299458506806),(1439,17247526976),(1440,9076766462650871070886),(1441,968378385771675814),(1442,4021732513529488326700),(1443,8523702366),(1444,69826371149918),(1445,69825297104955),(1446,69825297129531),(1447,17248010304),(1448,103908211408928),(1449,572024229194244175),(1450,9445854497302812360919),(1451,468395253376811013),(1452,954862087519248519),(1453,46734747770957),(1454,1013431976379072695),(1455,105011884277854),(1456,972895727079120967),(1457,468429892288651341),(1458,869294795519344656),(1459,9445795929612170174575),(1460,1144020420103487504),(1461,58830852235332),(1462,5111771402567281864138860839272596),(1463,47832447205383),(1464,311992929976338370547801489474),(1465,7563903741933061734533),(1466,62870636594536925292011662),(1467,932341890627543180),(1468,53332622417937),(1469,579421832775745762476176982148),(1470,77078097798422107753037981),(1471,1819512527936503857),(1472,571992890025566240),(1473,140204712566957),(1474,981902380337037398),(1475,53331481927712),(1476,35737819275296),(1477,7969961829224622252167),(1478,9408839397120100843670),(1479,292768064599228445),(1480,14160666692),(1481,212945636320753039272520499204),(1482,6107603012),(1483,1139547058992291960),(1484,74961370777932934717407352),(1485,77078097852481246535712930),(1486,57181383196708),(1487,633902378211985196394940653766),(1488,6778642487),(1489,67103426624814250410000526),(1490,1117012568382709880),(1491,604183655912936430039030988932),(1492,9445746397715736690881),(1493,9445872513900344737965),(1494,30239120080915),(1495,14160666644),(1496,4949442797771027061301771655233544),(1497,47832447107091),(1498,77380661402821424921804962),(1499,122408425186410819356295234),(1500,119688342092277903713206338),(1501,572024777003687974),(1502,436900846203641888),(1503,34088820334630),(1504,1004420928631717972),(1505,119311306784854),(1506,1004420928095387712),(1507,6778568759),(1508,19949194611137382822494212),(1509,53331481591825),(1510,1053948428160475298),(1511,7969952817074612125841),(1512,9076798001593969074199),(1513,968391031363379333),(1514,9076770979996205965513),(1515,3173137230899041058820),(1516,10773348927599706152964),(1517,71032324907617157527380001),(1518,391858251249369095),(1519,57178296025124),(1520,7563957791726800871560),(1521,8191327264457543311495),(1522,1153061709118619823),(1523,9002857884217016221843),(1524,73752334196780272759226532),(1525,3837377666632240193568),(1526,14315123789751604518916),(1528,12027664488512367419431),(1529,571992890495352854),(1530,7674638256168252850309),(1531,53331682893841),(1532,131405062922374),(1533,4219246330294658346999938901147780),(1534,9445746394416597770400),(1535,9187451443338951557268),(1536,572010484829167638),(1537,8191075030989150470285),(1538,9445777926760882086064),(1539,130299108040772),(1540,9076798002144061571255),(1541,16040648871),(1542,67103352950438944727810182),(1543,1058432234095165572),(1544,7785431311700773118084),(1545,609131789255712102807176921222),(1546,74356907868128918799302790),(1547,981897982155816976),(1548,51682885673033),(1549,9076770979996407218326),(1550,3837377684775725768740),(1551,11879637126),(1552,53332421566496),(1553,9445746397715736633504),(1554,1148557009912447198),(1555,3691397142),(1556,131398619643974),(1557,1121513419298078901),(1558,8449581680390569533588),(1559,999887088542466111),(1560,215421516141055859897210675204),(1561,572010484829003805),(1562,1153061707239112879),(1563,8818543570815791923350),(1564,77380661294717441678770326),(1565,140204713099439),(1566,9408852905719624155286),(1567,10256777048639016419346),(1568,999917878961578119),(1569,9445881522748867059900),(1570,69826371084375),(1571,8302034716959037333646),(1572,1153061707440578750),(1573,9445881511201511907504),(1574,140202833805520),(1575,2576128491667288936085707345477676),(1576,382841706011574301),(1577,382841706145816605),(1578,1139539913710534820),(1579,633893310382795283698187239574),(1580,1031442526463664276),(1581,1153061708312076351),(1582,1153061705090981983),(1583,1148557008301703351),(1584,1153061708313141438),(1585,140754602811582),(1586,77380587633871627314798765),(1587,9261373532570748764310),(1588,571992890830938160),(1589,9076770979996205965462),(1590,136903760986196),(1591,1031448573777617060),(1592,631423777755100336306609701014),(1593,972888030498160785),(1594,1148554810553467081),(1595,9445795942808591663279),(1597,9076798001593970114583),(1598,436900845800972357),(1599,1026938368556441637),(1600,1135017066924613713),(1601,5132024096773881398442093855252616),(1602,14905541226988472623148),(1603,1071984268623061157),(1604,1008926177124515936),(1605,9445872507302469804233),(1606,262470492037476332790507159556),(1607,14905446628855973863456),(1608,495453137306697750),(1609,5192923329947888899567644306800796),(1610,55528894382100),(1611,454896551270432813),(1612,19949194611138482535448580),(1613,119687567288493311217205314),(1614,633892403540852115988185915518),(1615,17614096571487847391846150224063021060),(1616,454910296507981844),(1617,468422195371647044),(1618,15772319900),(1619,8671014639922697543749),(1620,129206911672454),(1621,81917307691044),(1622,959377231616049297),(1623,4161200178),(1624,57178296025096),(1625,4161200181),(1627,9445791415011520430153),(1629,55529028624432),(1632,1026932878649893001),(1633,5838921747),(1634,65967706189445887795251170368207003652),(1635,423386199232012307),(1636,8191336262859966857351),(1637,136352328237109),(1638,468403501525958661),(1639,468418346611163153),(1640,534850247008262334054359171206),(1641,129205301321756),(1642,572008833883758630),(1643,797206957395468320),(1645,8194407948685624809218029566468113),(1647,1058464114294644791),(1648,35738289143825),(1649,36573732713535219381493798),(1650,468429893160902701),(1651,15089914069593136472110),(1652,572008835561627710),(1653,9408965512754617917662),(1654,1004372540053184550),(1655,468412848314703910),(1656,32038969428724223540781060),(1657,572014331978850359),(1658,123709488275639),(1659,212949263467218831024366600196),(1660,57179302772791),(1661,972863841108107399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x136447983b118a9 0xb6c0298c99142e 0x228c15382cd05ba 0xedc4a842cd90a6) (w 0x7c4479895193c2 0x9c16682d303b2 0x214c340855702ca 0x163c22084d1086e)) (q (w 0xa9c65742cd8262 0x1826304860b0ce6 0xee45e48c99159d 0x228c25c8baf09a6) (w 0x134421b855702ca 0x2b3e098858f0882 0x884328840109a5 0x7641028cf305b6))) (q (q (w 0x199434782d3120a 0x1dc40258acf0c12 0x1a042ab8b21059a 0x13442c78441086e) (w 0x283c0988915117e 0x214c00a88dd19be 0x214c176886d1202 0x66c66942cd910a)) (q (w 0x214c09883150716 0xb3400a88dd19be 0x221442982ed10da 0x2ac07f8c72859b) (w 0x904286895f0ee2 0x156c00a88dd087a 0x331453c46098c72 0x1d3c1d8867d14ee)))) (q (q (q (w 0x7840ed804911e6 0xe041c18aed03b2 0x31c2aa84870b36 0x9c04080ff0122) (w 0x10dc12087710156 0x2e42fd8441087a 0xd541a784d10b1e 0x63c0ab8609117e)) (q (w 0x1b5c482858d0322 0x2374349855b0696 0x18e4303860b002a 0x19c427e40278262) (w 0x9140328cc90f9a 0x2374349855b0882 0x9c032c639002a 0x1f6a013c8850696))) (q (q (w 0x3fc6688bdb047e 0x2f8c27a8771010a 0x2374418850d025e 0x90631c855b002a) (w 0x13f22c6c0ff181d 0x10f432d860787f2 0x237434986390ab6 0xf5c0244609802a)) (q (w 0x1aec31a82f503ea 0x24404080c70c12 0x181421b860b0476 0x29643b881a50172) (w 0x12600a88dd0b1a 0x15521ebc19d047d 0x163c22084370092 0x18d465b40498262))))) (q (q (q (q (w 0x1d41d98ca713aa 0x1ac1ef840b080e 0x121c482856505ca 0x1940f980c506ee) (w 0x1ec009804b0142 0x228c2fd823b0092 0xb0426886390172 0x1f6c0d28241117e)) (q (w 0x2214166802707ae 0x38c0a940498262 0x12e426984d50766 0x327427e855f0aca) (w 0x204063863507f2 0x163452c87710122 0x2e4220843d086e 0x1a4c09886390ab6))) (q (q (w 0x22fc0b2801511ba 0xf6462a4065834a 0xbd4032801303e6 0xa441468ad911e6) (w 0x12418a83470712 0x90445f83d70fb6 0x10dc122823b004e 0xb04098888509a2)) (q (w 0x19444fd4027859a 0x9c17d404998a2 0xb3416080490ffa 0xbcc013c20d110a) (w 0x10dc379855480cb 0xe74098858f0882 0x9c0dd84d10172 0x4c61a58cb28173)))) (q (q (q (w 0x4c405c833b1201 0xbbc436806510a6 0x9e2688ca5004e 0x35c4368cf31109) (w 0x5446e85050ab6 0x19631c890507be 0x137c0a6840f07f1 0x6bc32a843d0a66)) (q (w 0x24a427a84f700ca 0x9c46784c50a0a 0x18e400a88dd0ab6 0x54e031818c8173) (w 0x40c07b8ca902c6 0x24a403281af0172 0x233c262850509ea 0x23742208245004e))) (q (q (w 0x9e31c855b002a 0x9a032c67d0b89 0x179c00a88dd0246 0x1c1200ac20d11fa) (w 0x7644b7402781d6 0xe3c1908c848173 0x139402a8c98841b 0x8ee00584bb1226)) (q (w 0xe22120c57d18bd 0x2b0a122c38d02de 0x1dcc26942cd8dba 0xbd61f684e885cb) (w 0x1de421883c31729 0x88c0268a42868f 0x134a21bc20707da 0x1a44565443d877a)))))) (q (q (q (q (q (w 0x21a447288f711f2 0x87423586268883 0x2c442888215130e 0x11ae59587a30f62) (w 0x31423e80a107f5 0x1e5c2b5458d8832 0x18165b1859a8bf7 0x1c3c304c43d0861)) (q (w 0x2ecc2ff8c8c8c17 0x280231cc2050f32 0xc0c1594771866a 0x1e5e02b82208607) (w 0x21ca3edc54b11dd 0x1ff643487e90736 0x1b12418c4470b35 0x2f64110485386a6))) (q (q (w 0x1c2c3a382051962 0x242c3ed880290db 0x1aac1cd87e48fb7 0x2f641114885802a) (w 0x9d41ae48a38442 0xb42008772917f 0x247c2e882e0919f 0x1c0c3ca856b06a6)) (q (w 0x8341c648dd88d2 0x21341208858841b 0xb2a479c83f10ae 0x24060f088fd863e) (w 0x8ce19282330ecd 0x8c4094767849a 0xb2c12b860e920b 0xace38582b284af)))) (q (q (q (w 0xcde5be83371579 0x241600c801f1209 0x79618e81e50595 0x245601f8be70f6d) (w 0x87a494c2ed10b5 0xbb44334a0183ba 0x218412088c4941f 0x144410a89869487)) (q (w 0x21ca4c3cb070c4e 0xbb43f44a5985da 0x10640a5841494ef 0x18941578752959f) (w 0x14443cc865303ba 0x1fc3dc4aed8b52 0x18442fa86449643 0x1c36386811496fb))) (q (q (w 0x87a5edc9291081 0x276c3b94be783d2 0x233e46783e5040a 0xf861dc83e11919) (w 0x20fa4edc51d18e5 0x303e1798bef85de 0x261a500ca010e9d 0x261e14687810f5e)) (q (w 0xc063c483010859 0x2d5a216c2f31251 0x39c4b249298052 0xa4017822496af) (w 0xa43868b7e8053 0x1c364b280550196 0x219c62ac54b0fd1 0x2d5c58c82ed18bf))))) (q (q (q (q (w 0x139402a80cb0016 0x194a5abc9130976 0x259263cc6030c02 0x2c646c4e500aa) (w 0x10044ad871a993b 0x12ec27284d300da 0xd4c5bf824492b7 0x2bb2652cb47169a)) (q (w 0xef42d984310d42 0x1c3c26988a30442 0x10c22d9c70b0e8e 0x8142d94aed8766) (w 0x14dc4ad8ae708c2 0x220c43f81b10a8e 0x32c3858c9d194a 0x2c26980311932))) (q (q (w 0x244c25d84e500aa 0x32322d9c2c1124e 0x323600589130976 0x16cc6468ca51111) (w 0x134c018870b1932 0x2c16089270196 0x244c25d84e500aa 0xa3e147874e8b67)) (q (w 0xae416d8163185d 0x76416982a7056e 0xbcc2d94c2f843e 0x76c18e82ca8b67) (w 0x267e075899e991b 0x2c3864c9d8016 0x1c365a680cb00aa 0x1c34652c2d505f5)))) (q (q (q (w 0x1a5449388511082 0x244c25d84e50b66 0x329e00589648e1b 0x1a546524ca980aa) (w 0x249c64e85b3194b 0x12ec27280550e1a 0xabc657470d9226 0x14dc4824c9d86ae)) (q (w 0x287c28e854717fa 0xdf44c486f50b5a 0x1052482c015109a 0x32be28e84b10bea) (w 0x147438d806d10d9 0xc44828c19108e 0x12ec27280550016 0x26245f789130196))) (q (q (w 0x1c34493884d06fa 0x2fbe25d84d30b66 0x95e0f082570f9d 0x288265ac2ef10d1) (w 0x7140a682ef0a3a 0x8945888510996f 0x1e8c1de8cb700da 0x12ec0f084d30b5a)) (q (w 0x152c65787f09623 0xf7c1d883e5196a 0x295c58884d301d2 0x12ec272805501ba) (w 0x2c4938913021e 0x2ce05987129623 0x93412a8cb7844a 0x76c16282558016))))))) (q (q (q (q (q (q (w 0xd641ab874f013e 0xf0c21084471966 0x1c7c52b877907ca 0x2c07180eb0e0a) (w 0x32e625d82a918f2 0x196615481db0cb1 0x68c4128cb909a5 0x38c382873b1622)) (q (w 0x2c49380e901d6 0x244c25d84e500aa 0x2c465f7870d06fa 0x219a65ec61d0b95) (w 0x9345ef4cbf85de 0x19641628cc5864a 0x1d9465f82a9193a 0x3a407580e30e0a))) (q (q (w 0x2fbc58888e7124e 0x154005870d06fa 0x2c4648984bb09ca 0x16ce58885b310ad) (w 0x249a5f7c2ef10e1 0x139402a800b133e 0x1aa4cfc9130976 0xdf4662406b8142)) (q (w 0x327432c82c50e1a 0x3a407587050eca 0x267c1548111124e 0x15458885b311fe) (w 0x2c25d891309ca 0x1c3601884d28b67 0x306423184470929 0x1e4c26985930332)))) (q (q (q (w 0x2c64c870f0b2e 0x32c25d84e500aa 0x12ec493870d1226 0xbf436345b38b66) (w 0x93410f4b118d46 0xc961a982d9064a 0x327432c82c51966 0x249c07587050eca)) (q (w 0x27ec4cf82a90222 0x1545a3800b0b66 0x16ce48984bb09ca 0x21a4472824111f1) (w 0x2c0ef89648ecb 0x33161778888993b 0x19f45554cc990e2 0x334e17788729557))) (q (q (w 0x222a66cc69105d1 0xa4c1474cdd99a6 0x23942a587f8851f 0x22e42a587f08527) (w 0x18442fa85c699bf 0x225e44b887e99fb 0xa3c13487130441 0x33fe00587050e9e)) (q (w 0xa625edcc0f17b5 0x303e24980b18162 0x329a059c0b30445 0x139402a8d018196) (w 0x1f1a681c9130976 0x2d5c426884713b6 0xf946818029052e 0x1394493810f01ba))))) (q (q (q (q (w 0x2d5e4cf89130976 0x2c2059c00b0165 0x267c5ed4d038436 0x7f43a7499f96ae) (w 0x8142e64b57843e 0xb9621082e49a0b 0x341e33e86b90b95 0x342607581df12dd)) (q (w 0xc7418b8b7f16ad 0x134a5abc2a9058a 0x23c6074aed95da 0x342e139809e981f) (w 0x113405989ff1a05 0x68c2698773088e 0xaa463c81db1a0a 0x342c10287590e76))) (q (q (w 0x12ec07482e51966 0xb9600587050e3e 0x93612682ff19fd 0x814172821f058a) (w 0xb9625d82a918f2 0x2c23acc00b196d 0xb92058c7590432 0x342449383e5104a)) (q (w 0x220a172c1130222 0x33fe4288cb785e6 0x554389819702e9 0x134c3b9842510da) (w 0x44438287330976 0x22ba0aac00b0226 0x1c6c179884d0a3a 0x111c059819512b6)))) (q (q (q (w 0x81403684d30ee6 0x12ec272886d013e 0x44c08887050e3e 0xe1a38dc00b1226) (w 0x192c16b852902da 0x1f7a0b6cd05032e 0xe1e08788c313b6 0x256c179890510ad)) (q (w 0x134c48984e505ca 0x1e6238fc4bb133e 0x241638787b10c4e 0xc1e16d83070ca5) (w 0x24124adc2f31099 0x9440aa4b2b9656 0x87c63c874f089a 0xb5c1a8834d0ee6))) (q (q (w 0x12ec12284d305b2 0x2c08981110e0a 0x8141138be682ab 0x1dcc210844d0e36) (w 0x2c088870b0e8e 0x55426989130226 0x556489823b0976 0x2c14b871310d9)) (q (w 0x30640aa81130222 0x12ec27282e5124e 0x5d216bc99f1226 0xabc17f82db060a) (w 0x81438980af051e 0x1c143b9844d10da 0x33fc26980af8016 0x44460c815505ae)))))) (q (q (q (q (q (w 0xb94493823b0226 0x267c48984bb09ca 0x192c0b5852882ab 0x9d413b82db0166) (w 0x1c3c3c989050926 0x6540058799040a 0x1c4c0ee816d0e3e 0x32c431c821f0bfe)) (q (w 0x8ec41682050f32 0x249c00581110226 0x244c25d84e505ca 0x5541de85b3133e) (w 0x5b60ee874e82d7 0xb641a8834d1401 0xfac0b54175848a 0x12ec26984bb09ca))) (q (q (w 0x5541f58b2a82d7 0x44c25d84e50b66 0x2c4cf89130222 0x12ec493870d02d6) (w 0x12ec63e84e482ab 0x21e20b5c4bb09a6 0x111c2c9427799fa 0x134c06580eb0ee6)) (q (w 0x139402a800b09aa 0x5540b589130976 0xc40cd823a82d7 0xb5e25d84d30b2e) (w 0xb9602a80311a01 0x21b42ca81990e25 0x31f40058773088e 0xc402a823b05ca)))) (q (q (q (w 0x244c06584d309ca 0x5ac49381550976 0x38c40c8ca882d7 0x139448984d501d6) (w 0x8ee0b584bb03c2 0x21044078b3b1111 0x2adc38a42e5802a 0x2ac32a801d003e)) (q (w 0x251452086d30902 0x216400a885706d6 0xb94294814f05e6 0x76405682a70c96) (w 0x87c133871305b6 0x32c4292862104ea 0x18e43cc8205120a 0x2d3c654890f08d6))) (q (q (w 0x278408780dd0b66 0x1c3c1de815505ae 0x1540b584d3077e 0x32c00584bb09ca) (w 0x53e11d89271226 0x8420aac42910d1 0x18ac66c806180c2 0x1a4436886d30cd6)) (q (w 0x239c2a587fa82d7 0xecc1f383e08477 0x274c185897a85af 0x74412f8661157a) (w 0x19f42fa8cfd0b86 0x543538a970c22 0x19042d38c2887c3 0xa2c0ec84870b96))))) (q (q (q (q (w 0x13411182210816 0x2c271896500a6 0x11ae54d86110cfa 0x11ac2d9c9d710c1) (w 0x156c25d86db07c2 0x120c36b446b8762 0x11ac0aa470d8322 0x5562ad84bb09a6)) (q (w 0x308a235c0e301d6 0x5ac0c847158a3a 0x6f40b5c12106ee 0x3a4400855b0dca) (w 0x1ee40408c80837b 0x53403680590816 0x13441fe82d70a46 0x16647688ff09c2))) (q (q (w 0x29405080190f71 0x111c2cd819d0fbe 0x37402c89df088a 0x134c00a88ed11fe) (w 0x63c0c8815b02ae 0x15740908377034a 0x20040de88ed0ac2 0x12ec34a846b10e2)) (q (w 0x3ac074855b0016 0x1660a7892701c6 0x88c14686270bb1 0x1c143d78053009a) (w 0xb5c64d878109d2 0x158448184bb0766 0x10dc4b2446b8aba 0x16341ef828b09d2)))) (q (q (q (w 0x1f8404384b50832 0x17d4223859b033a 0xec423588c513be 0x23e4481800b0976) (w 0x134c270855d0ac2 0x200c2a588ef034a 0x3ac07180591216 0x53c25d892701d2)) (q (w 0x10664eb886680b3 0x16cc20c81b10e29 0x11ae02887968833 0x134c2ad83b70831) (w 0x1c1220cc4bb0db6 0xef464d858d9392 0x2c7425d84d30b67 0x3ac005841903c2))) (q (q (w 0x134110441981c6 0x23b458e85b28e37 0x106443881bd09a6 0x38c07581e10976) (w 0x6f6005814f124e 0x11ac27480530e35 0x15842ae860b08d7 0x242c401854b11de)) (q (w 0x3a407580e3037a 0x1640f08b1d124e 0x1660a7800b0976 0x102c1618cdb092d) (w 0x1e3c16b807108d6 0x1e043af89df14ae 0x38c07584bb0862 0x1bc438a8cde837b)))))))) (q (q (q (q (q (q (q (w 0x126c56745b38362 0x13a41ef853f1912 0x33f40ec846b12ca 0x23943fb88b90bea) (w 0x11141d9800b0b66 0x6f42d9c3b10976 0x38c07580e90016 0x3a42ad823b09a6)) (q (w 0x158c2b3856909aa 0x1c6e25d8059029e 0x1fc1718a510f71 0xdfc0a681ab01e2) (w 0x230c2fa851d195e 0xec40de84450766 0x23dc47f80dd0582 0x23b40d880e91002))) (q (q (w 0x21c409084d3002a 0x2c25d84d50e36 0x53c2b485670ac6 0x38c30540f180b2) (w 0x249c58e846b01d6 0x159c2b480f103c2 0x53c00584bb00b2 0x20040dd816a80b3)) (q (w 0x554078c88910e2 0x3a407580e319ba 0x5562ad8b4f124e 0x5ae37886f310fd) (w 0x7642e585a71651 0xb5c52b84e908d6 0x19f4308843113be 0x2c25d82930476)))) (q (q (q (w 0xec407180eb01d2 0x3a425d84d30b66 0x135466480e301d6 0x5542b185670ad2) (w 0x3c20aac55b0976 0x156c5a78cdd0832 0x1640aa84d501d2 0x1822078c4bb029e)) (q (w 0x295c07885670ad2 0x78458e846b09aa 0x2c25d805902aa 0x1bd44774059829e) (w 0x1b7c36e887e81e3 0x554078888a82ab 0x5564eb885a81e3 0x6f60ed83230595))) (q (q (w 0x341211dc2ad0e1d 0x1c2c63c8b5703b6 0x2f7449380e30e0a 0x342400584bb0552) (w 0x176413a862685af 0xf94171c2051966 0x31e42158425068e 0x10663d884bb0552)) (q (w 0x11b42d9c2050bb1 0x1e6c2b5860988d2 0x176220cca570832 0x182e1028cb30d82) (w 0x3a40d184191972 0x2c07186ff0e6e 0x53c49382d709a6 0x12ec1548bdd1a12))))) (q (q (q (q (w 0x138c61342d780b2 0x9de13b88808833 0x15842b1841905c5 0x249c52b87b105ae) (w 0xaa45ee814f0016 0x303a16bc0590976 0x95404787590432 0x1bfc3ab87190926)) (q (w 0x7840fe809f0016 0xedc1de87030e3a 0x2c37f87370346 0x78412689f4813f) (w 0x9343c9809e849b 0x12ec1548c79076e 0x95404780b0813f 0x7f404f846508de))) (q (q (w 0xedc1de81a3049a 0x78425d82a918f2 0x1cdc38c8a5701d2 0x2c07186ff0eae) (w 0x326a047c4bb09a6 0x1c145ab808f087a 0x25bc16280e30e16 0x31e45ee82d703c2)) (q (w 0x12ec02c82a91a12 0x102202cc14f0016 0x1fba047c3e700e2 0x1aac481409f824a) (w 0x1b6c37888ee8163 0x936378884c8347 0x83614b81970419 0x1d1a12ac6f1141d)))) (q (q (q (w 0x102c45183c30eee 0x1194274804d00a6 0x13a216bc00108d2 0xf9c03888a300a6) (w 0xb5c3c089df0e8e 0xbbc42042e38002 0x20bc058886a87cf 0x32c54d40b1802a)) (q (w 0x1ff4442829288df 0xf8440d44938fb6 0x1b6c00a84410d56 0x21a41f088608883) (w 0x2a6a220c6db0882 0xc400584bb12ca 0x19840eb883a8dbf 0x1b7c23581d91a0e))) (q (q (w 0x1b6c2208b83152e 0x1d941d884bb0d4e 0x2c94479849301c2 0x134c4798a59002a) (w 0x1b7a220c55b0976 0x12ec1d982e308de 0x211c269846f8016 0x156c25d824d0e2a)) (q (w 0x159c42681b110a2 0x11bc4ef44938882 0x218236fc0310016 0x219c23781b10e2a) (w 0x159c2ad82ed10d6 0x1c66378886688df 0x11043cf825508dd 0x1640a78b250926)))))) (q (q (q (q (q (w 0x10a441f4255924e 0x11062b1855b10b2 0x111c2cd819b0ff9 0x1584176886b0dbe) (w 0x12ec269855d0ac6 0x2c94220842d0882 0x1640a7892704aa 0x10b631085b284ab)) (q (w 0x1bd41b586d3115e 0xcc01682208883 0x222a237cbb30e1e 0x144451449385e6) (w 0x13a238dc2030dbf 0x1c0c08982030dbe 0x18740f946df8e82 0xdf465282548c3b))) (q (q (w 0x1c6c102846e8e3f 0x109421783470e92 0x12ec2718a9b068f 0x1b4a38dc0310016) (w 0x175c310864f1386 0x1b6c3a0c2050b66 0x27623a3c14f0ab6 0xa440c88c2f0146)) (q (w 0xb6c68287e10696 0x175c451864f00ee 0x20f434080dd040a 0x1d1c47781b1002a) (w 0x1bfc3b981650e7e 0x43c06581131862 0x1094292871b09d2 0x156c00584bb085e)))) (q (q (q (w 0x10960188059029e 0x15ac3ca8cc30dbd 0x53c00584bb084a 0x532212c03100b2) (w 0x10be29187d7035a 0x95449386090849 0x12ec269871f029e 0x2ecc1a388dc884b)) (q (w 0x138c10283ed1536 0x1b943a0456b8976 0x23b42ad800b0ad6 0xc440284251216) (w 0x53c02c8255124e 0x134c0a782550c12 0x124c42c44258976 0x441a385fa8927))) (q (q (w 0x8141f68a9b1766 0xc400584bb09c6 0x124c078855b0e82 0x3c622088408023) (w 0x14dc2a382f315cd 0x1b403b842f01e2 0x32c3b983fd1282 0x11a416b84e9021e)) (q (w 0x124c00884610842 0x2c25d84e109a2 0x4601880dd0ab6 0x91a078c01506c1) (w 0x544ce4247802a 0xd1e00a835e85af 0x28aa198c0150661 0x54194435f802a))))) (q (q (q (q (w 0x6ae00a81aa8653 0xdd21b0c0151309 0x5455b4375802a 0x110600a89d8885f) (w 0x62249c0151581 0x5400f4019802a 0x8e00a8022803f 0x1f0a2b5c0150d55)) (q (w 0x5455a45fb802a 0x1aae00a878a8c13 0x2f3238dc0151735 0x545bd471f802a) (w 0x108e00a84228e8f 0x2a4a3a4c0151565 0x544064757802a 0x5600a8a0c8eb3))) (q (q (w 0x1a5425d801109a5 0x16412a8927084a 0x2c341474011829e 0x2c38287130432) (w 0xb6c36085b28433 0xcd416982a70832 0x86410f81d904ee 0x1a0465b84310766)) (q (w 0x15a42b380dd084a 0x228c23783b10022 0x2c54786ff0e7e 0x249c01882051766) (w 0x86612a814f00b2 0x10c41d98715108d 0x214442089890dea 0x2c2378219109a)))) (q (q (q (w 0x159c21280590ab6 0x2a3c0a780110ad2 0x12ec2698255040a 0x86615783068023) (w 0x189c327827505b5 0x9de10285b30bae 0x2bc1708d0b0165 0x1c4c0cc827709c6)) (q (w 0x10c422383b3089a 0x442ae85630ac2 0x11bc3d88bc9029e 0x228c25d86df0e3a) (w 0x2ecc54786ff0e7e 0xc410280590016 0x233c2d9401184aa 0x2a3c00884270bfe))) (q (q (w 0x95400582051766 0x12ec26a84bb09a6 0x66c41884308023 0xc40058bc90e1e) (w 0x2ce1798888815f 0x46c04f427790ae 0xa3e08c87b8813f 0x11ac21b874517b1)) (q (w 0x12ec0768bc90e4a 0x87a183c00b00b2 0x2f6a20cc1d90516 0x16413b442780b2) (w 0x283c42642778022 0x113600c8812886f 0x1d4a183ccc3060d 0xb8c05746df86a2))))))) (q (q (q (q (q (q (w 0x1354269844701c2 0x16425d819b0b36 0x15742b088ff0016 0x4413b8425029e) (w 0x134c01883068023 0x4412a84bb09aa 0x9560058b708023 0x1c8c07685a90b71)) (q (w 0x1634003863884ef 0xb8e2b0855d1936 0x81410c88bf19c5 0x1db425d85a90f32) (w 0x2c1df8cc30b1a 0x109c00884bb09a6 0xd646274307829e 0x11ac15782e103ba))) (q (q (w 0x1c140898bdd0406 0xc1c2b385690f0a 0x134c1df83bd1986 0x2c0a784bb084e) (w 0x16e431c43078022 0x16a45d089c9087a 0x1096008800b0976 0x261c2d483010ca5)) (q (w 0x2c3c080af019a 0x1e2418c87a4815f 0x1d341818b8e8603 0x16c40cd83010ca6) (w 0x2bc003846b01da 0xef464d87810e46 0x12ec26a84d3077e 0x1584008800b00b2)))) (q (q (q (w 0xc1c0a7855d0ac6 0xefc1de82e2815f 0x2c0a784bb09a6 0x2c92057c0af0022) (w 0x8c3df42e380b2 0x2ff43ab83018032 0xbb428e81b11332 0x296436e85370a8e)) (q (w 0x2bc02c84371486 0xb8c00884bb13c2 0xb8e057805911e6 0x1f2425987190b49) (w 0x6c428e8c55041a 0x15a43c0855b10c2 0x2c2b384d3077a 0xc1c4f082e3164a))) (q (q (w 0x16405780110976 0x2bc50782ed029e 0x204c06482768607 0x1f1c03f8085041a) (w 0x6c428e8c73029a 0x213441f88470242 0x15a43c287810606 0x3741de82e30ace)) (q (w 0x12ec26a89e109a6 0x440058059029e 0x952106c0af060e 0x12ec26983bd015e) (w 0x9560a784690022 0x6413bc0230f71 0x313425284990eae 0x147448582550a4a))))) (q (q (q (q (w 0x4425d89e11186 0x5d212ac0af11da 0x30c41c38705052e 0x95427481110226) (w 0x278426980dd077e 0x2c02c84bb09aa 0x23b410683070022 0x10941064175815e)) (q (w 0x27245d98bc884ab 0x2412171c00b040a 0x257422082671392 0x3842ab845b0db6) (w 0x10ac29282e302ca 0x2134477868104aa 0x2c02c84d1104e 0x13540ba820d015e))) (q (q (w 0x4425d84d3077e 0x6c43788714815f 0x28ec6714255918a 0x156c3cc82050c42) (w 0x156c12a86dd05c7 0x27840ba820d029e 0x201425d80af0022 0x2c2057c20d060e)) (q (w 0x440a7855b0f32 0x23fc02c88510bfe 0x214c4354011815e 0x17fc3018cb705da) (w 0x16405788510022 0x1661ef84e88023 0x2be2348465080d 0x2c6011801f0899)))) (q (q (q (w 0x91a0a7c3791869 0x2c6c0c8417586f2 0x9da053c11f014e 0x1d4a106c019003e) (w 0x110212ac317063a 0xde461c42778c56 0xc1e1bc86d28607 0x1f021c3c6db07c1)) (q (w 0x32221f0c1a5035a 0x18a4212c5530a7e 0xc0c22044278fee 0x3cc07f87ee8857) (w 0xdcc1b68246889b 0x129629f8ae68933 0x1102259c621126d 0x322c35d864504fa))) (q (q (w 0x16363408617094e 0x16c62c1858b15cd 0x64011801f0049 0x1c4e18e8c968c73) (w 0xc0238ec549003d 0x1c3c5764301803e 0x327a391c0e701c2 0x92c1c747258772)) (q (w 0x1d3606e84d48e8b 0x1d5e24c8a19048d 0xe723b2c6fb1559 0x1abc446476d8e3e) (w 0x15ec44d46af848e 0x1e2631686408eef 0x6423c5c5831135 0x4643df479384f6)))))) (q (q (q (q (q (w 0x10c4504870e8f2b 0xcec4204797921e 0x19c0a9479b8fce 0x1e7e027870a82a7) (w 0x1e9634486e30d39 0xcc2249cbb50925 0x15a427247af9876 0xf1c2e343eb87d6)) (q (w 0x162c3c547c38c26 0x1f6e29585568f17 0x151c05847fd88b6 0xaa45f9480d8a6e) (w 0xa3a418c86f1033 0xcc53c428f823e 0x1e5608f87948067 0x308a41dc5631219))) (q (q (w 0x1b6c484486d8a36 0x22363798886910b 0x1ffa45fc0a50189 0x226a467c0e90a96) (w 0x226a46ec5370a8e 0x24fc2a38bfd0a6e 0xd3436f48f39182 0x23ac0d888f28dbf)) (q (w 0x241653182e891e7 0x156c2b189d71211 0x8ce1288232921f 0x47e08c811f0f6d) (w 0xc02489c51f0b49 0x200a49fc5830b16 0x154c252494181d2 0x19660ef8658894b)))) (q (q (q (w 0x139217ac11305e9 0xc94162460b8c16 0xaa465983570cb2 0x1a72192c56309ce) (w 0x3a419249458a42 0x2c07586ff0ec6 0x225c07184bb05ea 0x12ec26a82f901d2)) (q (w 0x1d8e2488aa4864b 0xbe444bc2f110b5 0x16da192c32512cb 0x18344bdc5a903c2) (w 0x261e2c589d2930b 0x1fac25286890c52 0x11fc561499d81d2 0x249a4cfc6a70d9e))) (q (q (w 0xc9417c888b133a 0x2676416884e864b 0x1b3a498c5ad1261 0x270e1f286a7085a) (w 0xbe44ecc2f71081 0xc96375832513bf 0x223a392c3a10e49 0xbe4441488f837a)) (q (w 0x17a443c4325864a 0x177433a869d0a42 0x280637582f9064a 0x7ca506c2610185) (w 0x17141e78a1984be 0x21e43088a97142a 0x19d434b82f70bd2 0x2204330865f0bba))))) (q (q (q (q (w 0x280417c83250bc6 0x1a5e1ef8408864b 0x1722500c52b1135 0x187633e85c30c3a) (w 0x2152515c07f1155 0x188431e4a3b85e6 0x1d6424d86449487 0x170c354871f078e)) (q (w 0x17b447246a98b8a 0x28c633e8a3094a3 0x2a5c11886670d51 0x23e2354c6110cfa) (w 0x1ff44ae4a798bda 0x2154412886e8ffb 0x2a3e47a82f305de 0x2a4e46088350d52))) (q (q (w 0x230454985f5151d 0x42547c6f3064a 0x2a3e5478a938bce 0x2a9617789a710dd) (w 0x1ffa556c0e9134d 0xcd442a833b14a6 0x294e5498325151e 0x12ec177860b10dd)) (q (w 0x23d2305c5e907ca 0x21bc3538a97178e 0x182c48483e505de 0xc9451d832514a6) (w 0x21540748aa48c17 0xc5419d83350ffe 0x182e37983250c16 0x294c30585e50021)))) (q (q (q (w 0x28ee33e88f48c17 0x2df2354c5f50d51 0x7c3d94a538962 0x315a547c0230032) (w 0x8c438f4aa58af6 0x14dc2a38ae69567 0xc945498886956b 0xdc412343258c16)) (q (w 0x186412d863c8c17 0x29c614e8a70956f 0x28aa55ec19d0b2d 0x9e431e4a2b810a) (w 0x197c4c286ba9583 0x23e42f185210d3a 0x25ea567c675118a 0x148445d897b8bc6))) (q (q (w 0x2b3c4e5800d0c1a 0x32567c6eb0cea 0x17dc45d88c5130a 0x272a006cacf0bba) (w 0x21642fb898592d6 0x3633a800d108e 0x21a2567c5e31659 0x18344bd8aed939a)) (q (w 0xc9437586750d76 0x2c3432f8944961b 0x21824a2c6eb0cea 0x18344bd4b0d8732) (w 0x1bac33a86bb1657 0x24f649e869c965b 0x2cb44348c530525 0x17dc4a2893d0cbe))))))))) (q (q (q (q (q (q (q (q (w 0x19d419282f1161a 0x26c2149c00d0dd6 0x2734192494585aa 0x29f2596c945107e) (w 0x11e41d8886d028e 0x1aec22b880d09a6 0x24f428d84b10cbe 0x211c2fb8b2d109a)) (q (w 0x12ec268800d0526 0x1d22006c6eb0cea 0x51e19883430c56 0x126c149c62d0c75) (w 0x24f61408ac090db 0x19d44e589dd10e5 0x1ebc3f84ac183c2 0x206c462868913f6))) (q (q (w 0x12ec5608521165b 0x14844e54ac1862a 0x19d456088bb11f2 0x2b042fb8b2c9583) (w 0x21b41804ac18976 0x2b3c30685530a7e 0x30cc40587e90662 0x1bac1cc832503c2)) (q (w 0x21a2436c5f7064a 0x2c344368b2d8732 0xe6462f486d864a 0x2cb419289a501d2) (w 0xc941788ac110da 0x2612436c00d062a 0x261642385f70cea 0x31cc14e80a302f9)))) (q (q (q (w 0x6743e38087096a 0x30cc3f3833101aa 0xc94600810f12d6 0x20fc4238807062a) (w 0x6c45fe880c82fb 0x5f4426851b134b 0x211c4a2898510b2 0x36375800d10da)) (q (w 0xdd43148a010da1 0x257430c86170e92 0x1a4436d86a7106a 0x146e3c589d682fb) (w 0xc7c436c7ff0aa6 0x78419282cb0db6 0x2614074886c930b 0x3436d88f510aa))) (q (q (w 0x259a436c00d1212 0x2fc04a81790932 0x6743ee8087014a 0x14fc5d2889b0b2e) (w 0x1ffc2a98121034a 0x20d419285631866 0x233c49349859182 0x26164c288eb119f)) (q (w 0x21b203cc19d00f1 0x21b60068855130a 0x25bc07587130b99 0x21bc154820505ea) (w 0x215447a81e110da 0x12ec00688fb1152 0x964322400d864a 0x278c12f85c48b9b))))) (q (q (q (q (w 0x19f432f8661152e 0x97e2f986eb0c22 0x1a9c4ae8be50661 0x2312436c6110cfa) (w 0x27ec3f8886d13ee 0x148440d8861040a 0x1a7419284bb05e2 0x17cc33e86eb04be)) (q (w 0x97c34e896b001a 0x3433e86eb0be6 0x278c2e685c492d7 0x1aec29f8667174a) (w 0x17362fa86110cfa 0x19bc24c812105d1 0xcc44f1893d0cc2 0x24f63ff85cd0686))) (q (q (w 0x26164f182590b89 0x19f449380e91279 0x17d442a88350c22 0x24f6006896b1182) (w 0x14fc5d282931135 0x18442e683310aa6 0x1ffa149c5f5106a 0x24f4437829318a6)) (q (w 0x2154460800d064a 0x1264189429392d6 0xa840bc866f048e 0x31405f8985053a) (w 0x6743ee80a5010e 0x154c2cb889b032a 0x23ac2fa88350d62 0x184429f8ba50de2)))) (q (q (q (w 0x56c5d245cd8cfa 0x9fc14089670c7e 0x126409082e904f2 0xcc44f186610cde) (w 0x184433e85cd0686 0x1ffc2b185f5106a 0xc9436d89091866 0xa4c17d86f111d6)) (q (w 0xdf4006896b1182 0x64c47c400d864a 0x5d61b881748503 0x21a434485e91386) (w 0x1864416882b11f2 0x17bc14042938dd6 0x19d4149895d11f2 0x1ebc3fc42818dd6))) (q (q (w 0x2b62149c82b11f2 0x1a2414943438bde 0x3a418a834311f2 0x2bb2140c281124e) (w 0x26741928281105a 0x32140c00d05e2 0x1a245654293905a 0xe6447c43438dd6)) (q (w 0xa4c43488e50686 0xa06140832505e2 0x213c17888a5107d 0x2852140c00d0502) (w 0x19d454b86671306 0xa4e2f986110dd6 0x202c439886d0fd1 0x170c2d385d68687)))))) (q (q (q (q (q (w 0xd0c2e6c205147a 0x19d42f986110976 0x249c4e280e90dd6 0x12ec17885e907ca) (w 0x17a41f285cc8687 0xd0c178851f10ce 0x17cc34e86110976 0xd0e375825f0cea)) (q (w 0x2ada2e6c4990321 0xc2c4368345085a 0x21344e688591386 0x17a4178883f0a3e) (w 0xa4c1a18807115e 0xa042f9825f0d3a 0xff4192837d09a2 0xa063758675001a))) (q (q (w 0x24321a1c1210299 0xa0447584bb121e 0xc941be82fb001a 0x20ec48446b18502) (w 0x12ec47586b10db6 0x21544678281001a 0x484639400d8502 0x127624e80be8503)) (q (w 0x219a358c70b04a9 0x162c54747af85e2 0x1964162486d8b06 0x233e1558978915f) (w 0x248249ec30b0689 0x6c437689130a8e 0x53402185c89243 0x88a4b5c085079e)))) (q (q (q (w 0x1ec455498380e2 0x270e2bf8b8c933b 0x1e5206bc50501ad 0x17d43e147958242) (w 0xfde36e83f68f87 0x294a404c5e31011 0xe944ea4a018de2 0x17ee2c485fa93ab)) (q (w 0x2f2250ac24f1689 0xe843b94a3d8016 0x1dce2f38cb08743 0x1aba529c00b1931) (w 0x1b6c0a346af86be 0x29e00d80a6828f 0x320a104c20913fd 0xdac19b49ff8542))) (q (q (w 0x269628e89a4866f 0x29a2f0c5e1155d 0x128c4ff40a78876 0xcde373833693ff) (w 0x1aaa557c2f70019 0x20ac1bc8ac186e2 0x6c45fe4acb8d4e 0x2bb61428c3695b3)) (q (w 0x2c3632f866b05d1 0x254a2b8c5710eed 0x2a9c3ab47778bea 0x9dc3a447578932) (w 0x1b6c340883502fa 0x584189417d9706 0x254e1a583d684ef 0x63a553c04b1155))))) (q (q (q (q (w 0x66c06a4b2d82b6 0x2d164e6886e9677 0x2d12192c2ed064a 0xc940064b4585da) (w 0xc9655788eb1212 0x325abc6210f31 0x1e2c1834b7185da 0x2e5c31488350d5e)) (q (w 0x3436d8b830aa6 0x1e5a183caaf064a 0x14942f184d3077a 0x13444ae845b0aae) (w 0x22a447d86810976 0x1ffc49380e101ce 0x178c5ef47978db6 0xfb45e3416d82da))) (q (q (w 0xa2c10c816d0e0a 0x230425386170c82 0x8142d4882d0f16 0x23ec25d83790da6) (w 0x18ac13386db1152 0x39c41a87970882 0xc1c3ff892701c2 0x3447a8b7110de)) (q (w 0x1b4a0b6caaf064a 0x9ec5d283078a56 0x17a431e863b1182 0xc1a1f6c62b0bba) (w 0x163431e855704f6 0x18ac1cd86110bea 0x1b6c3538a970882 0x1b4c2ad8a7a860f)))) (q (q (q (w 0xfb418388c106f2 0x21bc220862b040a 0x1b6c0be8611152e 0x5f641a86a709a2) (w 0x12721bcc0810299 0x5f40b643ed814a 0x5b6192800d155e 0x340b682f711d5)) (q (w 0x5f607487e882db 0xc963f880e9108d 0x23d224ec0e90ff1 0x163c4798aaf105a) (w 0x27aa2c6caaf02da 0x159c39147938f26 0x23742b88a848e47 0x16322b8c1b10a8e))) (q (q (w 0x10aa2c6c16d0de2 0x6c42be895d027e 0xbd4391890c8857 0x2424176886f07d6) (w 0x15c42a587ff0856 0x249c25d800d0c22 0x19f441a88a911f6 0x5b42c788f30b1a)) (q (w 0x360b686f1155e 0x5b633a86891299 0x18ea1f5ca930019 0x2a5c25884410c56) (w 0x184435386db060e 0x19f435a89f0860f 0xa2c50986448857 0x177c4154571871e))))))) (q (q (q (q (q (q (w 0x145628a869c8b1b 0x21da35ac90111e9 0x7960f282cb03ce 0x1ed2391c5510fe1) (w 0x5c00e87e50aa2 0x1f3c3fc47978042 0x23ce2358ca6905b 0x1f3a493c28d1701)) (q (w 0x2940c847cf8bda 0x21d2557c57b129b 0x3125b8c5370a8e 0x2dee052819108e6) (w 0x2df629d854d1135 0xc025c0c27b048d 0x18e25c6c53b0a9a 0x154431cc53b0a9a))) (q (q (w 0x2ed650a85b69737 0x150c5e3c54b0fe5 0xd541c081e49793 0xc641908752979b) (w 0x1304350852897b3 0xc8c3a94bdd8ace 0xeec4bf4be58636 0xb1a0f3c1e71052)) (q (w 0x1d14165497f8556 0x15c2754745863a 0x892089c11305be 0x8c1d44be7852e) (w 0xf541e88443003e 0x2ff6223840887a3 0xd1a600c1db0005 0x6fe0df83931496)))) (q (q (q (w 0xe3c1c5834f16fd 0x141548c00981f 0x162c6124c0185aa 0x14ec2a680b09833) (w 0x1bfc39080ee9847 0xbc16240ef8016 0x30be2618cc69853 0x139a618c6510589)) (q (w 0x30de0778d010986 0x30e61ac81fd13cd 0x313e07b81070fdd 0x31563df89a30049) (w 0x309a62bc0a1017d 0x25bc15486590222 0x1fda62fc2a916de 0x1c2a63cc31f0aa2))) (q (q (w 0x213263ec0df01ca 0x31f45f24c838a86 0x322e154820e98fb 0x30b264bc2f91115) (w 0x18441e585f515a2 0x7dc1694ad18cfe 0x326633186650216 0x2c4a64dc0e51051)) (q (w 0xb1464fc2cb055a 0x18342258afd062a 0x20440f085111392 0x317453d4ca587d6) (w 0xaa46134ca98b66 0x32c629d8ac8995f 0x32de2a686a7152e 0x160c4368ad11591))))) (q (q (q (q (w 0x10bc4d3830301ba 0x19fc6528cb7062a 0x43c1b58c630a9a 0xc0e154820505be) (w 0x81418183e51951 0xc0e0d7836b0bce 0xc0c652c53b0885 0xc0e2a6836b18c6)) (q (w 0x1534631853b15cd 0x126c65188789953 0x96c32083b1090e 0x17744d380dd09be) (w 0x257448e8ab7062a 0x91c57386190c52 0x53c65483710a76 0x19fc181880f0b62))) (q (q (w 0x78428843038a9a 0x53c348893e956f 0x328e1b5842f002a 0x14ec65cc2ef0601) (w 0xc0c1b58c630a9a 0x216c1bb8ca89987 0x23e2181c3031986 0x138c1ce821d1566)) (q (w 0x81465982df0696 0x6bc17788730552 0x25a44364cc3907a 0x10bc651814f0ab6) (w 0x2bf45958cb69947 0x153433f85e71946 0x329428b836b18c6 0x2cae1b58c630a9a)))) (q (q (q (w 0x642651c5e912d1 0x28c5bd818b1372 0x91c2c1814e9373 0xce419588070162) (w 0x2dee1b58c63066a 0x1b4c59a855b0b29 0x2a8423786210ef2 0x78c2da8a090f32)) (q (w 0xb5400282050a22 0x1efa237c5a90bbe 0x640cc846f05d6 0x305c00f80b10046) (w 0x32dc29d86390c1a 0x318c5bd8afd045a 0x154433f83eb0a9a 0xbcc42c42eb86d6))) (q (q (w 0x16562488cce88df 0x7b43bccbe90b95 0x11be175846e966b 0x2b9c5bdc37118c5) (w 0x2dec1234be98d56 0x2e0c3c5814f16fa 0x523c5c8350a9a 0x19ca00ac33901e2)) (q (w 0x7540eb8443098e 0x186412d864081e3 0x216c18f87e896f7 0x2dee2398b7a982f) (w 0x83c56485f30c39 0xebc18f8673054e 0x7c31c83ad0752 0x32a422180230032)))))) (q (q (q (q (q (w 0x1a24353867f18c6 0x329629d85510a9a 0xafa60cc6291831 0x19cc652837106ee) (w 0xebc3448443075a 0x1a9c33f8019003e 0x153429d8c190046 0xdc62fb8514857f)) (q (w 0x1d3c58480730e09 0x2dbc61c824f06ae 0x25ec4f382211766 0xaa41028cbb0bc6) (w 0x14560f082d5000a 0xaa44bd8a81041d 0x32a612f869c994b 0x21344758ab711c9))) (q (q (w 0x32de2a188ee956f 0x239c1be8515197d 0x2dbc63e451591ca 0x331e1548c3912de) (w 0x22e43eb83e5199d 0x1904243849b0946 0x14ec2a68c890c5a 0x18441cb842f0bce)) (q (w 0x4c41ce4ccf904e 0xbbc43381af19b3 0x23ac4138ccf1566 0x1c7c3c44ccf909a) (w 0x274a195c32b085e 0x18a4348874916f6 0x190413d8c628e3f 0x322445288b90936)))) (q (q (q (w 0x1d24433853b0d72 0x153441384410c56 0x32644c3427b9706 0x229445c867f0212) (w 0x2e0c314874910ce 0x14ec64488e5104e 0x9ee472827b0a9a 0x1f5a35cc58b029d)) (q (w 0xa2c14b86410946 0x261e1b58c628f13 0x274e29d854d1911 0x2c0a5bdc4430759) (w 0x83c28883b519ca 0x16a42f581e11012 0x2076102881c9933 0x24341388b2f0f51))) (q (q (w 0x2c4c38285e11542 0xb2c32880cd0062 0x2bf4066c315041e 0x20242db844b0c1a) (w 0x176c2d481e11392 0x2132138c6bd07d6 0x1ae4305427b84f6 0x19fc65245b798c6)) (q (w 0xd2c62e460b8d4e 0x81465985b314f6 0x179c30588bb07ca 0x1834066895c8c17) (w 0x20442ed85110896 0x1af41f581e11392 0xe8c2f040cd8b52 0x179c06643a386ee))))) (q (q (q (q (w 0x162c2c18ac88f53 0x182c3d4886913ae 0x1c2a305c54d0cfe 0xab40188b7f08d6) (w 0x211416586510556 0x17b40f08b1d041e 0x1fe2550c3890f53 0x2b0257ec5510336)) (q (w 0x1884589c6d3029e 0x1e6440d884710da 0x21b62a686a7114a 0x2b2c597cc631961) (w 0x15344368acb909e 0x211c1d1883e90db 0x1d2449f8b128747 0x9da3a4cb830d4e))) (q (q (w 0x2a3c43082bb06de 0x18a42f086ab0882 0x1a9c3a486210c56 0x275c2c580f084ef) (w 0xe8c13b880b0d22 0x21b42a686a70cfe 0xbb442740f18c16 0x182c43680f110d2)) (q (w 0x78458e881c81e3 0x10c21b7c5df04ef 0x2f742c9848d0912 0xbc387859702ce) (w 0x30bc00589a7058a 0xa2089c2a90226 0x30bc0b3c0ef0ece 0x158c61c8cc71622)))) (q (q (q (w 0xe8e1548b6f0016 0x194426086231931 0x21e2305c90d0bc2 0x182c430874985de) (w 0x1d9e2ed8cdd0ac6 0x159c218823b1931 0x182c22583bb0477 0x118455b88111392)) (q (w 0x239c45c89d311de 0x1a541b787671132 0xa3b3c2c101e2 0x331c588832303be) (w 0x30bc2a887f90226 0x227447882a91872 0x220447c8cb50ac6 0x3c43b388e51176))) (q (q (w 0x44e2a888028007 0x12640c585310321 0xa8405d84af15d6 0x1f8409081ad0946) (w 0x18ec145822500ee 0x1444310860d0c7a 0x231443981e10bc2 0x273a05dc5df107a)) (q (w 0x66c2efc31f0f52 0x1c9c30587230ecf 0x1a542fc80bb0ac6 0x2ee00180f106de) (w 0x178418f86c11541 0x23bc2a887f70c16 0x3c405d88991172 0x15443fc40bb8006)))))))) (q (q (q (q (q (q (w 0x23e42b18a65103b 0xc05d88e510db 0x11bc445400381e2 0x211c17988788177) (w 0xa7401a446f914a 0x7da49fc235113b 0xadc172803f14aa 0x11ba01fc80f048e)) (q (w 0x7de0018bdb0006 0xb962b1835319d1 0x2e24237cbd9191d 0x15745c387811543) (w 0x200c0cd8a650ac2 0x2c2a882e51206 0x158c53287f085cb 0xb9617288c50aa2))) (q (q (w 0x29240cd85510fcd 0x66c53b4ab790b2 0x2adc2a88a591492 0x3c400181f705ca) (w 0xb9603b8be683ef 0x2e3a55bc8a5141d 0x2adc4264b13869e 0x7de00181f71172)) (q (w 0x220255bc2f3109d 0x158c3fc8ab714ca 0x7dc47288f90aa2 0x22fa001c0f10006) (w 0xc0a078c2a3010e 0x19fc06641f79656 0x22fe1b78cdd0bda 0x2ade05d82eb1081)))) (q (q (q (w 0x53c5f448bf917e 0x1534353853b0b62 0x2ec16082eb101e 0x22fe45f80bb8582) (w 0xaa43f183a3041d 0x158c2f68b4707d6 0x2945c643a383c2 0x1f2425a8087018a)) (q (w 0xbbc3f4819916ca 0x158c2cb8551032a 0xa8c052803496cb 0x21c1f94b898f8a) (w 0x6643e585170242 0x164c3f58ae7090e 0x216c2a8853b0a9a 0x165c0ca83a316ca))) (q (q (w 0x3c43e343a38ac6 0x1f9c05884870332 0x154429d854d0b26 0x3352078c19505e6) (w 0x29221f9c2050696 0x20a078c56301e2 0x43c08f84eb07be 0x47e08484b518e6)) (q (w 0x29240cc87cb0a2e 0x3c442085510fd6 0xc45f83a30ac6 0x23e40fb82ea81e3) (w 0x29456441f79102 0x21c29d854d018a 0x6643ec82a3096a 0x29240ca85510ff2))))) (q (q (q (q (w 0xc07881f71102 0x19fc138827a81e3 0x23ba0fbca5111ca 0x3c443f81f70a2a) (w 0x3c6078887f12b6 0x162c40189d70fd1 0x7de2a886391006 0x3c41b785db0ece)) (q (w 0x318c35c8ac084e3 0x2e8431342eb8d4e 0x338a1b7c7a70f32 0x318c2cb834b040a) (w 0x21643f380b10336 0x145617586388747 0xb8c2cb819b0fca 0x1e0423742e38aa2))) (q (q (w 0xb843f08351091e 0x18841ef84e31472 0x2c1028799043a 0x156c230819b1206) (w 0x66c2cb859b0aba 0xe8c171880315d6 0xb8e2a8853b0a9a 0x202c41f82eb0601)) (q (w 0x66c2cb855b13ae 0xe8e2a6853b03ee 0x85656782150451 0x11be22384491671) (w 0xf5c1c78a7317b1 0x66c3c08b0b052e 0x111c22485b48bb7 0x176e2f685a90bb6)))) (q (q (q (w 0x165c2cd85610aba 0x22c42a888030336 0x9c417183a31206 0x9c6078800307fa) (w 0x28dc16d85d11389 0xb8e1a983690d92 0x30da1d1c3850f51 0x2f3451b47a98052)) (q (w 0x89402787a9192a 0x1d9c2cb83a313ea 0x1c9c1f585ed03c2 0xe8e4e68563168e) (w 0x202e2a88a770fcd 0x27341d18a490336 0x2cba138c0f104e2 0x9c418f838b0696))) (q (q (w 0x9c440e80f10a9a 0x9c457e854d1596 0x3c4138886d01e2 0x19fc066827a84e3) (w 0x33613888e514a2 0x177c4268805141d 0x294444c85510fee 0x33447780f111ca)) (q (w 0x2014433427b84e2 0x21c0bf814d0242 0x65c3eb8517014a 0x15444e987f70936) (w 0x334477827b032a 0xc078827114a2 0x341c33086d08007 0xb1465981d90696)))))) (q (q (q (q (q (w 0x18444ae83150552 0x1a9c18184db0cfe 0x2cac0aa40cd8ab6 0x3362ad8303019a) (w 0x20f4575832b1985 0x14ec30880cd1116 0x166c2438ab70a9a 0x25a443c40f18b2e)) (q (w 0x341c33081d7002a 0xc5415482c503b2 0x1c7c42d85b1070e 0x136c595880f15ce) (w 0x19fc4ae80cd0606 0x3362a6853b0c22 0x128c66e832b19b1 0x2bac0cc87e116d2))) (q (q (w 0x334445883d1006 0x153429d85510c22 0x179c55b80f1032a 0xd5c45740bb8176) (w 0x3361548b6f185e 0xb145b78b4b0cb1 0x2d1c1548c2f019a 0x14ec1958cb8819b)) (q (w 0x6645c440f18a9a 0x5c00e87e50886 0xce406680f10042 0x15443938563062a) (w 0x3c60ca854d0a76 0x743f281990f89 0xa8c5598021002e 0x1a7c36186210c82)))) (q (q (q (w 0x158c30880f1152e 0x99401a40f18aa2 0xc340c540358186 0xa841a2893d02ab) (w 0x216c132c121006a 0x9c61608315019a 0x1a7c1238b670d85 0x9c413dca970462)) (q (w 0x6643e580a5127e 0x3c440787eb15ce 0x154439385630c22 0x3c60ca854d0a76) (w 0xcd4403832b0161 0x7443bc880684e3 0x1b0c31086411566 0x2a5c333866b0d3e))) (q (q (w 0x14ec308867f04e2 0x2cd412342718a9a 0x2a5c11886670cd6 0x1f2c052893f0882) (w 0x21043f58ae70332 0x121c0788271101e 0x15342cb8593032a 0x184433f85510a76)) (q (w 0x2ee00180bb0ac6 0x29ec48682171861 0x29414580c481e3 0x3c42c8838f035a) (w 0x10243f0848700da 0x23141f28763080e 0x121c145864081e3 0xc02138c599071e))))) (q (q (w 0x1b441f286910b66 0xd2181caeb151e 0x120c3f08339835a 0x18842fa83030c52) (w 0x156c24386410c8a 0x166c14582970696 0xc541c7838b0b2e 0xe1e0988c628607)) (w 0x1544401863903ee 0x3ef 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,77380587534781438852276311),(2,1491011),(4,15302434965),(5,67),(6,139096274690133),(7,1148555359906676919),(8,66527433515093),(10,9408979023550479835298),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(19,119989023840511190087385094),(20,57177826041861),(25,3136216737647807332357),(26,515044718533180521813973803150),(31,2542568099466912704768038697973881117482680372),(36,46733606690845),(44,109407246106646),(48,11678310543),(50,9335115478367811158180),(53,7305658333200229924999),(60,653661659850430338636724617220),(65,65289853509024612403519621),(69,1130525566757953671),(70,1153061707238989887),(71,468422194901843975),(79,1008906931979452512),(83,999912927468421255),(87,468426593351049284),(88,981897982156111924),(89,16912916544),(92,90713400713236),(93,633901772937306004313124560960),(102,38386863152499789184557109),(104,9002984002601856114836),(106,571992890830938144),(107,122060220833975),(108,116010960257179),(109,125908377215123),(119,3099179116718851145732),(120,345761282622858326632884357958299627782197),(124,118209647976595),(125,117110270566547),(133,959382182841196677),(137,1144053407868239900),(143,4381527897601103184160387257524288),(151,999917878961954963),(152,12818243637),(153,999917878962151559),(155,972895731307626663),(163,9408978992213727133853),(167,140754602934447),(169,999908529421893767),(170,7010614031154278482062),(179,144297005242303993884846205946232215584774),(181,141304223498304),(182,1148557009912398040),(184,671072082297528349),(185,436884902144081949),(186,140200551743650),(190,6715317451105015078933),(191,7674566192526900969608),(201,468429892288585781),(209,141304223744096),(213,8301953676907440742550),(217,1153027620231151761),(222,29140078272532),(223,62871263923449768778539150),(227,1153049061915222125),(228,1121518367436087446),(229,99515802632276),(230,1031448024021803144),(231,1153045214564909201),(242,2150185501824687082370019671310342),(243,3837377671029682503685),(244,10773348927599370608644),(249,98967590576260),(250,125356406571173),(251,9445872493551459672092),(252,125356406513796),(260,57178296033327),(262,138553096519884),(263,55529364168754),(264,11678310534),(265,12215181446),(266,544996035299942449),(268,441397847418920998),(270,66527232049190),(276,66527836282918),(278,140200686092433),(280,1153060608197230779),(281,32038895677780574146437148),(285,11602018585695060020910841832609298635950154366980),(287,35738288914449),(288,140204712927415),(290,292768063861006357),(291,102266259734690),(294,1157564204535513140),(298,14905446628856040955950),(299,13429698115552238018580),(302,4381525419301992269962623283429508),(303,1139547611500159156),(306,34564065977393061219147352478342848654),(312,633897239907681874820418994208),(315,57181383090229),(317,348491185349623390421842484573704329093214),(320,972888032712753297),(321,67102983767830900373586054),(327,16912670852),(329,9335174023512558469308),(330,144294679032498808326202026140991415001134),(338,113263121064103),(345,163425616602537183589726994436),(346,113263121064079),(350,7748456756011550802067),(351,633902378470289148073362227253),(358,9408979023552627589310),(363,77379554463061318557016224),(369,4685909895568966557751),(370,468414497783316497),(371,53331213426705),(373,9445881522746383835298),(378,47834259185671),(383,33539064520742),(384,981897982156128310),(385,191584781203119070953204385989637130469315021397041184),(387,631425893153955256571476222114),(388,117107652263952),(392,77379554490087314904318097),(402,7379508363184359145493),(403,292763114984939537),(404,869298643609600157),(405,633901773380005391369460228258),(408,1139514621251829917),(411,9408947485158948487325),(412,62871669742819887648219278),(417,972878135564599432),(419,106115691282594),(431,851279847053607069),(432,105015844151461),(433,106115690905654),(436,69825297276990),(439,1765480329940230190),(440,9445854497302812205257),(442,1148522920622260386),(444,7969714098256210960517),(447,125909182521477),(451,1153061706231373877),(460,69823350890549),(461,1148557008569802909),(463,80273342496835),(464,30225949719762040749342724),(467,454910297112125460),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(480,11953868503918762827780),(481,11953940561512800755716),(482,11953940565911115702276),(484,7969916788280344584325),(488,1031444175731146949),(491,53330676531217),(492,954875284611965060),(493,1026932878649892996),(494,1031442526463713481),(496,10804756496),(499,100617394061364),(501,16979255381),(502,7637857358011517993096),(503,12027664488512367419398),(505,105011884048439),(507,1148557009711014095),(508,113263121064070),(509,117661570228358),(524,97317852872742),(529,1031448024156020871),(530,1139533864852758624),(531,9408979019704268750876),(532,140204712902839),(533,77682819007702244306624594),(534,131398619414583),(535,1139516821281816738),(536,15053020595190753755202),(538,923326993851793540),(539,123151745204276),(540,932334193106534532),(542,55531042127949),(543,986377388634980484),(544,1139514621721690274),(545,119860593524899),(550,1008892638194090080),(552,1153052362061488304),(555,586853704731496090487578239174),(565,468422195505561607),(567,57181383303245),(585,9445881518899099697314),(588,105015642783906),(590,8412417914134711410709),(594,1139523968308584512),(601,131398619668550),(622,2576128490155799620174094440783916),(634,999917878962077846),(637,1013428127551529110),(639,69827176439887),(643,9445746397715669524640),(648,66527702065188),(650,633902378470127000892577382428),(653,77380661434360917910806648),(659,52232909922324),(665,8191327264454791561351),(693,9408979010355669147810),(694,311992929939422362203222278210),(696,77379960363427502316027936),(710,125355265302633),(714,468427692459999249),(725,77380661366800326631866544),(729,60480119423031),(731,1153061706232332450),(732,468429893161099269),(733,9076798003793396162695),(734,1108005919353659542),(735,4949484888639168088682494141178004),(739,1062977070777794724),(742,67102135271651103980306574),(749,164714279909441923991849027221982500364317),(752,60479918235721),(765,1148557007630278818),(770,3837377684225969987616),(771,609133602644441528049540972678),(772,9408947493955041632418),(773,314473343711195621444869963829),(775,200118431744044),(782,76473118411324069168709764),(783,73752924623204367514050724),(787,1648386740299874350),(791,139654017433774),(796,1139527817538797596),(812,2576128482901506738140630264987654),(829,16712114228),(838,9445877009802585309358),(843,896273505350877192),(844,69825095983177),(850,118209647952019),(852,77380587539272392754299042),(853,77380587633839737786450082),(855,9408654724793481052317),(856,2150098845719558045365482201071620),(858,74961813071872313356689428),(860,140754602811567),(873,1153061708313116862),(874,1135032463845400645),(879,14905446628856175190060),(892,262463238002862224959869075460),(894,270245118056210471),(895,1751936540138848260),(896,141304157642816),(897,1769950938648330244),(898,1787965337157812228),(899,46732801245204),(900,1751958533056086060),(901,1823994134176776196),(902,631424986976067851716553605270),(903,1842008532686258180),(904,7748447747163028619411),(905,454899300049502253),(906,1153045214564786336),(907,3350793),(908,1157564204669730870),(909,9408947485158948569250),(910,1013429776751501447),(911,77380661434338376915804322),(913,1139527817135456284),(914,262470492295739760873408970758),(915,69825498636355),(917,3252503),(919,1153060608666992819),(920,3350807),(922,2150158271677774283444292021501996),(928,9445881505697040482359),(929,3252517),(930,292763115857379348),(931,65894390187793823386845316),(932,109963444289600),(933,1769972931565568044),(934,9999917138),(935,1783483730447679532),(936,14352044320389790793794),(937,1819512527466643500),(938,1842030525603495980),(939,549700692145365843807141281937),(940,981897982156251301),(941,3285297),(943,14499618272979467206722),(944,14794766178158820032578),(945,468427692459982865),(946,17248821312),(947,299612018463067495667729866781),(948,3187007),(950,77378373754336014845100192),(952,1139514621720789020),(953,66524144861192),(954,3252549),(955,9335151505515361149124),(956,4949492320208892343561805540769956),(958,3318087),(960,14942340130748496445506),(961,9003056068993060544676),(962,14610298737421724516418),(963,468429890946179080),(964,633897239908253894097582432305),(965,77380661434360918514770040),(966,262472305868950137102397882384),(968,3318097),(969,628940642424331268322118254734),(970,10134519862),(971,139099160346652),(972,7382802487),(973,9334903780586948034588),(975,14942159958721828036612),(978,9408961008055076266200),(980,2109603357804395248425532959924230),(981,80273342496875),(982,1026900988382969956),(983,136904230830134),(985,900800198816596040),(986,954843394345042004),(987,864771401797632064),(988,138548264091780),(989,1143994578694602878),(990,963850593599782998),(991,819735405523927094),(993,125907840344228),(994,657604719426961424),(998,7932955736241568268438),(999,544994935318159380),(1005,1008928926306238620),(1009,55529028624404),(1014,1148518522240155798),(1015,1008886589873487968),(1022,5192928284428424283132886750036124),(1026,572014333119701047),(1028,6778552373),(1029,1139527807337398300),(1030,1139534414608760884),(1032,66527232032821),(1033,810728206269186100),(1035,3837377668281373466660),(1036,571992890495377430),(1040,58280894718005),(1042,6778445877),(1044,454892702778163205),(1046,68914527588630798256013332),(1048,74960116002972966844801046),(1049,9408979023553500029150),(1051,9445872504002324045969),(1053,572010484829143113),(1058,468429891147628597),(1065,572024230267854903),(1070,9076622340864584368191),(1071,1134992872366907445),(1078,628950012927738424258332385345),(1082,981901280825409620),(1083,2150098844208105591415719610859524),(1090,1157564209099161720),(1094,1157564209099112512),(1095,262463237818372264576107577350),(1097,8449581680390435315848),(1099,136902083084342),(1101,1117012568181407864),(1102,515044718016653673351596875918),(1103,941309501624598536),(1104,9076798003793396162710),(1105,88255422205023813929861124),(1106,55531176271927),(1107,17282012711237326575327518455906025508),(1109,1116972980930379896),(1113,9371972920119111884869),(1127,2150158270771006118239079124811820),(1134,1139547060267761784),(1140,2398355985748178935845),(1145,257517825333444957624565121028),(1150,292763115253374996),(1152,454899300049330196),(1154,609128766018704253260907282575),(1158,51682885648457),(1159,633901773822614611312606175319),(1160,1139547059461750812),(1161,9445854485756463677600),(1162,40546078736255367981918653396590559296),(1163,6383316631413488566420),(1164,468412847844802582),(1165,51682885574678),(1166,1153061708313116883),(1167,572017629976780822),(1168,9335174021313266614324),(1169,51682885394454),(1170,34088551882774),(1171,69823350824992),(1172,57177154953221),(1173,140202229817554),(1174,6936791011218812985484),(1175,10134519894),(1176,130307497295924),(1177,130306355789908),(1178,138549270413376),(1179,60480119676998),(1180,8006697641899207491636),(1181,119305065365576),(1182,7084410015749225414812),(1183,62871669679760696772010126),(1184,9371648620261259255829),(1185,936835043887792261),(1186,16711606324),(1187,1153058410315186389),(1188,9445804952206936891567),(1189,119303454752840),(1190,8191286718314249896081),(1191,119303454769224),(1192,468429892288585764),(1193,105009870544913),(1194,977386677893398592),(1195,135255031472338),(1196,69826371108947),(1198,9445881522748867313852),(1199,999917878962102407),(1200,572024229194113079),(1201,9408852905719019782279),(1202,16710631478),(1203,855770251199168654),(1205,4949482416688578074037550645952645),(1206,999885439275024526),(1207,30240126828564),(1208,136905774579798),(1209,1148536666665304214),(1210,139104663568468),(1211,1143996227424780340),(1212,262470492037476332793191841836),(1213,7248584757),(1214,7933005284632488460420),(1215,32989308690452),(1216,972863841108033671),(1217,468414496642482183),(1218,73753182904656193364852913),(1219,140754602811585),(1220,810736450055700532),(1221,954851638131720256),(1222,88521222914112),(1223,1013428677844263047),(1224,1013428677844189334),(1225,69825498669118),(1226,9445872507302470000848),(1227,46733808001044),(1228,1153061707440652496),(1229,139654017376430),(1230,9150242665829321703544),(1231,9445881522749001294014),(1232,292763116192899092),(1233,292764215905853460),(1234,9445872500153563643956),(1235,32989040254996),(1236,7933005263191206428817),(1237,999917327528231054),(1238,9408947493956988068030),(1239,136903425425460),(1240,16710549556),(1241,136903425425462),(1242,9445872513900546457788),(1243,571992890495352870),(1244,42207532655818064223487422742362464392),(1245,628941247698974383220416757902),(1246,8560320698775009566884),(1247,8560262140434176311432),(1248,45633759518740),(1249,1148538315932745878),(1250,572010484829143110),(1251,1139547610493419735),(1252,66527232188423),(1253,1148554810553598168),(1254,572010484829003831),(1255,292763116058705949),(1256,436900845800923153),(1257,1139533865322922080),(1258,32039670540121858879045636),(1259,1153061709319749815),(1260,136902083084340),(1261,1013420427144495249),(1262,32989040255012),(1263,16710631476),(1264,55531042127945),(1265,73753182904656193364852908),(1266,53331683188753),(1267,34088551882790),(1268,495453137776599078),(1269,628940642424331266672850813070),(1270,9999917124),(1271,486445941139349572),(1272,73753182904656193364074578),(1273,137997232881726),(1274,468429890140897318),(1275,571992890495377446),(1276,42041825443638678169279933591151755396),(1277,46734747541533),(1278,9445602264933595480221),(1279,76473118312215738227761288),(1280,1139536614907257008),(1281,55531042054197),(1282,8412616123095850721344),(1283,9445602264932790042685),(1284,57180443566087),(1285,806214156650209318),(1286,62870636653088118829883534),(1288,454903698095915016),(1289,14026547232),(1290,490934144717955118),(1291,55531042054164),(1292,103915929772164),(1293,3837377677628094857224),(1294,67103352950434537419497510),(1295,8412616116498780954676),(1296,8412616117598292582454),(1297,97311141642272),(1298,8560257638483816398993),(1299,53331213156369),(1300,54429986775078),(1301,1117003218305491064),(1302,2150098843603716468584701136879620),(1303,17249017982),(1304,1139538264443338916),(1305,9335174028461703037104),(1306,118211795779765),(1307,69825297104947),(1309,1139547061609234532),(1310,1918587496001439842308),(1311,38387490355314592152240172),(1312,9445881522749001547966),(1313,1153051262549622895),(1314,76774611343354311962173478),(1315,30240126844950),(1316,69825498636320),(1317,62870636653085369849487502),(1318,9408812373322977427551),(1319,7674624745369370738828),(1321,1918587497101152796676),(1322,7674566190327676371077),(1323,15089819494550180372486),(1324,139650124464182),(1325,83016819294246),(1326,382838957232504861),(1327,959366236768223379),(1328,35738154696721),(1329,113260906021007),(1330,53332622712861),(1331,139648782286864),(1332,122060287959238),(1333,9002984003701568995476),(1334,7047444454062500708488),(1335,495453139454443542),(1336,936844940499099784),(1337,57181181829167),(1338,9445881521099733999806),(1340,1144039658134380649),(1341,468426044132106278),(1342,8560302678878136598664),(1343,981889732597473426),(1344,9445872513900344090685),(1345,1121524412534521910),(1346,9445746397715736682656),(1347,9445746394417134698656),(1348,9445746394417134690464),(1349,1121524414547656776),(1350,8781474434586324025489),(1351,981897982156275784),(1352,495453140192780361),(1353,8120885333),(1354,7969930299079226622021),(1355,1153060609606852796),(1356,4990007617582793573218541529907348),(1357,47834259333142),(1358,972894631594852533),(1359,292768064666525749),(1360,14905446628855638130717),(1361,9408852906269715513494),(1362,77379554463060768196919446),(1363,1116972980796063751),(1364,9408852906269715611798),(1365,1139536614974324900),(1366,382838957366747165),(1367,8301967182756507205777),(1368,32038969451238373051219972),(1369,77380587539267994372153506),(1370,1139534414608859200),(1372,67627347935270),(1373,73752444949314401467441285),(1374,53332622712849),(1375,9261364533069014925476),(1377,9445881522749001416894),(1378,91820294733872),(1379,9261373529272213880982),(1382,968371786755506323),(1383,7248584740),(1384,9335083944373252595860),(1385,69825498669088),(1386,140204712845502),(1387,1153061709319692478),(1388,1153045214162182345),(1389,7674777876553801015436),(1390,140204712845505),(1391,57181181886519),(1392,57181383213111),(1393,1117015317564457080),(1394,76473708644076886601162872),(1395,981897982156210240),(1396,30239925387271),(1397,1144034165945630846),(1398,1076482368477593750),(1399,1013406682913554568),(1400,1134987380178149508),(1401,17114521813),(1402,972895730905170070),(1403,1117010915222388856),(1404,69827176046639),(1405,1148538315999994054),(1407,77379960255384546129690686),(1408,972895731106496695),(1409,4021795574921199894572),(1410,2109620692289712730232181590868017),(1411,4021795574921199894577),(1412,32038895664264827462058000),(1413,262470492148165809933201719312),(1414,1130507972356915350),(1415,279253416822579237),(1416,69825297096763),(1417,571992890763640861),(1418,9076798001594171465878),(1419,1148557009711120606),(1420,16912916534),(1421,549711270947254737214635131022),(1422,58830852235300),(1423,1148557008100319422),(1424,1135017616814973060),(1425,247725470584791078),(1426,16911876148),(1427,1144032512986611838),(1428,57181181501447),(1430,8191340761509778399382),(1432,468428243826499616),(1433,9445701345220747591734),(1435,138553432137854),(1436,59380608049220),(1437,4685909879624235933725),(1438,141299458506806),(1439,17247526976),(1440,9076766462650871070886),(1441,968378385771675814),(1442,74960079109484821573460033),(1443,8523702366),(1444,69826371149918),(1446,69825297129531),(1447,17248010304),(1448,103908211408928),(1449,572024229194244175),(1450,9445854497302812360919),(1451,16039845943),(1452,954862087519248519),(1453,46734747770957),(1454,1013431976379072695),(1455,105011884277854),(1456,972895727079120967),(1457,468429892288651341),(1461,58830852235332),(1462,5111771402567281864138860839272596),(1463,47832447205383),(1464,1139534415011627092),(1465,7563903741933061734533),(1466,62870636594536925292011662),(1467,932341890627543180),(1468,53332622417937),(1469,65894242622850078675615876),(1470,1139547059462455416),(1471,1819512527936503857),(1472,860289795288826018),(1473,140204712566957),(1474,981902380337037398),(1475,53331481927712),(1477,7969961829224622252167),(1480,14160666692),(1481,212945636320753039272520499204),(1482,6107603012),(1483,1139547058992291960),(1484,74961370777932934717407352),(1485,139102516789276),(1486,57181383196708),(1487,633902378211985196394940653766),(1488,6778642487),(1489,67103426624814250410000526),(1490,1117012568382709880),(1491,604183655912936430039030988932),(1492,9445746397715736690881),(1493,9445872513900344737965),(1494,30239120080915),(1495,14160666644),(1496,4949442797771027061301771655233544),(1497,47832447107091),(1498,257522057164208510473557360676),(1499,122408425186410819356295234),(1500,119688342092277903713206338),(1501,572024777003687974),(1502,436900846203641888),(1503,34088820334630),(1504,1004420928631717972),(1505,119311306784854),(1506,1004420928095387712),(1507,1139534415010627612),(1508,139103321096220),(1509,53331481591825),(1511,7969952817074612125841),(1512,9076798001593969074199),(1513,968391031363379333),(1514,9076770979996205965513),(1515,3173137230899041058820),(1516,14905446628856040898589),(1518,69825095983130),(1519,57178296025124),(1520,7563957791726800871560),(1521,8191327264457543311495),(1522,14905446626656480772125),(1525,3837377666632240193568),(1526,14315123789751604518916),(1527,16913014838),(1528,12027664488512367419431),(1529,571992890495352854),(1530,7674638256168252850309),(1531,53331682893841),(1532,131405062922374),(1533,4219246330294658346999938901147780),(1534,3837287601237500936200),(1535,9187451443338951557268),(1536,2150150837085366486082543669100548),(1537,8191075030989150470285),(1538,9445777926760882086064),(1539,130299108040772),(1540,9076798002144061571255),(1541,16040648871),(1542,67103352950438944727810182),(1543,14905541226988472598560),(1544,7785431311700773118084),(1545,609131789255712102807176921222),(1546,74356907868128918799302790),(1547,7084369465202650300469),(1548,140204713124047),(1549,9076770979996407218326),(1550,3837377684775725768740),(1551,11879637126),(1552,53332421566496),(1553,1139527817538994228),(1554,1148557009912447198),(1555,3691397142),(1556,270245118055981061),(1557,1121513419298078901),(1558,8449581680390569533588),(1559,51682885427219),(1560,45633759518756),(1561,572010484829003805),(1562,1153061707239112879),(1563,232759024621524324023240015876),(1564,69822679785519),(1565,140204713099439),(1566,9408852905719624155286),(1567,10256777048639016419346),(1568,999917878961578119),(1569,9445881522748867059900),(1570,69826371084375),(1571,8302034716959037333646),(1572,1153061707440578750),(1573,9445881511201511907504),(1574,140202833805520),(1575,1008923424519667808),(1576,382841706011574301),(1577,382841706145816605),(1578,450657327793896215046481420308),(1579,7674566190327542120583),(1580,1031442526463664276),(1581,1153061708312076351),(1583,314468809722737115787904327700),(1584,1153061708313141438),(1585,140754602811582),(1586,77380587633871627314798765),(1587,9261373532570748764310),(1588,571992890830938160),(1589,9076770979996205965462),(1590,136903760986196),(1591,1031448573777617060),(1592,631423777755100336306609701014),(1593,972888030498160785),(1594,1148554810553467081),(1595,9445795942808591663279),(1596,76472823191289818729914421),(1597,9076798001593970114583),(1598,262463237855265752723526688774),(1599,1026938368556441637),(1600,1135017066924613713),(1601,1139527815793475636),(1602,14905541226988472623148),(1603,1071984268623061157),(1604,1008926177124515936),(1605,55529364185141),(1606,35737685041172),(1608,495453137306697750),(1609,5192923329947888899567644306800796),(1610,55528894382100),(1611,139654687866944),(1613,454892702778236933),(1614,1992487071083390976006),(1615,1703910595355922367403968960954374),(1616,454910296507981844),(1617,51682885574711),(1618,77380587633871618253971509),(1619,243207025469734916),(1620,633901773859782880618805395636),(1621,81917307691044),(1622,959377231616049297),(1623,3691421718),(1625,4161200181),(1627,1144053407868239968),(1629,55529028624432),(1630,76473561133181838197891236),(1631,123158255108150),(1632,1026932878649893001),(1634,16912932928),(1636,16911958070),(1637,136352328237109),(1638,468403501525958661),(1639,42540427928834510559361356311225434199),(1640,534850247008262334054359171206),(1641,139650929770550),(1642,572008833883758630),(1643,797206957395468320),(1644,77378373745322216774885429),(1646,139646432968758),(1648,35738289143825),(1651,15089914069593136472110),(1653,9408965512754617917662),(1654,1004372540053184550),(1655,468412848314703910),(1656,32038969428724223540781060),(1657,572014331978850359),(1658,123709488275639),(1659,212949263467218831024366600196),(1660,57179302772791),(1661,972863841108107399),(1662,1139536613296603300),(1668,46732935602181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c24385dd0c89 0x66c1c7859b0606 0x184418a86b303ee 0x7de2a6853b0aa2) (w 0xec40d68a0d0b95 0x17742fa824701e2 0x190432280a50c5a 0xa2c14b84870fc2)) (q (w 0x66c18f838f0b36 0x199c41e880315d6 0x7dc54b823112ba 0x14ec2a886110cfe) (w 0x4840aa40f18a9a 0xa843f48345127a 0xb0418a8035019a 0xc24052893f04f6))) (q (q (w 0x66c0ce87970c72 0x164c2cb8487032a 0xfac07885630e4e 0x15342a8837d0c22) (w 0xa2c1a585aa81e3 0x2c4314838f0716 0x55618a861110b2 0x18ac1c58c5b04e1)) (q (w 0x184457584430882 0x20f422041f7862a 0x1902138c62d0c52 0x9ee1c7828b1426) (w 0x18440aa81f704e2 0x3c418a854d0a76 0x1f9c3cb851482ab 0x7de2a8819b1006)))) (q (q (q (w 0x18ec24685f51189 0x166c2ae848712f2 0x9ec19083190b2e 0x99c31688b11206) (w 0x1de423081ed048e 0x20f44018aeb10b2 0x8c44ae86670cd6 0xfac0fb8155152e)) (q (w 0x14ec2a886110cfe 0xd20aac0f10a9a 0x110405484a3053a 0x1f9c3cb86390612) (w 0x29240ca819b033a 0xd62a6855107d6 0x2940f6893f048d 0x18e418487790946))) (q (q (w 0x66c0ce87e70f2e 0x199c3358a49032a 0x55401a8a970462 0x2ec2a8854d01e2) (w 0xc308867f07d6 0x1a541798cce806b 0xbaa05dc0350006 0xe1c42640f1904e)) (q (w 0x274c38f886701e2 0xc308867f12ba 0x91a078c035104e 0x120c19c4155853a) (w 0xa5c3c487d708ea 0x7de3fb89cf0516 0x1f5c25180a504c9 0x219c0fb8195032e))))) (q (q (q (q (w 0x184442685e7100a 0x24fa0fbc7f710fe 0x6540cb87d70946 0x18b43c480a9071e) (w 0x274c3fb81f70882 0x184418a85510a9a 0x2ec43f88270006 0x7de01a80f111de)) (q (w 0x2a442ec864f0df9 0x19142fa88b907ca 0xa2c3c4862108ea 0xd5439a4265871e) (w 0x31142058409069e 0x188403683e50d8a 0x17d432080c51172 0x91c12488370542))) (q (q (w 0x1f5c25180a5127e 0xc7c1328195032e 0x209c47388990c22 0xba2132c4610fee) (w 0xd2c1a98867013e 0x1f5c251889c813f 0x27c1c68195032e 0x1e2410f81fb0152)) (q (w 0x7c40f682470c5a 0x994426877903b2 0x15344e987f70bce 0x199c335869f0aa2) (w 0x7dc54b82310cbe 0x2ec43f80f111de 0xc3088035104e 0x39447940038cfe)))) (q (q (q (w 0x194415482ad1246 0x1fac0f0820f0596 0x23ca01ac8811082 0x194415689230062) (w 0x21140f0820f0596 0x6bc1ce4031819a 0x2b6c3e540a986d6 0x164c0ca8199090e)) (q (w 0x1dc43cd40bb8b2e 0x3be61780ee81e3 0x32420fbc087082d 0x145c6164265840a) (w 0xc5248b4e84e3 0x1ec48a427b8b1e 0xa8406280c317ea 0x2b9c052893f007e))) (q (q (w 0x121c29d854d0d6e 0x4240ca81650b26 0x1bcc33f81990f96 0xc401fcb4f0ac6) (w 0x2d3c2b18b3f006a 0x9ec0b288810bda 0xd62c780030de6 0x1e8412b803f1081)) (q (w 0x2cfc24684890f02 0xfe37988831102 0x192c2248b531605 0xab61918c950f9e) (w 0x2554156811f1081 0x164c5ee803f10f2 0x1f2c01a816f02d2 0x2cfc1f5827b0332)))))) (q (q (q (q (q (w 0x22042f68b4f0ac6 0xd62c780030de6 0xd401fc5510fd5 0xd62c780030de6) (w 0x7841078c9f1089 0x5a62b18b4e823f 0x1ea213dca650069 0x95c4fa8225009e)) (q (w 0x22945bf880b03c2 0x6745858113169a 0x1e042cb85930f3a 0x17b401a83eb0ea2) (w 0xc36d827b0016 0x1b6c08942578b1e 0x33c0f182b2855b 0x16a42e88653043e))) (q (q (w 0x1541c183810062 0x165c4b084e709ca 0x2d343508993188a 0xc12b84c1055a) (w 0x2c2f680350b1e 0x2d1c481403184f6 0xc4237859284af 0xc36d82570bda)) (q (w 0x25644e240318b1e 0x44c2c9846308ce 0x163c00186db0062 0x2a8452c403184f6) (w 0x2164481819b0f02 0x176a13dc00b0ece 0x240c2cd827b091a 0x158c2c780030db6)))) (q (q (q (w 0x66c018855d0ac2 0xab213dc0350016 0xc413d82ad8ac6 0x24fa018c58f0006) (w 0xa441c7427b8146 0x1b6c43642b38642 0xc401a858f0006 0x1c14614888e8063)) (q (w 0x14c32884c317ca 0x29ec486891b0402 0x8141768b3c806b 0xbae5a7856314f6) (w 0xc0e2c786f30005 0x1e1417580351081 0x164c24684890f02 0x2434441800b0982))) (q (q (w 0xc0c2c78003007e 0xd62c7800302d2 0x96413080bb15cd 0x40c0f987eb0a9a) (w 0x2b4429d80430212 0x21e44aa83cb19fa 0xfac5a785630de6 0xd4018858f0006)) (q (w 0xa345ec40358bce 0x6441a5838b071a 0x6b455088730242 0x2bac3f08781014a) (w 0x158c2ae86db1206 0x165c24884890ab6 0x2e1c29d854d0b36 0x2c01a858f0006))))) (q (q (q (q (w 0x158c36d88c4807f 0x163c001803f0b2e 0x37447e8976807f 0xf2c67e8ad103b2) (w 0x165c2b186db0a2e 0x163c00183eb007e 0xa01fc0350062 0x44a05dc58f0db6)) (q (w 0xfc05d85970ac6 0x2ee14e89b8807f 0x130c4b08b290229 0x139427586490c9a) (w 0x2432089c80307ca 0x1cb408941158982 0x118424681150ec2 0x66c2a886390b26))) (q (q (w 0x95c01a803f0016 0x1c8c2c780030db6 0x44e01a803f0336 0x153403f89ff003d) (w 0x40c1d781f30f82 0x14ec2e18109020e 0x36c2fa8cfd15a2 0x184408983cb0a2e)) (q (w 0x6740cd80310cfe 0xa018c035007e 0xd40cd858f055a 0xc62f3803f0062) (w 0x15c201ac0e503cd 0x1a9c36d8a97062a 0xb41e2403f8c22 0x21aa089c40b080e)))) (q (q (q (w 0x14ec00f41158852 0x79e2f288c482d3 0x219c0b588050345 0x150c01880030bce) (w 0xeec2b4823a84af 0x239c44c88b90c16 0x784567844b1392 0x31e408f423b9012)) (q (w 0x2b3c225823b07fa 0xfac0f088091392 0x3274162423b8062 0x19342618b2904c3) (w 0xab6486891b0ca2 0x125c1e282971999 0x1d7c3c2878f0eea 0xbae204840b088e))) (q (q (w 0x3140c882a10931 0x1f5c0d684a3014a 0x159c175806d00ee 0x118418f82ad0ab6) (w 0x4842a889d30fee 0x239c44c82d507d6 0x22e41f2823b104e 0xc0b581a3109a)) (q (w 0x252c56842ad8062 0x1fdc18f82cb01ba 0xf2c67e81d90aa2 0x8ec47282ad07fa) (w 0x5ac0d183eb109a 0x179c17680310006 0x62001c54304ae 0x1762018c49b094e))))))) (q (q (q (q (q (q (w 0xe220b5ca6f05b2 0x14640b6423b86aa 0xab617c887884af 0x1bac44642eb9182) (w 0xc2645288f48607 0x229444043398006 0xc175833905f2 0x325463e820e85d7)) (q (w 0xd16177886e8673 0xc1758965110e 0xc18488c085d7 0x23944e688f88613) (w 0x32944234381914a 0x197c1c083879176 0x19fc1848257128e 0x2734442430985d6))) (q (q (w 0xc18486eb11d6 0x153428d430985d6 0x154453287fe8747 0xeee001886f121e) (w 0x78418f8c311075 0xeec36d89091222 0x23ac46088f510aa 0xd5445343bb8006)) (q (w 0xe2c260838f069e 0xc0441d819b08c2 0x15442a68c170fd2 0x17a42d481e10a76) (w 0x20fc430886910e6 0xeec178825710ce 0xbac1be800b0612 0x2204452887884af)))) (q (q (q (w 0x259412b85f905f2 0xafa175c2570bf2 0x306405842bf8dd6 0x17e429d854d057e) (w 0xc26175837d04ae 0xe06184838105d5 0xe1c1a9856313e5 0xc241c088b9118a)) (q (w 0x95c2fc86eb0cfe 0x1304583430985d6 0x66c41d8461071e 0x153460b87e90602) (w 0x202456783b50aa2 0x21840f082bf10e6 0xc245418867107e 0x17e4178853b0016))) (q (q (w 0x95e175837d04ae 0xc3c542bf8a86 0xc265a2890885d7 0x23ac179888705d6) (w 0xafc17b8003057e 0x1b6c18488ea85d7 0xbac18182bf0dd6 0x166215fc5430006)) (q (w 0x2442175c4910332 0xc184ca490336 0x66c0ce87c08703 0x1a8c1ab86c6870f) (w 0x6401187aa876b 0x179c2e943bb803e 0x23fc2c481148893 0x64208ac8db1206))))) (q (q (q (q (w 0x6c43388aa5120a 0x14244ab86f1039e 0x1820e7c1290d26 0x674530427f84fe) (w 0x1eac2a9801888df 0x19c427e806308fa 0x6440ab827f0f9a 0x1fec29f81a5031e)) (q (w 0xd2c06b88cd0092 0x220c5a386c50ab6 0x23fc17682ef10a2 0x4a434985ff0c06) (w 0x179c2ea447590d6 0x2daa260c6010bfe 0x270426a44db876e 0x236c23a811489cf))) (q (q (w 0x129c3178c86822b 0x87a23ac2350866 0x7f451644eb8056 0x146e37b88ec8a2b) (w 0x234c47b81cd1185 0xa8412341cd91da 0x2940c68aef061e 0x70c24f8a71155e)) (q (w 0x13e42c383f8861f 0x21ec001887c8abb 0x15c617788628acf 0x19ca2d5c197064d) (w 0xba22d8c1d503ae 0xfac425406980d2 0x344ba42e99092 0xfac3da400d91be)))) (q (q (q (w 0x7441185d18006 0xe722edc021002e 0xedc59c45df9566 0x182e55c86c48c03) (w 0x88a31cc47b0c81 0x21d20ffc1ff15f2 0x20ca31dcb8507d6 0x7c1fc46538d1e)) (q (w 0x48c12e466b88e2 0x7c01180190112 0x152c2a38509038a 0x71437a8a890a6e) (w 0x48c606425d8a12 0x1424250859d003e 0x2a1a2cec5370a8e 0x19ce37a8509038a))) (q (q (w 0x19cc268859d04b9 0x15cc188825c8b3b 0x71437a854316e2 0x1c5212ec59d0a12) (w 0x1bd40e2825d0aee 0x15dc0db8506838b 0xc4632f8ac684bb 0x141e25a82a1018d)) (q (w 0xb3634785750599 0x211a2b9c9df10a9 0x3422cec7c7010e 0x30da339c65d0ce2) (w 0xc341a440ef81de 0xa5c3e2430d82f6 0x13441ec838f1352 0x110c2c3818e8d47)))))) (q (q (q (q (q (w 0x2bcc29d837b02c6 0xd240cd86a30f6a 0x8f411b8315004a 0x11543db83a90486) (w 0xd043dc41638246 0x29843e2416382c6 0xc540b18195035a 0x218a0b1c7bd0f6e)) (q (w 0x21f2351c86507d6 0x1b1e2b386b38022 0x1bf61f580031191 0x1c562c2857f0161) (w 0x1c7e425800305d1 0x1dec10cc2190e95 0x87a391c3ef13aa 0x93e0ee8acf049e))) (q (q (w 0x1e9c16f82af0e95 0x4439186271652 0x1440678cf68e47 0x29cc3b982e105b6) (w 0x1c8c393c2050412 0xbc44fb87be8e5b 0x5c01082f71026 0x196c4954735803a)) (q (w 0x1d9e2fb87619396 0x81439a47718a1e 0x8439ac2f10f7e 0x1dc441e801d002e) (w 0x7400b80210f6e 0x1b345fc84f48ee3 0x24bc49585890cd2 0x143c34584e10d36)))) (q (q (q (w 0x1d8234dc01d002e 0x1a6e3b8869b0a1e 0x5c01082f10f7d 0x1cd441e4761803a) (w 0x5c01087b70d36 0xe643b0469b803a 0xbdc40987b7107a 0x1cd60108017003a)) (q (w 0x1eca3b0c3eb1071 0x1ed433c8371114a 0x1b8417887bf0ec2 0x1a6c41187350d12) (w 0x20d40108017003a 0x171430888388d37 0x1a6c41586770be6 0x1a6e41a81d703a2))) (q (q (w 0xf6a39ac5090b49 0x174441c476187a2 0x194e2ba86528ee3 0x14dc2d2844f0885) (w 0x1de636e85090386 0x5c3de892f12e5 0x1dc23bdc01d0042 0x1dc600b8021003a)) (q (w 0x1a6a16cc2d91235 0x157406b47718ee2 0x141426286930252 0x315406e8ba68abb) (w 0x131441c85510cfe 0xff42ae85ad0a0a 0x8400b87bd0f6a 0x8400b87b7003a))))) (q (q (q (q (w 0x24bc57a4789803a 0x141429d844307e2 0x8400e87bd0a9a 0xfc44fc478b802e) (w 0x1e3e00e80170042 0x20e23cbc5870885 0x1ed43c4881b0f16 0x1e2600e8021002e)) (q (w 0x17742f289bd1035 0x20f23c5c1d703a2 0x150c57988271676 0x20e42a88025063e) (w 0x5c3da855d0f7e 0x20ac637801d0042 0x1ed40eb81d10f12 0x5c01087b70f7a))) (q (q (w 0x15141a44789803a 0xbb40b188270a86 0x72c3438a9d05a6 0x13142828789100e) (w 0x7440ea82370f6a 0x5c01087bd0486 0x179c6794163803a 0x3643bc82828397)) (q (w 0x1eec329892b08f6 0x6c427a83df0396 0x90c28481230aee 0x8400e87bf0f6e) (w 0x2b543dd4653802e 0x66c1c5834b06a6 0x941a48653104e 0x1efc3db8243046e)))) (q (q (q (w 0xc54010801d002e 0x8dc1a08838846f 0x1ef40e881d505a6 0x5c403869b0ee2) (w 0x28a211bc021003a 0xf7c0c785d70696 0x5c3de877b0b12 0x843df801d0042)) (q (w 0x16c406c801d002e 0x1ef4121868f0d4e 0x7400b80211072 0x72c5b08cd48693) (w 0x1eea2d8c20506a6 0x4e40a085b10692 0x1edc3de8205028a 0x8400e80170f7e))) (q (q (w 0x179c16888070202 0x1a0441c4139900e 0x201c3b88139046e 0x4e640382ed0d36) (w 0x205418f80e9111d 0x186c2e54141905e 0x19f40eb81d1078e 0x1e3c2658442846f)) (q (w 0xb4611b867d07e2 0x13e427a84cb0f2d 0x2bd211bc23705a2 0x1c4c51f42d187e2) (w 0x28dc5a686c91326 0x205441e8577104e 0x7400b80210f6e 0x13d43bd855b0696)))))))) (q (q (q (q (q (q (q (w 0x143441c82370f5a 0x7540e98b410252 0x7400b87bd0d26 0x154c3f243498042) (w 0x189410e82070282 0xf7c1bb883d0892 0x1eb42d484450692 0x1edc0b18839046e)) (q (w 0x1a4c5a081290a1a 0x5c3de81d503a6 0x110a0a0c01d0042 0x143416881410b7a) (w 0x5c3de81290d26 0x110a0a0c01d0042 0x2a5a0e9c57f0b0a 0x2aaa0eac6a70db6))) (q (q (w 0x20e411bc1d703a2 0x280c41584d107b2 0x5c0b181410f66 0x8da168c021003a) (w 0x20ac168883908aa 0x840a087b31406 0x5060b1801d002e 0xaa407180eb1725)) (q (w 0x1f942a98838846f 0xaa40b18c5105a3 0x1dc409c81410f7e 0x5c01087b70d36) (w 0x1f0c40d4163803a 0xd260e885e50b1a 0x1a3c23e848318e1 0x270c28683f88907)))) (q (q (q (w 0x1a3c00e84431142 0x120c5d144cb83a6 0x1eec0e984cb0876 0x5c010834b06a6) (w 0x6420e9c243003a 0x38c01344838906 0x50465987be804f 0x8434d87710272)) (q (w 0x74a2d8c01d002e 0x1efc0b185b1125e 0x1dc43de81390282 0x5c01087b70d36) (w 0xfa42ec4139803a 0x12fc26a41418416 0x1c940e9c0e302c7 0x1b042af81410ec6))) (q (q (w 0x1794248882f0b26 0x13d43e2850d0f66 0x2e8c41e847d014a 0x8421d85870906) (w 0x6bc121801d002e 0x25e2105c34b0272 0x13643d983230766 0x43407489a9134e)) (q (w 0xd64055815b004a 0x20f40c8818f06ae 0x110c26585250b02 0x7400b80210416) (w 0xb044178815047a 0xd2c2688139035e 0x12f453989788417 0x135441788150c9a))))) (q (q (q (q (w 0x269c16482fd04a2 0x52c06342438552 0x90c07482d08887 0x24bc10584450692) (w 0x7401080170f7a 0x276c0bb810c8417 0x13d423e80ab07f2 0x14242bb8191031e)) (q (w 0x8f400e80170042 0x8f617c88348157 0xd2c05588270416 0x1ef409c81af0582) (w 0x5c497801d0042 0x11f40c640ab89a2 0x32ca105c4f50506 0x1e2c2c640ab8156))) (q (q (w 0xb462c087968487 0xd260eb81d118dd 0xfe4277847d0321 0x131400e8349182a) (w 0xf4422d85ca89df 0x13d42c0858705a2 0x1a0c659834b09de 0x14140d781d703a2)) (q (w 0x9dc3d642d18272 0xbe4455824305a2 0x7401080170272 0x1ef449780ab0f6a) (w 0x2ae00e80170042 0x4e2121c0031071 0x2ac121883505f2 0x207c549823c8487)))) (q (q (q (w 0x2ae09c80ab0486 0x1b4c33486290c0d 0xfe211ec68f0da2 0xbbc3df424388e2) (w 0x7400b80210156 0xbcc40340ab8272 0x208a055c1390156 0x11a45a442779526)) (q (w 0x188c10285b30baa 0x179c17787bf0156 0x5c09c82f91156 0x207a168c01d0042) (w 0x1f0c1a484cb04ee 0xb7c5d0810f1056 0x814055846103a2 0x1efc15482f91156))) (q (q (w 0x4e4179881305de 0x7401082d10f76 0x190213bc81b002e 0x132c15184af0c26) (w 0x1b9c03b87bd0f8a 0x11b4326840b09ca 0x43c415862108ce 0xb7c5d085d90bae)) (q (w 0xb443dd827707c6 0x1efc10285e70552 0xbcc17788ab1026 0x84055846105f2) (w 0x5e09c801d002e 0x7637485750e69 0x862ea8bf10ba5 0x2642055c1350fd9)))))) (q (q (q (q (q (w 0x13f213bc5090246 0x24bc27e42d18b12 0x119e27083ad0756 0x29a265c50317fd) (w 0xe32272c57b0362 0x41c26f44ef8dbe 0x46c09287bc8b1b 0x20403d87bc8237)) (q (w 0x31440748996824b 0x16a45398bea8b63 0x1f603e8c568bcb 0x1a32303c2f710b1) (w 0x96611a825904c6 0x2422131c5bf09bd 0x17cc12c45bf8c0e 0x96616081f303f2))) (q (q (w 0x962303c31f08dd 0x181c3f04259945e 0x186e0d281ad1006 0x186c0a6810f184d) (w 0x146417888730552 0x96401c888b020e 0x186e65b825985f2 0x15ec28d849f1225)) (q (w 0x6c42a0853515d6 0x242412c88ef0c36 0x132e26284ca84b3 0x96646a82590b7d) (w 0x21ca28dc5431215 0x36c4b787bb1716 0x140426281d912ee 0x235462c804301ba)))) (q (q (q (w 0x23f4177888a8b7f 0x186c4b788728c37 0x3744bb81031006 0x235230dc1d911aa) (w 0x1244533451b8a36 0x2c9c0a681950b36 0x131428284df008e 0x16fc30d88c50d06)) (q (w 0x146e28d88ef11aa 0x13d423f852b0eb1 0xa2c24383df0c7e 0x764112840d0812) (w 0x17041d8826301a2 0x141426f8047164e 0x186c4628683098a 0x146c03688d50b7e))) (q (q (w 0x79e2df825903ce 0x11ee23d847f09e9 0x11fe2a7853d0031 0x7e451a83b11739) (w 0x79c53c88f903b2 0x2d020fcc8d504b2 0x6140d782fb026e 0x137c32a865d09ee)) (q (w 0xe42628505029a 0x7d411a8043008e 0x1a540fc8047146a 0x235412c81e70246) (w 0x165c23284948087 0xc48541378b36 0x96402181e791c6 0x296c0a6404391aa))))) (q (q (q (q (w 0xf120fac06d042e 0x15bc45041f9888e 0xf462c083d084b3 0x32a224ac3cd0b19) (w 0x1aa28dc5f30dd6 0x2844dd89b904f2 0x15be354829284f3 0x142e28585f7138d)) (q (w 0x1d4a2c6c6751475 0x13e22dfc927176e 0xfc400c45c1823a 0x113c058461b8e8e) (w 0x215a329c52b08e6 0x215a34dc49f101a 0x53234dc69b1242 0x47440946c981fe))) (q (q (w 0x126c66b8a328dd3 0x18840cd853b0162 0x15342a887990fce 0x19ec63a85f710b2) (w 0x95c426851913be 0x215c17485ad0d36 0x3064611425789c2 0x1b6456b473590ae)) (q (w 0x1d662c48c248e8f 0x19ec34485f316a9 0x215c39a82e90db2 0x1a6e34d884c8ee3) (w 0x3092365c6cb0eb1 0x213c41f86cb16ae 0x1cd442b82e90ee2 0x1cd41748747128a)))) (q (q (q (w 0x142c17446cb90ae 0x1cd6423885709a2 0x2c542c0861b09f1 0xdc23a3c4c50a9a) (w 0x4d43a343718dd6 0x212c12b884e8e8f 0x19ec42b850b0a36 0x1a5439a8939108e)) (q (w 0x146428d42579362 0x138417482bf0cf6 0xba612b83fd10ae 0x1cd617481231095) (w 0x131439a8c6b1845 0x212c34588570a1e 0x2994420473585d2 0x213a3acc7e705f2))) (q (q (w 0x215c33d851b13c2 0x12e412b87351092 0x156c091868b09ee 0xba4425850f0eb2) (w 0xcec403856e8e6b 0x154442b86ef0e6a 0x2c22b7c73510ae 0x1f1c29f829d18ee)) (q (w 0xc54198846f0aa6 0x201c28182930be6 0xba4425873507fa 0x15bc420885704ae) (w 0x215c33d851b1262 0x212a149c8570dd6 0x1032281c2e90a1e 0x16a42f4838d160a))))))) (q (q (q (q (q (q (w 0x15be15889b68a37 0x1c42b78a3d09b1 0x210c4c9851b00ea 0xd4c3cc8623040a) (w 0x1b44f6814c8a37 0x154c058456f832a 0x19ee29f84f50b0e 0x146c091856f0d2e)) (q (w 0x26c42a88849143e 0x216439a816507fa 0x213c12b85e90d96 0xba442585030526) (w 0x95e34a857310ae 0x1a6a149ca891019 0x17cc3d2425784ae 0x1c7c42b42e98cee))) (q (q (w 0x196c33689f08a07 0x1dc3b9451b89fa 0xcde2c483368adf 0x28722b9c2f910a9) (w 0x1834521469787be 0x1b2e1f588568d37 0x213c1ef85a90891 0x1914310861308ae)) (q (w 0x129c2b984d108a2 0x21344c4801c88a3 0x2e84396401d86fa 0x93c2dc87990bae) (w 0x11442fa884f0b52 0xff44288843088a 0x179c41f82050a1a 0x11462b986cb1096)))) (q (q (q (w 0x87431083df173d 0x115e102868f0f32 0x188457d83df0b65 0x1854625863d0162) (w 0x20fc22b884f0bea 0x1c5438d85730bce 0x201c365884b0d1e 0x115c14f871a88af)) (q (w 0x212c34788070e2a 0x1f0c42744578d96 0x87c31081d90452 0x115c228828b0c12) (w 0x201c28682050bce 0x1b2c42588590d1e 0x1f1a114c573107e 0x15cc14582a30ade))) (q (q (w 0x2642c4871a88a3 0x1f1c0e084af018e 0x1a3c403806d00ee 0x1b4204cc6cb1096) (w 0xd2c49585890cd2 0x115e34782af05b6 0x1d8c1db83b91145 0x115c3a78b090e86)) (q (w 0x1dcc11082090496 0x17c41be8851040a 0x264365884b0ae6 0x7204cc84708a2) (w 0x149a00ec84d0956 0x1bfc18285290196 0x82412587090ea2 0x228c3b982210e7e))))) (q (q (q (q (w 0x214442183b90802 0xc161f182050be2 0x1e1449480cb0e09 0xb6c1828b9509ae) (w 0x193c323864d07c6 0x175464885d90282 0x184c3208621040a 0x17c44288843109e)) (q (w 0x17e43224305888a 0x7040a580c708be 0x16b41db87630f8e 0x7404c844f060a) (w 0x17c422886cb1096 0x8a442385730d2a 0x180200ec859107e 0x211c2fc87990d36))) (q (q (w 0x211c2f886950b5a 0x19ac63d82e08133 0x2474320834b0d5a 0x70634786d30d9a) (w 0x43c182c3df1385 0x18a464885d90162 0x185410281c10c42 0x70638a88470be2)) (q (w 0x1c6c0e08099109d 0x211c228801d0e2a 0x15cc403883f0452 0x1b2c42588590d1e) (w 0x129c602401d85de 0xa6c2178ab28133 0x2bec2dd83f88383 0x4d434984fc8453)))) (q (q (q (w 0xd1c0ce88408537 0x1aec25186190f8e 0x13f40bd86690cb6 0x201c091818d0322) (w 0x11dc23881950ca6 0x114625187c68803 0x213422784010aad 0x141427944018876)) (q (w 0x11c43298401098a 0x167c2d182928803 0x11c453444578b42 0x114222fc71f0ca6) (w 0x2eac1a34451833a 0x6340c8855702f6 0x201c22f81230a0a 0x163c23b843b089e))) (q (q (w 0x197c32a81950ca6 0x5ee42086f30e3e 0x21040bd86f30801 0x163c243859b08a2) (w 0x115c426417b8e3e 0x324a0bdc71f02f6 0x13f432a86f30c32 0x100425a82428803)) (q (w 0x2840518347085e 0x2104091818d031e 0x6540cc819b0f8e 0x194c24388070b36) (w 0x1f9c296852f0e3e 0x308c22780b10a7e 0x5ee0bd880d109a 0x1434200c6931811)))))) (q (q (q (q (q (w 0x5ee0bd885688a3 0x194425f851505bd 0x143c09188a088af 0x95c42a445f8d16) (w 0x156c534417b82f6 0x164c641884888ef 0x111e42b8447077a 0x1912255cb2915d1)) (q (w 0x179c42a452d82f6 0x161c058456f84ae 0x13ec40645738b02 0x167e12b88550e3e) (w 0x16740cd8cd10fcd 0xd2c1eb838d0f8e 0x7ec102883f0f9a 0xf7c1fa884d0bae))) (q (q (w 0xff440384f90b3e 0x215438f850d0ade 0x215438f812304ae 0x1bcc0e0459f84ae) (w 0x1c7c1ee8c228383 0x167a1eec25710aa 0x1984337866d0b4e 0x17d4308867d130a)) (q (w 0x201c0e088410516 0x2c3456285c48b3f 0xa43cf45a18cce 0x1364112821f0ea6) (w 0xec40ec8249097e 0x170c2e289e30856 0xa633e88511086 0x156c014866d08a1)))) (q (q (q (w 0x4d42d08a970b2e 0xbf41a98355107e 0xe3418a88590696 0x19f438f838f007e) (w 0x21342b785f50c22 0xf74424859f1402 0x186a014c25710aa 0x2894215c5530a7e)) (q (w 0x66c3e387e7096a 0x215438f8807033a 0x280442685f504ae 0x2d6c14a45a18b3e) (w 0x266c2e982670c9a 0x121c1ef863f0c42 0x165c2cd856508ee 0xff442888431626))) (q (q (w 0x143442c856f15a6 0x99e12b88550e3e 0x266c09181a515d9 0x165c243855b0c7e) (w 0x95c42a871f0b36 0xa401f82670fce 0x167c500884d0b42 0x18442fa83dd1092)) (q (w 0xa423b85968053 0x21342d0871f0a1a 0x95c42a859f1402 0x2104379852c8053) (w 0x18442fa859f0052 0xfe0918c728053 0x532133c0851821 0x15cc27a42958e9a))))) (q (q (q (q (w 0x201c21543dd8246 0x10ae12b88550e3e 0x2eda296c68f162d 0x65c42888431796) (w 0x1686406884c8b3f 0x21441c5859f17b1 0x1b041f885a10332 0x95c42a871f0c4a)) (q (w 0xbbc102883e8b3f 0x16a41ef856f0bae 0x167c4208029109e 0x14b442c459f8fce) (w 0x215438f86210b3e 0x15bc49b855b04ae 0x167e1ef8029109e 0x1c7c1f88b790b41))) (q (q (w 0x1f9c2cf825710aa 0x2282215c7c70856 0x168e349859f826a 0x104430d8205107e) (w 0xa8c32086430c2e 0x10ac25a88070de6 0x24dc31085a90bae 0x15bc1ef8029109e)) (q (w 0x16ee12b88550e3e 0x201c30b859f0c35 0x95c42a871f0d26 0xdb415d8b408b3f) (w 0x201c14e82a1048e 0x14342cf42bb8d26 0x16ec4208cf3107e 0x24dc310852d10b2)))) (q (q (q (w 0x15bc1ef8029109e 0x167e12b88550e3e 0x95c42a85a30e3d 0x166c5698b0a8b47) (w 0x111404980c7032a 0x4bc40985a30c36 0x167c31f84110826 0x210c679883f0576)) (q (w 0xfd41fe880710a2 0x7ec21584b5015a 0x216431185a90bae 0x168449b86210a5a) (w 0xf7c014884f07e2 0x95c42a871f0ade 0x20fa049c5bb1082 0x8442eb82050576))) (q (q (w 0xfd41ef856f053a 0x95c42a871f0b52 0x2b62158029109e 0x213c2b784b30c85) (w 0x10ac25a83df0052 0x149451f40c7815a 0x2ce430d81dd088e 0x18fc30686170a22)) (q (w 0x21642248b4d0c42 0x31c37986db1082 0x15bc4038843015a 0x215438f85a907be) (w 0x12d4014884f04ae 0x31e049855b0856 0x215438f85730125 0x6b414a441184ae))))))))) (q (q (q (q (q (q (q (q (w 0x153442485b913aa 0x188c1038411088a 0x1b6c42c84490bae 0x16a41ef856f10a2) (w 0x13c42158029109e 0x215438f809309da 0x31e063841304ae 0x188432086170ae5)) (q (w 0x1c7c1ef856f126e 0xa4427825710aa 0x2b4049842b096a 0x9344d24093818e) (w 0x143423b40ad909a 0x13d44af86e8818f 0x14341ee424d8b02 0x95c42a80930e3e))) (q (q (w 0x2154091871e852b 0x6643e3441184ae 0x15cc3f383c90b2e 0x1c7c20884f50cf6) (w 0x95c42a80ad0126 0x53400484168793 0x6540cc859d0246 0x129c2a987e70b2e)) (q (w 0x1c7c1e4824d0162 0xa4056809307fa 0x1c7c286825710aa 0x1c7c063825710aa) (w 0x26049825710aa 0x2600484330529 0xa631485850a59 0x7a41dc802f09ad)))) (q (q (q (w 0x6440ac83608127 0x164a056c1a512da 0x2c0c058c5650912 0x31e00488471086) (w 0x1ca441f8117184d 0x1441ef87030536 0x1034203802f0ab6 0x12e425f84d90b26)) (q (w 0x31c21e8b630ca2 0x210c60e85b504a6 0x17ac5ca871f09c2 0x95c42a8009108e) (w 0x31c32689e0818f 0x24423884f143e 0x7a603d8c56818f 0x1c6a126c17b0b49))) (q (q (w 0x41c55d42958d1e 0x204c07b8bb086c3 0x161c1ee8c4107be 0x308c2a6884706c2) (w 0x1b426280090cfe 0xee642b85050bce 0x211c1e4c00910ad 0x14ac207876087bb)) (q (w 0x204c07b84cb01a2 0xd8427c8c6b00be 0x215433c868b0392 0x48c28284c50772) (w 0x15cc2a688568393 0x103e51387c68773 0x150c0ca81ad109a 0x10460048847029a))))) (q (q (q (q (w 0x3dc40981331845 0x72442b8411020e 0x72609185050772 0xcda1dcc1b10499) (w 0xd4c1eb43378d1e 0x3140dc809c8823 0x11641ec40c18182 0x96c5c040418082)) (q (w 0x12a403e425b8616 0xb601683c080fb 0xc2e45680031121 0x172a1e0c55b08cd) (w 0xf4e34281f107a6 0x1a140f6833f05a5 0x1a140f6861e867f 0x1a140f68cbc87b3))) (q (q (w 0x2154008884a8827 0xfac46f442b9092 0x41c21c444791a2 0x2e1c4bc445981ee) (w 0x17d403244679626 0x75c0e880658c22 0x75e1fc84f883a3 0x261a006c6750019)) (q (w 0x150c5b844778dce 0x12ce2a189d28953 0x117a08dc1290235 0x147456c445f8b02) (w 0x6d60da8aae8997 0x170204cc5f50131 0x19d41b844ed899a 0x13c637986a886e3)))) (q (q (q (w 0x120a28ec5eb1435 0x69c3ab44838b16 0xc1e2fa83068adf 0x16ca195c6f30655) (w 0x15dc0e745858bce 0x93e2f1824e839f 0x2a62187c57b061d 0x2c11b459d98d6)) (q (w 0xe961d28456846f 0x238c4328c6910f9 0x167e297818e88af 0xdae1b5813906e9) (w 0x1efa1bac49f0909 0x12161d583ad1602 0x23642d0c3eb1195 0x1696591821e8b47))) (q (q (w 0x1bcc3088abf152d 0x25c03e45b58cfa 0x8fe0cb823e80fb 0x17622ddc44f150d) (w 0x10222e0c26f04ea 0x8320fcc40b03f2 0x63c63185410a5e 0x174e2be81b10dca)) (q (w 0x13d40078c0b0fd9 0x114428686690ce2 0x21c2007c5890242 0x17560878121195e) (w 0x160c2ecc1a51659 0x1f7c64089e48c13 0x234c54988e08c3f 0x832322c5130a12)))))) (q (q (q (q (q (w 0x266453a86ad089e 0xd4c552890b0d12 0x32cc0d8851f0696 0x19ee17b82568ca7) (w 0x1a6e17b839910ad 0x1b8c33d85d50ca5 0xbc443882f91112 0x21c434d88888bab)) (q (w 0x2ab2329c2f105f2 0x194c485469b862a 0x21436445d58baa 0xb5e16b8a7c8ca7) (w 0x1aa62f382051231 0xfa364c5490c35 0x24b4578403f8a1a 0x46438846cb817a))) (q (q (w 0x8343dc8159099e 0x28c05280a1048e 0x25c04a81011072 0x25b4008892e8233) (w 0x56c29e852b11a6 0x46406284a3041a 0x62a267c6cb012e 0x28c0c08a6d061a)) (q (w 0xdf441c833d06be 0x8320c0c1ad051e 0x96c4b3430d8946 0x113c186815b0306) (w 0x6b405f80bd1072 0x6342958554861b 0xcf40ad820c867b 0x163c08184a3095e)))) (q (q (q (w 0x2fe18681ad017e 0x91c10681eb16e5 0x60c3dc815902b6 0xbec41c835f125a) (w 0x28405280a3035a 0x7ae16a837d0d2a 0x63c6008b3711c1 0xd2c1a8834d06a6)) (q (w 0x269c4ee802f11d2 0x60c18a835f10ae 0x2043dc80c902ae 0x6b441c88ff03d6) (w 0x141a017c0a10146 0x2a4c48340c9812a 0x41407a87b883d7 0xcf617c8888861b))) (q (q (w 0x76c47f8cb30dbe 0x44445681df0e16 0x12ec15482f5184e 0x1b7a088c85703d6) (w 0x23fc17c8889063a 0x22b4075870b13ba 0xbd40f58cb30592 0x44425d88570552)) (q (w 0x2c82088c2051766 0xbdc0f542f5810a 0x160c368435f8222 0xbc443844bb8d5a) (w 0x7ae0f5835f0a0f 0xd7e3ef8c8117ed 0x15564ee8c7d12dd 0x1b2e040807b0f71))))) (q (q (q (q (w 0x57413d837b0369 0x13243888541041a 0x12dc3658c4d0a6a 0x6c40a682f305da) (w 0xd4c2e9890a82bb 0x15140ae437b8696 0x42417b89070c8a 0x8fc2a2880082bb)) (q (w 0x2c641bd815d0fbe 0x1dca1bdc2f31112 0x1b8e03b85d3852e 0x230c17988891632) (w 0x162374c2f7120e 0xb7431083750ca2 0xd4c48f80a50af6 0x14d42a0890b041a))) (q (q (w 0x1ba43ef84b7189a 0xdec087812311c2 0x191458c82f31112 0x2bba02cc2f7120e) (w 0x29f423e84cb0c6e 0x15041e68083041a 0x14d4147813d00b2 0x241c32284b702ba)) (q (w 0xd4c11f408385ee 0x31342a2890b1002 0x1f7c02c86450962 0xbcc4448b190106) (w 0x16647682f7120e 0xa3c1ea88a511ed 0x230c58c812311c2 0x137c25c8a9a8107)))) (q (q (q (w 0x238434381090106 0x20e461810f0246 0x1c440af815716d9 0x187a0aec6870992) (w 0x20c0a6815d0d96 0xbcc444858f0212 0x57417a408380b2 0x1642c78109029a)) (q (w 0xc420b415d8106 0x12e426384e907be 0x48c1e6810b11c2 0x574087813d051e) (w 0x20e09d80318106 0x122c085cc2112f1 0xf5c1a8859b091e 0x23fc1c783210632))) (q (q (w 0x20040ca8059115a 0x6bc44481a5052e 0x2c6401881ad0fbe 0x21c41ef81ca827b) (w 0x14ac48380d709ea 0x2bcc5b6890b08be 0x20c09e88e1098a 0xc40d281af1112)) (q (w 0x1642c786870212 0xa34244810a8063 0x2e1c1c683190b36 0x20e0cd81730566) (w 0x300a017c02f017d 0x2fe01780910232 0xf5c3ef80831002 0x4fc08488ad11fe))))))) (q (q (q (q (q (q (w 0x2c6444481490296 0x164179850511c2 0x146448385171186 0xa443b9410b8062) (w 0x1e9c381874b00ea 0x29ec5d9846d0c4e 0xf941028a0902d6 0x42c1a98351069a)) (q (w 0x141447088ad11fe 0xbcc2f388891632 0x146448385171186 0x11e4035410b8062) (w 0x14f466a820d03f6 0x5d452f890b0f72 0x1ae2ad88390312 0x1ee4123858b04f1))) (q (q (w 0x14c40ab8159041a 0x25408c806b12ce 0x200401780970122 0x23fc1eb80830fbe) (w 0x163c0848839115a 0x22240a4814b027e 0xbcc28288e11632 0x241c28b88c300b2)) (q (w 0x1ae08580310a32 0x200430f8097005d 0x162c2c1820d14ca 0x156c03583531216) (w 0x4fc0a588890216 0x1640848b1905e6 0xc428b8519120e 0x16607c86ca8063)))) (q (q (q (w 0x234c0f5812311c1 0x12fc392406b8062 0x20e26c84d5097a 0xd4c085c20519a9) (w 0x2740c084ce8233 0x31405e823508a6 0x156c050879313d6 0x1b2c17681270232)) (q (w 0x4c46186e30fbe 0x234c0f588e10bce 0xbcc444801b0062 0x42a00dc90b1632) (w 0xfd427a809d8ab6 0x22241a9801b0a1a 0x23840938b1905e6 0x242c01888d303d6))) (q (q (w 0x13d41ef8cf28037 0x1ac085855b0233 0x179c0f588e10a1a 0x42e1a9803111a6) (w 0x179c0f5811911c1 0xd4c04e803111a6 0xacc233409d9216 0x29940cd8565124e)) (q (w 0x1b2c048802e8233 0x46440080f90f72 0x23b420889930fbe 0x22b447f809d0a12) (w 0x6c18681eb11c2 0x230c1a9803111a6 0x2384091890b0216 0x2cc01888d303d6))))) (q (q (q (q (w 0x2934532401b9632 0x5143a688010972 0x234c0f588e10202 0xbe17988890062) (w 0x39c20285150441 0x149c5ca809301c2 0x1e043008743097a 0x12241468a150e9e)) (q (w 0xe341598aa10632 0x66c0b9859b170e 0x24645688ff14ca 0x7ac4708b37017d) (w 0x6c35e803111a6 0xbc1eb87df0127 0xbcc44480911002 0x234c2f3801b1632))) (q (q (w 0x200402c82c10062 0x22241eb87df0122 0x7ac47082c105e6 0xc446985e71632) (w 0x234c0f588e10246 0xc1420340598062 0x111424683b3041a 0x1612048c1eb11c2)) (q (w 0x27658c846908da 0x22240cd80931001 0x1b403b87df05e6 0x234c0f588e10246) (w 0x66c05940938062 0xf6414386af1002 0x13f4334866d0dae 0x166c049840b07be)))) (q (q (q (w 0x6c58c868f1072 0x238409181910bce 0xd2c01888d303d6 0x18c44d640b380b2) (w 0xfe411e851b09fa 0x2cc64080a10c26 0x8343a683b10daa 0x15b429284bd172a)) (q (w 0x120c0c88091013a 0x22b447f855b0246 0x7ac470868f0d7a 0x234c2f3801b07fa) (w 0x23b402c834b0062 0x1dcc1c18b4e8123 0xc342cb8093047a 0x6441fe8c810142))) (q (q (w 0x2cdc02c834b0246 0x234c0f588e10d7a 0x164c00d8b190062 0x174a02cc8ed0122) (w 0x26a40a687df00da 0xbcc444806b005e 0x2c6402c88c30a1a 0x234c0f588e111da)) (q (w 0x2aa2017c01b0062 0x166284811d099a 0x14244b1830d0299 0x6c017805905ea) (w 0xc446981eb11c2 0x11ec675409180d6 0x1ac55486690aea 0x6c017868f0a12)))))) (q (q (q (q (q (w 0xc446981eb11c2 0x14741e988f68127 0x14cc03686cb0112 0x2444618059029a) (w 0x2a8c1ef8aa90cda 0x964049820d08b6 0x6c2ba868f00d6 0x234c0f588e10a12)) (q (w 0x172a02cc02f0062 0x135c47b83b1059e 0x230c02c80dd074e 0x19b425c865b0122) (w 0x24c106845b1552 0x6c347806b04b2 0x234c0f588e10a12 0x241a00dc02f0062))) (q (q (w 0x6e00d802f85ee 0x1cc02680e10741 0xf7c2938b951232 0x2c942b682050ee6) (w 0x165c2ad85bf09ea 0xff4286848f0916 0xd7c2cd83190642 0x20043ef8297071e)) (q (w 0x48c0d281ad11da 0x22b447f85ad0362 0x6540f588e10582 0x179c01888d30036) (w 0x87202cc02f1112 0xf7c592806b840a 0xd7c2ad850d09ea 0x6940d688010b2e)))) (q (q (q (w 0x6540f588e10246 0xc4469801b0582 0xbe02c88f7005e 0x6c01781b111d9) (w 0x30fa00dc01b035e 0x12fc21884dd0e62 0x1032017c651097a 0x12441db80770bde)) (q (w 0x16637d825c8063 0x552039cbfd0815 0x21c66840918542 0xc540c1409387ea) (w 0x19dc2f989ca813b 0x2fe2b08bbc8167 0x2b4a085c095149d 0x140a08cc1190336))) (q (q (w 0x1b9c00e411d8392 0x6b4207401d8d7a 0x844055413d832a 0x18ac1fc829b0ce2) (w 0xa6a0a2c5890c52 0x120c1fc86d70cd2 0xb9c3e380a1028a 0x1a4c090813d0322)) (q (w 0xff442c858906ee 0x1b9428483b8827b 0x3c42341458b12 0x21640a2884d027a) (w 0x6444a987c6827b 0x90c409847d1286 0x6320a2c1a507f2 0x514031853302ee))))) (q (q (q (q (w 0x214408c87e7034a 0x48427a813d1086 0x10ac1e48847025e 0x215a0a2c25709a2) (w 0x2844094155818e 0x5ec2e58a4b03de 0xec42b782a10c2a 0x55417384d30f8e)) (q (w 0x196c25c866d099a 0x69409e8121100e 0x1ec03180bc82ab 0x2541508b7707f2) (w 0x18e0d281210ade 0xf7c03185950f8d 0x4643f3815509fa 0x21340a2850d108e))) (q (q (w 0x4844218851100e 0x1344215813d0d26 0x1bc442b406384ae 0x18c28481b1049a) (w 0x18e12b84d10856 0x305204ac0ff06f1 0x204c26684ed0126 0x24e0d28807012a)) (q (w 0x6742cc849107b9 0x110c60f82ba817b 0x12bc04b81e90126 0x1f9c0d280bd0f8e) (w 0x15dc2b9884d14ca 0x10ac34980630ab6 0x179c090825709a2 0x2122031c25710aa)))) (q (q (q (w 0x95c42a8063023a 0x24e379876c80c7 0x1c7a031c06307cd 0x3845eb40978392) (w 0x20c648892914a6 0x19043108141040a 0x5ec30881c10162 0x1bcc42385f1018e)) (q (w 0x210c42888070012 0x212400e8859107e 0x138412b885500c6 0x442004c84d10ae) (w 0x20fc004884b0e3e 0x95c42a884900c6 0xb7c5e885d68013 0x7632884b90c9a))) (q (q (w 0xbea05ec3510e11 0x26004806304ae 0x215c12b809710a9 0xb6453d40098012) (w 0x25e3ba83c280c7 0xa4a063c1b10011 0x215438f86f10a12 0x31c42b800904ae)) (q (w 0x179c34b8cf28013 0xad2063c353040a 0xbcc43e411188fa 0x46646b87f514ca) (w 0x169208ec6f11329 0x15e4542413d83fa 0x55619586ba828b 0x127c369825b0c81)))))))) (q (q (q (q (q (q (w 0x151c5c285790c52 0x208c3088a970a6e 0xbcc004415d8d4e 0x1f0c20c809882d7) (w 0x3a42a188c68133 0xcec4d3817b8fea 0x6061778865062a 0x219441181c119b1)) (q (w 0x5ea0c0c18105de 0x60446c8c950a96 0x5ee17788650552 0x60629b85471709) (w 0xd4c1028bbb0d89 0x72e00185a08393 0x234a0f7c2ed0011 0x20220fec8e103d6))) (q (q (w 0xfac0f5420d8762 0xd9c30a868c83d7 0x2282108c393068e 0x1d1a11ec68f0afe) (w 0x12040c5424d8a02 0x2a4c46a418b831e 0x184c2fc425791c6 0x2212ec6430c82)) (q (w 0xcec0d942798d56 0xa3e3b5835a850f 0x932149c6fd11ad 0x72c46c424d8d26) (w 0x2e74225802c8397 0x1d2c147402d8a22 0x249c12a8c0e851f 0xad62ea88ec8543)))) (q (q (q (w 0xaee3f983eb0fe9 0x79216bc4b105ad 0x21d20f2c38b06aa 0xa8216cc53f0aa6) (w 0x1ec1d642ed8f02 0x8da17ac14d012a 0x27dc164823780a6 0xbde15483531032)) (q (w 0xaa416e823705b5 0x4f45b78338846f 0x78415482d5000a 0xbee0918af485bb) (w 0x25e20f4c1ad03d1 0xc644bc43059326 0xce600c8b7a861b 0xd7e43d83eb10f9))) (q (q (w 0x322219cc01f0671 0x4b427b43678b02 0x1bb434e4375899a 0xd3405e437b8cea) (w 0xe4e2fd8008817b 0x1c320a9c15307f5 0x162c4a643a18b16 0xfc428682fa874f)) (q (w 0x4b609684f48773 0xf0e31589490d9d 0x221e4c5890925 0x6b41bc41018202) (w 0x10ec2bf822886f3 0xae615c80088453 0x9ac3a288cf058d 0x2afa1e9c38b071e))))) (q (q (q (q (w 0xddc25d43d98cae 0x23fc00188cc87bb 0xbbc066886287cf 0x4418a85630616) (w 0x33600183350012 0x6643e983f30365 0x24a4077430b8ac6 0xbcc004820518be)) (q (w 0x23344488a09076a 0x1bcc066830b0ac6 0x11dc16c40cd87d6 0x3be1f580cd11aa) (w 0x21d445a80990395 0x156c2c1806305ba 0x10bc102814f13ce 0x11dc179822d0012))) (q (q (w 0x3bc3f981990fa6 0x138437980cd11aa 0x18e1f5881f119a 0x32cc0e5834b0bbd) (w 0x1384179800905ba 0xfac40f86f3119a 0x334499832a819b 0x127c45a85f105ba)) (q (w 0xa4c2548bc90996 0x1bcc00488cd09c2 0x1902066c3eb103e 0x121c27181c1085a) (w 0x166c16f81cb1266 0x18c10288250b2e 0xfac40f84e10de6 0x179c06680090552)))) (q (q (q (w 0xdf41f5898b05e6 0x336199800880c7 0x22077c1090011 0xb04086410985a6) (w 0x3d607a8008821b 0x2207ec0fd0011 0xb3c0044105820a 0xb3e3408008845b)) (q (w 0x22169c6870011 0xadc00442f38d0a 0xc2e1968008856f 0x22195c32f0011) (w 0x7c400441ed83da 0x7ce16081f283e3 0x22196c3410011 0x28d4004432f953a))) (q (q (w 0xcd622080088667 0x2207cc0f90011 0x2e0c00443418ad6 0xfce352800887e3) (w 0x221cdc39b0011 0x2f4c00443f98e22 0x10161608b5887f7 0xc92207c2c10c39)) (q (w 0xb0412f43258582 0xc1e183800884bf 0x286220ccc2b0011 0xcfc00442c18582) (w 0x104e2098008867f 0x2200dc01b0011 0x265c41440098232 0x1bd40bd4119877e)))))) (q (q (q (w 0x7f40bdc1b702d6 0x3ac01982ca836f 0xb2e1ab86588067 0x4221dfc2f911bd) (w 0x1c2a185c2b70616 0x3212215c5151306 0x66c3c081730566 0x4e609c8484885f)) (q (w 0x2912220c90d1169 0x81445288b518ea 0x25d428f82f910f6 0x17cc1bd444391a2) (w 0xfdc254425f84be 0x1a2c43d839911aa 0x232c22188c7038a 0x19ec468851f04be))) (w 0xf94677425f91a2 0xdee10285e7116a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139102516093015),(2,1491011),(4,8265105201110352314420),(5,67),(6,139104664338552),(7,140202162593975),(8,66527433515093),(10,9408979023550479835298),(11,163),(12,119860593524869),(13,2064436),(14,74357129228999521345134630),(15,119860593524871),(16,98531513050716736928202824),(17,119860593524883),(18,702641815212294172),(19,14647097636781151133702),(20,140204712845519),(22,802221719300347437745439014921),(23,21103644581454906052675932435790618668),(24,454916894383218705),(25,46733271146501),(26,3837377671029682577413),(31,118210990080145),(32,116561655931021),(33,139649050722388),(36,46733606690845),(44,123709488177345),(48,11678310543),(49,76472380379373803129200695),(50,1139536614974365860),(52,74356280566225577106915463),(53,66527232049207),(57,468416697343721480),(60,653661659850430338636724617220),(62,7564070381717485133959),(65,3911092592480604028934),(69,1130525566757953671),(70,1153061707238989887),(71,468422194901843975),(72,102266460979345),(73,76471679389625042964070560),(74,7969714102104635875461),(75,14647165196274395291652),(76,9445764402767389851686),(78,5903665253400882282557),(79,4990027413439234661082624713826367),(83,999912927468421255),(84,1153061705292939440),(85,1148536114761842854),(86,8191151596581332107406),(87,468426593351049284),(88,69825498570825),(89,140204444524760),(92,90713400713236),(93,5152286701149666038394332898271368),(94,14352044306644888641580),(95,436896997912944672),(96,515044718053547153251739172996),(99,67103352950395508716216375),(100,7416370328338242347144),(102,106115557072948),(104,9002984002601856114836),(106,571992890830938144),(107,122060220833975),(108,116010960257179),(109,125908377215123),(119,14295408692),(120,1139514613868953628),(122,10000425012),(124,118208037281844),(125,117110270566547),(126,117107988783156),(128,10537312308),(130,10000310324),(132,9002857882567748780084),(133,7674624745370176069774),(134,7822122130718134927413),(136,13423403151),(137,802216581217963559589350285382),(138,7181353014),(140,454910295165534213),(141,100615448461398),(142,9335124485567065891024),(143,257522056647699684107009564678),(146,963850594338021462),(150,999917878962077843),(151,999917878961954963),(152,12818243637),(153,999917878962151559),(155,12396648908482947579920),(156,65289927223913072338960438),(158,468404601172123684),(160,495453138514796551),(162,9445881507353825239200),(163,9408978992213727133853),(167,140754602934447),(169,8191318252310351839386),(170,5192923331761572830935764128243874),(174,77380661434350473959882838),(177,5704417299),(179,144297005242303993884846205946232215584774),(180,1139527817539190919),(181,1581108),(182,1148557009912398040),(184,671072082297528349),(185,436884902144081949),(186,140200551743650),(189,1139534415145738326),(190,6715317451105015078933),(191,7674566192526900969608),(192,1139534415145844822),(197,932349587209011350),(201,468429892288585781),(209,141304223744096),(213,8301953676907440742550),(217,1153027620231151761),(218,1013423728363749521),(219,1013427578131193942),(222,29140078272532),(223,62871263923449768778539150),(224,1139536612759576738),(226,139103322169537),(227,1153049061915222125),(228,69826370871351),(229,1139536064412590180),(230,9297771557680960929864),(231,1139534415212822711),(232,139103590490275),(233,5704687635),(234,140204712960188),(235,609131789255712106105778913414),(242,21103644618587364169430307100682256390),(243,1144031967391498361),(244,114358941220999),(245,712789),(246,125905692565556),(247,1499188),(248,125905155432500),(249,94569074032693),(250,65287897883856547266994185),(251,7969930299079227113617),(252,802216581217963555740656402436),(254,16913187028),(255,4686022491054524137479),(260,57178296033327),(261,549710667369788644338594611334),(262,13221273653),(263,55529364168754),(264,77380624446286732218327202),(265,12215181446),(266,544996035299942449),(268,973052911028459847600014983206),(270,66527232049190),(276,9408947483511224983752),(278,11074183220),(280,1153060608197230779),(281,32038895677780574146437148),(283,3173222820734921252885),(285,571992890830880815),(286,1148538315999994006),(287,35738288889873),(288,140204712927415),(289,114912388505734),(290,292768063861006357),(291,102266259734690),(294,9335020892328396513442),(295,6778363942),(298,14905446628856040955950),(299,1144031967324389497),(300,9076811514592278274198),(301,105016045478050),(302,77380403112367901401219248),(303,9335065927769477775415),(304,18135879781297667837149190),(305,604185167070210948325499510932),(306,60480119300118),(307,950370033166598281),(312,1031441426750709908),(315,15101255878),(316,77380587633839737316589620),(317,7674764365205163180177),(319,1368207),(320,972888032712753297),(321,67102983767830900373586054),(323,9445872482560639213713),(327,32038895686787773938122796),(329,1139533865389334624),(330,9408839394919600980130),(333,999917328870719671),(336,14905541226988472541216),(338,113263121064103),(342,136902620020800),(345,35737148063773),(346,16913473632),(347,12550823988),(348,12013690932),(349,1139528367697264668),(350,7748456756011550802067),(351,1139536064346128471),(352,103914922868789),(357,2576128482901691205581367360503814),(358,1148557008301646014),(359,16980549684),(360,9408947481311798935702),(361,16443416628),(363,633895426113660070443569381512),(364,1139527267782991956),(366,32040371597466399528099869),(369,4685909895568966557751),(370,468414497783316497),(371,53331213426705),(372,1148554809546907864),(373,436900845800628241),(374,2576128490155799620174094574985248),(377,16443547700),(378,4381522934052738601692297142878353),(379,38386567995586860485615652),(381,118761685901510),(383,33539064520742),(384,981897982156128310),(385,141304223694912),(386,21103644608687471038461504957935108140),(387,77078356084374783311233076),(388,626472621138103524637941620801),(389,9002853371271070253108),(390,17614096554156082120668584883545014301),(391,8301967167362673287304),(392,1130522268155822230),(402,7379400237759766896661),(403,292763114984939537),(404,869298643609600157),(405,139100906020916),(406,139100905775156),(407,972894631594852404),(408,1139514621251829917),(409,118211795779636),(410,1139514621251829812),(411,1148536115432800413),(412,981900731069595794),(414,16913473600),(415,9335083923479846879284),(416,9408979010355668992052),(417,972878135564599432),(418,136352394838070),(419,106115691282594),(420,125908377215139),(431,1139528367697559616),(432,9002984002601855557765),(433,106115690905654),(435,8265145765950108827744),(436,69825297276990),(437,140200551833772),(439,1765480329940230190),(440,1139547611432919241),(442,1108007568621101203),(444,972859992817410181),(445,64080447682188219385364535),(447,125909182521477),(448,76473708635022401366319169),(451,702640713217089569),(457,1148557007630123060),(460,69823350890549),(461,1148557008569606196),(463,80273342496835),(464,77078245480468785201938582),(465,77380661434360918514786424),(466,262468981064588184402272632836),(467,9408771827179080302737),(468,887298196832829572),(469,896305396087570564),(470,950348591616016516),(471,124804368744580),(474,69825297080375),(476,14430101705),(477,119860593524843),(479,117660697165910),(480,74356870735914802328141919),(481,77380661420849021664755887),(482,11953940565911115702276),(484,9445881518898629935266),(488,8449613206687674122437),(489,17614096554156082120668584334258864148),(491,53330676531217),(492,1130533264211607716),(493,1026932878649892996),(494,1153061708849963191),(496,10804756496),(499,66527634841684),(501,16979255381),(502,7637857358011517993096),(503,12027664488512367419398),(504,140204712501300),(505,118207835955252),(508,7748326147773932134452),(509,968391031362986036),(512,999917878962176183),(514,954848892909838389),(519,76473118411324069168316469),(520,572010483352526865),(521,9335083949869669654580),(524,1121513419298078772),(529,1031448024156020871),(530,1139533864852758624),(531,9408979019704268750876),(532,140204712902839),(533,551275048792415818920908322771965051027460),(534,131398619414583),(535,21103644608691097889752363336064270365),(536,15053020595190753755202),(538,923326993851793540),(539,123151745204276),(540,932334193106534532),(542,55531042127949),(543,986377388634980484),(544,7822320258861209649234),(547,1139547059529613432),(548,66527836258374),(550,1008892638194090080),(552,999917328870744247),(555,76774685616783690067050544),(556,959380530956247174),(559,16711901399),(565,468422195505561607),(567,53330676514833),(570,9371990937271434322085),(571,17114456257),(573,1076479072627450006),(575,117111814070405),(578,65289927088805083517845558),(586,9002984002601856082053),(588,105015642783906),(590,8412417914134711410709),(594,1139523968308584512),(596,139103322095700),(597,468428241007689735),(601,139102516789344),(605,1153061708849963198),(608,8121049126),(613,140752589545673),(621,481942341511979081),(626,123708950937735),(627,46733271146516),(629,468400752075808773),(631,122105418783585388640698400),(632,9335083936125573103778),(634,999917878962077846),(637,1013428127551529110),(639,69827176439887),(643,16913473590),(645,139104932782281),(650,262463237744594294381683556356),(654,4464566976134219612168),(659,52232909922324),(662,1148557009174118615),(665,8191327264454791561351),(682,262463237633904823839481896966),(686,968391031296286854),(691,9335016377178527531072),(694,311992929939422362203222278210),(696,116561185243190),(710,139104663568484),(718,609131789255712102804559675540),(719,999919526551486614),(721,1139536064413335652),(725,35737684910097),(728,382843356084346909),(729,60480119423031),(730,9335083933376794034340),(731,1153061706232332450),(732,468429893161099269),(733,9445746394417134674080),(734,1108005919353659542),(736,57179302780975),(739,1062977070777794724),(742,67102135271651103980306574),(744,9334710100518767632471),(746,16913473761),(748,999919526551462038),(749,139102583545977),(752,60479918235721),(754,468429890946195488),(768,486445941139349577),(770,3837377684225969987616),(771,436884901539848209),(772,1148538314254688406),(773,572017632795410470),(775,200118431744044),(781,8043748802220925706402),(783,1135017066924613697),(787,1648386740299874350),(791,139654017433774),(796,9445795929614452318384),(797,9335034403677772824780),(809,7969898751339095310469),(812,2576128482901506738140630264987654),(821,981899631423717575),(825,972894631259168916),(829,2039860),(844,69825095983177),(845,851227062508625949),(849,1139528367697477686),(852,66525151551510),(856,2150098845719558045365482201071620),(857,7896071221203576725568),(858,74961813071872313356689428),(860,140754602811567),(867,9335016377178527694912),(868,68010121102123462600966301),(869,138548264181897),(873,1153061708313116862),(879,14905446628856175190060),(881,544975691448770577),(892,262463238002862224959869075460),(896,141304157642816),(897,1769950938648330244),(899,46732801245204),(900,1751958533056086060),(901,1823994134176776196),(903,1842008532686258180),(905,454899300049502253),(907,3350793),(908,1157564204669730870),(910,1013429776751501447),(913,6328060360181297961063268193794466912024816441938862810644484),(914,262470492295739760873408970758),(915,164713947541568510643951979866616934817796),(917,3252503),(919,1153060608666992819),(920,3350807),(928,9445881505697040482359),(932,109963444289600),(933,1769972931565568044),(934,9999917138),(935,1783483730447679532),(937,1819512527466643500),(938,1842030525603495980),(941,3285297),(943,14499618272979467206722),(945,468427692459982865),(946,17248821312),(947,1148554808674410697),(948,3187007),(953,66524144861192),(954,3252549),(955,9335151505515361149124),(958,3318087),(960,14942340130748496445506),(961,9003056068993060544676),(962,14610298737421724516418),(963,468429890946179080),(966,262472305868950137102397882384),(968,3318097),(969,628940642424331268322118254734),(970,10134519862),(972,7382802487),(981,80273342496875),(982,1026900988382969956),(983,136904230830134),(985,900800198816596040),(986,954843394345042004),(987,864771401797632064),(988,138548264091780),(989,1143994578694602878),(990,963850593599782998),(991,819735405523927094),(993,125907840344228),(994,657604719426961424),(998,7932955736241568268438),(1005,1008928926306238620),(1009,55529028624404),(1015,1008886589873487968),(1022,5192928284428424283132886750036124),(1028,6778552373),(1032,66527232032821),(1035,3837377668281373466660),(1036,571992890495377430),(1040,58280894718005),(1042,6778445877),(1046,68914527588630798256013332),(1048,74960116002972966844801046),(1058,468429891147628597),(1065,572024230267854903),(1070,9076622340864584368191),(1071,1134992872366907445),(1083,2150098844208105591415719610859524),(1095,262463237818372264576107577350),(1097,8449581680390435315848),(1099,136902083084342),(1101,1117012568181407864),(1103,941309501624598536),(1106,55531176271927),(1107,17282012711237326575327518455906025508),(1109,1116972980930379896),(1113,9371972920119111884869),(1134,1139547060267761784),(1152,454899300049330196),(1163,6383316631413488566420),(1165,51682885574678),(1166,1153061708313116883),(1170,34088551882774),(1171,69823350824992),(1172,57177154953221),(1173,140202229817554),(1178,138549270413376),(1181,119305065365576),(1184,9371648620261259255829),(1189,119303454752840),(1190,8191286718314249896081),(1191,119303454769224),(1192,468429892288585764),(1195,135255031472338),(1198,9445881522748867313852),(1199,999917878962102407),(1203,855770251199168654),(1205,4949482416688578074037550645952645),(1206,999885439275024526),(1207,30240126828564),(1208,136905774579798),(1210,139104663568468),(1211,1143996227424780340),(1212,262470492037476332793191841836),(1213,7248584757),(1214,7933005284632488460420),(1215,32989308690452),(1216,972863841108033671),(1217,468414496642482183),(1222,88521222914112),(1223,1013428677844263047),(1225,69825498669118),(1230,9150242665829321703544),(1231,9445881522749001294014),(1232,292763116192899092),(1233,292764215905853460),(1235,32989040254996),(1237,999917327528231054),(1239,136903425425460),(1241,136903425425462),(1242,9445872513900546457788),(1243,571992890495352870),(1247,8560262140434176311432),(1250,572010484829143110),(1251,1139547610493419735),(1254,572010484829003831),(1255,292763116058705949),(1256,436900845800923153),(1259,1153061709319749815),(1260,136902083084340),(1262,32989040255012),(1264,55531042127945),(1267,34088551882790),(1268,495453137776599078),(1269,628940642424331266672850813070),(1270,9999917124),(1271,486445941139349572),(1274,468429890140897318),(1275,571992890495377446),(1277,46734747541533),(1278,9445602264933595480221),(1280,1139536614907257008),(1281,55531042054197),(1282,8412616123095850721344),(1283,9445602264932790042685),(1284,57180443566087),(1285,806214156650209318),(1288,454903698095915016),(1291,55531042054164),(1296,8412616117598292582454),(1297,97311141642272),(1301,1117003218305491064),(1303,17249017982),(1304,1139538264443338916),(1307,69825297104947),(1310,1918587496001439842308),(1312,9445881522749001547966),(1314,76774611343354311962173478),(1315,30240126844950),(1321,1918587497101152796676),(1322,7674566190327676371077),(1323,15089819494550180372486),(1325,83016819294246),(1326,382838957232504861),(1329,113260906021007),(1330,53332622712861),(1333,9002984003701568995476),(1336,936844940499099784),(1341,468426044132106278),(1343,981889732597473426),(1344,9445872513900344090685),(1345,1121524412534521910),(1347,9445746394417134698656),(1348,9445746394417134690464),(1349,1121524414547656776),(1350,8781474434586324025489),(1351,981897982156275784),(1353,8120885333),(1354,7969930299079226622021),(1355,1153060609606852796),(1359,292768064666525749),(1360,14905446628855638130717),(1363,1116972980796063751),(1366,382838957366747165),(1368,32038969451238373051219972),(1370,1139534414608859200),(1372,67627347935270),(1374,53332622712849),(1377,9445881522749001416894),(1382,968371786755506323),(1383,7248584740),(1385,69825498669088),(1386,140204712845502),(1387,1153061709319692478),(1390,140204712845505),(1391,57181181886519),(1392,57181383213111),(1393,1117015317564457080),(1394,76473708644076886601162872),(1395,981897982156210240),(1401,17114521813),(1403,1117010915222388856),(1404,69827176046639),(1407,77379960255384546129690686),(1409,4021795574921199894572),(1412,32038895664264827462058000),(1415,279253416822579237),(1416,69825297096763),(1421,549711270947254737214635131022),(1422,58830852235300),(1423,1148557008100319422),(1427,1144032512986611838),(1428,57181181501447),(1432,468428243826499616),(1433,9445701345220747591734),(1435,138553432137854),(1437,4685909879624235933725),(1438,141299458506806),(1441,968378385771675814),(1446,69825297129531),(1447,17248010304),(1448,103908211408928),(1451,16039845943),(1454,1013431976379072695),(1455,105011884277854),(1457,468429892288651341),(1463,47832447205383),(1466,62870636594536925292011662),(1467,932341890627543180),(1470,1139547059462455416),(1471,1819512527936503857),(1474,981902380337037398),(1475,53331481927712),(1477,7969961829224622252167),(1480,14160666692),(1482,6107603012),(1483,1139547058992291960),(1484,74961370777932934717407352),(1485,139102516789276),(1488,6778642487),(1490,1117012568382709880),(1491,604183655912936430039030988932),(1492,9445746397715736690881),(1494,30239120080915),(1495,14160666644),(1498,257522057164208510473557360676),(1499,122408425186410819356295234),(1500,119688342092277903713206338),(1502,436900846203641888),(1503,34088820334630),(1504,1004420928631717972),(1505,119311306784854),(1506,1004420928095387712),(1507,1139534415010627612),(1511,7969952817074612125841),(1514,9076770979996205965513),(1515,3173137230899041058820),(1516,14905446628856040898589),(1519,57178296025124),(1520,7563957791726800871560),(1521,8191327264457543311495),(1526,14315123789751604518916),(1527,16913014838),(1529,571992890495352854),(1532,131405062922374),(1533,4219246330294658346999938901147780),(1536,2150150837085366486082543669100548),(1539,130299108040772),(1542,67103352950438944727810182),(1545,609131789255712102807176921222),(1547,7084369465202650300469),(1548,140204713124047),(1549,9076770979996407218326),(1552,53332421566496),(1554,1148557009912447198),(1559,51682885427219),(1561,572010484829003805),(1562,1153061707239112879),(1564,69822679785519),(1565,140204713099439),(1566,9408852905719624155286),(1569,9445881522748867059900),(1571,8302034716959037333646),(1572,1153061707440578750),(1575,1008923424519667808),(1577,382841706145816605),(1584,1153061708313141438),(1585,140754602811582),(1586,77380587633871627314798765),(1587,9261373532570748764310),(1589,9076770979996205965462),(1590,136903760986196),(1593,972888030498160785),(1594,1148554810553467081),(1598,262463237855265752723526688774),(1599,1026938368556441637),(1600,1135017066924613713),(1602,14905541226988472623148),(1604,1008926177124515936),(1605,55529364185141),(1606,35737685041172),(1609,5192923329947888899567644306800796),(1610,55528894382100),(1611,139654687866944),(1613,454892702778236933),(1616,454910296507981844),(1617,51682885574711),(1618,77380587633871618253971509),(1619,243207025469734916),(1621,81917307691044),(1622,959377231616049297),(1623,3691421718),(1625,4161200181),(1629,55529028624432),(1631,123158255108150),(1632,1026932878649893001),(1634,16912932928),(1636,16911958070),(1637,136352328237109),(1641,139650929770550),(1642,572008833883758630),(1644,77378373745322216774885429),(1646,139646432968758),(1648,35738289143825),(1651,15089914069593136472110),(1654,1004372540053184550),(1656,32038969428724223540781060),(1657,572014331978850359),(1658,123709488275639),(1660,57179302772791),(1661,972863841108107399),(1662,1139536613296603300),(1668,46732935602181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c356857f0d99 0x1a8c177856687ef 0x110e66484e10006 0x23b44708cf510e1) (w 0x33d42b3444b91a6 0x218a229c2ef10f6 0x12ca229c4530a86 0x4d4262869318d6)) (q (w 0x235c46488670a0a 0x110e221844b08a6 0x7ac65f81c502f5 0xd7a229c4431992) (w 0x332443f885b039e 0xd64221845309a2 0x19020e7c34b06aa 0x12ac5eb4355853a))) (q (q (w 0xd6632884bf05be 0x13f2221c5ef12a1 0x17d42e144538246 0x532233c3c70c26) (w 0x49e03f850d024e 0x11b607f80f30869 0x238a23cc2f110c9 0xbe443e42e985d2)) (q (w 0x1fd42a588e08903 0x11e46458483863e 0x237c33d88df11b2 0xba223cc8df0902) (w 0x19ec15489b70a3e 0x21f41788865040a 0xba646f8479077e 0x18f21dfc2f111bd)))) (q (q (q (w 0x1fd212dca4104b6 0x96c315833114ba 0x184418a816d18da 0x1a9c4118a970be6) (w 0x329446c425b8db2 0x25c435386d904b6 0xaa400688df11c6 0x8144fb83bf10ca)) (q (w 0x19ec47083bf10ca 0x19341ac425b91be 0x237c12d8480877f 0x75435c833484b7) (w 0x15345c288230db6 0xac408b44798a76 0x33e44db82e100aa 0x1d3c39582050bce))) (q (q (w 0x227c12e448186a6 0x18845c28099116e 0x1543a085b30b06 0x24a40658bd7009a) (w 0x225418a8397134e 0x291c23b86950dce 0x179c41288d9040a 0x238212ec25b02d6)) (q (w 0x209446c825d03aa 0xbbc432425d82d6 0xe5e43e825d84ba 0x224a138c10304e1) (w 0x36c1a482670a2e 0x113c24d83388913 0xce606d84c70912 0x107c20a807f0755))))) (q (q (q (q (w 0x166c0ca8152882b 0x14bc29d83f5039a 0x1fc00f841b0a56 0x121c26883fd0b5a) (w 0x17d420a849b089e 0xd2406d8683092a 0x54e1e585170672 0x10fc1d7840f0ab1)) (q (w 0x105422784b102a6 0xcbc13884950bea 0xd2406d85170672 0x1a206dc3cb0d06) (w 0x1b94624406780ce 0x54e2a185d480d3 0xdc434e85f3057d 0x25fa0e6c6790dd6))) (q (q (w 0x14242004271862e 0xecc2468406865f 0xd2607484e68673 0x9a657c82691571) (w 0x14e4f380531249 0x5ca1e5c0270105 0x27b408443f5990a 0x863138020881f)) (q (w 0x1472075c0eb0231 0x260a08cc40d08c6 0xfac0db44158be2 0x18c12f41b789a2) (w 0x6dc2a188c70b1e 0xfac12f4063838a 0x106e2a18446836f 0x107e45e84db11e1)))) (q (q (q (w 0x13e02780570a39 0xff417482bf036d 0x15c45281ca80af 0xe9402a851c836f) (w 0x2784215870b0436 0x5bc18c8aa112a2 0x17c416a80050642 0x125a02ac0e701c2)) (q (w 0x1c4206811916c6 0xedc2f887910e16 0xabc58789508233 0xa5c08c8b7f0dbe) (w 0x17c416a80050522 0x602070c0e701c2 0x115c1c4834b18c6 0x163c16a86f101c2))) (q (q (w 0x1b1c0e588db00aa 0x136402b80630be2 0x231c1db854b0fea 0x150c02b81cb036e) (w 0x15f41f2874080ab 0xc1a982570dba 0x18c1f585670be2 0xfac00183fd06f6)) (q (w 0x38634783c880af 0x1e143c687750225 0x23541f588e281cf 0x218c54988648227) (w 0x1f4c1f587d48233 0x6de2f185a282df 0x86e219843b0aad 0x1904024862d0669)))))) (q (q (q (q (q (w 0x1fd424f838f0516 0x21f4411854b0302 0xc54378861102f6 0xcd215fc543118e) (w 0x65c3ea827b0692 0x151c0c087f5093e 0xafc2a188c70a96 0xc540bd887d1046)) (q (w 0x7bc43241978362 0x1f5411f8353057f 0x104209423f8fea 0x24412380c31402) (w 0x12411f827b014a 0x5ec43e88230362 0x151c118815d11c6 0x127c2a587f50cce))) (q (q (w 0x231c3788a970302 0xafa061c1970a86 0x57606188b700aa 0x23642418c7f102d) (w 0x231c1db85eb02ba 0x30c46c88b70a86 0x1bc4265415d84b6 0x25320aec18102ba)) (q (w 0xe5c4714181835a 0x8fe2538416832f 0xba65c3856d0b2d 0x202218cc4a31135) (w 0x21821bdc8f91166 0x5a21d2c86901b6 0xa4c47641698a9a 0x104e2f681928793)))) (q (q (q (w 0x1d521b3c58706cd 0xe2c1c7834f0522 0x3192215c92719ce 0x116c5c244338c32) (w 0x15345c2443b8a56 0x2a4c3e944578a56 0x10ea22dc7d50fba 0x1b6c1a0895d133e)) (q (w 0x176c167869106d6 0x17d408e436b87e2 0xc351411d8962 0x14fc180443b90ca) (w 0x14c04143018aa6 0xabc3844463846e 0x26dc390828d0522 0x80c03880ed0446))) (q (q (w 0x294a000c0070002 0x410282e11252 0x17c41a983bb08c6 0xb62000c3eb0162) (w 0x61c27e40078aa2 0x1eca076c11b0d26 0xbdc242850d12a2 0x46e2f687bd03c2)) (q (w 0x1ef428684130f65 0x26d20c3c7ad0ba2 0x277427c8311062a 0x25ec523860d021e) (w 0x1ef40c38485040a 0x7841d683ab0ba2 0x32ac26f41878f5a 0x1ed433f8505090a))))) (q (q (q (q (w 0x17443de81e1030e 0x61e3d683a9075a 0x7da16cc3ab04ed 0x104439141f7896a) (w 0x2e841ac8727087a 0x93c2dc879915be 0x1edc3da82d90fde 0x1eac0c3816b0666)) (q (w 0x8141fe84e1073e 0x14340fb87c50bce 0x16a428588ab0752 0x1fba188c3ab0f5a) (w 0x1bc43db87bb0822 0x1f1418886f30db6 0xeac1d4850d03ee 0xc4633e877683ef))) (q (q (w 0x1efa1cfc0170751 0x21721d4c2ef00c6 0x5c0c343bb8d26 0xbe445587b90de6) (w 0x2e42e5441382d6 0x29ac06e84130c22 0xc3de8505090a 0xebc0b582f91156)) (q (w 0x1ee433f8017073e 0x29ac0b880248173 0xe7c2828551090a 0x1edc3dc867f002e) (w 0x27dc3dd41718172 0x7343df8689040a 0xc44d851905e2 0x10fc21c81710f7a)))) (q (q (q (w 0x1edc3dc8017086a 0xc45540b98172 0x2e419984190f7a 0x5c1d687b9073e) (w 0x14340fb84848173 0x10d421f80b90c76 0x1ee418880170872 0x2a3c0b8c3af073e)) (q (w 0x5c21c8435087e 0x24c1e08b5e839b 0x10cc0d7865f0d3e 0x10fc05c863b0de6) (w 0x5c21c84350f72 0x3b408541f78472 0x164c06e8487122e 0x1f1434983c10e0e))) (q (q (w 0xb9401283e10f7e 0x7dc3db804905ee 0xb040f981d50f76 0x19f430885cb03b2) (w 0xeb41d5839f075e 0x2e43da81eb0c76 0x10fc3dc81cd0be2 0x3b600b8439086a)) (q (w 0x1b6c3db811b0f75 0x7ac3dc81870de6 0x1eb400b80b90f6a 0x48c16840ed81da) (w 0x152c012411b8d1e 0x1edc284848518a6 0x1ed407687ef0752 0x1ee421f80b90c76))))))) (q (q (q (q (q (q (w 0x9600b8439086a 0x13e410282a914b5 0xeb41d5850f090a 0x18ec012889b0d16) (w 0x10d43dc843f0172 0x19ec012c0170872 0x61e0f583e681db 0xf72099c5870265)) (q (w 0x15dc1b341cd8d22 0x7460e884f083ef 0x1f204ac1b90129 0x4ac15e407d834e) (w 0x8a634782288257 0xc1a11cc5170929 0x17ac30042bd81b6 0x9a613682688583))) (q (q (w 0x552136c1b905e9 0x77c60041558de6 0xb460058bd683bf 0x10e421f82d90c75) (w 0x1ee405c8017086a 0xbd601281ee85b3 0x155c50b81650001 0x1eec17a87bf1912)) (q (w 0x1edc3d982d90726 0x18ec012816b02e2 0x5c21a8439087e 0x2e43da87ad0f72) (w 0x5aa000c0ed1156 0xabc24040ed804a 0x8241c987bb136e 0x1eac102821f0522)))) (q (q (q (w 0x10e421f863b07d6 0x172c0ec8017086a 0x2e43da80ed0f6e 0x170c2ee85f31156) (w 0xb3c1d7839f0c22 0x600080250f72 0x9400081ef0f7d 0x21e406d887a8003)) (q (w 0x1c437c40259102 0x3b602682d08173 0xb1408f865108d5 0x138402b8292823f) (w 0x5c6169810880af 0x17bc50880b913e9 0x7c00c80008173 0x25c3a740198046))) (q (q (w 0x2182011cc8d1202 0x22d204bc8651236 0x133409542098006 0xb6605988e48257) (w 0x190217acc131835 0x4440c842f796ae 0x11d40f9430789ea 0xf1c2fa89be86cf)) (q (w 0xea61ea8332873f 0xeae0a68ccb0209 0xbd2063cced018d 0x17c60d42f5898a) (w 0x26dc43f405b80b6 0x81433d82a905f2 0x31d21d7c2f110ce 0xebc47788ed001a))))) (q (q (q (q (w 0x3634a84e10a42 0x3445c88a50f5d 0x239428c80b2801b 0x7ac464400d801a) (w 0xe643d7400d801a 0x21fc00688ef0cf6 0x13841e4400d85f2 0x2efa006c00d11d6)) (q (w 0xebe1488b7f0dbe 0x2c221e0c4710c71 0x14544fa822100de 0xc8c18d855501be) (w 0x322c0f08c95027a 0x52037c2a91936 0x209c1c943238d1e 0xf0a1e3c8ed0526))) (q (q (w 0x185c6218335089e 0x23221e1c2cf0d4e 0xfdc21380490a76 0x12446443c98526) (w 0xa41e48c890a9a 0x154c3fb43d58526 0xf1c1e48c8907aa 0x23b4149802910fe)) (q (w 0xa421287f6878f 0x12ca1e4c8ed0526 0x1241e443d58052 0x23b414983d51192) (w 0x18ac1fb43c990fe 0x1a3c1e1833515ce 0x21ea1eac3230052 0xc5429d83dd8692)))) (q (q (q (w 0xc8c01484a50fd6 0xf721f3c1d507aa 0xc541f38ae70a9a 0xc8c01484a50fd6) (w 0x1c1a191c1d507aa 0x2cca1eac1e101d2 0x156c65143dd85aa 0x16d21f3c3e50e82)) (q (w 0x136418a88f90762 0x25bc0ec84e7142e 0x2ab440143eb918a 0x2502209c3150676) (w 0x32cc1f5834b13fa 0x5ac20981c103a2 0x324c22a85b487d7 0x139c383831503b2))) (q (q (w 0x3a447c86110cfa 0x27a2209c4d107aa 0x14dc00c4419840a 0x18c2b844258a8e) (w 0x217c1a4442790f6 0x108c00044339002 0x247461e437f86fe 0xb841ef8621021e)) (q (w 0x15d410287410832 0x5160a280188847 0x6221ac5131751 0x10d42a0849f0a6a) (w 0x10e65448018886b 0x150429a857b0031 0x1acc43d4435886a 0x10fe00688d6887b)))))) (q (q (q (q (q (w 0x11ae431801110c9 0x19a40458bf909e5 0x22e34786d10da6 0x62238c3010fd1) (w 0x120e29f84758aa6 0x1092244c15d03f9 0xe4c00d44938052 0x125e0528018892b)) (q (w 0x1fe224dc0c300a9 0x120a255c8010646 0x1243f488710052 0x48c11e80188967) (w 0xf7211ec50d0772 0x821eec6bd169e 0x954673877d0f62 0x862d485e51662))) (q (q (w 0x6b430483a70031 0x1fcc2ad8a6484ab 0xe9e36d814713ae 0x155c0b9834b0975) (w 0x198461d83310fe6 0x27740ec87c31462 0x75418a83a710c6 0xcc646480170db6)) (q (w 0x17141d8866f081d 0x30821d3c2f30b8e 0x15fc00c440f8336 0x131e16184d4897f) (w 0x62264c5830031 0xa436d83c307ee 0x133e103841487ef 0x43c1ef8c670da1)))) (q (q (q (w 0x32cc65787410696 0x9c43b44db8d1e 0x28f45298bac89bb 0xde6091837889c7) (w 0x4f6154813d0aa9 0x10ea274c4eb0445 0x13ae00b8341163e 0x1b5c055862b00c1)) (q (w 0x18634786690ce2 0x18408d84510221 0x4a40d280618322 0x2b5459b88711002) (w 0x73400c40ab8d7a 0x154c09081a50742 0x1fd434886a70db6 0x2ae055886503fa))) (q (q (w 0xdf41e4819b071d 0x7ac1a580ab063e 0xe3c18a87fc8237 0x59436d82cf09d6) (w 0x10dc055801b0336 0x46e1a5811b03d6 0x7ac1cb83dd10b5 0x2ccc56e8bee839b)) (q (w 0x7ac08d8397169e 0x119c00c411b8d7a 0xf760b5885a8743 0x32bc02681d305a1) (w 0x46c026cd090ee6 0x38c28a42d189c2 0x1f8c4fa8713086f 0xaa468482d5000a))))) (q (q (q (q (w 0xa41e184be88a3 0xf0e34786db163e 0x5c16884bf8036 0x2f45f642d18696) (w 0x93c2dc8722817b 0x1e645d085a9043a 0xdbc05e44eb840a 0x2f61a8834d0e96)) (q (w 0x23640cd839b0fe9 0x2f4128824f071e 0x81410f802b009a 0x7f446d85e70ee6) (w 0xb4408d86bd03d6 0xcdc56b8888809b 0x2ab425586bd169e 0xd2c35e8b4f002e))) (q (q (w 0x2a205ec1eb072e 0x2b5c0708889053e 0x2d3c00b80bd062a 0xd2c0f583970d7a) (w 0xbf458e84368153 0x322c0f087e313ea 0x179c16a80050152 0x2f608d8d09009a)) (q (w 0x80c385876f06b9 0x76c4b7821f01c6 0x342405e822b044e 0x1af408d82d5000a) (w 0xe5c25f804d0bce 0x1341a5801703d6 0xac406582de809b 0x239400a81d4817b)))) (q (q (q (w 0xf0c410868f0792 0x5c0f588ed11ae 0xd2c08d804d11ce 0x21c4334832e802b) (w 0x1a3c16685750da2 0x541a5804d8dca 0x38e12081fc8197 0x5454980cb10ca)) (q (w 0x46e1668cc88197 0x15d4113c4db0035 0x7f2128c6e5059a 0x18843cc88d90186) (w 0x1b941a5825118c2 0x179c00a8a930196 0xe340cd80aa802b 0x219c1e481ee8197))) (q (q (w 0x54065c37d0196 0x2b5c66442518022 0x94414fc6bd169e 0xb36659801a84a3) (w 0x5c1668cb30785 0x1ec00042d1802a 0x946168825085bf 0x2ac2168c9d710d1)) (q (w 0x74c16889f501d6 0x4408a86db03aa 0xe2418b800b062a 0xddc43840eb802a) (w 0xb4407583f085a3 0x9442c4801702ea 0x21c41b2888881d7 0x1af41b181cc85fb)))))))) (q (q (q (q (q (q (q (w 0x3ae12880eb039b 0x1062128c0710e49 0xb342c4852d0c42 0x3ae0758015059b) (w 0xd361e386db11d9 0xe5c43283770195 0xd4618b84508197 0xfc429f85b70031)) (q (w 0x7542a988d906a2 0xc5446d80170db6 0x441cb80150712 0x1fd406581fd06a3) (w 0xe5c46b838d0336 0x3ae008801501d6 0x38636d801701c1 0x38406583510fe9))) (q (q (w 0xe2418e83210036 0x3ac1248011002a 0x3860e6829e8197 0x3ae0658011072e) (w 0x73600882cd072d 0x32e07580cb002a 0x32c026849305a1 0x13606580110912)) (q (w 0x5402686e50845 0x44244404d8196 0x46a026c0cb009a 0x3ae1cb849305fa) (w 0x108c0658011009a 0x440268397002a 0x562f380cb0dca 0x13602480110155)))) (q (q (q (w 0x162409481b900c1 0x12cc1bb804c80c3 0xaac1de8bb4809b 0x78410788450c9e) (w 0x5c02684948157 0xd02065c0e1009b 0x5c0248a650ab6 0x280c1c2802081c3)) (q (w 0x168c1b5828d0156 0x3843fa814703aa 0x5400b86bd03fa 0x11ac46b8011072e) (w 0x179c00881150196 0xdf416a8cca8043 0x18ac19a40ab8d2a 0x32e34781d507ee))) (q (q (w 0x38600b80ab0036 0x23c208dc58909b5 0x51e2fe85ff042a 0x46c36d882111ed) (w 0x38424a8015028e 0x1a5466540e1802e 0x5cc2ad808c8237 0xe6c19a87f50012)) (q (w 0x5c0ea83150156 0x862046c6db0022 0x189c2dc87a706b2 0x23645d087990b52) (w 0x236c0fe8205011a 0xa34148834d01c2 0x1400a86bd06fa 0x236008802105aa))))) (q (q (q (q (w 0x16b419180a90035 0x2d3c0088397002e 0x23401081cd0d7a 0x8441080a881c3) (w 0xd2c0708147097e 0x8400a8017039a 0x179c008808d072e 0x134071846a8043)) (q (w 0x2a4c075404d8042 0x179c026408d8042 0x124c010404d811a 0x1342ba86e5044e) (w 0x301a046c5e70042 0x12dc27582f7077a 0x30c24d81b70b46 0x23446d81fd08b6))) (q (q (w 0x1af434a8297051a 0x1b9454980150516 0xe72046c04d0042 0x136c1a580cd126a) (w 0x163c00a828b0846 0x124c44482950dca 0x2a4c04683970aea 0x179c010804d002e)) (q (w 0x1f4a010c8d3002b 0x10a4010404d88de 0x2f04010c01510c6 0x1062046c0150d7a) (w 0x14b458f86210696 0x1af45e0801511a6 0x952046c08d002a 0x154c26440a98242)))) (q (q (q (w 0x267c2cb819b0fe6 0x234c36d855b0d22 0x218c0108377002a 0xcc2010c0151192) (w 0x233441088cb0bea 0x58400c40c3802a 0x16dc15b83131886 0xb3c13c833502ea)) (q (w 0xf9c45a80c307e2 0x5c35386db029e 0x5404688c70042 0x3861d784ee819b) (w 0x33600a80cd11a5 0xc5419580910099 0xb3c4658c4305ee 0x1b6c30b80c3057a))) (q (q (w 0x129c00a88c9002e 0x328c00c88b511a6 0x3342ad85830b16 0x5404688c70042) (w 0x1360f0811e8043 0x8400a824111a5 0x12a2046c01510c6 0x54659834b00d2)) (q (w 0xfc42db84a880d3 0x234c372801700d2 0x179c0468021002a 0x84177887a8043) (w 0x2f0426d4069802a 0x1af42f386e702d6 0x23600a802110f6 0x5840ec8783048d)))))) (q (q (q (q (q (w 0x63c32a8661027a 0x160c25d87f3186a 0x11dc0d780190c12 0x232c08780990bea) (w 0x32cc4108caf0696 0x2244466801702d6 0x54010887b0dce 0x282445a82050bce)) (q (w 0x218c04688c707ce 0x21ec37385e700d2 0x25e200ac0150042 0x14ec00c402188c2) (w 0x236579801480d3 0x204cc0af0ad9 0x6e45f040af820e 0x141407780d08187))) (q (q (w 0x200a066c2d3098a 0x38e44588d50092 0x3ae07980ff0f75 0x47e4b78233134d) (w 0x69c06184970189 0x51e3798286827b 0x180c2ff88530229 0x5060a08a56829f)) (q (w 0x20420b0c3b3005d 0x28da0bac8691442 0x25e20dbc2a70776 0x102c293846904e6) (w 0x2d41618317063a 0x1dc24889d1170e 0xa5c23783d705ca 0x161c2e64077833a)))) (q (q (q (w 0x4d425180a50216 0x2d62418017034e 0x45403b87e11216 0x3374046887309c2) (w 0x2dd209ac08d0016 0x128c052818d0f26 0x1f2409184710b0e 0xdf403b83e110e2)) (q (w 0x5942708115011a 0x2bfc239845280ef 0x19a434f834b0782 0x1aec1ce83010cbe) (w 0xcec0e086110cfa 0x216c0dd8871167a 0x2c03b8175002e 0x16441764077826a))) (q (q (w 0x102a0bac55f091a 0x2e420d3c40704a2 0xfa422981cd8e4a 0x157c0ba81a707be) (w 0x5d605881d30ab6 0x1e145bf84cf0795 0xf2c39942158f02 0x14a41c18151099e)) (q (w 0x85425e86a11326 0x165c5a68593091a 0x5460e980b102ea 0x59427081150016) (w 0x5d603b8693026a 0x188c1f186470891 0x81c110421589fe 0x133c26e421980e2))))) (q (q (q (q (w 0x8bc58882990066 0x73427e42278456 0xa620e6c3df07d2 0x133c10c824b04d2) (w 0x2ee4248875d0796 0x73419c81a7176e 0x74c10a855b0abe 0xfa42e0835a834f)) (q (w 0x1d6c1e58993044e 0x1cf439d875f0ed2 0x12340cf87390e6e 0x69c2c985970922) (w 0x138408a800b042a 0x4a4349813502ca 0x10c203bc17500ee 0x674215859b091e))) (q (q (w 0x6742cb855f0aca 0x230c05a87d1026b 0x1d2404688c50016 0x138408a807710c2) (w 0x5d617787ea80ef 0x1244858b4f0825 0x38e2c7880301c6 0x1243f4869302a1)) (q (w 0x38c27081150016 0x16d20a8c08d00ee 0x6761d881d9062a 0x136438384e710e2) (w 0x67e0be886910b6 0xc6c03881ff12f1 0x139c04186490766 0x3a40de89fb09b2)))) (q (q (q (w 0xa3a038c55f02ea 0xda418d86c304ea 0x6f44fd84e70c92 0x1c417787eb01d2) (w 0x67c27081150162 0x38c00581510326 0x21e2038c08d00ee 0x22ec4618151833a)) (q (w 0x12426c870709ce 0x1c43f8832507aa 0x2d3c1f5407180ee 0x23e400b888b1216) (w 0xbfa03bc193011a 0x269c08f80830406 0x1b040a0843082eb 0x50605885930abe))) (q (q (w 0x1f2c5e280a51355 0x24c11887d8833f 0x67c19d86f3028e 0x6942a9853f0032) (w 0xecc0a04147802e 0x4f20a0c7630922 0x69e0ad81570d96 0xca40c180b70279)) (q (w 0x259c0c780a30b02 0x5c1518123034e 0x642ad85d8816f 0x121c25184af0b26) (w 0x1f7c0d48123016e 0xd2c0a081471112 0x13840ba80dd046e 0x1dc61c80b10326))))))) (q (q (q (q (q (q (w 0xd2c4fe40b782ca 0x1b140e0833b0de6 0x17fc20f88ff1106 0x2ac03b80b70c06) (w 0x1de00b80710016 0xd4c54f80530d61 0x30e408f40539872 0x2ae68481d300a6)) (q (w 0x6405bc1590315 0xcec29f85530126 0x230c049c0170352 0x14c43c834b0246) (w 0x23446281d3117a 0x1dc659800b1a12 0x53c029407780e2 0x27ec0b084d880a7))) (q (q (w 0x47e05880e9037a 0x76c1658b090829 0x6cc18a89dd040a 0xd2c3f58c390de6) (w 0x50440087c106ae 0x14c08f83570156 0x2c42318d0903a6 0x25bc0ce84d88157)) (q (w 0x23fc44180e9155a 0x14c05587fb083e 0x23427081d301c6 0x1dc0388d090016) (w 0x13640a888ba80a7 0xf546298aad12de 0x14c3f883251186 0x62029c07100ee)))) (q (q (q (w 0x161c1e840718b02 0x49c329800080ef 0x38e1cc890a8157 0x6208fc2d911dd) (w 0x20c20a0c4a1095a 0x13f20a3c10f0252 0x5c19b41518782 0x13dc298889a82b3)) (q (w 0x714483416198d6 0x153c29e801882eb 0x64e0148b7c8307 0x241a0cecc5311a1) (w 0x11fc00041a795ca 0x1a4c07d8b8b17aa 0x88a0d4c501098a 0x16f400c41b39612))) (q (q (w 0x19c413f87cc839b 0x91a0e9c1110536 0x5c1a341ff802e 0x89e00b83348407) (w 0xe4a115c0170759 0x5c30d422f802e 0x8de00b84988467 0xc3a0dfc017037d)) (q (w 0x5c1334241802e 0x92e00b8484848f 0x11620e0c0170381 0x5c0484251802e) (w 0x95600b86c88123 0x932108c0170421 0x5c136424d802e 0x55600b815484cf))))) (q (q (q (q (w 0x25f2134c01708d9 0x5c2db426d802e 0x5e00b80ca84e7 0x6c458d81d30321) (w 0x4bc349812904b2 0x32e5ae81110a12 0x64447a8391152d 0x13dc088865f1916)) (q (w 0x13845e184c509ea 0x33020e9c1af0246 0xc54535814d152e 0x74c05382510cbe) (w 0x48c0d78ae309ee 0x226c2708bc3098a 0xc0c4ba853b0a9a 0x241c468886f110e))) (q (q (w 0x52409d81d6814f 0xa140f9839d0026 0xf64320862f046a 0x1154227865f0cd2) (w 0x184454b8c930436 0x241c181858d0382 0x280c47a8349062a 0x1ffc35e80a709a2)) (q (w 0x2422053c8871182 0x241a09dc0a715e6 0x23d41a4831503aa 0x4ec46880e90fc6) (w 0x21bc3ff80a71212 0x221c0ba888705de 0x64c59d8908814f 0x4ee48387ff063e)))) (q (q (q (w 0x5263ff80a7033a 0x5d64758543120d 0x29c3ff819d0292 0x31ac0b489068293) (w 0x4a426284e11786 0x524437855d0d26 0x29c02488d08293 0x23d2053c7ff0292)) (q (w 0xee45be41499916 0x1a6c0e84193814e 0x234407487e311ea 0x221c05387ff0326) (w 0x221c177890710de 0x66c18f80d48327 0x67648487ff01ab 0xd9a0d3c1a7014d))) (q (q (w 0x17d41cf87c3010a 0x234407486b5010b 0x1a4c2de889b034e 0x48c1dc819d10de) (w 0x6763ff80a70a1a 0x8f41ba8247073d 0x1f8c47a85891256 0x1ffc09d88d101d2)) (q (w 0x4ee34780a70a1a 0x67409d800f10dd 0x4ee47580a70326 0x237202cc0a700b2) (w 0x29c09d814709f6 0x242402c8887120e 0x164249890680b3 0x19a40a840598276)))))) (q (q (q (q (q (w 0x2a5c571889b0cbe 0x154c29f81c10c22 0x29e48386f30676 0x234402c8a0311ea) (w 0x221c46081230a0a 0x19ac0df81808277 0xbec09980890222 0x195444d8ae306c2)) (q (w 0x5342ce853d0a9e 0x6ec08184c50246 0x23d409180a68223 0x4ec08888d11406) (w 0x29e460888700b2 0x4462ce84cd04cd 0x21ba09dc3991211 0x1f7402c813b016a))) (q (q (w 0x29c460890705ce 0x332c1bb80608277 0x230402c82e70fba 0x23ac053813b06fa) (w 0x50c09588aa80c3 0x21447a40a780fe 0x3cc13687e31732 0x21bc091865301ba)) (q (w 0x16444381bb05de 0x88209dc0610a1a 0x119c47a81e10bc6 0xa0c32e866f15c6) (w 0x22ac0368157159a 0x4ec6398127029a 0x6ec09183b90ca6 0x221c177886f040a)))) (q (q (q (w 0x564030850d00b2 0x105a09dc059110e 0x534079826d041a 0x226c04280a711ea) (w 0xee42de8653174a 0x4a42868059034a 0x24241cc886f0d26 0x332a053c0610276)) (q (w 0x18409d837d001e 0x14244c7400f814e 0x3c2a5890680c3 0xd2c183400f80b2) (w 0x16ec33540598aee 0x29e0d88277150e 0x222209dc5a715bd 0x131417a8c6b02d2))) (q (q (w 0x48c17c850f0d16 0x17cc4e388888287 0x21ec2878a031102 0x50e17c88790286) (w 0xbc443889a31001 0x34406e810302d2 0x19e417a8c6b003e 0x50c287868b098a)) (q (w 0x44200fc45f0246 0x3740be87c907c2 0x2a0c65082e70092 0x1a2c1cc886110c6) (w 0xdec46a41478a1e 0x48c0a185f3028e 0xe644384147803e 0x143c0a389c71216))))) (q (q (q (q (w 0x29a0a1c2f10286 0x51e22f850f0dee 0xbd463581690569 0x48c287868b098a) (w 0x280c47241518286 0xad428789c70be6 0x51c45c81511192 0x48c08841438286)) (q (w 0x4c404541478372 0x143c0a186e10b12 0x5f40a387c88117 0x21a4650803101ba) (w 0x50c059868b10c2 0x7c04589b30a1e 0x328407487f6803f 0x22e408f88c90aa6))) (q (q (w 0x1af401484930032 0xad42878af30452 0x7e0a182f1003e 0x6404288251101) (w 0xbe428783b908be 0xbc417c885b003e 0x7c28580e28053 0x142c17888710052)) (q (w 0x143c00f8767003e 0x1b6c1d1400f801e 0xa618f81e4803f 0x29ea018c0db0291) (w 0x158c651408b8bd2 0x2304177886f1212 0x2df2071c00f11be 0x111c44380e308ee)))) (q (q (q (w 0xc4071c00f120e 0xbbc4378907088e 0x221a018c00f110e 0xa2c65d411f835e) (w 0x4c40e888f5073a 0xc5407189070606 0xd1408f88870062 0x11dc0c14031910e)) (q (w 0x241c2a8844681c7 0xc400780d50ffe 0x3dc057411f9212 0x19442618260815f) (w 0x2fc2174131840e 0xc7c0cd8b8715a6 0x230448488fb1152 0x50e018800f11be))) (q (q (w 0x241a040c0811339 0x50e0a187ff0aa2 0x237c0a3c1eb11a1 0x2ea0a1c143001e) (w 0x2a9c01440bb86e6 0x31cc06e80f7020e 0x36c47a86070fba 0x66c0f588d11276)) (q (w 0x237c48488fb1152 0xc40a183fd001e 0x3de08f886f0242 0x3ec0818a2b0299) (w 0x4841fe88d11276 0x3dc3ff81eb034a 0x47c437800f11be 0xdf466540f78286))))))))) (q (q (q (q (q (q (q (q (w 0x7c48340318062 0x237c0a380f70062 0x237c0a38175001e 0x31f4164401f801e) (w 0x36c47b4031858a 0x41e3ba81f881ef 0x107208fc6eb0e01 0x36c47c414385ae)) (q (w 0x12c0004149918a 0x1e1c678820e82a3 0xbc4651885a82b3 0x7c64b856305f2) (w 0x2a320b4c00f04b6 0x1544438417583f6 0x25c09889c482fb 0xff40be8c170116))) (q (q (w 0x158c4e683e506fa 0x7c178800f04b6 0x27344d9409782d2 0x96c0b4801f012e) (w 0x198434e4097801e 0x23e42f986110b8a 0x242c1788873114a 0x10c007825b145e)) (q (w 0x7c46a86790a32 0x306400c4097812e 0x23dc098c54d0a76 0x25c00f85190166) (w 0x2294098887082d3 0x3c12d82f102d2 0x3092098c01f012e 0x156c0fe801f085a)))) (q (q (q (w 0x26cc1f285e9012e 0x3c12d801f0262 0x7c09889b31946 0x230a04bc00f04b6) (w 0x2a04645413181ee 0x1a740b4c97b0cbe 0x47c19e80250bee 0x24ec00f82f9055a)) (q (w 0x25c4e68148823f 0xdc20bec00f04b6 0x5f41cc88c502d2 0x7c33c811f0dd6) (w 0x2f3c3ef4169812e 0x35414b810f1002 0x242c07b8cbb1032 0x19e408f81691186))) (q (q (w 0x35604b893b003e 0x374057804b0051 0x181c3ca87c918e6 0x198c3f482390336) (w 0x21ac1d283710aa2 0x2c178887310c2 0xbe449d88970cf2 0x141c00f809701aa)) (q (w 0x3292014c01f01aa 0xbc446188610d4e 0x1b840598c751176 0x24ec00f86790052) (w 0x8145224029812e 0x7f2059c01f1366 0x21ec54580b302da 0x25c17c893b0052))))) (q (q (q (q (w 0x7a014c00f003e 0x3c014843f02a6 0x26cc12f82b4812f 0x7c014843f012e) (w 0x3c12d81eb001e 0x3c02987f2801f 0x3c02988d4803f 0x200400187f48053)) (q (w 0x2ce0bd887c812f 0x238206ac42711a5 0x18c66940b38166 0x23bc02988e280c7) (w 0x43e007801511aa 0x47e432808d10e5 0x54e485808d11c1 0x5a6007805311a5))) (q (q (w 0x21f20b6c05310c5 0x23ba0bdc88b011a 0x240a0bec8d7011a 0x21c20c0c8db011a) (w 0xc5e341938876 0x69e55881b2833b 0x2b4c5db8bbd0f01 0x6ee0cd81b3970e)) (q (w 0x1a20dfc31f07ea 0xc6c16340698a9a 0x2cc46b41d18556 0x23403188ee8167) (w 0x2362031c1530166 0x2d0a0e9c8f9011a 0x14c45a41d7846e 0x7ac45a41e5801e)))) (q (q (q (w 0x61c46d41f3916e 0x7e600a8112830f 0x2cc549800301a9 0x73c30540d58526) (w 0x73e2f386250402 0x22da031c06302f5 0x2ae436142098412 0x2100c6250402)) (q (w 0x38c00a420d8142 0x161c03840e3801e 0x22dc04688c480e3 0x200c04687f48453) (w 0x8e600a88d4846b 0x161c099812d0001 0x14ec03483cd0466 0x19fc262850109be))) (q (q (w 0x23840ae80b2825b 0x14dc05340b3887e 0x8f637d843482bb 0x94643881c510b5) (w 0x23840078551012d 0x986001888884bf 0x143409183b90399 0x14d42a08144839b)) (q (w 0x51637285130362 0xd2c561899f08ad 0x15443fa831f02e6 0x5ce43e86910db6) (w 0x6ca13ac55111c1 0x2f1c46441b38332 0x9fe38c815c84f3 0xa0e3fb81c51001)))))) (q (q (q (q (q (w 0x6fe0cd82b3037d 0x1f7a08dc11b001d 0x6a401f885f08de 0x13145c580af049a) (w 0xa1e0818980850b 0x1674339818500cd 0x6417a8c1b01ae 0x4a42628c6b0b7a)) (q (w 0x2e6c42f40678d26 0x19c06e82c71342 0xa9402d81b7050e 0x13146358c1b05ea) (w 0x35c2ad86930252 0x11fc09c4185850a 0x46a09cc2d501f6 0xc43f54185830a))) (q (q (w 0x7ec10381a9036e 0x940f0821d0402 0xb5408a800b07fa 0x156c268800f09c2) (w 0x1a4c60d83df01ae 0xc12012c11b0252 0x1fac0de81d1051e 0x19c143844501ba)) (q (w 0x16c1008215178a 0xb5408a800b05ea 0x1a4c094800f09c2 0x21e408d80d70ab6) (w 0x92a012c185004a 0x69432981270256 0x1fca033c12905aa 0x1f02095c7d3064e)))) (q (q (q (w 0x2b4c2cc87810916 0xa845db812b0092 0x2c6398067070e 0x138416a81150252) (w 0x4ae34981cd088a 0x8fa0c2c00711a5 0x12e40c284d70762 0x9a4136807f1716)) (q (w 0x7341dc80f301fe 0x232a03fc0dd0d26 0x6163f98901010a 0x1e8c042860f1059) (w 0x61402482010eaa 0x45404684010ab6 0x9c422284e105aa 0x232a0c2c00f191a))) (q (q (w 0x1fcc48088d30622 0x34c115804509aa 0x10140c284b90cda 0x73409580dd00fe) (w 0x116012811b0d26 0x165c25c855b0801 0x1fac0cc80e909aa 0x4a463980670f96)) (q (w 0x9a45d78b8a80ff 0x34e06e8693039a 0x1fac1ea80851101 0x21ec0e6807f01a6) (w 0x46c349808d008a 0x6fa022c025001e 0x2d40b4407f8016 0x1fc00f82e70fa6))))) (q (q (q (q (w 0x14c0f2887b01a7 0xb5408a8025008a 0x9600784e10236 0x1384268824d0895) (w 0x16ac3fb404585aa 0x4a463980670fae 0x4ae2a988ec81d3 0x8a0c2c693039a)) (q (w 0xc7c2d88033039e 0x37413881850fee 0x111402288c901d2 0x45434983fd039a) (w 0x3c270811b05aa 0x4e2011c02510fe 0x1a4c262805b18d6 0x62404e83888067))) (q (q (w 0x75c3e6809f0136 0x1f5c27c82970ce2 0x14cc02f805d0032 0x16f4009813319f6) (w 0x4a40d2814d0d26 0x7ec30a81d68027 0xec01c82230b96 0x1f5c04488e5052e)) (q (w 0x280c32d86710cda 0x22e4349859d0222 0x4a40d2814d00da 0x53401988c90026) (w 0x21fc08d8129034a 0x112a009c0250046 0x35c0fb80d10cfe 0xb5427084d1098a)))) (q (q (q (w 0x116146823a8047 0xc7c01183491191 0x21fc08d80130fee 0x4ac00c4013804a) (w 0x4a42de844d0266 0x139c46440238d26 0x114447804b189e 0x37401187f7063e)) (q (w 0x2c012887f0026 0x138408d82d5022a 0x8e33f81528027 0x2352012c34911a9) (w 0xcc087405b89ce 0x4a40d28067029a 0xce08d801309c2 0x31ac00c802301a1))) (q (q (w 0x1a4c00784e1098a 0x8d418f80250252 0x5ec2de808d0066 0x4a4009800f09c2) (w 0x1f82011c11b0d26 0x2f8c03e855b157a 0x40c09980290032 0x16f4007808d01d6)) (q (w 0x223a012c6930252 0x12c1c5838f04d6 0xb5408a800b015e 0x16c18f80dd09c2) (w 0x9411a819b063e 0x5ec477802301ba 0x3c04684e10026 0x34c0f240138236))))))) (q (q (q (q (q (q (w 0x46c16a8115021e 0x1434029887b09c2 0x8e00780130a0a 0x641d984bd0041) (w 0x14fc2a984d909aa 0xb5408a800b11da 0x23b2010c8c909c2 0xe3c14b87d7016a)) (q (w 0x3c0e78020804b 0x13840878271191a 0xce05a87d68043 0x46c16188ed05ca) (w 0x8c270894f10fe 0xa5c267404b8026 0x1d2c01387390342 0x454007800b0e9e))) (q (q (w 0x59446484e105aa 0xe2414b8032804f 0x1144768027069e 0x96270810f004a) (w 0x87c15381fb03ad 0x9240ed8291058a 0x46c010804b004a 0x253c43f850d0a0a)) (q (w 0x1fdc00984e10046 0x8c43f88c90092 0xb92009c0130a0a 0x1f7c46188d3098e) (w 0xd2c67040218a96 0x4a42a481ab0fbe 0x99c010854b04ee 0x255c033812f0972)))) (q (q (q (w 0x4a43498cf50aee 0x8600985090236 0x403085390e39 0x4c01080f301fe) (w 0x33d421988d28043 0x8e00980210236 0x6c40a682470195 0xcbc2848123025e)) (q (w 0x11f453140258aee 0x82c53f81911686 0x2942124027825e 0xdc013814102fe) (w 0x19c40128405021a 0x33d4097832f04b2 0x1424011811b0d26 0x6c409182770042))) (q (q (w 0x2a1a010c0130aee 0x121c2e485cb0c66 0x102c01c803b140a 0x14cc03680010812) (w 0x95443c83df029a 0x48c28485390aee 0x196c13b858f131a 0x21ec25c874d0cda)) (q (w 0x332c67a812f065e 0x4c28486950aee 0x2ad2011c00f0042 0xf40a08a55014a) (w 0x22240008671004e 0x4bc1978259080a 0x46c3498cf5004a 0x9dc09181b10aee))))) (q (q (q (q (w 0x4c28480210046 0x3da009c00f0bce 0x37400c8c950a9a 0x14344af81270b02) (w 0xaa41dc8013035e 0x8e41288f68043 0x8c012c54d0259 0x8606d8021015e)) (q (w 0x257c0c7815f0001 0x1954330858112d6 0x17d41a581cd0032 0x2340118cb3010a) (w 0x6bc091850d001e 0x167a013c3b90026 0x17d410880190b02 0x1434007808d010a))) (q (q (w 0x1bcc0d783b90246 0xee424140338026 0x135468483be806f 0x81441288cb093a) (w 0xcc01b80398016 0xe54108403389c2 0x257c000815f031e 0x1954330858112d6)) (q (w 0x2142fa81cd0032 0x48c286800f011a 0xee1dc8013035e 0x860108033004d) (w 0x1fa41ea806910c5 0x21a443883b9006e 0x3a010c03b0042 0xbbc01040278bce)))) (q (q (q (w 0x3202010c013004e 0x113c057859303d2 0x23b400c8a6b08ba 0x15dc2c3858100ee) (w 0x1a0c1a583070ab6 0x48c01080231966 0x552019c013035e 0xc1c32f82030c32)) (q (w 0xbec2c38c6b0cd6 0xde29d854d00d2 0x8426280330cfe 0xce00981af0246) (w 0x5a447680591965 0x4c0d781230042 0x76c0fa81a68077 0x277406e80df01ca))) (q (q (w 0xbac1ce8315134e 0x79401c801f0382 0x841be84e10016 0x130400986f30552) (w 0x3c659834b040a 0x7045038aac8073 0xe447288c90506 0xd5c18380930ab6)) (q (w 0x8465988250696 0x7140d781231872 0x4c019803b0de6 0x840b488ec8073) (w 0x41a01dc5050a12 0x19643a780ed07d2 0x277406f80e503b6 0xe7400f8315134e)))))) (q (q (q (q (q (w 0xd2c1ab81c10126 0x32cc41288cd1196 0x2c0f28053195e 0x3c61c802109c2) (w 0x4c37981af0246 0xe7434d8282803f 0x23941a581c10126 0x253c4648a031966)) (q (w 0x141401d86f3003e 0x48c0d780390a12 0xca00fc01309c2 0x7c03180290a0a) (w 0x84009837d09c2 0x3a00fc00f011a 0xda014c02102da 0x4c0d781230042))) (q (q (w 0x219c014867f098a 0x7c1be825110e2 0xa443340218026 0x7c01085090a0a) (w 0x3c2f3801305de 0x8c41281ca8027 0x59a00fc013001e 0x77c4ee896f0062)) (q (w 0x2dbc2b183b5185e 0x3c00981870016 0x3362010cc390552 0x70437981af062a) (w 0x1d4c0d981a68047 0x32bc65980ed06ae 0x277406f80e503b6 0x36c45b8023134e)))) (q (q (q (w 0x15443fa806f0396 0x238461c81870016 0x3c268837d0042 0x38c48540238026) (w 0x3c00980970046 0x64c5a783e68053 0x242c00988e1001e 0x238401482dd0262)) (q (w 0x46c011837d030e 0xa6009800f0326 0x8c0148003032d 0xdf400780130326) (w 0x8f421f40238236 0x8e009811b0046 0x3c00a83990225 0x2ab43fa40298026))) (q (q (w 0xd2c1ce83150676 0x6bc37981c11966 0x231c0fe802906be 0x3c235801f0026) (w 0x8200fc0230026 0x44c00f80110732 0x10fc235801503fa 0x7e00780130046)) (q (w 0x352010c0130165 0x163c23581fd0732 0x8c00a801f04ae 0x231a00fc013001e) (w 0x21f2011c01304ea 0x1fd403f802985de 0x7c06d88b70046 0x4c21f88c711b6))))) (q (q (q (q (w 0xc6009825e8047 0x3743ea81211959 0x1fc48085ab116e 0xa400988db003e) (w 0x3c01181cb0062 0x10fc46388e1003e 0x9740b940238026 0x238400f802311c6)) (q (w 0x8e009843f118e 0x8c010c58f0041 0x10fc00581348047 0x5e41f640298026) (w 0x32431d82370316 0x4c2a980870a7e 0x532018c1a50242 0x62c0ab8177024a))) (q (q (w 0x294251810b046e 0x148c29f85530c76 0x694014816f0062 0x7e446d86950242) (w 0x10f4007801309a2 0xaec007801f05de 0x4c470802309a2 0x124177835e8053)) (q (w 0x1344470801f0052 0x8601080130046 0x42c11b80b703fd 0x60c011c0a50946) (w 0x1f7c014c6cb0176 0x274409080fb034a 0x10fc00f890b0ac6 0xc2d681310026)))) (q (q (q (w 0x2a2019c00f0042 0xcc30f82d10a9e 0xc00f82d501b6 0x10fc00780970042) (w 0x1dd401640338026 0xc7418b826f0e9e 0xf5c17289f5044a 0x23fc008829708de)) (q (w 0xb60f0800f0042 0x4c09080fb0051 0xb4405440298372 0xb43ef854f0052) (w 0xb5421f803311ee 0x25c0108003003e 0x25c2a2800f0026 0x7a014c00f0026))) (q (q (w 0xa4016c003198a 0x82014c00f0042 0x229a019c00f04c2 0x83c210864f0556) (w 0x4c414681e1009a 0x103c18f819b139e 0xa400180110016 0x8201bc00f0042)) (q (w 0x10fc01b800f005a 0xf14047402d8026 0x37c155870f041e 0xf4c4bc877501ca) (w 0x2fc14684310f0a 0x23fc4e78b870566 0x2c207831f0336 0x10fc01480030022)))))))) (q (q (q (q (q (q (w 0xb400780210026 0xb600f82ef0066 0x3740e180870685 0x230c2d589010fbe) (w 0x8400188890262 0x3c17785130052 0x62019c02d003e 0xf9420440378a82)) (q (w 0x311c06c84df0762 0x294057836d00da 0x13940da857b0482 0xcc0b28683006e) (w 0x144c29a801f0242 0xc01485ab0fbe 0xde016800f0042 0x53405c806d02b1))) (q (q (w 0x83c06e80df0556 0xdc47b80351202 0xc7c3ef81c30242 0xc00f800b0b56) (w 0xcc01685130052 0x3c00981870042 0x3c001801f198a 0x2af40b740298042)) (q (w 0x158c00f82bb0062 0x4c00a88d5087e 0x84008802911a6 0x30cc21f402d801e) (w 0xa400a88d50026 0xc600780210022 0x18b4045829d02e9 0x27440b780070046)))) (q (q (q (w 0x4842b1802d03e6 0xc415d81a5003e 0x4c00a88d5087e 0x84008802911a6) (w 0x21c0a14007801e 0x12c42d5816f0362 0x8244a582790bea 0xa4378858f0026)) (q (w 0x8e00780210022 0x3c01080110339 0x2ca40728ca6805b 0x194432684c31342) (w 0x7c16a84411236 0x84008802907fa 0x1b40394031801e 0x15a407384a90482))) (q (q (w 0xb42d5816f0062 0x8c1f286990242 0x7c009800b0b5a 0x234c466801511aa) (w 0x3c01080110052 0xa02011c0070b1e 0x16ac480816f01ba 0x4c104894b04f2)) (q (w 0x840088029003e 0x12dc0e3402d801e 0x17e40b785e1159e 0x78401683fd05ca) (w 0x163c37880231196 0x234c0098695000e 0x3c01080110052 0x7c177843c800f))))) (q (q (q (q (w 0x3c01480070026 0x8140634007804e 0x4e3f4800f86a6 0xe9467983df05f5) (w 0x1c00d80690a0a 0x865ec842e803f 0x249c0a78ad30376 0x66c00f859b091a)) (q (w 0x1414270800b0026 0x6c03484610aa2 0x89a009c0070bce 0x1f840b886b706aa) (w 0x11ec24384910cca 0x2c9c0cd859b18d6 0x4c11a81490086 0x141427080ef09a2))) (q (q (w 0x6c0348551098a 0x27aa009c007011a 0x6b400fc0a504f6 0x1f2c09184a300ee) (w 0x179c00988790ec6 0x36c0b585ad0c22 0x1a42a883a9019a 0x23419983b10036)) (q (w 0x3c4774013800e 0x1414009887f10ce 0x5ac00d808d0a86 0x4e00381ef000e) (w 0x18fa011c0070cf5 0xc540b882631446 0x90c59d800706a6 0x13140cd8b990266)))) (q (q (q (w 0x31ac23d8665110e 0x1ffc4848af710de 0xbcc30880170046 0x33406d816b01de) (w 0x13141d480690aa2 0x150c47580070a0a 0x2bdc63586930046 0xea403480130046)) (q (w 0x1c00d8505098a 0xa4427487028027 0x33c08b84810e52 0x26dc17083e9055e) (w 0x7241028cf30c4a 0x2e1a985f10016 0x159c0f78193030e 0x36c268820902d6))) (q (q (w 0x1c009801b0006 0x9c23c88e2804f 0x1c009801b0006 0xa600381ee804f) (w 0x1a2016c0230611 0x1b6c0ea82270d72 0x1c01680231212 0x150c21f402d84b6)) (q (w 0x2764443402d805a 0x6c0098027005a 0x8c2009c00702d6 0xc62013c0070656) (w 0x1e4c0ad8a710186 0xb60d6896d13d6 0x7a018c5450469 0x15ec47187e10246)))))) (w 0xc40b281b1028a 0x6424f816b05aa 0xfc0070a6a 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,139102516093015),(2,1491011),(3,53),(4,8265105201110352314420),(5,38387859362259158409158711),(6,15033172055),(7,7969961783589520023607),(8,66527433515093),(9,1876181),(10,17114497145),(11,1148557008570081332),(12,14631420108),(13,2064436),(14,74357129228999521345134630),(15,557137400505154704860930039824),(16,549917408588845248054703117973073493868573),(17,249),(18,1139528917520556180),(19,140754468774075),(20,183),(22,345768095362713167268522785035836720218232),(23,21103644581454906052675932435790618668),(31,118210990080145),(32,116561655931021),(39,4464566976134219358215),(42,9335079445721493610551),(43,9334597489634342150199),(50,1139536614974365860),(52,16980287694),(53,66527232049207),(56,14967038156),(60,653661659850430338636724617220),(64,1116972981668618360),(65,3911092592480604028934),(72,12483698833),(74,972863841242325125),(76,20937491126550655555676128851983368258),(83,9445746395516713492680),(85,534855084150400344967911473298),(86,8191151596581332107406),(88,69825498570825),(89,14362083414),(94,30239120072723),(96,515044718053547153251739172996),(100,7416370328338242347144),(102,118211795853364),(112,122105418783585388372213792),(119,14295408692),(120,1139514613868953628),(122,10000425012),(124,118208037281844),(126,117107988783156),(128,10537312308),(130,10000310324),(132,9002857882567748780084),(140,963886880704634934),(142,1139541562978214089),(143,819724409534857270),(155,12396648908482947579920),(157,124801549647927),(158,8043717261627418091656),(162,17114603733),(163,136353669906519),(167,69826169716801),(168,9798975495),(174,9445872500154570563784),(176,5030646713494869977243921566318712),(177,5704417299),(181,1581108),(189,864760405808562240),(190,1008875593884500054),(192,69277353599062),(201,117659958976566),(207,532376786331014952932709236752),(209,141304223744096),(221,1002769819127077420071471554589),(228,69826370871351),(230,135254360293577),(233,1026889992394014806),(243,1144031967391498361),(245,712789),(246,125905692565556),(248,125905155432500),(249,117661972889672),(251,122609976574048),(252,1139528367697019001),(254,16913187028),(255,12483674284),(262,80274080784516),(265,12215181446),(266,572023679639740489),(268,57179503886343),(269,123159531085980),(275,139100905914420),(276,900789202827526216),(278,11074183220),(279,140204712845364),(281,981902929958609095),(282,702630819223224348),(284,116556689252436),(290,292768063861006357),(295,6778363942),(301,14362280022),(306,60480119300118),(310,968384434159108228),(313,140754602811564),(319,626465669925717565715822411830),(345,35737148063773),(348,12013690932),(349,1139528367697264668),(351,117653515976756),(352,544994935318421577),(361,16443416628),(367,80274080735364),(369,4685909895568966557751),(370,468414497783316497),(371,53331213426705),(372,2555846082668210900976111289122848),(373,436900845800628241),(377,16443547700),(389,9002853371271070253108),(390,17614096554156082120668584883545014301),(405,139100906020916),(406,139100905775156),(409,118211795779636),(415,9335083923479846879284),(428,2109613261022515100666508888817668),(431,1139528367697559616),(442,1108007568621101203),(444,972895726945312901),(447,1031448024156020882),(448,76473708635022401366319169),(451,702640713217089569),(463,1031443075682607240),(464,9003042556544374390985),(467,71335183677941002307018804),(469,614083548564177273733046665349),(471,14905446628855638269990),(476,14430101705),(491,53330676531217),(493,1026932878649892996),(494,100059853537332),(503,12027664488512367419398),(504,140204712501300),(505,118207835955252),(508,7748326147773932134452),(509,968391031362986036),(520,572010483352526865),(525,1139547060267827320),(530,16980385998),(535,21103644608691097889752363336064270365),(540,77379554472072916932067488),(541,1139528365683712054),(545,55531042054180),(568,1139523967636652060),(570,139102852333725),(589,9335065928866707611703),(594,1139523968308584512),(613,140752589545673),(625,16624648652236997357780996),(634,999917878962077846),(718,609131789255712102804559675540),(770,3837377684225969987616),(852,66525151551510),(881,544975691448770577),(897,1769950938648330244),(901,1823994134176776196),(907,3350793),(908,1157564204669730870),(919,1153060608666992819),(920,3350807),(945,468427692459982865),(946,17248821312),(953,66524144861192),(958,3318087),(968,3318097),(993,125907840344228),(1005,1008928926306238620),(1113,9371972920119111884869),(1171,69823350824992),(1199,999917878962102407),(1211,1143996227424780340),(1225,69825498669118),(1239,136903425425460),(1243,571992890495352870),(1254,572010484829003831),(1264,55531042127945),(1269,628940642424331266672850813070),(1271,486445941139349572),(1280,1139536614907257008),(1282,8412616123095850721344),(1285,806214156650209318),(1296,8412616117598292582454),(1321,1918587497101152796676),(1330,53332622712861),(1336,936844940499099784),(1354,7969930299079226622021),(1360,14905446628855638130717),(1372,67627347935270),(1385,69825498669088),(1392,57181383213111),(1393,1117015317564457080),(1403,1117010915222388856),(1407,77379960255384546129690686),(1409,4021795574921199894572),(1415,279253416822579237),(1428,57181181501447),(1448,103908211408928),(1457,468429892288651341),(1467,932341890627543180),(1475,53331481927712),(1482,6107603012),(1483,1139547058992291960),(1488,6778642487),(1491,604183655912936430039030988932),(1499,122408425186410819356295234),(1505,119311306784854),(1506,1004420928095387712),(1519,57178296025124),(1529,571992890495352854),(1533,4219246330294658346999938901147780),(1542,67103352950438944727810182),(1589,9076770979996205965462),(1642,572008833883758630),(1657,572014331978850359),(1660,57179302772791),(1662,1139536613296603300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xe9a018c007057d 0x179c5ef4033800e 0x233400588b4806b 0x282c084403791aa) (w 0xee003801a8073 0x73201ec50d001d 0x10e03287c30cc2 0xd414b803f0fc1)) (q (w 0xf402181d9045a 0x3e4055403d800e 0x48c2868101034a 0x19841d04045800e) (w 0x13341fc837502be 0x10c0f8822d04da 0x1fa4532855b09ea 0xf409183b9008a))) (q (q (w 0xf600382f30a1a 0x1dfa01bc013006d 0x2ca41f781170e62 0xb8431185cf0562) (w 0x7240058cf3136e 0x1260a78353040a 0x12e0cd81bb1541 0x62026c5e70091)) (q (w 0x172c2a9804116ee 0xc2c08480910cde 0x404196853f0372 0x1c308801305e6) (w 0xffc09d85ca8083 0x11941748b950762 0x200c0cd8a650b36 0x240c30882f30082)))) (q (q (q (w 0x8a437187e10be2 0x2f40b14041800e 0x8841d780750e16 0x1040ec80350432) (w 0x8a42f88903040a 0x1f2201bc037009a 0x18d40a582e7027a 0x1cbc019859d0c6e)) (q (w 0x69408486650ce2 0xbcc080832d0a7e 0x218400988630c22 0x82019c0070246) (w 0x6ec5c38ad3124e 0x2b406040218336 0x1ec2a984a30b0e 0x43e484710142))) (q (q (w 0x7640f681f105ca 0x843f480f90066 0x47c43082150246 0xf42f3803710d6) (w 0x9b2019c007000a 0x2bdc0b084f907e6 0x33f4330866d079e 0x1c28680650f86)) (q (w 0xf620887dc806f 0x8cc266852f07f1 0x12d41cf841d04da 0x1c2fa850d010e) (w 0x7c41168af7007a 0xde0038909006e 0xbcc080832d0071 0x12c3ff4039800e))))) (q (q (q (q (w 0x81447d8039007b 0x2b8c01640399182 0x404080a10aa6 0xe40f88af701f2) (w 0xd4c1eb87dd000a 0x1c1be886f1212 0x242401b88c1007a 0xec01988fb10de)) (q (w 0x5c00d402d800a 0xd2016c007005a 0x4f4185828b03b2 0x404064853f03fe) (w 0x12d4538886505e6 0xce00381ad010e 0x7c4145844517f5 0xe9c1c68bb703da))) (q (q (w 0xaec004819b1542 0xec30882270066 0x17d404384b514e2 0x10443ea81ad06a6) (w 0x236c00a88e310ca 0x237c00988c70b1e 0x26003802d000a 0x238c004800b116d)) (q (w 0x237c43288db002a 0x5ea004c013005a 0xfca016c00702d6 0x2f144af800102be) (w 0x884036839f0032 0xee402181d903e2 0x5ac28685e7040a 0x67a00cc03b000e)))) (q (q (q (w 0xd2c1d881a50ec6 0xb6c2e584a50aa6 0x424153866f040a 0x404078861105e6) (w 0xce003816b0fd6 0x884041807509c5 0x76400382050432 0x21e4009887b0066)) (q (w 0x1c1ee816b1106 0x2ae435f82da8067 0x54404140378c96 0x1c06e810501ea) (w 0xec400e84d28073 0x19bc2e584550fb6 0x4c17981090cca 0x52c606401d800e))) (q (q (w 0x1f2c0d68a7100f6 0x5ac43c84870922 0x84a01ec0070246 0x28c538828900f6) (w 0x188424387cb0122 0x164c175834b032a 0xdc66a85970d86 0x1c2f8816b040a)) (q (w 0x2bfc25785568083 0x6440c6834b0a5e 0x6643e580910146 0x1adc01e859b032a) (w 0xcac020855b0436 0x81401b801d044e 0x48c0b286110b1e 0x220c2f880b10072)))))) (q (q (q (q (q (w 0x4c0b5887b10f2 0x100c2c9401d800e 0x99417086a90d82 0x2f43818729022e) (w 0x864110808300ea 0x76405885f1040a 0x17c40588033003a 0x5ac43d88791106)) (q (w 0xb41ee80190076 0x6600380050026 0x64003816b10f9 0x5ac44340198012) (w 0x2600380090032 0x6627089cd0325 0x138400c81f90035 0x6600380090026))) (q (q (w 0x640048013028d 0x5ac0f5887a8033 0x6400480070026 0x1c00989ae8013) (w 0x2601180088033 0x15c24d8509001d 0x188400d811d116a 0x2446482390392)) (q (w 0x1c009816b10f6 0x66009801911a2 0x3d200dc0070211 0x1c07e401d800e) (w 0xce0038104805b 0xb4a01bc0070571 0x1c4d74039800e 0x1060038332807b)))) (q (q (q (w 0xfc2021c00701f1 0x1c117404b800e 0x14e00383fa809b 0x25da02bc00714a5) (w 0x1c19f4059800e 0x176003810080b7 0x5aa02fc00701dd 0x1c00b4061800e)) (q (w 0x18e00383dc802f 0x23aa003c0070199 0x16c0ff400f801e 0xde13e8037003a) (w 0x280408e837f004e 0x143400786f100b7 0x2c45c40658046 0x572005c8e711d6))) (q (q (w 0x19400586f10a12 0x640f580b30046 0xdfa005c03b0012 0x29c500811d006e) (w 0x142401380378a6e 0x2cc005887f0eca 0x7ac01d800900c2 0x142401b400b8032)) (q (w 0x7ac059801711de 0xec00481a3004e 0xb7a005c00b0032 0x5e02e814d012a) (w 0x6a00cc1230086 0x1c6402d401b96a2 0xec004800b10ce 0x9c284827e804f))))) (q (q (q (q (w 0xec005800910ce 0x464011886e8013 0x2600580130012 0x23aa005c23911a1) (w 0x54471401382fa 0xa4004402791be 0xde030887a8013 0x14c280895f0001)) (q (w 0x19941c3801a8003 0xf6c635804706f2 0x48c2a8802500d2 0x17c02080070a0a) (w 0x241a984c50072 0x1184010401b8076 0x9403487e910c2 0x17c43580050aa2))) (q (q (w 0x12200dc01b0076 0x218c46580218bda 0x33e200dc01b0012 0x2b8c27a83df0bc6) (w 0xd4c5e180070246 0x6c43788d111ea 0x8446c401b8012 0x2194004825b0043)) (q (w 0xf7c035401b8036 0x14140918bc509ea 0x21ec443887d000e 0x2400d888100c6) (w 0xb403880008037 0x33ca000c0250a9a 0x7dc27a83df0bda 0x239400385050246)))) (q (q (q (w 0x23ac46b887f0012 0xa400d88671192 0x10c02e80aa8037 0x27aa012c50d0246) (w 0x128c2c380a514e2 0xb4238803a805b 0x1d8c3e480170296 0x6940128a2110c2)) (q (w 0x48c35e87e90086 0xc3421740418012 0x249c2cd856516c6 0x66c56982b314ca) (w 0x1402488690082 0x179c004801b029e 0x3e286800e8083 0x2fcc16d804f00ad))) (q (q (w 0x1364221865103c6 0x23941a983b709a6 0x2c3c12240478012 0x134c26c84430ca2) (w 0x3c45c83b7008e 0x104472886706a6 0x832007c0090036 0x12d406283ab003a)) (q (w 0x1f740d68087007e 0xd4c1c684110516 0x23ac091850d10de 0x66c01287fe8083) (w 0x964758041032a 0x2040168b970075 0x2c0a020c1230086 0x110c4f781dd170e))))))) (q (q (q (q (q (w 0x264c2cb8565076e 0x23d44378353000a 0x1043ff40478012 0x1f7402381950336) (w 0x17bc35e886f0822 0x94460800911ea 0x3e00788eb0036 0x52c01d802d0949)) (q (w 0x28143b187cb002e 0x48c022804310f2 0x220435e85ed034a 0x3c00d888710fe) (w 0x9b454a40178012 0x37400e803309b2 0x121c3e5803f010e 0x14342cb85930332))) (q (q (w 0x13d41ef8ae0803b 0x2204286801d0ab6 0xd6200ec0090246 0xbc5b1840d042e) (w 0x2c412981e30b5e 0x2814160844313c2 0x1fac2f6801d10f2 0x216c4408005002e)) (q (w 0x3c443887f1106 0x1601480090036 0x237c43e80090041 0x1840028031000a) (w 0xb8c1af40058046 0x3e002856309c2 0xc44383810009 0x10ea00bc0050076)))) (q (q (q (w 0x13840fe8029001e 0x140f5801711a2 0x12007c0610046 0x10e2002c00f001a) (w 0x6c42a386f10a6e 0x2cc002800d8a12 0x3e002858f0076 0x1540f984cb0849)) (q (w 0xec378800309c2 0x64a00bc009000a 0x3c27080170052 0x138420d8004802f) (w 0x8c00b800f0076 0x12c1398068800b 0x11411a400f8db6 0x6e030888a802f))) (q (q (w 0x2424001800111c5 0x235401d80050046 0xea000c005118a 0x60008003801e) (w 0x2e002803d0015 0xde43f040018002 0x13142828ba705ce 0x24002803907fa)) (q (w 0x3e00288ef03ce 0x16400780231211 0x4002801b000a 0x7a001c00b0006) (w 0x8c00389090dc6 0x1e002887311c6 0x1c27080550075 0xc00088d510e6))))) (q (q (q (q (w 0x2a000c009000a 0xa40018001028a 0x514002801a8003 0x60018001006e) (w 0x1df438b807901c1 0xac02883ef0efe 0x93c3b98ae11742 0x74c0c08205006a)) (q (w 0x2001c009000a 0x4400b400789a2 0x400288f90bda 0xa5c001400b8012) (w 0x2a843028791026e 0xff42f680110336 0x47c481800b0002 0x1447c85ed0022))) (q (q (w 0xe01480090002 0x11d2005c1b90031 0x52c09f853f005a 0x1d8c3f081b90076) (w 0x231447c85ed1166 0x4002888b0006 0x1d8c3f0800b0012 0xc46288b30bda)) (q (w 0x2400288f91116 0x2e1c04c400b8002 0x2c11a8a650336 0x2e5446288b11206) (w 0x4444580031166 0x400288f90bda 0x9c00980290012 0x242447c85ed0022)))) (q (q (w 0x2400280070002 0x14006890a8007 0x23e42f68011004e 0x1c00080051212) (w 0x241a001c0030012 0x1c0018015009a 0x1c001801511be 0x184011800103d6)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h20 h28 h44 h51 h58 h59 h62 h64 h76 h79 h92 h110 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3959 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u51 (R u20 Z943 20) 51),Z1822,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z178 76),Z4071,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1168 85),(R u101 Z1999 101),(R u121 Z2979 121)⟩,⟨⟨(R u76 Z497 76),(R Z4159 u62 62),(R u76 Z497 76),(R u76 Z497 76)⟩,(R u21 Z1456 21),Z2251,Z3318⟩,⟨(R u110 Z717 110),Z1609,(R u79 Z2421 79),Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R u20 Z1013 20) u28 28) u148 148),(R u37 Z1873 37),Z2806⟩,⟨⟨(R u79 Z331 79),Z4091,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1224 120),Z2046,(R u57 Z3117 57)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1514,(R u76 Z2269 76),Z3412⟩,⟨(R (R Z799 u12 12) u15 15),(R u37 (R u1 Z1666 1) 37),(R u110 Z2475 110),Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4035,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u101 Z1901 101),(R u120 Z2909 120)⟩,⟨⟨Z402,Z4111,Z402,Z402⟩,Z1288,(R u57 Z2076 57),Z3231⟩,⟨(R u92 (R u76 Z603 76) 92),Z1545,(R u110 Z2366 110),Z3489⟩,⟨(R u76 Z820 76),Z1734,Z2586,Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4053,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),Z1958,(R u121 Z2936 121)⟩,⟨⟨Z466,(R Z4131 u62 62),Z466,Z466⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2170,(R u120 Z3295 120)⟩,⟨(R u79 Z660 79),Z1583,Z2387,Z3560⟩,⟨(R u20 Z898 20),Z1770,(R u51 Z2650 51),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3985,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u51 Z954 51),(R (R Z1842 u44 44) u164 164),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z190 u84 84),(R Z4077 u62 62),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1180,Z2016,(R u121 Z3026 121)⟩,⟨⟨(R u76 Z501 76),Z4166,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1470 u157 157),(R u76 Z2256 76),Z3323⟩,⟨(R u79 Z766 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2427 79),Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4001,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1045 21),(R u37 Z1878 37),(R u120 Z2840 120)⟩,⟨⟨(R u79 Z346 79),Z4097,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1239 57),Z2050,(R u121 Z3137 121)⟩,⟨(R u76 Z548 76),Z1529,(R (R Z2299 u46 46) u173 173),Z3424⟩,⟨(R u79 Z806 79),(R u101 (R u65 Z1692 65) 101),(R u57 (R u51 Z2490 51) 57),Z3821⟩⟩,⟨⟨⟨Z87,Z4039,Z87,Z87⟩,Z1076,(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨Z406,Z4115,Z406,Z406⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2100 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u76 Z610 76) 92),Z1550,(R u110 Z2370 110),Z3496⟩,⟨(R u21 (R u1 Z836 1) 21),Z1751,Z2591,Z3902⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u37 Z1969 37),(R u121 Z2940 121)⟩,⟨⟨Z478,Z4136,Z478,Z478⟩,Z1393,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3300⟩,⟨Z674,Z1588,Z2399,Z3606⟩,⟨Z908,(R u51 Z1775 51),(R u51 (R u20 Z2657 20) 51),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3989,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z985 u84 84) u115 115),Z1852,(R u120 Z2790 120)⟩,⟨⟨Z284,Z4081,Z284,Z284⟩,(R u20 Z1193 20),Z2029,(R u121 Z3038 121)⟩,⟨Z528,(R u85 Z1490 85),Z2260,Z3328⟩,⟨(R u79 Z775 79),(R u92 Z1633 92),Z2444,Z3694⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1053 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2890 120)⟩,⟨⟨(R Z375 u136 136),Z4101,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u57 Z1251 57),(R u120 Z2054 120),(R u110 Z3187 110)⟩,⟨(R u79 Z555 79),Z1536,(R u101 Z2317 101),Z3430⟩,⟨(R u79 (R u76 Z810 76) 79),Z1712,Z2551,Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z437 65),Z4121,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1330 92),Z2117,Z3260⟩,⟨(R (R Z639 u5 5) u15 15),Z1558,(R u110 Z2374 110),Z3522⟩,⟨(R u85 (R u65 Z862 65) 85),Z1755,(R u51 Z2613 51),Z3906⟩⟩,⟨⟨⟨(R u20 Z151 20),(R Z4063 u62 62),(R u20 Z151 20),(R u20 Z151 20)⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨⟨(R Z483 u12 12),Z4142,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u92 (R u76 Z1430 76) 92),Z2214,(R u120 Z3304 120)⟩,⟨(R Z692 u142 142),(R u79 Z1595 79),(R u79 Z2412 79),Z3613⟩,⟨Z929,Z1796,(R u20 Z2667 20),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3993,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z995 20),Z1867,(R u120 Z2794 120)⟩,⟨⟨Z289,Z4085,Z289,Z289⟩,(R Z1206 u56 56),Z2042,(R u92 Z3087 92)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1503,(R u76 Z2265 76),Z3372⟩,⟨Z792,(R u92 Z1650 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4014 u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R u120 Z2904 120)⟩,⟨⟨Z385,Z4105,Z385,Z385⟩,(R u121 Z1271 121),Z2064,(R u110 Z3204 110)⟩,⟨(R u92 (R u76 Z594 76) 92),Z1541,(R u110 Z2359 110),Z3470⟩,⟨(R u76 Z814 76),Z1727,(R (R Z2565 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4049,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),(R u101 Z1938 101),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1358,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3291⟩,⟨(R u79 Z647 79),Z1571,(R u110 Z2379 110),Z3547⟩,⟨Z883,Z1760,(R (R (R u51 Z2619 51) u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4067,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1156 85),(R u101 Z1995 101),(R u121 Z2975 121)⟩,⟨⟨Z491,Z4147,Z491,Z491⟩,(R u92 (R u76 Z1439 76) 92),Z2220,(R u120 Z3308 120)⟩,⟨(R u110 Z706 110),(R u79 Z1599 79),Z2416,Z3641⟩,⟨(R Z933 u84 84),(R Z1814 u115 115),(R (R Z2697 u84 84) u115 115),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3960,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z944 20),Z1825,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z180,Z4073,Z180,Z180⟩,(R u85 Z1169 85),(R u101 Z2000 101),(R u121 Z2980 121)⟩,⟨⟨(R u76 Z498 76),Z4160,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u21 Z1458 21),Z2252,Z3319⟩,⟨Z718,Z1614,(R u79 Z2424 79),Z3663⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R u20 Z1014 20) u28 28) u148 148),(R u37 Z1874 37),(R u51 Z2823 51)⟩,⟨⟨(R u79 Z334 79),Z4092,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1228 120),(R u120 Z2047 120),(R u57 Z3118 57)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1517,Z2270,Z3415⟩,⟨(R (R Z800 u12 12) u15 15),(R u37 (R u1 Z1672 1) 37),(R u110 Z2476 110),Z3817⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2910 120)⟩,⟨⟨Z403,(R Z4112 u62 62),Z403,Z403⟩,Z1305,(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u76 Z605 76) 92),Z1546,(R u110 Z2367 110),Z3491⟩,⟨(R u76 Z821 76),Z1735,Z2588,Z3898⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),(R u37 Z1959 37),(R u121 Z2937 121)⟩,⟨⟨Z469,Z4132,Z469,Z469⟩,(R u92 Z1368 92),Z2188,Z3296⟩,⟨(R Z669 u69 69),(R u79 Z1585 79),Z2388,Z3598⟩,⟨(R u20 Z899 20),(R u51 Z1771 51),(R u51 (R u20 Z2651 20) 51),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3986,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u51 Z956 51),(R (R Z1843 u44 44) u164 164),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z261,Z4078,Z261,Z261⟩,Z1182,Z2020,(R u121 Z3028 121)⟩,⟨⟨Z505,(R Z4167 u62 62),Z505,Z505⟩,(R u85 Z1475 85),Z2257,Z3325⟩,⟨(R u79 Z771 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2428 79),Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1046 21),(R u37 Z1879 37),(R u120 Z2841 120)⟩,⟨⟨(R Z349 u69 69),Z4098,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1242 57),(R u120 Z2051 120),(R u121 Z3138 121)⟩,⟨(R u79 Z550 79),Z1530,(R u110 (R u101 Z2304 101) 110),Z3425⟩,⟨(R u79 Z807 79),(R u101 (R u65 Z1698 65) 101),(R Z2537 u115 115),Z3822⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u21 Z1077 21),(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z408 1),Z4116,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2102 121),Z3257⟩,⟨(R u92 (R u76 Z611 76) 92),Z1553,(R u110 Z2371 110),Z3517⟩,⟨(R u21 (R u1 Z842 1) 21),Z1752,Z2592,Z3903⟩⟩,⟨⟨⟨Z139,Z4059,Z139,Z139⟩,(R u21 Z1131 21),(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨⟨Z479,Z4138,Z479,Z479⟩,(R u92 Z1421 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3301 120)⟩,⟨Z676,(R u79 Z1589 79),(R Z2406 u15 15),Z3608⟩,⟨Z926,(R u51 Z1782 51),Z2661,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z986 u84 84) u115 115),Z1854,(R u120 Z2791 120)⟩,⟨⟨Z286,Z4082,Z286,Z286⟩,(R u20 Z1194 20),(R Z2032 u56 56),(R u121 Z3041 121)⟩,⟨Z532,Z1496,(R u76 Z2262 76),Z3351⟩,⟨(R u79 Z776 79),(R u92 Z1637 92),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4011,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R u120 Z2896 120)⟩,⟨⟨(R Z377 u136 136),Z4102,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1256,Z2055,(R u110 Z3194 110)⟩,⟨(R u79 Z556 79),Z1537,(R u101 Z2320 101),Z3445⟩,⟨(R u79 Z811 79),Z1723,Z2560,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4045,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),(R u101 Z1935 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z441 65),(R Z4122 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1339,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3261⟩,⟨(R (R Z640 u5 5) u15 15),Z1560,(R u110 Z2375 110),Z3524⟩,⟨(R u85 (R u65 Z868 65) 85),Z1757,(R (R (R u51 Z2615 51) u59 59) u179 179),Z3907⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4064,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u21 Z1143 21),(R u101 Z1986 101),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z486 76),Z4143,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 (R u76 Z1432 76) 92),Z2217,(R u120 Z3305 120)⟩,⟨(R (R Z693 u46 46) u142 142),(R u79 Z1596 79),Z2413,Z3632⟩,⟨(R Z930 u84 84),Z1798,(R u120 Z2684 120),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3994,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z1001 20),Z1868,Z2796⟩,⟨⟨Z293,Z4086,Z293,Z293⟩,(R u120 Z1217 120),(R u120 Z2043 120),(R u92 Z3096 92)⟩,⟨(R u76 Z541 76),Z1506,Z2266,Z3378⟩,⟨Z793,(R u92 Z1651 92),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3757⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R u120 Z2906 120)⟩,⟨⟨Z389,Z4106,Z389,Z389⟩,(R u121 Z1274 121),(R u57 Z2067 57),Z3206⟩,⟨(R u92 (R u76 Z597 76) 92),Z1542,(R u110 Z2361 110),Z3471⟩,⟨(R u76 Z815 76),Z1728,Z2568,Z3870⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1104 85),(R u110 (R u101 Z1939 101) 110),(R u121 Z2933 121)⟩,⟨⟨Z455,Z4127,Z455,Z455⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u110 Z2154 110),(R u120 Z3292 120)⟩,⟨(R u79 Z648 79),(R Z1574 u15 15),Z2382,Z3548⟩,⟨(R u20 Z894 20),Z1761,(R (R (R u51 Z2620 51) u59 59) u179 179),Z3913⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4068,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R u121 Z2976 121)⟩,⟨⟨Z492,Z4156,Z492,Z492⟩,(R u92 (R Z1442 u84 84) 92),Z2221,(R u120 Z3310 120)⟩,⟨(R u110 Z707 110),Z1601,(R u79 Z2417 79),Z3644⟩,⟨Z936,(R Z1817 u115 115),Z2700,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3983,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u51 (R u20 Z945 20) 51),Z1831,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z182 76),Z4074,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1170 85),Z2009,(R u121 Z2981 121)⟩,⟨⟨(R u76 Z499 76),Z4161,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u21 Z1461 21),(R u76 Z2253 76),Z3321⟩,⟨(R u79 Z760 79),Z1620,Z2425,Z3665⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3999,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R u20 Z1015 20) u28 28) u148 148),(R u37 Z1875 37),(R u51 Z2824 51)⟩,⟨⟨(R u79 Z335 79),Z4093,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1229 u84 84),Z2048,(R Z3129 u62 62)⟩,⟨(R u76 Z546 76),(R Z1524 u62 62),Z2276,Z3417⟩,⟨(R u79 (R u76 Z804 76) 79),(R u37 (R u1 Z1677 1) 37),Z2486,Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4037,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),Z1905,(R u120 Z2911 120)⟩,⟨⟨Z404,Z4113,Z404,Z404⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2093 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u76 Z607 76) 92),Z1547,(R u110 Z2368 110),Z3493⟩,⟨(R u76 Z822 76),Z1737,Z2589,Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1110 85),(R u37 Z1960 37),(R u121 Z2938 121)⟩,⟨⟨Z476,Z4133,Z476,Z476⟩,(R u92 Z1372 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3298 120)⟩,⟨Z671,Z1586,Z2390,Z3601⟩,⟨Z901,(R u51 Z1773 51),(R u51 Z2655 51),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3987,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z983 u84 84),(R (R Z1844 u44 44) u164 164),Z2753⟩,⟨⟨(R Z270 u5 5),Z4079,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u20 Z1187 20),Z2022,(R u121 Z3029 121)⟩,⟨Z510,(R u85 Z1481 85),(R u76 Z2258 76),Z3326⟩,⟨(R u79 Z772 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2429,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1049 21),(R u37 Z1882 37),(R u120 Z2842 120)⟩,⟨⟨Z353,(R Z4099 u62 62),Z353,Z353⟩,(R u57 Z1245 57),Z2052,(R u121 Z3143 121)⟩,⟨(R u79 Z551 79),Z1532,(R u110 (R u101 Z2307 101) 110),Z3427⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 (R u65 Z1703 65) 101),Z2541,Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4041,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),(R u37 Z1912 37),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z414 1),Z4118,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u92 Z1316 92),(R u121 Z2106 121),Z3258⟩,⟨(R u76 Z613 76),Z1554,(R u110 Z2372 110),Z3519⟩,⟨(R u21 (R u1 Z847 1) 21),Z1753,Z2593,Z3904⟩⟩,⟨⟨⟨Z141,Z4060,Z141,Z141⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨⟨(R Z480 u12 12),(R Z4139 u62 62),(R Z480 u12 12),(R Z480 u12 12)⟩,(R u92 (R u76 Z1423 76) 92),Z2201,Z3302⟩,⟨Z677,(R u79 Z1591 79),(R Z2408 u15 15),Z3609⟩,⟨Z927,(R u51 Z1785 51),(R u20 Z2662 20),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z990 20),Z1865,(R u120 Z2792 120)⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,Z1196,(R Z2034 u56 56),Z3052⟩,⟨(R (R Z533 u12 12) u15 15),Z1500,Z2263,Z3352⟩,⟨Z777,(R u92 Z1639 92),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4012,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R u101 Z1890 101),(R u120 Z2902 120)⟩,⟨⟨(R Z378 u136 136),Z4103,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u121 Z1265 121),(R u120 Z2056 120),(R u110 Z3198 110)⟩,⟨(R u79 Z557 79),Z1539,(R u110 Z2356 110),Z3446⟩,⟨(R u79 Z812 79),Z1724,(R (R Z2562 u58 58) u178 178),Z3865⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4047,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1084 21),(R u110 (R u101 Z1936 101) 110),(R u121 Z2930 121)⟩,⟨⟨(R u65 Z443 65),Z4123,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3262⟩,⟨(R (R Z644 u5 5) u15 15),Z1562,(R u110 Z2376 110),Z3525⟩,⟨(R u85 (R u65 Z873 65) 85),Z1758,(R (R (R u51 Z2616 51) u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4065,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z488 76),Z4145,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 Z1433 92),Z2218,Z3306⟩,⟨(R (R Z695 u46 46) u142 142),Z1597,Z2414,Z3635⟩,⟨(R Z931 u84 84),Z1800,(R u120 Z2685 120),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3995,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R u20 Z1010 20) u28 28) u148 148),Z1869,Z2797⟩,⟨⟨(R Z298 u69 69),Z4087,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1218 120),Z2044,Z3099⟩,⟨(R u76 Z542 76),Z1511,(R u76 Z2267 76),Z3384⟩,⟨Z797,Z1656,(R u110 Z2463 110),Z3810⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4016,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1065 85),(R u101 Z1896 101),(R u120 Z2907 120)⟩,⟨⟨Z400,Z4108,Z400,Z400⟩,(R u121 Z1277 121),(R u57 Z2070 57),Z3211⟩,⟨(R u92 (R u76 Z599 76) 92),Z1543,(R u110 Z2362 110),Z3472⟩,⟨(R u76 Z816 76),Z1729,Z2570,Z3871⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1105 85),(R u110 (R u101 Z1940 101) 110),(R u121 Z2934 121)⟩,⟨⟨Z459,Z4128,Z459,Z459⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u110 Z2161 110),Z3293⟩,⟨(R u79 Z656 79),(R Z1577 u15 15),Z2383,Z3550⟩,⟨(R u20 Z896 20),Z1763,Z2647,Z3915⟩⟩,⟨⟨⟨Z174,Z4069,Z174,Z174⟩,(R u85 Z1159 85),(R u101 Z1997 101),(R u121 Z2977 121)⟩,⟨⟨Z495,Z4157,Z495,Z495⟩,(R u21 Z1449 21),Z2222,Z3313⟩,⟨Z708,Z1606,(R u79 Z2418 79),Z3649⟩,⟨(R u20 Z941 20),Z1818,(R u37 (R u21 Z2710 21) 37),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3984,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u51 (R u20 Z946 20) 51),(R (R Z1839 u44 44) u164 164),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z185 76),Z4076,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1171 85),Z2011,(R u121 Z2982 121)⟩,⟨⟨(R u76 Z500 76),(R Z4165 u62 62),(R u76 Z500 76),(R u76 Z500 76)⟩,(R u21 Z1462 21),Z2254,Z3322⟩,⟨(R u79 Z765 79),(R (R Z1627 u28 28) u160 160),(R u79 Z2426 79),Z3666⟩⟩,⟨⟨⟨Z35,Z4000,Z35,Z35⟩,(R u21 Z1044 21),(R u37 Z1876 37),(R Z2830 u56 56)⟩,⟨⟨(R u79 Z344 79),Z4094,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1235,(R u120 Z2049 120),(R u121 Z3132 121)⟩,⟨(R u76 Z547 76),Z1527,(R u37 Z2287 37),Z3418⟩,⟨(R u79 Z805 79),(R u37 (R u1 Z1678 1) 37),Z2488,Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4038,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨⟨Z405,Z4114,Z405,Z405⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2096 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u92 (R u76 Z608 76) 92),Z1548,(R u110 Z2369 110),Z3495⟩,⟨Z830,Z1750,Z2590,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,(R u37 Z1961 37),(R u121 Z2939 121)⟩,⟨⟨Z477,Z4135,Z477,Z477⟩,Z1384,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z3299 120)⟩,⟨Z672,(R u79 Z1587 79),Z2394,Z3602⟩,⟨Z903,Z1774,(R u51 (R u20 Z2656 20) 51),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3988,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z984 u84 84) u115 115),Z1848,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R Z272 u5 5),Z4080,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u20 Z1188 20),Z2026,(R u121 Z3037 121)⟩,⟨Z512,(R u85 Z1487 85),(R u76 Z2259 76),Z3327⟩,⟨(R u79 Z773 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2435,Z3690⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4007,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1050 21),(R u37 Z1885 37),(R Z2858 u115 115)⟩,⟨⟨Z370,(R Z4100 u62 62),Z370,Z370⟩,(R u57 Z1248 57),(R u120 Z2053 120),(R u121 Z3144 121)⟩,⟨Z554,Z1533,(R u110 (R u101 Z2311 101) 110),Z3428⟩,⟨(R u79 (R u76 Z809 76) 79),(R u101 (R u65 Z1704 65) 101),Z2548,Z3824⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R u110 (R u101 Z1933 101) 110),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z420 1),Z4119,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u92 Z1328 92),(R u121 Z2109 121),Z3259⟩,⟨Z618,Z1557,(R u110 Z2373 110),Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),Z1754,(R u51 Z2606 51),Z3905⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4062,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u21 Z1140 21),(R u37 Z1973 37),(R u121 Z2943 121)⟩,⟨⟨(R Z481 u12 12),Z4140,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u92 (R u76 Z1426 76) 92),Z2213,Z3303⟩,⟨Z683,Z1592,Z2409,Z3611⟩,⟨Z928,Z1787,(R u20 Z2663 20),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z992 20),Z1866,(R u120 Z2793 120)⟩,⟨⟨Z288,Z4084,Z288,Z288⟩,(R u20 Z1199 20),(R Z2035 u56 56),(R u92 Z3085 92)⟩,⟨(R (R Z534 u12 12) u15 15),Z1501,(R u76 Z2264 76),Z3359⟩,⟨Z791,(R u92 Z1643 92),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3754⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4013 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1061 85),(R u101 Z1892 101),(R u120 Z2903 120)⟩,⟨⟨Z380,Z4104,Z380,Z380⟩,(R u121 Z1268 121),(R u120 Z2057 120),(R u110 Z3200 110)⟩,⟨Z558,Z1540,(R u110 Z2358 110),Z3469⟩,⟨(R u79 Z813 79),Z1726,(R (R Z2563 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4048 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1085 21),(R u101 Z1937 101),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1353,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3263⟩,⟨(R u79 Z645 79),Z1566,(R u110 Z2377 110),Z3545⟩,⟨(R u85 (R u65 Z875 65) 85),Z1759,(R (R (R u51 Z2618 51) u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4066,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u21 Z1145 21),(R u101 Z1988 101),(R u121 Z2974 121)⟩,⟨⟨(R u76 Z489 76),(R Z4146 u62 62),(R u76 Z489 76),(R u76 Z489 76)⟩,(R u92 (R u76 Z1436 76) 92),Z2219,(R u120 Z3307 120)⟩,⟨(R u110 Z704 110),(R u79 Z1598 79),(R u79 Z2415 79),Z3639⟩,⟨(R Z932 u84 84),Z1809,(R u120 Z2690 120),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3996,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R u20 Z1011 20) u28 28) u148 148),Z1870,Z2798⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4088,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u120 Z1223 120),(R u120 Z2045 120),Z3105⟩,⟨(R u79 (R u76 Z543 76) 79),Z1512,(R u76 Z2268 76),Z3385⟩,⟨(R (R Z798 u12 12) u15 15),Z1659,(R u110 Z2472 110),Z3811⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R u120 Z2908 120)⟩,⟨⟨Z401,Z4109,Z401,Z401⟩,Z1282,(R u57 Z2074 57),Z3226⟩,⟨(R u92 (R u76 Z601 76) 92),Z1544,(R u110 Z2365 110),Z3488⟩,⟨Z817,Z1732,Z2583,Z3872⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u101 Z1941 101),(R u121 Z2935 121)⟩,⟨⟨Z465,Z4130,Z465,Z465⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2167,Z3294⟩,⟨(R u79 Z657 79),(R u79 Z1582 79),Z2385,Z3557⟩,⟨(R u20 Z897 20),Z1765,(R u51 Z2649 51),(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4070,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1167 85),(R u101 Z1998 101),(R u121 Z2978 121)⟩,⟨⟨(R u76 Z496 76),(R Z4158 u62 62),(R u76 Z496 76),(R u76 Z496 76)⟩,(R u21 Z1452 21),Z2250,Z3317⟩,⟨(R u110 Z715 110),Z1608,Z2420,Z3651⟩,⟨(R u20 Z942 20),Z1819,(R u37 (R u21 Z2716 21) 37),Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
