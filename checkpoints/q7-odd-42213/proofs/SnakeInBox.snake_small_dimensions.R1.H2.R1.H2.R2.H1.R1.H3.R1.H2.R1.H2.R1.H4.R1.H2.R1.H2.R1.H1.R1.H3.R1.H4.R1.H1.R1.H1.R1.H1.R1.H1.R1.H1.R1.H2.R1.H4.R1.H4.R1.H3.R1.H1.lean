import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157516910646) (lf 57349) (lf 57349)) (lf 16040452263) (lf 13893165199) (lf 2056403)) (node (node (lf 918828892453707908) (lf 126458870415456) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094124083) (lf 16711950549) (lf 3252619)) (node (lf 270231922305826828) (lf 17114325175) (lf 53332622835744) (lf 3178821)) (node (lf 819750800901554310) (lf 7896134315035445444742) (lf 909419) (lf 10940022812))) (node (node (node (lf 1335443) (lf 15772155968) (lf 1335443) (lf 1335443)) (lf 12953460909) (lf 14027448465) (lf 17114783927)) (node (node (lf 96766755192972) (lf 17046683755) (lf 96766755192972) (lf 96766755192972)) (lf 4094124085) (lf 14967070931) (lf 3227925)) (node (lf 14899724430) (lf 1597507) (lf 486445941139456036) (lf 3342667)) (node (lf 368675) (lf 745549) (lf 1957999) (lf 12080021539))) (node (node (node (lf 1105927) (lf 1925187) (lf 1105927) (lf 1105927)) (lf 12550824083) (lf 14698586323) (lf 16846119099)) (node (lf 46731190509587) (lf 106115557073053) (lf 1826911) (lf 3326241)) (node (lf 1859747) (lf 55531042086981) (lf 495453140528185382) (lf 3178861)) (node (lf 1417261) (lf 5436448837) (lf 16040960209) (lf 15033720928))) (node (node (node (lf 4899086345) (lf 117661971955796) (lf 4899086345) (lf 4899086345)) (lf 34088551858214) (lf 52232641470487) (lf 9445881521099734106302)) (node (lf 1270064576834265106) (lf 11732696719620923932726) (lf 140202833862863) (lf 3326251)) (node (lf 1026915284114751620) (lf 47834058006599) (lf 8121032807) (lf 10939924496)) (node (lf 15906349229) (lf 5436465223) (lf 1007699) (lf 109963242962996)))) (node (node (node (node (lf 155655) (lf 15772074038) (lf 155655) (lf 155655)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 1728691)) (node (node (lf 13892722831) (lf 139653010145376) (lf 13892722831) (lf 13892722831)) (lf 12819341499) (lf 1843401) (lf 3326211)) (node (lf 103364630364300) (lf 35738356260913) (lf 15101305041) (lf 3342661)) (node (lf 2617548809) (lf 40136939708425) (lf 1958123) (lf 10469531676))) (node (node (node (lf 1409359877) (lf 13423370312) (lf 1409359877) (lf 1409359877)) (lf 1466419) (lf 15101206729) (lf 2039929)) (node (lf 114361021636748) (lf 4362575925) (lf 9224371956933029675162) (lf 3211543)) (node (lf 53330676293649) (lf 811075) (lf 9003074085041039229092) (lf 3227987)) (node (lf 483363) (lf 12175328519692063703106) (lf 13503516619794991923246) (lf 12885426211))) (node (node (node (lf 2617434119) (lf 16644595832) (lf 2617434119) (lf 2617434119)) (lf 33538661720085) (lf 14698569875) (lf 999484)) (node (lf 46732801187861) (lf 864795044787617948) (lf 69825498701911) (lf 3260709)) (node (lf 3557072901) (lf 97926681115943859833552900) (lf 128108608413863) (lf 3342701)) (node (lf 4094009381) (lf 7315496973) (lf 17248936113) (lf 876579))) (node (node (node (lf 9887797121271134789636) (lf 14227955796) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819292327) (lf 47834259308566) (lf 9408965512754617893054)) (node (lf 102814874558611) (lf 12953575611) (lf 14967070935) (lf 3277107)) (node (lf 3154436103) (lf 56629748359175) (lf 7047258185) (lf 9664225296)) (node (lf 3288719399) (lf 7449731143) (lf 679987) (lf 125356405981236)))) (node (node (node (node (lf 548883) (lf 13087801408) (lf 548883) (lf 548883)) (lf 4362477613) (lf 53331750395977) (lf 16443547829)) (node (node (lf 13892968591) (lf 136354743648356) (lf 13892968591) (lf 13892968591)) (lf 12550824091) (lf 1794139) (lf 3227913)) (node (lf 12819062927) (lf 35738289143856) (lf 106993846205060452603936802) (lf 3260743)) (node (lf 3288637449) (lf 468418346611163144) (lf 7315693645) (lf 117658213859356))) (node (node (node (lf 2483200005) (lf 14362894422) (lf 2483200005) (lf 2483200005)) (lf 3959873587) (lf 1728595) (lf 2056315)) (node (lf 3422724115) (lf 33538661785629) (lf 123709890928797) (lf 3326231)) (node (lf 1335331) (lf 1859779) (lf 9003074085041038983332) (lf 3293535)) (node (lf 1532077) (lf 1925325) (lf 16040911023) (lf 1597603))) (node (node (node (lf 13355835527) (lf 117661166649416) (lf 13355835527) (lf 13355835527)) (lf 32988905898004) (lf 5704925252) (lf 69827243532351)) (node (lf 10182981059645553156114) (lf 69823350956091) (lf 12913153249393756520526) (lf 3260711)) (node (lf 55528894275589) (lf 125908377247941) (lf 9076843046387410583718) (lf 3260783)) (node (lf 11879686309) (lf 14027432077) (lf 15638077617) (lf 16643981347))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 1581239) (lf 15101255893) (lf 141304358772929)) (node (lf 14698373275) (lf 12953575599) (lf 17114587351) (lf 3244349)) (node (lf 6912532487) (lf 98530627489893313900199942) (lf 128108608659657) (lf 117657408552976)) (node (lf 7449468967) (lf 7449731087) (lf 2007267) (lf 136351522422836)))) (node (node (node (node (lf 1335429) (lf 123158187999296) (lf 1335429) (lf 1335429)) (lf 106114751783057) (lf 12396576851988690042896) (lf 16712130775)) (node (node (lf 26940249612297) (lf 136354877866086) (lf 26940249612297) (lf 26940249612297)) (lf 35738222026805) (lf 14967087323) (lf 3293453)) (node (lf 12751945870) (lf 12953575601) (lf 55531981545509) (lf 3195211)) (node (lf 57177155076104) (lf 14027399367) (lf 15906676909) (lf 10469859356))) (node (node (node (lf 11074117765) (lf 15302418532) (lf 11074117765) (lf 11074117765)) (lf 12550840499) (lf 6107619411) (lf 8523833435)) (node (lf 5570224147) (lf 95507501207548606221221916) (lf 1008927827197329564) (lf 3211553)) (node (lf 811043) (lf 42336097181701) (lf 56631493189671) (lf 3195235)) (node (lf 1925295) (lf 1794243) (lf 140203773452463) (lf 14228414548))) (node (node (node (lf 4899020807) (lf 13422649416) (lf 4899020807) (lf 4899020807)) (lf 1499191) (lf 14832804037) (lf 69827176415294)) (node (lf 1252030384766599174) (lf 69823216705591) (lf 140202833862875) (lf 3195179)) (node (lf 125905692565637) (lf 7822338331541218279556) (lf 66527500755045) (lf 3252619)) (node (lf 12684992677) (lf 14832738445) (lf 1153052362329948336) (lf 100067638165556))) (node (node (node (lf 112710479093893) (lf 15772336214) (lf 112710479093893) (lf 112710479093893)) (lf 2039989) (lf 1843415) (lf 3162371)) (node (lf 33537051025429) (lf 140200551866551) (lf 53332689952801) (lf 3277119)) (node (lf 88859811120685952352403462) (lf 127008023060679) (lf 15638241481) (lf 9664552976)) (node (lf 11879702695) (lf 16040730831) (lf 2023651) (lf 13087719478))))) (node (node (node (node (node (lf 155653) (lf 125356540198966) (lf 155653) (lf 155653)) (lf 12819226767) (lf 16040845519) (lf 2056371)) (node (node (lf 1215997189231337478) (lf 15033262176) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 4228341787) (lf 1843413) (lf 3260675)) (node (lf 270233571774595084) (lf 17114325167) (lf 6510215200) (lf 3195205)) (node (lf 1035927981531652258) (lf 8486430125394151096454) (lf 876643) (lf 98966515908636))) (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (lf 11879686289) (lf 14027432137) (lf 16577781975)) (node (node (lf 114358941237388) (lf 17047576702) (lf 114358941237388) (lf 114358941237388)) (lf 4094124061) (lf 14967070875) (lf 3277077)) (node (lf 35736342732817) (lf 565315) (lf 468429893160960036) (lf 3178833)) (node (lf 483373) (lf 647235) (lf 69826438291535) (lf 12080930868))) (node (node (node (lf 1543577607) (lf 1597547) (lf 1543577607) (lf 1543577607)) (lf 1482805) (lf 14295916691) (lf 8255283261)) (node (lf 46732801122323) (lf 103915996946589) (lf 53332690034775) (lf 3178789)) (node (lf 1351717) (lf 55531042021381) (lf 495452590436827174) (lf 3195245)) (node (lf 3288703013) (lf 7315529805) (lf 16040927441) (lf 15302156388))) (node (node (node (lf 9740205138888510980100) (lf 123159530176596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 34088551858198) (lf 52232641372183) (lf 9445881521099733975230)) (node (lf 10537361555) (lf 11732696719620923932718) (lf 15101321423) (lf 3178801)) (node (lf 1026919682161262724) (lf 56630151028807) (lf 7047274569) (lf 98965710602256)) (node (lf 15906218125) (lf 6376005711) (lf 1007667) (lf 116560312827956)))) (node (node (node (node (lf 286727) (lf 136351656640566) (lf 286727) (lf 286727)) (lf 1450033) (lf 1712209) (lf 9224480056518695862450)) (node (node (lf 113811198713999) (lf 126459138850916) (lf 113811198713999) (lf 113811198713999)) (lf 12685107355) (lf 2040033) (lf 3350935)) (node (lf 120956816408716) (lf 35738356260897) (lf 1153045214564942032) (lf 3162439)) (node (lf 7046750245) (lf 44535120437257) (lf 1925347) (lf 13087506460))) (node (node (node (lf 2483101701) (lf 14227767363) (lf 2483101701) (lf 2483101701)) (lf 3691421747) (lf 14027399313) (lf 16712130793)) (node (lf 1204243) (lf 35738221912093) (lf 123709890978005) (lf 3227927)) (node (lf 1297071879269613584) (lf 1614019) (lf 8707908163813707907236) (lf 3277139)) (node (lf 10994736881380318609442) (lf 1695949) (lf 13503584176538449985582) (lf 12886237248))) (node (node (node (lf 4764917767) (lf 17046683715) (lf 4764917767) (lf 4764917767)) (lf 32988906012708) (lf 8043744303020015894674) (lf 8188166204)) (node (lf 46732801122309) (lf 864795044384964764) (lf 69825498701903) (lf 3309861)) (node (lf 6778429477) (lf 125907840344261) (lf 9076870068535266394310) (lf 3162479)) (node (lf 7315234853) (lf 14027432133) (lf 17248919785) (lf 1925155))) (node (node (node (lf 86321394720901) (lf 15772319828) (lf 86321394720901) (lf 86321394720901)) (lf 1107989974220161190) (lf 51682885550102) (lf 17249067257)) (node (lf 120407060603027) (lf 140200686117051) (lf 17114587355) (lf 3309875)) (node (lf 6912598055) (lf 56630687948871) (lf 8121032777) (lf 13087408144)) (node (lf 4228259887) (lf 5302181903) (lf 67076786634802) (lf 126455917625396)))) (node (node (node (node (lf 9518817198302440767492) (lf 109964048269376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288702993) (lf 44535388905489) (lf 16443416757)) (node (node (lf 927837190414786694) (lf 139653278580836) (lf 927837190414786694) (lf 927837190414786694)) (lf 16845856923) (lf 6376087635) (lf 3293449)) (node (lf 14966546575) (lf 35738289143840) (lf 15504023779) (lf 3293511)) (node (lf 7046733833) (lf 468418346611146760) (lf 7315693613) (lf 123155772080156))) (node (node (node (lf 4630683653) (lf 15033172035) (lf 4630683653) (lf 4630683653)) (lf 3691405331) (lf 5839167571) (lf 1040507)) (node (lf 5570207763) (lf 4094074925) (lf 123709890863261) (lf 3293467)) (node (lf 303139) (lf 1613893) (lf 1892455) (lf 3318163)) (node (lf 1925293) (lf 1695939) (lf 17114718415) (lf 13422362659))) (node (node (node (lf 13356032135) (lf 123158724870216) (lf 13356032135) (lf 13356032135)) (lf 12148170917) (lf 5704925204) (lf 69826438225983)) (node (lf 10182981059645083369476) (lf 35738356211759) (lf 12913288357932669026382) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 117111747289221) (lf 9076870068535266164902) (lf 3285391)) (node (lf 12685025453) (lf 14832738501) (lf 1153052362330144976) (lf 16644333688))) (node (node (node (lf 112710479126669) (lf 125358687682646) (lf 112710479126669) (lf 112710479126669)) (lf 2039991) (lf 14430150857) (lf 17249018049)) (node (lf 981886983818403986) (lf 140200686117039) (lf 17114587343) (lf 3162431)) (node (lf 56628540203047) (lf 98531217785703672605851654) (lf 16712016103) (lf 123154966773776)) (node (lf 4228243471) (lf 4058707078566841466894) (lf 2007251) (lf 139650057355316)))) (node (node (node (node (lf 1597573) (lf 125357211287616) (lf 1597573) (lf 1597573)) (lf 12953460911) (lf 12396644407632502292496) (lf 16712130743)) (node (node (lf 1771031555610981269512) (lf 139653412798566) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 35738222026781) (lf 14832853203) (lf 3326221)) (node (lf 14899429518) (lf 12953559217) (lf 59930430971973) (lf 3244363)) (node (lf 57177826181128) (lf 1044949476249747652) (lf 15906480301) (lf 15771861020))) (node (node (node (lf 13221601413) (lf 15435874371) (lf 13221601413) (lf 13221601413)) (lf 12148170899) (lf 5839151123) (lf 8523833403)) (node (lf 14161240211) (lf 106115557187741) (lf 1008927827197264028) (lf 3244321)) (node (lf 1351843) (lf 55531042054213) (lf 495453140528414790) (lf 3228003)) (node (lf 1532067) (lf 1925339) (lf 131407143362735) (lf 14362001443))) (node (node (node (lf 1140924421) (lf 15772221512) (lf 1140924421) (lf 1140924421)) (lf 34638307680279) (lf 1098999269653364932) (lf 69826371108926)) (node (lf 1252047976952643590) (lf 69823216672815) (lf 15101321435) (lf 3244331)) (node (lf 125906229436549) (lf 8412634141899923931268) (lf 57731273498697) (lf 3187075)) (node (lf 11611185293) (lf 15906480269) (lf 1153052362061512880) (lf 105565196386356))) (node (node (node (lf 112711552835717) (lf 136353804124246) (lf 112711552835717) (lf 112711552835717)) (lf 2040001) (lf 1761481) (lf 3187075)) (node (lf 33537319477269) (lf 17114325179) (lf 6510329936) (lf 3309887)) (node (lf 127005875364007) (lf 127008023109831) (lf 1117020816129425608) (lf 15771762704)) (node (lf 12819243183) (lf 14027448463) (lf 2023635) (lf 109963377180726))))) (node (node (node (node (node (lf 286725) (lf 126456051843126) (lf 286725) (lf 286725)) (lf 16040583343) (lf 14966972559) (lf 1859795)) (node (node (lf 9731956871) (lf 15772418144) (lf 9731956871) (lf 9731956871)) (lf 8254906427) (lf 1745097) (lf 3293443)) (node (lf 121506572230797) (lf 9371810785588751548590) (lf 15101321437) (lf 3227973)) (node (lf 1035923583015338118) (lf 1646665) (lf 1007723) (lf 100066027552796))) (node (node (node (lf 873787397950718084) (lf 139650862661696) (lf 873787397950718084) (lf 873787397950718084)) (lf 12953460881) (lf 15101206733) (lf 16577781943)) (node (node (lf 936845489248256140) (lf 139654620758136) (lf 936845489248256140) (lf 936845489248256140)) (lf 35738221977645) (lf 14698569883) (lf 3293461)) (node (lf 53328528777233) (lf 581699) (lf 486445941139210276) (lf 3211601)) (node (lf 385059) (lf 745551) (lf 69826438291503) (lf 12214255651))) (node (node (node (lf 2617319431) (lf 1925315) (lf 2617319431) (lf 2617319431)) (lf 33538661834773) (lf 14698602707) (lf 999532)) (node (lf 29139004465157) (lf 864795044787683500) (lf 69825498701915) (lf 3195173)) (node (lf 3557138469) (lf 97926090784102505085681668) (lf 135805726957799) (lf 3244397)) (node (lf 4094042157) (lf 7315497029) (lf 16040927409) (lf 15435874339))) (node (node (node (lf 9887797121270329483268) (lf 125358553464916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 30239925518358) (lf 51682885648454) (lf 9445881521099197104318)) (node (lf 12550643867) (lf 11732696719620923899950) (lf 17114603743) (lf 3260721)) (node (lf 1368103) (lf 56630687899719) (lf 66527500738633) (lf 100065222246416)) (node (lf 8707709976289488437388) (lf 7449747535) (lf 811091) (lf 117659824472116)))) (node (node (node (node (lf 548871) (lf 139650191573046) (lf 548871) (lf 548871)) (lf 4362477615) (lf 53331750412361) (lf 16712114405)) (node (node (lf 11745222791) (lf 15301697636) (lf 11745222791) (lf 11745222791)) (lf 12819325107) (lf 2040009) (lf 3178761)) (node (lf 120958896808090) (lf 35738356162593) (lf 1859683) (lf 3211591)) (node (lf 3288653833) (lf 468418346611163204) (lf 2056427) (lf 109961632350236))) (node (node (node (lf 4630585349) (lf 14228676692) (lf 4630585349) (lf 4630585349)) (lf 3959857203) (lf 15101206673) (lf 17249018089)) (node (lf 1543675923) (lf 4362575917) (lf 123709890977949) (lf 3277079)) (node (lf 1297089471455658000) (lf 1630403) (lf 9003056068993060733092) (lf 3211615)) (node (lf 1433773) (lf 1679555) (lf 17114718439) (lf 548899))) (node (node (node (lf 4765048839) (lf 17047249022) (lf 4765048839) (lf 4765048839)) (lf 32988906012692) (lf 1744981) (lf 884796)) (node (lf 10182836931262867980292) (lf 1564735) (lf 69825364451415) (lf 3326245)) (node (lf 6778298373) (lf 125908377215173) (lf 9076870068535266394278) (lf 3211631)) (node (lf 7315365933) (lf 14832771277) (lf 17248886993) (lf 1335403))) (node (node (node (lf 95117487743109) (lf 136353669906516) (lf 95117487743109) (lf 95117487743109)) (lf 12953510069) (lf 14967038151) (lf 17249067233)) (node (lf 12550627475) (lf 12953575607) (lf 140202699579599) (lf 3178813)) (node (lf 3691307015) (lf 56630151012359) (lf 15638257893) (lf 109960827043856)) (node (lf 7449485359) (lf 7449862223) (lf 2023669) (lf 12080472116)))) (node (node (node (node (lf 1106053) (lf 116561118134336) (lf 1106053) (lf 1106053)) (lf 4362477585) (lf 53331750395921) (lf 17114800375)) (node (node (lf 1187857) (lf 15435915366) (lf 1187857) (lf 1187857)) (lf 9224227824150620029082) (lf 8255168603) (lf 3178765)) (node (lf 14966841499) (lf 35738289045536) (lf 1876069) (lf 3342663)) (node (lf 26390829498376) (lf 114912455614661) (lf 13429720636300764741676) (lf 125354795368476))) (node (node (node (lf 4630814725) (lf 15033983072) (lf 4630814725) (lf 4630814725)) (lf 92484965266054652776169490) (lf 6107603027) (lf 1007707)) (node (lf 1812127763) (lf 4094074909) (lf 121510330736797) (lf 3326235)) (node (lf 319523) (lf 46734412161093) (lf 61029808365639) (lf 3342687)) (node (lf 1433763) (lf 1794255) (lf 17114718383) (lf 13423108168))) (node (node (node (lf 108862792384647) (lf 125357748158536) (lf 108862792384647) (lf 108862792384647)) (lf 12685058213) (lf 46734747664404) (lf 69827176546398)) (node (lf 47832446984211) (lf 69823350956087) (lf 12913288357932668993614) (lf 3326247)) (node (lf 99517413499013) (lf 125907840311429) (lf 9076870067985174806694) (lf 3309935)) (node (lf 11879686285) (lf 15906480325) (lf 1153052362330144944) (lf 17046683683))) (node (node (node (lf 112711552868493) (lf 126458199326806) (lf 112711552868493) (lf 112711552868493)) (lf 1581237) (lf 1761493) (lf 17248821441)) (node (lf 1286173) (lf 17114341567) (lf 9371954918371161194702) (lf 3211583)) (node (lf 56628003266567) (lf 98531217821735768159698950) (lf 15638257865) (lf 125353990062096)) (node (lf 7449600047) (lf 14027448519) (lf 2007219) (lf 105565330604086)))) (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 11879702673) (lf 14027448521) (lf 17114783975)) (node (node (lf 2951695242168969052172) (lf 16643981419) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 4362575931) (lf 16846135515) (lf 3211535)) (node (lf 14899724442) (lf 17248559281) (lf 59930162274341) (lf 3260747)) (node (lf 57177826164744) (lf 647245) (lf 130307497500845) (lf 136349911810076))) (node (node (node (lf 13221798021) (lf 15436636262) (lf 13221798021) (lf 13221798021)) (lf 12550856883) (lf 102157552558725185994768402) (lf 17114816731)) (node (lf 115460667555987) (lf 103916399665309) (lf 995415378645057692) (lf 3277089)) (node (lf 1368227) (lf 46734143692805) (lf 495453140528414758) (lf 3309923)) (node (lf 1925307) (lf 1053962173398220994) (lf 16040960233) (lf 14362632278))) (node (node (node (lf 40133315338245) (lf 136352864600136) (lf 40133315338245) (lf 40133315338245)) (lf 30239992635415) (lf 1761367) (lf 572024230268092478)) (node (lf 1269787) (lf 11732417495893935570990) (lf 140202833862871) (lf 3260715)) (node (lf 810742502000967812) (lf 8412670170696942895236) (lf 7047274597) (lf 3219847)) (node (lf 15906218149) (lf 8707854109071898083468) (lf 1153051262549885104) (lf 12080144436))) (node (node (node (lf 112711552966797) (lf 139652339056726) (lf 112711552966797) (lf 112711552966797)) (lf 136352328237236) (lf 2040023) (lf 3195139)) (node (lf 33537050976269) (lf 12819292335) (lf 53332622835744) (lf 3326271)) (node (lf 127005338427527) (lf 127007486173319) (lf 1925227) (lf 136349106503696)) (node (lf 12819226791) (lf 14966972615) (lf 2023603) (lf 116560447045686))))) (node (node (node (node (node (lf 548869) (lf 12214689846) (lf 548869) (lf 548869)) (lf 16040452239) (lf 16040714383) (lf 1859763)) (node (node (lf 11745239183) (lf 136354475212896) (lf 11745239183) (lf 11745239183)) (lf 4501284810151336230938) (lf 2040021) (lf 3318163)) (node (lf 121508719730829) (lf 1581121) (lf 17248821471) (lf 3293509)) (node (lf 3288653861) (lf 44535120453701) (lf 1941739) (lf 105563585773596))) (node (node (node (lf 1089541) (lf 13422362691) (lf 1089541) (lf 1089541)) (lf 864788446912544912) (lf 14027432081) (lf 16577650871)) (node (lf 114361021636750) (lf 35738221977629) (lf 16846119067) (lf 3326229)) (node (lf 53330676293661) (lf 680003) (lf 9003074085041039229124) (lf 3293521)) (node (lf 483375) (lf 876635) (lf 13503584176538450182190) (lf 12215148598))) (node (node (node (lf 4764803079) (lf 16643981379) (lf 4764803079) (lf 4764803079)) (lf 29140480991253) (lf 14430134419) (lf 8188166204)) (node (lf 46731190509573) (lf 864795044787683484) (lf 53332690001999) (lf 3227941)) (node (lf 6778363941) (lf 97926681079912863791333380) (lf 135805324288199) (lf 3309933)) (node (lf 7315267629) (lf 5167947789) (lf 17248936145) (lf 15436374118))) (node (node (node (lf 9887797121271134814221) (lf 126458065109076) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 34088551759894) (lf 51682885648406) (lf 9445881518900173848766)) (node (lf 14698127515) (lf 11732696719070832541742) (lf 140202699612375) (lf 3309873)) (node (lf 3691372583) (lf 47833655336967) (lf 8121032805) (lf 105562780467216)) (node (lf 1433647) (lf 6375989319) (lf 811059) (lf 123157382692916)))) (node (node (node (node (lf 286739) (lf 12885450816) (lf 286739) (lf 286739)) (lf 3288719377) (lf 53331750412305) (lf 16443547861)) (node (node (lf 13892706439) (lf 15772450916) (lf 13892706439) (lf 13892706439)) (lf 12819325083) (lf 1117015867253227720) (lf 3211529)) (node (lf 120958896808076) (lf 35738221944865) (lf 6913040483) (lf 3227975)) (node (lf 7046832167) (lf 468414498119122952) (lf 1941613) (lf 116558702215196))) (node (node (node (lf 2483134469) (lf 14362001475) (lf 2483134469) (lf 2483134469)) (lf 3557187603) (lf 8265082710607389065360) (lf 2040041)) (node (lf 1812111379) (lf 4362575901) (lf 121510733455517) (lf 3293463)) (node (lf 1297089473536073756) (lf 1728707) (lf 9003074083391570215076) (lf 3277151)) (node (lf 1417379) (lf 1794253) (lf 16040911055) (lf 1335363))) (node (node (node (lf 11208351879) (lf 116561655005256) (lf 11208351879) (lf 11208351879)) (lf 29140413874196) (lf 46734814781461) (lf 2089087)) (node (lf 10182981046450943836164) (lf 35738356244535) (lf 69825364418639) (lf 3211559)) (node (lf 55528894341157) (lf 125907571875973) (lf 8781695141208057757862) (lf 3244399)) (node (lf 7315234829) (lf 15906513101) (lf 17248886961) (lf 1925283))) (node (node (node (lf 112709673787525) (lf 139652204838996) (lf 112709673787525) (lf 112709673787525)) (lf 1499317) (lf 1108007568553951430) (lf 17249067201)) (node (lf 14698111123) (lf 140200686117047) (lf 14967038159) (lf 3195197)) (node (lf 6912663591) (lf 56630687883271) (lf 136904835916005) (lf 116557896908816)) (node (lf 4228243495) (lf 6375989263) (lf 2056437) (lf 15772057652)))) (node (node (node (node (lf 1204357) (lf 117660629778496) (lf 1204357) (lf 1204357)) (lf 11215908654132681342992) (lf 53331750363153) (lf 16712130791)) (node (node (lf 44533509398541) (lf 15772467302) (lf 44533509398541) (lf 44533509398541)) (lf 1548349) (lf 549490837693284378) (lf 3244301)) (node (lf 14966841487) (lf 35738154827808) (lf 59930162520133) (lf 3162443)) (node (lf 57177826181156) (lf 13490512069) (lf 15906676941) (lf 126454307012636))) (node (node (node (lf 2508919334607006007301) (lf 15301640259) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12282405043) (lf 5704933395) (lf 1007675)) (node (lf 3422740499) (lf 4094009373) (lf 1008927827197329612) (lf 3178785)) (node (lf 417827) (lf 55530505183301) (lf 61029808365607) (lf 3162467)) (node (lf 1532079) (lf 1925327) (lf 140203773452495) (lf 14227767331))) (node (node (node (lf 1140924423) (lf 126457259802696) (lf 1140924423) (lf 1140924423)) (lf 1098981675319574692) (lf 5704810516) (lf 69827176546366)) (node (lf 47832446984199) (lf 69823350956079) (lf 12913288357382577635406) (lf 3162411)) (node (lf 125906229502117) (lf 125908377182341) (lf 1908841) (lf 3342703)) (node (lf 15906250925) (lf 13758931085) (lf 1071986469257216176) (lf 17046986878))) (node (node (node (lf 95118293049477) (lf 14362173526) (lf 95118293049477) (lf 95118293049477)) (lf 16711688373) (lf 15101255881) (lf 1157564758855778496)) (node (lf 33537319477275) (lf 12819325111) (lf 1843297) (lf 3244351)) (node (lf 56628540137479) (lf 127007486189767) (lf 16712016101) (lf 126453501706256)) (node (lf 4058562945784431820814) (lf 14966989007) (lf 2056439) (lf 12214362166)))) (node (node (node (node (lf 1597575) (lf 12885778496) (lf 1597575) (lf 1597575)) (lf 106114751766673) (lf 15101206735) (lf 17114783959)) (node (node (lf 114908697059469) (lf 16644923512) (lf 114908697059469) (lf 114908697059469)) (lf 33539064504349) (lf 14832853147) (lf 3178773)) (node (lf 122058542629006) (lf 1153027620231151792) (lf 486445941139456068) (lf 3293515)) (node (lf 385069) (lf 630851) (lf 1067481769849749676) (lf 139648446742556))) (node (node (node (lf 107763146522757) (lf 876611) (lf 107763146522757) (lf 107763146522757)) (lf 12282388627) (lf 14430150867) (lf 17114816699)) (node (lf 29139004465171) (lf 106115557138589) (lf 1008927826794610844) (lf 3293473)) (node (lf 1466531) (lf 55530236715013) (lf 468430992672604198) (lf 3342691)) (node (lf 1053944579064430754) (lf 1679437) (lf 17248936173) (lf 15033172003))) (node (node (node (lf 4899020805) (lf 139651399532616) (lf 4899020805) (lf 4899020805)) (lf 34638307581975) (lf 52232641470535) (lf 9445881521099734106334)) (node (lf 1270046982634954770) (lf 96114251527134608856891438) (lf 15101321431) (lf 3309867)) (node (lf 1026919682631049378) (lf 1630279) (lf 66527500755017) (lf 85771570872336)) (node (lf 12684992653) (lf 1695823) (lf 1007715) (lf 13087703092))) (node (node (node (lf 918828891648401540) (lf 125359358771296) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228358203) (lf 15101239497) (lf 3227907)) (node (lf 270233571774644236) (lf 140200551833775) (lf 6510329888) (lf 3350935)) (node (lf 127005875298439) (lf 127008023044231) (lf 893035) (lf 139647641436176)) (node (lf 11745419407) (lf 16040714439) (lf 2056419) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1962453c36508c9 0x10cc23348a98c66 0x7640ed81089157 0x19142f08450915b) (w 0xbac17981be915f 0x22c62f0865885d7 0x992459c3d700fd 0x11aa45ac53f0bce)) (q (w 0x17c429848b786ca 0x59c130452b8a56 0x1a0436d81ab05b6 0x24a298c0130cfe) (w 0x180432f48b9840e 0x178c13148bb8bf6 0x22fe2f48466917b 0x114a460c22b04c5))) (q (q (w 0x1d4c36848c38866 0xba417881be8da3 0x2316287853a85d3 0x231e243848d109d) (w 0x231c42e848510d9 0x12342458852918f 0x232e244885c9193 0x1f8a464c8c9110e)) (q (w 0x233e3f088cd890a 0x822468c43308c9 0x1d7438c42098b6a 0x235618181be91a7) (w 0x235e429848510c5 0x23662448483109d 0x11ec43848d791ae 0x122442848db90a6)))) (q (q (q (w 0x236e46d847911bb 0x205246fc5e50a45 0x1952470c813090a 0x239623288e38bc2) (w 0x239e40984891031 0x23a63fd84850ff9 0x362475c2d50cb1 0x1aa406d48ed8d52)) (q (w 0x23c6115824e91df 0x1c7a343c6870d5d 0x6ac1d486df0e66 0xfac1f888e48d5f) (w 0x6ac34586e087e3 0x239617a81208dc3 0x1aaa479c5e70a45 0x1a2c35846ab8eb2))) (q (q (w 0x1f4c42480248d63 0x11ec246887a9093 0x217423e885091eb 0xbe40df48f591ea) (w 0x23de31c865885f3 0x6aa47cc5e908a9 0x3ac25446df8dbe 0x139447248fb8892)) (q (w 0x23f6153824c91cb 0x217a47fc2b50c91 0x8ac126490189e2 0x241631986489207) (w 0x1f62483c2790fc5 0x1ff2484c27304f2 0xb54130490b84e6 0x243e1548904921b))))) (q (q (q (q (w 0xff4488c4a309e9 0x1b5a489c1210232 0xd3429649158eb6 0x6ac48a8694922f) (w 0x1904305469580ca 0x24662f18648922b 0x98248dc5e90499 0x1324232491d859a)) (q (w 0xea4469874c923f 0x65a491c5a91243 0x178c47549258286 0x24a61538316924f) (w 0x19fa495c1290a01 0x4c36d892d8eb2 0x24c61af838c925f 0xea4009892d0e35))) (q (q (w 0x24ce2c78646925b 0x92a49ac0350331 0x1d6438d49378456 0x24ee2ef85209273) (w 0x247a49ec33b08a1 0x4a4281493f8866 0x250e11582609283 0xc124a2c14b0a45)) (q (w 0x251e090811b051e 0x2f2344c68b0d11 0x163c322468b8476 0x11442f2851e9293) (w 0x253631989489297 0x65a4a7c23d0c15 0x2bc06f49518296 0xb544a1495388a6)))) (q (q (q (w 0x255e2f2845492ab 0x174a4acc0c908a5 0x256e31986450b1e 0x19224aec5e304c1) (w 0x15a4291495f8552 0xcec40949618296 0x166c1de49639036 0xcb42ed85d507ea)) (q (w 0x176c0eb85d292cb 0x259e180866083af 0x6fa4b4c1f90301 0xfd42ed496b8c7e) (w 0x25be2b4819892db 0x14a24b8c6330c89 0x19fc00949739292 0x18344b9467f8d02))) (q (q (w 0x25ce2f484528d03 0x115a4bac60d0a4d 0x25cc12749778676 0x25e6072811c92e7) (w 0x24524bdc33b071d 0xcec3f44915888a 0x1b843ab497d8fc2 0x200c19d87fa92ff)) (q (w 0x260e1e286449303 0x1912497c92f0355 0x105c28149858c62 0x1b6e36d81aa930f) (w 0x19124c4c5e704c1 0x19124c5c4530bc2 0x177c28f498d8bc6 0x1c6e38d83a8931f)))))) (q (q (q (q (q (w 0x264616182bd037d 0x19224c9c66b1145 0x265e22889958bc2 0x18f427580e70951) (w 0x266e47c824e9333 0x19624cec22904ad 0x19e4009499f8bc6 0xc0433446798cf6)) (q (w 0x25aa4d0c4c10cf7 0x13ac334496b8b1a 0x11424d2c63d1347 0x249429649a78666) (w 0x25a609e89689353 0x25fa4d5c43308d1 0x19640fa85a905a2 0x8ac132497f8caa))) (q (q (w 0x25be0a5896e935b 0x26be23485e904c9 0x4324d8c3570a59 0x1c405249b381c6) (w 0x26de48c824c936b 0x2924dcc63311fd 0x105c49549bb8446 0x26f607180bc9257)) (q (w 0x4324dfc2fb0cd1 0x32412649c181ce 0x12341c049c3856a 0x271e0fe8120938b) (w 0x14c09e818103fe 0xcb423e89c49393 0x9cc4e483fd00a6 0xa4c148860a938b)))) (q (q (q (w 0xa4e10a83168523 0x234e1d488d30e59 0x18fc4df49c989ae 0x272e0ff8092937f) (w 0xb2a4e6c2b50f0d 0x602163c2c70362 0x122c4444181827a 0x273e06488c28597)) (q (w 0xf3e2ed83cf0ba9 0x274623485e50a75 0x43a4e9c087014d 0x16e40df49d580e2) (w 0xaec16081be93af 0x276627286628577 0x1c0a4edc3330a5d 0x76c08747038eba))) (q (q (w 0x168c2d286ae93bb 0x27862f2853e93bf 0x15024f1c5130a99 0xd7c2aa49e58b42) (w 0x27a64f0846893cf 0x152a4f5c0e50529 0x39408649ed8b42 0x15ac2b0885693df)) (q (w 0x27ce1b2846893e3 0x197a4fac5ff0cc1 0x188c2aa49f78b5a 0x1a26344801293f3) (w 0x15424fdc61d0a99 0x27f6289856d0c46 0x15024ffc0610725 0x21c0904a0186ca))))) (q (q (q (q (w 0x281604280a69407 0x176217cc2ff05f1 0x143c29e42ff8b1e 0x282621680a8940f) (w 0xd94505c50f0a7d 0x283e4b58660941b 0x27b2508c6310c15 0x144c2a549ed86be)) (q (w 0x285631986569427 0x199c33185b512d5 0x28661578796942f 0x198a50dc2af0f19) (w 0x24e43824a1d859a 0x285a49cc3470752 0x18742d689bf11aa 0x28862ff852e943f))) (q (q (w 0x25ac0df82fb0cc5 0x19942fb86669447 0xe40ed81608ccb 0x22e620388b88ccf) (w 0x272a459c03b1165 0x4ec33349cb809e 0x60e09e81828ccf 0xe021c1c32d0705)) (q (w 0xcbc2254381865a 0xd6619583588897 0xd721adc32b06b5 0x4f40c2435d8656) (w 0x167e2c3859e830b 0x5720b0c13b02c1 0x4ec0b1415d8276 0x57e09d815e82c7)))) (q (q (q (w 0x5e22cac57f0b29 0x4dc11a4179826a 0x10f6193843c846b 0xd1a1a4c3230691) (w 0xc941b843478646 0xdd6192837486e3 0x16aa1b9c32506e5 0xc8c1a245ab8b02)) (q (w 0x169e2c085a6868b 0x14422d4c5810b51 0x4cc0a945118b06 0x245e307891682a7) (w 0x28324d8c60f1361 0x6cc4b24a0d8ab6 0xfc626783f092cb 0x14c24efc58113bd))) (q (q (w 0x1a1400945318266 0x19f633e80128d0b 0x6aa009c6830025 0x1b640d546838dae) (w 0x6ae36e81aa8daf 0x8d236cc6e90469 0x1c5c1d442358dd6 0x1ba638c83a88dbb)) (q (w 0xea2375c71d0751 0x1c841d447178e3e 0x1c66394843c8753 0x144221ec72b0879) (w 0x1cfc288471d8e76 0x1c8639c85108e3f 0x1442394c73d0a21 0x1d6c37945118e6e))))))) (q (q (q (q (q (q (w 0x1c2e3ad870a8de7 0x1a0a395c75b0e95 0x1d6c36e46838eb6 0x14463ad85108dbb) (w 0x1bba362c75d0d89 0x1d743a146ef8eba 0x19f63ae867c8e6f 0x1ba236bc75d0dad)) (q (w 0x1d7439046e98eba 0x1a463ac86908e43 0x1b1a350c7590d41 0x1d6438246c78eb2) (w 0x1c3e3ac870e8e0b 0x1c7238cc7590e31 0x1d4c364471d8eb2 0x1ce63a987508d93))) (q (q (w 0x1c42372c7530dc9 0x1d4c00947118ea6 0x6ae3a981aa8027 0x1a4a375c7530dd5) (w 0x1ccc34c46938e66 0x1a9639986a48d33 0x1afa359c7330d65 0x1ccc38346bf8e66)) (q (w 0x1c4e39987128e0f 0x1cc2393c7330e4d 0x1ccc34247318e66 0x1c5e39987168d0b) (w 0x1b3237ec6ff0df9 0x1bfc35a46cd8dfe 0x1b5637f86d48d6b 0x1a6a353c6ff0d4d)))) (q (q (q (w 0x1bfc360469b8dfe 0x1bfe42280248d83 0x921d9c3b30049 0xcac012432f865e) (w 0x1cce42180248657 0x92190c3210049 0xcc4012432d865a 0xeb61d680248663)) (q (w 0x921dcc3b90049 0x20a4012473b9072 0x1cfe41680248e7b 0x923a1c8110049) (w 0x20c4012474b909a 0x1d4e3fc80248ea3 0x923acc83d0049 0x1f7c012475b906a))) (q (q (w 0x1dae3b580248ebb 0xef2012c78b0049 0x1ec41de40238046 0x6e00d83bc8f17) (w 0x1e2a00fc01f0779 0x1f3c37f43bd8f9e 0x1cce3e687328dff 0xcc2190c7af0641)) (q (w 0x4e438f43318282 0x1ca609c87288e3f 0x1c82288c1390a21 0x4e438e47218272) (w 0x1cee3e1873a8e3b 0x1cfa39ec7b50e79 0x1eac3a1473f8f72 0x1d2e3eb874a8e87))))) (q (q (q (q (w 0x1d4a3a8c7bd0ea1 0x1f1c3ac47538f4e 0x1d6e3e0875a8eb3 0x1daa3aec7a30eb9) (w 0x1e0401247618ec2 0x14960a58524804b 0x1dae0a588f30495 0x1e2e2b5856710a9)) (q (w 0x1e9e117822d125d 0x1eae128824d0292 0x6c00f80231091 0x10942e947b1913e) (w 0xd943f547df8b2e 0xd9c33f47f98fc2 0x2046233846b0876 0x20a6449833b10bd))) (q (q (w 0x20b615482af0f05 0x20c63f085650fd1 0x20d60fd82030141 0x148441cc5df0c89) (w 0x10dc21a892c907b 0x211647c824c9087 0x21360b58171125d 0x23ce0a18165032d)) (q (w 0x86610f8219037d 0x23da10fc16f0a79 0x5bc50348f7898a 0x24b611c89ea91f3) (w 0x289609a8133032d 0x38c11d84470179 0x28a61e28456944f 0x17aa515c23304c5)))) (q (q (q (w 0x131427f4a2d8a2e 0x28c60bc8196945f 0xb8617081a705c9 0xb9617682f51019) (w 0x482176c5e904c5 0x5bc29f4a33810a 0x13bc27487b0946b 0x7c0118742946f)) (q (w 0x5b41324a398036 0x6c00f874a9477 0x1ac0544a3d9146 0x290617a831e947f) (w 0xae2521c0710141 0x6ac37c4a458dda 0xd6a523c27f05c6 0x43c22d83d70076))) (q (q (w 0x16143224a498c26 0x293611885ea9497 0xa8c527c6370c91 0x294e30f866894a3) (w 0x29560f581ed0cad 0x295e193832308a1 0x66252cc66f1481 0x257452a4a5b8286)) (q (w 0x1b8a4aec1eb03d2 0x1c8a371c2170d06 0x297620c87238dba 0xcc1a286890e11) (w 0x50c4ce43458646 0x297e2c18520933b 0x982530c5e70a7d 0x15fc5254a6383d6)))))) (q (q (q (q (q (w 0x4d409981989497 0x299e0e2864c94cb 0x29a62c883411295 0x175a535c29d149d) (w 0x263c3224a6d8aea 0x2092537c5910782 0x12c29f4a7189e2 0x7b40f48a0694e7)) (q (w 0x29de287852094eb 0x29ca53cc3ed0a75 0xcc2914a738092 0x29f614282e294f7) (w 0x147a53fc5ad0bb5 0x189c1354a818a1e 0x16142c086549507 0x2a1e2ef8654950b))) (q (q (w 0x2a26168863b0cb1 0x175a545c5ad0cc9 0x152a546c5750856 0x16b42ba8a8f86f2) (w 0x14041f286549523 0x15fc52f4a938996 0x2a56168831294bf 0x20324c7c98f0c8d)) (q (w 0x10341c84a9789e2 0x2a6e01e832a9533 0x1cea54ec0310331 0x2a7e00d8023003e) (w 0x19a2533c1c714cd 0x19bc18f4aa18b5a 0x2a6e09d8a9a9547 0x252a51cc8211471)))) (q (q (q (w 0x19324a5c3c10786 0x132c32c4aa58a3a 0x2aa631d8656954f 0x2aae04484210149) (w 0x10842d7837b0811 0x22ba556c4ef0112 0xc7a557c3c10786 0x19bc17a8a170442)) (q (w 0x1c5c3a385949563 0x16a255ac1cd1567 0x281439d4ab78eae 0x1772502c42b147e) (w 0x18d43244a3f8b1e 0x2a5614e8a949573 0x2aee10682110dbd 0x153255ec2d70629))) (q (q (w 0x1d4255fc5b102f6 0x21e4011801b003e 0x2b0e2c8864c9583 0x152a562c6f905cd) (w 0xde42d6846f0c0a 0x10442814ac78aea 0x2b2e16983149593 0x2b3614e82cf0625)) (q (w 0x2b1a567c5ff0cd1 0xa6c1894ac78c46 0x2b4e218845095a3 0x125a56aca890d5d) (w 0x10d422840f981f2 0x249e493826295af 0x2b6633782eb142d 0x283a56dc2f50cc9))))) (q (q (q (q (w 0x19bc110821b05d6 0x283e19f838e85d7 0x16a256ec50f0a45 0xf0c3224adf8eaa) (w 0x23e41f4853e95c3 0x2b8e0b7850f0aba 0x2b962ba85ad079d 0x2b9e33785ad05d6)) (q (w 0x1ec2045c08b014d 0x28a574c41d0846 0x22a2575c0890842 0x5a40cd4aed85aa) (w 0x197c2ff854c95df 0x2bc62b9866b0b5a 0x271432f85ff0a95 0x19ac2b98af10b5a))) (q (q (w 0x2bce157864895e3 0x2bd626584c50e2d 0x1c6a565c20d1595 0x243257bc4cb098a) (w 0x10342804af98bc6 0x2bf6118826095f7 0x28f645180231479 0x19a257fc4f110dd)) (q (w 0x10542814b0187fe 0x88410d81be882b 0x2c161af846e9607 0x199e12b86670211) (w 0x422583c6350c89 0xb544934b0981ce 0x152c1008180924f 0x4dc4864b0b8aa2)))) (q (q (q (w 0x5bc0cb4b0d826a 0x1952588c143161f 0xbec3304b138c66 0x88c10e896b037e) (w 0x2c5e039810e962b 0x2c6610e80870149 0x2c6e2da83030cc1 0x140258acb150bb5)) (q (w 0x2c76206838d07ce 0x147a53cc36314f1 0x20aa28fc3370b22 0x13c43344b1f94ae) (w 0xd1c38387469643 0x7340198b238b2a 0x146c56b4b2588a6 0x16441a088ae964f))) (q (q (w 0xb4c0b982608683 0x2cae0bb82649653 0x2cb61f283e10a75 0x209a597c74d0b55) (w 0x2cc61928323071a 0x2cce2d685750a95 0x14f2548c61f1521 0x18c42ef86690b42)) (q (w 0x27142a64b358c92 0x185459bc54b138b 0x2cee15486469673 0xebe25f83af0971) (w 0x24a25cc12709fd 0x12fe08e811b0406 0xbaa59ec4c108c9 0x14aa175c61d0b5a)))))))) (q (q (q (q (q (q (q (w 0x165c2ee4b3f8b1e 0x2d0e04381189683 0x13ea5a2c3610e35 0x1c041a34b478982) (w 0x1c40544b498cf2 0x2d36220845a9697 0x14a25a7c9e1114d 0x14a25a8c59902ae)) (q (w 0x1a9c1d44b538a26 0x229a5abc40d16ab 0x7e40504b598866 0x2cda5adc181010e) (w 0x2d7630b856f0a26 0x148a1f8c3f107e5 0x7e40c243f38676 0x2d8626184fe96bf))) (q (q (w 0xab45b1ca67062d 0x2d9e249845296cb 0x2da609a813704c1 0x9925b5c6331095) (w 0x39c3c44b6d82de 0x2dc6157890496df 0x1e244e184871055 0x9e43ee822b01ce)) (q (w 0x247c4254b738fee 0x2dde48f883296eb 0x2daa5bcc5b50cc9 0xca419385eb0cde) (w 0x184c58f4b6b8456 0x2dae5b587dd16f7 0x16b441d85590a75 0x18cc425865f0b42)))) (q (q (q (w 0xca419383250bd6 0x295c415860f106e 0x2dac5bd87dd0456 0x52c41b4b6b8bda) (w 0xc8415a83570496 0x116c07380ef0f12 0x2dac1158a571056 0x129c25284a3093e)) (q (w 0x129c13a87dc894f 0x129e3fb8b73108e 0x142a5b5c12716dd 0x120c58f4b6f885a) (w 0x25e04b869496e7 0x2d94189831705a6 0xabc28180ff14d6 0x20cc5b580e70f12))) (q (q (w 0x1eb4253880f16e6 0x1fdc1cf8007107e 0x25c18b44a781ba 0xabc28180ff16ca) (w 0x1c41f87ad024e 0x18745504007873e 0x16ac2a1883b012f 0x212c19483a3064a)) (q (w 0x1eb45b286e10eae 0xb5416982cd107e 0x109c1ee439f859e 0x163c00d84b506a6) (w 0x1da4326806b0112 0x21041cf81290616 0x38c19082cd0242 0x17ac31880070f12))))) (q (q (q (q (w 0x119412d825f0982 0xca4193832508d2 0x1e16782d301ba 0x16dc1cfc3770a95) (w 0x1c41546958c3a 0x244090400794ae 0x2dee2b3852296d7 0x2cc24fbc61d13ed)) (q (w 0x13e424288270ad6 0x224213801a96fb 0x1da403580a10152 0xc841058841042a) (w 0xc4c157878901c6 0x2c7c2328b7d062a 0x129c1938325000e 0x20aa003c80f0fee))) (q (q (w 0x20bc253ca5708ea 0x2df610e80a08f13 0x1e225bfc22b0bd5 0x2a3a003c833000e) (w 0xc942344a8f8c46 0x15ac1c74b81864e 0x1e5b980069707 0x2e162d984e10cc9)) (q (w 0x2e0a47ec0c911f9 0x2dea5c1c323064a 0x2dee19483230296 0x5725c1c0611705) (w 0x14ec41d4b8783ba 0x19bc33285a10b5a 0x247c260884b05ea 0x20bc413856b08ca)))) (q (q (q (w 0x120c23a84851066 0xca41938325163e 0x28d2003c0071713 0x19925c5c329064a) (w 0x13cc3324b8d89ca 0x18c42f54b8f8b66 0x2e4e15383129723 0x211a5cac2d50621)) (q (w 0x2e2a003c007090e 0x1c58f4b978ac6 0x2e6610a8314800f 0x209a5cdc5a10a75) (w 0x185c5784b97972e 0x20bc192893e95e3 0x122c4194b9d9056 0x12045bb4b9d973a))) (q (q (w 0x20bc1938325173a 0x2dde2d68b388903 0x2586194832312c1 0x20dc5aec5ad16b9) (w 0x1f74246882712c2 0x11f4240884b04f2 0x25861a685268903 0x20ec3fb848d172d)) (q (w 0x132457644818902 0x75414788d4973b 0x2140518121014e 0x2cc420584170ed2) (w 0x15ac41388410f5e 0xc9c19284650982 0xc9c1928b75104e 0x8ac15a824c851f)))))) (q (q (q (q (q (w 0x20ac242828e91ab 0x1c253882f14ae 0x13ea003c481108e 0x2dcc419428f8816) (w 0x20ea003c00716eb 0x2e5e2b68579172e 0xe3a091c123062d 0x19925cfc323064a)) (q (w 0x154a1fcc3f707f2 0x270a5d0c62306f2 0xb541314ba38456 0x2e9e154824a974b) (w 0x2a25d4c2cd0239 0x2eb62138bab80e6 0x1bc25d7c41d0bb5 0x49c1894bb18d42))) (q (q (w 0x119423a882e9767 0x1da25dac327064a 0x120442380851706 0x209c242882a9707) (w 0x211c2b58bb794ae 0x6042a64bb98902 0x18742d680871706 0x119442584c10236)) (q (w 0x11d4289882f123e 0x1c1938b8b1076 0xe3420b8769172e 0x209c19283230fee) (w 0x1da65b98833090a 0x13e40c88ba90629 0x203c4138b31173e 0x2ed42608b89090a)))) (q (q (q (w 0x2dcc4198523000e 0x1da441b83230652 0x12044238a571056 0xaa432640079772) (w 0x1da616683108903 0x17bc17c85990a4d 0x19b42d6865f0cca 0x1c31288410f5e)) (q (w 0xc9423284c10a26 0x11e4417856d064e 0x5ec0df47f79066 0x149c2a689bf0b32) (w 0xe14247860f0b5a 0x1c31288410f5e 0x13dc2b686290a26 0x130422e8bb70fee))) (q (q (w 0xc94253882f08ca 0x9cc42344a7864e 0x129e00384a70fef 0x43c08580e50589) (w 0xc9448f8b7496e7 0x129c4258789064e 0x1e261548310894f 0x14ec5bac1f10b55)) (q (w 0x36435687390a7e 0xc9c1d1832508d2 0x9641948011001a 0x20bc48f855f000e) (w 0x20ac24184751066 0xe8e193832514ae 0x2eda5c1c6210cf5 0x1fdc253883b0746))))) (q (q (q (q (w 0x2dec42343a3800e 0x1c13782730fba 0xe8e1d18837094f 0x1a1c5358abb062d) (w 0x2e0423280d909f2 0x120c23a8833105e 0x211c154856b1662 0x9bc139880f0fba)) (q (w 0x20dc1a6882704e2 0x1eb41938325094e 0x964008800d107e 0x175a006c3a3000e) (w 0x137432f40118796 0x360068b1e8747 0x14a2253c1db02b9 0xc0413547f78b32))) (q (q (w 0x22fc132483b8c42 0x6c011873e907f 0x24b258fc86b003e 0x25ac4c8892d85f6) (w 0x2cc6111821d037e 0x99416780ad125d 0x152a5bdc2611652 0x188c1c04b898c3a)) (q (w 0x253a5c5c54d0a9e 0x18742a9494f8c4a 0xb6c3574b978b5a 0xf40ae4b9f85b2) (w 0x30c06586889753 0x2ede221868a976b 0x9325dcc289037d 0x1b8455b47a78f4e)))) (q (q (q (w 0x195416d82d907ca 0xacc3244bbb8cb2 0xf841c38a5c977b 0x119427d86350786) (w 0x10cc4cb86490c9a 0x28ee06b8a3a977f 0x19325e0c6df0d0a 0xacc1258bc38396)) (q (w 0x9940268468978b 0xf841b94bc781ae 0x4cc09b8ba69793 0x17aa5e6c7a11797) (w 0xd7c2354bcf8866 0x4d41b2853e97a3 0x11ec3d94bd38272 0x16ac395868c97ab))) (q (q (w 0x14fc10a83e900c6 0x4cc1f9472b8a7a 0xabc4cb43f38272 0x2f6633887be97af) (w 0x28940cc8bd30e55 0x2f6e21485d68e57 0x1524f1c17b13c5 0xde44fe4bdd86be)) (q (w 0x238e471846693fb 0x9925efc5131521 0x1caa5f0c137026a 0x2c00281350ac2) (w 0x1cae0d281390266 0x1f125f1c3c50719 0x13043324be58ac2 0x18042374be78b42))))))) (q (q (q (q (q (q (w 0x2f3a5f5c66917d3 0x19525e7c139026e 0x19a25f6c6330992 0x4dc26084611722) (w 0x16b427f8b918272 0x1cac51287c5061a 0x1f5409b82650ad6 0x4d45b482cd161a)) (q (w 0x9bc3d282790fa2 0x16b42a187c497df 0x13fc2318b910b42 0x4dc09a82650272) (w 0x2da41668b0d0faa 0x2e422a1c26f0f4a 0x1cac5df87c50b5a 0x4a418584850f6e))) (q (q (w 0x1eb45f787b30a86 0x99458687d50f92 0x4d45b482cd026e 0x9bc3d282790fa2) (w 0x187439587c48a87 0x1f4458687d50a86 0x150e13787a504f2 0x13943368a8b0f89)) (q (w 0x2da43ea82cd0e56 0x1e9413c87d1161a 0x150e2a187bf04de 0x1f1413c85610fa1) (w 0x187c2788bea8e57 0x1f5416685a106be 0x2c345b4853d0a7e 0x4e409a87c50e56)))) (q (q (q (w 0x150c3dd826f0f4a 0x140c1f184d68e57 0x192421a830b09fe 0x1cd455086310bd6) (w 0x11d427886b10f6e 0x2da43ea82cd01b6 0x4d43df8b0d04ca 0x4e4007800b026e)) (q (w 0x1cac311826f0f4a 0x1eea395c5430f76 0x150e395854308f2 0x150e2a182750f51) (w 0x1eca1c3c38709f5 0xe02395c7b7090a 0x2a862a683ff87fe 0x29945128061042d))) (q (q (w 0x68413d87d10ad6 0x1e92532c7a9034a 0x1b945324b0d84e2 0x92c15a80cf0d46) (w 0x143958bcb049e 0x150c3d08133001e 0x150c5e6472b826e 0x2e462d98bae94cb)) (q (w 0x2f925d7cbcb0f51 0x9ec5d74bcb85d6 0x1f125d7c5430f42 0x16ac52c853d05d6) (w 0x1c0c39c8347073a 0x114429086f50df2 0xa5c32187d505c6 0x299412586330f52))))) (q (q (q (q (w 0x4c409b8135179e 0x4e409980050f96 0x150c3d081a9034a 0x2962002c72b0866) (w 0x1ea414b87d51796 0x2f3c532824b0c66 0x4cc3e58131026e 0x4c639585430f42)) (q (w 0x1f445b48385000a 0x2f643314005975e 0xd8423284c1098e 0x187437c83350dd6) (w 0x1f5417187c508a2 0x18cc31a8bd30f52 0x4c45e78a650c62 0x2da416680050f66))) (q (q (w 0x6a40d28baf0fa2 0x1cac21987c90f5a 0x299413887a8800b 0x1600287a50263) (w 0x93a0d2c56507e5 0x150c3d08133026e 0xfce300845a8353 0x2dda375c62513c5)) (q (w 0xf41ac472b8ae6 0xc2418f87a8807b 0x1ce616682970416 0x1ce4512856b17a9) (w 0x92c09887a516d2 0x143dd8133026e 0x150c3d08baf0fa2 0x2c06d8be08263)))) (q (q (q (w 0x1f42007c005001e 0xdd2099cbaf0ad6 0x13ec1c686530a7a 0x1c442ca839d155e) (w 0x3c35486ad0e6e 0x684005813516d2 0x113c32281a5000a 0x4dc31981390bd6)) (q (w 0x2c345d787d10352 0x2ebc32786770266 0x1ea2005c7bf0262 0x1f540988a650cde) (w 0x11d423c87b70016 0x1eec5ea80050f76 0xca43944005800a 0x3e194871c8017))) (q (q (w 0x1442098c3290e3d 0xca439041338652 0x4de2ac8a0a826b 0x296209cc559140d) (w 0x185c59b41a1844a 0x6a62ac8a76834b 0x23e2194c61d15cd 0x157456e43758aba)) (q (w 0x153c2fc85528a23 0xca61d883288a87 0x153e2b085671115 0x11422a9c14b11e1) (w 0x104420680591086 0x14065838d071e 0x13ec20888428e3b 0xda423784c108a2)))))) (q (q (q (q (q (w 0x32c38e835f06c6 0x143c4a2471f800a 0x24ba394c5590e43 0x7ac13f80ad14e6) (w 0x9940cb824f0496 0x140b7822b1286 0x65c0e2824a8e6f 0x7160b7822b0e6e)) (q (w 0x93a39bca75032d 0x1c11581c50052 0x1ce60cc81c584b2 0x52c287816f0aba) (w 0x1e961ba85810f43 0x6641ba85810389 0x716287816f0aba 0x1a243d4c1310bd5))) (q (q (w 0xd9c1b280d504b6 0x1c23284671152 0xcec19e800504b2 0x1eb621984510866) (w 0x1ece06580c70571 0x24f23dbc151049d 0x145a447bb8866 0x1f163368b6e8f7f)) (q (w 0x28323e4c40b0721 0xa0413047cb82de 0x262429e428184fe 0x1f560f681eb0fa3) (w 0x143c47cc3650a75 0x25164478a9e925f 0x134a4c4c5e508a5 0x11ba4f1c6e90e5a)))) (q (q (q (w 0x1142505c61f088a 0x8cc1324a258f7e 0x260c2284a6581aa 0x19e434f80cc94eb) (w 0xf8c1c84a9f800a 0x54a56ec36111a2 0x1b0c0a94ae78386 0x2cde0928502961b)) (q (w 0x16e43344b49882e 0x15542c489d696d3 0x8c3b049d78c3a 0x2dbe3bd801f0036) (w 0x2dde06a80d7153d 0x2ebe21284b30a15 0x192221ec4930879 0x77c5dc4493855a))) (q (q (w 0x46c085810d0406 0x12406d41df823a 0x19525dcc26304c2 0x195a5e5c639099a) (w 0x1c541b94bcd917a 0x133426786ae979f 0x15941c64bd3800a 0x17c4302845a97ab)) (q (w 0x25fe002897e8be3 0x1eaa4efc00513bd 0x1442647ab800a 0x19e60028678909b) (w 0x19f2009c0050025 0x14421467d800a 0x1a2600286889087 0x1a1233fc0050cfd))))) (q (q (q (q (w 0x1436f4685800a 0x1b8600286e08dbf 0x1a0a36dc0050db5 0x1436b4683800a) (w 0x6ae00281aa8daf 0x2b52408c0051021 0x143574ad5800a 0x2aee0028aba8d5f)) (q (w 0xd12371c0050dc5 0x145234345800a 0x2eee0028bba948f 0x2e7a5bdc00516f5) (w 0x143d34b9f800a 0x2ed60028bb48f4f 0x21ea002c0051781 0x21825e0c48708ea))) (q (q (w 0x15e448b4bd988fa 0x2f9634286de97c3 0x1d3a5f7c3690a7d 0x2f045ec4bf18cfe) (w 0x7442eb4bd98c52 0x19e43464bf383ba 0x185430b889a97eb 0x6c00f875a97ef)) (q (w 0xea25fcc8850046 0x2ff61f08bfb8d12 0xc4c18b82cf1575 0x10341b0838c97ff) (w 0x9942f3853c9803 0x5cc16d89429807 0x301e0a5824e980b 0x7860f181e1021d)))) (q (q (q (w 0x302605d84a501e5 0x178c319824d0fe5 0x16942a04c0b8c92 0x2ed4007836702ea) (w 0x5d635783a90e36 0x3036267836108c9 0xd941b38bb50261 0x23b633e88ec981f)) (q (w 0x2a7a562c1ab1589 0x130c38d4c11815a 0x7b42d44c13898e 0x305e06489b6982b) (w 0x2fea60cc2f90cd1 0x31c0608c1b866a 0xd8421988c308a2 0x181c14a4c1d86ce))) (q (q (w 0x10a42e942958bfe 0x14a260fc5870b12 0x161c1d88527007a 0x5942aa403d8b16) (w 0x183c2b889609843 0x22a24b0c58b0b0e 0x14ac4474c238992 0x65c0a1814b184b)) (q (w 0x15342a58165072e 0xe5e2c585870b12 0x1532613c0610339 0x30ae4478c298ada) (w 0x152a616c14b0339 0x1624617c54d00a6 0x1c3c1b94c318b16 0xdfc2374c338e36))))))))) (q (q (q (q (q (q (q (q (w 0x14de29b8260986b 0x1eb261bc16f04c1 0x66a61cc6330992 0x8ac61b4c3b82de) (w 0xa844ef8656987b 0x24143198645039a 0x30fe4208451066a 0x11ba620c4791109)) (q (w 0x183c2934c438be6 0x31162c58587069a 0x25d429482771751 0x161c0d9860d0aee) (w 0x2cdc3cd42778b16 0xeec1d883b717f2 0xe4c0a189da988f 0x105c2c58587033a))) (q (q (w 0x276e1a6885b00c2 0x311c624c4b7021d 0x174c01e840b183e 0x161c1dd83b10b12) (w 0x312e1388808988f 0x1840cd8c4d82de 0x311c2bc8c4f90b6 0xedc5b781b31166)) (q (w 0x216a459c3b10776 0x14bc2bc8143184e 0x161c4598c278a4e 0xeec1db8b6f0b16) (w 0x82c61348b38762 0x8945b7858b0b0e 0x309e1d883bb076e 0xe3c1b284711581)))) (q (q (q (w 0x1841dd83b70762 0x276c1a6888510b6 0xc6c4598c270666 0x8945b7820b063a) (w 0x15841d883bb076e 0x2b02459c277113e 0x2fe427d84c908f6 0x15e42e98c1f0816)) (q (w 0xeec1db83b10b12 0x19844518c4f0b0e 0x17b418e85890b1a 0x9dc44f85611166) (w 0xec4105822516de 0x223c18c83bb076e 0x22ce2c48b8c84ef 0x25424edc2750fdd))) (q (q (w 0xa8436f4c1f82de 0x52c6268196984f 0x276c13b855d0416 0x276e30e866084ef) (w 0x2ada623c689179d 0x52c3f74ab78dc2 0x313e547885a989b 0x216c4a280611859)) (q (w 0xec42ab85750ada 0x14a2628c3bb076e 0x52c2a6888f0bda 0x66c0ce81650286) (w 0x161c105856b00c2 0x9ec44f822516de 0xeec2c58277112e 0x314e2c483b1076e))))) (q (q (q (q (w 0x2ea62948ba90a4d 0x31562c585870366 0x161c18e83990ba5 0x150c2c48c5310b6) (w 0xc7613b88970b12 0xe6661882710301 0x52c44785290bda 0xc740b281970286)) (q (w 0x225c2c381b90416 0x153218ec58b04ee 0x223c62a85ed0732 0x90c0dc831d0ace) (w 0x9dc44b827b113e 0x21aa18ec5890b16 0x10ec2f543998186 0x8946288b6e98a7))) (q (q (w 0xeec1db83b10416 0x9de18e8277112e 0x66a18ec0d508cd 0x1440904c5180c2) (w 0x3166027812098af 0x9de13a82770fdd 0x69262dc33b111d 0x21aa62ec58b0b12)) (q (w 0x10c4219860b0c26 0x251a62fc58b0b1a 0x604576804f0982 0x152c2a186251012) (w 0x19b445188210b16 0x16242c3842d0ba6 0x6e40d98277044e 0x318e028894698c3)))) (q (q (q (w 0x318c632c4890701 0xedc0dc86250c46 0xedc22e8c6498cf 0x31a623c887898cb) (w 0x141c6338c3118ca 0x10b42e9866d18c2 0x6cc11385870b12 0x3092283c2770372)) (q (w 0x30962c383330676 0x30c630c26f0fdd 0xea4421868908aa 0xe342088ad7081a) (w 0x50c23a886b184a 0x66c0cb805900be 0x15f41bc885b0ad6 0x21aa632c35f1082))) (q (q (w 0x21e41c0893f090a 0x3194633c35f076e 0x141c442820b1146 0x6040b28c5d113e) (w 0x162c2a681b91862 0x11b433d4c658b12 0xedc2c4858d0702 0x16242c689a088db)) (q (w 0x1fbc11b8c5e8cf7 0x25844478567072e 0x21e4232843310d6 0x19ec2c4858b151e) (w 0x30c40c08c6508da 0x82c2c585890a9a 0xd7c0dc8c5d113e 0x13d462b8c66872f)))))) (q (q (q (q (q (w 0x189431188a3060a 0xedc0de83970c3a 0x221413b81b90776 0x13d462c43978a0e) (w 0x189431183050302 0x16242a585431712 0x162c1dd83b7037a 0x11b613b81b90a0e)) (q (w 0x11b2283c1b918c5 0x30b43f74397872e 0x210c228446d84de 0x16402f8411081a) (w 0x21ac19d838f071a 0xd7c23c888508ea 0x216c2ab88410afa 0xe5c2b6888f0aea))) (q (q (w 0x65c0a58c609343 0x594447820b185b 0x162c2c489a10aaa 0xe5c2ab856d0c4a) (w 0x11b6236888e9343 0x17a411788ed08d1 0x9bc3f782a90496 0x9bc62682591082)) (q (w 0xe04020846d00be 0x208410583b706be 0x21e4447885b04ee 0x15540b28c2c88db) (w 0x162431289a108da 0x15d42ab820b0b16 0x11b61cb856d111e 0x98445182cd13b5)))) (q (q (q (w 0x59449e85e9121a 0x1eec43c86230aaa 0x173c2c585890b1a 0x2024410857510b6) (w 0xe5c2b6888f08da 0x24f444749a184ee 0x15d442d856d185b 0x10346204c4d872e)) (q (w 0x164420857d1086 0x1eec43c8c4d00be 0xd7c1c7838d1296 0x216c2ab833b1342) (w 0xe5c2b6888f0aea 0x8ac0a58ba69297 0x130432f85069343 0xd7c2a3838108ca))) (q (q (w 0x21e41db85890b1a 0x228c3b489da8a0f 0x82c2c4858d172a 0x11b440488210b9e) (w 0x141a2a3c277072e 0x59c02a86af0872 0x1bfc537840d02ca 0x8a403584fb04c2)) (q (w 0x2edc0848879110a 0x45c27884e50cce 0x197c16684c1022a 0x16242c6861d13b6) (w 0x155c11388410afa 0xab4309857510b6 0xa5c157879b053a 0x21ac4d087ef0a8e))))) (q (q (q (q (w 0x223c23688091296 0x6cc1cb85cf0ada 0x141e13b88210372 0x1324333c47510f1) (w 0x2e56258850a8ed3 0x13045ca87691109 0x141c45182d51152 0x21ac2a382af0f36)) (q (w 0x174423688091296 0x9dc41083970b9e 0x11b64cf8260872f 0xb54451861d0cd1) (w 0x141e2c4858d059a 0x25022a3c2a90fdd 0xb4c35745d18816 0xb5459088a28ed3))) (q (q (w 0x2e5633686609297 0x252a620c46304cd 0x252e2c4858d059a 0x31360e481cd0a41) (w 0x252c16a861f1145 0x163430f83a29297 0x157460f43a38b12 0x307c13c87ee983f)) (q (w 0x225c105888f183f 0x9e462a4c5d872e 0x213262ecc5d0c1a 0x2022630c22d045e) (w 0x1fba62ecc5d04e6 0x2dc293824f0c22 0x19fc4478143015a 0x17c199833b184a)))) (q (q (q (w 0x106c1c8838d00b2 0x133438d86e90e4a 0x26ac606846514ea 0xd94241886b0866) (w 0x21042c585870afa 0x225c2b08633110a 0x1c964428c69072e 0x92a632c60f0a51)) (q (w 0x1c9442d4c678292 0x89c04a8c5d113e 0x1c960dc81b304ee 0x31ae0b78a611219) (w 0x31b614e82ad0d5d 0x1c9644284890e49 0x89c21586770ba5 0x16242c381b90366))) (q (q (w 0x1c9462e864f09ee 0xcec3904c6f84ee 0x31ce11b854698e3 0xc5c18a82cd1506) (w 0x31d613b88210416 0x92c63bc14b111d 0x17d411b87ef18aa 0xb341858a830452)) (q (w 0x9dc639882098f3 0x151e137854698e7 0x82c63a8c790622 0x23ba63ac2771042) (w 0x31ee1198c798cfa 0x99c486805900be 0x20240b782d51876 0x216c420845d18ea))))))) (q (q (q (q (q (q (w 0xe5c44b856118de 0x9dc4108c5d113e 0x5240ce4c758416 0x23b4137805f0fde) (w 0x29cc63ec8091082 0x11ac63585e50876 0x21e42648365114e 0x1c94637885b18ea)) (q (w 0x82c62e889f0ac2 0xe5c44b82771042 0x1fbc62a8c768e4b 0x3156135826f0bea) (w 0x8a4639824b0fdd 0xc0462a826b04de 0x317639288a30c42 0x1624216866d0ba5))) (q (q (w 0x28344474c6f8b0e 0x17b430f852910f2 0x23ba639c58b0b0e 0x8cc29f867d06ca) (w 0xb3413382610bce 0x20241cb88971082 0x2d3e1b28b4e91df 0x13045a784f110f1)) (q (w 0x17c63988ef0cd2 0x65c0cd814300b2 0x163462e880902de 0x225c2b0820b0b12) (w 0x317639288a3072e 0x35c5facbf500c5 0x35c4f44c7384ce 0x29945fa89e986de)))) (q (q (q (w 0x254420847b10f2 0xac42d8397112e 0x18841808c5498eb 0x65c0cd8c751012) (w 0x225c2b08c5d0416 0x89c39288a3072e 0x317613b81b90366 0x9bc1148ba70fdd)) (q (w 0x18841808c5504d6 0x208462e816f1012 0x1c944518397112e 0x2d1c32f4c5584ee) (w 0x102c2c4858d0c2a 0x16242c3866b0ba6 0x31bc4428c55113e 0x6cc11387251146))) (q (q (w 0x23ba2e9c2770372 0x5bc61d805900be 0x225c10583011012 0x5bc5a74725872e) (w 0x130443c880911df 0x1984332861f0c42 0x1c9462ac5890b1a 0x174c2ab8397112e)) (q (w 0x30ec63a81968e4b 0x188462ec80902de 0x6e40d982270416 0x31be13b8397112e) (w 0x31bc330830118b9 0x16340d982270e4a 0x9dc10581b90b12 0x174c2ab8397112e))))) (q (q (q (q (w 0x2762392c5d30b9e 0x20224ecc6210602 0x95c1378229186e 0xa5c15487ef0c22) (w 0x9dc410820b0622 0x2e3261bc397112e 0x98262ec589059a 0x31be0b78a6194c2)) (q (w 0x202263ac5e908c9 0x225c1058273183e 0x174c2bb888f072e 0x11ec61b857a983f) (w 0xb540b781970286 0x225c2e985570416 0x9dc4108c1f072e 0x202260fc7251146))) (q (q (w 0x82c1888c1f0a8e 0x21aa2a3c2771042 0x216c19984750e3e 0x52c447847b0a5e) (w 0xaa4125824d0286 0x8dc3f78479110a 0x9ac11485f50c12 0x161c2be8547059a)) (q (w 0x174c2ab88410b16 0x9dc4108397112e 0x8de60f88090c4e 0x2d3c21d817111d9) (w 0x9c42d88b7114e 0x38c04286ff090a 0x49c08e81210f36 0xedc44284f50992)))) (q (q (q (w 0x8dc43c88410776 0xe5c44b85d30aae 0x1c9445182771042 0xc5c18882cd0906) (w 0x151e13b88210416 0x31f238fc0c311d9 0x14ec0b889890186 0x27cc23286530a82)) (q (w 0x82c244885b06ca 0x228c1cb88970aae 0x21e421985d30e4a 0x13245df4989846e) (w 0x151c4358989110a 0xaa41888227012a 0x21042be81b90366 0x96411b88790416))) (q (q (w 0x9dc410826f0fde 0x11b2113c7251146 0x5bc16a8c6b1882 0x216c2bc888e8a8f) (w 0x89c2a388089313 0xe5c44b85d30aae 0x1c9445182771042 0xe8a113c23710f2)) (q (w 0x9a409042378cda 0x13040c28183009e 0xd9429f85e508ca 0x157c11381650372) (w 0x199c1cb889710b6 0x1b843ab43a3890a 0x199e48288a28ba7 0x1fbc62a87258552)))))) (q (q (q (q (q (w 0x14bc61b8611059a 0x173c00a814306b2 0xec40dc8185032e 0x594105858b0b0e) (w 0x157c13b8821044e 0xe8c1cb889710b6 0x30de0a1824a983f 0x19244cb85e3184a)) (q (w 0xf430887ef0552 0xe8c435885b183e 0x24e201ec2771042 0x18d43df853f06da) (w 0xcc06183c50bbe 0x26dc4cb86490c9a 0x594420857d0552 0x14541cb8897044e))) (q (q (w 0x9dc410803d070a 0x14a213bc3a310d6 0x162c2c38611124a 0xdb611381650416) (w 0x15e41b682770fdd 0xe5c44b8561007a 0x5941058950807b 0xf44478559044e)) (q (w 0x60a01ec397112e 0x6e401e87ef04de 0x60a01ec227072e 0xe5c11381b904e6) (w 0x191a01ec03d113e 0x16242ea42278c66 0x19cc13bc03d0b0e 0x5bc4aa899286db)))) (q (q (q (w 0x9cc13c88090fde 0x162c2c481a5112e 0x9de1b6882104ee 0x21aa1b6c14b0495) (w 0x179447c439788ea 0x132427d43a3914e 0x249621984508ce7 0x148a4c9c6350d5d)) (q (w 0x202260fc14d067e 0x9cc13c87ef187a 0x19841668573112e 0x9dc316862b1146) (w 0xe0a315c5890b1a 0x30f444b462d80a2 0x9dc31582d50ae6 0x9e43f7827b1042))) (q (q (w 0x115213bc2731012 0x8b4125462b8676 0x31062d18654984b 0xcec56b4c778996) (w 0x10e4266846498fb 0x1a0c3a04c7f86ca 0x320e3428aba9903 0x32160a382110339)) (q (w 0x26f220dc7230835 0x321e2218723847e 0x32260a683430a45 0x322e0b8836f026d) (w 0x323636d816d0cfd 0x2e52647c63b0d5d 0x5bc44b4b958602 0x18dc15086469923))))) (q (q (q (q (w 0x16242c68b949927 0x16344b34b958c42 0x259e45186210b12 0x132445186210cf5) (w 0x325631188968cf7 0x325e16b82d10dbd 0x66c06b802b0cfd 0x99c64cca65032e)) (q (w 0x1d342d48c1503e2 0x21042be871b0dd2 0x32762198a749937 0x326c64e848310d5) (w 0x18cc32b83ed0a8e 0x202416a8aed099a 0x327e634882104de 0x316e2b68c5b071d))) (q (q (w 0x1fba64fc275193d 0x9aa650cc9f121e 0x32844104ca38c4a 0x13340ba4ca1910a) (w 0x3034461893d0f5a 0x21ac2198c9d0bd6 0x15f4244848310b6 0xacc11586331082)) (q (w 0x241464f87ef0542 0x328463482711012 0xd946374175910a 0x197c30e88970f5b) (w 0x16242c68c5d09ca 0x122442d866d1012 0x22140ba88a304de 0x19c417a88b298bb)))) (q (q (q (w 0x2e5413b827c9167 0x22140ba88a318ba 0x5d445188851166 0x22cc11b88789167) (w 0x5d644281751146 0x8de13b856b113d 0xf42c3858917b5 0x216c0ba8557110a)) (q (w 0x1dea0bac175046e 0x102c21585010252 0x38c37f423782ea 0x1e6c3bd8027010a) (w 0x4a433e8947023a 0x16a427f874d024e 0x196c0b3891f07d2 0x35c06a846d1162))) (q (q (w 0xc142a3892705aa 0x6e4183826f1012 0x13dc27a8841037a 0x132422e83bb076e) (w 0x2082442c1751146 0x1fba442c88504ea 0x14f2392c8850e4a 0x25841cc48b38bbe)) (q (w 0x52c0a2888f000a 0x15f4481824b0062 0x29921ccc22b1082 0x225c002892782de) (w 0x92c1cc8031028a 0x8ac420857d1206 0x1b6c06a88108733 0xc40a2885b000a)))))))) (q (q (q (q (q (q (q (w 0x15f4481824b0732 0x8ac0ba84c91082 0x150a1ccc2db05b2 0x10ac04989cb18ae) (w 0x6e42c485750bae 0x258601e8587076e 0x311447887b310d5 0x1a1444781490af2)) (q (w 0x5bc4f487a514ca 0x258409047b39082 0x13dc27a87b3112e 0x5d422e83bb076e) (w 0xacc34186ed0dbe 0x1fbc1cc8725059a 0xb6416d857d110a 0x1841c846ed9146))) (q (q (w 0x14041b0812b0f67 0x13242be8bbb0b52 0x1bb442d88ef02ea 0x1b7c37086bf0eae) (w 0x18cc5f689b90566 0x15f416c82db0732 0x1fbc0ba88a30992 0x13ea1ccc725110a)) (q (w 0x15d442d8c9b0822 0x225c1af83e90a86 0x23dc61e8165123e 0xe644a188b10cb6) (w 0x13242c482711012 0x22143f781751146 0x23b21ccc7251042 0x94411788bf0066)))) (q (q (q (w 0x322c0a587290496 0x15d42bc8897111e 0x161c2c482370bae 0x19ec12c803d1082) (w 0x1bb613b889f02ea 0x31d445f836711d9 0x1dac125833f045e 0x19ec12c88410296)) (q (w 0x319c476472582ea 0x2d3c0b885e90876 0x96442088a7116e 0xe02442c1750cf6) (w 0x225c2b6854b1862 0x216c392888f110a 0x1fbc2c582a90dda 0xedc2c4862104de))) (q (q (w 0x19bc410839908ba 0x1bb61cc864f12ce 0x187412b8b11112d 0x20241cc85ed0bfa) (w 0x8dc53647258dda 0x221601e85870b12 0x59412f8bd113ad 0x162c0de87cf0366)) (q (w 0x223c2b68528917f 0xac34286df028e 0x65c0cd80d70286 0x15f445f8a65107e) (w 0xe64420858b0b0e 0x1bb440482d3059e 0x65c0158bf4907f 0x27a45a78c3b14ca))))) (q (q (q (q (w 0x184c41f889702de 0x4a41868bbf10d6 0x1bb440488410afa 0x121442d483f82ea) (w 0x5d441f84fe917f 0xac0e58be4907f 0xc3461d81970c9a 0xb4c16788410afa)) (q (w 0x1304283889702de 0x140c1e1864c92c3 0x29944b08bff0e2e 0x141c44b816f13d2) (w 0x20fc26084c70986 0x1bb440488410afa 0x1734053483f82ea 0x15341c0805112c3))) (q (q (w 0x1f3c2c481b313ae 0xf42c583b7037a 0x1f3e1cc861d08ba 0x604618804f12c1) (w 0x187444287cf8f9e 0x1bb41cc803d0372 0x5bc5a788be910b 0x2efc4358885112e)) (q (w 0x8543bd88410afa 0x20240ba883f0622 0xdc34248bf8dda 0x265c0688187031a) (w 0x1a941308bc701aa 0x178c45e83c50792 0x19243268abb0d5e 0x131c2618a6b132a)))) (q (q (q (w 0x83410888410afa 0x202418981270622 0x17624b0c1750dda 0x258445f8967851e) (w 0xf42c38589107e 0x13fa41fc7ef02ea 0xc2c39286690982 0x16242c682cd0612)) (q (w 0x22fe14b81750732 0x184462f8c2d10d5 0x259a4b0c5f50c26 0xf42c38589110a) (w 0xac639488582ea 0x30ec5328b4f032e 0x1dec442889702de 0x20244208129061e))) (q (q (w 0x13fc45f81750dda 0x444053488582ea 0x12dc42d810d0856 0xeec1d8861312c2) (w 0x25860ba84f7007a 0xf42c385891519 0xf40dc87cf12cf 0x26740cb47cf8dda)) (q (w 0x1f3c44b816f04c2 0x1c9432f866912c2 0x1634094830f0ef6 0x1bb440483990b12) (w 0xabc3cd829702ea 0x1c9644284c1117e 0x104453789890bad 0x83435785030816)))))) (q (q (q (q (q (w 0x131c2618725062a 0xa7415688bf110a 0x161c2be8589107e 0x5d43f7803d1082) (w 0x1c963f782751042 0x19fa3e7c4c30751 0x90c13e483f81ae 0x1bb413b8725110b)) (q (w 0x31540a58988917f 0x175414b88970496 0xbd43378a5913b6 0xf42c385890b1a) (w 0x1bb440487250456 0x61c4a143998732 0xe6445f46ed8622 0x1c960bb89e88733))) (q (q (w 0x22fe0f781f50a79 0x16433f80c3072d 0x5c45f749619082 0x163459086669313) (w 0xe6443c86270b12 0x13c404b4667859a 0x16242c68b20933b 0x29b645488a29397)) (q (w 0xe6443c86271396 0xc045364a8d8cce 0x264a333c667151a 0x265c5358649066a) (w 0x13ec20688410afa 0x83442d847510d6 0x5d4188847b0422 0x20241cc88791296)))) (q (q (q (w 0x92a435c8210cce 0x8ac1888943030e 0x2ee400986ac9327 0xb6416d86d694db) (w 0x4ac4518a8d8d72 0x324166857d1396 0x272e1cc8879072e 0x1b6c37189611875)) (q (w 0x228c44b82d905b6 0x15f44e5861f0c46 0x21e423d885b0fde 0x105c27d49618732) (w 0x5d423d885b12c2 0x5d427f839910f2 0x5240a28275060e 0x1fbc11589030496))) (q (q (w 0x21ac333880904ea 0x15341af8c5a8ccf 0x5bc44b86230aaa 0x21e42c5858902ca) (w 0x9d443549618732 0x52c3118c2a9397 0x30f41258165112e 0x162c2c4822b1286)) (q (w 0x21ac625839910f2 0x199e4e587ef0cce 0x2a2435c4ff02e9 0x289c37f806b051e) (w 0x1dec1bf81270f36 0x1843118555062a 0x5bc4b08897031a 0xf42c5858902ca))))) (q (q (q (q (w 0x9bc404894b02ea 0x31e2147c39910f2 0xc3c0cd805900be 0x99c130823310d6) (w 0x252c3338841051e 0x21e43f7826f1012 0x11ec42d83970732 0x199a147c39910f2)) (q (w 0xa3e410828f0552 0x115a391c4470e45 0x9d4147486b867a 0x2c46138828e9397) (w 0x21e2590c2b50f35 0x125a5cac39908f6 0x228c3198b9f086a 0x104420680dd0cde))) (q (q (w 0x12dc3cd84fb021a 0xb3418f89c30566 0x21042be83bb0762 0x199c14b84f7007a) (w 0x1fbc0ba822b089a 0x13ea147c28f1396 0x23c41af871d0716 0x225c0c486230aaa)) (q (w 0x250c61e816512c2 0x16245ca885b051e 0x21e4420858b0afa 0x5d458888090732) (w 0x1ce2147c9cb0fde 0xe5a333c14b0a1e 0xa3e1cc8879051e 0x1c761cc8a2710f1)))) (q (q (q (w 0x1ce649e833b11bd 0x8a41bf8c9104c1 0x162c2c6860b08de 0xa3c260839910f2) (w 0x2a7c6088a2a91bf 0x2a7a4e5c451067a 0x25dc1c7843700b2 0x223c1af833b127a)) (q (w 0x17b42f9861108de 0x13041cc88791082 0x1dea588c7ef051e 0x984035896100c2) (w 0x16343058229021e 0x56c447460b8b16 0x18242188257127a 0x56c2bd85d49777))) (q (q (w 0x187c31182570cee 0x2c445dd860b0bfa 0xf42c38589004e 0x21e44a58b9510b6) (w 0x11341dd84b70732 0x9bc40484f70762 0x5d441082770fde 0x25840cc460b81ea)) (q (w 0x2c44447805f029a 0x114a447c7ef0c22 0x32524e5c8411396 0x10c413088df02de) (w 0x10444789cb0bd2 0x3d438e860b0dfe 0x21e44a58b9510b6 0x1fbc13788090732))))))) (q (q (q (q (q (q (w 0xabc5d9460b9042 0x5d4305879b0e3b 0x1fbc13788091296 0x182e410839910f2) (w 0x22f44e5804904c1 0x49c32489950bc6 0x252c0ba82970626 0x320a447c39910f2)) (q (w 0x182a46fc05900be 0x20245ca885b111e 0x182e41087ef04de 0x24c447c06b1891) (w 0xedc1d881b90dfe 0x11340dcc4f70776 0xb34090811d01c6 0xede0ba828f0982))) (q (q (w 0x315c541860908dd 0x21e431384c118b2 0xeda4a5c28f0732 0x6cc166894b058a) (w 0x2e621dbc243037a 0x223c37f49cb8252 0x13dc1dd83b10e46 0x1bfe1cc887902ea)) (q (w 0x17c19a8843187d 0xdfc1c8838d112e 0x132c134805506be 0xc0420588a3098a) (w 0x104042894b014e 0xf4420857d0dfe 0x2e5442d844d051e 0x272c3bd839910f2)))) (q (q (q (w 0x5d4410860b076e 0x90c0de81b3058a 0x17a44ac41bd8c16 0x6f413e426991fa) (w 0x182c12182690f36 0x294a0dec2771042 0xe6443c85890b1a 0x6f2134c28f0982)) (q (w 0x6e40ba43b784ea 0x21403f8c488373 0x48407181b9002a 0xeec1d881b3023a) (w 0xa3c22684c109ee 0x30c53641b382ea 0x258402f8189049e 0x2e544a1885b02da))) (q (q (w 0x8ac1cc8841059a 0x228c14b89048373 0x1fbc0dc82690366 0x6f41388809076e) (w 0x324590824c8367 0x202411581b30f36 0x6f41db87ef04e2 0x6ce1cc8879072e)) (q (w 0x130433d85071011 0x4a410a8315046e 0x259c547877b10f2 0x15ac44b885b0bae) (w 0x162c2c385890ac2 0x227c0d98557007a 0x9320dcc17504ee 0x19fa0dec22b0552))))) (q (q (q (q (w 0x19cc45142378196 0x175c2ea840b0cde 0x155c01e85870b12 0x208443c81750366) (w 0x313c44b403d8372 0x162c2c485610ad6 0x6cc2ab8277113e 0x1340cd403d807a)) (q (w 0x30420bac373008e 0x22ac23281b38096 0x26aa0dcc00d0866 0x1c3c0668175015a) (w 0x341d4871b0d4e 0x9de0a6819c84d3 0xc42147c0350339 0x11a21cbc31501f6))) (q (q (w 0x5b433e439987ce 0xea41a38ad68763 0x10c4d543b78e12 0xdbe0b8836f0336) (w 0xeee384834708a1 0x1194283c3e91625 0x13943e2457d899e 0x133c60a8aa88b0f)) (q (w 0xdca2c4c6db192e 0x162e38a83a918fa 0x5e22c6c5930c8d 0x182e0cc819d03d2) (w 0xb8a33dc04d0331 0x68c11a46ff8dea 0x18dc323423582a6 0x66c0cf81788e1f)))) (q (q (q (w 0x1c8e3058ae702a6 0x195a3bdc3c10a05 0x1b2c391479b85aa 0x1f1633e86850d9e) (w 0x5b41d48335188d 0x151c5e682670b02 0xf9c5c084cd05aa 0x6623f7c43308d2)) (q (w 0x1b2c0b78c3b15ce 0x66a404c685188e 0x1efa410c19915ce 0x207a420c02d0712) (w 0x15fc2c2885b9676 0x2ac41608a1690f3 0x18cc64e83a88583 0x2b7a447c4cd099e))) (q (q (w 0x163244bc3730e26 0x9bc3fa458d855a 0x228e0a38196913f 0x1fea47ec26f1001) (w 0x12244be494b84de 0x259e11886de92c3 0x258613a89610fcd 0x4c436186d50e45)) (q (w 0x1aac06c497d8266 0x227c3ed49ab8e36 0x2a0e0a9819694a7 0x2fea547c29d0e1d) (w 0x1f62554c33d06c2 0x1aba558c27504e2 0x1b6a56fc36b02d6 0xb414748a39146)))))) (q (q (q (q (w 0x227e13a889e851f 0x2a72588c17f0aa1 0xc40ce4a9d8052 0x160c2f54b218052) (w 0x15d45cb4b818b0a 0x2e5e19a83a8972b 0x1c7a5ccc20f0db5 0x9f238fc00d0196)) (q (w 0x18e41d44bbb84b2 0x2f460e3819c979b 0x1f125edc00d11d9 0x182a3e2c0330676) (w 0x2fd2305c38906ca 0x2fbe0ce809d813a 0x14c611581450a61 0x152615c2711001))) (q (q (w 0xcc2284c2d810a 0x18ec13f86589863 0x16b42898b88987f 0x1c5c0054c458ada) (w 0x312e138880c9893 0x2092627c62104d5 0x84c5cc4c4b9896 0x2e66138881e8427)) (q (w 0x84c0f48bf50331 0x3156006867f0db6 0x1f12612c2a11849 0x294a3e2c3650712) (w 0xa8c3254ab19562 0x2740cd4c578c6e 0x213462a8196813b 0x31761598c5b801a)))) (q (q (q (w 0x12c62fc0ad17b5 0x30c4455843308ca 0x272633c4331186 0x1b540bc409d801a) (w 0x31a61b083650752 0x65c639c1670db5 0x32460b78b7a98eb 0x23c264ac167032d)) (q (w 0x31d264dc0cb0292 0x92c15282991576 0x2e5c2284c9f8456 0x2e0460785eb0c6a) (w 0x24f41b084330456 0x230c64d86890866 0x2fba5cbc0d501ae 0xb4c36d4bef801a))) (q (q (w 0x8542f58311050a 0x2ffc648812d0016 0x3464f82a9028a 0x324635d822b1702) (w 0x1a431b8c730139 0x2c1ce83eb0bd6 0x1a145c08c471792 0x19fc34b86890e2a)) (w 0xc73801a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035677211269650723988750433665028),(3,1491011),(5,222108194734179),(6,67),(7,218259904036963),(8,8781713156154913759408),(9,1805979735667294212),(13,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(30,235),(69,936862533759131793),(75,1148555359436914878),(78,141570758379520595152160500824996038361092),(124,36875705896004697385574421),(145,292766964349378577),(152,224307217989731),(153,213861857525859),(154,216060880781411),(155,544992186539229222),(156,544996034964398118),(169,10773348927599370608644),(174,98967590576260),(175,125356406571173),(176,125355869642884),(177,125356406513796),(186,98531291680769657102983216),(188,10847144912193109417990),(192,100067236438150),(193,126456052433063),(194,126455515504774),(208,140200686092433),(210,1121527164670107874),(212,544994935452770340),(213,1806001728584532012),(217,21460868502579972841578500),(220,28412966877247168575610884),(222,35737819324436),(226,463926290647785508),(235,1153052362061512877),(239,8634076146570498384026),(240,130306893258909),(260,9408695258289840373902),(265,1783483730447704081),(268,8633945523490613641361),(271,495453140528414775),(275,8523710524),(282,8194816467083355486296141260275716),(283,119989023840511190087385094),(308,79328117759325935279950677376648100118434728342888452),(315,468429889805025285),(320,33539064520742),(327,57179235549189),(328,9076897086833086128283),(329,35738154696721),(330,1022421581635739802),(349,8633945525139679756445),(352,633902378211913122856238858397),(355,105565801316508),(357,139654687866976),(368,1432213955031851062),(370,106115690905654),(372,1053948428495978658),(373,9408893446911222489250),(374,45633893752854),(380,9408893424920318804130),(383,1153052360450637933),(398,423386199232012307),(400,80273342496835),(404,9408879921819226218658),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(416,6778691661),(418,25390246441303524251942918),(419,11953940561512800755716),(420,11953940565911115702276),(428,954875284611965060),(429,1026932878649892996),(430,1026937276696404100),(438,55529364168754),(439,3837386685927666352135),(440,12027664488512367419398),(441,12027736546106405347334),(442,60480052568119),(448,963883583378350214),(449,1035941177416278150),(451,436900845800972357),(459,292768063861006357),(460,427889798859579414),(463,74357719601440902302261449),(465,4058752127208505663561),(468,15053020595190753755202),(470,923326993851793540),(471,123160135106716),(472,14499438109750301179908),(473,932334193106534532),(475,8275485591804491821769574339592196),(476,986377388634980484),(477,123314123332357971134447620),(478,119860593524899),(487,1153052362061488304),(504,38387453479846891496267846),(505,1130537661654278340),(508,1153061706366836926),(511,1076477972109123718),(522,53331481591825),(525,262472305868950137102397882384),(542,14757823148216879308818),(549,981902380739747986),(566,572008833883758630),(576,7248289845),(585,8187813933),(595,98967120617604),(604,53332622712861),(607,999912377309855878),(643,69825297244231),(648,56631627382820),(655,468429893161033801),(658,486445941139210293),(661,1062977070777794724),(664,21103644531929143198848043130778861572),(667,4095641109555126394930),(673,1071984270166769830),(675,4685941425714160476215),(679,126459139006569),(681,55529028624404),(702,69824827506767),(707,140202833838225),(708,4505289598187145576770025466120169486176075820),(709,67792777973018993122619759036782362630),(710,67076987822125),(714,1639370194458083372),(719,130307430383788),(723,1648386740300070958),(724,1648378493358686254),(725,1648386740299874350),(744,114905475194897),(745,1652879341253935148),(760,124809335447748),(773,5963285941298592584784127358959622),(789,454910297112125460),(790,1035941177416278159),(818,1153061708313116862),(819,32040371606481295364235302),(825,69825498636368),(828,1751936540138848260),(829,468413396325302279),(830,1769950938648330244),(831,1787965337157812228),(832,9187523509730155987066),(833,1751958533056086060),(834,1823994134176776196),(835,3318039),(836,1842008532686258180),(837,115460868882579),(840,3252489),(841,3318025),(842,9408884439714182586569),(844,3318029),(845,3350797),(848,3252501),(850,3318037),(851,3350805),(853,3252503),(855,262470492037476332793191841836),(856,3350807),(857,3318043),(858,3350811),(863,3318049),(864,3350817),(866,3219749),(867,3252517),(868,3285285),(870,3350821),(872,3285287),(874,3350823),(875,1769972931565568044),(876,14757656497436332810258),(877,1783483730447679532),(878,14352044320389790793794),(879,1819512527466643500),(880,1842030525603495980),(881,32038895664264827462058000),(882,3285297),(884,14499618272979467206722),(885,8781695141208258961583),(886,2398355985748178935845),(887,3219773),(889,3187007),(894,3350847),(895,14462814842529937571886),(897,3219781),(898,3252549),(899,3318085),(901,3187015),(903,7248248891),(904,3285319),(905,3318087),(907,14942340130748496445506),(908,14647120165776485146642),(909,14610298737421724516418),(910,53330676531229),(911,3136189716049103593478),(912,468430992873914421),(913,48855051566222284086330009995278598148),(914,468430991934283783),(915,3318097),(916,544992186539212853),(917,140204444541154),(920,3318111),(921,80273342496875),(923,3837386693621697527844),(924,468429892288585764),(925,1026900988382969956),(926,900800198816596040),(927,954843394345042004),(929,864771401797632064),(933,1143994578694602878),(936,963850593599782998),(937,819735405523927094),(940,1035908187637710950),(941,1008886589873487968),(942,810728206269186100),(944,657604719426961424),(948,17614096554156082120668585983862038572),(949,468429891147628597),(957,53331481894944),(964,35738289086512),(965,125357748330601),(973,572024230267854903),(976,477438192128548917),(978,56631627276341),(979,2150098844208105591415719610859524),(980,15053092659383337893938),(981,262463237818372264577114210310),(982,3837386685926861160503),(984,1117012568181407864),(985,468418346611163153),(987,454892702778163205),(989,55531176370249),(991,247610980104290664207699984388),(994,1159757182711809136869282310210791305661005830),(996,941309501624598536),(997,463926292795433015),(999,1010191112170186332089059213378),(1000,4058752127206357917734),(1002,3837386668333064380454),(1007,9445804950009323200717),(1015,4549524901224533947156238233627032946141708292),(1019,9003056068993060544676),(1020,8486403092793753395252),(1028,1159774876231794246947070265027016147295322116),(1032,119989355976491107170304004),(1040,88255422205023813929861124),(1044,9371972920119111884869),(1046,98966516015165),(1048,8412616116501197168692),(1050,105015105691788),(1052,884835),(1053,140200014921894),(1054,59380608049188),(1055,119989097627488584571437060),(1056,247610980067397176060280905734),(1057,262468981064678267941168398340),(1058,382843355748802580),(1060,1116972980930379896),(1062,262474420603587145679784525828),(1069,864758205913063477),(1077,46734143291397),(1084,12885778485),(1090,136352328237109),(1095,123315119551120691188899906),(1099,33551454981417354465230854),(1103,12147228726),(1105,980480551485618628176246063142),(1107,463922444504809545),(1108,8523595838),(1109,51682885672982),(1110,95118830051482),(1111,7248453700),(1112,69825297276990),(1113,554003234286264358),(1114,3837386676579804168214),(1115,463922444504735766),(1116,131401304367238),(1117,1153061708313116883),(1118,67624126308374),(1119,468430992672546863),(1120,34088551882774),(1121,5839167508),(1122,495453140528439366),(1123,8053751880),(1124,8053850184),(1125,136354542321736),(1126,110512998875188),(1127,98961684234292),(1128,51682885673030),(1129,12950091770787864870978),(1130,30240126771220),(1131,6443139144),(1132,15100182600),(1133,6443155528),(1134,123709420126280),(1135,262465353659971568855618306057),(1136,105558754000960),(1137,572017632124526614),(1138,140202833617038),(1139,105559559307328),(1140,100061195862070),(1141,572024229194113079),(1142,2435213424755130548228),(1143,3837386689776091471927),(1144,30240126828564),(1145,91820294733872),(1146,8053768264),(1147,69825498669118),(1148,4058752127208774099017),(1149,9224371956933029240979),(1150,123157449801782),(1151,8187715613),(1152,1004420927826411592),(1153,32989040254996),(1154,1040444),(1155,136903425425460),(1156,16710549556),(1157,136903425425462),(1158,571992890495352870),(1159,8523358261),(1160,9371954918370892693659),(1161,9371954913422083604622),(1162,74357940935341591244529842),(1163,8560320698775009566884),(1164,491571),(1165,45633759518740),(1166,105007051849766),(1167,572010484829143110),(1168,13540387581146570522690),(1169,274854729019115366590001463342),(1170,5839167556),(1171,56630687752211),(1172,292763116058705949),(1173,436900845800923153),(1174,9408965480865357799581),(1175,4058752127208975425609),(1176,896273505820680260),(1177,15905800252),(1178,468412296947892229),(1179,32989040255012),(1180,2150183033198643116711202311913476),(1181,554002134774620196),(1182,55531042127945),(1183,572010484829167686),(1184,53331683188753),(1185,34088551882790),(1186,1026940575633997924),(1187,9371945894127059976334),(1188,1941626),(1189,109963310071862),(1190,1941631),(1191,75566866777478066511241399),(1192,468429890140897318),(1193,10404346508624382885915),(1194,571992890495377446),(1195,54431530385428),(1196,46734747541533),(1197,1153052362061512831),(1198,69822679752751),(1199,8187813941),(1200,8412584545121900994612),(1201,8412616123095850721344),(1202,77380034150470326601253037),(1203,14905446623357811671084),(1204,100067437764742),(1205,1148555905367113890),(1206,9445804950007846592688),(1207,454903698095915016),(1208,1040492),(1209,46732801245204),(1210,9187541525778134745284),(1211,55531042054164),(1212,122058542899357),(1213,3837377677628094857224),(1214,2109623168774586130581885131210756),(1215,314473646127153998484904353836),(1216,8412616117598292582454),(1217,8187912261),(1218,2056300),(1219,53331213156369),(1220,468430992672628743),(1221,7248453652),(1222,884787),(1223,486445941139210300),(1224,8633927506343123763357),(1225,292768064666525749),(1226,679996),(1227,5704810556),(1228,1148538865957093533),(1229,382843355278901268),(1230,1148555359436857534),(1231,69825297104947),(1232,55529699729461),(1233,9408965512754617868478),(1234,1148553160883396798),(1235,13221142610),(1236,604184865318429929676785188902),(1237,2150158270771006118239627001348102),(1238,30240126844950),(1239,391851654179504150),(1240,8560320698775009263749),(1241,120958896808083),(1242,7674638263315883761806),(1243,4026966036),(1244,8523259933),(1245,936843839980814476),(1246,115460667580563),(1247,1148553160883421371),(1248,120960977436829),(1249,46732801359901),(1250,75264709141079201391853767),(1251,122057536102542),(1252,311992929939422362203222278210),(1253,53330676531217),(1254,864776894657568821),(1255,47834460495901),(1256,4058752127208035762198),(1257,114361021882513),(1258,990895283725639825),(1259,631419243840446821342454792354),(1260,1153061709118447799),(1261,9445881521099197178046),(1262,990895283725705373),(1263,314470321470415540720478142508),(1264,468430991665971238),(1265,311992929976338370547801489474),(1266,1076417492458979366),(1267,9076870067985174544455),(1268,3837386685925653004295),(1269,9224227824150620029085),(1270,9076843046387409870919),(1271,120958897053853),(1272,126457259958377),(1273,463918595878494230),(1274,9445881518900173889726),(1275,1153061709118496990),(1276,8781690634858913120422),(1277,9408911461862038323366),(1278,1040457422434017446),(1279,468418346611146769),(1280,4058752127208035786790),(1281,122058542801041),(1282,68916188101871350077071460),(1283,495453140528439334),(1284,123706870472844),(1285,1148539965468762310),(1286,463926292795432998),(1287,3837377671030823256069),(1288,9076897086833086054523),(1289,9076870068535266418886),(1290,8523726910),(1291,77380661402821425928437922),(1292,1035913683047817277),(1293,900805692213436477),(1294,9445881521099733975103),(1295,77380661348783180349800610),(1296,9261364533069014925476),(1297,633902378211967181993612247202),(1298,2028451434957629088536018175442948),(1299,118209647976595),(1300,59929088598036),(1301,34088551628819),(1302,4501496501875354673202),(1303,69825498669088),(1304,727940178934492593807220310022),(1305,122058542555271),(1306,468430992672604215),(1307,1117015317564457080),(1308,981897982156210240),(1309,47832447205383),(1310,1144034165945630846),(1311,1153049061915754605),(1312,1153061705292939440),(1313,792728652710289550),(1314,117268165960611931365933084),(1315,38085074315869460290191404),(1316,564567156693471051244407005341),(1317,107),(1318,549493036112371767),(1319,491579),(1320,483357),(1321,105557411676212),(1322,69827176046639),(1323,696387),(1324,140200686092464),(1325,90716688924680),(1326,262470492148165809933201719312),(1327,58830852235300),(1328,3837386676580274069542),(1329,247725470584791078),(1330,47832447107091),(1331,401453),(1332,57181383336013),(1333,532539),(1334,212945636320753039272520499204),(1335,57181383303245),(1336,1004420927289540672),(1337,468430992672219143),(1338,67075914219597),(1339,486445941273698340),(1340,3837386691975651647561),(1341,3837377684772437008389),(1342,11732696752056584101934),(1343,9445881511203122577584),(1344,486445941273698372),(1345,722988418703555089213396664324),(1346,8523702366),(1347,69826371149918),(1348,69825297129531),(1349,1153061707843354814),(1350,10662790090035141468204),(1351,7248289851),(1352,1148544913740849353),(1353,572024229395554336),(1354,69823350923296),(1355,1004420926618452022),(1356,3837359659931050491912),(1357,108312969494662),(1358,57177154953221),(1359,19949194611137382822494212),(1360,4990047236500344315685013342699654),(1361,1148524020603781296),(1362,55529968205861),(1363,572024229395554366),(1364,144294679154210597108698960016868626284550),(1365,113811265822860),(1366,127008023109777),(1367,5704917069),(1368,4295409716),(1369,269902968788186869195566759980),(1370,269902968788186869195566759997),(1371,33551602663459632861003820),(1372,745532),(1373,1819512527936503857),(1374,571992890025566240),(1375,9076843046387410460847),(1376,981902380337037398),(1377,6778626108),(1378,38085074311363111413989420),(1379,1148544913472413897),(1380,53331481927712),(1381,35737819275296),(1382,35738087776288),(1383,9408947493957323702462),(1384,292768064599228445),(1385,14160666692),(1386,21103644601263457654040081686669410348),(1387,6107603012),(1388,77078097852481246535712930),(1389,1153061708313116865),(1390,3837314627233714348040),(1391,17614360255194815450199068847160786983),(1392,8187945037),(1393,56631627472951),(1394,9445881510651621875888),(1395,10773348927599706152964),(1396,1117012568382709880),(1397,13892722828),(1398,69825297129527),(1399,468400752679780359),(1400,140204444541150),(1401,8187813917),(1402,122408425186410819356295234),(1403,119688342092277903713206338),(1404,572024777003687974),(1405,436900846203641888),(1406,34088820334630),(1407,1004420928631717972),(1408,77078245480477032680317118),(1409,1053948428160475298),(1410,1108007568553951303),(1411,884827),(1412,120409140994188),(1413,74357498236005667501949062),(1414,14315123789751604518916),(1415,468430989786742820),(1416,74357498236005667501957255),(1417,8523726942),(1418,5192928282312582782919344987062417),(1419,990904630581108881),(1420,114360954527884),(1421,1153061709118619823),(1422,3837359659931050475552),(1423,981901280825409620),(1424,57177826041861),(1425,32946918275626545650696196),(1426,269901154846019095143719149629),(1427,490950090522583125),(1428,463906499438460975),(1429,463901001544548359),(1430,468430992672694351),(1431,1765480330611507246),(1432,77077654891907956163715217),(1433,9408947490108965724358),(1434,631423777164660349730556444710),(1435,53331682893841),(1436,9408961004756541432034),(1437,67077457584181),(1438,122601385640006),(1439,1044961020786016365),(1440,9445777926760882086064),(1441,104465349951633),(1442,980480550969046753614878007362),(1443,14966071376),(1444,53331213131793),(1445,936845491127427217),(1446,1098999270056042692),(1447,3837386689776091471910),(1448,9003056068993060610221),(1449,9003074085041173471396),(1450,10219973647878851231810),(1451,685850821877394178768682688578),(1452,463922444504834121),(1453,819746951134281862),(1454,140204444541157),(1455,126455716831366),(1456,53332421566496),(1457,35738154803232),(1458,4362444832),(1459,52232909922324),(1460,77078245480481981489201327),(1461,122059683774639),(1462,56628540227606),(1463,981897982155816976),(1464,8523358237),(1465,8117432182528248357004),(1466,1648386740299874343),(1467,215421516141055859897210675204),(1468,1153061707239112879),(1469,144296838723723621971026709771024144056324),(1470,96216999379084),(1471,549493036112338997),(1472,7181320242),(1473,1148555359906676919),(1474,1153061707440578750),(1475,130304208838788),(1476,9408911461862038323398),(1477,589329584920792348176835461254),(1478,1153061708313141438),(1479,140754602811582),(1480,9445881511201511907504),(1481,292768064196575261),(1482,1148544912062988454),(1483,215427259202867405325123100695),(1484,12281798720),(1485,1076417492459208774),(1486,572010484829003831),(1487,2576128490155799620174094440783916),(1488,8781695141207319584934),(1489,46732935602205),(1490,571992890495352854),(1491,35737685082148),(1492,73753182904656193364852908),(1493,936861434247356561),(1494,112711754293393),(1495,1153045214564819101),(1496,2597141),(1497,436884902144081949),(1498,15089819494550180372486),(1499,117110136324243),(1500,10256777048639016419346),(1501,136352328220727),(1502,8187715629),(1503,262472608248006018794751754256),(1504,14295171158),(1505,4026900517),(1506,3557179437),(1507,391858251249369095),(1508,12027736547755672788998),(1509,69826371084375),(1510,123315119627687931564097602),(1511,15053002574194771812358),(1512,490949537008222216),(1513,2576128491667288936085707345477676),(1514,4464566973385440542788),(1515,46733808115741),(1516,16710811732),(1517,243207025469734916),(1518,91268995670087),(1519,1148544913942175945),(1520,1031448573777617060),(1521,4021858626415561875526),(1522,262463237744553761983627837444),(1523,1153061705090981983),(1524,1130538761300140230),(1525,77078097870495646521802942),(1526,69826371133527),(1527,141570758379520594547697591017681451008004),(1528,1652857348336697348),(1529,1071984268623061157),(1530,21763099804354644795244548),(1531,136905774579814),(1532,1008926177124515936),(1533,262470492037476332790507159556),(1534,2150158271677700505475193753354244),(1535,14905446628855973863456),(1536,3837359664329499680836),(1537,4058752127205888016406),(1538,572013781216305199),(1539,55528894382100),(1540,116010960257179),(1541,139650056814612),(1542,572004986935435337),(1543,2028486098790218399601680219283477),(1544,19949194611138482535448580),(1545,119687567288493311217205314),(1546,1648378493358686257),(1547,46733271146525),(1548,5172633493308538258687149508755618),(1549,17614096571487847391846150224063021060),(1550,262470492369558262365773381661),(1551,468429893161000965),(1552,9076870067985174806567),(1553,69825498636350),(1554,3959857188),(1555,14905446626656480772140),(1556,9076870067985376362662),(1557,123158255108150),(1558,108862792409223),(1559,9076870068535266394247),(1560,46734747279365),(1561,2150187984958800258232302042628102),(1562,9076838537839242788999),(1563,90713736257586),(1564,4685909891720541708343),(1565,468430989786742792),(1566,56629010030645),(1567,69825297096763),(1568,572024229798330447),(1569,1108020213407473862),(1570,140203236565190),(1571,252563344724350999821138575364),(1572,262474119626695511910847709250),(1573,139646432968758),(1574,468429893160902701),(1575,1148522370866495654),(1576,468414496642482193),(1577,549493036447842323),(1578,17614380493029811979157803170913107972),(1579,7248240669),(1580,122058542735495),(1581,17614380569786325987261424743542210564),(1582,144297005627689583394856541615223612686340),(1583,243207025671061508),(1584,262474420603564631530274086916),(1585,76774980796219570812993671),(1586,8707908163813708046500),(1587,51682885673014),(1588,144294679154188313281223648958407906746374),(1589,4685941425713019625527),(1590,262470492037476332793661726766),(1591,468430990793490487),(1592,3837386693624247951413),(1593,637594479597017396035475314202270883803373999137776254980),(1594,980480551485424971743001673764),(1595,572024229798355023),(1596,3173137230899041058820),(1597,25994340339658275512434692),(1598,55531444805705),(1599,572013783632502857),(1600,1643872141999194156),(1601,262463238002862224959869075460),(1602,468429890946179080),(1603,117110270566547),(1604,468429893161099269),(1605,544992186539368455),(1606,2150098843603716468584701136879620),(1607,2576170584953281332432423753203756),(1608,36907332031728689684397142111556377257786103349252),(1609,7248240693),(1610,468404601037905956),(1611,14905541226988472623148),(1612,982955826473932655269106728983),(1613,46732935602181),(1614,67076048461901),(1615,1000375239309907264132279083044),(1617,1040435979809603750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1144650c3c50c99 0x7ac36d4ca5944a 0x10cc1248ca4994f 0x316c6394ca9801a) (w 0x92c15082b318aa 0x2e04648812f1952 0x1aec34284330456 0x31ce064800d0cfe)) (q (w 0x4bc1f58c5517dd 0x311c5e480690542 0xd041258c9f178a 0x2e5c639814b038a) (w 0x1a5c35d88c30192 0x1a2433f86850e2a 0x10cc1158b811936 0x1a606b80d5001a))) (q (q (w 0x4be3f68275103d 0x96c12e81f70db5 0x16ac1ba41c58462 0x98414285ea83ef) (w 0x14544b088e684bb 0x3fa142c43308a2 0x8c414082610506 0x5bc5fa80990426)) (q (w 0xe741e38c471012 0x266006867f0f7e 0x10cc55c863501f1 0x5bc15b8a8281f3) (w 0x2641ce8175194a 0x292c07c8c1d0f7e 0x1a446181b908a2 0x1a2438a843308ca)))) (q (q (q (w 0x3406a86850d96 0x26663388ab01ae 0x97c16982cf1145 0x1eec33f8285072e) (w 0x35400680d71496 0x982142c1b91156 0x7ac28e83c7931a 0x2aec3718c5502ce)) (q (w 0x29441428a670426 0x2643dd84511496 0x340dc867f0d0a 0x1a446180d701aa) (w 0x319c455843308ca 0x1a621988c31862 0x10cc232838708a1 0x2ed41e083ba8133))) (q (q (w 0x114c22884fb0196 0x22ac232804b0132 0x266034800d0866 0xa16025803318bd) (w 0x202427e812517e9 0x343df839d0782 0x12c0dc8285070e 0x2b422884650066)) (q (w 0x230c03484331156 0xcc0d940998132 0x10cc455845108ca 0xa8455c41b3801a) (w 0xf845e48c5b0752 0x20f449e84fb0b26 0x2ed406187150682 0x119402584530196))))) (q (q (q (q (w 0x10cc0a588ab14be 0x6e604c8069001a 0x13ec1a180f917f9 0xd0452584510366) (w 0x22ac05684650096 0x264034800d0866 0x612034c1b91186 0x16b4627804f809e)) (q (w 0x198c33286030b6a 0xd9c55440998c42 0x101c33440f9866a 0x26409041b38242) (w 0x11c33d40998602 0x12402181988373 0x129a0dcc1b908d2 0xac412842858072))) (q (q (w 0x8b462d4387828a 0x15040fa85aa8777 0x303c005816f187a 0xe8424a83b70bd6) (w 0x10cc1158b81074a 0x194c2a0400b8eae 0x1ea21f5c16f187a 0x994131816f0ca2)) (q (w 0x13f62d689da894f 0x1abc02c8abb15dd 0x1a0a328c9390e2e 0x16540cd8741041a) (w 0xf9c23480430092 0x5ac2a046518ca2 0x23b430584688cf7 0x178c32583c50f7e)))) (q (q (q (w 0x6e433e86cf048a 0x30c0658433048e 0x230c2198451001a 0x1a5e1e285948c17) (w 0xaa45e286cf8c9a 0x12542f547a98e92 0x11a407c8c0f1013 0x30c065800d11da)) (q (w 0x30a207cc4331702 0x228e30e85130b5a 0x9241508c5d188d 0xe744768ca508d2) (w 0x2ed438480f9068e 0x2e0406180cb001a 0x3e646184330c16 0x2ae432683c50ca1))) (q (q (w 0x1932328c43314d6 0x1c1c3a388e78b2a 0x11a40218391068e 0x344f183e707c6) (w 0x9240a28b810196 0x2ae465084330372 0x3e40dc8249120a 0x1a446184330c16)) (q (w 0x19341e28ab292c3 0x9244b084c70986 0x3407c81b9028a 0x1a43058b811186) (w 0x36423440f98866 0x4c1d486ad07ce 0x32c0068433176a 0x1641c7460b8186)))))) (q (q (q (q (q (w 0x3e422846ad86ce 0x164c1dd40f98866 0x311c28781a90bd6 0x24f41d2849508d2) (w 0x32c061860b11da 0x29a452f81b91186 0x3421980f90296 0x5bc2a040f980d2)) (q (w 0x30c342800a8777 0x230c5da888f1936 0x10cc1158b81178e 0x84c64a86de8017) (w 0x193409582490542 0xf041e28503178a 0x8ac00683a909a6 0x514473460b8e6a))) (q (q (w 0x239e1ce822b0496 0x59c4a181eb032d 0x239c12482b30dbe 0xeec09885eb0c6e) (w 0x2c30583e707da 0x223c35b84510f52 0x19e4342867f0e92 0x3446180c3176a)) (q (w 0x2e0464d895900d2 0x3e4219822b178e 0x25440f589428017 0xacc34286df02ce) (w 0x23c412580c30542 0x2e045e3800b0296 0x10cc07c822b1936 0xe24391400b801a)))) (q (q (q (w 0x8d207cc46913e6 0x9bc40342358d96 0x1c1c365460b8fda 0x1241c88821068e) (w 0xf9c1f184690086 0x12423447238002 0x1b2c1b380591042 0x439187171272)) (q (w 0x239e13887da8f53 0x1b4c07c49618fb2 0x11a207cc0ad0d96 0x3421988ed0f8a) (w 0x1f163df86d38066 0x1ea438b80f90da5 0x342198033066a 0xcc006893901f3))) (q (q (w 0x2a0e2d083ba91db 0x225444688a31141 0x2bbe2b685269553 0x662515c0d51455) (w 0x29943448035005a 0x1fcc45187ea972f 0x11c4104bc98fd2 0x11a25fec16d17df)) (q (w 0x19f406b816d17de 0x18a413e4bef8d8a 0x1c2c0b78372981f 0x1b343808bfd172e) (w 0xe841d383b7068e 0x179c48e8664874f 0x5bc1dd853f0b42 0x99c0b68688923b))))) (q (q (q (q (w 0x1fbe16a8a2b0fde 0x30542c485850cad 0x1a141cb820d0422 0x1fbc06b8b770cfe) (w 0x10cc0198bef0e9a 0xb5451584cf001a 0x59445145898a8e 0x144c57747ef94ca)) (q (w 0x6fe01e81be95df 0x2642174c03d05d1 0xf415d4991807a 0x287e01e8a1e8577) (w 0x288a17cc03d05f1 0xf400d4a23807a 0x86601e82188037 0x8a00fc03d003d))) (q (q (w 0xf456c4023807a 0x2c0e01e8b0295b3 0xbaa58ac03d1629 0xf459842eb807a) (w 0x77e01e81de9663 0x97201ec03d1831 0x29f42f5425d8462 0x179c0fa826094fb)) (q (w 0x5bc1dd853f0b56 0x49c3bd83a897fb 0xcc0068a9f0d12 0x2c453e8a2a8ef7) (w 0xcc5cb868902ce 0x3c3d48a7d8dfa 0x132426383a91826 0x2f3c2344b978986)))) (q (q (q (w 0x3ec5e38b7714fa 0x193428185e30bbe 0xf0419a83c5193a 0x131c006800b0866) (w 0x2e5c01980690992 0x3400580690866 0x7245184b979496 0x1b5415c819f14ce)) (q (w 0xdcc38687150dde 0x1b560068c1108d2 0x1bbe35186c902a5 0x240dc80cd0392) (w 0x140c31b80fb0daa 0xf041e28c9d0c9a 0x292c5cb80f911da 0x130c263800b0866))) (q (q (w 0x54a36ac03300d2 0x1b542284a318396 0x315c36c46d58866 0x1d242f580cd0b2a) (w 0x1b240e181330d4a 0x66c36186cb0d9a 0x16423480491042 0x1b660dc800906ce)) (q (w 0x1c1c09982350bd5 0xcc36c83470e02 0x23b211ac1b90012 0x1c8c11a8585092a) (w 0x8d600580690866 0x11a42f5838912f9 0x10cc36980ad0162 0x17aa369c0330016))))))) (q (q (q (q (q (q (w 0xd1c05887010266 0x23b424a86d3144a 0x3400580690866 0xe62099c2350066) (w 0x1a411a813318be 0x10cc00580330c16 0x12402188208267 0x6e4573817508d2)) (q (w 0x317c1b98468846b 0x1cbc3628711046a 0xf144b884d30e5a 0x4cc1ce83a1066a) (w 0xcc00580690866 0x1f5c45187c68267 0x4ca1ccc13d0f86 0x1b4e21984510daa))) (q (q (w 0x1ea42348367074d 0x2c034843301ae 0x19b458a46d9801a 0x18742d6856d085a) (w 0x206c412881d0ece 0x7342ca47078732 0x1a424a86451572 0x1b6434487490752)) (q (w 0x19c4545497d801a 0x9d43f987eb05ea 0x2b74030848f0e0e 0x133c39187bf070a) (w 0x117422680c112fa 0x3400586290866 0xcc36980690982 0x9fc2ca864a8e0f)))) (q (q (q (w 0x1bf43a282e30346 0x12542f58131001e 0x7345cf497d93c6 0x25f4266890512e2) (w 0x2c45328a2b02ce 0x11a41f386d9153e 0x1a4219870716ee 0x1b4c36a800d0016)) (q (w 0x29f236cca4b0066 0x1b1409a8711046a 0x134c396872f0e6a 0xcd41e289710066) (w 0x10cc36c839d0742 0x1b54006800b00d2 0x228c44041358da6 0x10cc09a8450846b))) (q (q (w 0x1b4e31b8a4c826b 0x191432482b70b29 0x27cc3a08a730bbe 0xea449c86dd0d12) (w 0x140c07d864c8dab 0x30436a83c1078a 0x1a426184c7001a 0x1b5621984510066)) (q (w 0x1f6c3f9866f0131 0xdbc3648ae68133 0x33454f86a30372 0xdbe006800b0866) (w 0x50c364c20b032d 0x227c04c87d88db3 0xcc36a836f124e 0x2c2198451025e))))) (q (q (q (q (w 0x1a426481350982 0x1c8c62f84688133 0x2ac236ac39d07ce 0xfb45fe47078016) (w 0xe9c26947238776 0x26439183e706ca 0x223c5f7874d0e5a 0x2a7422880690d12)) (q (w 0x29944f4800b001a 0x10cc383813502de 0x266461800b025e 0x1d7209ac8fd0fcd) (w 0x5ac0ba43a78036 0x1a3436b870b02eb 0x317c03184690d1e 0x1a3e0dc8197033a))) (q (q (w 0x18c23481750335 0x1a940668009015a 0x1b2c38586830d26 0xc3c34781530d86) (w 0x19340938129055a 0x3e41e083c50a06 0x130c263800b11da 0x2645358a4b00d2)) (q (w 0x3e621984510066 0xabc3bd8b650ca1 0x3400580c1024e 0x292c03484c3098e) (w 0x10cc22880330132 0x1946493836e82eb 0x28ac133816d0ef5 0x674518864c8d1f)))) (q (q (q (w 0x1b1c55d8389055a 0x304c38b89390d5e 0x1a4e53584c3098e 0xf14281830b0c99) (w 0x1a3c16986930782 0x3e40ba8b7708d2 0x130c2288a4b0066 0x2c0348433098e)) (q (w 0x1f1207cc099001a 0x2ae432683c50f52 0x31c157860b08a2 0x2c03484330182) (w 0x65a0bac099001a 0xab436b815302d6 0xf143628abb0c9a 0x134c4f1872d0e62))) (q (q (w 0x3400580690266 0x11440198a6b01f2 0x332347c4330132 0x1a4e00481b90dde) (w 0x1b84518820d032d 0x17ac1db85390d9a 0x2c4249846913e6 0xe8424a8b07015a)) (q (w 0x1a4099868f06de 0x5d407c800d0016 0x264228803314d6 0x114401986d50866) (w 0x4ce00580690866 0x5d623483e713c5 0x4ce005860b0265 0x28c41cb825f032d)))))) (q (q (q (q (q (w 0x1a1423486c31576 0x134c5e383e70cf2 0x1924326872d0bc6 0x29441578bef1572) (w 0x1a421980c1018e 0x3e404c800d0016 0x2024269436f8266 0x6ac36d872f001e)) (q (w 0x2a7c0588a6502ce 0x2ddc23483e70d26 0xf144f143b7801a 0xedc1568ab90c9a) (w 0xf9c3288a6b01f2 0x11440198b7708d2 0x4cc006836f0016 0x292c03484330132))) (q (q (w 0x10cc476845081f3 0x1a426784cd0016 0x182c07c8633193a 0x162422841338016) (w 0x1a421980f90266 0x1b7a04cc0990016 0x26422940f985a6 0x16b45c440998866)) (q (w 0x66c02184688267 0x2b7c39b86ae86df 0x304423483e71866 0x18dc28e85930372) (w 0x1a455c86490c9a 0x24f4534800d0016 0x26421984510686 0x17ac0588a9e876f)))) (q (q (q (w 0x2c1c28e85170372 0x5d2269c00d092a 0x7bc50a4175815a 0x1a0c522453983e2) (w 0x7d44e580628b13 0x240b58a070336 0xab406682690dc2 0xedc34886a11576)) (q (w 0x1c5c49e8a6b0686 0x11444618c130752 0x1a421984c70986 0x264534800d0016) (w 0x5d6006817484d3 0x2aec1f3816906dd 0x1a7c35286dd0d06 0xdbe00680cd153e))) (q (q (w 0x5d43198a2d12e1 0xab4269836f0162 0x114453583b70686 0x2c03484331186) (w 0x5d6134809914d2 0x7bc36d42698e0e 0x315433f8397032e 0x31c28e85930372)) (q (w 0x24f4228864d0182 0x9a41578a511186 0x1c1c04c800d0866 0x192a134c00b0c16) (w 0x29f4171851704fe 0x162c24a84cd0dfa 0x28ac0b3816f1866 0x29a4006800914ca))))) (q (q (q (q (w 0x9a4228893d08a6 0x1a41f384330132 0x51c653819a86df 0x6e4023823104ce) (w 0x2a7c3508bc702da 0x2ddc234836f019a 0x10cc22984510686 0x264134800d0016)) (q (w 0xe5e2f1864686df 0x1b4c1dbcc5518e9 0x3433f85170b26 0x3433f83b6892b) (w 0x177c15b864a876f 0x125462b8521076e 0x2c1c38d43b78372 0x3433f8a690a3a))) (q (q (w 0x114c06080c7076e 0x10cc1b7893d08a2 0xf1a24ac2690132 0x3ec07e809d03d6) (w 0x12541f183ef0c9a 0x3433f86db02ce 0x1464369814700d2 0x30406383b70a3a)) (q (w 0x10cc228893d08a6 0x1a604c826906de 0x1474034898d178d 0x114406080c7076e) (w 0x10cc1b78453127a 0x2c097809904d2 0xabc55283b68017 0x11440ba80c1018e)))) (q (q (q (w 0x9a42198453127a 0x2e525800b0132 0x6c011801f0eb1 0x2661158bc680d3) (w 0x276011801f074d 0x2de2097c0430721 0xc0c0df41758606 0x178c61b852a84d3)) (q (w 0x19321b7c6490b1e 0x1ac01f43a78b26 0xfbe2f1824a876f 0x1b7a24ac6e10261) (w 0x192214cc299054a 0x134e28e83ef87de 0x14664628b75026d 0x2da22c5c36708d1))) (q (q (w 0x162a305c61d0606 0x21c050458b81ae 0xbf417b81be8c97 0x17d62fa89ea85fb) (w 0x194627584f31471 0x1c7a347c0e70235 0x18d424b46918096 0x13ac2798bf88d27)) (q (w 0x1b5614b89328d8b 0xc5a377c33d1835 0x7d42d446fd8386 0x1c2e0e5824a8e0f) (w 0x1c7e17e8979037d 0x1542391ca550621 0x7342c4472d9542 0x153239ac1f50e5f)))))))) (q (q (q (q (q (q (q (w 0x12b43d847378b62 0x6fc4b5892c8ef7 0x1f1609489868f53 0x1ec2404c4e30f61) (w 0xf0c1c6488f89d6 0x23b60fd8120913f 0x11aa47ec12909fd 0x12cc011492786d6)) (q (w 0x39c3d8492d895a 0xe9e15683a69267 0x24c24bec077007d 0x12cc3bd49318816) (w 0x165c1a5852a8ef7 0x223e279888e930f 0x2e9239bc1fd0e6d 0xb5c39149e38456))) (q (q (w 0x27a62d085428e47 0x2112512c36717f5 0x17e42964845806a 0x4a420c4a2d8bda) (w 0x1da616787689473 0x994522c1ef148d 0x29f66408594949b 0x2292550c2fb12f1)) (q (w 0x24144524aa5921e 0x2b7e21185dc95bb 0x27a2573c0e70215 0x5945ee49e986be) (w 0x24ce499811c962b 0x2da616782d317c9 0x3e25bac3810aa9 0x105c1c840f9859e)))) (q (q (q (w 0x2e96064879e972f 0x1192298c1490a61 0x1441c043eb87d6 0x100c2038946979f) (w 0x105c4ff44038b76 0x15cc2bb888a8b77 0x9ec13987f493ff 0x143c0a5852097bb)) (q (w 0xffe1ff8b0a97df 0x1bba10cc219063d 0xe1c3d546ef8646 0x2c2e0b38a468f57) (w 0x6fa5fdc27b103d 0x35c2334bfd811a 0xd3c0ad852c9833 0x306e2d085d4869f))) (q (q (w 0x31c260ec5670fd1 0x7c39e4c298ac6 0x1b22618c0230036 0x16bc51e46c982ca) (w 0x8744e94c378b5a 0xe7e2d7839e93a7 0x29da5f7c55d17dd 0x107404e4a778aba)) (q (w 0x18e0948062883b 0x311e5d481d10a51 0x9a24f4c16513d1 0x21c5be426985f6) (w 0x2d4e2b68b5285f7 0xa62280c40f0a01 0x9cc40042998d0a 0x13ac2798c3096fb))))) (q (q (q (q (w 0x315611686ae989f 0xf722dcc5b90dd5 0xc2c27f46eb80e6 0x2ec252844a98af) (w 0x112e02c819a8177 0x244046820716e9 0x12962738a0a840f 0x1c824c3c579130d)) (q (w 0x18441a747218aba 0x282e3128abe869f 0x210a1cfc575073d 0x3454f4843864e) (w 0x1efe19187be953f 0xf255fc5611875 0x345fa403d8c42 0x2fd60068c1096eb))) (q (q (w 0x1ea2420c3251081 0x159c0cb47a99322 0xc8e19189389823 0x100a49cc3251865) (w 0x7fc10344038b6e 0x81e0b987d483ff 0x31a2160c2f50581 0x2a144bf47d586ce)) (q (w 0x24be2ad892e92ff 0x305a420c0471081 0x19bc1604c33856a 0xc9619287d48583) (w 0x1f562fb860304d5 0x1c7a404c4db1011 0x47238fc2fd1406 0x5342884a0381ce)))) (q (q (q (w 0x7f445143438686 0x15bc2db8b388a23 0x128c0854b398a26 0x23b647689468947) (w 0x226a285c8090a15 0x27a432d4c5b8ac2 0x11b6264891f08da 0xe561ca83cb06b1)) (q (w 0x196e3e185590f8d 0x5043eb85ad13f5 0x1c4c1b949e9827a 0x27ee22189bc8e27) (w 0x2af20bcc04502f1 0x2aec18a4abd841a 0x319e044812098bb 0x31a62898571122d))) (q (q (w 0x484638c3f7014d 0x7ec0df4c738112 0xa6c15586de98eb 0x10e431c84968537) (w 0xac436f4639899a 0xf2c1ad4c81853e 0x3256116824c9923 0xa9615286fd04a1)) (q (w 0x11b237ec3bf0d5d 0x672236c4c91162 0x8c1954c9f842a 0xd5c1a883bd003e) (w 0xe4419b8a24994b 0x5140024a258726 0x1612c80070456 0x33a653c43908cd)))))) (q (q (q (q (q (w 0x32a600686790d3e 0x32ae65480310495 0x119a18ec43b0639 0x32b66548c5f0876) (w 0x32be16d81671285 0xdf42aa840700a9 0x32ce04280a29963 0xc7425381ef0dc1)) (q (w 0x10ec06a8a651456 0x72411585530a62 0x8ac51d88f11206 0x32d60d8807e894f) (w 0x1a1265bc2711031 0x320405f8cb9818a 0x32ee115836c9903 0x1eda65ec27b1049))) (q (q (w 0x8bc1a24cbf818a 0x21c104434584a2 0x33061158b6c8413 0x15542ba83fd0701) (w 0x7409e814113d2 0x33161b688909987 0x23ba663c5e508c9 0x24440904cc98ac6)) (q (w 0x24460438c730232 0x332e0a585690339 0x27da3d9c4170f65 0x15a460f44d989b2) (w 0x333621c88a6983f 0xcba5c7c2f5171d 0x27841f54ccf877a 0xfae0b783650ad6)))) (q (q (q (w 0xbe2333c16f0ccd 0xb6436f49e183ae 0x334e20886e899a3 0x1fec66ac2711025) (w 0x2b2c14d8bfe99af 0x2ffe0308c9e8537 0x2dea568c2d115a1 0x5943ea4c9f953a)) (q (w 0x336e10e81be99b3 0x28ec0b78a651951 0x5bc4818a9d0456 0x337e18e8ca899bb) (w 0x1daa670c1ab0df1 0xd160a5836d068a 0x1952155c2ab16c5 0x178445887078e0e))) (q (q (w 0x119c025893896c7 0x19e4380493988ca 0x252e4a587e099c7 0x20fa655ccab1205) (w 0x24bc44a483f81aa 0x7c45974ce58b02 0x33944978a0d0dd2 0xe340168348965f)) (q (w 0x17fc2aa4ce58722 0x32ae1158caa99cf 0x33a63f5855f0fc1 0x22dc5edc43b17b5) (w 0x11044cc4ceb914e 0xbb617689f29333 0x1b6c342883f1655 0x1502676c2cf01f2))))) (q (q (q (q (w 0x23e2677c9d104be 0x14c1c04cf18bbe 0xda679c54b0a9a 0x15943da4037829a) (w 0x2b46544cf58f86 0x33e64f3838e99ef 0xdb267dc27b1025 0x202a67ecc071902)) (q (w 0xb6432c4cff84e2 0x127c25b463b8c76 0x4241e685091a03 0x6fa681c0a9021e) (w 0x18fc505854b12ca 0xbac4ed85ff0c7a 0xbbe177866f0b5a 0x18fe446814b14bd))) (q (q (w 0x1fb24b2c5610a75 0x15fc137827110b6 0xa4a42dc8070b0a 0x158429e42938252) (w 0x284a505c5830b02 0x246c2294a138b5e 0x297e01581969237 0x250c646c1671919)) (q (w 0x141254d058c6e 0xf240324d078456 0x2cb41f18cc68793 0x281e0b98a06965b) (w 0x27aa2fac5ef0be9 0x1152663c5f70bfa 0x156c5404d09867a 0xcec540455b8676)))) (q (q (q (w 0x5a452a819a9503 0xfd400f838282d3 0x3436212809c9a17 0x343e15782b7148d) (w 0x2e224ccc4af1331 0x152a5c4c5b706f6 0x344630b85130ade 0x344e62280531145)) (q (w 0x265a656ccdf1959 0x8fc05e4c6d98da 0x6bc1644cdf888e 0x2c40b41bb8376) (w 0x6942d08bec8593 0x345e2608b129a2b 0xde409e81410aa1 0x27268cc7bd0c46))) (q (q (w 0x25d268dc4ed09ce 0x15dc306852d170e 0x1c3412e86d6970f 0x65a12ec3711086) (w 0x1c360a38a77038e 0x1d3413282310dad 0x2c12e85ab14e6 0x50409e89f884bb)) (q (w 0x29de154893693f3 0x6400e89a10eb9 0x1d0c13987530042 0x8400c801d04f2) (w 0x121c1ac4d1d8fa6 0x14a41ea8019091a 0x183409d85770a5a 0x1f4c68e87c30282))))))) (q (q (q (q (q (q (w 0x1d4c16a89e887ab 0x4fc01082cd04d6 0x4f4311801d0032 0x168450a89e89a3b) (w 0x4f40a086230a9a 0x28541cc4d1d9a3a 0x347668e87c69a3f 0x50409e801d0e59)) (q (w 0x348624187c08e5b 0x28b467a4d2388da 0x1ee41d5800b06b2 0x28542d08d231716) (w 0x18943eb875305aa 0x34743de872d0c3a 0x1d0c0a0813d0276 0x8400e80190f8e))) (q (q (w 0x22a42648d208e5b 0x842ab800b0e7e 0x95a516c01d0032 0xa5c15487a30c26) (w 0x6439f813b027e 0xe625c5c01d0042 0x9840f486af0a3e 0xc440e38b830ea6)) (q (w 0x177c31a8669059a 0x192432685e30c62 0x18743e687af14d6 0x6400e80210e96) (w 0x20ec3a94cf58f8e 0x6409f8021059e 0x33d268ec13d003a 0x1d2c30e855507fa)))) (q (q (q (w 0x2e2c3e38141027a 0x2c00c8021003a 0x1d4a67ac3df0aae 0x328e16682d51946) (w 0x4f409f8cf5145a 0x1d0c396873d0f8e 0x28b600e80190042 0x155430e89050fad)) (q (w 0x2c5c58a2d0702 0x1d0c0a0813d0f7a 0x8400e80190f8e 0x1cfa516c72d0aae) (w 0x8400c8cf588ea 0x2c7426b4d21803a 0xcec63e84ff0e62 0x124c1cc830b01f2))) (q (q (w 0x18c423c87c10c92 0xb543a584f10cd2 0x4fc166826b0ea6 0x1d0c22e87cd027a) (w 0x28b43e386231a42 0x6439e872d0aae 0x210a58ec021003a 0xe3402f8059081a)) (q (w 0xcec534897b127a 0x34841af87cd0732 0x1cf451687c713f2 0x155c010801d0032) (w 0x11e43e04d238e5a 0x1342691ca2d1a46 0x16442144d191a6 0x29a44bd893d00be))))) (q (q (q (q (w 0x1e8c12b86110e76 0xfb448282970552 0x4fc6918a151152 0xd7c3a187cd0276) (w 0x28b43e389f91a42 0x6439e872d0aae 0x234e58e8021003a 0xb3416a826b0ea5)) (q (w 0x15142d687d7142a 0x4fc39688d30b42 0x640108743027a 0x27a22a2c7c7003a) (w 0x34640058b8b120a 0x84651472d8aea 0x4f400e8019027e 0x1cb42b38d1e91a7))) (q (q (w 0x234c4f44a2d8f8e 0x1d0c3968557145a 0x1f1c00e80190042 0x15d468c472d8a8a) (w 0x1cb62d0872c963b 0x24821bcc37913f1 0xc443238c150b22 0x133c2668c690e76)) (q (w 0x2c454873f1716 0x28b43e687af0276 0x7431987c711a6 0x24862ab80190042) (w 0x1d4c244846d0f81 0x234c490854d0c4a 0x4f400e80190042 0x1f1c1bc87bd0282)))) (q (q (q (w 0x18742ba854c86f3 0x151439683790e96 0x1d0c0a0813d0f8e 0xde600e80190042) (w 0x2a236c4850e7d 0x12143dc85458ac2 0x2c3dc472d86f2 0x50409d8c6491a7)) (q (w 0x2c5c589049243 0x6341c849f98abe 0x28b610585d70816 0xb9c53c825f116d) (w 0x1b5c3ab86f50b56 0x28b41888d1d0dc2 0xd943e6858f0b26 0x27e43a5800b1716))) (q (q (w 0x28340f885a10a1e 0x8400e855f125e 0x51c35742e78032 0x178431a846507da) (w 0xb9c323870f0a42 0x24bc506851f03e2 0xd943e687af0a1e 0xb9e2af800b1716)) (q (w 0x1f0c490858f0c99 0x2c5c5873f05ce 0x64010801d0abe 0x194c41d874a85cf) (w 0x17c3a9831119d6 0x4f409f816f031a 0x14bc199838f008a 0x4ec5c5864d0b1e)))))) (q (q (q (q (q (w 0x1cfc3e1860f0282 0xde42af83650016 0xf54396873d0e86 0x636010801d0032) (w 0x14ec387c5df0c91 0xd942af800b1716 0x634387853e8a77 0x2c5c583650a76)) (q (w 0xde4396873d0abe 0x64010874307aa 0x18d4597418d803a 0x15ea29dc5330c66) (w 0x1cf4173818d0a2a 0x6401087430e5a 0xde42998629003a 0x245c3da418d87aa))) (q (q (w 0x50409d85570abe 0x8467a875085cf 0x2fd2387c01d0032 0x177c019826514e6) (w 0x19244cb84530bc6 0x11e43a8472d932a 0x248611886ae922f 0x5bc0dd80f50e59)) (q (w 0x4fc12b82970ac2 0x63438783790276 0x643a987a307aa 0x9820ddc021003a) (w 0x19fc07c862b0162 0xda438d87171086 0x1f343d78c7d0a3e 0x1ed2058c1370a1e)))) (q (q (q (w 0x2b8c38680b108f6 0x1cec287816f1912 0x1d443a981bb0c22 0x7400c80210e86) (w 0x1e8c2b0818d0e1e 0x1e8c13783d506f2 0x20ec48787d68163 0x643a1813f027a)) (q (w 0x303a09ec021003a 0x4f609e813f8486 0x8ac06180cb14d9 0x196c4c387b4831b) (w 0x6ee299813b0abe 0xf521bcc3e70d5d 0x2faa058c0b1027a 0x4f630f8401080e))) (q (q (w 0xef4252847b0705 0x4f409043d5803a 0x8de0618236827b 0x1502203c4110d5d) (w 0x114a315c17706d2 0x1bbc387c0c3086e 0x194c262862b0b76 0x157c20b87cd09f6)) (q (w 0x2243b0847b0e7a 0x13bc09e81210fae 0xb3400e80190042 0xac419a86ae8e5b) (w 0x11ec48184570e7a 0xb6c07380250192 0x13a43eb811d05b2 0x1cb41de83d50922))))) (q (q (q (q (w 0x1ebc00e80190042 0xef616685330f9a 0x179421a88bf0d5d 0x72422987cd0f5e) (w 0x8ac481824f04fe 0x105c5a381208923 0x6401087610126 0x4aa049c1b5003a)) (q (w 0x13c427f87d7151a 0x2c418387cd0982 0x1cb621a8692836b 0x13fc09586b90dd2) (w 0x2c418387cd0f5e 0xda4097826493f3 0x13e435c867d02ee 0x89405441778256))) (q (q (w 0x27e40bb85030816 0x1cc0da811d01ba 0x1cf45e28093012a 0xeac166822b0f5e) (w 0x3243c080cb0186 0xef41df81bb0922 0x7401080190ea2 0x1f0a049c0b1060e)) (q (w 0x6ec0498667130e 0x1d443e6813b077a 0x24e00c801d0042 0x24c0bbc27b0fa5) (w 0x1d4405884790f82 0x30f400c801d0042 0x14cc173865a8127 0x50409d8be0836b)))) (q (q (q (w 0x1d440498cf48283 0x24e00e80190042 0x1b7c2ef88bf1a09 0x1f345e28a510c92) (w 0x2fc06286850456 0x943d782b51206 0x6d400e80190042 0xeec0fa8a468377)) (q (w 0x121439e836507d6 0x3d461e8bc519ba 0x840da87250376 0xc1c3e6801d0032) (w 0x6d622680b10456 0x1f4c0ddc27b0161 0x6d604981b505cf 0x6d43dc854502ed))) (q (q (w 0xe0a049c0b10126 0x9c43a9417787ea 0x640108093036b 0x114a049c0b1003a) (w 0x9d43d143bd932a 0x1ef2049c0b10126 0xf9c54343eb8a8a 0x168c0b783bb0a7a)) (q (w 0x9c43a980930923 0x2c413d88490ac2 0x196e00e80210032 0x5041ea83eb0f71) (w 0x4ec57187c3130e 0x212404983df0a66 0x2c4138875304f6 0x74010865b0e96))))))))) (q (q (q (q (q (q (q (q (w 0x17621f5c7b50032 0xf5411284270b2e 0x19bc03087510ec2 0xfb42f2839108ca) (w 0x14fc3e185a107ca 0xfac1b18ae30a82 0x5bc2b0865b0e96 0x9ec13888490ea6)) (q (w 0x84299809307be 0x24e058801d0032 0x15c463488d31a31 0x13c423743d58276) (w 0x196e038810887d7 0x78429781d913b9 0x199e309845a83c3 0x2d323c0c5e108d1))) (q (q (w 0x178449e47af8c26 0x1f3607c83148f73 0xdb23dcc7b90c89 0x15ac1c847d39232) (w 0x183c2c78b5291a7 0x2776242885e9233 0x316c426853f06ca 0x52c44989191136)) (q (w 0x19242ef884b1142 0x2fc32681cb0286 0x21bc1f78c0b018a 0x90c61982b514a2) (w 0x27e613c87f29233 0x2292516c37b1425 0x2bac3bf49f993f2 0x50c53b882494db)))) (q (q (q (w 0x2294139880d04f6 0x9c441249f993f2 0x2a1e23a886e94f3 0xfba26bc4d709f5) (w 0x1f3c27f4a8d856a 0x2cbe1508c8c8f9f 0x2b125a3cbf10b55 0xf8c20c4b4d83de)) (q (w 0x297220cc50309fe 0x12e428184c70786 0x192410a86350c9a 0xe1423f8889062e) (w 0x2976157884b1142 0x12e453583e30d5d 0x2e2e2818ac916c2 0x2e2c5f0c4831111))) (q (q (w 0x217c18b820d0422 0x212c45082af14ba 0x29764378a8710fa 0xeac03f842113a5) (w 0xb344e5877e80ff 0x13d451e812100e6 0x1d2c0df808d00fe 0x1f5c07180e701ca)) (q (w 0x95408681db1112 0x954162407f850a 0x42c087828b03b2 0x46a03fc30700fe) (w 0x1dfc0448aeb020a 0x140c51e84c1082e 0x1fc25a84af09fe 0x120c444848510be))))) (q (q (q (q (w 0x82c325877e811b 0x76418b8293037e 0x42c087828b052e 0x10543bf42c58fae) (w 0x79c04886af0146 0x1f4a325c84b1142 0x1fcc4498b8b8552 0x1fca5f8c15502b2)) (q (w 0x42414b82bd07de 0x192c5f881bf01ca 0x28f426184c70816 0x13fc5b28a6b0a06) (w 0x1f5c16284b5095e 0x2345f080390286 0x2a1c43e8a5d0f3e 0xbec3bf408d90de))) (q (q (w 0x7644448293037e 0x43c241828b052e 0xb1601c87d70216 0x222451e812914d9) (w 0xb1425884b5095e 0x1b2405342c58072 0x1d2c1fe83f700aa 0xa140828bb70236)) (q (w 0x121442f856b15d6 0x12bc3bf8a3d0112 0x222403f8129096a 0x2a1c16281430906) (w 0x1fe04689f910de 0x1fc3cf812717c1 0x98a03fc08d10de 0x2c540cc408d949a)))) (q (q (q (w 0x1dfc20b806111a6 0x1d2c51e808f1556 0x43c07180e7096a 0x7440ec879f0212) (w 0xa140ae856b1232 0x121413a885f0fe6 0x1fc41288890286 0x2a1c43e89f910de)) (q (w 0x29945858a2a820b 0x92c5e28a3b1952 0x203448c88f10456 0x9c13a82710fe6) (w 0x20940a188a1020a 0x2a1c43e89f900fe 0xd2203fc86f0906 0xabc09141058782))) (q (q (w 0xd5c1db4123842a 0x24440fc8c2c83a3 0x3442162c0851226 0xd5e2898bf7138a) (w 0x140a258c66d14fd 0x166c56f464b955e 0x125c07b86488d93 0x1c6c27f84390c6a)) (q (w 0x35c4b047d79826 0xd9e1b3846b0972 0xa5c15781a10fb5 0x19340e7806491a7) (w 0x1a6c07088d301fe 0x13e41d487f30d6a 0x19fc1b384c30992 0x1f5c5288b490ec6)))))) (q (q (q (q (q (w 0x1963ee87ed081a 0xbc35a80e10201 0x300429183a90062 0x27dc3f5402f867e) (w 0x131c3ed853b0cde 0x140c27d81270982 0x192070c6310fba 0xbe3f687dd005e)) (q (w 0x19608180af01fd 0xc7405a8c5f0201 0xf2403284f91022 0x1a6c01780030012) (w 0x38420687d70752 0x177c31a85910b26 0x1fcc52886490c9a 0x1f7441889051692))) (q (q (w 0xbe1c287e90fda 0x12641fb83cd0139 0x2be2d08b8c80cb 0x27205ac7bb0fc1) (w 0xf2c04e40e18842 0x40649e87e881ff 0x3432081c47d0fc9 0x18455f41cf883e)) (q (w 0x18544fa81a486cf 0x2ee05d8290834b 0xb02148c2311919 0x9ec3f843c989e2) (w 0xb6416d85888a77 0x1ad62c78c1a8d37 0x25a23ebc0e70139 0x14e2a5854d00a6)))) (q (q (q (w 0x204658989ed08c9 0x234e26484890fcd 0x35c1f482db112d 0x22ac2328b131152) (w 0x225e3f0843311a6 0x274179863d0cc1 0x1a5457285ad0302 0x2f2430e82eb1a26)) (q (w 0x9c43ec88970fe6 0x15843f087eb0a26 0x155c2b38c1d0ad6 0xbce29d87a30016) (w 0x1f9244bc4790fcd 0x1d8a469c2f308f6 0xbac11287eb06ce 0xd9e29d87a30416))) (q (q (w 0x1d8c5a483c90f05 0x1fcc30f87a3084e 0x125c0568b669233 0x1a0c36e86790506) (w 0x66436182070386 0xcf41c48821157e 0x5bc2b587ed0fba 0x2b433f428386c6)) (q (w 0x2b5c22a871b153a 0x17941b182610506 0x150431585e70bbe 0x1fac0b7853d1806) (w 0x165c2ec85a10b5a 0x15ac3f687dd0fd2 0x16b42bd4283877e 0x2a41ed85d90bba))))) (q (q (q (q (w 0x145419d85bb0ec6 0x1f9444b89190506 0x18a42b5836705e6 0x1f6446987e10a76) (w 0x1ad454042838fe6 0x1f843f5857b06ea 0xbfc3dc462b8a2a 0x27dc31e809d0842)) (q (w 0x16ec3b1862b0b5a 0x1f842b586290676 0x16b42b685d485ff 0x18f4685846e8c57) (w 0x187c32f88bb0bb2 0x2741af84a48d6b 0x1ad42d085b30a82 0x166431587eb02de))) (q (q (w 0x18ae68d87e10ad6 0x18ac3f482ff112d 0xd9c1418d1b15b2 0x1e8c3ec88d30fc2) (w 0x1f943f9861f0a76 0x2d02141c27105e6 0x39408442ff8846 0x1ad612080bc8c57)) (q (w 0x28b23dcc56b0fc1 0x165c57748218c46 0x2bba469cca51177 0x25863078919929a) (w 0x1f8a4b4c62708dd 0x11e424187e50016 0x27b609487da938b 0x102c2158b370ec5)))) (q (q (q (w 0x27e60258bf493eb 0x1f94516c47b0f71 0x29363f3840b0ce6 0x29466228d130701) (w 0xbca418cce91062 0x1d8c4a087db0cde 0x1f94418840b0856 0xed452687f3145a)) (q (w 0x1f8c1e687e7096e 0x73a179c7b90852 0x12ae17981cf8956 0x1f9a418c6730fe5) (w 0x1e0c3dc84ab13ea 0x1ee420e82f3095e 0x323413242f3879a 0x27da20ec5e9086e))) (q (q (w 0x27c08444ab8cde 0x127c48282970236 0x12dc1da842f00ca 0x1ee628483af079a) (w 0xe3419d8b5b1791 0x46c1af837f013e 0x127c2998b83094a 0x102c17987e30fc2)) (q (w 0x1fcc2d683b5085e 0x142425b849d0f72 0x11d423d8065079a 0x12ac09387da8f73) (w 0x27d6257849d0f06 0x108416089ed0ec5 0x18744fa809d0976 0x140c27d84c90fe6))))))) (q (q (q (q (q (q (w 0x1ee43f2800b0fc6 0xf34032840b0f46 0x1ee628487e705e6 0x46a4f6c1cf0fcd) (w 0x340a0bbc177010a 0x474101809f0576 0x127c03287a30236 0xf34210809d095e)) (q (w 0x11d41d749f5844a 0xa240844a2d89ee 0x1294101809f060a 0x5dc08d811d12d2) (w 0x127c24d8a2d13ea 0xf340328421013a 0x12da04fc7b908f6 0x27c21783b508ea))) (q (q (w 0x27e23d83cd09ee 0x27c0bbc5090fcd 0x80e16a869a813f 0x1d8c3c1899901c1) (w 0x102c2818129024e 0x1f9400587e3079a 0x4721dac2f3013e 0x19bc1fc809d093e)) (q (w 0x1f9c1da87db05ea 0x1f8c1e68065039e 0xbcc04f87e50016 0x1fcc33989ec839f) (w 0x1f9400587e3039e 0x27e20582f3013e 0x25043b1842b0169 0x5dc29d87db0816)))) (q (q (q (w 0x170c32f40b5813e 0x2d408141cf8c2a 0x14aa05ac09f0fe2 0x22b42e08433134e) (w 0x1fa423e8a230fca 0x121c3f183af016a 0x197c102849f0f46 0x12740e786150cc6)) (q (w 0x27c3f8817709ee 0x19cc3f2406580ca 0x102c03287f308fa 0x38404f87f102ee) (w 0x17443ed4065879a 0x2d604f81770a76 0x19605a80650ec5 0x20c205ac59915dd))) (q (q (w 0x1fc40bb840b0cd6 0x1fc40818065013e 0x29cc5954065813e 0x13a4277809c813f) (w 0x40e479852881c3 0x114c0bbc0330645 0x8c414341cf88a2 0xbdc11e826a840b)) (q (w 0x1e8c10e8223037e 0xc422a421d8c4e 0x1142135c153067a 0x15b44104287866a) (w 0xbde383865885e7 0xcf6265840d09f5 0x9fc32287351625 0xed631988a9120a))))) (q (q (q (q (w 0x2b62217c5cd0151 0x130c0e7449b8c3e 0x22fc32b41cf8866 0x1abc15682dc893b) (w 0x196458981f5187e 0x170638b86fb0c66 0x1f5a2e1c4af15cd 0x1746090811d0112)) (q (w 0x2a2a1e4c61f0791 0xb544e5469b8cde 0xec1eb83588e0f 0x1ee61f08b2c8e6b) (w 0x74e14481d318e9 0xbdc61f81f50ba5 0x18cc2668bcb1152 0xe041fe8b008513))) (q (q (w 0x2054157878e8ba7 0x20863088b508faf 0x20c6312837f1621 0x21843f289c30f21) (w 0x1fc44e1879c915b 0x27143f8494190da 0x1fc400587e4934f 0xfb432c49c38fc6)) (q (w 0x16543a086dd142a 0x183c1a680b48cb3 0x7ac1e186ae816b 0x29ac18b83130c9a) (w 0x9fc39749c596ca 0x11c02289ae8e5f 0x2b4456486ae808b 0xd5e2b78356935f)))) (q (q (q (w 0x27a24f6c5e90b15 0x157c1cc49f58aea 0x2e6c3344a2d8aca 0x227a526c6310bbe) (w 0x1b7c34289710672 0x191a19cc5a513be 0x71e1568311038e 0x118411885370da5)) (q (w 0x28ac17684cd0672 0x96400385811152 0xce2176c72506ca 0x194c18e88a70872) (w 0xd9439282ed05b2 0xbb612c80070b02 0xf942ca833f0719 0x2ada29bc5810e2e))) (q (q (w 0x1d2436f8537073a 0x1a144b885810dc2 0xce445482db0dbe 0x1c2c080d708c2) (w 0x2f8a19cc43b04b2 0x19fa329c9710786 0x1abc29b83e5025e 0x11ac23284390876)) (q (w 0x1b6c5e987491626 0x2c4a097c6df0dc2 0x1b4e454853783ea 0x1b1244fc66f171d) (w 0x14cc1ab46c589ca 0x284e2b68a1286af 0x269a17fc57905fd 0x15944bd49a78916)))))) (q (q (q (q (q (w 0xbbe31082ee92f7 0x1cba09ec4f30279 0x160455b472f8afe 0x29b62b083ba94bb) (w 0x3422386c55d0e19 0x340c64a818196 0xc9e193841c831b 0x271220eca850b81)) (q (w 0x10a425845c19496 0xccc1b78480938b 0x764087436f8552 0x5da142c28516e6) (w 0x5de22884531496 0x22ea542c58f15dd 0x2c9456b4a878696 0x10cc1d08ab9160e))) (q (q (w 0x6c1968c449517 0x28f651e8023003e 0x136255bc0530bad 0x5da26cc66d0c7a) (w 0x285a568cc9d0afa 0x2a2a56cc62105f2 0x2b7e0058b07164e 0x17fc4b581f90a99)) (q (w 0x15944a24ae58c3a 0x107c2128c31147a 0x155c2d684d903ae 0x27c40d7866d0c9e) (w 0x28b651687b4835f 0x25aa51ec4e515b1 0x27dc332878b0a22 0x19b43278a2d0b5a)))) (q (q (q (w 0x28b620f84088a23 0x6bc272851113e1 0x17aa0d7c4890016 0x252a288cb811892) (w 0x133417b4ae78ad6 0x2a580c7570752 0x2a585c4890f16 0x18cc5684b118ad6)) (q (w 0x10cc588885f1516 0x2c2c28a8489035e 0x2a2e5e68b00835f 0xacc11381cb126d) (w 0x43c0ec803e9603 0x7661e683cb16e6 0x208c40a81af102d 0x298e53181968797))) (q (q (w 0x277c0fa83e514b9 0x2c2e4548b1309f6 0x152c0ad8395156d 0x2bbc5a985130c46) (w 0x141a1cac6110ada 0x3ec482450787ce 0xf941f18b12956f 0x7bc0fa854087cb)) (q (w 0xe44082838e9623 0x14fc66c8b82820b 0x274426085e50b42 0xd9418088b713e6) (w 0x2c562758a0293a3 0x22d2592cb3914a1 0x12a245ac56102de 0xc8a254c0e7095a))))) (q (q (q (q (w 0x2ca467643c18782 0x19ac2d681a4895b 0x18f42758662834b 0x1160218044964f) (w 0x2ca649b8c8111e1 0x11ba53fc66f14fd 0x2cae222862309d2 0x1bba596c4f30589)) (q (w 0x115c2298435086e 0x2af415589ae966f 0x26be25c81270996 0xda421cc891085) (w 0x147c421403780ce 0x2ee2033c5690bca 0x10dc1d48b9f0d62 0xe4a28fc5e9086a))) (q (q (w 0x105c19d80610ad2 0x2ce609b87e89087 0x78e0f183db0b3d 0xf6e2c98c4d044d) (w 0x13fc48280f70769 0x1b4a1dac4c90c72 0xbd434d459f8992 0x1d5428c8ab28c73)) (q (w 0x13c09045198e2e 0x1b4e1808b830faa 0x20fc3a286970c89 0xe3401686d30fb2) (w 0x1fac1b287dd0722 0x1b4e26487f30982 0x1b4c20885190c89 0x131c26487dd0fda)))) (q (q (q (w 0x79c1b285330986 0x146628785df033e 0x1664369cc470ba9 0x185433585771446) (w 0x13043d185190fe2 0x14340f384c90fe6 0x14662b1850f0fd2 0xd943aac16b0a7d)) (q (w 0x2ce228cc5190ac6 0x5cc3f889c30c1e 0x2e0c32f87d90cd6 0x158c28c85ed0bde) (w 0x13243f984c108ba 0x19ea0b9c9f306ca 0x157c1b281730b42 0x168c47589aa82e7))) (q (q (w 0x17841b2855f0ca6 0x1f8a28cc43b0872 0x24bc3f5467b88ea 0xe4a4d5c5a10b5a) (w 0x2a62537c33714de 0x30840cc4a9986c2 0x15a460f814d0a1a 0x2d061118cda9673)) (q (w 0x1b4a5a8c5ef0cbd 0x288c32f85990bfe 0x2d642608a8302ea 0x2c943f587f90ac6) (w 0x1f8c3f087a30c1a 0x18bc23e87e5090e 0x1f8c21987e10202 0x19ac23e87e5090e)))))))) (q (q (q (q (q (q (w 0x30e4484462f9212 0x1f8c24587e70fc2 0x1b4e23e87e5090e 0x18be369862f0fe5) (w 0x2c1a369c4c715f5 0x24263a483a90b2a 0x1f643f98b9d0fc9 0x18bc30d86150c32)) (q (w 0x1f9c314853b0fb6 0x192229dc48d0916 0x185631989710e5e 0x26ea30cc60f16a5) (w 0x5645a9461b80e2 0x111c2cb875d1752 0x2cac4b4809d0be6 0x144c2b6883105e6))) (q (q (w 0x6bc24187e28c5f 0x225c3f2853b0fe2 0x315c45448318fce 0x13242198810912f) (w 0x49c51748118fca 0xd7c32949af935e 0x13042628ab30c5e 0x123c573833d112e)) (q (w 0x9643ee87ed0fc2 0x25c4249864909ee 0x1454319853b0fe2 0x15c423d88108c5f) (w 0x1f8c31285130c5e 0x332317c8310fe6 0x24f40188811886e 0x1a843f089770e72)))) (q (q (q (w 0x270c44b8af708f6 0x18bc3f48c1d0682 0x1fb43198649055e 0x1f8c41887f30fba) (w 0x18be473853b0fe2 0x22a427f830b1209 0x1f9413887db0992 0x1fcc418862f08ea)) (q (w 0x20c602f8a0e8c5f 0x1fc42b384851385 0x2cf433448978a76 0x1f9a4ddc6010862) (w 0xd7c59c4a0f934e 0x20ea418c83100be 0x2a0e31285550c0e 0x31cc05480ff007d))) (q (q (w 0x321c4cc875d00d6 0xabc01740ff8f06 0xbe29d87f10fca 0x3fc05480650509) (w 0x321c3ae806b0c5e 0x116401f40ff8f06 0x3fc111815f16e6 0x1e0c643875d00d6)) (q (w 0x1d8c10a8c5081ff 0xc1c0b2817f01fe 0x11ac5ed846481ff 0x174c1af84c10082) (w 0x3fc3ea8a830cd2 0x225c3f08831005e 0x1f9428a862504b2 0x159c4e185ad141e))))) (q (q (q (q (w 0x239c317853b0fe2 0x19b43ef809c805f 0x253a07fc5ad09b2 0x183c05a81bf12d6) (w 0x57e2b885b90a26 0x19a40e786311939 0x10cc23284c1098e 0x1f9c4dd815f0fc6)) (q (w 0x16b462280ff06be 0x1e8c1c285710d2a 0x1f9431786250fda 0x3fe01787e90a26) (w 0x25ac2cc8bf30a51 0x29440bd85d307ea 0x228c689856d188a 0x18bc3d185130c4a))) (q (q (w 0x3fc57389c30c1e 0x1fa429d82590fe2 0xbe31785ad005e 0x7641e98bf3007d) (w 0x25ac04e807b021e 0x11bc0bd854906f6 0x18f430087a30faa 0xbc324882d052e)) (q (w 0x18942d686690c62 0x1ee317869b0fb6 0x3fe327866f0505 0xbc31784f100f5) (w 0x337c071882c80f7 0x1f540bf875d0c92 0x1f6c27886690c62 0x18bc31285ad01fe)))) (q (q (q (w 0xbc33d802f00f6 0x20ea017c62f0602 0x25a4304807b830a 0x13c42d985b50706) (w 0x19a4300896882bf 0x2140af813d0706 0x189c09087c50ec6 0xe143f984f10602)) (q (w 0x11ec3f0415f805e 0x11e43f3815f02ff 0x564042875c82bf 0x1664032852f136a) (w 0xccc38f822303c2 0x4043e284510ec6 0x17cc2188605088e 0x14405040658f46))) (q (q (w 0x1c41118aab0706 0x1ecc3b140518e3e 0x194237835f00a2 0x11ec3f089af0f06) (w 0x1f743f687a30fce 0x270c0af8627005e 0x270c23c853b089a 0x872028c53b089a)) (q (w 0x32cc054802f16be 0x23f43b1842700e6 0x3843f384b90f06 0x270c02884c109be) (w 0x1fc42b0853b089a 0x14601787eb0a76 0x14ec3f88ce9134d 0x1443f1847f005e)))))) (q (q (q (q (q (w 0x247c024851880cb 0x33a43fc88b7169e 0xbc3f588cd0fc2 0x1f9426487ed0fba) (w 0x1fc402887e308ea 0x1f942648b130a76 0x28602887e308ea 0x38605080650fcd)) (q (w 0x1fc43f08ce913a1 0x233401787eb0a76 0x11d43f280e10fe6 0x1702080c0510fc6) (w 0x233c2818b61081a 0x1f943ee8127055e 0x57e02887e308ea 0x104423081730d5d))) (q (q (w 0x140c5b084ff16ca 0xbc3f587dd0fda 0x73e29d87f114d6 0x1ac4024843b01b1) (w 0x13e41d48b4f114e 0x12d422d40d98822 0xe3426083330ba2 0x333406c41d989f6)) (q (w 0x1f743f681cf09f2 0x1f9401787eb04b2 0x103402887e308ea 0x1fa42c686fc81b3) (w 0x183c52685d102e6 0x130426384c308c2 0x1f743f684fb03b2 0xc0408086210fd6)))) (q (q (q (w 0x1f943fc8ce90f06 0x1f843e2876314d6 0x57c29d87f1119a 0x1f8c23a80e10fe6) (w 0x40406c802f00a2 0x14ec3f88ce90fc2 0x3660178051119a 0x140a070c7b90751)) (q (w 0x57e15781018b82 0x150206cc0d90fcd 0x3620b9c1e903da 0x36602887e30906) (w 0x20ec5c1816513c9 0x28445387f30982 0xbc3f5855f06ca 0x1f9421886090c02))) (q (q (w 0x1443f180d9087e 0x14ec3f880650fce 0x13ea017c051119e 0xbc473405195c2) (w 0x1964bc8b02805f 0x286559851f1279 0x11c02f8a9f08ad 0xcd432984370726)) (q (w 0x15ac05082870822 0x80c55388f70fba 0x192432281cd0fda 0xbc3ec86330fc6) (w 0x1a4a06cc53b0fe2 0x13fc050851f01ee 0x192432281cd00a2 0x115a07bc33d0c66))))) (q (q (q (q (w 0x284325833501f6 0xcf406c80f7098a 0x11743ee87ed02fe 0x192432281cd0fb2) (w 0xbc07f87f30c66 0x24e2050c7e30fce 0x18cc2be8a7515be 0x10cc26485610ad6)) (q (w 0x1fcc05087e51386 0x1f8c3f387ed01fe 0x14fa050c53b0fe2 0x36621885e5160a) (w 0x9f207bc2d30d05 0x286050802f0a76 0x11402f831d19c5 0xd8454c84c719ca))) (q (q (w 0x1fe42d08a6c81ff 0xbd452886650fd6 0xbc3ec84c1113e 0x19bc3f2853b0fe2) (w 0xd7c62287f882ff 0x76644f8a50839f 0x11942f28a350fd6 0x1f641c2817f039e)) (q (w 0x11d43f287f3005e 0x1134467417f8fd2 0x1134466417f82fe 0x290414b8648839f) (w 0x276c101c6310cde 0x1f841b3866f05ea 0x1f2c3f5802f0fb2 0x5fc0e787e11356)))) (q (q (w 0x1f6405084750fca 0x14ec13e87f3005e 0xf6c07f417f805e 0x10342f2846b0672) (w 0x23bc4918c0d06c2 0x18ec02881cf0fc2 0x13242cf8bed076a 0x11d431987e5173a)) (w 0x1f643ee87ed02fe 0x284226802f0fce 0x1ff 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150150837085366486082543669100548),(3,1491011),(5,66527433515093),(6,67),(7,218259904036963),(8,8781713156154913759408),(9,1805979735667294212),(13,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(23,12282396724),(27,44531186570352089894741195944605319173),(30,77078245444448234050519202),(34,47832446869511),(39,126455515504783),(40,67076719624269),(41,74357719601440902302056625),(49,653661659850430338636724617220),(50,8191223667920607658141),(51,32040260844942165753274374),(52,1035947774888738918),(61,9408875406123427283078),(63,139649050722388),(69,936862533759131793),(70,311992928795593608199726792726),(73,1335399),(75,1148555359436914878),(76,391858251249393671),(78,981897982156111924),(79,3837386691972967055367),(80,123159530864692),(87,1153061707440439407),(88,1573027),(90,1040457422299799725),(93,74357940935338842264133787),(108,74357129228999522687541286),(112,8275485593014081778220100504617026),(123,117571946960034927953240108),(124,14905446628856175190060),(127,123157382758452),(128,29319771890905084387098656),(129,604186074354943536044002050096),(130,802216581217963555740656402436),(145,4362313745),(151,1416245700833052628831042351110314079472173100),(152,224307217989731),(153,1148545463832297670),(154,123151745204276),(155,544992186539229222),(156,544996034964398118),(158,140202162643134),(159,105565331071029),(160,125908377215139),(169,10773348927599370608644),(174,98967590576260),(175,29319771890905084386869277),(176,125355869642884),(177,125356406513796),(180,4686022491054524137479),(185,468430990793383983),(186,140754602934447),(187,30226466287150050625290312),(188,10847144912193109417993),(192,100067236438150),(193,126456052433063),(194,126455515504774),(198,25995041347460474903633926),(208,140200686092433),(210,1148554809748283582),(212,544994935452770340),(213,1806001728584532012),(215,123703179010133),(217,9408965512753544028350),(218,869275001425002550),(220,468422195505561607),(221,2039971),(222,35737819324436),(223,102266259734690),(226,8032106581893267862889342724923406),(227,67074571878445),(232,8449568142650095313029),(233,105016045478050),(235,1153052362061512877),(236,9408879935014238224577),(239,999920074428227738),(240,73752924623212613851259037),(241,15906668685),(251,110621361538171436483928110),(255,74357461319992925010387087),(257,140204578447536),(258,4501284810151336271898),(259,468430989786751023),(260,9408695258289840373905),(265,1783483730447704081),(268,77378373754336014845100177),(271,495453140528414775),(275,8523710524),(282,9408870925062982385760),(283,14647097636781151133702),(302,51839470470605192897086062602406794460996067511730340284512649220),(308,140200551743650),(309,722987209224468274106188791845),(315,468429889805025285),(320,33539064520742),(323,46734747738185),(324,314468810276252043934337310764),(327,57179235549189),(328,262463237633895815540916764676),(329,53330676514833),(330,1022421581635739802),(332,2150098845719558045365482201071620),(333,14905446628855638130717),(338,292763115857379348),(341,35737148063773),(349,869298643609600157),(352,9408947485158948487325),(354,76775054650748760080130183),(355,105565801316508),(356,7896071221203576725568),(357,139654687866976),(368,1432213955031851062),(370,106115690905654),(371,1335416),(372,106115691282594),(373,1148544911525945506),(374,314470321507367581710836752428),(375,9408884439711967797410),(377,127008962699471),(379,13503588686185123004494),(380,1148522920622260386),(381,11745239180),(382,105015642783906),(383,1153047412447191216),(398,51682885427219),(400,80273342496835),(401,262473514794756239832910438404),(402,2150158273491089243907087965470759),(403,262468981064588184402272632836),(404,9408879921819226218658),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(414,69825498570825),(416,6778691661),(417,56631627522053),(418,257522056647699684107009564678),(419,11953940561512800755716),(420,11953940565911115702276),(423,8560320698774204096645),(427,1121527164602982526),(428,954875284611965060),(429,1026932878649892996),(430,1026937276696404100),(438,55529364168754),(439,1044961012262379573),(440,12027664488512367419398),(441,12027736546106405347334),(442,60480052568119),(444,2150170653798176453410861072367660),(448,963883583378350214),(451,29140078272532),(458,589330793846625478553500041397),(459,7248248883),(460,89618654216292),(463,1108012517094449353),(465,4058752127208505663561),(467,6778527789),(468,15053020595190753755202),(470,923326993851793540),(471,123160135106716),(472,14499438109750301179908),(473,932334193106534532),(474,38387305919407300194861108),(475,882795697455374469),(476,986377388634980484),(477,495453140528185399),(478,5704744980),(480,262473514794769751731304177668),(483,59377789100070),(484,1148536115432800413),(485,9150598488138068787264),(487,1153052362061488304),(490,8523427196880339017832),(493,572014334059495469),(498,8523489359),(501,1148553159339819206),(503,4026966052),(504,38387453479846891496267846),(505,1130537661654278340),(508,1153061706366836926),(511,4990064567963310287404148496711814),(513,1076487318427664566),(515,17614238560735380225243086713983975468),(522,53331481591825),(524,12396648908482947579920),(525,262472305868950137102397882384),(526,314465183056012789434508877878),(535,1157553209151201420),(542,14757823148216879308818),(549,468414496642482183),(566,905303798443966548),(576,7248289845),(584,572014334193557559),(585,8187813933),(586,32040297805993102333558828),(589,9408839394919600980130),(590,38387896273771601955930159),(593,1004423677880803468),(594,140202431144134),(595,314468809722737115787904327700),(596,9224385468831423414429),(597,1148555359436914881),(598,144296839149656702550584573363150118862852),(600,9408884439714115485872),(604,53332622712861),(607,999912377309855878),(616,262472306053458114634320543810),(617,490947889351589941),(619,105785658232685275244003406),(620,140203236532443),(638,1153061709118496958),(640,436900846203306001),(643,8523472967),(645,77380403053827703516528760),(648,2474706541639984282934696663859250),(655,21103644581454906052675932435790618668),(658,486445941139210293),(661,1062977070777794724),(664,2576128482901506738140630264987654),(667,69825297113135),(668,8523210791),(669,16711581748),(673,1071984270166769830),(674,66527366406229),(675,4685941425714160476215),(679,126459139006569),(681,55529028624404),(685,486445391383535689),(702,69824827506767),(707,140202833838225),(708,262462633392378466706752110620),(709,391858252457369607),(710,67076987822125),(714,1639370194458083372),(719,69825498636335),(723,1648386740300070958),(724,1648378493358686254),(725,1648386740299874350),(732,9408884439714383716527),(733,468427692459982865),(737,120410818715788),(745,631424986976031819071848169606),(760,124809335447748),(762,1103486374928408733),(773,1148555359436914863),(778,4685761259736484134940),(780,1062976521022120100),(781,936843840786145422),(789,103366643654796),(790,1035941177416278159),(796,140203236507841),(797,69825297080375),(799,125351507066933),(805,53332018831392),(808,1148540514217754688),(809,572014332448677958),(812,21103969156960153774326526741991374892),(813,846771848238809233),(818,1153061708313116862),(819,990909030104334517),(825,69825498636368),(828,1751936540138848260),(830,1769950938648330244),(831,1787965337157812228),(832,9187523509730155987066),(833,1751958533056086060),(834,1823994134176776196),(835,3318039),(836,1842008532686258180),(837,115460868882579),(839,122060488810638),(840,3136266277794537988117),(842,9408884439714182586569),(843,1639370194458026028),(844,3318029),(845,1148544913472233662),(848,3252501),(850,3318037),(851,3350805),(853,3252503),(854,468422194901843975),(855,262470492037476332793191841836),(856,3350807),(857,3318043),(858,115461271535763),(863,3318049),(864,3350817),(866,140202699489376),(867,3252517),(868,9445777913566272553133),(870,3350821),(871,1639365244575252524),(872,3285287),(873,436896997912944672),(874,15906349178),(875,1769972931565568044),(876,97317852872742),(877,1783483730447679532),(878,14352044320389790793794),(879,1819512527466643500),(880,1842030525603495980),(881,32038895664264827462058000),(882,3285297),(884,14499618272979467206722),(885,71334740861516989099909265),(886,2398355985748178935845),(887,262470492295739760873408970758),(889,3187007),(895,14462814842529937571886),(897,3219781),(898,3252549),(899,572010483352526865),(901,490925348289396781),(902,56631627194406),(903,5704687635),(904,3285319),(905,14942322109752514502662),(907,14942340130748496445506),(908,14647120165776485146642),(909,14610298737421724516418),(910,53330676531229),(911,8191178622027722629265),(912,56631627382837),(913,572024227247915055),(914,468430991934283783),(915,3318097),(916,544992186539212853),(917,140204444541154),(918,51683154108442),(919,32945590051500394952376348),(920,3318111),(921,80273342496875),(922,116561655931021),(923,9076843046387410526383),(924,468429892288585764),(925,1026900988382969956),(926,900800198816596040),(927,954843394345042004),(929,864771401797632064),(933,1143994578694602878),(936,963850593599782998),(937,819735405523927094),(938,468430992672604207),(940,1035908187637710950),(941,1008886589873487968),(944,657604719426961424),(948,2150158270771006118245676999958572),(949,468429891147628597),(957,9150598491985956544632),(960,67625804152854),(964,35738289086512),(965,125357748330601),(973,572024230267854903),(976,477438192128548917),(978,56631627276341),(979,2150098844208105591415719610859524),(980,9408654724793481052317),(981,262463237818372264576107577350),(982,3837386685926861160503),(983,990912328840544437),(984,1117012568181407864),(985,468427692459999249),(987,454892702778163205),(989,55531176370249),(991,30225949719762040749342724),(994,53331213426705),(996,941309501624598536),(997,463926292795433015),(998,122105418783585388640698400),(999,1010191112170150298344103624736),(1000,4058752127206357917734),(1001,6778486837),(1002,138001461469350),(1003,954868684588482621),(1007,9445804950009323200717),(1015,9408879935005714210835),(1019,9003056068993060544676),(1028,1117016417612955768),(1032,83419017873729301931794436),(1040,1044961022799421613),(1044,9371972920119111884869),(1050,105015105691788),(1052,884835),(1053,140200014921894),(1054,59380608049188),(1055,14647106643980540108804),(1056,3689691127350883926025),(1057,454916894383218705),(1058,3136216737647807332357),(1060,1116972980930379896),(1062,262474420603587145679784525828),(1069,876598),(1077,46734143291397),(1084,12885778485),(1090,136352328237109),(1095,1148554259388268664),(1103,17114456257),(1105,140203236565158),(1107,463922444504809545),(1108,8523595838),(1109,51682885672982),(1110,7896161325635206823986),(1111,7248453700),(1112,69825297276990),(1113,554003234286264358),(1114,544992184458731542),(1116,131401304367238),(1117,1099005318041018564),(1118,67624126308374),(1119,468430992672546863),(1120,34088551882774),(1121,5839167508),(1122,495453140528439366),(1123,8053751880),(1124,8053850184),(1125,136354542321736),(1128,51682885673030),(1129,73752998423698609201070285),(1130,30240126771220),(1131,6443139144),(1132,15100182600),(1133,6443155528),(1134,123709420126280),(1135,262465353659971568855618306057),(1136,105558754000960),(1137,572017632124526614),(1138,140202833617038),(1140,100061195862070),(1141,572024229194113079),(1142,9371945894127060000910),(1144,30240126828564),(1145,91820294733872),(1146,8053768264),(1147,69825498669118),(1148,4058752127208774099017),(1149,9224371956933029240979),(1150,53332622712849),(1151,8187715613),(1152,1004420927826411592),(1153,32989040254996),(1154,1040444),(1155,136903425425460),(1156,123314344760838651036319788),(1157,136903425425462),(1158,571992890495352870),(1159,8523358261),(1160,76775054650748760147484817),(1161,9371954913422083604622),(1162,74357940935341591244529842),(1163,1013390189500858454),(1164,1099005318040944767),(1165,46733271146516),(1166,77380661294670157846200375),(1167,572010484829143110),(1168,2150158270771006118240178636439596),(1169,274854729019115366590001463342),(1170,5839167556),(1171,463922444504784918),(1172,292763116058705949),(1173,436900845800923153),(1174,1013431426018943123),(1175,495452590638293065),(1176,941361730507317316),(1177,74961592098329422049026168),(1178,468412296947892229),(1179,32989040255012),(1180,2150187986168168849249794175631432),(1181,554002134774620196),(1182,55531042127945),(1183,572010484829167686),(1184,9150539922647456612402),(1185,34088551882790),(1186,1026940575633997924),(1187,9371945894127059976334),(1188,1941626),(1189,109955995058228),(1190,1941631),(1192,468429890140897318),(1193,10404346508624382885915),(1194,571992890495377446),(1195,54431530385428),(1196,46734747541533),(1197,1153052362061512831),(1198,69822679752751),(1199,8187813941),(1200,1040457422299758719),(1201,8412616123095850721344),(1202,544996034964373574),(1203,14905446623357811671084),(1204,999917328870719671),(1205,1148555905367113890),(1206,9445804950007846592688),(1207,454903698095915016),(1208,1040492),(1209,46732801245204),(1210,9187541525778134745284),(1211,55531042054164),(1212,122058542899357),(1213,4464566976134219612168),(1214,882800645727559813),(1215,38387896237737305700835372),(1216,8412616117598292582454),(1217,8187912261),(1218,2056300),(1219,125907840344228),(1220,468430992672628743),(1221,7248453652),(1222,884787),(1223,486445941139210300),(1224,851279847053607069),(1225,292768064666525749),(1226,679996),(1227,5704810556),(1228,140202431127709),(1229,382843355278901268),(1230,1148555359436857534),(1231,69825297104947),(1232,55529699729461),(1233,9408965512754617868478),(1234,1148553160883396798),(1236,604184865318429929676785188902),(1238,30240126844950),(1240,8560320698775009263749),(1241,120958896808083),(1243,4026966036),(1244,8523259933),(1245,77078097870489597529219142),(1246,115460667580563),(1247,1148553160883421371),(1248,120960977436829),(1250,9408884439714115428528),(1251,122057536102542),(1252,311992929939422362203222278210),(1253,53330676531217),(1254,864776894657568821),(1255,47834460495901),(1257,13960077457),(1258,990895283725639825),(1259,631419243840446821342454792354),(1260,1153061709118447799),(1261,9445881521099197178046),(1262,139652271947848),(1263,314470321470415540720478142508),(1264,633902377916810261919564226722),(1265,571992890495377430),(1267,9076870067985174544455),(1268,127558852305022),(1269,9224227824150620029085),(1270,391853303447052295),(1271,120958897053853),(1272,126457259958377),(1273,463918595878494230),(1274,127007083225214),(1275,1153061709118496990),(1276,2619671861042086060036),(1277,117109935022227),(1278,1040457422434017446),(1279,136904834859108),(1280,4058752127208035786790),(1281,122060489080989),(1282,68916188101871350077071460),(1283,4058752127208975163439),(1284,123706870472844),(1285,66527634972710),(1286,463926292795432998),(1288,9076897086833086054523),(1289,1108012517295775942),(1290,8523726910),(1291,77380661402821425928437922),(1292,1035913683047817277),(1293,900805692213436477),(1294,9445881521099733975103),(1295,9445881510652762488994),(1296,9261364533069014925476),(1297,77380661402821424854696098),(1298,1182081069770091215976833608105109136569597956),(1299,118209647976595),(1300,59929088598036),(1301,47832917008403),(1302,8781663611061588770958),(1303,69825498669088),(1304,10773389486384832880644),(1305,122058542555271),(1306,468430992672604215),(1307,1117015317564457080),(1308,831925025839625061987854589985),(1309,47832447205383),(1310,9445881507351610359970),(1311,1153049061915754605),(1312,1153061705292939440),(1313,792728652710289550),(1314,38085074315869460290175015),(1315,38085074315869460290191404),(1316,564567156693471051244407005341),(1317,107),(1318,631423777164660360175984369734),(1319,491579),(1320,9408879935014238273736),(1321,105557411676212),(1322,69827176046639),(1323,696387),(1324,140200686092464),(1325,90716688924680),(1326,4095636594410358423596),(1327,468400752075808773),(1328,3837386676580274069542),(1329,3837170492802037235748),(1330,47832447107091),(1331,401453),(1332,57181383336013),(1333,532539),(1334,544996034964144183),(1335,468429891751714824),(1336,1004420927289540672),(1337,468430992672219143),(1338,67075914219597),(1339,35737819324452),(1340,139650258681920),(1341,3837377684772437008389),(1342,32947139744644019507281964),(1343,9408884439712974512304),(1344,382851053202612229),(1346,1099005318040944749),(1347,1099005318041018569),(1348,69825297129531),(1349,1010197459362812227416389943362),(1350,3557064733),(1351,7248289851),(1352,1148544913740849353),(1353,572024229395554336),(1354,69823350923296),(1355,1004420926618452022),(1356,3837359664329499680776),(1357,108312969494662),(1358,57177154953221),(1359,1918587496001439842308),(1360,140202632241309),(1361,1148524020603781296),(1362,1144050652847546421),(1363,572024229395554366),(1364,747666814557536356),(1365,113811265822860),(1366,127008023109777),(1367,5704917069),(1368,4295409716),(1369,269902968788186869195566759980),(1370,269902968788186869195566759997),(1371,69821203193877),(1372,745532),(1373,1819512527936503857),(1374,69823350824992),(1375,544992183452041224),(1376,981902380337037398),(1377,6778626108),(1378,38085074311363111413989420),(1379,1148544913472413897),(1380,53331481927712),(1381,35737819275296),(1382,35738087776288),(1383,9408947493957323702462),(1384,314473645905739022557040492616),(1385,14160666692),(1386,21103644601263457654040081686669410348),(1387,6107603012),(1388,9445881505702342918306),(1389,1153061708313116865),(1390,139654620708924),(1391,544985588530061384),(1393,56631627472951),(1394,631425288912419899384035377314),(1396,1117012568382709880),(1397,13892722828),(1398,69825297129527),(1399,1099008066954502340),(1400,140204444541150),(1401,8187813917),(1402,122408425186410819356295234),(1403,119688342092277903713206338),(1404,572024777003687974),(1405,436900846203641888),(1406,34088820334630),(1407,1004420928631717972),(1408,69822679785517),(1409,106115355779234),(1410,1108007568553951303),(1411,884827),(1412,120409140994188),(1413,314466089898005496191594741804),(1414,14315123789751604518916),(1415,468430989786742820),(1416,468430990793498671),(1417,8523726942),(1418,140202430939293),(1419,990904630581108881),(1420,114360954527884),(1421,1153061709118619823),(1422,127007083225174),(1423,981901280825409620),(1424,57177826041861),(1425,32946918275626545650696196),(1427,1153061708849963198),(1428,262463237633904823839481896966),(1430,554664543110432691867201183879),(1431,2150098844510410864820870409502724),(1432,9408654726442077364369),(1433,9408947490108965724358),(1434,631423777164660349730556444710),(1435,3911092592480604028934),(1437,67077457584181),(1439,1044961020786016365),(1440,102266460979345),(1441,104465349951633),(1442,980480550969046753614878007362),(1443,311994440469399473598249353220),(1444,53331213131793),(1445,936845491127427217),(1446,38085074311363111413973031),(1447,3837386689776091471910),(1448,9445881518900643741918),(1449,1099008066954502308),(1450,10219973647878851231810),(1451,685850821877394178768682688578),(1452,463922444504834121),(1454,140204444541157),(1456,53332421566496),(1457,13503588675189469765710),(1458,4362444832),(1459,52232909922324),(1460,2150098845719631841347876782391300),(1461,122059683774639),(1462,56628540227606),(1463,981897982155816976),(1464,8523358237),(1465,8117432182528248357004),(1466,2656412220204165152772),(1467,215421516141055859897210675204),(1468,1153061707239112879),(1469,144296838723723621971026709771024144056324),(1470,136904230830134),(1471,549493036112338997),(1473,1148555359906676919),(1474,1153061707440578750),(1475,9187509997279993299076),(1476,9408884439714182652111),(1477,6778527797),(1478,1153061708313141438),(1480,9445881511201511907504),(1481,292768064196575261),(1482,1148544912062988454),(1483,3837359656632313847816),(1484,12281798720),(1486,572010484829003831),(1487,2576128490155799620174094440783916),(1488,8781695141207319584934),(1489,46732935602205),(1490,9371648620261259255829),(1491,35737685082148),(1493,936861434247356561),(1494,112711754293393),(1495,1153045214564819101),(1496,2597141),(1497,436884902144081949),(1498,15089819494550180372486),(1499,117110136324243),(1500,10256777048639016419346),(1501,136352328220727),(1502,8187715629),(1503,262472608248006018794751754256),(1504,14295171158),(1505,4026900517),(1506,3557179437),(1507,391858251249369095),(1508,6641575533349660557364),(1511,963883583378350223),(1512,490949537008222216),(1513,2576128491667288936085707345477676),(1514,4464566973385440542788),(1515,46733808115741),(1516,16710811732),(1518,16710631478),(1519,1148544913942175945),(1522,262463237744553761983627837444),(1523,1153061705090981983),(1524,1130538761300140230),(1525,77078097870495646521802942),(1526,69826371133527),(1527,59380540940341),(1530,1918587497101152796676),(1532,1008926177124515936),(1533,16710983744),(1534,837764099563708551),(1535,468414497783316497),(1536,3837359664329499680836),(1538,572013781216305199),(1539,55528894382100),(1540,116010960257179),(1544,544991083470569508),(1545,119687567288493311217205314),(1547,46733271146525),(1548,423386199232012295),(1550,1026919679208005684),(1551,55531914469381),(1553,69825498636350),(1554,3959857188),(1555,14905446626656480772140),(1556,463926292661215285),(1557,123158255108150),(1558,108862792409223),(1559,9076870068535266394247),(1561,5704687645),(1562,9076838537839242788999),(1563,1076487319165960318),(1564,4685909891720541708343),(1565,468430989786742792),(1566,56629010030645),(1567,69825297096763),(1568,572024229798330447),(1569,1108020213407473862),(1570,140203236565190),(1573,139646432968758),(1575,1148540514217820232),(1577,549493036447842323),(1578,2150158270771006118239079124811820),(1580,122058542735495),(1582,14905446628856108105760),(1583,243207025671061508),(1584,262474420603564631530274086916),(1585,76774980796219570812993671),(1587,122059683774609),(1588,1040457422299799716),(1589,4685941425713019625527),(1590,2150158272886700134585218636455982),(1591,468430990793490487),(1592,1004416528169443470),(1593,113812205600913),(1595,572024229798355023),(1596,3173137230899041058820),(1597,25994340339658275512434692),(1598,55531444805705),(1599,572013783632502857),(1601,262463238002862224959869075460),(1602,468429890946179080),(1603,117110270566547),(1604,468429893161099269),(1605,544992186539368455),(1606,262463237744594294381683556356),(1607,2576170584953281332432423753203756),(1608,1026935627428962436),(1609,7248240693),(1610,32989308690452),(1611,14905541226988472623148),(1612,982955826473932655269106728983),(1613,46732935602181),(1614,67076048461901),(1615,144297005627674729323200242695712247291910),(1616,5167947836),(1618,1031444175731146949),(1619,51683154124822),(1620,3099179116718851145732),(1621,25389656068923176257732614),(1622,28412966872730374338822148),(1623,69822679785519),(1624,9076838540037728813191),(1625,114358941220999),(1626,918837137985609860),(1627,123157584019520),(1628,122406174444905658178486278),(1629,55529364185141),(1630,139654687866944),(1631,454892702778236933),(1632,56628540252182),(1633,74357719596932903822712958),(1634,9150611947249702707250),(1635,1112493574183149725),(1636,463922444504735799),(1637,454903698095996936),(1639,65894242622850078675615876),(1640,122106193731488467680346156),(1641,973052910991602402545413726274),(1642,109963444289600),(1643,109955995140150),(1647,118209782169747),(1648,1436706559140151340),(1650,802216581217963559589350285382),(1651,9261373541367915528358),(1655,33249297426088228964261943),(1656,4538394495273078022217),(1657,609138438975003871660595593416),(1658,968354193227153492),(1659,3099179117818564100100),(1660,4990062091780815524022745003753480),(1661,136902620020800),(1662,262473816140654823666065055750),(1663,136352394838070),(1664,1008927826794610843),(1665,7822266260750356062348),(1667,2150150837689940085365348663181316),(1671,4649056922774018572317),(1673,140203236565127),(1674,75264192600716634617552983),(1675,14966317166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f431e84eb012d 0x2f2434a8181013a 0x159c2ab802f0fe6 0x543078a870a26) (w 0x1fac05a8c6902ba 0x30742b587e10ac2 0x28429d87f101fe 0x1fac3f0834d12c2)) (q (w 0x3fc2b0856b183a 0xbe29d87f10142 0x57a04ec5970bad 0x6bc3f240a1824e) (w 0x1fc424184790fc6 0x256a017c02f0a76 0x100431640b58b42 0x57e0b38a6281ff))) (q (q (w 0xbfa0bfc275005d 0x195a0e7c9870db2 0x87616a816f15f2 0x9d6289856d1041) (w 0x2eea13ec9ed1475 0xa0e12183070c52 0x6fc4a28b2d0e75 0x48407280e701c6)) (q (w 0x1cc03887c30232 0x200c5ce8892850b 0xba417e82691036 0x138c4a243398f86) (w 0x13a44a2434d89b6 0xfd4053436789de 0x7ee0fe81fb00aa 0xaea1c1c4af1381)))) (q (q (q (w 0xaa45df443f9686 0x20dc446826f005e 0x2194439887f012a 0xd9c1a6828488c3) (w 0x1ad2142c06b00e6 0x25140df873b0942 0x22404380850226 0x1ac03980710f86)) (q (w 0x11fc19c828488ff 0x21cc1a6887f00e2 0x484142c07306ce 0xce63e1807105d2) (w 0x1cec320824113d5 0x2144a281bf0576 0xba419c8089010e 0x1ac03980710f86))) (q (q (w 0x90408389ea8673 0x6fc39d864111f6 0x2240438085128a 0x1ac03980710f86) (w 0x9061428121050a 0x7ee3e181fb037d 0xbf40fd81b7128d 0x25120fdc7c304d2)) (q (w 0xa1403981fb0d1e 0x7ee03882410672 0x7ec39d80e30235 0x2f20fdc28500d6) (w 0x6fc39d8449051a 0x21c0428111128a 0x1ac12081fb0112 0x2f63e1807100e6))))) (q (q (q (q (w 0x304c5ac8af11115 0x2234219858b0cfe 0xf3405441fb906e 0x11f414188908483) (w 0x10cc14381fa850b 0x21520fdc9b70196 0xa0c44881fb091a 0x2664432828510e6)) (q (w 0xc044018241128a 0x206c43f89051126 0xaec0e9892d005e 0x42408582971322) (w 0x1f0c0448087022e 0x45e07180ab017a 0x2941e683f71289 0x42408581d30932))) (q (q (w 0x2f408b811b0f86 0xbc415d411781c6 0xb3c1698d0683a7 0x22344c989b70196) (w 0x2bb444940ab8156 0x1304055887309e2 0x200c66f84608157 0x251425a88650156)) (q (w 0x130414b8499125a 0x26440178089023a 0x1f0c0718119010e 0x45c07180bd0216) (w 0x2ac21f881a8157 0x42408b80e30f86 0xba055c0bd01c6 0x8cc148411784de)))) (q (q (q (w 0x13242be893883f7 0x9be34b84568483 0x10cc60c82371185 0xdb40af8a46850b) (w 0x15745f78c3d0b26 0x2972146c22b0296 0x136c254429193be 0x22a40288b9e85e3)) (q (w 0x293a19cc6331602 0xf14591434d8542 0xfbc326851d06cf 0x17840658451178a) (w 0xfde1158649136e 0x2c8a21fcce70cd1 0x262c22b80350a3a 0x192c20c444991e2))) (q (q (w 0x474202811888c3 0x9b6136802e88ff 0x1b2224cc22f18a5 0x6bc43744a18442) (w 0x6bc3c744a990fa 0x6bc58f45198f22 0x6bc433453b9582 0x165c2bd454190ea)) (q (w 0x2aca2a4c5db0bb2 0x114c22b8983086a 0x19244b981cd0296 0xb722aec6331316) (w 0x72c12845718dea 0x170615982270b67 0x86c58182bb13dd 0xed40288b0a8ba3)))))) (q (q (q (q (q (w 0x18cc48282b70546 0xed62d08a148547 0x176a2b8c6d70ae1 0x122c400462d80a6) (w 0x15bc2898d148c5f 0x18be5ae880d0c5e 0x18bc320c47d0ffd 0xd5400d462f84e6)) (q (w 0x1a4e2f18b3a8cf7 0x932364c2ad0dc1 0x17fc4ed46938d26 0x43a36cc72b0b5a) (w 0x1eec3fe46fd9322 0x18be31788030c82 0x15a41c9805900cd 0x121c31740678676))) (q (q (w 0x190624687fa8c5f 0x3094641462f8c5e 0x18be139862e8ebb 0x1d8e4bf8361025d) (w 0x8ac12682a91979 0x1e0e13c802f0c5e 0x2e1a3d1cd010211 0x18d45a247b986b2)) (q (w 0x96400385eb11a2 0x4c41df8c130866 0x8dc49e8bb50a66 0x1c3c1822b0b16) (w 0x9e4017825910be 0x18bc450887d0866 0xffc00a87b88f07 0x144c1ab87830ade)))) (q (q (q (w 0x185c42f893d1126 0x9e412c8433089a 0xb2c246887d0c5e 0x9e401742cb88fa) (w 0xb2c243886e86af 0xffe1df87168597 0x43a2b7c4c3194d 0x63230bc4b500fa)) (q (w 0x8ac13182610092 0x98c0fd8266831b 0x20620fdc259000e 0x18bc16582d50916) (w 0x1e0c16686d88f07 0x9ec3c1866b04f6 0x1b6615483568cd7 0x19ac13c8993005d))) (q (q (w 0x1b6413d88190c5e 0x264a335c27b1032 0x122c33546d98552 0x57c51d8cfc8cd7) (w 0x52c1158259000e 0x1c1598b2e8f07 0x1f0e12587b984b2 0x1f663dd848d1025)) (q (w 0x205a3edc4871029 0x20543ec87dd88fa 0x30e43ee47d9890e 0x2a1c39588130596) (w 0x1f6440d860d0a26 0x19ac24388150c5e 0xb2c3288af08e57 0x204c3ed862f1872))))) (q (q (q (q (w 0x123440b872b0cd6 0x1ee2328c27b08fa 0x1ce2335c0c30196 0x1f662b4872b8296) (w 0x1b622e4c5c90151 0x9e40ae47db85aa 0x264c51d8b688fbb 0x1f861158259000e)) (q (w 0xb3416a81a50595 0x6962b986510c5e 0x982165c93b1675 0x17a421b8573991a) (w 0x9e436c802e8fc7 0x6963178651034a 0x47a13cc17d13ad 0x196a08fc0870606))) (q (q (w 0x38c08f87a91322 0x42403887a88c5f 0x6c6674651823e 0xb0c15e82788cb7) (w 0x1e4213cc01d1322 0x2023f2c817055e 0x20605380a303aa 0xea2051c3ed09a1)) (q (w 0x59c52e41d58826 0x196e00f865a8827 0x992274c4e917f1 0x191a3e1c22b0f86) (w 0x3da385c2b30e16 0x2d0405340f7859e 0xafe15f802e8fcf 0x5da3f4c2251755)))) (q (q (q (w 0x10cc64e86450a36 0x6ce27981b282ef 0x319a28dcb0314b1 0x17bc1f947eb89e6) (w 0x1fb62ba8ba087e7 0x13ea3f8c51d08ad 0x25c23f9c3e50996 0x18cc3298649156a)) (q (w 0x27123fcc4cb098a 0xaa44db482d8aea 0x8ee11d802e9063 0x7ac1528c550499) (w 0x1c2a152c313062e 0xccc49243138bd2 0x20de2f78a208e17 0x2c9a44bc60f11a5))) (q (q (w 0xad40bf48b78602 0xb0e161802e919b 0xba0aac155005d 0x184c017425784ae) (w 0x1846308802e8c27 0xba129c253005d 0xaf401742398472 0x55e0ab802e857b)) (q (w 0x5720adc15b005d 0x90c0b1415d8486 0xb1e12182c682c7 0xba12ac255005d) (w 0x289c01748cf9322 0x234e524802e91a3 0xba345c68b005d 0x2cc401748e7976e))))))) (q (q (q (q (q (q (w 0x1ea63d4802e91df 0x2dca1a7c34f005d 0x199c01748fb8486 0x1ebe3d7802e8ccf) (w 0xba496c2431281 0x90c45648219042 0xe561ca802e8487 0xba13ac275005d)) (q (w 0x1944017462f8c5e 0x9e613c802e8ca3 0x22a2017c6fd005d 0x28e31986570146) (w 0x5fc4a1866b0ab9 0x21dc32b88a907da 0x18cc32487ff105e 0x19418f46fd90c2))) (q (q (w 0x432032c7bd0cea 0x138c26d8ac10966 0x8ac12180e500ca 0x19d418f8b030ffe) (w 0x1bf4166817f0f7a 0x1963198649052e 0x136e1f285070721 0x1bf6478866b0331)) (q (w 0xc7a456c94302fd 0x5bc43a82f505d6 0x12a433887ff0f7a 0x1ffc456829700ca) (w 0x24e6550851a915b 0x30c5e28a4f1919 0x8ac4a189030196 0x20bc43b88ad02fe)))) (q (q (q (w 0x21d2456c8610ffe 0x24ee3de816f05d6 0x9940b784fd10e9 0x1ffc32485e30c62) (w 0xb3403284a90ce2 0x24ec3ff4941915a 0xb344a08297063e 0x1942548671115a)) (q (w 0x994115817e9277 0x86249dc7ff1276 0x5d455088b90576 0x10427288e50cca) (w 0x114a10cc6710f7a 0x5fc49d80c30172 0x326c63c40b990c2 0x5fc12182190172))) (q (q (w 0x22b4166893b04b6 0x20bc3ff80650952 0x2114128406590c2 0x2d9c26840b98196) (w 0x19613880648433 0x1ea2121c2d90a61 0x95a12dc8cf13aa 0x1b2215dc239057a)) (q (w 0x47c46742bd853a 0x112c342411f8ca2 0xd9453044d1991a 0x14c60b78561109e) (w 0x197a328cb9f1429 0x197e30f863d09ce 0x18cc22b89830891 0x262c51484488ce3))))) (q (q (q (q (w 0x49609284148893 0x10dc132809f18f1 0x14643ce409f8bd2 0x1b260a28bd08a33) (w 0x9de2b4805f04ed 0xd2c2cb85790a4d 0x115c1e2851e8697 0x9cc3ff484588a6)) (q (w 0x239613d8816915b 0x21ec43989a11159 0x24ee16a818c915b 0x88c29583d311f5) (w 0x25065d6859700e6 0xaa44a2c36f132d 0x22b42bb8bd9129f 0x239443d835710f6))) (q (q (w 0x7d44a148ad90f6 0x8ec4fd48e583e2 0x7460ad81d08477 0x99c025823301b5) (w 0x5bc2b08c6f121a 0xb5436d8a5d0d56 0x15b465d88728d57 0x29645608297079e)) (q (w 0x1a6c17585ad09d6 0x227c17a866f0f7a 0x21443e485488f7b 0x13ac2d08ac1039e) (w 0x10c025891d0776 0x240c54e80ad18f2 0x19bc41782970636 0x5bc4d6889f0c52)))) (q (q (q (w 0x21d42b087a510e6 0x1526456817f0f7a 0x2b0446a8b150f21 0x214463c8987015a) (w 0x18402d80570286 0x1dc41058abf032e 0x21cc2a481a114b2 0x5bc2b089ad0f4a)) (q (w 0x227c41787bd10ea 0x6860bf82f5115a 0x205c0d082710ffd 0x152615a87848343) (w 0x110622184410cb5 0x16fe59385bf1345 0x13cc32dc5f9159d 0xbe617c86608f7b))) (q (q (w 0x238a349c2a90d25 0x132415147c98992 0x238e3368b848547 0x256e161815504ad) (w 0x2aaa4b0c15704ad 0x23da4bfc8ef00d6 0x2acc3418af50a6e 0x165419e87410e8e)) (q (w 0x1d1e47286568a6f 0x12e24c8c4b5162d 0x18d428180a107c6 0x73429b49a18c92) (w 0x19244b8805104fe 0x45a4d1c6331152 0xf8c48449a7929e 0x26be2c783949357)))))) (q (q (q (q (q (w 0x26d619a84110719 0xa43428c27153d 0x2b241c9843701f6 0x2acc19a841114ea) (w 0x25c41b481cd166e 0x131426586490ff2 0x22ca4e0c6330abe 0x2a7a4e1ca5503d2)) (q (w 0x115c21b83690052 0x10444da80a10726 0x2861d08335050e 0x1b7c1d0c5a51429) (w 0x12446049c5992e 0xccc54240499286 0x1cd41e987a293a3 0x28429b43af875e))) (q (q (w 0x18cc4b8833d0926 0x8dc59b40a194d6 0x120426989968a6f 0xf844bd44d38552) (w 0x15ac22543e18726 0x1ec40d280688897 0xd660ad835880d3 0x96400384d10dbd)) (q (w 0x116a3d1c2d3059e 0xb6c3a3497b8882 0x106c3828ce48e8f 0x133c1f8441b8e36) (w 0x2a7a1f8c3e50b46 0xe4c1c68029008e 0xb6c5808cd093ab 0x27964b8880c93af)))) (q (q (q (w 0x1ffa1d7c3af021d 0x27ae40087fd035e 0xfa4f6c4451421 0x45c3ff49ef82b6) (w 0x283e0d0887c93f7 0x147a508c0930f8d 0x65228fc00d0fe6 0x88c13447f38062)) (q (w 0x1df40428121014e 0x2c428187c50816 0x1ec2510c17f1046 0x29c0738a278842) (w 0x23bc5d6811f010a 0x49c094879d0efa 0x23d441180b11442 0x5fc4568479110e))) (q (q (w 0x1ea2510c8ad09e2 0x28a64e988ef1696 0x1cfc524c5670015 0x27d45084a618e76) (w 0x24c4f487c693eb 0x298e2648cc893d3 0x1932541c4850ff5 0x9242534a85856a)) (q (w 0x22242c782271926 0xd944408c4516a6 0x220c12c800706be 0x129e0a5887f0286) (w 0x1a6c337891d1101 0xb3412188191112 0x6240c889430f46 0x35433c8701020a))))) (q (q (q (q (w 0x129c23284690982 0x5240a5887f0c1e 0x218c4418259000e 0x8ac5e28a3b0ad6) (w 0x2db454e883e950f 0x2a7e12c800702de 0x16b452882eb12d9 0x25b62b6866f188a)) (q (w 0x2224329812f12e1 0xbac52c412f9106 0x16442924ab58f82 0x260c2f581311583) (w 0xd8417b8a8b08be 0x2ad4444812f0c66 0x1b6c3ab8a9f1102 0x309440c86e1052e))) (q (q (w 0x2e9c478815f126e 0x15ac4418259000e 0x2222097c22b178a 0x1e8c121881912da) (w 0x22040c481911286 0x129c3808a35020a 0x179421d860f0cf2 0x5240a58a8710fe)) (q (w 0x218c51d8bc5025e 0x964003845d0016 0xe1411587c11106 0x17fc255412f8ad6) (w 0x18e2098c4ed1712 0xfe45fc436189e2 0x1f0417583cf14fe 0x187417a86610c7a)))) (q (q (q (w 0x5fa1e7c66f0b5a 0x214c1388801025e 0xd8443883cf0aea 0xb2a1e7c1a5110e) (w 0x13bc27442cb8296 0x117e1f68a5c87f3 0x178c4cf84a78f36 0x13a60188cf68957)) (q (w 0x13be46084ed8092 0x1dc43be81af0edd 0x4660428118933f 0x29fe1958b1d1421) (w 0xb9a0ddc1bb0655 0x1d44241873f035e 0xd72543c32b08f2 0x1c2c39f435d94fe))) (q (q (w 0x2334012435d86ba 0xf5c1b68297021e 0x2c74115835b07a6 0x2c4508817f036a) (w 0x1d821e9c73b0656 0x1cf41ad85bb1322 0x1dac15a8025052e 0x1cec2b38a870eb6)) (q (w 0x9ec424817f0666 0xd7619580b106ba 0x27d4120857d0511 0x16442f2835d070a) (w 0x1dac2928523039a 0x9ec42485670296 0x1ccc04980b102fe 0x2a1c3ad832b0666)))))))) (q (q (q (q (q (q (q (w 0x2b521aec3d30e76 0x1cf21e9ca93145e 0xd7419581410ad6 0x1a020a0c32b05ce) (w 0xcc454d835d0c66 0x1ed44928b1c85cf 0x21242b0856b0f8e 0xccc0a0873f05ce)) (q (w 0x155c4f485570656 0xa5c12b41418656 0x2d4c50842e7932e 0xeba292c8af0b1e) (w 0x9450883d50e6a 0x18444cb8297056a 0x2a6c199873f0a4a 0x6ec4248141150e))) (q (q (w 0x1862012c32b06ba 0x24c5088399129a 0xd740128a9b0a2a 0x187c1f540258656) (w 0x22da0ddc74b0283 0x137c1fc432b8c42 0xf561d5889686bb 0x1f9a1f5c4270fd1)) (q (w 0x188417c43f98032 0x137e2bf8a7c85f3 0x2812292c63d0b7d 0x169450340ab8156) (w 0x1a062c089228b7f 0x18ba385c57f1565 0x7b44e1462f8042 0x1ed62fd89ba8ec3)))) (q (q (q (w 0x25fa391c6330e45 0x15941f047c78032 0xdae1b583f087c3 0xbb2002c1490009) (w 0x159453742ed8abe 0x1f9e0068c7887e3 0x1962144c3a50511 0x8c4355457f8afe)) (q (w 0x13044d1835c8cb3 0x2fe4050874a8fd3 0xc8439984790282 0xee41d6832f065a) (w 0x25c43a540a18766 0x155c28a80a0912f 0x1d642bc873d0e7e 0x25540dd48b78ada))) (q (q (w 0x5bc197832d116e 0x27020ddc56d0eb2 0x2fe43a589a3195e 0xc8439984790282) (w 0xee41d6832f065a 0x212439e88b78766 0x1d0c0bf87530e7e 0x1d6428a87530376)) (q (w 0x6ee2bc85770ada 0x25a427887e90e95 0xcb419087330376 0x1cf428a83ad065e) (w 0x1b2411341bb8af2 0x11d40dd46c98566 0x1ccc3f489688377 0x5043a583ad0642))))) (q (q (q (q (w 0x1d0a3f4c32f065a 0x1d4c45b817f0142 0x28628a8cf50fd2 0x8040c08d1712d1) (w 0x8062a5874b0b42 0xcc462286230aa2 0x15460dd832f065a 0x1cf23f4c58f1319)) (q (w 0x1d6405088b788f6 0x188c10040a18aa2 0x1cf43ac8a9113fa 0xcc4050856b0ac2) (w 0x2860dd832f065a 0x25d429681dd0fb9 0x284424860d0403 0x2860dd80250662))) (q (q (w 0x14b429381dd02b9 0x7764a787428377 0x2cca24ec5a50939 0x17c25645518c3a) (w 0x177c06a81990926 0x31bc45a816f0bce 0xd9408b8753146a 0x50c39983210abe)) (q (w 0x2c0a08750895b 0x1d642b0832d065e 0x1f76198832d0aa2 0x11b245ac2710e85) (w 0x190c24c446d8fba 0x2834630884d0496 0x30942c984750ea2 0xc840a58c1f0352)))) (q (q (q (w 0x6a6287873d0e66 0x6a23eec2a91169 0x1f2c3a941a988da 0x6a423a8751022e) (w 0x20e20d4c46d0e7a 0x12b42978a350b1e 0xcc4012817f0e86 0x1d441b2860f0abe)) (q (w 0x1cf40d4873b0142 0xaa452344ad88da 0x2f142ef88e50c92 0xd9451a8a6d187a) (w 0x12b441cc22b0abe 0x11b439e864f0e66 0x6a439d80a10ea2 0x191c31882f8895b))) (q (q (w 0x163c2e585bd0b32 0x6ec1f781430a5e 0x6a43ee873b0c1e 0xbe60498331004a) (w 0x1d2c31987dd0c91 0x4cc3ac42f985f2 0x4ce19683310352 0x1cf20d4caf505ed)) (q (w 0x1d422dec56b090a 0x163c24045cb88ea 0x183c1f781430a5e 0x1d0c15487d30e76) (w 0x20e23eec331004a 0x1ccc17c875314c6 0x183c0dd856d0eb2 0x121439e8331004a)))))) (q (q (q (q (q (w 0x120c3ad41bb8b96 0xbe43a941bb8376 0xbe60dd873b0f4a 0x9c441cc1fd0301) (w 0x18741758555063e 0xcc43a58c370cde 0x22d61dc83ad065a 0x20f42c8833d0d01)) (q (w 0xa262cf8bed0512 0x18742d68cc315b5 0xa243a588b50cde 0xbe43ac84850e7a) (w 0x1d6c3e982970566 0x16f439983210906 0x52c3ee85cb08ba 0x320a0ddc1bb0e76))) (q (q (w 0x237c0cb428980b2 0x15540b28a650332 0x1d2c3ac861d0b5a 0x1ccc1908b9d0f96) (w 0x173458d42f98662 0x155430181811452 0x4cc30e85ad04ae 0x1f2c17c87590286)) (q (w 0x29ac2de832d0662 0x12ec39e87c516de 0x1d4c5ce874b0cce 0xee41d983ad022e) (w 0x1d0c24284750ea2 0x2c419784830eb6 0x940dd861302fe 0x1cec52887588267)))) (q (q (q (w 0x2e743a58133095a 0x120c3ad81170ea6 0x121423a87510766 0x6ec0bf87430162) (w 0x233c08382fa8267 0x1d0c3e28b6f0266 0x1d6c242873d0766 0xee41d686670976)) (q (w 0x5fc058832f0906 0x245a083c0250376 0x4ce083851514c2 0xabc0668b5713a9) (w 0x24f44cb814d0166 0xcec39c8c7d12ee 0x1d6c45b80b38682 0x159c53087510266))) (q (q (w 0x1cfc39983210a2a 0x4ce0bf8743020e 0x1d642c78c45112d 0x2c2ab85610a4e) (w 0x1cec30880a10ea2 0x5fc058832d0266 0x41c39f8331004a 0x41c0ee873e8163)) (q (w 0xe6423641338162 0x20fc3a841bb8e96 0x30c05087c30db6 0x4ec0a18caf0196) (w 0x9c429587530ce2 0x25c415982a10b1e 0x1cf409981bb120a 0xc842ab85610ad6))))) (q (q (q (q (w 0x1cec05880250e66 0x25c2099c1070e7e 0x28441cc856d167e 0x1d44050813b0126) (w 0x1cfc01281330016 0x1f9a049c73b020e 0x1bf43e180a18086 0x134c1f78743036a)) (q (w 0x29844b980cb0186 0x24c28a85670296 0x2c4083873f0e66 0x18342bb82008127) (w 0x1cf439f87bb0e76 0x11f424684870ea2 0x24c4248331004a 0xd142f481b8804b))) (q (q (w 0x7c425540938496 0x2c613182670462 0x140c1f18ab90201 0x2c1c4b889c88203) (w 0x40608084fe820f 0xb543cd858d0161 0x184c12b40b18c66 0x180c2f7895a8267)) (q (w 0x69413d881c8277 0x1ca42278972836b 0xa244a841bb8296 0x920eec56912de) (w 0x6e011801f0036 0x7e2cb83510a55 0x572011c0850309 0x14bc1ee81db0072)))) (q (q (q (w 0xa2614b810c8403 0x92074c0e90d69 0x48407180e517fa 0x2f145bd42f9823a) (w 0x162c115816f037a 0x220444188331502 0x218c1ab8433034a 0x214c13d8819090e)) (q (w 0x271217dcb7d091a 0x194c38b8a6b0926 0xdac319836518fe 0x2c46b88831066) (w 0x32dc190c2fb110e 0x66402f8852865b 0x275c12184850d0a 0x5bc3928c3d14ca))) (q (q (w 0x20640bf832d1002 0x20cc00588630642 0x158417d88871106 0x2062121c2fb110e) (w 0xc8608b8271121e 0x18cc196c2a10c91 0xc8409788008663 0x121442982fb110e)) (q (w 0x104c0cd434590c6 0xd462b58061042a 0x144c2b684210c59 0xeb60f389468733) (w 0x26445fc808914ba 0x1e4c1c183510ee6 0x241414b82af053a 0x1e6c0e384c1099e))))))) (q (q (q (q (q (q (w 0x5fc40c82d511d6 0x218c2428853068a 0x200412186330c9e 0xd1617d88870642) (w 0x71c266857f0c89 0x5fc40c82d511d6 0x18cc64e85151066 0xd461908801068a)) (q (w 0x1d1c5bf83310929 0xd1421983511602 0x90c31988830a2a 0xbda198c3211002) (w 0x1d5c319859117a6 0x21fc44186450dc2 0x18cc3a38b010662 0xc8440082431066))) (q (q (w 0x1edc0a88a7a868b 0x1794235883f0ace 0xd142be84cf0a0e 0xcc443f88830db6) (w 0x18cc3a3822b1602 0x221c19088011066 0x546319832d05f6 0x69c54785910d01)) (q (w 0x2972196c6330f36 0x18cc0e3879b0e46 0x71c52e434585aa 0x2fe21a8c4cf0c66) (w 0x1dc03e8025011e 0x43407380e5037e 0xece3e089b3021e 0x2fe42ba84b5091d)))) (q (q (q (w 0x31640478c630a86 0x38c0738111004a 0xf6465a43b9928e 0xee408e8109060a) (w 0x1a240968027012a 0x25c42c883a90d82 0xc5406b89470766 0xd440f3895d0162)) (q (w 0xd1414b82af0f26 0x133426785a1065a 0x23ac3cd8a2b0982 0x5440bf881905aa) (w 0xc84400833110fe 0x193c31982431102 0xbec22e88831066 0x218c524887e825b))) (q (q (w 0x8a412b81330c22 0xbec443816704c2 0x59c608887e82a3 0x1ea40a18157041a) (w 0x22243e082d302a2 0xbec44381e7025a 0x90e106831082a3 0xb4c0a88793055e)) (q (w 0x4d20a8c1171002 0xb4c121432184b2 0x54414b83211002 0x90e169899282a3) (w 0x261c34a89a517f1 0x220442985130b5a 0x15ac0a1887f0643 0x6542ab85670ac2))))) (q (q (q (q (w 0x15ac190432d8336 0x149465243218ac2 0xcc6307852d0a52 0x1434289853d1101) (w 0x1843b987eb0662 0x2c431848510a6 0x222417d88870642 0x50c1f74321825a)) (q (w 0xcb443f8321068b 0x20641548311059a 0xbec443812d1112 0xd462b389508643) (w 0x214c500856d1101 0x155c0058863090a 0x7d41a8887f0642 0x1884106831103de))) (q (q (w 0x54415482431002 0x222417d88871032 0xf3c4444151825a 0xc860a88243825a) (w 0x1214429855f1401 0xece44082fb110e 0x22041d9854510c5 0x7d40f782fb110e)) (q (w 0x5440968889079e 0x5ac4a18c2a8767 0x5440bf83211102 0xcc47841518766) (w 0x1b5c37f4321806a 0x240c15080048767 0xa8464a43b991e2 0x11a41f3846687bb)))) (q (q (q (w 0x1214097885287cf 0x2c43182711002 0x90c440817f0ac2 0x1982097c2fb110e) (w 0x6ca121c5c50b9e 0x26640b28bf90faa 0x18410a87930336 0x48e2b586210246)) (q (w 0x21c042860700f5 0x1fac090833114a2 0x7c24286210d8a 0x206422e81230ee6) (w 0x214c0968889025e 0x7c17d8887090a 0x4b41808888803f 0x1304526864880f7))) (q (q (w 0x15b44408365114e 0x4bc40c82a9003e 0x15ac09688890c42 0xbec443848510a6) (w 0x2064154807b068a 0xbec097888510c6 0xcfc2c98be4803f 0x235c0dc8c25045e)) (q (w 0x52c1b6876b0596 0x54444188330ace 0x221c09788190552 0x7c43f407b85f6) (w 0x2064154899500f6 0x251443f401f825e 0x7c00585570ace 0x221c09788190552)))))) (q (q (q (q (q (w 0x7f44d2401f85f6 0xd2c0c0839f17f2 0x228c08b85131a26 0x214c308861d0b5a) (w 0x15842b5887f1102 0x221c09688890ace 0x4c351407b85f6 0x2a7413e801381a6)) (q (w 0x594400812394ca 0x222441988a3022e 0x218c2428853025a 0x221c00f807b0016) (w 0x5bc091433185f6 0x214c1988881026a 0x2c4318833090a 0x7c17d888700f6))) (q (q (w 0x299454e8b468247 0x4d40b7837515c6 0x54409688331916 0x7c03d82fb110e) (w 0x3e2198c12310fe 0x35c0228267190a 0x34c34f86a50cf2 0x196c4f3404594ca)) (q (w 0x28ac2608469059a 0x4c18e843b01aa 0x1874022816502da 0x15d41c788528027) (w 0x14342aa854d06be 0xcc01481650a46 0x4d2022c14d153a 0x18742d680450026)))) (q (q (q (w 0x48c43f83311102 0x20cc00f807b0016 0x206409688891106 0x4e17d8887025e) (w 0xb3c6468c1f11ad 0x10ec13282630b1a 0x20cc2f485e10bca 0x2c09788191106)) (q (w 0x1a1200fc2fb110e 0x99c2f380f9183e 0x59413e8a6504ca 0x15442aa858d10a6) (w 0x220c41985ff0c62 0x16b430e812f1032 0x214a022c12d1112 0x16346468b95183e))) (q (q (w 0x22f42f3823102ca 0xb34515826304ce 0xd7c2608045012e 0x20cc00f846908ce) (w 0x206409688891106 0x7e09a807b025e 0xcfc02f850d19f1 0x16b430e88d7183e)) (q (w 0x66402f88d6808b 0x1160a6804502ca 0x51c3d181c504c1 0x3e457e40d3832e) (w 0x20a091c2111576 0x48c0cd80d300c2 0x19fc342888311ae 0x20e419867d0d3a))))) (q (q (q (q (w 0x34e14e82ad1919 0x34c1888a6b1575 0x1d5c2d3808304be 0x35c02286890d0a) (w 0x20cc440801f01aa 0x54409688891106 0x1ec005812f1032 0x7e09a82fb110e)) (q (w 0x2c00f87cb11ad 0x4d417d888700f6 0x28c4156864c803f 0x1b0c091819702a6) (w 0x220c41986790d0a 0x218c242885304fa 0xbec4438a650016 0x2202022c12f1032))) (q (q (w 0x20e1af8365188a 0x15b40b28a5b0a59 0x1120a8c8a30a26 0x544440816f126a) (w 0x4d4309838f0666 0x218c24288530106 0xbec443807b0016 0x4b4444801f10fe)) (q (w 0x5940b782348107 0x20c02f8045038b 0x7c43f848510a6 0x1ec0058863026a) (w 0x4b444482fb110e 0x4bc40c80131062 0x7e16b83a08027 0x231458988bf06f1)))) (q (q (q (w 0x18cc28789df0cae 0x164c0a78520808b 0x20641b0888080f7 0x15c37140839112) (w 0x32344a8812f8332 0xac414f8b29017e 0x32ec0a58c0702be 0xf220a7c22b197e)) (q (w 0x11d443142358f82 0x5fc11a87931746 0x130466442359856 0x1f4213ec365123a) (w 0x85455f42b182de 0x17b45a842d780c2 0xcc62b687de85f7 0x12c40ebc1d715c9))) (q (q (w 0xd5441b43458b5a 0x6a0acc59d02b2 0x166c2ec43558c7a 0x740124361884a) (w 0x8a00cc0210032 0x17cc582401d810e 0x8e16488148043 0x1ffa164c01310e1)) (q (w 0x6a1bcc7fd0016 0x2c5400d43a1975a 0xa5c1d7413d827a 0xebe1998735132e) (w 0x40641587d70201 0x6a16fcce105bd 0x19b44718413964e 0x113e044801a8877))))))))) (q (q (q (q (q (q (q (q (w 0x2be16680af19dd 0x11261158bc50891 0x1a4a233c2a91029 0x222a236c3dd09be) (w 0x1fac00d4495929e 0x49c08044ab962a 0x28a2080c8150f1e 0x1f9432644ad8856)) (q (w 0x14360938b608977 0x206a290c1af00c9 0x6a291c8130e56 0x17fc1a28b89084a) (w 0x136433684dd13ee 0x197c098801a8a4b 0x1a7a098c5ad0cde 0xc406784ef01ee))) (q (q (w 0x50c2f48ba68063 0x149e0b8844a89df 0xb341af8be90cc5 0x14a630f8c3d123a) (w 0x1b6a297c2370f4d 0x34387867f069a 0x65c0a182ba8a8b 0x7f60b281fd037e)) (q (w 0x2a5a2a8cbf508a5 0x310c12b4555822e 0x184416189608aef 0x8e611c89148587) (w 0x17aa2becb2110d5 0x1e8a2bfc233086e 0x57c594459d8afa 0x32a41dc45a78456)))) (q (q (q (w 0x66a2dec22b1476 0x39c08f45c596ea 0x297c0cd45cb89d6 0x173e12f8c988b9b) (w 0x266a2f9ca330049 0x18360a480cb051e 0x19a441d85b5009d 0x13e30f86010c12)) (q (w 0x13c0a0847b01fd 0x214c5ef887e809f 0x15ac2b388810c5b 0x112c33c46578ac2) (w 0xd9c562874103de 0x29ac24081450d2e 0x265422883ef09a6 0x26dc06580c3001a))) (q (q (w 0x2f7c401465f8552 0x197e42d865e8cc3 0x1a065e283670901 0x92349c64f0cbd) (w 0x15b42dc896b02b2 0x13a0acc0971a26 0x1984402404f89e2 0x19ec4f746618ff6)) (q (w 0x111c197801b00de 0x3fc0428141094a 0x1f143b28c670242 0x11ec3fd432f870a) (w 0x2b12197c32f094b 0x200c28788bf074e 0xb3400c8805065e 0xcbe3278a9710b6))))) (q (q (q (q (w 0x2cc32289af1005 0x2b1c04b894b0c62 0x216c166832f0b5a 0x193c54b8a6b14ae) (w 0x1982197c693022e 0x15842b58567022e 0x6a197c693065e 0x26941bb867b8696)) (q (w 0x16b462285130c22 0x20143fd88030c3a 0xde42b0856b0ace 0xb34351c1170d3b) (w 0x1a4c09a8693065e 0x51445f82de865f 0x1a4e32483ef0bbe 0x65c2f2824908a5))) (q (q (w 0xacc16f884d117e 0x1c3c306834d0d26 0x1a4e138881c85bf 0xbbc40d8bdf1025) (w 0x1ad60bf87f48d4b 0x1e12360c17f1035 0x193c3fa8a970582 0x38c0ac46c58c3e)) (q (w 0x29c43c3813d023a 0x566362864f1036 0x5660ac84f10d35 0x25440ce81ef02f1) (w 0x56434941798296 0x3416f81790d8a 0x1b4442d82cd0032 0x193c19782e10df2)))) (q (q (q (w 0xf243cb41599866 0x159c352881d02f3 0x5642ab85610ad6 0xcbc00c8c330d8a) (w 0x6520acc32f1562 0x2f1402b8249148a 0xf142f1812b0c9a 0x8dc1a38c9d0c96)) (q (w 0x230c4928a4b0196 0x159c2b58c33001a 0x1c0c35f86a30016 0xb8437a86fb0dee) (w 0xb3432781590342 0x8d44384159865e 0xf3c44085610016 0x56619781591032))) (q (q (w 0x2f1416fc3c509bd 0x8ac2698481132e 0x3dc58642e18552 0xcbc1568bc2865f) (w 0x2afc0b781970056 0x1a8e3678996879f 0x192c27f89ab0a05 0x1b843a086a30616)) (q (w 0xb3c12c800701ee 0x12aa367ca4b05a6 0x1e5c368c8ef175a 0x18c44ce86ff8eee) (w 0x2d942498293024e 0x641e786cf055a 0xb4c1708a4b059a 0x9721e7c159059e)))))) (q (q (q (q (q (w 0x143c09b870d1912 0x4de0b7837515c6 0x3340ce800900c5 0x193459081270a3a) (w 0x1a341de8317132e 0x15fc06640098d3e 0x18d45b38517051e 0xf8c357810715ae)) (q (w 0xabc18584ff0a06 0xb3c07b869f0012 0x1c52580b305a6 0xe9c004ca6904b2) (w 0xb4c170845d079e 0x215a031c159059e 0x1fb448040f788f6 0x59407b85ad012e))) (q (q (w 0x193c06680ad04ca 0xf141a387090d4e 0x49c2f186310066 0x124c1de89970c9a) (w 0x159c36782ad16ca 0xb8403185610ad6 0x56416982cf059a 0xb8400486ce80c7)) (q (w 0x2600582cf05a6 0x65c3d481650411 0x1dc40e5879111de 0x2d94149864d024e) (w 0x2c00481c1055a 0xb8403182cd0032 0x260ac82cf05a6 0x59443a88a310e5)))) (q (q (q (w 0x334056826507ce 0xc8c1a387090d4e 0x178c2f08033078a 0x265c55c864d024e) (w 0xab45b28493077a 0x15842b585670d9e 0x18c1708a4b0012 0x260ac82cf05a6)) (q (w 0x18e3878c9b0141 0x15ac1fb82490891 0x26b4031819b032a 0xd343878bc5191a) (w 0x9640038c9b0456 0x9ac0af40639496 0x1d241b386830d9a 0x2c842f186370e82))) (q (q (w 0x265c351864d132a 0x82652583bd0c92 0x106212ec26f1315 0x19e4268864b00ae) (w 0xae412e80c101f6 0x1b1c39387490de2 0x54c36186cb0d9a 0x1c52281970336)) (q (w 0x82413f8a4b04b2 0xa3c59084568413 0x14740af83b284d7 0x265c32685e30c6e) (w 0x262a137ca4b0c92 0x2b413243178fe2 0x2ec406643238466 0x147456b43a78572))))) (q (q (q (q (w 0x140c1f181071392 0xc8c1d380fb09fe 0x9fc5228197062e 0x1c1048a6904de) (w 0x9ac0318a4b04b2 0x1840958502820f 0xd1c06082098716 0x1bec381867d0d7e)) (q (w 0x6740b682e30dea 0x19341e281cb032e 0x96400383bd132e 0x5b60cf81a304d6) (w 0xd1c1ce8aaf09ad 0x1afc398820904df 0xb8c37a86fb0e06 0x7340ce8b07115e))) (q (q (w 0x9ac0b681c9056e 0x20f20b6c19f0346 0x41c0b681470b26 0x19340198366820f) (w 0x11820a3c3bd132e 0xae407e80fb0136 0x1c9c3a486f104ba 0x54c36586cd0d8e)) (q (w 0x26e2b3856b0326 0x3f64c5836708ad 0x99422883671319 0x3f419180a1064e) (w 0xecc0f9809b032a 0x9fc0318a4b148a 0x41c2b58567028e 0x1d04063825c8137)))) (q (q (q (w 0x652050c6830b12 0x1fca016c035005a 0x59c01684570052 0x51c13f809b0142) (w 0x159c2b580631496 0x1bcc1714029820e 0x19341e283470e02 0x159c2b5864f132e)) (q (w 0x1c0c398826e805b 0x22bc17186f50df6 0x193c01681cd160e 0x68c2b3856b08ba) (w 0xcc4cb402d833e 0xcc4574035877a 0xb401a81cd1316 0x193c22e81070052))) (q (q (w 0x1e5a016c00902b2 0x130404b881d1272 0x192c55780fb09f6 0x26343188a3b0f7e) (w 0xd9c14b8a650c8a 0x643278147148a 0x15ac2b08a4b059a 0x2494019800b0ace)) (q (w 0x178c51d409b9186 0xf9c2348c9d06e6 0x1c0c388883f068e 0xb8c37a86f90dee) (w 0xcc04d81a3033e 0x24942b0856b0ace 0x68400584331186 0x1c3278009005a))))))) (q (q (q (q (q (q (w 0x2202004c15904b2 0x19a404b85a1043e 0xcba016c6310bbe 0x71419681970056) (w 0x220c166887f12be 0x13c401686488143 0xb34004861f01f7 0x62419140fd82b2)) (q (w 0x1ce421b845507c2 0x2a4442987a30676 0x2b8c44085ad0cb6 0x13c401680a11106) (w 0x56400482cd0c3e 0x10d44a98496820f 0xabc08384d50d5e 0x964003864f01fa))) (q (q (w 0x1cc435982d3059e 0x284534888301f2 0x21c430f84f1005a 0x3f60ac82cd0012) (w 0xa3c6448b2112ad 0xb3401680a101fa 0x56443884f10c3e 0x2443886570012)) (q (w 0x65a050c0090026 0x191c43f81cb038a 0x187c278802d0b1a 0xb6156800b10e2) (w 0x214c43f8bdf0591 0x15ac2b3888101fb 0xb405041078ac2 0x2c43882351032)))) (q (q (q (w 0xb340ac8009020e 0x1d242ca86448013 0x66c01581530d9a 0xa7456281ef032e) (w 0x216c32786490552 0x18f400d83bf0c62 0x19b426e861f0cc6 0xb600482cd11c6)) (q (w 0xcec49e881108ad 0x4e45d78a188143 0x192414e8ac503de 0x16b400d802d10b6) (w 0x1994318863d0b42 0x193c30f84dd0cc6 0xb3400488e30cda 0x18c43f28648805b))) (q (q (w 0x139421d89d9175e 0x2433681af059a 0xb43ff8621060e 0x75a016c009035e) (w 0x16b427e882d0aea 0x68209cc4290cda 0x5660d7815388f2 0xcba016c009005a)) (q (w 0x179c0158b7b037a 0x14f41ba8197008e 0x150455f816f123a 0x13945c685a10b5a) (w 0x19b4166847910ee 0xb40ac8259000e 0x19ea016c009035e 0x27c42f785ff0c7a))))) (q (q (q (q (w 0x137429286630a9e 0x238c33680190c3e 0x4e442840478aae 0x15842b580470a82) (w 0x137450b40478032 0x28f209cc66d0c3e 0x11c01681c10cda 0x641668009035e)) (q (w 0x72c3d484ba82db 0x15040b78197028a 0x27ac2728175143e 0x70409c852102da) (w 0x6bc3368047005a 0x64166800909ee 0x272c36887648013 0xabc08b87851002))) (q (q (w 0x2400c83110552 0x260c420853e805b 0x114c22b85e10bca 0x65c0cd8b350492) (w 0x18341a6884d06a2 0x216c30f8a530e1e 0x163c0814139901e 0x148c322856d1146)) (q (w 0x17bc3188a9114a6 0x20742d680970cb6 0x198a016c02d0272 0x126c110866f0406) (w 0x13c430f8019005a 0x10c06c8550805b 0x40e1358abf02de 0x1dd409cc8ef1759)))) (q (q (q (w 0x4e43b6416d8f2a 0xe540b680b31436 0x19141bd858f0036 0x1804318863d08de) (w 0x1bfc2d68097158e 0x292c13581fb0206 0x1c30f80191396 0xc4415782a904b2)) (q (w 0x2faa09cc02d0012 0xac463785a106be 0x71443f416d8c3e 0x95a0bac1970e72) (w 0x214c0ba81898286 0x196c2f786031522 0x5b444085ad012e 0xc4415482970272))) (q (q (w 0x4e6278802d0012 0x250c1a6870f1919 0x5d65258259000e 0xb9a0c9c17f1039) (w 0x206c4b187390286 0x204c322858f072a 0x2b1c2f786030c62 0x64c2d6869b012e)) (q (w 0x9640b6826b02ea 0xb6004802d0272 0xb209ccc9b02e9 0xf3430d402d89e2) (w 0x96c0cec4b70222 0x9a42e5811f035a 0x20044e585550eca 0xaa415781170f0a)))))) (q (q (q (q (q (w 0x67e00c864f0622 0x1bba0e2c3010fe9 0xb940e241c980b2 0xb4004819f0c9e) (w 0x6762e5819c833f 0x9a4038810f0212 0x71600c87770f2e 0x72e4518d131071)) (q (w 0x67608f819d04b5 0x9a418187950eea 0x6743b641d78032 0x6413483031436) (w 0x67405981d6833b 0x40c0e28ac70396 0x272c12c80070c3e 0xa5c52582a9024e))) (q (q (w 0x13c400483150622 0xb4525826b03f6 0x15da0cec19f0012 0x65c1af82290286) (w 0x7160b78c6f04c2 0xcec13b87e308a1 0x220c0038ac710a6 0x22040e5887f053a)) (q (w 0xc4414b82a9038a 0x67c12c80090c3e 0x676278819d005a 0x29d4228851d1081) (w 0x114c06085e3131a 0x40c130819701b2 0x30655f816f18de 0x1aa206cc2f51039)))) (q (q (q (w 0x17a45dc82610762 0x258c22b8451015a 0x3640e58ac702fe 0x1c30f800b0182) (w 0x306004826b04b2 0x7ec06082f514e1 0x193c09c8a4b04d6 0x6740cf802d0012)) (q (w 0x12ac181825a805b 0x23bc2e58bad096e 0x49c3b887910552 0x21c418a83111396) (w 0x2400c802d0342 0xab4188402d8016 0xfba060c02d0012 0x2ac406cc1450566))) (q (q (w 0x2f12081c02d0182 0x73432241398456 0x25c0c9419d8c92 0x9a40d084f1033f) (w 0x178c318826102de 0x2400c8139033a 0x2c060802d0382 0x30623c802d8206)) (q (w 0x1e24060811713d5 0x40e01684f70012 0x16842d682b10a81 0x65c1148188839b) (w 0x2d520c4c16f04c2 0x214413580a118fa 0x17fc1ef8341073e 0x72c4fb853b10e6))))) (q (q (q (q (w 0x6242a0861d09b2 0x19b45d7866505f6 0x1e2443b8259000e 0xc4414b87e5055e) (w 0x3040e683070016 0x1394004802d0206 0xb60168159005a 0x253c050c47b0f15)) (q (w 0x159c33081170aae 0x306016856b0ac2 0x155c2a789a71009 0x243c441038ac2) (w 0x200c0e5869c82b3 0x40c0ac8189822e 0x30601685670182 0x20741368c3302f1))) (q (q (w 0x155c00c86610d4a 0x40e2b3856b0ac2 0x5e62b086931009 0x311427e83fd06a9) (w 0x200c337869b0652 0x5da0e6c7f50ff6 0x130426380970c62 0x2494622835f08ca)) (q (w 0x73417788191036 0x200a0bbc4330aae 0x5dc18081cd8396 0x159c2b5801915be) (w 0x5de0bc81030342 0x12b2060c02d0182 0x27c43bb87970552 0x137a0ebc5610032)))) (q (q (q (w 0x17a40f7c98d14ea 0x60413081e70bc6 0x9644518d1302ca 0x1dd447780aa83e7) (w 0x159c00c878b0f2a 0xa0415681f28157 0x56405588a302ca 0xc444e5812703ae)) (q (w 0x41c2b38009062a 0x23c2055c0c1005a 0x62c0acc9370cd6 0x75e2b088951286) (w 0x1584004881d02fe 0x7ce05580c1005a 0x5940c58aa902b1 0x1584004864f1286))) (q (q (w 0x566060802d0ace 0x204c098c5970261 0x1b042d68bdf072a 0x62e2b3856b0aae) (w 0x59457787e904c1 0x104a101c8a30c22 0xca433782f5113e 0xccc101878b1036)) (q (w 0x5640c581a1124a 0x96405581f30c3a 0x159c00480190182 0xc044024009805a) (w 0xb40d780470ac2 0x10a44f040ab8012 0x16b429281cd10a2 0x15ac2ab80190156)))))))) (q (q (q (q (q (q (w 0x6bc023866d0ace 0x27c2055c009005a 0xb42b0854108ee 0x72c43940c18012) (w 0x2ac12c80c10a4a 0x159c00481af008e 0x2600c802d0aae 0xd3424082df132d)) (q (w 0x13c090402d8552 0x177c4c4404789e2 0x29ac36d86490a5e 0x2e40068211041a) (w 0x11ec429404f8552 0x83428a802c8157 0x2422016c0090422 0x192c2818419081a))) (q (q (w 0x1c9c3a086a3061e 0x29ac36f86830dc2 0xb409a80c194ae 0x2410a820d0422) (w 0x1b12016c51510b6 0x15c0cc41358032 0x92411b8693109a 0x1d0412e86a30196)) (q (w 0x3436d86830dc6 0xd340048a670e1e 0x1924459869280af 0x924420819882b3) (w 0x17942298a7508a2 0x1c3c29e88b302e6 0x20720b9c1ed03d2 0x56414b81731546)))) (q (q (q (w 0x4d402b81e903da 0x30cc42d80090416 0xc04619813480af 0x1454558805780ae) (w 0x45c252402d805a 0x295c06084d30166 0x844106821510b6 0x45c5c5887e82b3)) (q (w 0x240ac880102e7 0x6ec2f5402d805a 0x73640281bb8a1e 0x9140e681bb0d25) (w 0x20f41f789730c86 0xb455880570296 0x3042698116805b 0x21c410a820d0422))) (q (q (w 0x216c01681a106f2 0x302016c0090016 0x15e10a820d0422 0x159c0bc8881112a) (w 0xb6004802d0ac2 0x5d40f582e10765 0x299c5258c9b069a 0x4dc07b887482f3)) (q (w 0x83406083410166 0x2c12c8007042a 0x240bc8a671496 0x8c40f740f78c9e) (w 0x293a0ddc5e30bd2 0x6ec13083b3148e 0x299c525816f040e 0x322404f893c839b))))) (q (q (q (q (w 0x7341a0850f026e 0x3dc0c9816f040e 0x243278a4b02f2 0x27e0058259000e) (w 0x187c166830901f5 0x6ec13040f79032 0x844103816f01ee 0x31f438b40fb9032)) (q (w 0x3ec1a08ae3026e 0x5bc10388190246 0x220c4408871046a 0x24327800b013e) (w 0x27e0168259000e 0x64c2738a1d03ad 0xbfc00d863d0c3e 0x15c40e866f1722))) (q (q (w 0x15842b388950a9e 0x27c42ab80090416 0xcc1b383c681f7 0x68446189250136) (w 0x299c02b80fb0137 0x159c0c78107112a 0xb404f85610ad6 0x45c1bc402d8012)) (q (w 0x84406084d302b2 0x27e42d8215041a 0x17bc31e88bb0035 0x6c205809c8183) (w 0x3ee26084e709f6 0x30400d85990021 0x16e404b863d12d6 0xbcc07d8019026a)))) (q (q (q (w 0x82c01685ad0ada 0xc040e540118012 0x27c0d08c330022 0x46016800b0012) (w 0x45c1ca81310fe9 0xb42d6856d0022 0x2c004809f0342 0x206c1e487948023)) (q (w 0x41e23d88128183 0x17542ba82710ff5 0x20f42c781070cde 0x30cc060872b0296) (w 0xb42d6820b0032 0x2c004809f0342 0x2404f8ab10022 0x33405681fa8023))) (q (q (w 0x49c18783bd006a 0x1c9c0598419061a 0x1b6c36f83410d42 0x854106805714d6) (w 0x299c5258259000e 0x163c4c2819e806b 0xbcc0e5839501f6 0x16b4299820b0ada)) (q (w 0xd40d08259005a 0x24008864f02f2 0x7ac371409f8016 0x61c2f4828104c2) (w 0x1ce449e89970b76 0x5fc08340b38676 0x68404f86c10166 0x5e45258a67006a)))))) (q (q (q (w 0x2c004864f0022 0x64402c875c8023 0x26dc061836f071e 0x18b41af82a90172) (w 0x14542b68c45022e 0x193c04188831066 0x20c00481730a66 0x21c401685330c9e)) (q (w 0xf8204fc00b0022 0x1ce463e8c6d0322 0x2ce1a0820d0676 0x29dc15480f70dd9) (w 0x193c0418009046a 0x2c438802d0a66 0x306008809f1002 0x6c31e84e7012d))) (q (q (w 0xbcc0e583950b2e 0x2cc05540c38b5a 0x27c06080c310fe 0x20cc44188710106) (w 0x24327800b0022 0x15a008c02d0a66 0x442b3810310b6 0x253c0c440838012)) (w 0x442b38557005a 0x838106 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,262469584605147276133123006482),(3,1491011),(4,1148534461332889648),(5,66527433515093),(6,67),(7,218259904036963),(8,9408848400464755884117),(9,15033172055),(12,163),(13,14631420108),(14,126455045562511),(15,69825901109295),(16,1108020213407473735),(17,7896161332229927927872),(18,9798992004),(20,20937795345360829513076504219590459436),(22,9408875428665696919637),(23,8117351107838344265780),(24,17613974827505671848963242545522057234),(26,31435650361172364341182513),(27,44531186570352089894741195944605319173),(30,77078245444448234050519202),(34,21103644626026188297274718012517597228),(35,1148544363246633143),(36,34088551882759),(39,262474724200222723926187745329),(40,67076719624269),(41,74357719601440902302056625),(43,3911160156921180725297),(49,4464499422138600955952),(50,8301998720050741059670),(51,32040260844942165887533129),(52,981897982155620454),(61,468429893160837165),(63,139649050722388),(64,7674764354758795968644),(65,5172581493176836525167826440822838),(69,936862533759131793),(70,311992928795593608199726792726),(73,2109620688964945342841769637093412),(75,1148555359436914878),(76,391858251249393671),(77,347123573562663658601538870213512649867302),(78,8781695140107338227888),(80,125358754963561),(81,314468810054886610900305330238),(87,5192928275960777912479512619638839),(88,4685932417413917630486),(90,1153049061915353199),(92,46733271146501),(93,74357940935338842264133787),(94,1026907036435193956),(97,77077544427637190096764980),(105,262463238002875739058695454724),(108,434221),(112,8275485593014081778220100504617026),(116,115461271560339),(124,14905446628856175190060),(126,9408879932257807892552),(127,126457260597391),(128,954868684588589140),(130,802216581217963555740656402436),(131,118210385477696),(139,1499188),(140,104463940591751),(143,77077212084470798561189940),(145,14905446628855638269990),(146,53331481567249),(150,123153825923159),(151,17614380473222771350600730371170795527),(153,959370086669647924),(156,3691421741),(157,1130498624762978356),(158,1148536116171227293),(159,105565331071029),(160,140202162667718),(163,450406696813559852),(167,262474724126350174289956085789),(168,77078024051998001306861576),(169,140202832740416),(170,95118829854772),(171,125905692565556),(173,125905155432500),(174,94569074032693),(175,468404601172123684),(176,125355869642884),(177,125355399610421),(180,4686022491054524137479),(182,631416523351488244923574501431),(186,3136225745947647639556),(187,77077285686770916743708726),(188,567500285984284721),(191,1581108),(192,100067236438150),(193,126456052433063),(194,126455515504774),(197,5172586442216910847288783145533492),(198,3173222820734921252885),(206,999469),(210,2040039),(212,67299590962999948704284397254835011650),(213,1806001728584532012),(215,123703179010133),(217,1148555360443424958),(218,16710942784),(220,468422195505561607),(221,3689731650950229508140),(222,35737819324436),(223,102266259734690),(226,40878264097689214006248261352998469680),(227,67074571878445),(228,262470492295739760873408970761),(229,1148544913941979318),(231,9445764402767389851686),(232,8449568138800999211060),(233,869299744127860893),(234,1010191111911868859714204352529),(236,9408879935014238224577),(238,17614319648279299544715391237986861060),(239,999920074428227738),(240,73752924623212613851259037),(241,15906668685),(251,110621361538171436483928110),(253,3910988997042844647428),(254,4949380888375986784327272558395440),(255,74357461319992925010387087),(256,4949492320208892375097999659401269),(258,4501284810151336271898),(260,87046238009404310476259337),(265,1783483730447704081),(268,2150173131189781296628164591108116),(270,572017632728326199),(275,8523710524),(283,14647097636781151133702),(284,74357940935341591244529716),(285,117108525654068),(288,2576128493783278118354723858382920),(289,9408965512754282086577),(297,12013838388),(298,12684927028),(299,1098981675118133300),(301,77077138351540448231825460),(308,140200551743650),(314,127008962355252),(316,631419243840446822990715346996),(318,77380660763244850986950711),(321,66524816007221),(322,119989355976497704240341045),(323,46734747738185),(324,120956816408637),(326,38085074491530736679968821),(327,57179235549189),(328,2576140869556192473976843096408108),(329,53330676514833),(330,1022421581635739802),(332,2150098845719558045365482201071620),(333,14905446628855638130717),(337,314468810091766577252920623133),(338,17614096554156082120668584334258864148),(341,35737148063773),(349,1098981124422737972),(350,1842030526073380910),(351,106115556941876),(352,9408947485158948487325),(353,1031422182813835316),(354,76775054650748760080130183),(355,105565801119797),(356,15034138720),(357,486445941139185717),(363,4464575976735867592721),(370,106115690905654),(372,106115691282594),(373,1148544911525945506),(374,314473344080171035315707240492),(376,1126023616599310493),(377,127008962699471),(379,13503588686185123004494),(380,8191210147225114222724),(382,105015642783906),(383,1153047412447191216),(393,67075779764269),(398,51682885427219),(400,37936842579973),(402,2150158273491089243907087965470759),(404,9408879921819226218658),(405,140754602909879),(407,2150183025642303247210969714434052),(408,9445804949459567386829),(412,2576128492272010163367046256451637),(414,69825498570825),(416,6778691661),(417,56631627522053),(418,633902378396425620482678194338),(420,11953940565911115702276),(421,1099004218328064201),(422,483381),(423,8560320698774203703348),(427,2039860),(428,69218825511269061469970484),(429,1026932878649892996),(430,122609976574048),(432,9445804946159421489325),(435,4021840607618468773892),(437,69825901289551),(438,55529364168754),(440,12027664488512367419398),(444,7896161326732369788982),(448,963883583378350214),(449,120410818969757),(451,29140078272532),(458,589330793846625478553500041268),(459,7248248883),(460,633899657833711636950239592593),(464,981897980276875409),(465,4058752127208505663561),(468,15053020595190753755202),(470,9371945894127059714095),(471,8265096218107266179157),(473,38085074315869460088864812),(474,16040058942),(475,882795697455374469),(476,32039744200983618242379794),(477,495453140528185399),(480,262473514794769751731304177668),(484,1148536115432800413),(485,9150598488138068787264),(489,172883715272948066173715475661048672256032),(490,1040457422635442381),(493,572014334059495469),(494,3959857172),(498,8523489359),(499,47834259382294),(501,112712895144081),(503,4026966052),(504,544991085417013256),(505,138003474981060),(507,382845554772074549),(508,936850986806395013),(511,14942785995908504469570),(513,1076487318427664566),(515,17614238560735380225243086713983975468),(522,53331481591825),(525,1182081069604059418390190195560087866774667280),(526,314465183056012789434508877878),(535,1157553209151201420),(541,1148553160010858686),(542,14757823148216879308818),(543,631423777755140872551546732710),(544,117112150016204),(548,382845554436513812),(549,544975690307780615),(551,119860458823823),(559,4095636603756207259692),(563,954868679756455989),(566,30225949688228049144086548),(575,13893091482),(576,7248289845),(584,572014334193557559),(585,8187813933),(586,70126183499344541804666933),(588,549493036447866899),(590,4686022491058282971183),(592,9445777913566272692397),(593,1004423677880803468),(595,2576168107864461350941290377101356),(596,9371959417022582866041),(597,1148530067917480081),(600,9408884439714115485872),(604,53332622712861),(607,999912377309855878),(617,55531041988661),(620,140203236532443),(621,572014332582895624),(623,4021840609816753848364),(628,3099219652964123844614),(630,207992666979528472166406479893),(631,90715279859765),(640,436900846203306001),(643,8523472967),(645,77380403053827703516528760),(646,436899197473005597),(648,2474706541639984282934696663859250),(652,9150598488138068492316),(653,1148524020469547170),(655,2576128492271714992946618216931372),(659,544992184660000775),(660,633902377326437833186682003509),(661,1062977070777794724),(663,65965089436714193438302656806399295492),(664,524947027412557952449688092727),(667,982956430863109539381197053958),(668,8523210791),(672,8486515701484524347494),(673,1071984270166769830),(674,32039670404996275724402692),(675,4685941425714160476215),(676,819740898182479925),(681,55529028624404),(685,486445391383535689),(686,38387305865356956431458324),(695,53332421566486),(696,32038895686787773938122796),(697,2150098844812753009199468085657604),(702,468421095390052357),(707,140202833838225),(709,391858252457369607),(710,67076987822125),(714,1639370194458083372),(718,17614380525220787062782634376695218194),(719,69825498636335),(723,262474722835028543485797179398),(724,1648378493358686254),(725,1648386740299874350),(729,490925348289355796),(733,468427692459982865),(734,2150150844943384313577632700710916),(735,4685941425715099918383),(736,69822545502228),(737,120410818715788),(738,257513290607170738262798024708),(740,1157556509833568396),(741,9408825854981244592180),(742,57177826181125),(743,982955826473932659667623084055),(744,990898032773185693),(745,631424986976031819071848169606),(760,124809335447748),(761,999903580679970948),(762,1103486374928408733),(773,1148555359436914863),(776,16443547700),(777,16443416628),(778,4685761259736484134940),(779,959379433189646493),(780,1062976521022120100),(781,936843840786145422),(789,103366643654796),(791,9408839363030676545588),(796,140203236507841),(797,69825297080375),(799,125351507066933),(800,136901412061238),(805,53332018831392),(808,2576138398512259912545276376047660),(809,572014332448677958),(812,172883549220882921580418994887790216724524),(813,1148548762098712766),(815,311997463042198432951757611056),(818,1153061708313116862),(819,990909030104334388),(821,32039670441030021149941781),(824,38386531043546420218265620),(825,69825498636368),(828,1751936540138848260),(830,1769950938648330244),(831,1787965337157812228),(832,30225802132296455516733444),(833,1751958533056086060),(834,1823994134176776196),(835,3318039),(836,1842008532686258180),(837,115459056885812),(839,122060488810638),(840,3136266277794537988117),(841,126456118952000),(842,9408884439714182586569),(843,1639370194458026028),(844,3318029),(845,1148544913472233662),(848,3252501),(849,1639365245648994348),(851,3350805),(853,172883549220882921580418994889439752601644),(854,468422194901843975),(855,262470492037476332793191841836),(856,3350807),(857,3318043),(858,100059853537332),(863,3318049),(864,125351036977204),(868,572014330837835784),(873,436896997912944672),(874,15906349178),(875,1769972931565568044),(876,35738289102901),(877,1783483730447679532),(878,14352044320389790793794),(879,1819512527466643500),(880,1842030525603495980),(881,32038895664264827462058000),(882,3285297),(884,14499618272979467206722),(885,71334740861516989099909265),(886,2398355985748178935845),(887,262470492295739760873408970758),(889,3187007),(894,262474723536031840985176899592),(898,3252549),(899,572010483352526865),(901,32946918338680239438708780),(903,5704687635),(905,14942322109752514502662),(907,14942340130748496445506),(908,14647120165776485146642),(909,14610298737421724516418),(910,53330676531229),(911,8191178622027722629265),(912,56631627382837),(914,468430991934283783),(915,3318097),(917,468429892288585781),(918,51683154108442),(919,32945590051500394952376348),(922,116561655931021),(923,9076843046387410526383),(931,572024226576769071),(938,468430992672604207),(944,572014334193311791),(945,778599035955807762952635420869437931649118533343051628588),(948,2150158270771006118245676999958572),(949,468429891147628597),(957,9150598491985956544632),(960,67625804152854),(961,32040371597466399528099869),(964,35738289086512),(965,125357748330601),(973,572024230267854903),(976,477438192128548917),(978,56631627276341),(980,9408623198495906701364),(981,262463237818372264576107577350),(982,3837386685926861160503),(983,990912328840544308),(984,1117012568181407864),(985,468427692459999249),(986,9408911450314413629510),(988,32038784970291784875917316),(989,55531176370249),(990,1148548762098589886),(991,30225949719762040749342724),(993,32038563600346354116870148),(994,53331213426705),(995,9408771809036131672116),(996,572017632325853206),(997,463926292795433015),(998,122105418783585388640698400),(999,1010191112170150298344103624736),(1001,6778486837),(1002,138001461469350),(1003,954868684588482621),(1004,55531042054197),(1005,69823350890549),(1008,2150150839201171146859929835552772),(1013,140201625632913),(1015,9408879935005714210835),(1019,9003056068993060544676),(1020,2576128494387851740156075537121346),(1028,1117016417612955768),(1040,1044961022799355956),(1044,9371972920119111884869),(1048,4362510356),(1050,105015105691788),(1053,140200014921894),(1054,59380608049188),(1055,14647106643980540108804),(1057,454916894383218705),(1058,21103705478201620884344289727344902164),(1069,876598),(1084,12885778485),(1090,136352328237109),(1095,1148554259388268664),(1103,17114456257),(1105,140203236565158),(1107,463922444504809545),(1108,8523595838),(1109,51682885672982),(1110,14362280022),(1111,7248453700),(1112,69825297276990),(1116,131401304367238),(1117,1099005318041018564),(1118,67624126308374),(1120,34088551882774),(1121,5839167508),(1123,8053751880),(1124,8053850184),(1125,136354542321736),(1127,851275997957562420),(1128,118208037281844),(1129,564567156693471051244406808628),(1130,30240126771220),(1131,6443139144),(1132,15100182600),(1133,6443155528),(1134,123709420126280),(1136,105558754000960),(1139,117108324327476),(1140,100061195862070),(1142,9371945894127060000910),(1143,9408636703796895031348),(1145,91820294733872),(1146,8053768264),(1147,69825498669118),(1148,4058752127208774099017),(1149,8117432178129195073589),(1150,53332622712849),(1151,8187715613),(1154,1040444),(1155,136903425425460),(1156,123314344760838651036319788),(1157,136903425425462),(1158,571992890495352870),(1159,8523358261),(1160,76775054650748760147484817),(1161,9371954913422083604622),(1164,1099005318040944767),(1165,46733271146516),(1166,77380661294670157846200375),(1167,572010484829143110),(1168,2150158270771006118240178636439596),(1170,5839167556),(1171,463922444504784918),(1172,292763116058705949),(1173,436900845800923153),(1174,9150539909450900611122),(1175,495452590638293065),(1176,941361730507317316),(1177,74961592098329422049026168),(1179,32989040255012),(1181,38386567995586860485615637),(1182,55531042127945),(1183,572010484829167686),(1184,574473396795619236593307623477),(1185,34088551882790),(1187,9371945894127059976334),(1188,1941626),(1190,1941631),(1191,1044961013336121397),(1196,46734747541533),(1199,8187813941),(1201,8412616123095850721344),(1202,544996034964373574),(1203,14905446623357811671084),(1205,1148555905367113890),(1206,77077544427636639535734946),(1207,454903698095915016),(1208,1040492),(1212,122058542899357),(1213,9003002017000097153220),(1214,882800645727559813),(1216,8412616117598292582454),(1217,8187912261),(1219,125907840344228),(1221,7248453652),(1222,884787),(1223,486445941139210300),(1224,959379433189515409),(1225,292768064666525749),(1226,679996),(1227,5704810556),(1228,140202431127709),(1231,9150598488138068394000),(1232,3578965623613214162973),(1233,38387305932921398081691714),(1234,1148553160883396798),(1236,604184865318429929676785188902),(1238,30240126844950),(1240,8560320698775009263749),(1242,3837359663229853835334),(1244,8523259933),(1246,115460667580563),(1247,1148553160883421371),(1248,172883549119463450153866410536890612072494),(1251,122057536102542),(1253,53330676531217),(1254,864776894657568821),(1255,47834460495901),(1256,1099005318040232005),(1257,13960077457),(1258,257515709381282297887949234194),(1260,1153061709118447799),(1261,9445881521099197178046),(1262,139652271947848),(1263,314470321470415540720478142508),(1265,571992890495377430),(1266,139650191425590),(1269,7896161326732369723446),(1270,74357940935341591244456059),(1272,126457259958377),(1273,463918595878494230),(1275,1153061709118496990),(1276,2619671861042086060036),(1277,117653515976756),(1279,136904834859108),(1280,4058752127208035786790),(1281,122060489080989),(1284,123706870472844),(1285,66527634972710),(1286,463926292795432998),(1287,117656200593472),(1289,1108012517295775942),(1290,8523726910),(1295,9445881510652762488994),(1296,9408956444524547850292),(1297,77380661402821424854696098),(1298,1182081069770091215976833608105109136569597956),(1299,9150566960191360868472),(1300,9408776315385343516724),(1301,47832917008403),(1302,8781663611061588770958),(1303,69825498669088),(1306,468430992672604215),(1307,1117015317564457080),(1308,831925025839625061987854589985),(1309,47832447205383),(1311,1153049061915754605),(1312,1153061705292939440),(1313,792728652710289550),(1315,38085074315869460290191404),(1317,107),(1320,9408879935014238273736),(1321,105557411676212),(1322,69827176046639),(1324,140200686092464),(1326,4095636594410358423596),(1330,47832447107091),(1331,401453),(1333,532539),(1337,468430992672219143),(1338,67075914219597),(1339,35737819324452),(1340,139650258681920),(1344,382851053202612229),(1345,117110202761270),(1346,7248191517),(1348,69825297129531),(1350,3557064733),(1351,7248289851),(1353,572024229395554336),(1354,69823350923296),(1356,3837359664329499680776),(1358,57177154953221),(1360,140202632241309),(1362,1144050652847546421),(1363,572024229395554366),(1365,113811265822860),(1366,127008023109777),(1367,5704917069),(1371,69821203193877),(1372,745532),(1374,69823350824992),(1375,544992183452041224),(1376,468429891751673909),(1377,6778626108),(1379,1148544913472413897),(1380,53331481927712),(1381,35737819275296),(1382,35738087776288),(1384,314473645905739022557040492616),(1385,14160666692),(1387,6107603012),(1388,9445881505702342918306),(1390,139654620708924),(1391,544985588530061384),(1394,631425288912419899384035377314),(1396,1117012568382709880),(1397,13892722828),(1398,69825297129527),(1399,1099008066954502340),(1401,8187813917),(1402,122408425186410819356295234),(1403,119688342092277903713206338),(1405,436900846203641888),(1407,1004420928631717972),(1408,69822679785517),(1409,106115355779234),(1411,884827),(1412,120409140994188),(1415,468430989786742820),(1416,468430990793498671),(1417,8523726942),(1418,140202430939293),(1420,114360954527884),(1424,57177826041861),(1427,1153061708849963198),(1435,3911092592480604028934),(1437,67077457584181),(1440,102266460979345),(1444,53331213131793),(1445,936845491127427217),(1446,38085074311363111413973031),(1447,3837386689776091471910),(1449,1099008066954502308),(1452,463922444504834121),(1456,53332421566496),(1457,13503588675189469765710),(1458,4362444832),(1461,122059683774639),(1462,56628540227606),(1463,981897982155816976),(1464,8523358237),(1467,215421516141055859897210675204),(1468,1153061707239112879),(1473,1148555359906676919),(1477,6778527797),(1478,1153061708313141438),(1481,292768064196575261),(1483,3837359656632313847816),(1484,12281798720),(1486,572010484829003831),(1489,46732935602205),(1490,9371648620261259255829),(1494,112711754293393),(1495,1153045214564819101),(1497,436884902144081949),(1500,10256777048639016419346),(1502,8187715629),(1504,14295171158),(1506,3557179437),(1507,391858251249369095),(1511,963883583378350223),(1513,2576128491667288936085707345477676),(1514,4464566973385440542788),(1515,46733808115741),(1518,16710631478),(1519,1148544913942175945),(1523,1153061705090981983),(1526,69826371133527),(1530,1918587497101152796676),(1533,16710983744),(1535,468414497783316497),(1536,3837359664329499680836),(1538,572013781216305199),(1540,116010960257179),(1544,544991083470569508),(1545,119687567288493311217205314),(1547,46733271146525),(1553,69825498636350),(1554,3959857188),(1556,463926292661215285),(1558,108862792409223),(1559,9076870068535266394247),(1561,5704687645),(1562,9076838537839242788999),(1565,468430989786742792),(1566,56629010030645),(1567,69825297096763),(1568,572024229798330447),(1570,140203236565190),(1573,139646432968758),(1575,1148540514217820232),(1582,14905446628856108105760),(1583,243207025671061508),(1584,262474420603564631530274086916),(1587,122059683774609),(1589,4685941425713019625527),(1590,2150158272886700134585218636455982),(1591,468430990793490487),(1592,1004416528169443470),(1593,113812205600913),(1595,572024229798355023),(1597,25994340339658275512434692),(1598,55531444805705),(1599,572013783632502857),(1602,468429890946179080),(1603,117110270566547),(1606,262463237744594294381683556356),(1607,2576170584953281332432423753203756),(1608,1026935627428962436),(1609,7248240693),(1611,14905541226988472623148),(1613,46732935602181),(1615,144297005627674729323200242695712247291910),(1616,5167947836),(1618,1031444175731146949),(1620,3099179116718851145732),(1621,25389656068923176257732614),(1622,28412966872730374338822148),(1623,69822679785519),(1624,9076838540037728813191),(1625,114358941220999),(1628,122406174444905658178486278),(1629,55529364185141),(1632,56628540252182),(1634,9150611947249702707250),(1635,1112493574183149725),(1636,463922444504735799),(1637,454903698095996936),(1641,973052910991602402545413726274),(1642,109963444289600),(1643,109955995140150),(1650,802216581217963559589350285382),(1655,33249297426088228964261943),(1656,4538394495273078022217),(1657,609138438975003871660595593416),(1661,136902620020800),(1663,136352394838070),(1665,7822266260750356062348),(1671,4649056922774018572317),(1673,140203236565127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159c041888d00ad 0x440bb80090022 0x250c0f58a468107 0x27c0c5809a813f) (w 0x292c5338057028e 0xb4327808304b2 0x440c785670ad6 0x15ac2b380fd0012)) (q (w 0x28fa008c02d0022 0x14541c2855b0af6 0x20e23c8010805b 0x237443b804f022d) (w 0x20c2a08009035e 0x327c59b404f8022 0x24741b483630376 0x82c01684e502de))) (q (q (w 0x21dc108820d0cda 0x267c21681af105e 0x150400482150c52 0x4427b804f13d6) (w 0x440d788dd0106 0x78c504402d8106 0x16b425885d90ada 0x10b4336820b005a)) (q (w 0x8543148083133e 0x1502016c0110012 0xb42ab85610962 0x854041899f085a) (w 0x44004820b0c52 0x2600881af02a6 0x1ff4008c301008d 0x2d045d6402d8012)))) (q (q (q (w 0x213c16b876f008f 0xb34550813d08f6 0x712027c0090032 0xc0c34388cf0246) (w 0x984025823301b6 0x5b44a18c6f04ce 0x11744348019009e 0x24080816f0c3e)) (q (w 0x243278aff060e 0x244338863005a 0x109c5a080a8805b 0x12ac550871f00fa) (w 0xaa4149876f009f 0x2443181010032 0x1f608b8301060e 0x11a041c0090ffa))) (q (q (w 0x32cc0c2883b047a 0x6c21380731632 0xa4c27584f30ede 0x20c08080190552) (w 0xc1c00488630ffa 0x11e00487fd022e 0x29dc09c80310379 0x85402d8abe8063)) (q (w 0x47407185f30ede 0x48c3e64027804e 0x82c2158b4a80b7 0x14c44e583150ede) (w 0x1a1401382cd04d2 0x21a400c8b6500b6 0x1c940b78a651056 0x1f1c1d040278012))))) (q (q (q (q (w 0x9a40888a4280b7 0x47c2e5805b0be6 0x4a43b788ef0c5e 0x40407a8031004e) (w 0x299418388690032 0x218c023886702de 0x9e004802d10c2 0x13fc0948a290edd)) (q (w 0x108c08084b90062 0x13cc664801b109e 0x299401384c109d6 0xb4430804702de) (w 0xc1c434801910ce 0x24a013c00910c6 0xe14247402d8296 0x228c47989868063))) (q (q (w 0xc4427802d10ca 0x2eb2016c3bf10c2 0xc04255802d0416 0xaa4149876f09e2) (w 0x218c01381010c52 0x243fe807d060e 0xb600487fd022e 0xb3404b863112bd)) (q (w 0x13c453b82a90dda 0x1f82018c02d004e 0x52c0a488650fde 0x218453b82a90272) (w 0x9c00488690062 0x1ecc3b74031805a 0x9409d896b010e 0x1804237835f06fe)))) (q (q (q (w 0x6443180970242 0x23440048ac7109e 0x23bc05240478c3a 0x1c400d8111079a) (w 0x172c556811f04b6 0xc0c13489cb0ede 0x21840808047059a 0x218c00c8031004e)) (q (w 0x218457f83070012 0x1402013c0090c9e 0x173c2b78717098e 0xa7416980f90db6) (w 0x85414989cb082a 0x1c4681404796ca 0x17cc1818269119e 0x172c477862f00b6))) (q (q (w 0x4a4023405b8032 0x233c0898108808f 0x109c0398b19014a 0x16c27584f30036) (w 0x404023876f11de 0x21a400c8031004e 0x2443183071056 0x1f5c3244027805a)) (q (w 0xc04318843b175e 0x1884336830713b2 0x9c2728009004e 0x9a016c0090ffa) (w 0x1224427403188f2 0x2474018886106ca 0x9c336800909ca 0x34c0cd4031805a)))))) (q (q (q (q (q (w 0x2ffc0308311029a 0xd8425e407d842a 0x1dbc02d85871682 0x64244884f00fa) (w 0xb34272882b10d2 0x2184515866d171a 0x72c43286d908f2 0x2e344df8a1f059a)) (q (w 0x18742d684d909ca 0xb412c803110ce 0x9c33680090032 0x25042778464804f) (w 0xc0402784ab0982 0x31141af85570032 0xa4c3b783070202 0x2f7c43081170552))) (q (q (w 0x1584433856710ca 0x24013856b109e 0x6c211809c805b 0x72c0c081f9134a) (w 0x16b430e8557005a 0x31141bb8d131146 0x15ac427856710ca 0x24013856110ce)) (q (w 0x1364198801a805b 0x218a018c5ad0cda 0x31141bb8031005a 0x159c433884f10ca) (w 0x2401385610ad6 0x9c1388814804f 0x2bfc294402d8012 0x193c2b0866f02fe)))) (q (q (q (w 0x16e0048027102a 0x3c40a187f7037d 0x4742f685f90b4e 0x13ac593878f16f2) (w 0x15e444f801b162a 0x1e841668865039e 0x21a400c817f187a 0x9c40a866f1056)) (q (w 0x213c0b785610012 0x16c430827d0e4a 0x219c2b0802d0ffa 0x2401388150cde) (w 0x9c31c8814805b 0x16e01684f10012 0xca465d896d10c9 0x227c520801b052e))) (q (q (w 0x5fc00c82eb0cde 0x19bc17a89db0c7a 0xb42d68027102a 0x243fe800900b6) (w 0x24013881504e2 0x2682013c4750013 0x3fc090402d855e 0xb6093802c80b7)) (q (w 0x1f60d1870b1925 0x1e2a041c6a70e11 0x2732049c9f107aa 0x2ef4385409b8552) (w 0x113c053409d92e2 0x1cac04e409f975a 0x27626284cb0c66 0x216a052c4210035))))) (q (q (q (q (w 0x2ae2c285810f36 0x2ce013890f10bd 0x1aa422b83210cf9 0x340248bb9031a) (w 0x1e22060c70f0456 0x216c39580570cbe 0x127202bc0271896 0x2744e082870bca)) (q (w 0x201461486331346 0x2bba066c00d10b6 0x163c26087f90042 0x25c44d183af1006) (w 0x13dc06686230e56 0x8602b885b001a 0x3361c681c90721 0x15a069c6ef15a5))) (q (q (w 0x9c43b340e3921e 0xd8c2ef896481ef 0x66207dcc770b46 0x14ba07ec05902e2) (w 0x30fc10b80b90a4e 0x11ba05cc1a3034e 0x34e1af836901a6 0x3f40e18761042d)) (q (w 0x105c37385370a4e 0x26d40668af515ee 0x3ec26084c501a6 0x2c4416e40d38e1e) (w 0x14dc47b80b906d2 0x1aec37486f30dca 0x4ac35c86b70d7a 0x13ec27f84170822)))) (q (q (q (w 0x216c00680fb01a6 0x84313805701ea 0x323c28840b981c6 0x66c0a28247041e) (w 0x1adc026812b0332 0x114c36e86ef0712 0x11bc218828708a2 0xcf428180cd06be)) (q (w 0x13626284c10e56 0x3402684110139 0x189c02b80f510b6 0x1c3c05c80e30042) (w 0x216c006872b1346 0x2cc66a402180ae 0x1e1a010c0210ff6 0x30cc3cf404d84e2))) (q (q (w 0x9c010890f00af 0x2ce6198784813b 0xa7c02c81690d5d 0x246c59b85e1066a) (w 0x3241c3895908ae 0x15c205cc4c5009a 0x22c414f865503ea 0xe1c4ac891b0bc2)) (q (w 0x2e413887870192 0x274059885b067a 0x9c0108057001a 0x15c619878c80af) (w 0xc1c44240218042 0x5e4014817480af 0xa664d845d0272 0x15143dc804b1359))))))) (q (q (q (q (q (q (w 0x241458089a30ff2 0x6c2608a02813b 0x1c3c64d809c8167 0x292c0148caf0e56) (w 0xa6010800d0506 0xb544c980490531 0xf1428f409d995e 0x115c22985c11316)) (q (w 0x326072847e8173 0x19ac124812f0a89 0x2e44828b0100c6 0x274657845d05b2) (w 0x9c42f870f10b2 0x1122031c00d1936 0x11740148063031a 0xdb426f40218042))) (q (q (w 0x9a417c4029978a 0x18e00c806b00e2 0x1baa04ec1ed14b9 0x31c205cc597084e) (w 0x641e440cd880a 0x38e5e0886c81a7 0x3ee25a84af0035 0x3fe15082b30db5)) (q (w 0x191421a83350e15 0x6fa080c45308ae 0x6417441038032 0x47e00c896a8223) (w 0x288a091c019119d 0x64194412f8032 0x4d600c8b028263 0x23ba09bc01905d5)))) (q (q (q (w 0x640ef413d8032 0xf600c803c828f 0xbf20a9c0190581 0x643d441598032) (w 0x5b600c871e82d3 0x2b620b8c01904d1 0x6457241738032 0x5de00c8b4082eb)) (q (w 0x74a0bcc0190ba1 0x6401741878032 0x62600c851a805f 0xbe20c5c0191451) (w 0x641a2418f8032 0x64e00c81fc8323 0x13a0cfc0190b95 0x34c45240198032))) (q (q (w 0x11d4619886c809f 0x32ec44841a18f3a 0x2bd419a85ba8347 0x69e20b84fb0ac6) (w 0x31cc0ddca371265 0x69c3be8225175a 0x30f416682d90dbe 0x202c1158bc5180a)) (q (w 0x68444e884704e2 0x217444c847510da 0x684411804f1046 0x69e452890f009f) (w 0x69c18380111109 0x5143514011809e 0x44443404f87de 0x2242008c47908f6))))) (q (q (q (q (w 0x93a0d3c4d3129e 0x163c2958143031a 0x18cc11583af0c8a 0x2bd427d41bf8ada) (w 0xb6436f81bb077e 0xbcc0df82cd05b6 0x117420b88431122 0x2174008889d108e)) (q (w 0x2f1443681a1110e 0x1c458441bf8456 0x6ec0c381110387 0x2ab41128bad0f62) (w 0x9c40df880a838b 0x4423a81c50efa 0x34e0d080d3114a 0x208a0d0c7d910b9))) (q (q (w 0x15b423a886d129e 0xc0400c40118022 0x6840088890837f 0x11e4069847510da) (w 0x1d840cd401188f6 0x47c01e40d382d6 0x4623e8010807b 0xe6a00ec01d0241)) (q (w 0x22405341a186ee 0x107c28541c58842 0x2ebc49941c98756 0x273c43641cd8cea) (w 0xc045d7843a839f 0x2f3a0e9c66d0c42 0x2020ebc9130802 0x330440540818112)))) (q (q (q (w 0x22920efc89904e2 0x78e26084c90c72 0x11ac1f48bc514b9 0x22a416d82d90f92) (w 0x76466241e98456 0x22640f181e9114a 0x9c4405822b16da 0x2d3a0f6c01110f6)) (q (w 0x78c0ef41ef8ac6 0x1a6a0f9c01110f6 0x4c617a8131111e 0x202c29981e9114a) (w 0x4443d827103be 0x77e41181f303da 0xeea0f4ccc91131 0x199444c85a10ac6))) (q (q (w 0x19bc26081e308c6 0x78e008887b05ea 0x7a400881d90345 0x9c44058add03c6) (w 0x77c008887b10ba 0xe431541a39046 0x128409a831b02ba 0x2c543d882ff130e)) (q (w 0x9c4405822b125a 0x15e417a889f0cde 0x229465d8891090a 0x68c138880b120a) (w 0x105c339415d9046 0x68c09584fe8347 0x22a416d86df0d7e 0x2294264885d113a)))))) (q (q (q (q (q (w 0x202c15a82a10566 0x21ec0ae882304e2 0x79c08f41a38022 0xf7c2db86af0cd2) (w 0x331c0a941df8c3a 0x54e26082f50312 0x54c52c813703d1 0xad43ce82711016)) (q (w 0x4443d885d0346 0x4de0ae82971046 0x211c242828510d9 0x167c36d84c9026e) (w 0xacc008887b114a 0x33fc0ae82a1113a 0x3ec0bc41539046 0x22420d1ca59113e))) (q (q (w 0x4bc146888f0696 0x3942fa82951132 0x4c4110821b198e 0x227452c818905ea) (w 0x19bc138880b0c9e 0xad43ce81531046 0x4be0ae8297026e 0x4c65d681c50f61)) (q (w 0x88c47d8aeb01f5 0x4bc18385c30262 0x4de552812e8263 0x40a0a9c0750151) (w 0x4743d8808701e2 0x101a078cc670242 0x2b341698503178a 0x217444e88471726)))) (q (q (q (w 0x131c097822b024e 0x4443d880b0986 0x2e0a0aec12f0972 0x47c03784270b92) (w 0x484043817301e2 0x171c4d240f18602 0x1b407980a90656 0x5c07881b10446)) (q (w 0x5e180811d0c42 0x166c528816303c9 0x5dc3d8801d00ea 0x3b4077883b0206) (w 0x21400b8025047e 0x1fac090811d010e 0xc1c16382930efa 0xa9c0ae830101ea))) (q (q (w 0x5e008812f026e 0x4bc00b84c10971 0x7602b812e802f 0x1df425580730261) (w 0x7415483010526 0x4bc09b80170f3a 0x15e49e8890802f 0x4427b8017091d)) (q (w 0x1abc31b8af2802f 0x265c269868080e7 0x1d641880cb0552 0x1df2077c485002d) (w 0xaa426080190526 0x3bc4368c330f3a 0x7409b8301025e 0x47c12181a681e3))))) (q (q (q (q (w 0x1df404f89d30446 0x2ba407884ff0252 0x188400b8301162a 0x30cc3ce8137003a) (w 0x5e09780ef10da 0x221a00ec0e7028d 0x1ec204fc0170906 0x197200ec809003a)) (q (w 0x10942cb85d90b42 0x3314077c017110e 0x2ebc260863305b2 0x1e7448788230cea) (w 0x221c008887b139e 0x66a078c22b002e 0x3bc2ee825f0aae 0x5c44384250b2e))) (q (q (w 0x3bc665889081df 0x18431980f10426 0x2ebc26088ab107e 0x1e7448788230cea) (w 0x2a04423889d139e 0x221c008887b0866 0x45418f40ef802e 0x2ebc07782970512)) (q (w 0x1e740e48179003a 0x243c4118675139e 0x5c443801110f6 0x4d418c897881df) (w 0x176c2b6805681e3 0x4443d84330b5e 0x114463f86ee81e7 0x2db408ac0d50866)))) (q (q (q (w 0xf7c07880f31132 0x22743bd85050a12 0x1e7433a84330b16 0x8ac00b8887139e) (w 0x1df2078c01110f6 0x724077801d07d6 0x273c3ce867501e2 0x243c4118017110e)) (q (w 0x2174452801110f6 0x7604f886d1016 0x139417a889f0399 0x27c43689cf0f3a) (w 0x5c443801110f6 0x158c61d401d803a 0x7600e8884813f 0x4443d8483039d))) (q (q (w 0x3be3ce8017110e 0x74138890f1045 0x44c30d40f1914a 0x7427281d281e7) (w 0x5c44380ef01e2 0x5c2448886803b 0x9ec40a4017803a 0x1c2c2638b58803b)) (q (w 0xa1c2408ab9028a 0x1eec154843307de 0x1d6115807481df 0x3e2078c4cf1881) (w 0xb4c09c87ab1972 0x32ac0b782a91286 0x1ce56180728227 0x4be06a80d71955)))))))) (q (q (q (q (q (q (q (w 0x7600b84870039 0x4c6131856f0ed1 0x5c0d2848710cd 0x44e1548112826b) (w 0x44a09bc487002d 0x35c06a8869001a 0x4d4115801d16da 0x22b400b81371216)) (q (w 0x304c664401d8022 0x2db441f8bfb050e 0x10cc5408017036a 0x44456801d0456) (w 0x24f40274113801a 0xaa441882370e8a 0x10cc006858b0226 0x13e00e8011115a))) (q (q (w 0x13e0278bdd002d 0x5c0d289ff0929 0x444568433127a 0x3ba089c01d009e) (w 0x740278113001a 0xb22027c011115a 0x5c008804f0916 0x13fc51c84fa8023)) (q (w 0x442468cfa809f 0x9cc32040ef802e 0x4400b80ef00ea 0x844374011803a) (w 0xe5c12640178022 0x226c0138874803b 0x2224010887c80eb 0x3be008800910de)))) (q (q (q (w 0x44e3ff80271019 0x4d6008802110cd 0xbdc2d484c50ca1 0x4de3198ac91526) (w 0x1c6421e83a516c5 0x1d3c57b82f6828b 0x57601087fc828f 0x18cc52a85390335)) (q (w 0x16045f6888282c7 0x2094013881682e7 0x21c4013888882f3 0x21dc01388a08313) (w 0xacc2d9801c834f 0x2bd457d8716803b 0x6a20d8cac9145e 0x2e5c1c98507066e))) (q (q (w 0x6c20d4c4170c66 0x15943b141b5824e 0x71631984df17a6 0xb6461284ed04c5) (w 0x24ec27441c98456 0x2dc40de89370092 0x6f615482d513c6 0x194203dc50f00f5)) (q (w 0xd94329836b05da 0x736008855f18fe 0xe320e7c99513e5 0x247a0e9c4111942) (w 0x1a0a0f1c6330626 0x33c02c869f02c6 0x1dac11780331952 0x52c612824b04a2))))) (q (q (q (q (w 0x6a202cc0110ad6 0x1d3409b812b00c2 0x32bc36b86df0d72 0x52c61289b9001a) (w 0x4aa0b1c0110ad6 0x1b5c54c86b900c2 0x2fb41a684ff14ba 0x15ac2cf89b90992)) (q (w 0xd3436f41a98022 0x34c35741e58b3e 0x194c20d807d00c2 0x11203ec0110ad6) (w 0x79403e814b184a 0x31fc1b586530e2e 0xd94008856b0016 0x339458380e0808b))) (q (q (w 0xd94008800b09be 0x82203ec6e10e12 0x74c1c68391056a 0x1b7c35f807d0822) (w 0xd94008856b001a 0x28045f381ee81a7 0x78c030841a81c3 0x194c022807b0d92)) (q (w 0x15ac0058c7f06d6 0xc42022c3650022 0x33c203dc20d1622 0xe743ab86490b56) (w 0x15ac1a6807d0dc2 0x318203ec0450022 0x1c84506836d067e 0x16dc3de407d80fa)))) (q (q (q (w 0x8442741e38d2a 0x21401241e58022 0x2144013885e83d3 0x1e7c013879083db) (w 0x7e6004886e83e7 0x11b2032c065102d 0x103c148401d803a 0x13ec589872d0256)) (q (w 0x1b7c0068af509fe 0x13ea0fec6830d6e 0x6444fb42038986 0x141c1f28bd48323) (w 0x107c2708190840f 0x932018c66d0062 0xe4a0c8c24b09d2 0x22aa02ec41700ba))) (q (q (w 0x24fc26488c30d22 0x33a109c7fd0413 0x402181050106 0x4fc0084001815a) (w 0x11ec01084668107 0x3bc482801108ea 0x2b623a847b08ba 0x2b605682a91031)) (q (w 0x2b422e890501dd 0x2b623c847b08ea 0x11ec427894f0f15 0x2b42b5855708ea) (w 0x2b42b581070022 0x16ec09540ad8022 0x25c426f86971592 0x1b7c34186bf0e82)))))) (q (q (q (q (q (w 0x841a687a510d2 0xc1c0f281351372 0x4409c847b015a 0x92407e40cf995e) (w 0x1924248855d0a6e 0x220461e82d90db6 0x33c46d88631106 0x32bc319847908ea)) (q (w 0x33e09c845d001a 0x33c23c847501dd 0x42067c47b08ba 0x2002077c47b02ba) (w 0x3bc40040fd88f2 0x33c077c47908ea 0x16ec4c18348819f 0x4dc0a2812b0006))) (q (q (w 0x3c35f874d0bd6 0x1b7c36b81ab0e0a 0x341a681630db6 0x8ac067853308ba) (w 0x844348caf03ca 0x18cc09c80ad060e 0x11ec23a80171372 0x218a001c011004e)) (q (w 0xfb410c401788f2 0x344548a15031a 0x1841f587728043 0x136c3958908820b) (w 0x8416c86e1020a 0x2b422e800d077e 0x11ec42988830272 0x22246578c330f26)))) (q (q (q (w 0x12fa010c011004e 0x30d408881870386 0x6c22280e71406 0x21fa082c35d0c46) (w 0x8408282f30e56 0x30cc23d88530f26 0x33c23a8003002e 0x9c40778479015a)) (q (w 0x2cc0284003815a 0x250c26f82cd077e 0x25c4224866b0e8e 0x214c1fb834d1602) (w 0x159c5d1878d08f2 0x1e2c31982f310b2 0x213c22e81ed13e2 0xc2b5847b08ea))) (q (q (w 0xc2b58cd70022 0x44056830708f6 0x5e24182c88007 0x8bc19f81b91951) (w 0xdb43b582510bd2 0xf0c1c940218296 0x2b64b885950d2e 0x2b4030812b0361)) (q (w 0x1b7c34186bf0e82 0x2b64dc800d069a 0x58a059c1c907b9 0x32bc09c80ad0f4a) (w 0xc43b848510a2 0x23040248190815b 0x2b450740498456 0xce2056c3070006))))) (q (q (q (q (w 0x97c2b7846b0a0e 0x1b6c1dc867f153a 0x13240b980b3063a 0x3465789b91846) (w 0x8ac51d84f70272 0x330414b812e819f 0x7643c688570346 0x3be2268003090a)) (q (w 0x3bc082c48510a9 0x29644ee40ef93ba 0x23441f8b210416 0x154c0af829701fe) (w 0x34077814b1976 0x2b406781390456 0x1712077c44d060e 0x250c2ca81eb024a))) (q (q (w 0x143448c8d0e92 0x169c05f80c5069a 0x3bc3c188d5150a 0x2b451d8139001a) (w 0x17437140058456 0x20fc1dc83211642 0xa8407f808d01aa 0x17609c822b001a)) (q (w 0x174024834d0765 0x1f3a024c0cf0272 0x1840958ac90da6 0x19e40f586b70336) (w 0x29944a181490d12 0x34024816702be 0x172024c22b1476 0x8ac0a58cbb02be)))) (q (q (q (w 0x74c23184fa80bb 0x1d244d685950786 0x3141a68689191a 0x235415a8a85017e) (w 0x34002805d0092 0x33c1158a3b0272 0x162268307015a 0x216447c81d91129)) (q (w 0x160c450863f090a 0x2b406780050b02 0x1600b844d0006 0x136c1c981d50dc5) (w 0x10e4190805f1642 0x12642f583b90b7a 0x2cc36d86e1001e 0x7343198caf0456))) (q (q (w 0x20a007c00d0272 0x6a2002c003000a 0x18cc0068045177a 0xc1c1648a83008b) (w 0x143ff88070106 0x34a024c4830006 0x7c41a685e9178a 0x1761d188a703de)) (q (w 0xb243ff8807060e 0xc0ec88051506 0x200c2428049101a 0x2f12046c0050106) (w 0x168406988f90bce 0x384332816b069a 0x201404684c105ca 0x200c541848503b2))))))) (q (q (q (q (q (q (w 0x19bc3ff8807060e 0xb240418049101a 0x1522046c003000a 0x20c3e982970346) (w 0x2340028049101a 0x26d433840058906 0x37c37e81fd0492 0x1acc4d680430096)) (q (w 0x1c3c36f8c8d0a8a 0xd3464d8caf120a 0x218443e81bd1866 0x4e4004800d10ee) (w 0xc00283790592 0x33c43740498022 0x2416480490016 0x44001800506f2))) (q (q (w 0xde40de80648093 0x1400480490952 0x3a025c0030022 0x243c43488d91372) (w 0x12a41bc804b0016 0x1400180490012 0x17c26d400f8022 0x2c3198cad05ee)) (q (w 0xcdc56040838022 0x1d3446c808317a6 0x154c0a78c250dae 0x21a4007814b0f4a) (w 0x12c0058a3b121e 0x1242548caf0272 0xde41158009001a 0x160088003000a)))) (q (q (q (w 0xa4a007c271102d 0x329405c40498552 0x1fac4cc84ab01f6 0x243c43e804b8602) (w 0xc3c880490ee2 0x20ec43e4049800a 0x164c0ee805902ca 0x309419f8229045e)) (q (w 0x52c3b5836d0596 0x1214428804910e6 0x21dc002800d089a 0x21f2024c2a90006) (w 0x440248009121e 0xb24002800f0006 0x16624180498006 0x14138890f102d))) (q (q (w 0x16400480490952 0xb2024c0030022 0x5c0248059801a 0x3c00240838006) (w 0x2182041c0830006 0x12415a8083182e 0x32408140498006 0x224210861b02b2)) (q (w 0xe0c4c8801a8107 0x56408c8024811b 0x39c2e1807100d6 0x17c40f040ad990e) (w 0x2e627a8ca502da 0x165c10083d111f5 0x32945b785f103c2 0x612064c60f01f6))))) (q (q (q (q (w 0x23c0488401188a 0x13cc0d981210faa 0xc044cc86210192 0x12143b680210eea) (w 0xa4c005875f0efe 0xc164890f0552 0x440248307000a 0x183c07d80b88123)) (q (w 0x274c04140ad815a 0x20e00180ad0842 0x844590800118bd 0x1ec0e9807d003a) (w 0x1412c8365039e 0x12400682a90016 0x186c01e40018022 0x10840bd83fd0802))) (q (q (w 0x16b452888a3188a 0x140258082803b 0x2e2c082403d8122 0x23ec079810a8097) (w 0x12ac00c84b5084e 0x844498301017a 0xaa4005803d0096 0x1241838005121e)) (q (w 0x294200cc0910022 0x43cb83010fd6 0x24428a84850f1a 0xb2448780190f3e) (w 0xc1c43c80050006 0x120c5c580190f2a 0x121466a80048003 0xf602280488033)))) (q (q (q (w 0x1a4a022ca790009 0xccc1c8815106ca 0x142dd841700c2 0x1402280f70092) (w 0x12c0b9803c8097 0x183c00080490032 0x112025c0030592 0x1740244045807a)) (q (w 0x11400e869280bb 0x145402e80050006 0x20a022c0051732 0x6402284c1037e) (w 0xb2400080050096 0x238200cc4850006 0x124005800504e2 0x83c19240458022))) (q (q (w 0x80c665896f172e 0x16ec20b8061066e 0x1412c87671036 0x12025c0490c7e) (w 0x114025805d84e2 0x2aac07d404b8002 0x1c60388223021e 0x264403881590955)) (q (w 0xf40108825052e 0x18fc00580051036 0x12c02280110092 0x400182c90032) (w 0x4002804d00ba 0x11402c80018906 0x1ab200cc0030592 0x8b4344836d0692)))))) (q (q (q (q (q (w 0x1abc38280c5017e 0x8341d4871b054a 0x24a456482ab0da6 0x1434153812710f2) (w 0x4005800d060e 0x4402480030592 0x1d5406940218032 0x6430c881d06ca)) (q (w 0x163c1a680d910f2 0x50c47f85df150a 0xb243e9881b151a 0x407a809b0006) (w 0x1413880210092 0x31fc4ef40018906 0x243c4374019925e 0x12400580010012))) (q (q (w 0x9c401140218022 0x40108003000a 0x121442840018022 0x42b58003000b) (w 0x137c4b840218022 0x1fec09c80b3007b 0x1324028859f089a 0x159c01089b90c66)) (q (w 0x44000856b090a 0x18940eb854a808b 0x22a42d082cd008a 0xc32784c917da) (w 0x144c01084f70aae 0x4008848513e2 0x1fec09789ac808b 0xa4c3c6876d003a)))) (q (q (q (w 0x23840b282a9005a 0x1144ee81d91146 0xc006848513e2 0x42b58021089a) (w 0x12143c5401d8022 0x5c0088001003a 0x28ec2a240178006 0x8ac5808c9b0b3e)) (q (w 0x219c43a889b112a 0x240008561100a 0x760018011002e 0x6c45c83fb0bad) (w 0x280c09080950416 0x10c260812b032a 0x1ae41df80510c96 0x163c26f87c30082))) (q (q (w 0x1b5c166866b0492 0x11244b8870f0a8a 0x2c0465787910182 0xfdc64d834d0c66) (w 0x21f43ff8c33129e 0x15ac2ab887710c2 0x5c00480010ace 0xf2010c0030022)) (q (w 0x32bc264863b00a2 0x159c10986331602 0x8400880170002 0x6c1fd81a0807b) (w 0x13ec2608a030242 0x250c1df8aaf059a 0x28ec3dc83330f7e 0x230c5d2870f0456))))) (q (q (q (q (w 0x22841fb8c9b124a 0x8401e886f101a 0x159c2b58557003a 0x4400b80090002) (w 0x1940d788d8803b 0xb244f584a90fb6 0x42b58003003a 0x7600880170012)) (q (w 0x18cc53a82410591 0x217c21981af15be 0x15ac428884f10b2 0x5c00480010ac2) (w 0x1512010c0030022 0x2c0404c82c90b3e 0x200c21981af1936 0x219444688731126))) (q (q (w 0x240008567003a 0x840018011002e 0x21844a7800e803b 0x5c00e80010aae) (w 0x2a24014400f8006 0x9c447082a91676 0x152c1af891f0bd2 0x144c31280510b42)) (q (w 0x18cc264859f17da 0x15ac2ab886f10ce 0x2400e80010ac2 0xa60078011002e) (w 0x32c1b3897114f1 0x253c461892501b2 0x15ac2ab800f0052 0x5c00480010ace)))) (q (q (q (w 0xb22007c01d0022 0x84001800f0912 0x6bc10482c8801f 0x3c43288731126) (w 0x5c004801d04b2 0x4400180010ace 0x19f2001c3570003 0x1aac35482110b9a)) (q (w 0xda411880b701b6 0x31ac2d2890d04ce 0x3410e85a302de 0x45a007c2d50ad6) (w 0x45c40540118002 0x760008238802f 0xeb2010c0010545 0xa7404686ab0112))) (q (q (w 0x193c12c8905052e 0xa616a8633038e 0x130426587910ee2 0x28544548af31396) (w 0xb5423a88ad10ee 0x11d440b403d8c66 0x21c201ec03d0083 0xf601e84750906)) (q (w 0x289a022c0010475 0x23b407389d3175a 0x331a024c11b128e 0x82c0bb85430326) (w 0x100c1cc80cd06fa 0x15b413a8611011a 0x24c42a1404b8002 0x308c16d8614809b))))))))) (q (q (q (q (q (q (q (q (w 0x1c5ce881f0546 0x4ca02cc00104b2 0x24340cb82290286 0xa7404e8a5d02ce) (w 0x151c48281c7052e 0x416a8633142a 0x164241812c80bb 0xf6000817f007a)) (q (w 0x62c02ccbad0149 0x1dc4032c999027a 0x1c6000847510fa 0x2ffc156828f065d) (w 0x272c14985bb042a 0x145401681f300e2 0x5e40d38259000e 0x12140f6856b02fe))) (q (q (w 0x120c0c440718002 0x4032407180e2 0x137c58381de80cb 0x10545288275189e) (w 0xab414e82cd05a6 0x272c09489f10126 0x1943b680470526 0x1e344cc885908ba)) (q (w 0x204c12c8007005a 0x428a817f090a 0x1ee01e807113ba 0x1d5c37482bd03a5) (w 0x31bc16985ab0e9a 0x282c50084c70986 0x1c0b78cc906ca 0x1dda03ec56b04b2)))) (q (q (q (w 0x1e5c44d804700ca 0x20e12c8007112a 0x16ec450833302a1 0x1c308804700c2) (w 0x246000856b04b2 0x942ed817d0099 0x40c19980450b62 0x26c415d852d02ee)) (q (w 0x184403f86770efe 0x9d4289817f089a 0x175a026c0010ada 0x174c31881751292) (w 0x72c30e85ad07ea 0x9d45288c451a26 0x25600080938ada 0x24404a804d0f3d))) (q (q (w 0x1c016807d0106 0x13dc22e848504b2 0x1cba026c56b00e2 0x1ba40e986451a1e) (w 0x2c442ef85ab0e9a 0x131c2618c6f146a 0x5bc66483651402 0x42b58259000e)) (q (w 0x244049881c8123 0x964026881f104a 0x1c422e848502fe 0x13601e807b0002) (w 0x1c402684830025 0x85404f404d807a 0x334c281407180c2 0x1c67785ab0e9a))))) (q (q (q (q (w 0xd945b0856304b2 0x12e42638bb305a6 0x1943ce82af024e 0x229444e80710efa) (w 0x1c6000817f1046 0x96403880951131 0x117416488a510ba 0x1345e08483090a)) (q (w 0x59c4b3403d807a 0x2bb2026c26704c6 0x18cc55e8a95094e 0x1360e0804c80f7) (w 0x11d4048c00113f5 0x12c0c14093807a 0xb1461689470246 0x12140eb817f010a))) (q (q (w 0x40e8404b8002 0x26402580248133 0xb3449580450eca 0x193c61184c90cee) (w 0xb43c2856b02fe 0x2a0c35a845d0592 0x401e800d0126 0x2662b587b28097)) (q (w 0x20143b283650f65 0x12c406809500ca 0xb2401687850ad6 0x2a0c24286b508ba) (w 0x401e800d0126 0x1e32025c0110906 0x5a049c827005a 0xc000804b007a)))) (q (q (q (w 0xf62b08b0e802f 0x21a4427800f10cd 0x31dc355404b90de 0x18cc10e801f0926) (w 0x1a3a00fca6b1496 0x108427d801b0982 0x9404280a70816 0xebc0bb8bad076e)) (q (w 0x1f14468877f0576 0x50c00f81ed03e6 0xd427b8611007a 0x400b89f10096) (w 0x21144fc81fa803f 0xcf42be82ad0ff2 0x241416a8aed12e2 0x292c00f807510ae))) (q (q (w 0x14544f8804b006a 0x7e0008017005a 0x1e6c2d0894d0729 0xf600080170c66) (w 0x6c12989ed0c89 0x2bbc45d852d0b1e 0xf443781f3075e 0x144c31182f30ada)) (q (w 0xb427b8611003e 0x7e0008017000e 0xcd401ec43713a9 0x4043858aaf14ea) (w 0x15ac4d182ad098a 0x2794482833d0c66 0x1ff440381130ff6 0x5c28a802d003e)))))) (q (q (q (q (q (w 0x243200fc001000e 0x137c3198a750bd2 0x169453584930c8a 0x18cc28a816f0f36) (w 0x40c39b81ba8097 0x18445a982bb0b2e 0x9d417986230a26 0x30ba03ac0010ada)) (q (w 0x1d40ad8025076a 0x226428986230ada 0x2bcc3ce88d10096 0x202c452863305aa) (w 0x5c23d801f10da 0x1ac438a401f8002 0x8cc539837101b6 0x243413385a30a6a))) (q (q (w 0x5bc10e800f18d6 0xa6a025c0ab05aa 0xe8203ac127036a 0x13c40cf80631556) (w 0x430882bb02ee 0x3024145825680c7 0x47402d81410c12 0x1e74278871d059a)) (q (w 0x5c004861100c6 0x108404540638002 0x5dc0818bad0036 0x111c34580e901d6) (w 0x16c0a0408b8002 0x1e7438e82cd09e2 0x288401284470116 0x1df4031815702b6)))) (q (q (q (w 0x30c23d885d0f8a 0x400b801f0012 0x19dc05a8a14803f 0xb542bc842b09ee) (w 0x21f43ff87070ee2 0x21ec00b83070012 0xebc48c405b803e 0x427b80170c22)) (q (w 0x3c03a88750f22 0x2443e805b10a2 0x21ec3ff886110ee 0x7e0038017003e) (w 0x16e000817f02f1 0x104453a8ab70079 0x404385864b066a 0xcf44b8819d098a))) (q (q (w 0x204c40f856b1346 0x5c3198515102a 0x11ec000817f0002 0x205a01ec00700b6) (w 0xf402dc00102fe 0x5fc411403d803e 0x400f803d00c7 0x15ac56f8ad0803f)) (q (w 0x1ff41bc84330c66 0x117400b8515173a 0xf9c38980f8807b 0x1e041568bc7117a) (w 0x1914326898d16ee 0x2bbc461858f0066 0x15ac2b083331136 0x10cc005802d08a2))))) (q (q (q (q (w 0xf4437880d1142 0x5c00480070c22 0xb0a019c001003e 0xf600088210c0e) (w 0x5c432d834f031d 0x31c1e0408b8002 0x140c21988c308a2 0x12e4263812716c2)) (q (w 0x5dc47e877c812b 0x223c57485970bae 0x16d404584c109d6 0x1e7401e8169036e) (w 0x14541c28579012a 0x400b886d113a 0x2e7445284f7091e 0x7c22e80171016))) (q (q (w 0x274440e40338066 0x18442b0845112e2 0x10cc00488250046 0x5c22e817f102a) (w 0x18c019801f0002 0x62a00fc0010066 0x5c48340338002 0xc00f403d8002)) (q (w 0x151c23c8860803f 0x5fc40a81f90ac2 0x7c4318001002e 0x1cd44d44063802e) (w 0x27452e810f02ce 0xfb414b829d055a 0x15ac50a89051152 0xb5430888d7070a)))) (q (q (q (w 0x144c0bf881503f2 0x5c00f88670ada 0xd64577408b8002 0x12244b8858f16a6) (w 0x218c308808b0966 0x5c43381f9003e 0x1f5c482408b8002 0x21b40fc80630116)) (q (w 0x400b817f007a 0x18e0008154807b 0x342045c00104ad 0x430940958002) (w 0x27e00086108137 0x952052c00102b5 0x448340ad8002 0x2d600081228167))) (q (q (w 0x234a05bc00111a1 0x447340b98002 0x2fe000813c817b 0x294a060c00117e9) (w 0x40b440c38002 0x31e0008666818b 0xe52064c0010f5d 0x430a40cb8002)) (q (w 0x33e0008274819b 0x9e2017c001005d 0x415f40d18002 0x36600082ba81a7) (w 0x4ca06dc00102fd 0x409d40df8002 0x39e00086c081c3 0x67a074c0010d69))))))) (q (q (q (q (q (q (w 0x401a40eb8002 0x220c00781888003 0xc443400f90a6 0x4c40c847b001e) (w 0x3e06d801f0592 0x168c48681c70cb1 0x18cc16a821d0b4a 0x282c0d784a90796)) (q (w 0xd60b786290012 0x452077cb710a31 0x3c44f9889d01ae 0x18cc219848b1192) (w 0x158c3d640d7915a 0x158c1b2866d015e 0x35c24588c9114a 0x36c01a88ad003e))) (q (q (w 0xf40078479002e 0x740f38102801f 0x165c547801b14ba 0x16841f680cb0b1e) (w 0x18cc50a8aed038e 0x221c40c818905aa 0x33c06d82f30c46 0xb2400981a50a26)) (q (w 0x7c00b809f1102 0xab422f401d801e 0x24144548a15053a 0x2bc0f38180815f) (w 0x28542d0854d185e 0x35e23c801c8197 0xa5c0cb81430115 0x2bc482820d02ce)))) (q (q (q (w 0x122400e40f185aa 0x32c2fe80f081e7 0xb5407988510ad6 0x12a41e585130ada) (w 0x240d780d710ea 0x7400b809f0c52 0xf606d803d001e 0x17f42fd89bd0049)) (q (w 0x23c1be8a2c8197 0x43a06bc4e30b5e 0xf5c5a980ad815a 0x1dec03485971176) (w 0xbc40018899013e 0x22a034c5f70bf6 0x32c0528b530daa 0x27c2fe806901ae))) (q (q (w 0x15b401888a50c66 0x432034c0031132 0x16c408180b50176 0x5c04f877b19e6) (w 0x27e2b680cf0a26 0x153420089c70301 0x16bc2718a1301ae 0x144c2448069013e)) (q (w 0x11e400188990ada 0x229423c801701de 0x3c44c856d0062 0x208c01e801d0006) (w 0x3e06d803d0006 0x76007801f01f9 0x744f580031015 0x3e00f800f002e))))) (q (q (q (q (w 0x221a00bc1f910d9 0x2443e401d8312 0x4c00e401f90f6 0x3e008800e8063) (w 0x8cc2c8867f028d 0x112c486897100be 0x2a9c10681f10336 0x213c3198a15015e)) (q (w 0x1c2b3804b08f6 0x1ff416a886910ca 0xf60718475001e 0x285455384c10051) (w 0x1e4416a863315da 0x1dc4242885100ea 0x218445688770e0e 0xa6003803d0ffe))) (q (q (w 0xa601480411029 0xa4431847510e1 0x10c06040298022 0x59c59082670336) (w 0x40578aa7108a 0x18cc01684930c8a 0xf602582d50156 0x19a020c029000e)) (q (w 0x24f420e8abd09f2 0x24141a0820718da 0x11ec4c087fb15ae 0x1040078803000e) (w 0x3c05080290156 0x31f41a080a28083 0x3c43f888305aa 0x104400847b10a6)))) (q (q (q (w 0x3172020c029000e 0x24142658717053a 0x227400388a90682 0x202c44882d511ee) (w 0x3940bb404b801e 0x9403581091a06 0x1240438085016a 0x1e7405b8aed0982)) (q (w 0x1c1c3be804b024e 0xa4327880b089a 0x147a020c041110e 0x18cc1a08451033a) (w 0x3c40d8819103e 0xa43fa847b12c6 0x106008800f0082 0x21cc41785670079))) (q (q (w 0x21c443d8029102e 0x104048800f0082 0x13a014c00301b6 0x14464b80190e4e) (w 0xb442c085a307b6 0x156428788a91626 0x202a00cc6330992 0x2e74541403d8022)) (q (w 0x2d941e94041870a 0x132431980510b3e 0x71402087fa8093 0x200c11380190b1a) (w 0x14402480110616 0x5cc2cf88a91512 0x18cc01484c9173a 0xda00cc00f001a)))))) (q (q (q (q (q (w 0x1a6404a805f067e 0x1b6c36f86a1107e 0xf201bc0d5001a 0xa400c803d973a) (w 0x22a40fa80cc8033 0x207c01084c91626 0x66014800d0032 0x44401856706f1)) (q (w 0x3c014845d173a 0x8a010c029007a 0x3c40d88230ace 0x117400c80210047) (w 0x6606d80030052 0x4e00c80130051 0x200a00cc0031121 0x11e400940218022))) (q (q (w 0xf600788730053 0x22a2020c5610a8d 0x12143c5805d099e 0x6bc43280e705aa) (w 0x84007803d0026 0x660078019001e 0x5bc2df86591219 0x22a450a83ed0b02)) (q (w 0x18cc2b3858d05aa 0x8a406f40218032 0x59c0cb890d0286 0x2414057830f052e) (w 0x159c2c6802100f6 0x8600c82d50c66 0x8400884710ffd 0x10c63d40218026)))) (q (q (q (w 0x66c0cb890d0056 0x2bc058820d02ce 0x3400982d5006a 0x218400c8567060e) (w 0x27aa015c0210052 0xa401580358022 0x86010801309ee 0x8601080291159)) (q (w 0x84009847900b5 0x36c00188228043 0xae24180128053 0x20fc38d865311ad) (w 0x118c0b38c11029a 0x133c266829d013a 0x24143cd80b1015e 0x13dc02082d515da))) (q (q (w 0x18cc2c68013035e 0xd400c80210ace 0x13dc006802b10d2 0x8400981af08ba) (w 0xf606d8786806b 0x8a020c0db103d 0x8422e802b01b6 0x4c4658023806a)) (q (w 0xd602f883e8027 0x21b400987bb0031 0xc01180210056 0x6603c803e8027) (w 0x249a010c4c70971 0x36c4124023898e 0x217c242886e8057 0x2cc00b40438026))))) (q (q (q (q (w 0x3c08240178026 0x9c239885c8093 0x1943b64005800a 0x204c42c80468097) (w 0x1214025404f890a 0x144638567009e 0x1600b8049001a 0x126166804d02e1)) (q (w 0x12e24280931025 0xc2026c2d30e39 0x1400980170096 0x1600980310086) (w 0x12021c0d30345 0x4400188e901b6 0xca002c0170906 0x232025c0bf00b2))) (q (q (w 0x13e4888c73016a 0x108464880fb12f5 0xc1441a89d300d6 0x5dc04d8bad009e) (w 0x1e7c3bf80d9001e 0x11d443e802d008e 0x212c450809b070a 0x203444985691112)) (q (w 0x1fc0078013060e 0x44009802b0026 0x1f143b8402b800a 0x34016879100ca) (w 0x128c04b404f804e 0x31c31e835b0076 0x3c07d801b0882 0x18dc16782048077)))) (q (q (q (w 0x79c2c980dd006e 0xa5c05a898f0216 0x116c05c833307ae 0xefc1c2878b0136) (w 0xd7c0684037801e 0x182430287b50116 0x3ec01b801a80a3 0x13cc0478120806f)) (q (w 0x164c490813080b3 0x2d44c78c0103ce 0xefc2b78333052e 0x6c01b845b0172) (w 0xb4028805901f6 0x1e2c3e28999001a 0x114012809b070a 0x5946584037801e))) (q (q (w 0x8a4303801b04c2 0x5c405a808b0c2e 0x9401b82cd0606 0x18744cc809b008a) (w 0x661a98018806f 0x38409081ff0189 0xec27980970cb6 0x1164017403b8c3a)) (q (w 0xc0c0b8807712fa 0x9c01b80190076 0x4c1c286290062 0x99c01a871a8033) (w 0x102c0b282030332 0x16442048055059a 0x13cc1be808f00b2 0xbc07d883d07be)))))))) (q (q (q (q (q (w 0x1140d681db004a 0xbe007814302c2 0x2daa01ac0390159 0x5c401a80fb09e6) (w 0x640178063018a 0x3431480310f16 0x1de40078013070a 0x20c2d687c50eea)) (q (w 0xc401683850f16 0x4c007800d0c52 0x90c029401980ca 0xf5c05383f30be2) (w 0x16b430e8cb3010a 0xf5c054402f884e 0x2f4076845b02ee 0x26c01780250886))) (q (q (w 0x3b405e402f884e 0x32cc054802502ee 0x6c213802f07b2 0x962d6861d134a) (w 0xbe111842702a5 0x127c05e81e90235 0xd6c00d84eb0192 0x3c0128171005e)) (q (w 0xeac2108080804b 0x1bc01f4025804a 0x10bc2a1402f86a6 0x5c40bb818100da) (w 0x26944df860b13ee 0xe0400d84eb0c7a 0xd600a85ad0c3a 0x13cc04489bf07f1)))) (q (q (q (w 0x9401780350842 0x150a017c5ad0c3a 0x2a40c0811f0486 0xe0401a842713a6) (w 0x5c400a85ad0c3a 0x9401c806315d6 0x11c3af8015805e 0x1f400c87990f2e)) (q (w 0xb41c2878b004e 0x343148031009e 0x3c00980050056 0x66c14e8b4c8033) (w 0x85414989cb190a 0x1e14032876500c2 0xb400c88071006 0xe14314878b0062))) (q (q (w 0x4c006802b000a 0x1f14018400d801e 0x4c03280030efa 0x226400a877c8033) (w 0x22b415780710526 0x11d4018880b0f3a 0x6400983850006 0x440158005001a)) (q (w 0x594260843e801b 0x20fc0248a65063a 0xd7c38d8717144a 0xfc454c8203067e) (w 0x18420b85bb0132 0x19430e85ad0ece 0x1f2c2b48043103a 0x6600780e70082))))) (q (w 0x36c40e80150ecd 0x1f2c00c803d1692 0x18a40138031141e 0x39c0748007070a) (w 0x14014800f0026 0x2c00d0056 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3837359663229048381489),(1,249),(2,123159597989972),(4,17114497145),(5,66527433515093),(6,123159597187137),(7,229),(8,183),(9,127),(11,1736788),(13,14631420108),(14,1117015861346697302),(15,1117010369560166486),(16,436896997912879133),(17,463924093772226582),(25,140201692471441),(37,140202363560081),(38,436884901674213405),(43,9150611947251380666441),(57,17614319690372887694802181665719681053),(97,12885426230),(109,193),(117,140202430668945),(124,14905446628856175190060),(137,819724409534857270),(241,9408884439712907468990),(251,110621361538171436483928110),(329,53330676514833),(350,1842030526073380910),(417,56631627522053),(511,14942785995908504469570),(697,2150098844812753009199468085657604),(702,468421095390052357),(718,17614380525220787062782634376695218194),(733,468427692459982865),(877,1783483730447679532),(1044,9371972920119111884869),(1055,14647106643980540108804),(1111,7248453700),(1125,136354542321736),(1146,8053768264),(1182,55531042127945),(1234,1148553160883396798),(1333,532539),(1381,35737819275296),(1382,35738087776288),(1456,53332421566496),(1458,4362444832),(1515,46733808115741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1412c80db0185 0x5a002c017001a 0x1134002c0050906 0x10dc2ce8572800f) (w 0x15f453585930bd2 0x159c00088af127a 0x159c0058113000a 0x209423d885f1052)) (q (w 0x4c450884b1126 0x740088005001e 0x224c2b3800b003e 0x4c0038005114a) (w 0x11e400f4001801e 0x224c45285670016 0x1c002800f0026 0x2447a40018002))) (q (q (w 0x7da005c0070002 0x20fa006c0130046 0x1b6c3ab800d0686 0x2d945658acd057a) (w 0x3600281290526 0x6a00ac42b0065 0x3e44d281e307fe 0x131c18a861d059a)) (q (w 0x16b42ba84ff0986 0x4a45b2800d1132 0x227400a877d042a 0x1c00488471122) (w 0x84039400d801e 0xabc5b08b65009a 0x2274006879d024e 0x1c0048891108e)))) (q (q (q (w 0x2c411885d001e 0x4004880b110e 0x3ac025400b800e 0x342dd877c801b) (w 0x2444885690676 0x3c00380050002 0x345eb879c801b 0x24448833b1046)) (q (w 0x1c00780050002 0x2c0008009110e 0x232a005c011000e 0x400580070012) (w 0x2e23c800a801b 0x2c00f843300ad 0x140008009001a 0xc0078013000e))) (w 0x1b6 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h44 h46 h58 h59 h62 h64 h76 h79 h92 h108 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4056,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨⟨(R Z298 u69 69),Z4134,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1452 21),(R u108 Z2261 108),Z3322⟩,⟨(R (R Z696 u46 46) u142 142),(R u79 Z1598 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨(R Z983 u84 84),Z1813,(R u37 (R u21 Z2716 21) 37),Z3942⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 Z1223 120),(R u120 Z2047 120),(R u121 Z3038 121)⟩,⟨⟨(R (R Z400 u68 68) u80 80),Z4160,(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,(R u62 Z1507 62),(R u101 Z2313 101),Z3415⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1659,(R (R Z2563 u58 58) u178 178),Z3670⟩,⟨(R u21 Z1045 21),(R u37 Z1875 37),Z2806,Z3983⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,(R u121 Z1280 121),(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨Z466,Z1540,Z2382,Z3475⟩,⟨(R u85 (R u65 Z875 65) 85),Z1729,(R (R Z2619 u59 59) u179 179),Z3810⟩,⟨Z1076,(R u37 Z1906 37),(R u120 Z2888 120),Z4000⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4114,(R u20 Z160 20),(R u20 Z160 20)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2183,Z3259⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1576 u15 15),Z2416,Z3525⟩,⟨(R Z932 u84 84),Z1770,(R u20 Z2656 20),Z3899⟩,⟨(R u85 Z1111 85),(R u37 Z1959 37),(R u57 Z2924 57),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4060,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1180,Z2009,(R u121 Z2944 121)⟩,⟨⟨(R u79 Z335 79),Z4140,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1475 85),(R u108 (R u76 Z2267 76) 108),Z3327⟩,⟨(R (R Z718 u74 74) u80 80),Z1608,(R u108 Z2472 108),Z3641⟩,⟨(R u20 Z992 20),Z1822,(R u101 (R u85 Z2742 85) 101),Z3947⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1235,(R u120 Z2054 120),Z3052⟩,⟨(R (R Z405 u68 68) u80 80),(R u62 Z1513 62),Z2325,Z3424⟩,⟨Z797,(R u37 (R u1 Z1678 1) 37),Z2589,Z3701⟩,⟨(R u21 Z1053 21),(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56),Z3987⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4098,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1305,(R u121 Z2109 121),(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z478,(R Z1550 u126 126),Z2388,Z3493⟩,⟨(R u20 Z897 20),Z1737,Z2630,Z3817⟩,⟨(R u21 Z1081 21),(R u37 Z1915 37),(R u120 Z2894 120),Z4005⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4118,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u92 Z1372 92),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3263⟩,⟨Z650,(R u79 Z1582 79),(R u79 Z2421 79),Z3559⟩,⟨(R u20 Z942 20),Z1775,(R u20 Z2663 20),Z3904⟩,⟨(R u21 Z1130 21),(R u37 Z1970 37),(R u57 Z2928 57),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4066,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z1193 20),Z2022,(R u121 Z2981 121)⟩,⟨⟨(R u79 Z346 79),Z4145,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1490 85),Z2276,Z3353⟩,⟨(R u79 Z764 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2511,Z3647⟩,⟨(R u20 Z1001 20),(R (R Z1843 u44 44) u164 164),(R u62 Z2770 62),Z3951⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4084,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1248 57),Z2064,Z3105⟩,⟨(R u1 Z414 1),Z1517,Z2368,Z3430⟩,⟨Z830,(R u101 (R u65 Z1704 65) 101),Z2593,Z3755⟩,⟨(R u85 Z1062 85),(R u101 Z1892 101),(R u120 Z2839 120),Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3227⟩,⟨(R Z482 u12 12),Z1557,(R Z2404 u15 15),Z3503⟩,⟨Z903,Z1755,Z2644,Z3822⟩,⟨(R u85 Z1103 85),(R u101 Z1935 101),(R u120 Z2904 120),Z4011⟩⟩,⟨⟨⟨Z287,Z4124,Z287,Z287⟩,(R u92 (R u76 Z1426 76) 92),(R u108 Z2250 108),Z3300⟩,⟨(R u79 Z660 79),(R u79 Z1587 79),(R u79 Z2427 79),Z3601⟩,⟨(R u20 Z946 20),Z1787,Z2676,Z3908⟩,⟨(R u21 Z1142 21),(R u37 Z1974 37),(R u121 Z2932 121),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4070,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1216,(R Z2034 u56 56),(R u121 Z3028 121)⟩,⟨⟨Z370,Z4151,Z370,Z370⟩,Z1501,(R u101 Z2304 101),Z3378⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u92 Z1637 92),Z2551,Z3663⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),(R u108 Z1849 108),(R u120 Z2792 120),Z3955⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4088,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1268 121),(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨(R u1 Z421 1),Z1521,(R Z2378 u126 126),Z3470⟩,⟨(R u21 (R u1 Z849 1) 21),Z1725,Z2610,Z3767⟩,⟨(R u85 Z1068 85),(R u101 Z1898 101),Z2850,Z3996⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4108,(R u20 Z151 20),(R u20 Z151 20)⟩,Z1341,(R u108 Z2154 108),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z533 u12 12) u15 15),Z1566,Z2411,Z3519⟩,⟨Z928,Z1760,Z2649,Z3854⟩,⟨(R u85 Z1107 85),(R u101 Z1940 101),(R u120 Z2909 120),Z4034⟩⟩,⟨⟨⟨Z291,Z4128,Z291,Z291⟩,(R u92 (R u76 Z1436 76) 92),(R u108 (R u76 Z2256 76) 108),Z3317⟩,⟨Z677,Z1592,Z2444,Z3610⟩,⟨Z962,Z1799,(R u120 Z2685 120),Z3912⟩,⟨(R u85 Z1156 85),(R u101 Z1987 101),(R u121 Z2936 121),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4057,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1169 85),(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4135,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u21 Z1461 21),(R u108 (R u76 Z2262 76) 108),Z3323⟩,⟨(R (R Z697 u46 46) u142 142),(R u79 Z1599 79),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3633⟩,⟨(R Z984 u84 84),Z1814,(R u37 (R u21 Z2719 21) 37),Z3944⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4076,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1224 120),(R u120 Z2049 120),(R u121 Z3039 121)⟩,⟨⟨(R (R Z401 u68 68) u80 80),Z4161,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,(R u62 Z1510 62),(R u101 Z2317 101),Z3417⟩,⟨Z791,(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u58 58) u178 178),Z3689⟩,⟨(R u21 Z1046 21),(R u37 Z1878 37),Z2823,Z3984⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4093,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1288,(R u121 Z2100 121),(R u62 Z3167 62)⟩,⟨Z469,Z1543,Z2383,Z3488⟩,⟨Z883,Z1732,(R (R Z2620 u59 59) u179 179),Z3811⟩,⟨(R u21 Z1077 21),(R u37 Z1908 37),(R u120 Z2891 120),Z4002⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4115,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2188,Z3260⟩,⟨(R u79 Z645 79),(R Z1577 u15 15),(R u79 Z2417 79),Z3545⟩,⟨(R Z933 u84 84),Z1771,(R u20 Z2657 20),Z3901⟩,⟨(R u85 Z1112 85),(R u37 Z1960 37),(R u57 Z2925 57),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4062,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1182,Z2011,(R u121 Z2945 121)⟩,⟨⟨Z336,Z4141,Z336,Z336⟩,(R u85 Z1481 85),(R u108 (R u76 Z2268 76) 108),Z3328⟩,⟨(R (R Z719 u74 74) u80 80),Z1609,(R Z2485 u80 80),Z3642⟩,⟨(R u20 Z993 20),Z1831,(R u101 (R u85 Z2745 85) 101),Z3948⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4081,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1239 57),(R u120 Z2056 120),(R u92 Z3087 92)⟩,⟨Z406,Z1514,Z2356,Z3425⟩,⟨(R (R Z798 u12 12) u15 15),(R u101 (R u65 Z1692 65) 101),Z2590,Z3703⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R Z2830 u56 56),Z3988⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4101,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2112,(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨Z479,(R Z1552 u126 126),Z2390,Z3495⟩,⟨(R u20 Z898 20),Z1750,Z2641,Z3818⟩,⟨(R u21 Z1083 21),(R u101 Z1932 101),(R u120 Z2896 120),Z4006⟩⟩,⟨⟨⟨Z284,Z4119,Z284,Z284⟩,(R Z1393 u75 75),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3295 120)⟩,⟨Z651,Z1583,(R u79 Z2424 79),Z3560⟩,⟨(R u20 Z943 20),Z1782,(R u20 Z2667 20),Z3905⟩,⟨(R u21 Z1131 21),(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4067,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z1194 20),Z2024,(R u121 Z2982 121)⟩,⟨⟨(R Z349 u69 69),Z4147,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1493 85),(R u37 Z2287 37),Z3357⟩,⟨(R u79 Z765 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3649⟩,⟨(R u20 Z1005 20),(R (R Z1844 u44 44) u164 164),(R u62 Z2771 62),Z3952⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4085,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u57 Z1251 57),(R u57 Z2067 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u1 Z415 1),(R u62 Z1518 62),Z2370,Z3447⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,Z2594,Z3756⟩,⟨(R u85 Z1064 85),(R u101 Z1894 101),(R u120 Z2840 120),Z3993⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4105,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1316 92),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3231⟩,⟨(R Z483 u12 12),Z1558,(R Z2406 u15 15),Z3505⟩,⟨Z908,Z1756,Z2645,Z3823⟩,⟨(R u85 Z1104 85),(R u101 Z1936 101),(R u120 Z2906 120),Z4012⟩⟩,⟨⟨⟨Z288,Z4125,Z288,Z288⟩,(R u92 (R u76 Z1430 76) 92),(R u108 Z2251 108),(R u120 Z3308 120)⟩,⟨(R Z669 u69 69),Z1588,(R u79 Z2428 79),Z3606⟩,⟨Z954,Z1788,(R u120 Z2678 120),Z3909⟩,⟨(R u21 Z1143 21),(R Z1983 u167 167),(R u121 Z2933 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4071,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u120 Z1217 120),(R Z2035 u56 56),(R u121 Z3029 121)⟩,⟨⟨(R Z374 u136 136),Z4153,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1503,(R u101 Z2307 101),Z3380⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u92 Z1643 92),Z2553,Z3665⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),(R Z1867 u68 68),(R u120 Z2795 120),Z3956⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4089,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨(R u65 Z450 65),Z1529,(R Z2379 u126 126),Z3471⟩,⟨(R u85 (R u65 Z862 65) 85),Z1726,(R (R Z2615 u59 59) u179 179),Z3769⟩,⟨(R u85 Z1069 85),(R u101 Z1901 101),Z2851,Z3997⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4109,(R u20 Z153 20),(R u20 Z153 20)⟩,Z1353,(R Z2168 u74 74),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z534 u12 12) u15 15),Z1571,(R u79 Z2412 79),Z3521⟩,⟨Z929,Z1761,Z2650,Z3866⟩,⟨(R u85 Z1108 85),(R u101 Z1941 101),(R u120 Z2910 120),Z4035⟩⟩,⟨⟨⟨Z292,Z4130,Z292,Z292⟩,(R u92 (R u76 Z1439 76) 92),(R u108 (R u76 Z2258 76) 108),Z3318⟩,⟨Z683,(R u79 Z1595 79),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3611⟩,⟨Z980,Z1808,(R Z2697 u84 84),Z3913⟩,⟨(R u85 Z1157 85),(R u101 Z1988 101),(R u121 Z2937 121),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4058,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1170 85),(R u101 Z1999 101),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z331 79),Z4136,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1462 21),(R u108 (R u76 Z2264 76) 108),Z3325⟩,⟨Z706,Z1601,(R u108 Z2462 108),Z3635⟩,⟨(R Z985 u84 84),Z1818,(R u37 (R u21 Z2720 21) 37),Z3945⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4078,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u120 Z1228 120),(R u120 Z2051 120),(R u121 Z3040 121)⟩,⟨⟨(R Z403 u80 80),Z4166,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1511,(R u101 Z2320 101),Z3418⟩,⟨Z792,(R u37 (R u1 Z1672 1) 37),(R (R Z2567 u58 58) u178 178),Z3690⟩,⟨(R u21 Z1049 21),(R u37 Z1879 37),Z2824,Z3985⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4094,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1294,(R u121 Z2102 121),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨Z476,(R Z1548 u126 126),Z2385,Z3489⟩,⟨(R u20 Z894 20),Z1734,Z2625,Z3813⟩,⟨(R u21 Z1078 21),(R u37 Z1911 37),(R u120 Z2892 120),Z4003⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4116,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3261⟩,⟨(R u79 Z647 79),(R Z1578 u15 15),(R u79 Z2418 79),Z3548⟩,⟨Z936,Z1773,Z2661,Z3902⟩,⟨Z1128,(R u37 Z1961 37),(R u57 Z2926 57),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4064,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u20 Z1187 20),Z2016,(R u121 Z2974 121)⟩,⟨⟨(R u79 Z343 79),Z4142,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1484 85),(R u108 (R u76 Z2269 76) 108),Z3351⟩,⟨(R (R Z720 u74 74) u80 80),Z1614,Z2488,Z3644⟩,⟨(R u20 Z995 20),(R (R Z1839 u44 44) u164 164),(R u101 (R u85 Z2746 85) 101),Z3949⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1242 57),(R u120 Z2057 120),(R u92 Z3096 92)⟩,⟨(R u1 Z408 1),(R u62 Z1515 62),Z2359,Z3427⟩,⟨(R (R Z799 u12 12) u15 15),(R u101 (R u65 Z1698 65) 101),Z2591,Z3752⟩,⟨(R u85 Z1060 85),(R u101 Z1890 101),(R u120 Z2837 120),Z3989⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2117,(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z480 u12 12),Z1553,Z2394,Z3496⟩,⟨(R u20 Z899 20),Z1752,Z2642,Z3820⟩,⟨(R u21 Z1085 21),(R u101 Z1933 101),(R u120 Z2902 120),Z4007⟩⟩,⟨⟨⟨Z285,Z4121,Z285,Z285⟩,(R u92 Z1421 92),(R u108 Z2201 108),(R u120 Z3298 120)⟩,⟨(R u79 Z656 79),(R u79 Z1585 79),Z2425,Z3598⟩,⟨(R u20 Z944 20),Z1784,(R u120 Z2674 120),Z3906⟩,⟨(R u21 Z1133 21),(R u37 Z1972 37),(R u121 Z2930 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4068,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z1199 20),Z2026,(R u121 Z3026 121)⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,Z1496,(R u37 Z2290 37),Z3372⟩,⟨(R u79 Z766 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2541,Z3651⟩,⟨(R (R (R u20 Z1010 20) u28 28) u148 148),Z1845,(R Z2776 u56 56),Z3953⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4086,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1256,(R u57 Z2070 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u1 Z417 1),(R u62 Z1519 62),Z2373,Z3449⟩,⟨(R u21 (R u1 Z842 1) 21),Z1723,Z2606,Z3757⟩,⟨(R u85 Z1065 85),(R u101 Z1895 101),(R u120 Z2841 120),Z3994⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4106,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,(R u92 Z1325 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z528,Z1560,(R Z2407 u15 15),Z3506⟩,⟨Z926,Z1757,Z2646,Z3824⟩,⟨(R u85 Z1105 85),(R u101 Z1937 101),(R u120 Z2907 120),Z4015⟩⟩,⟨⟨⟨Z289,Z4126,Z289,Z289⟩,(R u92 (R u76 Z1432 76) 92),(R u108 (R u76 Z2253 76) 108),(R u120 Z3310 120)⟩,⟨Z671,(R u79 Z1589 79),Z2429,Z3608⟩,⟨Z955,Z1791,(R u120 Z2679 120),Z3910⟩,⟨(R u21 Z1144 21),(R u101 Z1985 101),(R u121 Z2934 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4072,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u120 Z1218 120),(R u120 Z2043 120),(R u121 Z3036 121)⟩,⟨⟨(R Z377 u136 136),Z4156,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u62 Z1504 62),(R u101 Z2310 101),Z3384⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u92 Z1650 92),Z2560,Z3666⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),(R u37 Z1873 37),Z2798,Z3958⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4090,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1274 121),Z2086,(R u121 Z3143 121)⟩,⟨(R (R Z455 u74 74) u75 75),Z1532,(R Z2380 u126 126),Z3472⟩,⟨(R u85 (R u65 Z868 65) 85),Z1727,(R (R Z2616 u59 59) u179 179),Z3773⟩,⟨(R u85 Z1073 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2886 120),Z3998⟩⟩,⟨⟨⟨Z154,Z4111,Z154,Z154⟩,Z1355,Z2170,(R (R Z3237 u59 59) u191 191)⟩,⟨Z618,(R Z1574 u15 15),Z2414,Z3522⟩,⟨(R Z930 u84 84),Z1762,(R u20 Z2651 20),Z3868⟩,⟨(R u85 Z1109 85),Z1957,(R u120 Z2911 120),Z4036⟩⟩,⟨⟨⟨Z293,Z4132,Z293,Z293⟩,(R u92 (R Z1442 u84 84) 92),(R u108 (R u76 Z2259 76) 108),Z3319⟩,⟨Z688,(R u79 Z1596 79),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3612⟩,⟨Z981,Z1810,Z2700,Z3915⟩,⟨(R u85 Z1166 85),(R u101 Z1995 101),(R u121 Z2938 121),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4059,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z334 79),Z4138,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1470 u157 157),(R u108 (R u76 Z2265 76) 108),Z3326⟩,⟨Z717,Z1606,(R u108 Z2467 108),Z3639⟩,⟨(R u20 Z990 20),Z1819,(R u101 (R u85 Z2736 85) 101),Z3946⟩⟩,⟨⟨⟨Z35,Z4079,Z35,Z35⟩,(R Z1229 u84 84),(R u120 Z2053 120),(R u121 Z3041 121)⟩,⟨(R (R Z404 u68 68) u80 80),Z1512,(R u101 Z2322 101),Z3420⟩,⟨Z793,(R u37 (R u1 Z1677 1) 37),Z2588,Z3694⟩,⟨(R u21 Z1050 21),(R u37 Z1885 37),(R Z2828 u56 56),Z3986⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4097,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1296,(R u121 Z2106 121),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z477,(R Z1549 u126 126),Z2387,Z3491⟩,⟨(R u20 Z896 20),Z1735,Z2628,Z3816⟩,⟨(R u21 Z1080 21),(R u37 Z1912 37),(R u120 Z2893 120),Z4004⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4117,(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3262⟩,⟨(R u79 Z648 79),(R Z1579 u15 15),Z2420,Z3550⟩,⟨(R u20 Z941 20),Z1774,(R u20 Z2662 20),Z3903⟩,⟨Z1129,(R u37 Z1969 37),(R u57 Z2927 57),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4065,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u20 Z1188 20),Z2020,(R u121 Z2980 121)⟩,⟨⟨(R u79 Z344 79),Z4143,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1487 85),(R u108 Z2270 108),Z3352⟩,⟨(R (R Z723 u74 74) u80 80),Z1620,(R u57 Z2490 57),Z3645⟩,⟨(R u20 Z996 20),(R (R Z1842 u44 44) u164 164),Z2753,Z3950⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4083,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 Z1245 57),Z2059,(R u108 (R u92 Z3098 92) 108)⟩,⟨(R u1 Z411 1),(R u62 Z1516 62),Z2362,Z3428⟩,⟨(R (R Z800 u12 12) u15 15),(R u101 (R u65 Z1703 65) 101),Z2592,Z3754⟩,⟨(R u85 Z1061 85),(R u101 Z1891 101),(R u120 Z2838 120),Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4103,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2126,Z3211⟩,⟨(R Z481 u12 12),Z1554,Z2399,Z3500⟩,⟨Z901,Z1754,Z2643,Z3821⟩,⟨(R u21 Z1086 21),(R u101 Z1934 101),(R u120 Z2903 120),Z4008⟩⟩,⟨⟨⟨Z286,Z4123,Z286,Z286⟩,(R u92 (R u76 Z1423 76) 92),(R Z2222 u75 75),(R u120 Z3299 120)⟩,⟨(R u79 Z657 79),Z1586,(R u79 Z2426 79),Z3599⟩,⟨(R u20 Z945 20),Z1785,Z2675,Z3907⟩,⟨(R u21 Z1140 21),(R u37 Z1973 37),(R u121 Z2931 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4069,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1206 u56 56),Z2029,(R u121 Z3027 121)⟩,⟨⟨Z369,Z4149,Z369,Z369⟩,Z1500,(R (R Z2299 u46 46) u173 173),Z3375⟩,⟨(R u79 Z770 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2547,Z3661⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),(R u108 Z1846 108),(R u120 Z2791 120),Z3954⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4087,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u121 Z1265 121),(R u57 Z2074 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u1 Z420 1),(R u62 Z1520 62),(R Z2376 u126 126),Z3469⟩,⟨(R u21 (R u1 Z847 1) 21),Z1724,Z2607,Z3765⟩,⟨(R u85 Z1066 85),(R u101 Z1896 101),Z2849,Z3995⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4107,(R u20 Z147 20),(R u20 Z147 20)⟩,(R Z1339 u74 74),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z532,Z1562,(R Z2408 u15 15),Z3517⟩,⟨Z927,Z1758,Z2647,Z3825⟩,⟨(R u85 Z1106 85),(R u101 Z1938 101),(R u120 Z2908 120),Z4016⟩⟩,⟨⟨⟨Z290,Z4127,Z290,Z290⟩,(R u92 Z1433 92),(R u108 Z2254 108),(R Z3313 u126 126)⟩,⟨Z674,(R u79 Z1591 79),Z2435,Z3609⟩,⟨Z956,Z1797,(R u120 Z2684 120),Z3911⟩,⟨(R Z1154 u151 151),(R u101 Z1986 101),(R u121 Z2935 121),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4073,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1222,(R u120 Z2045 120),(R u121 Z3037 121)⟩,⟨⟨Z383,Z4157,Z383,Z383⟩,Z1506,(R u101 Z2311 101),Z3412⟩,⟨(R (R u79 Z774 79) u80 80),(R Z1656 u80 80),(R (R Z2562 u58 58) u178 178),Z3668⟩,⟨(R u21 Z1044 21),(R u37 Z1874 37),(R Z2804 u126 126),Z3960⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4091,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,(R u121 Z1277 121),(R u121 Z2093 121),(R u121 Z3144 121)⟩,⟨Z465,Z1538,(R Z2381 u126 126),Z3473⟩,⟨(R u85 (R u65 Z873 65) 85),Z1728,(R (R Z2618 u59 59) u179 179),Z3774⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1905,(R u120 Z2887 120),Z3999⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4113,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1358,Z2181,Z3258⟩,⟨(R (R Z639 u5 5) u15 15),Z1575,(R u79 Z2415 79),Z3524⟩,⟨(R Z931 u84 84),Z1765,Z2655,Z3896⟩,⟨(R u85 Z1110 85),Z1958,(R u57 Z2923 57),Z4037⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4133,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1449 21),(R u108 Z2260 108),Z3321⟩,⟨(R (R Z695 u46 46) u142 142),Z1597,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3613⟩,⟨Z982,Z1811,(R u37 (R u21 Z2710 21) 37),Z3917⟩,⟨(R u85 Z1167 85),(R u101 Z1996 101),(R u121 Z2939 121),Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
