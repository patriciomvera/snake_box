import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (lf 57349) (lf 16980123837) (lf 1612349146651181094) (lf 3539297)) (node (lf 10403094675) (lf 5436448837) (lf 7449927727) (lf 1925283)) (node (lf 1351843) (lf 1531274456545771588) (lf 17249018073) (lf 1351843)) (node (lf 1450033) (lf 14832853205) (lf 3211559) (lf 1450033))) (node (node (lf 13221798021) (lf 581699) (lf 136905372803301) (lf 3211631)) (node (lf 7822230218758660702340) (lf 5436465223) (lf 1657386792527724592) (lf 1597632)) (node (lf 25841275035655) (lf 1540282755446358086) (lf 1711436586065690716) (lf 25841275035655)) (node (lf 3959857203) (lf 6510338127) (lf 3375413) (lf 3959857203))) (node (node (lf 2751537159) (lf 125907840311429) (lf 1941613) (lf 3375485)) (node (lf 10805780629) (lf 1712209) (lf 811059) (lf 2031811)) (node (lf 1433773) (lf 136904298930391) (lf 141304224751857) (lf 1433773)) (node (lf 1466519) (lf 1585320401457348640) (lf 3457353) (lf 1466519))) (node (node (lf 13758505101) (lf 5436399685) (lf 139104396091565) (lf 16644177936)) (node (lf 2214813719) (lf 1080987069898670284) (lf 9224480056518695862450) (lf 131956697071716)) (node (lf 15906218125) (lf 16846119067) (lf 3252619) (lf 15906218125)) (node (lf 16845889723) (lf 1603340847750594596) (lf 3408215) (lf 16845889723)))) (node (node (node (lf 1335429) (lf 1564735) (lf 127008828350631) (lf 3391845)) (node (lf 1220629) (lf 7315628109) (lf 132507191861423) (lf 11274838056)) (node (lf 1351717) (lf 121510599237843) (lf 1024123) (lf 1351717)) (node (lf 62125695639569) (lf 15101305045) (lf 3375401) (lf 62125695639569))) (node (node (lf 2617434119) (lf 1630403) (lf 1080992019110461608) (lf 3408241)) (node (lf 1677910023) (lf 7449862223) (lf 141303419363537) (lf 15302393956)) (node (lf 15503532199) (lf 119311441748167) (lf 139105067180221) (lf 15503532199)) (node (lf 12550824083) (lf 6376087639) (lf 3506485) (lf 12550824083))) (node (node (lf 22541666230281) (lf 1630279) (lf 68727060930637) (lf 3473789)) (node (lf 14698373275) (lf 6510223437) (lf 2056437) (lf 14227955796)) (node (lf 1053944579064430754) (lf 136903762026649) (lf 141304224686273) (lf 1053944579064430754)) (node (lf 1107989973884518550) (lf 8302034753247350751392) (lf 3244363) (lf 1107989973884518550))) (node (node (lf 5301739535) (lf 180324605132808) (lf 130307497500845) (lf 123155503644696)) (node (lf 2214797329) (lf 6107603027) (lf 16980549861) (lf 16644882534)) (node (lf 4228259887) (lf 68725987057755) (lf 3416479) (lf 4228259887)) (node (lf 1548349) (lf 130307497681093) (lf 3539287) (lf 1548349)))) (node (node (node (lf 1597587) (lf 12953575599) (lf 8781695141208057757862) (lf 3359079)) (node (lf 46732801155093) (lf 14027432077) (lf 1974385) (lf 131952670539816)) (node (lf 55528894308389) (lf 9003002018649834406084) (lf 1007675) (lf 55528894308389)) (node (lf 132504104607919) (lf 14832804045) (lf 3506473) (lf 132504104607919))) (node (node (lf 11208302727) (lf 5704884293) (lf 893035) (lf 3506545)) (node (lf 5838659591) (lf 14966989007) (lf 8892402629997261095088) (lf 16107700336)) (node (lf 1384489) (lf 9076798002144061571270) (lf 9445872513899808129212) (lf 1384489)) (node (lf 1387141674136125476) (lf 778319) (lf 3547567) (lf 1387141674136125476))) (node (node (lf 92918464454791) (lf 6912925767) (lf 68726792429613) (lf 3383707)) (node (lf 10403094669) (lf 7583965201) (lf 2056439) (lf 123159664394326)) (node (lf 7315365933) (lf 6376104027) (lf 141303956119745) (lf 7315365933)) (node (lf 1581209) (lf 9445746396616225063072) (lf 3359055) (lf 1581209))) (node (node (lf 82209907356971112272592904) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 16644243480)) (node (lf 15100813465) (lf 14430150867) (lf 16443547829) (lf 2031723)) (node (lf 7449600047) (lf 68725987057741) (lf 3383707) (lf 7449600047)) (node (lf 1423205656064114732) (lf 9003074085041039229124) (lf 3277149) (lf 1423205656064114732)))) (node (node (node (lf 11074117765) (lf 17248559293) (lf 132506789404901) (lf 3506535)) (node (lf 117108257235077) (lf 15906611405) (lf 1657386792662171728) (lf 125356405981236)) (node (lf 6641602578041397330052) (lf 9003002017000365523092) (lf 1135045110511911098) (lf 6641602578041397330052)) (node (lf 132504104607913) (lf 53332690034775) (lf 3309867) (lf 132504104607913))) (node (node (lf 13355901063) (lf 5704818693) (lf 1941739) (lf 3252619)) (node (lf 1261025489527685140) (lf 13893165199) (lf 1007715) (lf 15033172035)) (node (lf 1333091880732508168) (lf 9076798002144061472918) (lf 210014909087806) (lf 1333091880732508168)) (node (lf 12685058213) (lf 122610177982670) (lf 3342663) (lf 12685058213))) (node (node (lf 756688309946753156) (lf 127008023109831) (lf 139104396091621) (lf 3506559)) (node (lf 990895282853200020) (lf 132506252353741) (lf 2056403) (lf 15033262176)) (node (lf 12684992677) (lf 14967087323) (lf 3162371) (lf 12684992677)) (node (lf 16711688361) (lf 15504023779) (lf 3473749) (lf 16711688361))) (node (node (lf 7674638256168252833928) (lf 1925327) (lf 62129856897071) (lf 1573027)) (node (lf 123708011454617) (lf 14430134419) (lf 2023655) (lf 16913465468)) (node (lf 12819226791) (lf 123709890978005) (lf 3424537) (lf 12819226791)) (node (lf 12953559221) (lf 9003074083391570215076) (lf 3440993) (lf 12953559221))))) (node (node (node (node (lf 9518817198302440767492) (lf 16980091061) (lf 1612345298024710182) (lf 3228003)) (node (lf 12013707411) (lf 6241787981) (lf 110620845065368920025317422) (lf 2031651)) (node (lf 1368227) (lf 1531274456545771540) (lf 16712016089) (lf 1368227)) (node (lf 26941189333009) (lf 16980353243) (lf 3227943) (lf 26941189333009))) (node (node (lf 7231862348606289805445) (lf 680003) (lf 132506789388457) (lf 3244399)) (node (lf 1237015) (lf 7449747535) (lf 141303419363565) (lf 14228652116)) (node (lf 56628003282983) (lf 1540282755446358038) (lf 1711436586065690684) (lf 56628003282983)) (node (lf 3557187603) (lf 6510338127) (lf 3391797) (lf 3557187603))) (node (node (lf 22541666164741) (lf 125908377182341) (lf 68727060930661) (lf 3391869)) (node (lf 1269787) (lf 6510223439) (lf 679987) (lf 123159530176596)) (node (lf 1417379) (lf 123709622509721) (lf 141304224751841) (lf 1417379)) (node (lf 1564839) (lf 1585320401457250336) (lf 3490121) (lf 1564839))) (node (node (lf 13758734477) (lf 5436399625) (lf 132507057627309) (lf 12886147096)) (node (lf 4228128791) (lf 1080978823360118928) (lf 16980582645) (lf 16644866148)) (node (lf 8707709976289488437388) (lf 9224371956933029675162) (lf 3293443) (lf 8707709976289488437388)) (node (lf 12550824091) (lf 1603336999258325028) (lf 3424599) (lf 12550824091)))) (node (node (node (lf 1597573) (lf 516155) (lf 131407143297191) (lf 3424613)) (node (lf 29138736029715) (lf 14027432133) (lf 131407143362735) (lf 116559507521576)) (node (lf 29140078370853) (lf 119311307530389) (lf 8389615707) (lf 29140078370853)) (node (lf 11215841098488869093392) (lf 139103322218701) (lf 3408169) (lf 11215841098488869093392))) (node (node (lf 4764917767) (lf 1728707) (lf 1117020816129425576) (lf 3441009)) (node (lf 5838675991) (lf 7449731087) (lf 132507057856721) (lf 15436611686)) (node (lf 11745419399) (lf 122610110881991) (lf 9445872513900345131228) (lf 11745419399)) (node (lf 1482805) (lf 778331) (lf 3522869) (lf 1482805))) (node (node (lf 1677860873) (lf 5839118407) (lf 68727060930605) (lf 3506557)) (node (lf 119859250946194) (lf 7583965261) (lf 2007267) (lf 131955623329876)) (node (lf 3288703013) (lf 136904298930329) (lf 141304224555201) (lf 3288703013)) (node (lf 1581237) (lf 9445746397716005191840) (lf 3260747) (lf 1581237))) (node (node (lf 96216999387271) (lf 180325276237832) (lf 139104127393965) (lf 126454038577176)) (node (lf 6509830169) (lf 5704933395) (lf 16980549845) (lf 138553901154406)) (node (lf 7449485359) (lf 68725718605909) (lf 3449251) (lf 7449485359)) (node (lf 68723570860085) (lf 130307766132933) (lf 3359067) (lf 68723570860085)))) (node (node (node (lf 873787397950718084) (lf 12953575613) (lf 9076843046387410583718) (lf 3408231)) (node (lf 117108257235091) (lf 14832738501) (lf 62129856946257) (lf 16644374568)) (node (lf 55528894341157) (lf 8117540287063797563540) (lf 16980599003) (lf 55528894341157)) (node (lf 106114751766673) (lf 16980353237) (lf 3522857) (lf 106114751766673))) (node (node (lf 13355786375) (lf 6778626117) (lf 909419) (lf 3539313)) (node (lf 14429642899) (lf 16040730831) (lf 9445818464107209818288) (lf 2031808)) (node (lf 26940786663461) (lf 8191327264458147414166) (lf 9335178535360133824700) (lf 26940786663461)) (node (lf 1387141674136125460) (lf 123710025195735) (lf 3178821) (lf 1387141674136125460))) (node (node (lf 92918464454789) (lf 5839052807) (lf 110016382146554406048989228) (lf 3408255)) (node (lf 12684894357) (lf 62128917192721) (lf 2023635) (lf 16644751446)) (node (lf 11879686309) (lf 6241869907) (lf 141303419248833) (lf 11879686309)) (node (lf 2040001) (lf 1859683) (lf 3375445) (lf 2040001))) (node (node (lf 6493974569610265067656) (lf 1695949) (lf 1957999) (lf 138548666662936)) (node (lf 12953329809) (lf 14698586323) (lf 16712130791) (lf 2031851)) (node (lf 91277957943850287122137102) (lf 68725718556749) (lf 3457297) (lf 91277957943850287122137102)) (node (lf 12953559227) (lf 9003074085041039229092) (lf 3318163) (lf 12953559227)))) (node (node (node (lf 13221601413) (lf 17248559265) (lf 136904835916005) (lf 3309933)) (node (lf 14295408773) (lf 15906480269) (lf 1657386792662171696) (lf 131953475846196)) (node (lf 8412526040113757855906) (lf 9003002018649834291348) (lf 2072701) (lf 8412526040113757855906)) (node (lf 132504104607889) (lf 6510338139) (lf 3326251) (lf 132504104607889))) (node (node (lf 13356032135) (lf 6778560517) (lf 1958123) (lf 3449251)) (node (lf 1261021641035644936) (lf 16040845519) (lf 1007699) (lf 15436636262)) (node (lf 1333091880732491784) (lf 9076798001593970114710) (lf 210014908956734) (lf 1333091880732491784)) (node (lf 12685058197) (lf 1843297) (lf 3375433) (lf 12685058197))) (node (node (lf 1155085) (lf 127008023044231) (lf 132507057823949) (lf 3539327)) (node (lf 990895282853200012) (lf 123709085556881) (lf 2056371) (lf 131956428636256)) (node (lf 11611185293) (lf 16846135515) (lf 3187075) (lf 11611185293)) (node (lf 1531963) (lf 8634112179769926238370) (lf 3490133) (lf 1531963))) (node (node (lf 1204243) (lf 1794243) (lf 7584211023) (lf 1597603)) (node (lf 123708011454609) (lf 14698569875) (lf 2023639) (lf 123708011454609)) (node (lf 16040452263) (lf 139103322218715) (lf 3473689) (lf 16040452263)) (node (lf 139101174472885) (lf 9003074085041038983332) (lf 3473761) (lf 139101174472885))))) (node (node (node (node (lf 1106053) (lf 16980091053) (lf 1612349146650951718) (lf 3309923)) (node (lf 12013723795) (lf 6241755205) (lf 132507192058063) (lf 2031779)) (node (lf 1466531) (lf 1531270608053633044) (lf 9445854497302812360920) (lf 1466531)) (node (lf 62125695688745) (lf 123709890928845) (lf 3309863) (lf 62125695688745))) (node (node (lf 1105927) (lf 811075) (lf 136904835899561) (lf 3285391)) (node (lf 1677910035) (lf 7449731143) (lf 132507192107217) (lf 14362869846)) (node (lf 56627600613383) (lf 1540278906820018198) (lf 1711436586065559612) (lf 56627600613383)) (node (lf 1532083) (lf 794719) (lf 3424565) (lf 1532083))) (node (node (lf 1677795333) (lf 954875284410613892) (lf 62129722662989) (lf 3416479)) (node (lf 12550627475) (lf 7583965263) (lf 1666398938913718322) (lf 125358553464916)) (node (lf 1532077) (lf 136904298930389) (lf 141304224751809) (lf 1532077)) (node (lf 1564823) (lf 1585320401323032608) (lf 3539273) (lf 1564823))) (node (node (lf 918828891648401540) (lf 180325276237892) (lf 139104127590605) (lf 10201096216)) (node (lf 6375612439) (lf 1728595) (lf 16712114405) (lf 138553766936676)) (node (lf 1433647) (lf 1810525) (lf 3326211) (lf 1433647)) (node (lf 16845856923) (lf 1603340847750348836) (lf 3473751) (lf 16845856923)))) (node (node (node (lf 1597575) (lf 516143) (lf 9076870068535266394310) (lf 3457381)) (node (lf 46730922074131) (lf 14832771277) (lf 1080995317913600174) (lf 123156577386536)) (node (lf 55528357437477) (lf 121510599237829) (lf 8389615675) (lf 55528357437477)) (node (lf 11216124826914795126800) (lf 15101305037) (lf 3424553) (lf 11216124826914795126800))) (node (node (lf 4765048839) (lf 1859779) (lf 1117024664621465768) (lf 3457393)) (node (lf 47830433718279) (lf 100949364644900102929432590) (lf 9445818464107210014928) (lf 1572971)) (node (lf 15503581351) (lf 122610110881943) (lf 9445872513900345131196) (lf 15503581351)) (node (lf 33538661834789) (lf 6376054863) (lf 3178813) (lf 33538661834789))) (node (node (lf 2751602697) (lf 6912860231) (lf 62129722466349) (lf 3539325)) (node (lf 10805797013) (lf 7584096337) (lf 2007251) (lf 16644735060)) (node (lf 4094042157) (lf 1008925627905638552) (lf 141303956250849) (lf 4094042157)) (node (lf 2039989) (lf 9445746397716005126304) (lf 3293515) (lf 2039989))) (node (node (lf 113261375774854) (lf 180325276221448) (lf 8855504637150434525356) (lf 10201423896)) (node (lf 53328528744465) (lf 6107619411) (lf 16980549813) (lf 16107044971)) (node (lf 4228243495) (lf 53332555767885) (lf 3514795) (lf 4228243495)) (node (lf 68723570810925) (lf 130307766132901) (lf 3391835) (lf 68723570810925)))) (node (node (node (lf 10000343173) (lf 12953559217) (lf 9076870068535266164902) (lf 3424615)) (node (lf 14295408787) (lf 15906480325) (lf 62129856946225) (lf 12886376500)) (node (lf 55528894275589) (lf 9003002018649834406036) (lf 16980598971) (lf 55528894275589)) (node (lf 132504104607917) (lf 16980353229) (lf 3162411) (lf 132504104607917))) (node (node (lf 13355835527) (lf 5167947781) (lf 876643) (lf 3359091)) (node (lf 14429642887) (lf 14966972615) (lf 9445818464106941382832) (lf 16913006716)) (node (lf 10920688686960707141640) (lf 9076798002144061571222) (lf 9445872510601273245884) (lf 10920688686960707141640)) (node (lf 1387137825643986964) (lf 123710025162959) (lf 3227973) (lf 1387137825643986964))) (node (node (lf 756688309476966532) (lf 6912794631) (lf 110016824881924623630434348) (lf 3441023)) (node (lf 12684796045) (lf 132506252353743) (lf 2023603) (lf 125359358771296)) (node (lf 12685025453) (lf 6376087635) (lf 1157563658807279808) (lf 12685025453)) (node (lf 2039977) (lf 6913040483) (lf 3391829) (lf 2039977))) (node (node (lf 7674638256168252850316) (lf 1794253) (lf 7584211047) (lf 11275624488)) (node (lf 15100813457) (lf 14295916691) (lf 16712130775) (lf 16644964464)) (node (lf 11879702695) (lf 12839366271999406669900) (lf 3375385) (lf 11879702695)) (node (lf 139101174472891) (lf 8707908163813707907236) (lf 3375457) (lf 139101174472891)))) (node (node (node (lf 11074183301) (lf 9445602264933595480224) (lf 128108608659625) (lf 3342701)) (node (lf 14295670933) (lf 8707854109071898083468) (lf 13577312605488510795824) (lf 16644472884)) (node (lf 8412490009117514285188) (lf 1761367) (lf 68727731888189) (lf 8412490009117514285188)) (node (lf 8855301943827497320616) (lf 6510338135) (lf 3440943) (lf 8855301943827497320616))) (node (node (lf 22541666164743) (lf 97926681115943859833552900) (lf 1925347) (lf 3187075)) (node (lf 1261025489527685128) (lf 14966972559) (lf 1007667) (lf 16107044931)) (node (lf 11342766245) (lf 123709622509781) (lf 210014103650366) (lf 11342766245)) (node (lf 9002857884217955877012) (lf 1585320401457348688) (lf 3408201) (lf 9002857884217955877012))) (node (node (lf 9731940485) (lf 963883583311200390) (lf 132507057823917) (lf 83572547584016)) (node (lf 990895282450497676) (lf 132505178579089) (lf 1859795) (lf 16644833376)) (node (lf 15906218149) (lf 16846151899) (lf 3195139) (lf 15906218149)) (node (lf 4228358203) (lf 1876069) (lf 3539285) (lf 4228358203))) (node (node (lf 5570224147) (lf 1053962173398220994) (lf 7584210991) (lf 15033720928)) (node (lf 319523) (lf 8043744303020015894674) (lf 16712130777) (lf 319523)) (node (lf 16040452239) (lf 15101305051) (lf 3490073) (lf 16040452239)) (node (lf 12953559213) (lf 1892455) (lf 3490145) (lf 12953559213))))) (node (node (node (node (lf 1204357) (lf 9298023808194401697964) (lf 128108608413863) (lf 3375461)) (node (lf 7748434236364146507923) (lf 7315497029) (lf 132507192058031) (lf 12886278184)) (node (lf 1859747) (lf 1531274456545656852) (lf 2056315) (lf 1859747)) (node (lf 62125695672361) (lf 139103322218709) (lf 3326247) (lf 62125695672361))) (node (node (lf 4764803079) (lf 1614019) (lf 136905372803241) (lf 3375473)) (node (lf 47830433718291) (lf 5302181903) (lf 132507192107185) (lf 15033958496)) (node (lf 10847144907794593103878) (lf 1540282755446259734) (lf 141304224768237) (lf 10847144907794593103878)) (node (lf 1466515) (lf 6376087639) (lf 3473717) (lf 1466515))) (node (node (lf 2751537157) (lf 1026932878448541828) (lf 62129722662957) (lf 3441021)) (node (lf 14698111123) (lf 5436465169) (lf 2023669) (lf 126458065109076)) (node (lf 1532067) (lf 123709622493337) (lf 141304224686305) (lf 1532067)) (node (lf 1368215) (lf 9445746397716005191888) (lf 3162443) (lf 1368215))) (node (node (lf 1140973575) (lf 1477224662940811272) (lf 139104127590573) (lf 116558433779736)) (node (lf 1318945) (lf 5839167571) (lf 16712114389) (lf 131956831289446)) (node (lf 3288719399) (lf 53332555817045) (lf 3350935) (lf 3288719399)) (node (lf 9224227824150620029082) (lf 128108474425541) (lf 3490135) (lf 9224227824150620029082)))) (node (node (node (lf 1335443) (lf 12953575611) (lf 9076870068535266394278) (lf 3539301)) (node (lf 29138736029701) (lf 15906513101) (lf 1076488969238724782) (lf 11275165736)) (node (lf 29139809902597) (lf 119311307415701) (lf 1007707) (lf 29139809902597)) (node (lf 106114751783057) (lf 16980386013) (lf 3457321) (lf 106114751783057))) (node (node (lf 9597689991) (lf 1613893) (lf 1117024664621449384) (lf 3482023)) (node (lf 5838659603) (lf 14027448519) (lf 9445818464107210014896) (lf 1925312)) (node (lf 15503515783) (lf 119311441649815) (lf 9445872513900345000124) (lf 15503515783)) (node (lf 33538661720085) (lf 778327) (lf 3350935) (lf 33538661720085))) (node (node (lf 2751668233) (lf 5302181895) (lf 68726792429645) (lf 3359103)) (node (lf 12684894363) (lf 6510223377) (lf 2007219) (lf 138552693194836)) (node (lf 7315267629) (lf 1117015867454570648) (lf 141303956250817) (lf 7315267629)) (node (lf 1581225) (lf 9445746397715736690848) (lf 3342667) (lf 1581225))) (node (node (lf 1187857) (lf 647245) (lf 9298240007368015970476) (lf 131951596797976)) (node (lf 12953329817) (lf 5839151123) (lf 16443547861) (lf 16108052592)) (node (lf 7449468967) (lf 68725987057749) (lf 3547567) (lf 7449468967)) (node (lf 1423171021246464044) (lf 130307497435301) (lf 3178845) (lf 1423171021246464044)))) (node (node (node (lf 13221568645) (lf 12953559201) (lf 9076870067985174806694) (lf 3457383)) (node (lf 14295441557) (lf 13758931085) (lf 62129722499121) (lf 123157382692916)) (node (lf 125905692565637) (lf 9002984002601856041108) (lf 16846119099) (lf 125905692565637)) (node (lf 106114751733905) (lf 1826911) (lf 3244331) (lf 106114751733905))) (node (node (lf 11208417415) (lf 6778691653) (lf 1007723) (lf 3391859)) (node (lf 1253401) (lf 16040714439) (lf 9445818463007429755056) (lf 14227767363)) (node (lf 1333088032240467976) (lf 9076770979996205891734) (lf 210014909087838) (lf 1333088032240467976)) (node (lf 1387141674136010772) (lf 123160269373646) (lf 3293509) (lf 1387141674136010772))) (node (node (lf 756688309946753158) (lf 98531217821735768159698950) (lf 110016824868412175078228012) (lf 3473791)) (node (lf 990879889287708812) (lf 123709085573265) (lf 2056419) (lf 126458870415456)) (node (lf 15906250925) (lf 104576584825608357357961242) (lf 1157561459784024256) (lf 15906250925)) (node (lf 2039961) (lf 106993846205060452603936802) (lf 3424597) (lf 2039961))) (node (node (lf 7674638256168252850312) (lf 1794255) (lf 62129856897103) (lf 1572899)) (node (lf 15101075617) (lf 14698602707) (lf 16577781975) (lf 138554572243056)) (node (lf 16040468655) (lf 12839492372788973043788) (lf 3408153) (lf 16040468655)) (node (lf 16980091067) (lf 9003056068993060733092) (lf 3408225) (lf 16980091067)))) (node (node (node (lf 13221666949) (lf 565315) (lf 136905372803303) (lf 3162479)) (node (lf 117110136283269) (lf 1695823) (lf 1657386792661942320) (lf 1572931)) (node (lf 1368103) (lf 52232641470535) (lf 68726792364093) (lf 1368103)) (node (lf 1466419) (lf 6510338135) (lf 3178801) (lf 1466419))) (node (node (lf 1677795335) (lf 125908377247941) (lf 2056427) (lf 3219847)) (node (lf 1261025489527668744) (lf 16040714383) (lf 811091) (lf 2031683)) (node (lf 10994736881380318609442) (lf 136903762043093) (lf 1720442135247568958) (lf 10994736881380318609442)) (node (lf 1466535) (lf 12986944728738600452128) (lf 3424585) (lf 1466535))) (node (node (lf 11611021453) (lf 1035941177349128326) (lf 139104396091597) (lf 12886081552)) (node (lf 990895282853150860) (lf 132506252353681) (lf 1859763) (lf 138553498501216)) (node (lf 15906349229) (lf 14967070875) (lf 3227907) (lf 15906349229)) (node (lf 12685107355) (lf 1603340847750594628) (lf 3359063) (lf 12685107355))) (node (node (lf 10134659219) (lf 1679437) (lf 7449927759) (lf 15436374118)) (node (lf 811043) (lf 1744981) (lf 17249018101) (lf 811043)) (node (lf 8781505959783715618958) (lf 139103053766869) (lf 3522841) (lf 8781505959783715618958)) (node (lf 139101174472877) (lf 1612349146651181126) (lf 3514795) (lf 139101174472877))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14ca37dc2510641 0x18ec2fc46fd8726 0x1c061e086ff8af2 0xc8a381c5090a75) (w 0x12ec180470585ce 0x12ec29d47078a42 0x182632286088e13 0x15d42b885df064d)) (q (w 0x1c361cf870b817a 0x14c2387c29700c9 0x177a298c5350992 0x1c462dd85358ca2) (w 0x1c4e1288269064e 0x17dc38ac6450c85 0xdc41e085210e2f 0x10c0014719889e))) (q (q (w 0x132c1fd4043807a 0x137c20743f587ea 0x11d429c43fb89aa 0x116400f824689ab) (w 0x144c2958311062a 0x32a38dc2f309d6 0x1c7606b80df03be 0xc8c38fc5350ae9)) (q (w 0xc8a390c04b017a 0x25400947238986 0x1c961888315003e 0xc4e18d84cd0625) (w 0x13ac29584d90629 0x133617383028637 0xccc19a84f704bd 0x1ca6328864e8e4f)))) (q (q (q (w 0xcce19984d30671 0x148419cc7150c51 0x150c35346298932 0x154435a472b8a8a) (w 0xffa36fc72b0dbe 0x19442e9472d87aa 0x19442fa472f8bbe 0x1cce1e187318c9e)) (q (w 0x18d62b886350989 0x141239ac4e30a09 0x18ec2d2473789ce 0x185c31785e48e73) (w 0x1cee32285d48c2f 0x1094354473d8bee 0x17f2212c6870d66 0x142429b45fd8bfe))) (q (q (w 0x1d0631d85d68e7f 0x176c2b685a90369 0x1d1625d85368e87 0x18f42d647478642) (w 0x1d2e28485388e93 0x14c2313c6510c4d 0x13ac366474d88b2 0x17cc2e6474f89c6)) (q (w 0x1d4609f82710b32 0x1d4e27684e30d39 0xa9e15382ab0e8d 0x7ee27681fb0a5d) (w 0xaae09f85670b35 0x14ba2cdc4c107c5 0x5223a3c20309da 0xe741e147558a2a))))) (q (q (q (q (w 0xe4c27583148eaf 0xe041c8827c8eb3 0x1d7632285a28eb7 0x1b0634286c10025) (w 0xe543afc45f0a61 0x1d0e3a183048ec3 0xc14306862f0bb1 0x13e420a45d987c6)) (q (w 0x1d8e2ff85da882b 0x14c23b2c36f0ce5 0x194430847678882 0x14ea3b4c6070c23) (w 0x144c1b1476b897a 0x1dbe1c1827c8edb 0x4fa3b8c4c30609 0x189c32745998b32))) (q (q (w 0x1dce29e849f0c4f 0xd8a3bac4cf0a55 0x6d23bbc2fb018e 0x193c2d1853b097a) (w 0x191a327c5710ad2 0x1d6c39247398e72 0x6dc39c85248e4b 0x1de6322858a8eb7)) (q (w 0xc823bdc51709c1 0x15c42ef877d873a 0x1e0626181b28eff 0x178a3c1c1d30cc5) (w 0xc8432a87858c76 0x1e2631d85be8f0f 0x1e36135878b8bf2 0x13432e478f8786)))) (q (q (q (w 0x1e4631c855e8cbb 0x11ba3c9c0030b2e 0x1e561f883f702ba 0x1636315863b0b19) (w 0x9c400187910b91 0x1e5e22085228f23 0xf1438bc7170a49 0x1e6e12187948f33)) (q (w 0x174a3cec4b907c1 0x19142de477f8efe 0x11941f9479f8baa 0x1e8e1d283c28f43) (w 0x7de0fb82050291 0xf8a102c3950edd 0x159c2b2476f8222 0x159e0d284e08acb))) (q (q (w 0x14822f3c5ff0bcd 0x144c27047a58a12 0x1ea61a685048f4f 0x1aa23d5c11107c9) (w 0xb341e247ad846e 0xabc231827c8f5f 0x1ec611484b5095e 0x12b238bc7170781)) (q (w 0x14123d9c4b502ae 0x1a923dac4e7067e 0x2ac38647b783a6 0x13c3dcc0eb0e1b) (w 0x1ef612486870f77 0x1ef2386c04f0e19 0x170a3dec7b703a6 0x1f062c887bf8bfe)))))) (q (q (q (q (q (w 0x15fa3dec1290f79 0x1f0e05f857f8ade 0x1ed43e2c1d30d45 0x1e0c20384f30f7a) (w 0x1f1e027826a8f7b 0x191a3e4c2370601 0x148418387cb8e82 0xfcc1fb8441045e)) (q (w 0x149425d83028f9b 0x15ac2b686470bb6 0xa2d2c5a50b52 0x1f322edc5610abe) (w 0x175c18147cf89ca 0x6cc32384c30ad6 0xfc22ebc5a50a4a 0x1dfc18147d189ca))) (q (q (w 0x1de42ea477f85ce 0x1de611b8307026e 0x6d43e9c4c30605 0x8723eac5a30baa) (w 0x2fa0bcc17902ea 0x3ac1d287018e02 0x2441b787d7809e 0x1a1a3dec7bd0f06)) (q (w 0x4a43de87d983a6 0x1f6e16084b48f7b 0x1a523eec3a50781 0x1f860e987df839a) (w 0xa2c12247bd8f7a 0x1f8e1f984b10042 0x9f43bdc2f70ef5 0x10e422e845b0292)))) (q (q (q (w 0x1f9e02782688fcb 0x14823f4c2370d31 0x1f8c3e84287850e 0x16fc13247e389ca) (w 0x164a3f5c5f90ad6 0x153c34d45938ade 0x1a6634c86950886 0x13c3f6c2cd04d5)) (q (w 0x15be2b785aa8fdf 0x9923c9c793027d 0x190c16685690b7a 0x1fa42a785210d36) (w 0x1a661b786950d32 0x1a1c02781110ef1 0x1a64048812903a6 0x1ef43c1811f0492))) (q (q (w 0x1aa234cc36f0a12 0x1a6634c877983a6 0x1f9409a81810fc5 0x1a1c09681bf009e) (w 0x15a42c581d30aaa 0x1f3c084813d0faa 0x47c08184f30122 0x13fc17f85090a36)) (q (w 0x1f560e986948f9f 0xeec11486990f9e 0x1e0c204840b080e 0x7341b782590f7a) (w 0x1f3e3c583c48d33 0x6ca3f1c22f07ed 0x4fa2d2c4bd0b4a 0x1f2c18145978b2e))))) (q (q (q (q (w 0x172413847e58a42 0x18b6317862c8fd3 0x8dc13245fb8bf6 0x52428a85668fe3) (w 0x40c25a87b302ea 0x6f626d81bc82eb 0x19142bb45678e8e 0x56408c47b38b46)) (q (w 0x91414985310372 0x16f23f9c7d10042 0x1f9c1f287f58c12 0x6e40ac811a8fef) (w 0x14c421f82048237 0x40c3f9811b0a5a 0x46e09e84e305fe 0x1aa43d687f70d0d))) (q (q (w 0x6e609e810903a6 0x144c102c1bf09c1 0x11040dc846504fa 0x924114811b0872) (w 0x13cc282832909c6 0x1e0c12c8409080e 0x164c09b411b89c6 0x1f9e3f381b98b8a)) (q (w 0x1ac402781b90fd9 0x1dc40da41b98d0e 0x17562b485a30baa 0x15142a0813d0371) (w 0x47c3c181090236 0x8dc3f3411b8492 0x6d209ec04f0d52 0x1f8c35447718122)))) (q (q (q (w 0x1f8e16687f104ce 0x15ec2e0c62f0b81 0x1f8e05f87e30fcf 0x1e23f8c78b0785) (w 0x91400b801b05c2 0x197c35483f70f42 0x39c07681110302 0x2443f181b90272)) (q (w 0x124417f83bb0452 0x1fb42e1856d0b22 0x1f7c1248687009e 0x9642048407023e) (w 0x4a408d84e30f06 0x17e407587a2802f 0x5a0dcc5bf0ad6 0x119c1f9401783a6))) (q (q (w 0x1ec40aa85308adb 0x11ae2358175051a 0x4f635481110279 0x1e8423586910d36) (w 0x144c28a827d0292 0x7340df84e1087e 0x924114850103a6 0x1c9c271811f0206)) (q (w 0x101c01d84f30452 0x4b412c84090816 0x9f43d0813c88d7 0x73437786910d36) (w 0xca428285450a82 0x138c124822905ee 0x149c1f9813c8653 0x6fc348869b09c2))))))) (q (q (q (q (q (q (w 0x14142a28541039a 0x11aa09ec4e3023e 0xca409e832b065e 0x101c08f84f30492) (w 0x4a400b82590812 0x15da00bc7830236 0x1564001411b8e76 0x74c35a413d8ab6)) (q (w 0x5e34c80170653 0x15ec197c62f0b1d 0x149e05580b888d7 0xdbc2acc0910efd) (w 0x163e05183268ab7 0x187a348c56f0ee1 0x124c24181ef0e92 0x77421881710546))) (q (q (w 0x1484381853702a2 0x190432a83bd0a4a 0x178c2b8856b0bea 0x14241ce877d0bbe) (w 0xb9c1b783fd0492 0x5c3db82490ab6 0x1aa20a8c3290f06 0x7be084811107ee)) (q (w 0x15842af80430f71 0x14dc23d82710b92 0x7bc3b884bd0346 0x1a540488305045e) (w 0x101c1b68367039a 0x1ab434f86770812 0x15c42e985a1073a 0x178c2b586550bbe)))) (q (q (q (w 0x1a1c12482e70efa 0x156434a40438252 0x1a943588043039a 0x1e0c00b84e30492) (w 0x10e0a885410a8a 0x79a0f7c63b0af1 0x10c3d442a3834a 0xbfc00b815109c6)) (q (w 0x5e20383bb09e6 0x14ba021c22904b9 0x6d20a8c30903ee 0x1fb2184c0bf0f66) (w 0x1ac41b3c2cd0fe2 0x97415780eb096a 0x8a4343804f073a 0xec18e87830492))) (q (q (w 0x14c2249c40b080e 0x6740aa81570726 0x5d426c815082ab 0x9e4157810302aa) (w 0xeec114834d04ba 0x1414204803b063a 0x102c2718407025a 0x546094849309e6)) (q (w 0x544351833f0d49 0x101c2798505002e 0xd9a0a8c1d309c6 0x1ac434380eb009e) (w 0x1fac1e141558492 0x15140aa4175859a 0x1e0c0a883a50a82 0x90c1fb41518252))))) (q (q (q (q (w 0x97602780bc82ab 0x1ef41dd81d30aa9 0x124400b81510d9e 0x1b2c2a786a284f3) (w 0x5c36787bd04f2 0x44409b401782a2 0x9e6357872482a3 0x190c0d984bd0a49)) (q (w 0x2f21b3c5690b46 0x92438644078fce 0x1a9409486870f06 0x4a63c180eb03a6) (w 0x96419f82f104f1 0x40c11481d30252 0x5e00b84e70076 0x2fa094c2430625))) (q (q (w 0x13c0a84279809e 0xbd40d384e08813 0x124e3e186008817 0x12d200bc1d7002d) (w 0x110c29045598a82 0x7940f184e08ab7 0x112c0f6852283c7 0x77e0ef82068abf)) (q (w 0x7f60f981fd0291 0x81e29b86270935 0xc4a2b0c47d030a 0x13041f04569845e) (w 0x182c2b8c1b50ad7 0x191c2d8863b0b56 0x13c09c45798c9a 0x9441d783268b43)))) (q (q (q (w 0x16ae25f83fe8b47 0x14da2d8c2d104d5 0xf6420945c988ea 0x9b22efc4f30836) (w 0xecc19845e38f3e 0xbe419b461f85ee 0x1b02313c4fb0166 0x12e429046438166)) (q (w 0x1c1439783028d33 0x170c2ff86188ddf 0x186615b848c8b87 0x37a386c7f504d1) (w 0x12043a8472582b6 0x1c44134472788fe 0x18ae31d862a8e23 0x182a397c47507fd))) (q (q (w 0xed41e7460b8c76 0xdf41e5474985aa 0x18bc306477f8766 0x16fe31585be8c1b) (w 0x14b2315c38f0a5d 0x11d436347a188b2 0xcc20947a38d96 0x148419c84a08f53)) (q (w 0x1ec620b842c8673 0x9b23d9c22f04d9 0x159400147bd85a2 0xce628483388acb) (w 0xf6420c84f70825 0x1f8e026826c8f87 0x11d424f85bf04d5 0x62432f47e785a2)))))) (q (q (q (q (q (w 0x9441ea84028fd7 0x185631d86148fdb 0xf2a31dc3870629 0x7d40a447f1872e) (w 0xf6420647f383fe 0x1bbe17386ee8fef 0x1fe632f81890d61 0x14ac3fdc4d707f1)) (q (w 0x1ffe11b86e48ffb 0x47600c815b0239 0x472387c01b0e1d 0x10fc28c411d8202) (w 0x123e21d848e887f 0xf6a12fc22904bd 0x8ac17e422d845a 0x916113824485fb))) (q (q (w 0x1232123c227048d 0x10e423643db8876 0x11be21c846e88db 0x46221cc43908e1) (w 0x13d43da41198202 0x10ee21d861888e3 0x115222bc43108ad 0x10c422944558862)) (q (w 0x3f607e812688a7 0x95a093c21f0479 0x10cc241423d8442 0xf5e21a83d684af) (w 0x552241c4e90ad9 0x2ac2d1415589de 0x146627487fc891b 0xa9a13dc27b0e35)))) (q (q (q (w 0x13bc3cd42a7875a 0x168e21987268adb 0xa2b1c5630005 0x165409f40038aba) (w 0x5ce2ce8172827f 0x9c22aec5c704e1 0x173413845958b96 0x9c62e782708b3b)) (q (w 0xd5a156c5d10559 0x17b41ab45c78bd6 0x172e30183d686af 0x13121ebc60507ad) (w 0x194415644c58c6e 0x171e32885c6855b 0x13121abc64506ad 0x18bc2b944c58c8a))) (q (q (w 0x15f62ff857c8ae7 0x157209fc63d027d 0x18fc001455d8c7a 0x160e31c85828007) (w 0x172a2dac6390b69 0x18942ca45cb8c72 0x16de2f985b68b2b 0x16722b1c5f30ac5)) (q (w 0x16bc2c3459d8be6 0x8ae11580128b0f 0x4a113c2270025 0x1a8400942298452) (w 0x4e35d80128b5f 0x9f2008c01104f9 0x2c13e45cd8cf6 0x36006827c8017))))) (q (q (q (q (w 0x8b213ec6810b99 0x3fc1eb422d820e 0x3fe07f85ca87af 0x4a2d7c6790b5d) (w 0x9d413d40138cfe 0x15c6088857084f7 0x166e088859b0361 0x172e0d181a10f25)) (q (w 0x17360db81b3021e 0x166e3ae86090b35 0x2c00680110d81 0x15ac0d845cf8de6) (w 0x1934323856f0c16 0x174608884430a46 0x12b22f5c4f90825 0x14ba256c45b05b2))) (q (q (w 0x13642f6c46d02be 0x13ac18a8313052a 0x176a2f9c3870636 0xc8c19382ef04a6) (w 0x17b62f6852a8bff 0x1282301c2d5078d 0x124169813b0b1a 0x18341f042d38312)) (q (w 0x6c425c86058b4e 0x186622181110ba2 0xc62312c3650781 0x12f430c462f845e) (w 0x18660f485d18ba2 0x182438a869907c1 0xbac17487908c6f 0x18f6166826c8c73)))) (q (q (q (w 0x46e05f811b060d 0x1d5231fc7cf04d9 0x1916298852f02ae 0x1e4a2d2c5a50bad) (w 0x5222ebc123024a 0xcda0c9c193031e 0x15fc319465189b2 0x1bcc0c986608cf7)) (q (w 0x13c09d467f8d0a 0x1a661ea872e8d03 0x16ba33dc67b0939 0x1a86005800d0022) (w 0xe94105c20b0a75 0x1ca42ba453b8a22 0x1c6e22183de8d77 0xa5e14b801b048d))) (q (q (w 0x110c3d247278632 0x190e05a86428eab 0x5ae0b4816b0a71 0x14da3c8c0eb0fb9) (w 0x4fc2cf479384ae 0x53c22a418d831a 0xa4015840288ab 0x17c404683768f37)) (q (w 0xdde3f485950bb6 0x18722cac4db0a5d 0x115621884550556 0x17c621b84330a6d) (w 0xc62276c4ed0acd 0x534291456785e2 0x84113414d88a2 0x11443ce814c8f4b)))))))) (q (q (q (q (q (q (q (w 0x1ed609681c88f3b 0x1f6046807d0605 0x1a02046c22f0acd 0x11ac09d410d821a) (w 0x2323eec0bf0f9f 0x4043d2408d8112 0x1e961cb83328203 0x1e92350c6af0d41)) (q (w 0x95a3d2c0a30492 0x144429c42578c46 0x28c08f81c88c47 0x167430d84528ffb) (w 0x121c096840e88a7 0xf0c3c5826c8c37 0x1ff63fe81368f17 0x200627d86430669))) (q (q (w 0x100a3c6c78d0789 0x96420b4803824a 0x201e11d8268900b 0x14da404c1cb0d65) (w 0x12142e7480b88e6 0x203e13983b6901b 0x91a408c05d00e9 0x204e18a83170526)) (q (w 0x2022296c5150a59 0x142438b4809839a 0x2c1234717874a 0xe841cd87e8902b) (w 0xbc419f8314902f 0x11ae23580bc9033 0x8bc3c5481b8272 0x6540c88148903b)))) (q (q (q (w 0x2fc37f83c2903f 0x208e28585209043 0xc0a116c43d0459 0x8aa21ec3c10e7a) (w 0x1cc429b473d85f2 0x113c1ef48258782 0x924198444f8466 0x20a614a8246904f)) (q (w 0x10fa1d1c3a30785 0xb3c1e141e183c2 0x1424314482b81da 0x1424103482d88ea) (w 0x139c18b420788ea 0x20c62a3852a905f 0x14aa419c3870625 0x9443f3483588b2))) (q (q (w 0xc601887a88fcf 0xc8a3d4c45b07e9 0x20de1e085f50a6a 0x20e623b824d07fd) (w 0x20ee24f85fb0789 0x103a41ec2c100ed 0xfca41fc40d002e 0xf643e8484187b2)) (q (w 0x211622088438836 0x177a423c2f1066d 0xf6441f4849825e 0xc0a425c4f30836) (w 0x2b42b2484d8122 0x1fa413885ff014e 0x92c15382ac909f 0xa9e394853508f6))))) (q (q (q (q (w 0x1c6a156c61707fd 0x8bc188471b87aa 0x1f9e02587e690a3 0x9aa429c04b0f79) (w 0xe1c29848558b76 0x211e05a884690af 0x20da42cc3d507c1 0xe661b4839905da)) (q (w 0xd461a883550605 0xd5627283d909c1 0x7e188801f0629 0x1cec180483789ce) (w 0xf2607a83c890b7 0x21762a382df0799 0x46242fc4f7066d 0x804298486182ba))) (q (q (w 0xfbe1f7831890c7 0x18ea37ec4eb0df9 0xb5c1e7486589d6 0x219e2b7860e879f) (w 0x21a627a833f0669 0xeda435c543076d 0x1412436c337056a 0xd1431d486f89e6)) (q (w 0x107c282463b89c6 0x106c437487189e6 0x21ce07b83cc90df 0xe619880390669) (w 0x21d627a82f1067e 0x13d41a0854d0a09 0x21e622c83f290ef 0x1cba01bc037066d)))) (q (q (q (w 0x20d2397c2250442 0x136401c483589d2 0xbd418a487b89a2 0x21fe0b0846e90fb) (w 0x1e823b6c3b30ed9 0x136429547a189d2 0x13ac145828f0622 0x220e399853c9103)) (q (w 0x10aa442c06100f1 0x97c19848878262 0x203e13a880e9113 0xcd2445c2090391) (w 0x151c3a6488d85ee 0x224627d81c8911f 0xc42449c1d70d7d 0x3f244ac38709d6))) (q (q (w 0x56c08c48978b06 0xbec06380869133 0xcd412d873c818f 0xf6a17dc4f70666) (w 0x13dc021417782ee 0x1cda39ec40f0822 0x8408c4737868a 0xfcc3e881591137)) (q (w 0x11643a6852b09ae 0x1524298489d8a82 0xbdc3b6489f8402 0x172c0d9476d86f6) (w 0x1fb430b83268b97 0x9443dc461784a2 0xb343c647ed809e 0x228622183e08f1b)))))) (q (q (q (q (q (w 0xf82451c0ab0175 0x1d1419148a58882 0x229e02480be8e8b 0x14da454c3970b91) (w 0x1e3a455c509073a 0x28c19d48ad859e 0x1044157873c915f 0x19dc0e986828823)) (q (w 0x1a0e0f487668cef 0x1cf614d816108d9 0x14ba3b3c39d0779 0xc3442148b18726) (w 0x22d626c83189167 0xf4245bc0890ad1 0x8412248b98562 0x1d8610087609177))) (q (q (w 0x37c18984ef052d 0x224c3324297862a 0xf5e11283d68ccb 0x21fa07fc22501fd) (w 0x139c40c42258536 0x21a617888689033 0x20fa3b0c5490ec1 0xa34440483f89e6)) (q (w 0xd562798354851b 0x9ea423c4fb108d 0x139444e427b86fe 0x52e0a5879c86ff) (w 0x162153c3ad054d 0xdfa02bc057000a 0xb1415340598842 0x13b426c83ee854f)))) (q (q (q (w 0x80c1c9852f0a62 0x84414437f813a 0x13b429884d90632 0xe4c04e82030e8e) (w 0x13c32e420389d6 0xfbe39e80de875b 0x4540da44ed8a62 0xc062f183008cbb)) (q (w 0x1f6a3a3c2950a61 0xa4c45d479d88e6 0x219c1f147db87e6 0x1c7c38243e3836a) (w 0x9441ff40b98172 0xc8a43fc3d510cf 0x18dc2fb4881814e 0xc92449c4430f5e))) (q (q (w 0x11141ef489d84a2 0xf2a45ec4bf0466 0x8e431c48b99172 0x147c2248303060e) (w 0xe341e648bf8cee 0x18242b848c185b2 0x231639985c89187 0x231e28783a70a6d)) (q (w 0xea605583a90645 0x232626584dd0631 0x232e1e182830781 0x1cd627a85410e69) (w 0x17322d1c6770b45 0x19dc2eb45cd8cee 0x4f633b813c8baf 0x18e2001c6770005))))) (q (q (q (q (w 0x19dc2b246398cee 0x176e33b85da8acb 0x16622b1c6770ac5 0x19dc15545998cee) (w 0x165e33b85968557 0x17fa09fc677027d 0x19dc3a845ff8cee 0x63633b818c8ea3)) (q (w 0x11521bbc67706ed 0x19dc42744558cee 0x172e33b85ca909f 0x100a33bc5630b31) (w 0x32c06e440384aa 0x233e2b28270919b 0x1d1a468c0f30439 0x4440da42938526))) (q (q (w 0x1dd626d87748e8f 0x234e0b0815f01bd 0xdd2386c70d07bd 0x8721bac55d0bde) (w 0xfd20abc15f02ae 0x2ac05c455d822e 0x233e11888ce8bdf 0x235626b84df03cd)) (q (w 0x235e1d780ab0645 0x2fa46cc1110275 0x142426a48db81d2 0x237607480bc89ab) (w 0x2ea46fc0910175 0x112c3a848e18afe 0x1ece02787b291c7 0x163e0e482490b1d)))) (q (q (q (w 0xfc2379c1d30de5 0x10a44dc3f31136 0xbc400f48e58682 0x175a473c38709d6) (w 0x1aba474c1a10346 0x176c40b46af8de6 0x16e62b285b88de7 0x1d4201bc03b006d)) (q (w 0x158c2c2403b88f2 0x205e1b485a28b0b 0x1002475c109036d 0x182430a88590266) (w 0x1a6612886988267 0x23161d280eb1189 0x1f223b3c2cd0ecd 0x17223e4c5210f96))) (q (q (w 0x185443347878f0e 0x17243c38655097e 0x6c23c3c25108ea 0x124c3d747cb8222) (w 0x219e01a825e8927 0x22861ea81111141 0x462476c2370609 0x6840d848ef803a)) (q (w 0xe8423f853691e3 0x19de0a5867688ff 0xb2413682850789 0x23d6027826c91e7) (w 0x143628681eb0a45 0x11f42cb45238ea2 0x23e628485c891ef 0x23ee2a5838f10c5))))))) (q (q (q (q (q (q (w 0x12ca094c09b0251 0x16b40f848fd85be 0x2b405d41f1827e 0x59c07e403d807a) (w 0x4ea056c1370276 0xb409b45ad8092 0x19140bc81c891ff 0x152c297821d09a2)) (q (w 0x165a0bcc6af09d2 0x4bc2094897912e 0x10dc21a86349203 0x10de2c080ac886b) (w 0x1652105c5110415 0x12720bcc17909d2 0x5be0c2813902de 0x165a1ebc59d07ad))) (q (q (w 0x1fa22cac187030a 0x1a9a481c37306d6 0x7ac4784905871e 0x9c42c380fc91e3) (w 0x148207ec24b04a2 0x23ac28c44bd897a 0x1164447854703d2 0xc9401388fe8b0f)) (q (w 0x6444c40278162 0x226620c83f0864b 0x2262475c4670231 0x1abc0a4489987b2) (w 0x15b6357856c8293 0x1e520fbc6af03ed 0x1abc0fe47958d5e 0x1fce35787f283fb)))) (q (q (q (w 0x1912005c6af0015 0x1abc0c946458d5e 0x36357800c8327 0x2052008c6af0021) (w 0x1abc40f48158d5e 0x4400680128d5f 0x24434b40138016 0x24434d46978cd2)) (q (w 0x564298481f8cde 0xd5e285835691ff 0x142e108820f0291 0x233a386c4410e19) (w 0x11f429c48cf8472 0x151c16a83cc920f 0x242e23e849a9213 0x1c4612887110641))) (q (q (w 0x103a486c6af0439 0x17ec24f490f8876 0x244e2a1862a9223 0x173a025c04b0cc1) (w 0xb6c2e7437d86fa 0xb7c1e842d785ae 0xa9c1258854922b 0x245e233814890ab)) (q (w 0xf1a388c3970e21 0x9cc13a828f0772 0x242a48cc5ed0a56 0x23842f4416b82d6) (w 0x238e22488e291c3 0x1e523f3c1810fcd 0xe341be490b848a 0x216e42d865286fb))))) (q (q (q (q (w 0x246e1b9836b0ea1 0x1aca48ec2b90b9d 0x8bc422491f839e 0x12e415648458932) (w 0xab63c382510df6 0x1982490c2d907a1 0x3ac05c492381d2 0x11cc1e9840e8173)) (q (w 0x152c1ce86dc924b 0x11d415649278d66 0x24a60fb852e855b 0x17ee24c85fb0785) (w 0x1ef2405c80b107d 0x75c331492b809a 0x2e2497c1d3125b 0x24c604880b98156))) (q (q (w 0x2e2453c0ed114d 0x238438240b9873a 0x4ec2c185948e0b 0x11cc24e48e1815a) (w 0x1f3e3e780ba9267 0x24d605583af0e09 0x24d210fc21f119d 0x24d604888cf809e)) (q (w 0x244e10084e31225 0x15bc30484410ae1 0xd942f485e10a62 0x24de17386ef0646) (w 0x15c60db86830ae1 0x2440ea88cf0d0d 0x74c3ef81d3125e 0x1f7e0e986ac8d07)))) (q (q (q (w 0x233e34181d10ce1 0xfda315c2010c55 0x23ae27483f111d6 0x1a4a43cc4e910f1) (w 0x2e436e491f923e 0x1a7205cc09101ee 0x1b7449388cf1262 0x19fc10e49318a96)) (q (w 0x14bc23385150a16 0x1241b284e90a62 0x24dc38286ef0dc6 0x2ac34e80910d0a) (w 0x1a0c467869d0172 0x1a0c48f81cb075e 0x8040e586831262 0x14ba05cc6830d66))) (q (q (w 0x11840a443838706 0x1bbe0a984b68d07 0x10841ec87db1085 0x226c37783f28e0b) (w 0x226c0a983f28ddf 0x1f6e08f815082a7 0x135c28a861b0291 0xfcc14988ba919f)) (q (w 0x138c3d084d70fa2 0x22ee21084590a82 0x202a420c4191081 0x9a405c4d70a0e) (w 0x196c32a85930f0a 0x245e28a89169263 0x14aa453c577114d 0x226a1cac465072a)))))) (q (q (q (q (q (w 0x17b249bc52b09ae 0x245c298428f851e 0x14aa2f6c1f70a5e 0x914475428f851e) (w 0x119c47f848291d7 0x120e08b848291ff 0x17b23e0c7c10c79 0x11dc01d4917871e)) (q (w 0x24e6030829c8077 0x32a0d8c10b0361 0xcf4473435f86be 0x21be272886e91cf) (w 0x186a1bfc4f106fd 0x13a41ca44f189f2 0x186e1118638872b 0xea222ac14f08a9))) (q (q (w 0x13a42f643a985da 0x18e627489168bdb 0xea471c43111c5 0xb1442a403b8866) (w 0x3f612980fc8867 0x3f2101c37f0405 0x10c445f40fd8442 0x1fc607387f086ff)) (q (w 0x14bc29885150d05 0x24620fbc1f70d07 0x72242ac51306f6 0x1a4a26dc4d109b6) (w 0x185420248bf84f2 0x245e08781b4880b 0x193e2c5864f0b11 0x1aca3e0c7c10275)))) (q (q (q (w 0x1504438493b8a96 0xa2e1458244927b 0xf6442081591135 0x724104853c9083) (w 0x104c20a84df08e6 0x1df419182490146 0xe7427c85350e52 0x135c265852e8393)) (q (w 0xc2608883088997 0x4443ae86090ae1 0x15c63ae88c289bf 0x1b543bec5430e6d) (w 0x1a32362c6e30d8a 0x1a2e349868b0efa 0x1ca4220880b0a65 0x14ce2c585890ae2))) (q (q (w 0x116402c88b30699 0x1cdc38248b3927a 0x150422c80591166 0x223a02cc41b09e6) (w 0x1c1620c84591082 0x1d62459c9110785 0x1892461c09505ea 0x15fc1ce84df0c02)) (q (w 0x13c2a080bf0aee 0x3ac0e986b10d52 0x29c11d85848c4b 0xf405d863d015a) (w 0x13c2bb858b0b7a 0x2384498880a8b0b 0x68437e839d0a66 0x6d422081e90986))))) (q (q (q (q (w 0x16143ae8571036e 0x1aa402781110726 0x1f141fe869f0d5a 0x1d3c31281d30172) (w 0x1152299c7d50172 0x54447981a102ce 0xcbc2e08601036a 0x15ec2bf875d0ae2)) (q (w 0x13c05f87dd0aee 0x1b8407584558222 0x18043ab45858a36 0x13c16680bf0afe) (w 0x16162c2862581d6 0xb341ce80eb1041 0x1614312869a8dc3 0x1a9a299c533083e))) (q (q (w 0x1f1439b858583a6 0x189628d86df09e6 0x23d234dc1d30d61 0xf4400182c10476) (w 0x2b407380a70b02 0x16f401e80bf0176 0x44426f85770b16 0x1aa41a28387009e)) (q (w 0x2e4351869f0d4e 0x1f540e9851b0dbe 0x1ac2299c3fd0a66 0x2e420d86250dc2) (w 0x1640e987d9009e 0x1d3c18e87d90a66 0xe4c43145338172 0x14ce29987828c4b)))) (q (q (q (w 0x1152370c4870969 0x8fc40644558a36 0xfc40a984af04f6 0xf6420c8459069e) (w 0x1b8c0758454895f 0x1d3c18e86f5095e 0x19c434e80b90d9a 0x208222ac3bb0d26)) (q (w 0x1a4c257c04f059a 0x3ac22a839d0ce2 0x249c25744558ce2 0x11542a486f50d26) (w 0x115629986710d66 0x90c0aa801d0625 0x19c4075845482ab 0x15dc45f44558a66))) (q (q (w 0x1d3c38286e309be 0x1b341c386930d3a 0x1b8a3abc54b0172 0x63c322480d89be) (w 0x110428c418f843a 0x1f74250822f0212 0x13c0c482d11256 0x8240f4818e8c8b)) (q (w 0x1c8c19187090366 0x198407d83af0156 0x1d743a786850c8a 0x17042ba87290a6a) (w 0x15dc406857b0c5a 0x1b741c386b30a96 0x1bd429380b90d9a 0x1b74349869d0eae))))))))) (q (q (q (q (q (q (q (q (w 0x15dc45145278d66 0x1c14371804f09be 0xe1c349869d0e9e 0x19162a580b90d9a) (w 0x183413684970f55 0x6d400185a70476 0x2b405381a10b02 0xf405d813b11c2)) (q (w 0x4442bb858b0b7a 0x1afc37886e3101a 0x8440c741b5809e 0x3a433082010bda) (w 0x1a143a783fd036a 0x1acc36e854b070e 0x1bd405c86cd01ce 0x115436e85270c8a))) (q (q (w 0x1a7433886930d66 0x4b40a441b58a66 0x149e08780ac88ab 0x14ce02e809b01bd) (w 0x12622d3c2b100ed 0x754359460d8596 0x6d60da81cf036a 0x11cc20a83fb0b1d)) (q (w 0x12ec38485370412 0x14d427c839d0392 0x68c0d941c98e52 0x9c4222860c8413) (w 0x22f43f443fb918e 0x111619185ff05da 0x177a2c7c1a10365 0x23fc49b460d921e)))) (q (q (q (w 0x13ac1c989288c8b 0x1d5e24584168e0b 0x89a406c0f510b9 0x8fc13e800d0022) (w 0x8ac18c485d8486 0x3400588150022 0x4b40fb481584fa 0x88c19048638206)) (q (w 0xa9412b42238442 0x95e19387450bfe 0xfe01f82530e15 0x1d62190c1110159) (w 0xb2c3d948a3869e 0xb9417687e90632 0x10da3d9c3230bfe 0x142c0c744378006))) (q (q (w 0x80406f88d30e1e 0x1c3c07b834e8e1f 0x14bc26c83190eb2 0x1b3410083930c4a) (w 0x2e418e874f0d0a 0x1c3e35981b50112 0xc7419182e51145 0x1d6629a80b90d9a)) (q (w 0x13c31e834f0ad1 0x1a4c05587590b76 0x1b7437a8393039e 0x152c2a486cd124e) (w 0x2e418e86b30e1e 0x1c222b4c1b50112 0x95c3a2832302e2 0x1c3e0ea856884af))))) (q (q (q (q (w 0x150c1a2886f0be5 0x6d404486a70eb3 0x8bc38648a38ad2 0xf4c464852b0492) (w 0x121c27888cf082a 0x7dc36288630282 0x19f402c804f0726 0x150420f83450d16)) (q (w 0x2e418e88a3127a 0x15a427984e30112 0x111202cc70f036a 0x1aa41c987b30fea) (w 0x23c04486870d62 0x1d1415282210be2 0x14d41ce83270e52 0x138c3a284731096))) (q (q (w 0x2ac3948535073a 0x160419081268443 0xa1409e80030b66 0x1fbc31e876704a6) (w 0x17d42dd8589009e 0x2e434f86b10d0e 0x884045808f07fa 0x1643878569036a)) (q (w 0x40c0968704827b 0xe7439481c91016 0x59432c87928443 0x7dc2f386210a1e) (w 0x19d4193800306ee 0xfc16186890d1e 0x23c28d804f04c6 0xd94248839d0116)))) (q (q (q (w 0xf041e188cb017a 0x3ac055839d07fa 0x107c11085750bea 0x138c02c813d0a82) (w 0x74c38781b50ad2 0x15a405c87c50ad2 0x14d439482568007 0xd1449e8758807f)) (q (w 0x1f542b4405989c6 0x1ddc00840038006 0xe9c1768322827b 0x127c22688f682cb) (w 0x1fa42ca82cb0942 0x176c05885fe836b 0x1e0c00186708163 0x74435942218006))) (q (q (w 0x8ac113889484af 0x34005801104fa 0xf4445c827b05b2 0x98e2a38347070e) (w 0x22431740f181e2 0xa9627584df0b36 0x1364190c2471129 0x106c1e88919051a)) (q (w 0xe1c2a180990182 0x24f427980590efa 0x20a2060c4eb0692 0x1d3426c8311003e) (w 0x13ac1c9889f0a5e 0x229c33043498402 0x1064420437789be 0xd3a1e9c4590783)))))) (q (q (q (q (q (w 0xd3e1dd831d03a2 0xc42222c0071051 0x13ac29588371052 0x13ac10088b0889b) (w 0x15a60b3818c8a1f 0x134426984fd0899 0x101e203826a889b 0xc3442e85131069)) (q (w 0x11644258843090a 0x98a186c4eb127a 0x8bc3d5426381f2 0x1364220831909fb) (w 0x130445288308b03 0x13ac15287cb09b2 0xa960888609070e 0x7a442b85810a5d))) (q (q (w 0x13ac26f8089054a 0x1f1a152c609070e 0xc422c0c87f0f3a 0xaec25945b389b2) (w 0xc622f8c2d51212 0xa92310c3f911de 0x34c18d42a58eba 0x19d63f986828c5f)) (q (w 0x205233ec5350919 0x9ec275831b08be 0x13ac00f83208637 0x89c1884321870e) (w 0x24c146827d001a 0xf4442a84d90132 0xd1c07c89190be6 0x22e2049c38709d6)))) (q (q (q (w 0xe1c049834701f2 0x26626c83208127 0x80442b852f08be 0xf4207cc38709d6) (w 0x14bc1478683842e 0xa3434182928d13 0x1a2426c83210622 0x3e61c384eb01f2)) (q (w 0x20a4149c4d91129 0x6ec04f88570a5e 0x8bc38883c6813f 0xc6c41982e505aa) (w 0x6ee1a283870c76 0x27e1c384eb013d 0xc6e1a280f90d51 0x13ac147828d0131))) (q (q (w 0x13443be4099870e 0x14bc1f58292851b 0xa3e1c384eb10ae 0x3413ec27d0455) (w 0x230c09484d9072a 0x4a61c3885d112a 0x13ac297828f0519 0x882146c345070e)) (q (w 0x55c236428f8406 0x1e1c25d82ac82af 0x13ac2d9852e8527 0x1bf426c8726855b) (w 0x25c07783ef01be 0x25e100839309d6 0xfbc08e81bd0df9 0x3be04e821b01be))))) (q (q (q (q (w 0x2be2ff80af0161 0x155a018c03100f1 0x13ac07740b1812e 0x10b2077c2010726) (w 0x4241fc83f507b2 0x128409d822f0882 0x1360c4804d0fc6 0x944172885104d1)) (q (w 0x83429e411d8df6 0x23c0458564837b 0xe561d782928437 0x201a049c54b0125) (w 0xbbc44043eb808a 0x16b60c485ac85df 0x1aca151c20f0545 0x1ac22d9c5410a92))) (q (q (w 0x249c14945ff8526 0x18ee2d986e90dea 0x15141ce85ff0d55 0x15162d9863b0e56) (w 0x1bd21a4c34f0691 0x1acc1ce83490526 0x15140eb86dd0dd2 0x17fe3ec8692869f)) (q (w 0x198a31dc7ed0ce1 0xa4a341c1d30fda 0x1a0c31d4293873a 0x1b721a7c5ff069e) (w 0x1aaa1a7c34f0b0a 0xd3c374863b83a6 0x4fe09f859e869f 0x3c6078892f0ce1)))) (q (q (q (w 0x136419082730771 0x26442a8919078e 0xc861a3838709d6 0x24c19085430d65) (w 0x11342824093863a 0x19c42a183b9868a 0x13ac07884290126 0x1a1a049c34f070e)) (q (w 0x151c349834501f2 0x184c0c8858081e3 0x1acc15286750b7a 0x13ac34286e30856) (w 0x10ae2a38251070e 0x178405f87f10239 0xa9404485770b7a 0x13ac1a2831b0376))) (q (q (w 0x10ac0278547070e 0x24e049834f01e2 0x13ac1dc83950de9 0x24c2148545070e) (w 0x3e43554093869e 0x24c3748543068a 0x3e434a4093869e 0x24c34e8543068a)) (q (w 0x24e2a28203069e 0x882078c3490d65 0x3c43598203012e 0x155a04bc6dd0126) (w 0x2c411040ef81de 0x16cc04b809301de 0x2c60eb8097812e 0x24c05881cd0441))))))) (q (q (q (q (q (q (w 0x3041104097812e 0x150c1a28059013e 0x16604b8093063a 0xc74190828f0125) (w 0x98c359409f812e 0x25c02c8093051e 0x25c02c893b013e 0x25e07a83cc80b3)) (q (w 0x8dc1f184c30bb1 0x1f7c378409f8222 0x30624287f68163 0xc0a077c55310e5) (w 0x150418640f18f02 0x43c11c8742823b 0x13c408181488377 0xcc401c825f0822))) (q (q (w 0x131c23084ab094a 0x33c265852f0a62 0x9dc17b876d0192 0xdec28983c70796) (w 0x98e0e3840e8407 0x9dc07a820305c5 0xdec1e383cb04ea 0x12ac26985048407)) (q (w 0x3d406782e306c6 0xf1c1e5827504ee 0x1b4c271852f0a56 0x2e41bd85130406) (w 0x21940668362819f 0x3361bd851305e6 0x14bc1e582170d45 0xf2c289874f019a)))) (q (q (q (w 0x1ca066c0cf06f6 0x41c270407380da 0x3a432f40cf820a 0x142c3da8148820b) (w 0x11840ff8530820f 0x1184285821c8407 0x1403942178d5e 0x64c05080150422)) (q (w 0xfbc0ab846d00be 0x14bc274821705c6 0x1ddc10088fb0192 0x144c0fd827504ee) (w 0x33419e83430eda 0xecc1bd854b079a 0x37c4068064802b 0x284274820109da))) (q (q (w 0x50c0078009019e 0xdec0fd8275002a 0xd0c17b84fb0a26 0x152c1d980cd067a) (w 0x2e43a7400981ee 0x244c100852f0da6 0x152c289837b0012 0x3e0e986cc8013)) (q (w 0x560e582210126 0x13a43154065839e 0x10b2032c54b00ca 0x74c10a885d0be2) (w 0x7fc29486210c8a 0x135c26481cf0012 0x13641c3854b0396 0x8743f3866080e7))))) (q (q (q (q (w 0x1ba437a850b031e 0xa3444784670ce2 0x13241c380730a62 0x3c2a581cb0442) (w 0x560e7801500ca 0x52032c1d30d09 0x3e200ac06501ee 0x74c369854b067a)) (q (w 0x5440b3813a80e7 0x1b32049c111009e 0x1ce00a81d300e6 0x239c40083b50251) (w 0x74c36982f1067a 0x1cc007854b0012 0xadc259400f802a 0xfcc0ad889a802b))) (q (q (w 0x854296819280e7 0x33e30287468143 0x3c05c81d30da5 0x36c04080ca81f3) (w 0x7dc1f781610103 0xe3c47d80f70c72 0x83c00487f30a96 0x1f4a065c2110a16)) (q (w 0x1cec26f874706ca 0x3a405f85770eba 0x13a43a986e30122 0x152c02480cb09c6) (w 0x11cc3d840cb801e 0x1f1c24e83f70492 0x47c3de82d1045e 0x110437a81890272)))) (q (q (q (w 0x42429884cb0e9a 0x1240d9877103d2 0x24426f86e30eba 0x18b42e0832f0a96) (w 0x105c16889328253 0x11941ec85cf04b2 0x23a428c86e90882 0x424085810f023e)) (q (w 0x1bd40c485ad0272 0x130c182822f0b0e 0x1afc197862d0252 0x1b8c39d875d0092) (w 0xe3c2a5809109be 0x28c10081788253 0x15ec05f80bb01ce 0x152c26f86e30252))) (q (q (w 0x24406580490012 0x74c0e5869d071e 0x2c40e780f909f6 0x15dc46d4129801e) (w 0x72c34e80910252 0x74c3308049001e 0x162c3fe80ba8253 0xe3c08884df0aee)) (q (w 0x13a43a986e30122 0x152c0658129099e 0x198402484fb001e 0x16e2065c0f903a6) (w 0xac11e81bb014a 0x12fc1ea80bb0542 0x16f413682690982 0x137c11b809f0aee)))))) (q (q (q (q (q (w 0xae02780910172 0x24dc0bd84b30859 0x1fcc10984db020e 0x1dd429581f503fe) (w 0x13a423285310142 0xcb42e7802b0dc6 0x152c1e683d1076a 0x1afc27d81cf001e)) (q (w 0x1a7400482d701f6 0x74c34280cb0396 0x73c349838f01f2 0x260e9867103a6) (w 0xf6420b810308a9 0xae02488dc801f 0x97a004c1d10011 0xf3a050c2af001a))) (q (q (w 0xecc06640b9876a 0x33626886508197 0x3e605a80b3044d 0x81c32981330ca9) (w 0x110c1ea88f908ea 0x21741c283108207 0x4a60f681b0820f 0xbe40d380b3010d)) (q (w 0x136168804c8267 0x50e155861d08ad 0x12620abc41b07ed 0x12fc47641618076) (w 0x15344384179813e 0xfdc43087d08313 0x18320c7c42109ca 0xe2418841938836)))) (q (q (q (w 0x6ee1cb88268363 0x19e20fac2af04bd 0x4fc0c5406580ca 0x5e60488178827f) (w 0x62e11884490e0d 0x19720fdc3691045 0x4543ae86090ad6 0x64e2798192822b)) (q (w 0xab20ffc1d30b5d 0xf4406988571052 0x2661c385f30132 0xf2a069c27307b5) (w 0x262103c3b306f2 0x30c06c4099867a 0x83e13083de8187 0xf6a0c5c3730315))) (q (q (w 0x5ee209840d02f6 0x2082108c33f105d 0xb3446242138122 0x85e02788de842b) (w 0x84e166804f0425 0x1b0211ec33d0621 0x139c0d841ff83fe 0x12f425c80ce8363)) (q (w 0x110c08885790ab6 0xfe40ac8724819f 0xd140d8415991a6 0xe61d980388363) (w 0x4ea146c2b70961 0xdc41e2428f88d6 0x96406042a18592 0x8400e8210854b))))) (q (q (q (q (w 0xad442e421185e2 0xbc417d833706b2 0xaec19842ad89ee 0xcca15ac4f7081a) (w 0x54215bc2b70576 0x2a164c04f08d6 0xf8a171c3910702 0xe14490430d87aa)) (q (w 0xc861ec85ea8637 0x77e06b81df01bd 0xc32140c281024d 0xecc446430d8222) (w 0xb542a683c6865b 0x13941ec815685ab 0xf0c37f825c82af 0x1b60be806c8667))) (q (q (w 0x182c1ef84bf0f91 0x246a1a1c55b0c8e 0x141c462434988f6 0x150c4738098869f) (w 0xd6616087c68133 0x1844305820f0e59 0x83e1ea86410c8e 0x211a1b1c04504d9)) (q (w 0x7f410e437984b6 0x153c210850486f7 0xe460e9869c871f 0x10fa1dcc1870941) (w 0xf2e0f184e106c2 0x1382043c1a9010d 0x1fc041833506ba 0xab404284e08107)))) (q (q (q (w 0x20c18a831706b6 0xf6427b84ef05e2 0x21627b82a48107 0x6a642e845b1131) (w 0x1f0a152c0950631 0x1b2156c25b025e 0x93410f406d857e 0xbc4198431584aa)) (q (w 0xffa18bc4f5067e 0xb9425f83310492 0xd760cd88d086b7 0xef2042c4190109) (w 0x217a1e6c3a10586 0xbd415243cf84b6 0x66c2a988fc854b 0x9241cb878e87bf))) (q (q (w 0x1a521f1c337066a 0x203c12343918722 0x21a403f822887df 0x159a03fc31710ea) (w 0x2062114c4ef0486 0xbc419f883700fe 0xc5e16183a280ff 0xe8e05280a90bb5)) (q (w 0x96e27c825b1201 0xf6a1fbc2f70f4d 0x4e21ffc43f04ee 0x25a09cc3ad0ff2) (w 0x5c439f409785be 0x106406041718e06 0xe617b80388183 0xf4a1c7c4e5071d)))))))) (q (q (q (q (q (q (q (w 0x152433a43ad89d2 0x50e218814287a7 0xad2007c4f9001d 0xf640c942b584b2) (w 0x2be11180ae8327 0xa8a026c1310099 0x32628b81fd0192 0x7fa063c1a7018d)) (q (w 0xf5c26242238016 0x153448a42a3886a 0x18c231829c87af 0x11643fd87a08823) (w 0x21f2215c4e90a92 0x108443b4435812a 0x9cc43d8888889b 0x224222ac4d909a2))) (q (q (w 0xa041344457816a 0x244476428184d6 0x227438f821688c3 0x1304348446385ce) (w 0x4440bc809f0bba 0x10c0bd409f8122 0x119e04885ee82f3 0xc0c17482eb043d)) (q (w 0x13c380446b860e 0x11e4091840088db 0x1136272844c8803 0xee223cc0ab064d) (w 0x53c0a1444b8896 0xae4433414382d2 0xa1e1428286829f 0xcca103c33d040d)))) (q (q (q (w 0x114a15cc0eb073e 0x14e41548751120e 0x6a435042a98e06 0xf3c0ff449d89de) (w 0x7e60fc8390879f 0x129604d809503fd 0xc4a0a9c4a702a5 0xc4e1b2851f09fa)) (q (w 0x7fa0e5c1cb0721 0x2302059c0b50166 0x111446644a781ee 0x13641b081e50632) (w 0x159a06ec0dd0992 0x1ac0bf41e589de 0xdc440b406b8256 0x5fe3cf83068257))) (q (q (w 0x11cc16688450c79 0xd8620d83d9107e 0x15b412182991085 0x7fc20d83d902aa) (w 0xf6427284f30816 0x1116237889a82ab 0xada159c2b305c1 0xeb445d42e1838e)) (q (w 0x2a1d6c80903aa 0x46422d81a50ef6 0x1bba237c89b0292 0x117408b87d10516) (w 0xd3404887cd08de 0x13cc43781d70cc6 0x13c4404839109ca 0x142435186790836))))) (q (q (q (q (w 0x74c1ec83ad0d6a 0x69c17c83548517 0x106c1ec825b0202 0xb9c42d88aa869b) (w 0x9d421f834d0d4a 0x8bc0108245028a 0x128c3e883f31136 0x11cc1dd84e50516)) (q (w 0xf6420d883f090a 0xeb435a836f1012 0x972145c1d30d46 0x5221d6c0e70156) (w 0x37c06c805f03c6 0x1394299818f061e 0x7a43cb83c081b3 0xe0432f83ad01b2))) (q (q (w 0x15fc38a85fd1056 0xe7432d86530cb2 0x13cc19f86a51156 0x1a1c33c847309ca) (w 0x20fc242849d05e6 0x47435a85090836 0xc411340d987b2 0xe0421a865f075a)) (q (w 0x19642bf85fd1056 0x19e4455839d0cb6 0x96c04181008063 0x1cc12180310f6e) (w 0x128c25487d107e6 0x198c35a80d910de 0xa2c0eb811d093a 0x1214278847309e6)))) (q (q (q (w 0x139440481530cf2 0xf6441f81d50d0e 0xcda018c1d30836 0x18b41b04073838e) (w 0x22ac32a86570f12 0x11cc0ea8687009e 0x1ac420d83d9107e 0x202405b82210d6a)) (q (w 0x34c41f4083925a 0x1f32069c41b07b2 0x8bc08b83010976 0x1ad43ca890b06de) (w 0x36635882cd0d46 0x36606c848311d5 0x2fc09c80e71021 0x18cc08f857f0b26))) (q (q (w 0xf6c24c8413057e 0x67422088eb0876 0xacc06c889b088a 0x11cc1dd84f301a6) (w 0x1a8c04883d9107e 0x1ac44048391059a 0x198c0ea8687009e 0x34e272841b03ae)) (q (w 0x36624c85bf0fdd 0x226c0bd84410492 0x1a1c06981410916 0x202427981d5059a) (w 0x1ac41ec883f08e6 0x139420d81d70cc6 0x92416680d881a7 0x122c44d817b0882)))))) (q (q (q (q (q (w 0x1ac423983d90282 0xc406940d98d0e 0xad406c83da81a7 0x34c19f82f103aa) (w 0x20c35281d70cc6 0x20fc40484e509e6 0xc6018841b07b2 0x464139800502f1)) (q (w 0x210c0ab879502ba 0x106c1ec84e509e6 0xc60e980308107 0x1f72069c3410d4d) (w 0x77c07380f50fd6 0x13c1c886a30122 0xa6400e83250cc6 0x84435883d90f2a))) (q (q (w 0x55c084815d0232 0x139420d81d71086 0x21bc2aa86871012 0x32a00ec1d301a6) (w 0x1a9c065c5430682 0x4640e984650016 0x55c404884302ba 0xb8200ec01d04b2)) (q (w 0x104c206817b01a6 0x74c1ec84f3003a 0x504222401d8836 0x96400583f70876) (w 0x13cc0e081c70bbe 0x202420d83d909ca 0x2cc12082630166 0x7420d83d909e6)))) (q (q (q (w 0xfdc196855481b3 0x45e120800a8203 0x226c0a2886b087d 0xbec17c829509c2) (w 0x217408b81ff048a 0x19443781bf0202 0x20240e984e504b6 0x96420780d9003a)) (q (w 0xf6420d84f3081a 0x332080c1d301a6 0x226c1a681410876 0x106c1ec84e507e6) (w 0x50421d40cd9012 0x1a9c2a1844502f6 0x21bc15b80cd052a 0x7406c810101a6))) (q (q (w 0x106c1ec84e509e6 0x7601881d31012 0x138417e80071215 0x6fc13b80cd82aa) (w 0x64c1ed83ff1092 0x11140a081450876 0xf6427284f30a86 0x34e43788090836)) (q (w 0x36636882210aa9 0x242a069c29501a5 0xffc424827302aa 0x5040a2843b07b6) (w 0x34c1f9889b0042 0xf6427280d90a86 0x74c20d81d710de 0x202404140d39012))))) (q (q (q (q (w 0x8842a186d081b3 0x51421f80cc8203 0x10c1398277088a 0x103c206812f037e) (w 0x21bc08080d901a6 0xf6427284f303ae 0x812066c8090836 0x1c0a282fd087e)) (q (w 0x9cc13b8245088a 0x13941a288e50106 0x103c097840d1012 0x1a9c1ec84f30836) (w 0xd52069c1d3019a 0x1c1ff82fd037e 0x9dc222890b028a 0x104c0bd812d04e6))) (q (q (w 0x106c1ec84e509e6 0x111206cc3451012 0x10ec0a0889b052a 0xf64272808301b2) (w 0x34c35388090836 0xc400e81d3019a 0x75c11086a48107 0x74c404801d0106)) (q (w 0x74c1a286a6803b 0x1a8c49a86a48107 0xd041c886870cc6 0x74c40486a70696) (w 0x62435340838106 0x13940e9801d0106 0x18f200ec1d50062 0x8ec04781150b7a)))) (q (q (q (w 0x2241894031808a 0x44430486370ae2 0x238401687ee8107 0x13c2c585bd02a2) (w 0x15843a8402d8222 0x34e219839d019b 0x1f6206cc2db07a1 0x740ea8779013e)) (q (w 0x13c4704101925e 0x197c29981ff004a 0x7ac041858b0b5a 0x110c1fe85d103d2) (w 0x10d435687790222 0x1a8c2738389068a 0x20e00e892f0202 0x18242b888b70f55))) (q (q (w 0x3d432f85ad0b16 0x1a8c1a283890106 0x1de408881010886 0x1f640e9801d125e) (w 0x1a8a041c7e103aa 0xe440048101813e 0x2434380090d52 0x75c0ea801d0cc6)) (q (w 0x73404183290012 0x40608086a8822b 0x45402c80990f6d 0x75400e80830652) (w 0x59c07e40598d36 0xf3a04cc7190107 0x230c41b80fd8166 0x45619f82f10726))))))) (q (q (q (q (q (q (w 0x34a08ec0951025 0x18dc0fd83710a3a 0x7ac0f6802d0e2a 0xc35a85d10886) (w 0x1a7c3db8111009e 0x1a6c1fe86a90d5a 0x7341c881d303ae 0x754343892f003a)) (q (w 0xe4c40c40d383a6 0x7408086868273 0x7341c881d303aa 0x34c08a8145925e) (w 0x20dc04a80fc822b 0x7ac01640fd9032 0x4442e884430c6e 0xb605886a90d6a))) (q (q (w 0x28c19981bb080d 0x1b920a9c04f07c6 0xd9407e4155813e 0x40419f82f1005a) (w 0xe4434d801d07fa 0x45449780d3039a 0x7540e9868703a6 0x34e4048390805b)) (q (w 0x3f616680ab0571 0x456334809f0da9 0xb602c802d0b09 0x2ec01e80a7086d) (w 0x1660ea868c807b 0x74053c1010cc5 0x7341c884f30e6e 0x75c016841f0a9a)))) (q (q (q (w 0x754343410183a6 0x4040aec1d302af 0x59e05386868203 0x225a080c1010b09) (w 0x5444788027029a 0x1c543c280930d02 0x194c32a85930ade 0x9e02781110cb6)) (q (w 0x404279801700e5 0x1ce2738144802f 0x21c40a2c33f02cd 0x1cc0eb81d303aa) (w 0x7401681cd0722 0x73411087b6829b 0x74c0a686b503ae 0x740a287b6829b))) (q (q (w 0x74c0eb887103aa 0xb40e6839100e6 0x164c3ed81c880e7 0xa3a0a2c5c50b76) (w 0x13c16487b90106 0x1aa435681110e32 0x3ac284815d0732 0x1cc497839f0156)) (q (w 0x7341c881d3029a 0xb22039c101003a 0x3ac14783990132 0xe74088804f0156) (w 0xb8a041c5090d5a 0x16bc20a801f090a 0xbc43138847002e 0x107c12480830f6e))))) (q (q (q (q (w 0x4042a086b50d52 0xe4405384ff0a02 0xb4039854f039a 0x7a041c01d016e) (w 0x96420a401f85c6 0x4742d74099890a 0x162401e411d803e 0x5140e483eb0aea)) (q (w 0x4bc1bc80890f6e 0xff400f811d1026 0x13fc280869f083e 0x44404180b7014e) (w 0x7341c8801d0d52 0xb4039854f009e 0x9c455401f8202 0xbc441f87b708e6))) (q (q (w 0x107c1fe82e509ba 0x1ad428486ad0d52 0xe4405381010a82 0xb4039854f039a) (w 0x26200ec01d016e 0x7c3dd87b7002e 0x107c2808083003a 0x55c080802d00e6)) (q (w 0x24bc01680730a9e 0x760af8438802f 0x139c178833f0621 0x9e2af8522803f) (w 0x142411b84430685 0xf60be8074805b 0x9f2039c17707b6 0x3411140838016)))) (q (q (q (w 0x3d406c40118022 0x1dfc05c80108133 0xf2204cc0f50132 0xd0435240b985b6) (w 0x61c08640d98d4e 0x3d42c683b881eb 0x36006808281eb 0xa02041c47b11c5)) (q (w 0xa0c01d410184a6 0x141201dc49b0942 0x187a086c4e30a86 0x2174188414589ea) (w 0x12fc41c846a829b 0x57e25d882482af 0x59e079819b1109 0x5de022808f0175))) (q (q (w 0xe420bcc4c91169 0xed416a409d813a 0x62627781a882fb 0x9b20c7c5490405) (w 0x4620c9c2870596 0x6ac34b41198356 0x6a60d5881e833b 0x882001c1ab0005)) (q (w 0x130c3b841ab8356 0x42c0db41bb860a 0x114c0498750837f 0x71e02784928383) (w 0x5320e4c08f122d 0x53619e82f109de 0x1bd40e6c3950dd1 0x1d7439d80f083ab)))))) (q (q (q (q (q (w 0x77e30d846081e3 0x43c26084010b95 0x7ee0db81b30216 0x3617a82f30019) (w 0x1c2101c0ab0ce1 0x211a034c069058e 0xb1424c40718492 0x8bc08481ba840b)) (q (w 0x6ee04883f107e6 0xd040a2803904bd 0x1154050403989ea 0x28626c8331078e) (w 0xe600b82770071 0x11d425d88a906b5 0x8461c5875e828b 0x4e2e780170025))) (q (q (w 0x100a110c3b30b9d 0x68c08781fb0bae 0x6cc0db84c10342 0x2c08b87a88347) (w 0x45e0af843c8017 0x12ca009c1070025 0x774311410788ba 0x58e0ca816282bf)) (q (w 0x222a0d9c5470421 0x7642ff41b789f6 0xe05b800283b3 0x62205bc1470191) (w 0xe3405c40c984e6 0x51e16e81668173 0x20a0b3c43108a5 0x111c07a408388fa)))) (q (q (q (w 0x4e277801281eb 0x17fa050c4d10141 0x65c2ff4189884e 0x6660cc85fe832f) (w 0x17fa0eec4230bfd 0x73c2ff41fb883a 0x14e02985fe839f 0x462028c0510bfd)) (q (w 0x4c402b41198262 0x846098842e80af 0x10a2111c1310859 0x4c402a42278262) (w 0x136248804c80ab 0x19da098c4310551 0x24c46c88f10052 0xa602781110812))) (q (q (w 0x15a211bc5fd062d 0x4de09d81370296 0x52e28982010705 0x88211dc5b30e99) (w 0xd040be4221876a 0x8f6178823c82fb 0x6642a981dd096d 0x198402585b08333)) (q (w 0x9060e686d283bb 0xe1411f84ef047a 0xa6c14881990dea 0xa940ff4243868a) (w 0xb6c03c805300a2 0x8fc27780fb032e 0x19f43744051870a 0x1ba412881dd0b76))))) (q (q (q (q (w 0xb6422d819880a7 0xe14121829c832f 0xb5c0294199847e 0xd1c33882750332) (w 0x8fc277823d0da6 0xd140cb86f5070a 0x89402880528333 0x65c37a819908ca)) (q (w 0x8fc277823d0da6 0xd141a38671070a 0x1b4c1a281cc80a3 0x1bd41a284ef047a) (w 0xd141c2823f08b6 0x164c08485ac80a7 0x77411185c507ea 0x72a0cbc6610922))) (q (q (w 0x24320ccc0190232 0x3dc06a80d111aa 0x142c0cc83f91192 0xa74031855309de) (w 0x1a140cb86f505b2 0xd1c338805104a2 0x13bc11e86d30dd2 0x14c1a28385047e)) (q (w 0x14416d893880a3 0x1acc1c2823f00a6 0xd143594051868a 0x18e23b820480a7) (w 0x1904068c5350751 0x37e04e80de81ab 0xbe03c802f00e9 0x8f436983470405)))) (q (q (q (w 0xd141c2823f09de 0x213c18f828080f3 0x1d7402781c90546 0x65e3f485b50a6a) (w 0x241c0b4816d1035 0x16740cb81a10b32 0x1ca42e0855f02ca 0x15d42bd87150a6a)) (q (w 0x10cc03c80bd0aee 0xf7417f827f0a12 0x1bd41fe86bf0de2 0x1be402782750192) (w 0x1b4c1a386710006 0xe1411f84ef047a 0x73c069834500a2 0x36a001c3450d66))) (q (q (w 0xbc33f81e303e6 0xd14185809503fe 0x1c7203cc06f01ce 0x13e407381790816) (w 0x34c03c892281a7 0x19c4001827507b2 0xe1411f84ef068e 0x14c02884f9068a)) (q (w 0xfe40ad811880f3 0x247c1ec80790536 0x8fc277834500a2 0xa6c00c83f880f3) (w 0x15c04d80228033 0x7cc039800e8047 0x9d406482730a66 0xf6400c829d08d2)))))))))) (q (q (w 0x15e11f838509de 0x15c01183ed02f5 0x140218019053a 0x3241ec827300f2) (w 0xc48f80e704ea 0x8fc277823d068e 0x14427c8345070a 0xb5c491401980a6)) (q (w 0x19c400182750032 0x1c7200cc345068e 0x89404e831905ea 0x39c13a80c908ca) (w 0x13bc02880190006 0x11c385047e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8449622214986440482848),(4,16980385985),(5,72846340952475784269037701),(6,117112150016204),(7,8781690636507039613100),(8,14631420108),(9,567044548113810799563835555942),(10,77380144848943670346965168),(11,2040039),(12,8449622214986440482869),(14,1135037413527748797),(15,1121517267924459716),(17,8744788138962617802957),(19,4237311749177297981555786200275051154778791982),(20,284382280405248760023126927619183969521406245439946756),(21,1261030437330010129),(22,563012082607030357),(23,7674638256168252833927),(24,34156139355750087683940357),(27,9076770979996205637767),(28,136904298946775),(29,61146779985817524549330004855967055916),(30,72240992360238508785410188),(31,1022572326136232493918474911748),(37,136349105725449),(38,7464738912279247261020251908022289),(42,684622468900487209),(44,136904230830120),(49,1657386792527913039),(50,163),(52,10035384578061885341704),(53,8781505959783715446919),(54,16040190086),(56,972895731307307079),(62,12544200348019135275027),(63,9187478468785342161058),(64,66498963705999737239019660),(65,37783101327077308130410554),(66,1085494519158989007),(67,7748474768760792842387),(70,9003002018100077436949),(73,10920927384338631565337),(75,9445818456959444811921),(76,9445746396616225120401),(79,454910295165706265),(80,5192918373956085552022920720220375),(83,8412670166295875330089),(86,89471357796387604540751878),(87,1788117074863382532),(88,107),(89,14429642884),(91,120409476784302),(92,1013431976446238865),(96,9076883578784258318534),(97,990895282853150747),(99,120406590783635),(100,8892371100950639321293),(101,1139547610023682263),(102,1360499282686944387093446715847649129130197033),(103,37783101282031963524636692),(104,227055258755097),(106,209463072710681),(108,1121515617112555606),(110,621517536988779271418144784524),(111,8117526762517664202804),(119,8892344075504718577857),(120,15384998935372755279892),(122,4169419068204208431129),(124,968382232652865668),(126,508960090045620249),(127,218259904036963),(128,812186592452338919386493542404),(129,4612194981816908365865),(130,105562780213273),(131,77380144857962414540718253),(134,9335174032859749687512),(138,68917036543978810460512297),(139,33249039131141550169653268),(140,774709854475821097),(141,27808430103891370167140360),(142,604183655912936430039434002566),(147,11953940565911115702276),(148,11363757328498919055401),(149,309518561313305554164122075180),(152,519972228317351984283084773371408185507884),(153,118207835963539),(155,4237626198995285235836711134136529621507768328),(156,1139547609352544404),(158,9224371956932157210771),(159,32038674262801896899411984),(161,37480722248663321505382449),(162,945894397951657019323762663507),(163,1085480223091335304),(164,102266259734690),(165,1153060609204117697),(166,69219305198682468769243342),(167,15436669071),(168,10920927384338228887560),(169,4990007617582793082260203461935129),(170,76170738909512336157253657),(171,59489849110446716093548894898014552070),(172,604183958513357732669514055828),(174,2039848),(175,210014103380027),(176,61146779985817524438604509915531132972),(177,72846488364282292471103628),(179,277331515718263861816842534956),(181,14094969864054763257903),(183,911213333594141958286417928200),(184,210015110283311),(185,126941269622481847775969294),(186,4169401061503958286368),(187,1261037034399776773),(190,9187564039927376830671),(191,1481734860644581396),(196,136905372803112),(197,14021056788619625930829),(198,33853833920188962826453008),(199,1139543211641413805),(201,114860054490519156277485576),(206,8264825944947502260245),(209,487335527000796358573901588477979444715540),(212,8855121764102300934165),(213,1139537709519003701),(216,1121520016569286852),(217,1139543211977056444),(218,8032745361071041046989189721571369),(219,968371787560828991),(220,180876172984345),(221,56498437407202923667845911853809442841),(222,210014103650351),(223,11363464594522804396052),(224,27039029280733547775747421557626470067417999810585),(227,34155733486817281692606484),(228,11363433067675876794373),(229,1581108),(231,1581096),(234,136355549855831),(236,16711688232),(239,56494340006366492162824743079242678276),(240,138555311210687),(242,8449599695888791928980),(247,3449113),(248,4575269945379467411500),(250,126457864577158),(251,77380587606848379209236642),(252,12953559092),(253,128108608659496),(254,106115557081250),(255,9798992004),(259,9445746396066402181280),(260,1387141674135879699),(261,25636356155),(263,14056914439506230026321),(264,1117024664621449257),(265,279803768797992317850220757017),(266,549501283859177497),(267,10330559516385485201430),(269,15089733919008555704326),(271,32039855016569794759639046),(272,1117016417613045964),(275,1080992019110461481),(276,8449599695888791535749),(277,950348591616016516),(278,15436906723),(283,235851754364960),(285,1139543212245614780),(288,136354878636145),(291,125358017388676),(299,2031769),(301,1044962122311327879),(302,1261030437799796758),(312,15053020595190753755202),(316,1261030437799796756),(317,9445872508950864920789),(326,72846488539933675336818864),(329,62129319977047),(331,66498890031626629103747220),(336,1585335794821341216),(339,227056735150159),(341,1842030525603495980),(342,1085494519158988935),(361,34156139337704901708029969),(375,1540282755445891091),(388,250079908047615781915729231880),(390,31133566403653505653219348),(394,32040334654437557770166290),(397,77380144799408472895103136),(400,1044962122512515238),(404,16913473660),(407,3481897),(409,29319919473851127208026134),(412,4612194984565083340848),(420,20771479621279251839931340023090495532),(423,9260774488391446822937),(424,1531276106215890964),(427,126035128804232467466305562),(428,1477295581440581657),(430,9445818439365111021713),(431,122608030015634),(433,1477224662806241285),(435,15385147558008749203476),(442,262472305979671137239970709570),(443,348491185592990003398932198676129231609876),(444,1040450275608535175),(445,77378373754329416970027168),(446,136354543149262),(447,56494725401866776300593043830074408966),(455,9187586566722210693313),(458,7584145495),(465,1787965337627713540),(468,188022595969049),(485,76171403532808471092543643),(486,193520556802127),(489,76473561187221734990135458),(491,75264524615085071063580817),(495,8892402629996791210129),(503,1026943875309674628),(506,1062977070777794724),(509,67798376576657329583401236832008650818),(514,1896075923175292966),(516,10920927384338228887577),(520,8892321549808993599661),(530,128105990357032),(533,76473450452700903064961188),(537,62128246087688),(538,1098999269854716051),(539,6003845802397697481859374094794756),(549,13577366650331427348521),(550,1121528813736173783),(551,1603350193599430733),(555,968378385436033159),(561,31133049971380634846961686),(563,3468379745757778149401),(565,102762605791365006471888902),(566,29319919527894322736472084),(568,1153058409375523029),(572,1540282755446259737),(575,1720442134777831503),(582,188023401275417),(583,131407076245678),(594,14295408774),(595,9445818456959444689089),(598,77380144857964065217847501),(599,34155733495824480947347476),(613,1153060608063275196),(614,1531274456680013844),(618,1720443784716410942),(630,633901773527669423098173849748),(632,1085495069049110703),(645,106115691282594),(646,1711436585125765173),(647,1153060609606721729),(659,732949363068061302342146899973),(664,1153060608667254972),(665,8117526762517664243845),(666,3383639),(669,25636380731),(684,76473745654672370307825840),(686,8707908163811694452869),(687,14020088513050473570349),(688,4501514520122959978537),(689,1823994134176776196),(690,1842008532686258180),(691,9003002018100078477460),(695,3547445),(697,3481873),(702,3514649),(703,3547417),(705,3252519),(706,16711942240),(711,1387141674538803220),(713,3547433),(714,14610330271413866733609),(715,1783483730447679532),(716,1819512527466643500),(717,15385039458423552778281),(720,1333091880732508185),(721,33551491928950896100589612),(722,4612100396326377136148),(723,67405252188283597323616392),(725,1612349146651058246),(729,17249050865),(730,3252549),(731,3318085),(736,3481929),(737,2941257),(739,124826092304153396034289690),(740,1720442135448969310),(741,51177427936563469212387987540404125700),(742,51177427936563469212387987541813526534),(743,136354073264332),(744,4612194980714644938793),(746,15384967400829044949012),(747,2150190453584585897409895756611588),(749,1787965337157812228),(753,187472101801992),(755,3514711),(758,9445872502353861918882),(765,34156213174251582665654304),(766,3514721),(769,77380144799411771899838671),(772,3416421),(773,3449189),(776,3383655),(778,3449191),(779,3800484194429417340950),(780,6973432271944817221673),(781,32039670540121858879045636),(786,1153060608667197633),(788,37783433377478385121067088),(790,3481969),(791,633901773380059439514133176481),(794,1860053722890649650),(797,16711991398),(798,1477242806694608904),(799,3579082725450399875080),(801,136353871487108),(807,10957789352236864012308),(818,548888),(829,10367579136663048814640),(830,227056064061465),(832,1333091880732491801),(844,1612350795918647383),(845,16712073328),(855,1085473625552068770),(861,3137817),(879,141303955292256),(880,77380144830941916288123055),(889,262472608284849956897687650308),(900,210013029818430),(901,28412966809682178847457288),(905,3800452665382459850760),(906,3416445),(907,563003285909766176),(909,13134644792563942072388),(910,8117549265121833009292),(912,28412966863725374375903249),(913,1540282755446104086),(916,3383679),(919,196820165517379),(920,3137889),(921,1724931989905735712),(922,9335174030110970544343),(924,3121461),(925,3416405),(926,131957302001805),(927,210015110414430),(928,3449173),(932,77380144799408473029337248),(933,210015110414398),(936,262470492037476332793191841836),(938,1711436585461653596),(939,74357461319989076585472166),(941,37783433282875301464145940),(942,3416373),(944,139104395829441),(945,3514709),(946,9297843613625530097688),(947,1585329197751697495),(948,2941285),(949,210013029646387),(951,13134536697924198768681),(952,11363577184513824161817),(953,4169459608299785142320),(961,16711352344),(962,3449175),(964,3449161),(965,3579091732649654616072),(966,4169401060404446363656),(967,3579091732649788833800),(968,193520556802073),(970,623995533130310267332200071364),(972,37783433305410893599178784),(973,1612345298024325127),(977,1080990368634101844),(978,972895723387936791),(981,13134568224770857803817),(982,125357211164741),(983,1585329197751697440),(987,16711860310),(991,3514697),(992,34155733378734739530481672),(993,8892371100950437871782),(994,16711843924),(995,1477224662940590105),(999,14508622630532926236950536),(1003,436899744141484052),(1006,14508622630536774728974344),(1008,2039860),(1010,37783433354950489835978772),(1012,14610298737421724516418),(1014,463924093771915289),(1015,12101573072442370629657),(1020,1080969473349263401),(1023,1135032458745126981),(1024,9150584978438899777668),(1025,13208332681418425835527),(1026,74357719596934553157623974),(1032,7674638256168252850309),(1036,1121517267924459668),(1037,14508622639543973983731720),(1038,7268454065887833751560),(1040,29319919473846178935898120),(1045,1585320401456799761),(1046,4612194984565821636688),(1050,9445872513900143747292),(1051,9187469459386929922181),(1053,34156213124709237045723168),(1054,6493974569610265034833),(1059,972895731307823239),(1062,12544200348022960726041),(1063,56826646987983072070380302455355416580),(1065,1477242804748099601),(1068,1603340847884836900),(1070,1031444175731146949),(1073,77380587606848379947810983),(1078,609134207402535274839065378966),(1082,1121518367436087431),(1084,9335137996365948010660),(1089,4058720597062372016160),(1091,1117020816129425449),(1097,37783101282034714920910880),(1099,32040297616812779986280454),(1103,1139543212715376833),(1104,107599010140683813456879657),(1110,3579091727149680435208),(1111,9076798001593970114583),(1113,34156213124710336557350944),(1118,1603343596529541197),(1121,139102718173331),(1122,4501514517374382506009),(1124,1022438075987951764),(1131,188022327492633),(1132,10920927384338698674184),(1133,1261021640901402632),(1137,309519165997544756919495245870),(1144,1387177408666705956),(1146,1477224662806372377),(1148,1720443784716410974),(1153,119688268305299409180672066),(1154,139103053545568),(1165,2535563671855448907461402672087084),(1166,1117012568047149199),(1167,2031656),(1169,136349105791001),(1170,9076843046383383339107),(1175,2039832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x19c400180611245 0x8c14e8345068e 0x37a011c23f070a 0x8c14886b303f2) (w 0xe1400180e70032 0x3140ff4003868a 0x66096812f0292 0x2bc00080470a4d)) (q (w 0xec447140238b06 0x11e06280868087 0x184439481450c69 0x2d4436887480a3) (w 0x150413d82f109ea 0x230c04d81fe80a7 0x7ac2c740578272 0x1e62da812680e7))) (q (q (w 0x21e228811307c1 0x37200ac2af0029 0xed4301401b8036 0x860108118813b) (w 0x19ca057c4190959 0xdea05ac6cf02aa 0xc6c00840c581ee 0x34e19e8749040e)) (q (w 0xda41b8851f02c1 0xdac28f803a81b7 0x37607586728077 0xb14020824f04d5) (w 0x44e09781fe81bf 0x17e22e805f02c5 0x8a2020c041043d 0x21740f241198136)))) (q (q (q (w 0x112c06d81a2824f 0xd7206dc073059a 0x1daa09cc5490402 0x9aa0a2c19f036e) (w 0x1d42020c2650082 0x1cd20aac5a3037a 0x3242e7415b8312 0x841f840c9810a)) (q (w 0x8641a84d710f2 0x58630387290289 0x14e19f805300ad 0x138c21084590041) (w 0x14c35140218a82 0x29a02bc1d300a7 0x56c02b82ff03a6 0x4aa02bc7350842))) (q (q (w 0x1cc0a285370252 0x17142dd856f0e52 0x4ae284804f04d2 0x198c355824902ba) (w 0x211c353869f0d6a 0x8bc00b81d301f2 0xdc40c8089003e 0x20dc273843503fe)) (q (w 0x19417884f506ca 0x58e02b87c5072e 0x596353836f0d69 0x76405a836f0229) (w 0x58c17f8165071e 0x29a02bc4f500ae 0x7dc0a0815d0042 0x8603284e306ca))))) (q (q (q (q (w 0xac415d85030ab1 0x6443b0814b0022 0x16cc03284e307a6 0xcfc2d9802106ca) (w 0x59435140b580ae 0x182438a8028822b 0x23c04585930ade 0x208419986010bee)) (q (w 0x452014c2cf1056 0xcfc05a814183a6 0x74c010405780ae 0xd9402b807f0b66) (w 0x15c03f814100ca 0x50a010c06506ca 0x22cc44185110512 0xb3446280eb0bf6))) (q (q (w 0x1aac23a839707ba 0x1a9c33183ef0d62 0x20dc00f807f002e 0x19419f836505e2) (w 0x15e28d802103a6 0x2d61d280eb095d 0x1142fb873b03bd 0x1e2c1e1824d04aa)) (q (w 0x3ac022c2cd02ea 0x58e04880b48283 0x17ec45985110285 0x11d407588c51106) (w 0x146c1ee8143874a 0xb3400b836d0d56 0x5020b2c6a70d62 0x5943d686a9074a)))) (q (q (q (w 0x198c35886ab06da 0x5c35386a30d5a 0x15e010805703a6 0x14c439e808109d9) (w 0x1d7430881a28103 0x50608585770aea 0x18b438d80db0849 0x195c2b786090c2a)) (q (w 0x172432d86530caa 0x11c41cb822f0112 0x142403f801f1032 0x1ac435581150aaa) (w 0x1a9c356869f0d6a 0x456032801706ca 0x1bdc37386bd0255 0x2cc4238249016a))) (q (q (w 0x1fc1cb8837002e 0xdc044801f045e 0xcfc1b28819094a 0x2ce03282f109ea) (w 0x15bc30a862d01b5 0x23e432d86550cae 0x19ac33686730cde 0x15c00b80b30cca)) (q (w 0x22403f83970042 0x2ce03283651032 0x1e24027807104d1 0xca436d88f90caa) (w 0x5c05986690dae 0x1fc1cb833f00ae 0x2064252801f045e 0x76403283650042)))))) (q (q (q (q (q (w 0x1c60108057022a 0x2ce37b836f0d95 0x36e375836f0d8d 0x199a095c2cd0285) (w 0xf7409541438eca 0x1b943ff80448257 0x1b3c1b6812b01ba 0x2c40a1801701b6)) (q (w 0x1142848214808b 0x50c059801701b6 0x15840134045874a 0x157c0d1851f00c6) (w 0x15bc38a86150c5a 0x196c32986550cae 0x142435c86d911f2 0x6fa059c0170dae))) (q (q (w 0xec43a840db83da 0x18cc01d81a281bb 0x16842c485930c22 0x36c06e81850246) (w 0xee1b9836b00e6 0x15f410b80e5017d 0x13c01dc03b0b52 0x5c36b86b90db2)) (q (w 0x7641b583730166 0x1b0c194819d0db6 0x45403880450cd2 0x143a010c02100ae) (w 0x1b7437a82cd069e 0x9640968756808b 0x11942e780450dd2 0x52c27d823b0bda)))) (q (q (q (w 0x804265862509d6 0x11603283650d66 0xac415788af04b9 0x221c30784b50afe) (w 0x201202bc3fd10b2 0x122402b86e910c6 0x1d8435785cf01d6 0x52c27d82f107a6)) (q (w 0x110410084cb09d6 0x1b8c28785150c4a 0x3cc040405780ca 0x15c37a82d30cc2) (w 0x145402286e30222 0x52c312850f0882 0x1acc36e83650402 0x116010867109d6))) (q (q (w 0x18f202bc0b50de9 0x2240f2822f0372 0xb34027836500ae 0x12540af40718dea) (w 0x166c39483e503e2 0x16f42dd81850c12 0x159c117863d0f82 0x44407a80570112)) (q (w 0x13c16680710dc6 0x13ac28d86f106ca 0x16cc33886dd0dea 0x8448f8021008a) (w 0x15e010891e808b 0x1c601083a50db9 0x1b3407582130de9 0x15c03886dd0ce2))))) (q (q (q (q (w 0xdda02bc021008a 0x1b8c0e7850b0272 0x15c2d9818f0476 0x804338809106ca) (w 0x1acc36e80450d9a 0x792022c0650042 0x22402782cd103a 0x11ec3f44057816a)) (q (w 0xc419985fb0746 0x15c3718443059a 0x1bc41b2807101d6 0x1b341b483710d7e) (w 0x247c37a86f906de 0x8436e8671008a 0xb0c399847e8063 0x198402588ac80af))) (q (q (w 0x1c4079881080e3 0x14124814f03ea 0x1240768028800b 0x3cc0cd883c8053) (w 0xd401980710f1e 0xa32019c249009e 0x49c1f383e903ea 0x7941e586af0192)) (q (w 0x69c0998047018e 0xcec01981ff012a 0xbc427781190c86 0x12ca01ac06509f6) (w 0x1e3c24382c10432 0x13ec19d8249000a 0x4da002c06503fa 0x182438a832f11e2)))) (q (q (q (w 0x9742bb857b0eba 0x9d400e80050146 0x66c299805d0e3a 0x13c014866101e6) (w 0x1afc37886b306ca 0x444075849105e2 0x1b3404d80070dc6 0x1da002c6f906de)) (q (w 0x2540638147123a 0x154079819b0582 0x13c038878f03fe 0x190c19d82490066) (w 0x1acc1b28035000a 0xe941b786cd05e2 0x13ec0758031123e 0x11437c86dd0ce2))) (q (q (w 0x36c0aa40058042 0x15d43ae872900e6 0x9c410d80bf0aee 0x13c075850900ae) (w 0x7415686e8803b 0xce35f86f1004a 0xfa415d82b10961 0xf2c357812707ce)) (q (w 0x4cc02380c703ca 0xcc0ff8095034e 0xbc427781190c86 0xce03286f909f6) (w 0x1740f9835f01ad 0x26c00380f30a66 0x1c0148660800f 0x51201ac6bf0de2))))))) (q (q (q (q (q (q (w 0x11e18480bf0d76 0x10dc13882370b21 0x11c047808b0436 0x9400e86e9025e) (w 0x44407586bf0de2 0xaf42d3401d809e 0x15404a80c7076e 0x3cc0cd801d03fe)) (q (w 0x1afc37880290cc2 0xd436e86710c86 0xd9400280330dc6 0x1b341b483710d66) (w 0xc448f83a506de 0x1b7433880450df2 0xed40a640058042 0x464400401d8766))) (q (q (w 0x1262010c33d05e2 0x8e41b140258a3e 0x18c2b0891a8053 0x36c03981a30a3e) (w 0x195c2b786150c5a 0x14242e4865b0caa 0x244019c03b0063 0xd9402780210d9a)) (q (w 0x1be433886bf0de2 0x1bd400286b30012 0x1d4201ac6e9123e 0x15dc085875d00e6) (w 0x13c04882170f9e 0x11623e83488077 0x61c24a87150a1a 0xe8c10b803b0aee)))) (q (q (q (w 0xdac23e847b1206 0x17542c5403b86e6 0x43c11c8583015a 0x11ec01d89030002) (w 0x172a000c04f0122 0x12643a8851f01be 0x170431680730052 0x2442bb857b0eba)) (q (w 0x61c0c2837306d6 0x18b401285cc8077 0x14f432d86570ade 0x9e405480e501c6) (w 0x6140c3803b042e 0x9604886bf0de2 0x9e407280e30ee5 0x127c319857f042e))) (q (q (w 0x1ca012c091004a 0x125c3a880270e72 0x9e2848185030e 0x43c28f82090ac9) (w 0x4ec24d891b0242 0x18b406d80730b42 0x15dc2bd875d065e 0xdac138804f0122)) (q (w 0x193c056403b86e6 0x394023c0e3021e 0x85c13c80a90746 0x240c2c180270076) (w 0x13c0008025058a 0x1bd448f86bf0de2 0xdac338809107fa 0x2437c86cd06e6))))) (q (q (q (q (w 0xd401080050d66 0xe8a01ac00506ca 0x85c13c80a9008e 0x240c01385830076) (w 0xc40008025058a 0x24435f86f1009e 0x9fc000c6cd06d6 0xd41cb8221003a)) (q (w 0x1bd448f867106ca 0x1435980090df2 0xa5c04d8800804b 0x27c36682f1067a) (w 0x17440f480f706ca 0x1acc00486f90dea 0xde42528296804f 0xd9400082f1067a))) (q (q (w 0x2437c86f501ee 0x40c13f86e90d66 0x7a401383970442 0x19c401286e30ba2) (w 0x1435980090df2 0x5ca000c91f0dea 0x206a012c5a3041a 0x1d4409181830746)) (q (w 0xa4135824d1206 0x1d742e080db00e6 0x3a413c85770af6 0x3bc04b82c10cc2) (w 0x13c35f86f106ca 0xdcc1b586710122 0x154c07b80d30d9a 0x448f80090df2)))) (q (q (q (w 0x1cfa013c0050d66 0x1ca406d80730b46 0x9e42bb85750eba 0xdcc1b580910d7e) (w 0x18401e848e8063 0x3a433083df0336 0x88416c845b0062 0x1ba40138397076a)) (q (w 0x27c37180090df2 0x154c07b80d30d9a 0x1acc0008671123e 0x8bc2ae4027800a) (w 0x92409e826703fe 0x7140dd833b0992 0x1abc0a480c508ba 0x2dc3ae873b0b82))) (q (q (w 0x96c27885770af6 0x198417b80e904f2 0x3bc04b85cf0582 0x13dc048804f094e) (w 0x1b8c04283d90832 0x3dc06986cd013e 0xc603286710aa6 0x4240f3800b0031)) (q (w 0xcbc0dd81350992 0x15dc2bd875d0e76 0x198408f80e904f2 0x66c3e1850b034a) (w 0x7f40c081950d5e 0xf4424384b70656 0x88416c80af08b6 0x10641ec80310766)))))) (q (q (q (q (q (w 0x27c3718027010a 0x3dc06986cd0122 0x42a9891f009e 0x141b286b30ce2) (w 0x2e0ae800180ca 0x2fa00cc1d30001 0x14ac04884410cf6 0xd0403f80a10d46)) (q (w 0x138c00b86ab08ea 0x502013c0650196 0x14c405f87dd03d2 0x4435184650122) (w 0xb4401383b5003a 0x1aac34f86ad044e 0x43406586b1002e 0x414024834109ea))) (q (q (w 0x1b7c04c865f0ff2 0x198c1a083bb0652 0x7408186a8804f 0x5c355807f072e) (w 0x13c019403180ca 0x5c355869f0d5a 0xd9401886a30122 0x6435880270cc6)) (q (w 0xd9400280010016 0x117c31780a68017 0xf44226815b0366 0x5f401c801105b2) (w 0x1dba018c54d0682 0x3e401b830d02c2 0x139c08e822f0112 0xbc400f8819106e)))) (q (q (q (w 0xf541b2834109ea 0x19400b86ab0d52 0xe5c00c815d014e 0xe400882d9078e) (w 0x2c226817d0a9a 0xd9400280010682 0x75c35981d10003 0xba418a40018002)) (q (w 0x7b42cb400585d6 0x23431f400b83d6 0x3ac166804f038e 0x19c4000839309d6) (w 0x165200cc91f0dba 0x224c340819300f2 0x6bc2c987150f12 0x18042fb85f903d6))) (q (q (w 0x1ebc31f8799011e 0xb3402786f1038e 0x6437c850901d6 0xbfc37a891f0002) (w 0xef200cc6710dba 0x17dc10b87ef0f4a 0x7e16685770b7a 0x19c43668163123d)) (q (w 0x6600c86f50dba 0x1cc29082a10381 0x1c54197860101b6 0x15dc2bd857f0eba) (w 0x11b405f839b0742 0x1f5a019c509009e 0x247c36e86710002 0x143c00d8246806b))))) (q (q (q (q (w 0x80411d889f0ace 0x1d841c984eb0b66 0xe8c0b8800a8037 0x17d42bf872904ba) (w 0xe943c887170c02 0x1be4005c0eb011e 0x1afc37880010036 0xd436e86b30112)) (q (w 0x6e00c891f0ce2 0x10ac0b385210df1 0xb0c3b881090216 0x7a41e284c30976) (w 0x3c4300830306a2 0x8c43ae873b0e2a 0x46c2bb857f045e 0x124435f827908da))) (q (q (w 0x27c371804f0122 0x6448f800101d6 0x19c400d86cd0dba 0x7401040198d66) (w 0x8e40bf80288037 0x198402588da8043 0x6c06786e28053 0x2437c80010712)) (q (w 0x1b8a01ac6f50032 0xe2400d82970c32 0x1be401a808901ee 0xcf417886f50012) (w 0x834021401b8032 0xba404181310e7e 0x1ca4181818b0a42 0x15dc2ba873b0e2a)))) (q (q (q (w 0x16940f681eb013e 0x1afc37a85090122 0x55c18140358002 0x194c32a873b0c2a) (w 0x171c041403d91f2 0x192c29e87090a42 0x14242e987630e52 0x176c2ca87728087)) (q (w 0x11ac11c847b058a 0x2940548043060e 0x85c07280e301c2 0x1afc378803504f2) (w 0x2442d281eb0dea 0x6c36680010ce2 0x247c00c80090df2 0x194115401b8d66))) (q (q (w 0x10e03286ae806b 0x1fa023c0650a15 0x194062404980ca 0x1d403683de8097) (w 0x3dc069402f805e 0x64359801b0aa6 0xdf41ac80ee80ab 0xcec22e8249002a)) (q (w 0x154c10e81c5008e 0x9200ac0f709f6 0x1d443748067024a 0x173c14f80850c36) (w 0x6040218191016e 0x1afc37884a7002a 0x5617482e50aa6 0x6042eb80670049)))))))) (q (q (q (q (q (q (q (w 0x874374861b0ea2 0x16c023841900d2 0x116c14e841107ea 0xed4110837d05b2) (w 0xba43b88109002a 0xc0c0f484c305d6 0x15cc2e080db00e6 0x8c43ae873b01e2)) (q (w 0x15ec0f7822f0472 0x3a4014811b0aee 0x1afc378800100de 0x6c2a980090df2) (w 0x27c3718091009e 0x247c33880550d9a 0x5600c86b301ee 0x1dc4023810900bd))) (q (q (w 0xc0c0f484c306ba 0x2443ae873b01e2 0x36c24085cc804b 0x1ba42ee856f0a7e) (w 0x414f808508d6 0xa628486bf0de2 0x3dc22d8061005d 0x41a017c19b05be)) (q (w 0xd7429f804708e6 0x25c1be802903d2 0x394071802f0442 0x194c10b82790152) (w 0xb7c0cd80250aee 0x428480150cc2 0x6c2a980090df2 0x1b8c04880190d66)))) (q (q (q (w 0x19c402a86cd013e 0x1cc41e64015923e 0x95c00a401988fe 0x11d41d28116802b) (w 0x24400b86ab01d6 0x76433186a30d62 0x41a08059067e 0x83426a401b802a)) (q (w 0xeac2e988e30e52 0x1652012c03d06fe 0x95439485db0a76 0x1ebc41d878d0bea) (w 0x23c04582cd009e 0x1adc36380b501d6 0x1b2c00b87a30d92 0xcfc0b180298cce))) (q (q (w 0x9543794055925e 0xc0c3e383bf05d6 0x15fc39d85c10c02 0x2fc11885770af6) (w 0x86010804f0236 0xc0c23584bf1005 0x15d4161873b0c22 0x2fc01082610aee)) (q (w 0x86075804f0236 0x1b9c35e86ed0352 0xcfc01480550cde 0x178c1834055802e) (w 0x1661a0858480af 0x1cec30885ab0605 0x2fc13085770aea 0x15402c405b8236))))) (q (q (q (q (w 0xc0c00287c680ab 0x15dc2bd873b0b82 0x102002c04f00ae 0xba412a879b0b86) (w 0xc0c03e846b097e 0x402a801a8083 0x16c002401b802a 0x15e0ae801480ab)) (q (w 0xb3427a80eb02a5 0x12ec00c405985e2 0x1cec05d83030082 0x1a8c355801f000a) (w 0x13c00b81d30162 0x1640148091059a 0x24401040058d36 0x15c00287828033))) (q (q (w 0x1600d80150002 0x20b200fc3890091 0x11d42218755041e 0xa635486ab0043) (w 0xed400e83850021 0x1cbc2b781a2803b 0x1d6c309864d0216 0x10628483670a4a)) (q (w 0x161401c801d003d 0x1b7a00ec015000a 0x1b5c36d86d50042 0xa4358401f802e) (w 0x7c08685510652 0x400e82270a0a 0x15c002801b09ea 0x7600a84e7002e)))) (q (q (q (w 0x74c28d8905004d 0x1402b8585002a 0x15405f401f802a 0x2a410b4021809e) (w 0x1f942ee80250afe 0x7ac04885090606 0x28c2ba8216804b 0xb9425f833500a2)) (q (w 0x4414f80250986 0xe427a81050172 0x8434f80410a12 0x4623a80b10122) (w 0x195412a81250809 0x441cb88f9007a 0x11d405886a30122 0x1a6c0e980170d56))) (q (q (w 0x42c2801f0652 0x5402b80050036 0x75c00a8783003a 0x74c00a4005802a) (w 0x3ac00580328023 0x124400080530d6a 0x15c356869f000a 0xbfc00886630776)) (q (w 0x64351400b802a 0x1ab434f80010016 0x4435580570cc6 0xc2000c015002e) (w 0xe2440c400b870e 0x78422b40198112 0xc3401b819f09c2 0x6c404e822f023a)))))) (q (q (q (q (q (w 0x139c00580190712 0x8b435480a705e2 0x1a9c01c844d0a9a 0x44355800101b2) (w 0x5427a8017063a 0x540eb8057000a 0x1acc07b86dc8003 0x1ba414986dc800b)) (q (w 0x436981ab0012 0x4600082408017 0x437a80fd0da5 0xebc01140158ce2) (w 0x5bc2af850d0b2e 0x164c38a85350c62 0x17142de85bb0f7e 0xa24142828304da))) (q (q (w 0x142400086d30de2 0x16dc08085628033 0x82c0b8808b0b32 0x196405d81770abe) (w 0x179c2bf87150b82 0x235c2f485e10bca 0xdd41d383530156 0x10cc28482ff0032)) (q (w 0x1b4c1ee83fd009e 0x1bd435f86f10002 0x246c0c2803a8037 0x1d7403980db008a) (w 0x85a00ec0910aee 0x6c366801d0156 0x1bc435f8011002a 0x1acc00586f90866)))) (q (q (q (w 0x13c00086f50da6 0x2282008c671123e 0x33200ac6990ed2 0x14241ce836906e2) (w 0xfec08f89248037 0x18b432c840907c2 0x17942f385930c12 0xaac46b85e90bc2)) (q (w 0xdd41d383530ac2 0x1ba427c801b0032 0x17440f581ed002a 0x84404f81110886) (w 0x142421980110dc6 0x247c027800b0df2 0x1bd433886f10d7e 0x2e35980010da6))) (q (q (w 0x4600083af0da5 0xe00980030b9d 0x1b4c37c81ab03a9 0x2ac0bb40138002) (w 0x19342bf8011109e 0xa9c37886bf0a6a 0x142400585250c82 0x1bd400086d30ce2)) (q (w 0x8bc3ca40158026 0x164c026885303f6 0x18b432387890c9a 0x3a00cc3d90c92) (w 0x16641c4815903b6 0x8bc11a80890ac6 0x23d412482530b9a 0x3ec0e787c70896))))) (q (q (q (q (w 0x11cc17780190cc2 0x1afc0b584990022 0x15bc359851b0de2 0x190439485350c9a) (w 0x192431686470f12 0x192c2fe87670dba 0x436985090a4a 0x1bd4165844904fe)) (q (w 0x3e37184ef07b2 0x5400788bd11ad 0x190429a86710dd2 0x142429286470c16) (w 0x1b4c37a800b0026 0x244266400f8002 0x191c3a0800f0d9a 0x19c400086d30a4a))) (q (q (w 0x3e00985090016 0x19542c987850045 0x1d443f481710cb6 0x4448f804f0866) (w 0x1bd436986f10d7e 0x19c40f681eb0002 0x44a008c00f0026 0x176c299841700f6)) (q (w 0x8d4330847309f2 0x134314824904a6 0x73c0da87c711ea 0x7ac0f486f10d7e) (w 0x19342c982cb04de 0x192431686470f12 0x1d9c36e838901ee 0x1124290864b0bfa)))) (q (q (q (w 0x436986f50a12 0x19c427786e907b2 0x4fa00ac0130016 0xce40b588530f56) (w 0x18b400a86e30466 0x192439487890c16 0xb2c29086410c8e 0x2c37880110892)) (q (w 0x19c435985090dea 0x4c00781ed03d6 0x73c0d686808023 0x1fa40b480ff0c6a) (w 0x1ca4153874b0ea2 0x174c22480830b26 0xb426687e50bba 0x44366809105ce))) (q (q (w 0x1afc00781eb03da 0x436986710de2 0x4c28486f50016 0x354369400f8d66) (w 0x30c1ab40118002 0xea405d85e10112 0x13c17683890156 0x5442686cc802b)) (q (w 0x17d43b386dd000a 0x73c06885750ba6 0x19c4008852503d2 0x4c28486f50016) (w 0x3c17683a70d66 0x1b4a002c0010da6 0x1bd40028001072a 0x154c370804a800b))))))) (q (q (q (q (q (w 0x1ba43f6891e8017 0x3e00086d30ce2 0x14d439181c9007d 0x9742bb85750eba) (w 0x1afc00783fd123e 0x3ac05580050922 0x4369839f0ce2 0xaec035804a801f)) (q (w 0xbd40068047006a 0x13bc017831902b2 0x154c04b800701ee 0x175a003c3891192) (w 0x44430b808711e2 0x22c00386e307aa 0x19840bb80bb0112 0x3a42bf856f0c12))) (q (q (w 0x1c2c2f485e1045e 0x1afc1d7848d0e26 0x94402780050de2 0x2437c84630d9a) (w 0x2ac48f800f0dba 0x1acc33880010da6 0x15d401540078dd2 0x1c0cd86610cfa)) (q (w 0x2ac35980050dd2 0x247c33880010da6 0x13c40e1804a800f 0x154c20c83d90642) (w 0x3422786e2801b 0xc8c0e4884f097e 0x182429a87230752 0x15d4124824b0eba)))) (q (q (q (w 0x1afc05e870b0aee 0x1be405580050de2 0x1acc00786dd0012 0x1c338891f009e) (w 0x3600086d3075e 0x2c25b845d008d 0x225a005c5530832 0x54404982530252)) (q (w 0xcbc47883270e46 0x15d42bd875d0a6a 0x46088804f0aee 0xc8c42784bf089d) (w 0x162430485350752 0x92c12984370b16 0x21a009c04f0156 0x23c40c681290982))) (q (q (w 0x15bc304809311b2 0x11e42f485e10b26 0x5dc05d808b0026 0x2c37181110022) (w 0x34074866105be 0x124437886bf075e 0x436980ab000a 0x3c36e80090df2)) (q (w 0x19c448f804f0d66 0xa005c00707fa 0x1b3437182e50182 0x119c00887210492) (w 0x3a401583af0e16 0x10c0c88661016e 0xff427c800b0336 0x1bc448f804f000e))))) (q (q (q (w 0x436980ab000a 0x1b7400486f90ce2 0x1acc0e886b3001e 0xa002c15d0007) (w 0x5c31d400783a6 0x43db83950013 0x1a6c001400b8006 0x43db400b8016)) (q (w 0x2ac23140018006 0x3e1d7870a801b 0xa008c38907ad 0x1fb400240098012) (w 0x3a009c0090002 0x3e128804f0156 0x3c07380110209 0x4c00386a7068a))) (q (w 0xc00280010016 0x343e240078012 0x400280030012 0x24bc0014001800e) (w 0xe3f080018002 0xc35980010395 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h32 h36 h44 h52 h58 h59 h63 h64 h78 h91 h92 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u78 Z1542 78),(R (R Z2616 u52 52) u59 59),Z3764⟩,⟨(R u65 Z437 65),(R u37 Z1906 37),(R u63 Z2824 63),Z4008⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2138 u44 44) u58 58),(R u92 Z3097 92),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1182,(R u78 Z2362 78),Z3500,Z1182⟩⟩,⟨⟨(R u65 Z71 65),(R u37 (R u1 Z1672 1) 37),Z2684,Z3820⟩,⟨Z509,(R u37 Z1959 37),(R (R Z2885 u52 52) u64 64),(R Z4066 u32 32)⟩,⟨Z942,(R (R Z2191 u44 44) u59 59),(R (R Z3179 u58 58) u64 64),Z942⟩,⟨(R u57 Z1242 57),(R u63 Z2390 63),Z3563,(R u57 Z1242 57)⟩⟩,⟨⟨(R u36 Z151 36),Z1757,Z2753,Z3873⟩,⟨(R u92 Z603 92),Z2011,(R u57 Z2927 57),(R Z4098 u60 60)⟩,⟨(R u85 Z1060 85),Z2255,Z3301,(R u85 Z1060 85)⟩,⟨(R u92 (R u91 Z1370 91) 92),(R (R Z2458 u44 44) u64 64),Z3656,(R u92 (R u91 Z1370 91) 92)⟩⟩,⟨⟨(R u78 Z288 78),(R u36 Z1819 36),Z2794,(R Z3915 u60 60)⟩,⟨(R u15 Z725 15),(R Z2058 u100 100),(R u121 Z2945 121),Z4144⟩,⟨(R u85 Z1112 85),(R u101 Z2322 101),Z3322,(R u85 Z1112 85)⟩,⟨(R u85 Z1488 85),(R (R Z2563 u52 52) u58 58),Z3718,(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1553,Z2636,Z3776⟩,⟨Z459,(R u37 Z1913 37),Z2842,Z4020⟩,⟨Z883,Z2144,(R u63 (R u57 Z3106 57) 63),Z883⟩,⟨Z1201,(R u78 Z2368 78),Z3508,Z1201⟩⟩,⟨⟨(R u1 Z102 1),(R u101 (R u65 Z1698 65) 101),(R Z2696 u100 100),Z3827⟩,⟨(R u15 Z517 15),(R u37 Z1972 37),Z2893,(R Z4071 u32 32)⟩,⟨(R u91 Z971 91),Z2198,Z3193,(R u91 Z971 91)⟩,⟨(R u121 Z1280 121),(R u15 Z2395 15),Z3569,(R u121 Z1280 121)⟩⟩,⟨⟨Z158,Z1765,Z2767,Z3877⟩,⟨(R u78 Z654 78),(R u36 Z2022 36),(R u121 Z2931 121),Z4118⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2265,Z3305,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u91 Z1393 91),Z2483,Z3665,(R u91 Z1393 91)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2798,Z3931⟩,⟨(R u15 Z782 15),(R u57 Z2070 57),(R u121 Z2977 121),(R Z4151 u60 60)⟩,⟨(R u21 Z1131 21),Z2332,Z3331,(R u21 Z1131 21)⟩,⟨Z1500,Z2573,Z3724,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1584 91),Z2643,Z3784⟩,⟨Z475,(R u101 Z1935 101),Z2859,Z4030⟩,⟨Z898,Z2164,(R u63 (R u57 Z3118 57) 63),Z898⟩,⟨Z1217,(R u78 Z2373 78),Z3514,Z1217⟩⟩,⟨⟨(R u65 Z117 65),(R u36 Z1723 36),(R u37 (R u21 Z2710 21) 37),Z3831⟩,⟨(R u15 Z530 15),(R u101 Z1986 101),Z2908,(R Z4075 u32 32)⟩,⟨Z989,Z2217,Z3208,Z989⟩,⟨(R (R Z1310 u28 28) u58 58),(R u63 (R u15 Z2402 15) 63),Z3620,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z173,(R u36 Z1773 36),Z2771,Z3881⟩,⟨(R u78 Z702 78),(R u36 Z2030 36),(R u121 Z2935 121),Z4124⟩,⟨(R u21 Z1085 21),(R u37 Z2278 37),Z3309,(R u21 Z1085 21)⟩,⟨(R u92 (R u91 Z1426 91) 92),Z2487,Z3680,(R u92 (R u91 Z1426 91) 92)⟩⟩,⟨⟨Z375,(R u37 (R Z1888 u5 5) 37),Z2804,(R Z3937 u60 60)⟩,⟨(R u78 Z816 78),(R u121 Z2093 121),(R u121 Z2981 121),(R Z4156 u60 60)⟩,⟨(R u21 Z1144 21),Z2343,Z3341,(R u21 Z1144 21)⟩,⟨(R (R Z1524 u14 14) u32 32),Z2588,Z3746,(R (R Z1524 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u92 Z1645 92),Z2674,Z3791⟩,⟨Z500,(R u101 Z1939 101),(R (R Z2880 u52 52) u64 64),Z4042⟩,⟨Z930,Z2168,(R Z3155 u127 127),Z930⟩,⟨Z1226,Z2383,Z3524,Z1226⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1727 36),(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1997 101),(R u57 Z2923 57),Z4085⟩,⟨(R (R Z1014 u28 28) u52 52),Z2221,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R (R Z1014 u28 28) u52 52)⟩,⟨(R u92 Z1325 92),(R (R Z2434 u79 79) u127 127),Z3651,(R u92 Z1325 92)⟩⟩,⟨⟨(R Z193 u100 100),Z1808,Z2790,Z3885⟩,⟨(R u78 Z720 78),Z2051,(R u121 Z2940 121),Z4135⟩,⟨(R u85 Z1107 85),(R u101 Z2304 101),Z3317,(R u85 Z1107 85)⟩,⟨(R u92 Z1438 92),(R u121 Z2516 121),Z3712,(R u92 Z1438 92)⟩⟩,⟨⟨Z405,(R u101 Z1896 101),Z2813,(R Z3988 u32 32)⟩,⟨Z822,(R u121 Z2106 121),(R u121 (R u91 Z3040 91) 121),(R Z4165 u60 60)⟩,⟨(R u85 Z1166 85),Z2356,Z3434,(R u85 Z1166 85)⟩,⟨(R u78 Z1538 78),Z2592,Z3760,(R u78 Z1538 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u78 Z1545 78),(R (R Z2618 u52 52) u59 59),Z3769⟩,⟨(R u65 Z440 65),(R u37 Z1907 37),Z2829,(R Z4011 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2140 u44 44) u58 58),(R u92 Z3098 92),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1188,(R u78 Z2365 78),Z3501,Z1188⟩⟩,⟨⟨Z87,(R u37 (R u1 Z1677 1) 37),Z2686,Z3821⟩,⟨Z512,(R u37 Z1961 37),Z2887,(R Z4068 u32 32)⟩,⟨Z943,(R (R Z2193 u44 44) u59 59),(R (R Z3180 u58 58) u64 64),Z943⟩,⟨(R u57 Z1245 57),(R u15 Z2391 15),Z3564,(R u57 Z1245 57)⟩⟩,⟨⟨Z155,Z1758,Z2764,Z3874⟩,⟨Z618,(R u36 Z2016 36),(R u57 Z2928 57),Z4115⟩,⟨(R u85 Z1061 85),Z2256,Z3302,(R u85 Z1061 85)⟩,⟨(R u92 (R u91 Z1372 91) 92),(R (R Z2460 u44 44) u64 64),Z3658,(R u92 (R u91 Z1372 91) 92)⟩⟩,⟨⟨(R u78 Z293 78),(R u36 Z1825 36),Z2795,(R Z3925 u32 32)⟩,⟨(R u15 Z730 15),(R Z2060 u100 100),(R u121 Z2973 121),(R Z4145 u60 60)⟩,⟨Z1128,Z2325,Z3325,Z1128⟩,⟨(R u85 Z1490 85),(R (R Z2565 u52 52) u58 58),Z3719,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u63 (R u15 Z1569 15) 63),Z2639,Z3778⟩,⟨Z462,(R u101 Z1932 101),Z2851,Z4023⟩,⟨Z894,Z2147,(R u57 Z3111 57),Z894⟩,⟨(R Z1203 u32 32),Z2369,Z3509,(R Z1203 u32 32)⟩⟩,⟨⟨(R u1 Z103 1),(R u101 (R u65 Z1703 65) 101),(R Z2697 u100 100),Z3828⟩,⟨(R u15 Z519 15),(R u37 Z1974 37),Z2897,(R Z4072 u32 32)⟩,⟨(R u91 Z979 91),Z2201,Z3205,(R u91 Z979 91)⟩,⟨Z1288,(R u63 (R u15 Z2398 15) 63),Z3570,Z1288⟩⟩,⟨⟨(R u36 Z159 36),(R u36 Z1770 36),Z2768,Z3878⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z2023 36),(R u121 Z2932 121),Z4120⟩,⟨(R u21 Z1077 21),Z2268,Z3306,(R u21 Z1077 21)⟩,⟨(R u92 (R u91 Z1421 91) 92),Z2484,Z3666,(R u92 (R u91 Z1421 91) 92)⟩⟩,⟨⟨Z332,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2799,Z3933⟩,⟨(R u15 Z784 15),(R u57 Z2074 57),(R u121 Z2978 121),Z4152⟩,⟨(R u21 Z1133 21),Z2335,Z3333,(R u21 Z1133 21)⟩,⟨Z1507,Z2579,Z3733,Z1507⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1633 92),Z2644,Z3786⟩,⟨Z489,(R u101 Z1936 101),Z2862,(R Z4031 u60 60)⟩,⟨Z901,Z2165,(R u121 Z3137 121),Z901⟩,⟨Z1222,(R u78 Z2374 78),Z3515,Z1222⟩⟩,⟨⟨(R u65 Z118 65),(R u36 Z1724 36),(R u37 (R u21 Z2716 21) 37),Z3832⟩,⟨(R u91 Z554 91),(R u101 Z1987 101),Z2909,(R (R Z4076 u32 32) u60 60)⟩,⟨Z990,Z2218,Z3209,Z990⟩,⟨(R (R Z1311 u28 28) u58 58),Z2409,Z3632,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z179,(R u36 Z1774 36),Z2776,Z3882⟩,⟨(R u78 Z709 78),Z2031,(R u121 Z2937 121),(R Z4130 u60 60)⟩,⟨(R u85 Z1103 85),(R u37 Z2281 37),Z3310,(R u85 Z1103 85)⟩,⟨(R u92 (R u91 Z1427 91) 92),Z2488,Z3707,(R u92 (R u91 Z1427 91) 92)⟩⟩,⟨⟨Z400,(R u101 Z1889 101),Z2806,Z3938⟩,⟨(R u78 Z817 78),(R u121 Z2096 121),(R u121 Z3027 121),(R Z4157 u60 60)⟩,⟨Z1154,Z2346,Z3395,Z1154⟩,⟨(R u78 Z1529 78),Z2589,Z3756,(R u78 Z1529 78)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u92 Z1651 92),Z2675,Z3816⟩,⟨(R u78 Z503 78),(R u101 Z1941 101),(R (R Z2881 u52 52) u64 64),Z4046⟩,⟨Z931,Z2169,Z3158,Z931⟩,⟨Z1228,(R u63 Z2385 63),Z3525,Z1228⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1728 36),(R u101 (R u85 Z2742 85) 101),Z3861⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1998 101),(R u57 Z2924 57),Z4090⟩,⟨(R (R Z1015 u28 28) u52 52),Z2222,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R (R Z1015 u28 28) u52 52)⟩,⟨(R u92 Z1326 92),Z2435,Z3652,(R u92 Z1326 92)⟩⟩,⟨⟨Z247,Z1811,Z2791,Z3886⟩,⟨(R u78 Z721 78),Z2052,(R u121 Z2941 121),Z4137⟩,⟨(R u85 Z1108 85),(R u101 Z2310 101),Z3318,(R u85 Z1108 85)⟩,⟨Z1447,Z2537,Z3713,Z1447⟩⟩,⟨⟨Z406,(R u101 Z1898 101),(R u63 Z2814 63),Z3992⟩,⟨Z823,(R u121 Z2109 121),(R u121 (R u91 Z3041 91) 121),Z823⟩,⟨(R u85 Z1168 85),Z2358,Z3436,(R u85 Z1168 85)⟩,⟨Z1539,Z2593,Z3761,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u78 Z1546 78),(R (R Z2619 u52 52) u59 59),Z3773⟩,⟨(R u65 Z446 65),(R u37 Z1910 37),Z2838,(R Z4012 u60 60)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2141 u44 44) u58 58),Z3099,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1189,Z2366,Z3505,Z1189⟩⟩,⟨⟨Z88,(R u37 (R u1 Z1678 1) 37),Z2688,Z3823⟩,⟨(R u15 Z513 15),(R u37 Z1970 37),Z2888,(R Z4069 u32 32)⟩,⟨Z946,(R (R Z2194 u44 44) u59 59),(R (R Z3181 u58 58) u64 64),Z946⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u63 (R u15 Z2392 15) 63),Z3566,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1760 u100 100),Z2765,Z3875⟩,⟨(R u78 Z650 78),(R u36 Z2017 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4116⟩,⟨(R u85 Z1062 85),Z2261,Z3303,(R u85 Z1062 85)⟩,⟨(R u92 (R u91 Z1373 91) 92),(R (R Z2461 u44 44) u64 64),Z3660,(R u92 (R u91 Z1373 91) 92)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2796,Z3926⟩,⟨(R u15 Z731 15),Z2064,(R u121 Z2974 121),Z4146⟩,⟨Z1129,Z2329,Z3327,Z1129⟩,⟨(R u85 Z1493 85),(R (R Z2567 u52 52) u58 58),Z3721,(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 (R u15 Z1573 15) 63),Z2641,Z3780⟩,⟨Z463,(R u101 Z1933 101),(R Z2856 u127 127),Z4025⟩,⟨Z896,Z2154,(R u57 Z3112 57),Z896⟩,⟨(R Z1206 u32 32),(R u78 Z2370 78),Z3510,(R Z1206 u32 32)⟩⟩,⟨⟨(R u1 Z104 1),(R u101 (R u65 Z1704 65) 101),(R Z2698 u100 100),Z3829⟩,⟨Z521,Z1983,Z2906,(R Z4073 u32 32)⟩,⟨(R u91 Z980 91),Z2203,Z3206,(R u91 Z980 91)⟩,⟨Z1293,(R u63 Z2399 63),Z3598,Z1293⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z1771 36),Z2769,Z3879⟩,⟨(R u78 Z698 78),(R u36 Z2028 36),(R u121 Z2933 121),(R Z4121 u60 60)⟩,⟨(R u21 Z1078 21),(R Z2271 u100 100),Z3307,(R u21 Z1078 21)⟩,⟨(R u92 (R u91 Z1424 91) 92),Z2485,Z3668,(R u92 (R u91 Z1424 91) 92)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2802,Z3934⟩,⟨Z795,(R u57 Z2076 57),(R u121 Z2979 121),Z4154⟩,⟨(R u21 Z1140 21),Z2340,Z3337,(R u21 Z1140 21)⟩,⟨Z1518,Z2580,Z3735,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 Z1643 92),Z2645,Z3787⟩,⟨(R u78 Z492 78),(R u101 Z1937 101),Z2863,(R Z4035 u32 32)⟩,⟨Z903,Z2166,(R u121 Z3138 121),Z903⟩,⟨Z1223,(R u78 Z2375 78),Z3517,Z1223⟩⟩,⟨⟨(R u65 Z127 65),(R u36 Z1725 36),(R u37 (R u21 Z2719 21) 37),Z3833⟩,⟨(R u91 Z558 91),(R u101 Z1995 101),Z2910,(R Z4077 u32 32)⟩,⟨(R Z1010 u28 28),Z2219,Z3210,(R Z1010 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2413,Z3635,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R Z191 u100 100),(R u36 Z1775 36),Z2777,Z3883⟩,⟨(R u78 Z714 78),Z2045,(R u121 Z2938 121),Z4133⟩,⟨(R u85 Z1104 85),(R u37 Z2287 37),(R Z3314 u127 127),(R u85 Z1104 85)⟩,⟨(R u92 (R u91 Z1429 91) 92),(R u57 Z2490 57),Z3708,(R u92 (R u91 Z1429 91) 92)⟩⟩,⟨⟨Z403,(R u101 Z1891 101),(R u63 Z2811 63),Z3982⟩,⟨(R u78 Z818 78),(R u121 Z2100 121),(R u121 Z3028 121),(R Z4162 u60 60)⟩,⟨(R u85 Z1156 85),(R Z2351 u14 14),Z3432,(R u85 Z1156 85)⟩,⟨Z1530,Z2590,Z3758,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1656,Z2677,Z3817⟩,⟨(R u78 Z504 78),Z1957,(R Z2882 u52 52),(R Z4047 u60 60)⟩,⟨Z932,Z2170,Z3168,Z932⟩,⟨Z1230,(R u63 Z2388 63),Z3539,Z1230⟩⟩,⟨⟨Z149,Z1737,(R u101 (R u85 Z2745 85) 101),Z3866⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1999 101),(R u57 Z2925 57),Z4095⟩,⟨(R u92 Z1017 92),Z2250,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u92 Z1017 92)⟩,⟨Z1339,(R (R Z2456 u44 44) u64 64),Z3653,Z1339⟩⟩,⟨⟨(R u78 Z284 78),(R Z1813 u100 100),Z2792,Z3895⟩,⟨(R u78 Z722 78),Z2053,(R u121 Z2942 121),(R Z4138 u60 60)⟩,⟨(R u85 Z1109 85),(R u101 Z2316 101),Z3319,(R u85 Z1109 85)⟩,⟨(R u21 Z1449 21),Z2541,Z3715,(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z421 1),(R u101 (R Z1904 u69 69) 101),(R u63 Z2815 63),Z4000⟩,⟨(R u21 (R u1 Z842 1) 21),Z2112,(R u92 Z3088 92),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1171 85),(R u78 Z2359 78),Z3437,(R u85 Z1171 85)⟩,⟨(R u78 Z1540 78),Z2594,Z3762,(R u78 Z1540 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1548,Z2630,Z3775⟩,⟨Z455,(R u37 Z1911 37),Z2839,(R Z4019 u32 32)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2143 u44 44) u58 58),Z3105,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1195,Z2367,Z3506,Z1195⟩⟩,⟨⟨(R u1 Z92 1),(R u101 (R u65 Z1692 65) 101),Z2691,Z3826⟩,⟨Z516,(R u37 Z1971 37),Z2889,(R Z4070 u32 32)⟩,⟨(R Z962 u27 27),(R (R Z2195 u44 44) u59 59),Z3186,(R Z962 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u63 Z2394 63),Z3568,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1761 u100 100),Z2766,Z3876⟩,⟨(R u78 Z651 78),(R u36 Z2018 36),(R u121 Z2930 121),Z4117⟩,⟨(R u85 Z1069 85),Z2262,Z3304,(R u85 Z1069 85)⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2482,Z3661,(R u92 (R u91 Z1375 91) 92)⟩⟩,⟨⟨(R u15 Z305 15),(R (R u36 Z1840 36) u44 44),Z2797,Z3929⟩,⟨Z777,(R u57 Z2067 57),(R u121 Z2975 121),Z4150⟩,⟨(R u21 Z1130 21),Z2330,Z3328,(R u21 Z1130 21)⟩,⟨Z1496,Z2570,Z3722,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1580 91),Z2642,Z3783⟩,⟨Z473,(R u101 Z1934 101),(R Z2858 u127 127),Z4028⟩,⟨Z897,Z2158,(R u63 (R u57 Z3117 57) 63),Z897⟩,⟨Z1216,(R u78 Z2371 78),Z3512,Z1216⟩⟩,⟨⟨(R u65 Z115 65),Z1712,(R Z2699 u100 100),Z3830⟩,⟨(R u15 Z525 15),(R u101 Z1985 101),Z2907,(R Z4074 u32 32)⟩,⟨(R u91 Z982 91),Z2205,Z3207,(R u91 Z982 91)⟩,⟨Z1305,(R u63 (R u15 Z2401 15) 63),Z3613,Z1305⟩⟩,⟨⟨(R u36 Z161 36),(R u36 Z1772 36),Z2770,Z3880⟩,⟨(R u78 Z700 78),(R u36 Z2029 36),(R u121 Z2934 121),Z4122⟩,⟨(R u21 Z1080 21),(R Z2274 u100 100),Z3308,(R u21 Z1080 21)⟩,⟨(R u92 (R u91 Z1425 91) 92),Z2486,Z3670,(R u92 (R u91 Z1425 91) 92)⟩⟩,⟨⟨Z353,(R u37 Z1873 37),Z2803,Z3936⟩,⟨(R u78 Z815 78),(R u57 Z2080 57),(R u121 Z2980 121),Z4155⟩,⟨(R u21 Z1142 21),Z2341,Z3339,(R u21 Z1142 21)⟩,⟨(R (R Z1521 u14 14) u32 32),Z2586,Z3742,(R (R Z1521 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u92 Z1644 92),Z2646,Z3789⟩,⟨(R u78 Z498 78),(R u101 Z1938 101),Z2875,Z4041⟩,⟨Z928,Z2167,(R u121 Z3150 121),Z928⟩,⟨Z1225,Z2382,Z3521,Z1225⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z1726 36),(R u37 (R u21 Z2720 21) 37),Z3835⟩,⟨Z565,(R u101 Z1996 101),Z2911,Z4081⟩,⟨(R (R Z1013 u28 28) u52 52),Z2220,(R (R u63 (R Z3232 u59 59) 63) u64 64),(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2432 u79 79) u127 127),Z3639,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R Z192 u100 100),Z1791,Z2778,Z3884⟩,⟨(R u78 Z719 78),Z2046,(R u121 Z2939 121),Z4134⟩,⟨(R u85 Z1106 85),Z2299,(R Z3315 u127 127),(R u85 Z1106 85)⟩,⟨(R u92 (R u91 Z1430 91) 92),Z2511,Z3710,(R u92 (R u91 Z1430 91) 92)⟩⟩,⟨⟨Z404,(R u101 Z1895 101),Z2812,(R Z3987 u32 32)⟩,⟨(R u78 Z819 78),(R u121 Z2102 121),(R u121 Z3039 121),Z4163⟩,⟨(R u85 Z1159 85),(R Z2354 u14 14),Z3433,(R u85 Z1159 85)⟩,⟨(R u78 Z1536 78),Z2591,Z3759,(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u37 (R u1 Z1666 1) 37),Z2678,Z3818⟩,⟨Z505,Z1958,(R (R Z2884 u52 52) u64 64),(R Z4065 u32 32)⟩,⟨Z936,Z2181,Z3178,Z936⟩,⟨Z1235,(R u15 Z2389 15),Z3545,Z1235⟩⟩,⟨⟨(R u36 Z150 36),Z1755,(R u101 (R u85 Z2746 85) 101),Z3868⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z2000 101),(R u57 Z2926 57),(R Z4097 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2252,(R u63 (R Z3237 u59 59) 63),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 (R u91 Z1369 91) 92),(R Z2457 u44 44),Z3654,(R u92 (R u91 Z1369 91) 92)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1814 u100 100),Z2793,(R Z3903 u32 32)⟩,⟨(R u78 Z723 78),Z2057,(R u121 Z2943 121),Z4139⟩,⟨(R u85 Z1111 85),(R u101 Z2317 101),Z3321,(R u85 Z1111 85)⟩,⟨(R u85 Z1481 85),(R (R Z2562 u52 52) u58 58),Z3716,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z434 65),Z1905,(R u63 Z2823 63),Z4004⟩,⟨(R u21 (R u1 Z849 1) 21),Z2117,(R u92 Z3091 92),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1180,Z2361,Z3439,Z1180⟩,⟨Z1541,(R (R Z2615 u52 52) u59 59),Z3763,Z1541⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
