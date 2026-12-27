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
private def s2695527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335363) (lf 57349) (lf 57349)) (lf 11879702695) (lf 122609976631495) (lf 2040055)) (node (node (lf 13758472325) (lf 123159530176596) (lf 13758472325) (lf 13758472325)) (lf 16711491737) (lf 16980353237) (lf 3449251)) (node (lf 13745439023113) (lf 6912794631) (lf 61029808136231) (lf 3211591)) (node (lf 125905424130181) (lf 14966972615) (lf 7584210991) (lf 3342703))) (node (node (node (lf 2483200005) (lf 2031651) (lf 2483200005) (lf 2483200005)) (lf 7583703081) (lf 136903762026649) (lf 8389615675)) (node (node (lf 5570224147) (lf 125359358771296) (lf 5570224147) (lf 5570224147)) (lf 8389107765) (lf 778319) (lf 3490073)) (node (lf 14698373275) (lf 180325276221448) (lf 136904835916005) (lf 3178833)) (node (lf 15503515783) (lf 62128917192721) (lf 1657386792661942320) (lf 3416479))) (node (node (node (lf 4764917767) (lf 138549740404776) (lf 4764917767) (lf 4764917767)) (lf 1482931) (lf 14967070875) (lf 141304224653533)) (node (node (lf 10268876947) (lf 16644882534) (lf 10268876947) (lf 10268876947)) (lf 21475229728) (lf 123710025179297) (lf 3424553)) (node (lf 1318945) (lf 5436448837) (lf 1941739) (lf 3244381)) (node (lf 1433773) (lf 5839151123) (lf 1007699) (lf 9664225296))) (node (node (node (lf 22541666230281) (lf 14362894422) (lf 22541666230281) (lf 22541666230281)) (lf 12685058197) (lf 12839492372788973043788) (lf 141303956250849)) (node (lf 1677910023) (lf 6778560517) (lf 59930162274341) (lf 3473717)) (node (lf 1351843) (lf 8707854109071898083468) (lf 132507057823949) (lf 3457381)) (node (lf 11879686309) (lf 121510599237829) (lf 2056371) (lf 10201096216)))) (node (node (node (node (lf 1335429) (lf 14362001443) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 9076798002144061571222) (lf 17249018103)) (node (node (lf 113261375774854) (lf 15772319828) (lf 113261375774854) (lf 113261375774854)) (lf 11585104750433446281242) (lf 6510338139) (lf 3383707)) (node (lf 1261021641035644936) (lf 118211393151111) (lf 1612349146650951718) (lf 3408201)) (node (lf 8412526040113757855906) (lf 16040714383) (lf 110620845065368920025317422) (lf 3457393))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 97318524493969) (lf 1117015867454570648) (lf 16980598971)) (node (node (lf 14161240211) (lf 131956428636256) (lf 14161240211) (lf 14161240211)) (lf 12685107381) (lf 122610177982670) (lf 3326235)) (node (lf 12684894357) (lf 745551) (lf 136904835915945) (lf 3424597)) (node (lf 10920688686960707141640) (lf 132505178595473) (lf 132507192107217) (lf 3539325))) (node (node (node (lf 13355786375) (lf 117659824472116) (lf 13355786375) (lf 13355786375)) (lf 1482805) (lf 1810525) (lf 9445872513900345000124)) (node (node (lf 10268876933) (lf 2031723) (lf 10268876933) (lf 10268876933)) (lf 581699) (lf 9445746397716005191888) (lf 3162411)) (node (lf 794657) (lf 7315497029) (lf 1941613) (lf 3318163)) (node (lf 1433763) (lf 14698602707) (lf 679987) (lf 123154966773776))) (node (node (node (lf 84122371432583) (lf 15302418532) (lf 84122371432583) (lf 84122371432583)) (lf 1466519) (lf 15101305051) (lf 3162371)) (node (lf 5838659591) (lf 125908377247941) (lf 1603340847750348836) (lf 3178813)) (node (lf 1351717) (lf 7449747535) (lf 132507057627309) (lf 3408231)) (node (lf 11611185293) (lf 9002984002601856041108) (lf 16980582645) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 15301640227) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 123709622509781) (lf 16712114393)) (node (node (lf 7674566190327676371080) (lf 123159664394326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824091) (lf 6510338135) (lf 3490065)) (node (lf 10805780629) (lf 1035941177349128326) (lf 131407143297191) (lf 3539273)) (node (lf 56627600613383) (lf 5436465169) (lf 131407143362735) (lf 3359091))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 132503030833321) (lf 6241869851) (lf 68726792364093)) (node (node (lf 46730922074131) (lf 15301697636) (lf 46730922074131) (lf 46730922074131)) (lf 139100905971885) (lf 1585320401457348688) (lf 3227941)) (node (lf 990895282853200020) (lf 1679555) (lf 136905372803241) (lf 3359063)) (node (lf 1333091880732491784) (lf 132506252353681) (lf 141303419314353) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 12080472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661720085) (lf 53332555767885) (lf 210014909087838)) (node (node (lf 12147925125) (lf 16644964464) (lf 12147925125) (lf 12147925125)) (lf 1630403) (lf 9445746397715736690848) (lf 3309867)) (node (lf 10805780625) (lf 14832771277) (lf 68727060930637) (lf 3473761)) (node (lf 1053944579064430754) (lf 1744981) (lf 2007267) (lf 15771762704))) (node (node (node (lf 92919001391241) (lf 1597547) (lf 92919001391241) (lf 92919001391241)) (lf 1107989973884518550) (lf 123709890928845) (lf 3252619)) (node (lf 10268893319) (lf 954875284410613892) (lf 130307497435301) (lf 3440961)) (node (lf 55528894308389) (lf 5302181903) (lf 8855504637150434525356) (lf 3539303)) (node (lf 8707709976289488437388) (lf 52232641372183) (lf 16980549861) (lf 15771828248)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 3288703017) (lf 123709622509721) (lf 9445854497302812360920)) (node (node (lf 7674638256168252833928) (lf 15772336214) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094124085) (lf 6376087639) (lf 3375385)) (node (lf 1269787) (lf 5436383241) (lf 9076843046387410583718) (lf 3260747)) (node (lf 127005338443943) (lf 62128917192781) (lf 62129856946257) (lf 3187075))) (node (node (node (lf 1543577607) (lf 11275165736) (lf 1543577607) (lf 1543577607)) (lf 1080961229026328744) (lf 14832853203) (lf 1711436585126035516)) (node (node (lf 46732801155093) (lf 138553766936676) (lf 46732801155093) (lf 46732801155093)) (lf 12819316910) (lf 1585320401323032608) (lf 3309863)) (node (lf 6375530511) (lf 1925327) (lf 893035) (lf 3490135)) (node (lf 8560081976655523119240) (lf 5839167571) (lf 9445818464107209818288) (lf 83572547584016))) (node (node (node (lf 2751537159) (lf 138550545711156) (lf 2751537159) (lf 2751537159)) (lf 11363464594523139899412) (lf 105181121531399715726983244) (lf 210014909087838)) (node (lf 7822230218758660702340) (lf 5704884293) (lf 106993846205060452603936802) (lf 3211569)) (node (lf 303139) (lf 15906480325) (lf 110016382146554406048989228) (lf 3342691)) (node (lf 7315267629) (lf 1531270608053633044) (lf 2023651) (lf 10200834072))) (node (node (node (lf 1207006484530044932) (lf 2031811) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1384601) (lf 15101305037) (lf 3326211)) (node (lf 14429642887) (lf 5839118407) (lf 9003056068993060733092) (lf 3547567)) (node (lf 88253503491431971867082756) (lf 14027448519) (lf 7584211047) (lf 3342701)) (node (lf 7449485359) (lf 1540282755446259734) (lf 16443547829) (lf 11274616867))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702671) (lf 122609976533143) (lf 16577781975)) (node (node (lf 1171471) (lf 125358553464916) (lf 1171471) (lf 1171471)) (lf 136351522816152) (lf 16980353229) (lf 3482023)) (node (lf 18143619751945) (lf 56630687883271) (lf 1612349146651181126) (lf 3293511)) (node (lf 125906229502117) (lf 16040714439) (lf 7449927759) (lf 3375473))) (node (node (node (lf 4630683653) (lf 2031779) (lf 4630683653) (lf 4630683653)) (lf 62125695639569) (lf 136904298930329) (lf 1007707)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 8389107757) (lf 123710025195735) (lf 3522841)) (node (lf 119859250946194) (lf 647245) (lf 128108608659625) (lf 3342673)) (node (lf 8486285992611741450374) (lf 101553901350691461298487312) (lf 1657386792527724592) (lf 3441021))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (lf 12148170899) (lf 14698569883) (lf 141304224653501)) (node (node (lf 12147925139) (lf 138553901154406) (lf 12147925139) (lf 12147925139)) (lf 175925887369248) (lf 123710025113761) (lf 3457321)) (node (lf 270361) (lf 6241787981) (lf 1958123) (lf 3277149)) (node (lf 1417379) (lf 14430150867) (lf 1007667) (lf 13087408144))) (node (node (node (lf 1677860873) (lf 15033172035) (lf 1677860873) (lf 1677860873)) (lf 12148056213) (lf 12839492374438441812044) (lf 141304157634800)) (node (lf 5838675991) (lf 55531042086981) (lf 1603340847750594628) (lf 3506485)) (node (lf 1368227) (lf 1695823) (lf 132507057823917) (lf 3506533)) (node (lf 12685025453) (lf 9003002018649834406084) (lf 1859795) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (lf 12819226767) (lf 9076770979996205891734) (lf 16712130777)) (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (lf 12685107355) (lf 6510338139) (lf 3293453)) (node (lf 1261025489527685128) (lf 127007486173319) (lf 131407277777095) (lf 3424585)) (node (lf 8412490009117514285188) (lf 1712209) (lf 132507192058063) (lf 3482023))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 132503030849705) (lf 1117015867454554264) (lf 16846119099)) (node (node (lf 7748434236364146507923) (lf 16644833376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 139100906021045) (lf 1843297) (lf 3359007)) (node (lf 12684894349) (lf 745539) (lf 136905372803301) (lf 3473749)) (node (lf 1333091880732508196) (lf 132506252353741) (lf 132507057856721) (lf 3359103))) (node (node (node (lf 11208417415) (lf 123157382692916) (lf 11208417415) (lf 11208417415)) (lf 33538661834789) (lf 53332555817045) (lf 9445872513899808129212)) (node (node (lf 12147957909) (lf 2031851) (lf 12147957909) (lf 12147957909)) (lf 680003) (lf 8302034753247350751392) (lf 3195179)) (node (lf 2214797329) (lf 7315628109) (lf 68727060930661) (lf 3375457)) (node (lf 1532079) (lf 14430134419) (lf 1666398938913718322) (lf 125353990062096))) (node (node (node (lf 92918464454791) (lf 15435874371) (lf 92918464454791) (lf 92918464454791)) (lf 1564839) (lf 139103053766869) (lf 3187075)) (node (lf 10256777027746147745798) (lf 117111747289221) (lf 130307766132933) (lf 3350935)) (node (lf 29140078370853) (lf 5436465167) (lf 139104127590605) (lf 3424615)) (node (lf 15906218149) (lf 9003002017000365523092) (lf 16712114405) (lf 125354526933016)))) (node (node (node (node (lf 1335443) (lf 15302156388) (lf 1335443) (lf 1335443)) (lf 3288719401) (lf 136903762043093) (lf 17249018089)) (node (node (lf 7674638247921714299016) (lf 125358687682646) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16845856923) (lf 6510338127) (lf 3178773)) (node (lf 10268876937) (lf 5436399685) (lf 9076870068535266394310) (lf 3162443)) (node (lf 10846892702916925472774) (lf 62128917192783) (lf 1080995317913600174) (lf 3391859))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 132503030833297) (lf 6376087635) (lf 1711436586065690716)) (node (node (lf 46732801122323) (lf 15772450916) (lf 46732801122323) (lf 46732801122323)) (lf 16980091061) (lf 12986944728738600452128) (lf 3309861)) (node (lf 990895282853200012) (lf 1794253) (lf 1080992019110461608) (lf 3408215)) (node (lf 11342766245) (lf 1080987069898670284) (lf 9445818464107210014928) (lf 3473791))) (node (node (node (lf 1122313) (lf 15772057652) (lf 1122313) (lf 1122313)) (lf 1387141674136125476) (lf 68725987057749) (lf 25636585582)) (node (node (lf 14295408773) (lf 138554572243056) (lf 14295408773) (lf 14295408773)) (lf 1728707) (lf 9445746396616225063072) (lf 3326251)) (node (lf 15100813465) (lf 15906513101) (lf 68727060930605) (lf 3490145)) (node (lf 1417261) (lf 51132995510293) (lf 2007251) (lf 131951059927056))) (node (node (node (lf 756683911430455428) (lf 16107044931) (lf 756683911430455428) (lf 756683911430455428)) (lf 1482921) (lf 139103322218709) (lf 3260675)) (node (lf 118207768879239) (lf 1026932878448541828) (lf 9003074085041039229124) (lf 3473729)) (node (lf 55528088969221) (lf 7449862223) (lf 9298240007368015970476) (lf 3178861)) (node (lf 1433647) (lf 1540282755446358086) (lf 16980549845) (lf 131951596797976)))) (node (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 62125695672361) (lf 136903762043033) (lf 2056315)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 8389107771) (lf 778331) (lf 3408153)) (node (lf 1270064576834265106) (lf 180325276237892) (lf 9076870068535266164902) (lf 3293515)) (node (lf 15503532199) (lf 7584096337) (lf 1657386792662171728) (lf 3219847))) (node (node (node (lf 4764803079) (lf 15771959336) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 16846135515) (lf 141304224768237)) (node (node (lf 46732801122309) (lf 15435915366) (lf 46732801122309) (lf 46732801122309)) (lf 175925887369248) (lf 141302345490653) (lf 3326247)) (node (lf 1288081172622163990) (lf 1794243) (lf 909419) (lf 3539287)) (node (lf 385069) (lf 6107603027) (lf 9445818464106941382832) (lf 10939924496))) (node (node (node (lf 22541666164741) (lf 14227767363) (lf 22541666164741) (lf 22541666164741)) (lf 1387141674136010772) (lf 12839366271999406669900) (lf 141304224751857)) (node (lf 1237015) (lf 6778626117) (lf 15504023779) (lf 3375413)) (node (lf 319523) (lf 13758931085) (lf 110016824881924623630434348) (lf 3375461)) (node (lf 4094009381) (lf 1531274456545656852) (lf 2023635) (lf 10939990040))) (node (node (node (lf 9731940485) (lf 16912449603) (lf 9731940485) (lf 9731940485)) (lf 2039977) (lf 16980386013) (lf 3350935)) (node (lf 963853893275631750) (lf 6912860231) (lf 9003074083391570215076) (lf 3178821)) (node (lf 88255274378863047984037892) (lf 14966989007) (lf 62129856897103) (lf 3211631)) (node (lf 7449468967) (lf 119311441748167) (lf 16443416757) (lf 11275624488))))) (node (node (node (node (node (lf 1106053) (lf 14227767331) (lf 1106053) (lf 1106053)) (lf 16040468655) (lf 9076798002144061571270) (lf 2023655)) (node (node (lf 9961593105863934074886) (lf 126458065109076) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1531963) (lf 1826911) (lf 3514795)) (node (lf 10330320810210796666888) (lf 98531217821735768159698950) (lf 1612349146651181094) (lf 3342663)) (node (lf 125906229436549) (lf 16040845519) (lf 7449927727) (lf 3408241))) (node (node (node (lf 4630814725) (lf 16912449571) (lf 4630814725) (lf 4630814725)) (lf 7583703057) (lf 1008925627905638552) (lf 1007675)) (node (node (lf 10403094675) (lf 15033262176) (lf 10403094675) (lf 10403094675)) (lf 68723570810925) (lf 123710025162959) (lf 3244315)) (node (lf 10805797013) (lf 630851) (lf 136905372803303) (lf 3375445)) (node (lf 1384489) (lf 132506252353743) (lf 132507192107241) (lf 3473789))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (lf 1532083) (lf 16846119067) (lf 9445872513900345131228)) (node (node (lf 14295408787) (lf 16107044971) (lf 14295408787) (lf 14295408787)) (lf 1597507) (lf 141302345490593) (lf 3506473)) (node (lf 6509830169) (lf 7315529805) (lf 1925347) (lf 3293533)) (node (lf 1532077) (lf 14698586323) (lf 811091) (lf 116557896908816))) (node (node (node (lf 2751602697) (lf 15033983072) (lf 2751602697) (lf 2751602697)) (lf 9002857884217955877012) (lf 123709890978005) (lf 141304157569248)) (node (lf 47830433718279) (lf 55531042021381) (lf 1603340847750594596) (lf 3522869)) (node (lf 1466531) (lf 5436465223) (lf 139104396091597) (lf 3539301)) (node (lf 15906250925) (lf 8117540287063797563540) (lf 1728691) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 9076798002144061472918) (lf 17249018101)) (node (node (lf 82209907429036952849055752) (lf 16644735060) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16845873339) (lf 53332690001999) (lf 3211535)) (node (lf 1261025489527668744) (lf 127008023044231) (lf 128108608413863) (lf 3457353)) (node (lf 1368103) (lf 6510223439) (lf 132507192058031) (lf 3506545))) (node (node (node (lf 11074117765) (lf 13087604776) (lf 11074117765) (lf 11074117765)) (lf 132503030849681) (lf 1794139) (lf 1135045110511911098)) (node (node (lf 1220629) (lf 138553498501216) (lf 1220629) (lf 1220629)) (lf 16980091067) (lf 53332690051153) (lf 3522847)) (node (lf 846764701211852940) (lf 12175328519692063703106) (lf 132506789388457) (lf 3490133)) (node (lf 1333088032240467976) (lf 123709085556881) (lf 132507057856689) (lf 3383707))) (node (node (node (lf 13355901063) (lf 125356405981236) (lf 13355901063) (lf 13355901063)) (lf 33538661834773) (lf 68725987057755) (lf 9335178535360133824700)) (node (node (lf 14295441557) (lf 16912449643) (lf 14295441557) (lf 14295441557)) (lf 811075) (lf 9445746397716005191840) (lf 3244331)) (node (lf 6509830169) (lf 7315496973) (lf 62129722662989) (lf 3408225)) (node (lf 1925295) (lf 14698569875) (lf 2023669) (lf 126453501706256))) (node (node (node (lf 84122371432581) (lf 15436636262) (lf 84122371432581) (lf 84122371432581)) (lf 1564823) (lf 14832853205) (lf 3195139)) (node (lf 10268893331) (lf 125907840311429) (lf 130307766132901) (lf 3375425)) (node (lf 55528357437477) (lf 6375989319) (lf 139104127590573) (lf 3457383)) (node (lf 15906349229) (lf 9003002018649834291348) (lf 16712114389) (lf 126454038577176)))) (node (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 62125695688745) (lf 119311441764505) (lf 17249018073)) (node (node (lf 7674638256168252850316) (lf 126458199326806) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9224227824150620029082) (lf 6510338127) (lf 3277077)) (node (lf 14563877013) (lf 4765294601) (lf 9076870068535266394278) (lf 3195211)) (node (lf 10847144907794593103878) (lf 6510223437) (lf 1076488969238724782) (lf 3252619))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 132503030800529) (lf 104576584825608357357961242) (lf 1711436586065690684)) (node (node (lf 29138736029701) (lf 131956697071716) (lf 29138736029701) (lf 29138736029701)) (lf 16980091053) (lf 1585320401457348640) (lf 3211559)) (node (lf 990895282450497676) (lf 1695939) (lf 1117024664621449384) (lf 3424599)) (node (lf 11879653513) (lf 1080978823360118928) (lf 9445818464107210014896) (lf 3506559))) (node (node (node (lf 22541666164743) (lf 131953475846196) (lf 22541666164743) (lf 22541666164743)) (lf 1387141674136125460) (lf 68725987057741) (lf 25636585566)) (node (node (lf 14295670933) (lf 16913465468) (lf 14295670933) (lf 14295670933)) (lf 1859779) (lf 1859683) (lf 3522863)) (node (lf 15100813457) (lf 14027432077) (lf 68726792429645) (lf 3514795)) (node (lf 3288703013) (lf 1531274456545771588) (lf 2007219) (lf 16644177936))) (node (node (node (lf 756688309476966532) (lf 16107724912) (lf 756688309476966532) (lf 756688309476966532)) (lf 1482905) (lf 15101305045) (lf 3293443)) (node (lf 14429659287) (lf 1026937276495052932) (lf 9003074085041039229092) (lf 3506497)) (node (lf 55528894341157) (lf 7449731087) (lf 9298226494919463764140) (lf 3244397)) (node (lf 3288719399) (lf 1540282755446358038) (lf 16980549813) (lf 16644243480)))) (node (node (node (node (lf 4630585349) (lf 16107044899) (lf 4630585349) (lf 4630585349)) (lf 7583703085) (lf 136904298930389) (lf 1024123)) (node (node (lf 1543675923) (lf 16644751446) (lf 1543675923) (lf 1543675923)) (lf 68723570860085) (lf 6376054863) (lf 3424537)) (node (lf 12550627475) (lf 180324605132808) (lf 9076870067985174806694) (lf 3342667)) (node (lf 15503581351) (lf 6510223377) (lf 1657386792662171696) (lf 3375485))) (node (node (node (lf 1543626759) (lf 131952670539816) (lf 1543626759) (lf 1543626759)) (lf 3959857203) (lf 14967070931) (lf 139105067180253)) (node (node (lf 10182981044251920580612) (lf 15772467302) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 21475328048) (lf 123710025212065) (lf 3375401)) (node (lf 1288081172622163982) (lf 1053962173398220994) (lf 876643) (lf 3359067)) (node (lf 483373) (lf 5704933395) (lf 9445818463007429755056) (lf 92368640737296))) (node (node (node (lf 1677795333) (lf 14228676692) (lf 1677795333) (lf 1677795333)) (lf 12148170917) (lf 12839492374438441861204) (lf 141304224751841)) (node (lf 1677910035) (lf 6778691653) (lf 1876069) (lf 3391797)) (node (lf 417827) (lf 15906611405) (lf 110016824868412175078228012) (lf 3391845)) (node (lf 7315234853) (lf 121510599237843) (lf 2056419) (lf 92369177608216))) (node (node (node (lf 11611021453) (lf 16913031292) (lf 11611021453) (lf 11611021453)) (lf 2039961) (lf 139103053717709) (lf 3375365)) (node (lf 1253401) (lf 6912925767) (lf 9003074085041038983332) (lf 3227973)) (node (lf 88255274414894044026257412) (lf 16040730831) (lf 62129856897071) (lf 3285391)) (node (lf 7449468943) (lf 122610110881991) (lf 16712130791) (lf 12080021539))))) (node (node (node (node (node (lf 1204357) (lf 14228414548) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 8191327264458147414166) (lf 2023639)) (node (node (lf 113809185431687) (lf 14227955796) (lf 113809185431687) (lf 113809185431687)) (lf 4094124059) (lf 53332690034775) (lf 3547567)) (node (lf 1261025489527685140) (lf 127008023109831) (lf 1612345298024710182) (lf 3375433)) (node (lf 6641602578041397330052) (lf 14966972559) (lf 7449731119) (lf 3441009))) (node (node (node (lf 78582687194285503361908741) (lf 16912769148) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 91882494582086001678942224) (lf 1117012018962530456) (lf 16980599003)) (node (node (lf 10403111059) (lf 15772418144) (lf 10403111059) (lf 10403111059)) (lf 11658900734477227950124) (lf 123160269373646) (lf 3277083)) (node (lf 12684894363) (lf 745549) (lf 132506789404841) (lf 3391829)) (node (lf 22542605918217) (lf 123709085573265) (lf 141303419363565) (lf 3506557))) (node (node (node (lf 11208302727) (lf 116560312827956) (lf 11208302727) (lf 11208302727)) (lf 1466515) (lf 9224371956933029675162) (lf 9445872513900345131196)) (node (node (lf 117110136283283) (lf 16108052592) (lf 117110136283283) (lf 117110136283283)) (lf 565315) (lf 123709890961569) (lf 3522857)) (node (lf 270353) (lf 6241755205) (lf 2056427) (lf 3342685)) (node (lf 1925293) (lf 14295916691) (lf 811059) (lf 117657408552976))) (node (node (node (lf 2751668233) (lf 15301640259) (lf 2751668233) (lf 2751668233)) (lf 1466535) (lf 139103322218715) (lf 141303889133792)) (node (lf 5838659603) (lf 97926681115943859833552900) (lf 1603336999258325028) (lf 3391803)) (node (lf 1859747) (lf 6376005711) (lf 139104396091565) (lf 3359079)) (node (lf 12684992677) (lf 9003002018649834406036) (lf 9224480056518695862450) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (lf 16040452239) (lf 9076798001593970114710) (lf 16712114409)) (node (node (lf 6493974569610265067656) (lf 138552693194836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845889723) (lf 6510338135) (lf 3293455)) (node (lf 10805780631) (lf 963883583311200390) (lf 127008828350631) (lf 3490121)) (node (lf 56628003282983) (lf 7583965263) (lf 132507191861423) (lf 3539313))) (node (node (node (lf 13221601413) (lf 116559507521576) (lf 13221601413) (lf 13221601413)) (lf 97318390276241) (lf 6376104027) (lf 2072701)) (node (node (lf 29138736029715) (lf 126459138850916) (lf 29138736029715) (lf 29138736029715)) (lf 12685058221) (lf 53332689952801) (lf 3178789)) (node (lf 990879889287708812) (lf 1695949) (lf 136904835899561) (lf 3539285)) (node (lf 1333091880732508168) (lf 132505178579089) (lf 141303419347121) (lf 3408255))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 29140480991253) (lf 68725718605909) (lf 9445872510601273245884)) (node (node (lf 117108257235077) (lf 16913358972) (lf 117108257235077) (lf 117108257235077)) (lf 1614019) (lf 9445746397716005126304) (lf 3260715)) (node (lf 6509830161) (lf 14027432133) (lf 62129722662957) (lf 3440993)) (node (lf 1532067) (lf 8043744303020015894674) (lf 2056437) (lf 9664552976))) (node (node (node (lf 92918464454789) (lf 1925187) (lf 92918464454789) (lf 92918464454789)) (lf 1368215) (lf 16980353243) (lf 3227907)) (node (lf 118207768879251) (lf 125908377182341) (lf 128108474179749) (lf 3408193)) (node (lf 29139809902597) (lf 7449731143) (lf 139104127393965) (lf 3506535)) (node (lf 15906218125) (lf 1761367) (lf 16712114357) (lf 10201423896)))) (node (node (node (node (lf 873787397950718084) (lf 15436374118) (lf 873787397950718084) (lf 873787397950718084)) (lf 7583703087) (lf 136904298930391) (lf 16712016089)) (node (node (lf 7674638256168252850312) (lf 14362173526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1548349) (lf 794719) (lf 3293463)) (node (lf 7969714099905612644488) (lf 5436399625) (lf 8781695141208057757862) (lf 3244363)) (node (lf 96218610196615) (lf 7583965261) (lf 1974385) (lf 3449251))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 797232803100295312) (lf 14967087323) (lf 1711436586065559612)) (node (node (lf 46730922074117) (lf 16644866148) (lf 46730922074117) (lf 46730922074117)) (lf 1135011022429913260) (lf 1585320401457250336) (lf 3227943)) (node (lf 990895282853150860) (lf 1794255) (lf 1925227) (lf 3473751)) (node (lf 15637815465) (lf 1728595) (lf 8892402629997261095088) (lf 3539327))) (node (node (node (lf 1677795335) (lf 16644472884) (lf 1677795335) (lf 1677795335)) (lf 1387137825643986964) (lf 68725718556749) (lf 25636487262)) (node (lf 117110136283269) (lf 1613893) (lf 6913040483) (lf 3178801)) (node (lf 123705863905425) (lf 14832738501) (lf 68726792429613) (lf 3539297)) (node (lf 4094042157) (lf 1531274456545771540) (lf 2056439) (lf 138548129792016))) (node (node (node (lf 1207006484530069517) (lf 2031683) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 2039989) (lf 139103322218701) (lf 3318163)) (node (lf 14429642899) (lf 1630279) (lf 8707908163813707907236) (lf 3522881)) (node (lf 55528894275589) (lf 100949364644900102929432590) (lf 1957999) (lf 3309933)) (node (lf 3288719375) (lf 1540278906820018198) (lf 16443547861) (lf 138548666662936)))) (node (node (node (node (lf 1409392645) (lf 16107462768) (lf 1409392645) (lf 1409392645)) (lf 3288670225) (lf 123709622493337) (lf 8389615707)) (node (node (lf 1812127763) (lf 138552827412566) (lf 1812127763) (lf 1812127763)) (lf 4094074925) (lf 778327) (lf 3473689)) (node (lf 14698111123) (lf 180325276237832) (lf 132506789404901) (lf 3359055)) (node (lf 127005338427527) (lf 7583965201) (lf 13577312605488510795824) (lf 3391869))) (node (node (node (lf 2617434119) (lf 16644374568) (lf 2617434119) (lf 2617434119)) (lf 3557187603) (lf 16846151899) (lf 139105067180221)) (node (node (lf 10182981059645083369476) (lf 131956831289446) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 21475328032) (lf 141302345490649) (lf 3408169)) (node (lf 1288081172622131214) (lf 1679437) (lf 1007723) (lf 3178845)) (node (lf 10994736881380318609442) (lf 6107619411) (lf 1007715) (lf 98965710602256))) (node (node (node (lf 2751537157) (lf 14362001475) (lf 2751537157) (lf 2751537157)) (lf 12685058213) (lf 12839492374438441861196) (lf 141304224686305)) (node (lf 47830433718291) (lf 5704818693) (lf 59930162520133) (lf 3424565)) (node (lf 811043) (lf 15906480269) (lf 139104396091621) (lf 3424613)) (node (lf 7315365933) (lf 119311307530437) (lf 2056403) (lf 98966247473176))) (node (node (node (lf 13758505101) (lf 117661971955796) (lf 13758505101) (lf 13758505101)) (lf 16711590057) (lf 14832804045) (lf 3416479)) (node (lf 18143619768341) (lf 5839052807) (lf 1892455) (lf 3293509)) (node (lf 125905692598437) (lf 14027448463) (lf 7584211023) (lf 3309935)) (node (lf 11142328842871013425166) (lf 119311441649815) (lf 16712130775) (lf 12080930868))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193246bc2fd07e5 0x236e14b88d98902 0x1a7446ec7970e9d 0x1952470c4b511bf) (w 0xee41fa48e38c3a 0x18cc2e083d491cb 0x23a62e0865491cf 0x1e14475c7a10eb9)) (q (w 0x23be2d184e911db 0x1a64344873107f1 0x1244479c10b11e3 0x193c2e7864a91eb) (w 0x193e24883f88c97 0x1cc247bc0b904a9 0x23ee38388f98f5a 0x1d3447ec7a10f3d))) (q (q (w 0x12d4480c63311ff 0x24162aa84551207 0x241e02a805b0005 0x13de27b85d109f9) (w 0xbca27ec5790ca5 0xf8c1f3855f0066 0xf142f986270c8a 0x4dc14581229213)) (q (w 0x23e434c490b825e 0xfd2487c3f5121b 0x31400b49118b92 0x244e1f183e70066) (w 0xf961f685d307c9 0x19141f6c5df07cd 0xee41eb49158be6 0x10243018310922f)))) (q (q (q (w 0x1eb43d54919880e 0x195448ec79d1237 0x247e30e849f0c6e 0x101e20385db0819) (w 0x166c31988fd0f09 0x193e071864e881b 0x195a490c5bf0cb1 0x2132491c6890f56)) (q (w 0x249642a88590abe 0x249e2f785f511a9 0x140a494c5d70c89 0x248c376492b89ae) (w 0x2484281492d8576 0x24be3d086ee9243 0x24c6417841f1065 0x1eac499c7ad0e95))) (q (q (w 0x172a49bc4b7126b 0x18623c8c6890f22 0x17b430c49398bd2 0x1a243d586549277) (w 0x1b7a49fc6ed127b 0x1e2c39b49418f2e 0x171427349438eda 0x251e3d08726928b)) (q (w 0x157c27949498e9a 0x24ce49987309297 0x248c3a5494d87e6 0x254634486da929f) (w 0x1bd44a9c7550ea5 0x1b724abc4b712ab 0x1b7412b4959925e 0x1874328495b8cfe))))) (q (q (q (q (w 0x257e3cb872892bb 0x1cb434286e304ad 0x258e2e0865092c3 0x1d3425c496587e6) (w 0x19524b3c7270cfe 0x18743294969926e 0x25b637782c292d7 0x1bb24b7c9570585)) (q (w 0x1bb416049718f5a 0x25d63d5868912e7 0x1eb43c149778ca6 0x21624bdc76712f3) (w 0x192a4bec5ef0bd2 0x19dc34b497f8abe 0x17a42f9888c8cef 0x26063d087848d2f))) (q (q (w 0xcb436887490e35 0xdd44b24983837e 0xa5c324437586e2 0x6fc33d86d292cb) (w 0x26161e183e68da7 0x19224c3c5c709cd 0xfca4c4c2b30bea 0x123c25b498b85ee)) (q (w 0x255e4ab82c0931b 0x15e432b41398272 0x12042f983e6931f 0x11b423f833c9323) (w 0x26563d086dc9327 0x21e64118879002d 0x192a4cbc5d30c91 0x266e24189998aca)))) (q (q (q (w 0x1cb44cec7550dc5 0x25864b083d8933f 0x26863b0878b0e55 0x146a4d1c4e707b2) (w 0x25c43d549a58c0a 0x26a64ba8656934f 0xf6a4d5c9590585 0x1d54396496792ce)) (q (w 0x26be2628648935b 0x1d9a4d8c5490c95 0x188c32a49b38f5a 0x26de2e18654936b) (w 0xcf24dcc627088d 0x17241ec49bb88de 0x1b4636881be937b 0x16844bcc9790f55))) (q (q (w 0x194a4e0c657137f 0x11ec4c449c392f2 0x10dc1ab833c938b 0x271e26884d30702) (w 0x47e1e6811f088d 0x95a1e6c5770cad 0x1b744e4c6550b86 0x272e344867f0f56)) (q (w 0x13f24e6c6ed0dde 0x25043d149cf92ea 0x244a4e8c2551283 0x26ac12d49939326) (w 0x18da4d5c1710442 0x187431a49d38c3a 0x13d444149d58a92 0x27661e1899293af)))))) (q (q (q (q (q (w 0x276e13e82770fbd 0x238a4eec27d0fc9 0x1faa4efc6890f56 0x24bc3cf49e189ea) (w 0x1afa4f1c2bf125f 0x6ac4f2c6dd0f42 0x279e0b8822104a6 0x27a636087970de1)) (q (w 0x18ac2f349eb8586 0x27be24783f293db 0x9524f8c6890e62 0x52425a49f38b92) (w 0x19fc3a689f5891e 0x1fdc15086370f3e 0xc1c22484810fce 0x177c30d89931226))) (q (q (w 0x1fc4027816305a2 0x238a4c9c7df0bda 0x27de39a86810f62 0x1f9c24789f987e6) (w 0x99c2f383b70786 0xc3a4fdc7f705ee 0x13c0b182d113b2 0x1c1c16b831a93b3)) (q (w 0x34c1cd868907ca 0xfcc00b87f30e62 0xf1c32d8481091e 0x99c2f389fb076e) (w 0x13c0b182f705a2 0x14342fe86190a1e 0x276418387e71326 0x1f724c9c7f10bda)))) (q (q (q (w 0x1e5c39a49fb8336 0xfcc4fec7b10e6b 0x264c12489da93ff 0x28060a482c09327) (w 0x1cc43d588e907e5 0x28043768a038d12 0x281624785bb0422 0x5a40b8854913c1)) (q (w 0x1b043c481ab0b46 0x1bc437986810d06 0x281e3cb870a93c3 0x282e18f8a098e9e) (w 0x27845004a0d896e 0xe6c508c221141f 0x9ec3ee8a050fe6 0x281630a818d13b6))) (q (q (w 0x19ba509c0650f71 0xc3668a158f2a 0x286627987ea942f 0x13cc27c81eb0ae5) (w 0x28763cb86c09437 0x285438b4a1f8f0e 0x281250ac32d0006 0x1f9c168830f06f2)) (q (w 0x144428789930826 0x17b428682f7009e 0x240648084b09327 0x12e4502c8ff0c6d) (w 0x288e1778a1a9443 0x1c92512c5bf09c9 0xb741ea8a2793e2 0x17ac3fb87eb08a6))))) (q (q (q (q (w 0x2862514c3b90bd2 0x18cc16b82dd0a92 0x1a24392879d07aa 0x123c30e83f30e62) (w 0x1c2250cc4530772 0x1fda515c7270f42 0xbdc3f28a291432 0x9ec50887dc9433)) (q (w 0x196c3f9839b13b6 0x63417b8a291432 0x264c3f2850f0a1a 0x90450787de9423) (w 0x14344fd8221031a 0x196c3f9839b0a1e 0x17f42f486270bce 0x1fc4183833d0792))) (q (q (w 0x143c50887e705a2 0x1fac2b584f2941f 0x13d250cc2d705ba 0x1fc0484a298ad6) (w 0x5040a780530f72 0x1bc436282c1035e 0x1c2c38786810d0a 0x66c3ee82210636)) (q (w 0x63417b8a0f1432 0x264c3f2850f0a1a 0x196c3f9839b0bd2 0x28b624b84b6941f) (w 0x6740e84a2f8282 0x28bc09b82ad056a 0x1c9c3a783d9015a 0x1c24385867f0d02)))) (q (q (q (w 0xd441aa8a190636 0x12ac17b8a0f0766 0x1fc4287850d02c6 0x1f9c18389930fca) (w 0x1fcc1cd85e91422 0xad40e84a0f8cb6 0x120c4dd4a19855a 0x283c10380889377)) (q (w 0x28443f38307009e 0x28460b884e6941f 0x25a2517c9350ca9 0x28c60a48969892e) (w 0x28ce2e087f30736 0x2aa33cc67b0cf1 0x196c51942438486 0x1714271467b941e))) (q (q (w 0x1c9c3ae83d5141f 0x125c4714a338cfe 0x276a51bc7af146b 0x9142f34a398542) (w 0x1e7c33f8a369477 0x114c30e8a390c6e 0x19ec3fb89930fca 0x1ed44a984b08cf7)) (q (w 0x1ce63aa8738946f 0x6aa51ec0a90261 0xee44fc4a3f82e2 0x290630e863293f3) (w 0x742521c6270bcd 0x189c314833d0ade 0x26ec50c864b0c92 0x1fc40b1819d148b))))))) (q (q (q (q (q (q (w 0x29262128618948f 0x19ec28684ab0bfa 0x172a525c99307de 0xf5c1ea824d09be) (w 0x114c30e86370c66 0x17a42f587f70fd6 0x1a243ce87251496 0x1ccc33f87930e62)) (q (w 0xee417b848f07e6 0x137e4ed89930fca 0x1fc41508a450fed 0x29360b884e89497) (w 0xb0a527c39b096d 0x2786110839b13c2 0x18cc528c8ff0971 0xcf431387f708a6))) (q (q (w 0x16d41c583530a92 0x294e30d87f10b76 0x12e42298a470fed 0x18a43fb4a4785a2) (w 0x15240f2863503a2 0x1d4c523838b0b66 0x1bd433f86850f3e 0x294c10882c30dde)) (q (w 0x14440c689e10fe6 0x1f744c987e50fe2 0x276c0ce8a4b0336 0x186c1688163060e) (w 0x18641fd82670bce 0x1f9c28685fd0cf6 0x137e0a4850f09be 0x1b7c129817113f5)))) (q (q (q (w 0xa8431b87a30d02 0x1ca41ea85c90c3a 0xa8431b87a30d02 0x1fac22982dd0c3a) (w 0x1fdc2f787df0bd6 0x264c3f284df0bd2 0x19ee4a684b489bf 0xafa4a6c5eb0c31)) (q (w 0x278612a899392b2 0xcf24fdc39b0971 0x16ec2da83790ad2 0x281425a456985a2) (w 0x291e327889a940b 0x292e2dd81e50b65 0x1862529c9330969 0x18d252ac5ed0826))) (q (q (w 0xa841618a57925e 0x9dc424814d14b3 0x16ec2d982110a92 0xa844f581ae94b7) (w 0x2124033814d0442 0x226c0cd82771062 0xde430e818d14b6 0x144402782d1061e)) (q (w 0x1cc432749eb8a1a 0xe6c4b44a5b8d12 0x23d252ec61d029a 0x297e0a288f581c6) (w 0x29862dd82110585 0x20a447ac06711e9 0x1a243988a4694c7 0xb0c2a486ed0b66))))) (q (q (q (q (w 0x291e150814d14b2 0x16ec532c8f51079 0x298c523821114cf 0x29741878379029a) (w 0xbdc168861d04ee 0x143428889eb009e 0x291e3aa870e93d7 0x29a618f8a5d8d8a)) (q (w 0x29ae110839b035e 0x25a24f5c19b13d5 0x275a4b4c5bb0716 0x1b74129816902e2) (w 0xb0c2a486ef0cfe 0x4d24ebc2a114b2 0x1f40f6810d015a 0x10ec33f81d10d36))) (q (q (w 0xcf43cf862b088a 0x1f142a483530c6a 0x84410f85bb0b6a 0xa840a6888913ae) (w 0x1a8e34386a293af 0x5344b4c61d12d1 0x43412781a894db 0x1bc4340869d0d82)) (q (w 0x275c53682110586 0x9dc2f388470542 0x29ac445819d04ce 0x17f417b82d1029a) (w 0x1444286818d02c6 0x20bc033861d0a1e 0xc1c52a83fb0336 0x14342fe861913d6)))) (q (q (q (w 0x8842a58a5893af 0x123c204887e93d7 0xe2c3a984b7090a 0x152437a85b30d0a) (w 0x25a41088a590586 0xa8413789eb1116 0x18740cd882f029a 0x17ac30888471106)) (q (w 0x275c2e985ef0bda 0x137c288850d0bfa 0x25a6033831e8ea7 0x42a4ebc19b105d) (w 0x19c0d649eb81b6 0x29a653481ac94db 0x15242a585b510a9 0x29c616e83d494df))) (q (q (w 0xf6c539c95f0f45 0x13e42a482d70c66 0x17041eb4a7589ea 0x1a143d1872d0c6e) (w 0x1b7e36f86e30d02 0x29de338866f0005 0x1724340872907ad 0x1b7c31b82550f46)) (q (w 0x29ee2f584f294f3 0x29f61dc8a2707ad 0x1c9c12b85c907ad 0x6340d64a7f8dba) (w 0x2386470810c9503 0x2a0e0338145092e 0x29e2542c38b0b65 0x2a2630e8a878542)))))) (q (q (q (q (q (w 0x2a362298a8b8172 0x20a2547c4df0ea6 0x19c5354a9184ee 0x2a5641a88b51527) (w 0x29ba54bc2771099 0x171410884e304ee 0x1d7436283d5035e 0x1c3c33f86850e4e)) (q (w 0x2a44033831d0e12 0x114c0c68a9705ba 0xccc0e2862c8d0b 0xbc42f38853030e) (w 0x13cc01a826704ee 0x1874319854909ea 0xf443cf862f02c6 0x125c25a470f88a6))) (q (q (w 0x114c537c14d0ebb 0xfec387867f0e9a 0x12ac1e88619084a 0x66c54782f70d0a) (w 0x1444287875309be 0x17ac16885fd0a1a 0x144428682f70d0a 0x2a3c26f87530336)) (q (w 0xd41a782f08d0b 0x27b2387c4f50b6e 0x74419e87538792 0x27b62a085630ac2) (w 0x99c4f6870f09e5 0x2a3e1e88163033a 0x9dc0f08035030d 0x2a3c2d784f509e6)))) (q (q (q (w 0x18bc33281630bfa 0xc722d7c60d0956 0xa844148a8f80ce 0x1a0438487a30c6e) (w 0xf5439387290cfe 0x2a4616e884c8e53 0x12d2543c0b9150d 0x246434084850e9e)) (q (w 0x1ca418e83b70e16 0x20a4548826f00ce 0x53402782f705a2 0x16da394c453150e) (w 0x1ca2543c38b0a92 0x143416885af04ee 0xc1c30e850f0a22 0x66c342861509be))) (q (q (w 0xd261a486328b5f 0x1c3e2f5870f14f5 0x1d3c340870b0635 0x237436047298972) (w 0x1b1a54bc4b911bb 0x6640e846c78d0e 0x2a6e1cd831e9533 0x1a1c3724a9d80ce)) (q (w 0x1b9650b81be8d0f 0x6a250bca090971 0x1f4c10f839d152e 0x29ae0a6806714d6) (w 0x13e254bc0b914fd 0x2a5c1ed816905ae 0x95254bc0b90e4e 0x20a236fc5c30dbe))))) (q (q (q (q (w 0xe6c18d4a9f9516 0x1b3636681be9543 0xcb2551c5bf09c5 0xaa40e84aa58e2e) (w 0x170431b4aa7855e 0x19fc393879f07aa 0xe6c033883c9553 0x1e263c587889557)) (q (w 0x12e42d18aad8ea2 0xe6c16e8728955f 0xb7418d4729906a 0x7443148a3a9563) (w 0x58c2dd8a4b0402 0x26242f082649497 0x2ad6029810c9567 0x2ade36e87a10d35))) (q (q (w 0x192c12f81e7030d 0x29ec01a82f106ae 0xd440498a6a9573 0x29ae32585b50892) (w 0x13a455dc8eb0e11 0x159445a82dd151e 0xa40168a6b0a92 0x29ae54981690316)) (q (w 0x23ba55cc56b1571 0x1ef441e82250742 0xa416e809314d6 0x62c54a82070402) (w 0x18fc1af835303a2 0x58c2a4856f0aca 0x18a42a38169031a 0x81e16889ba8403)))) (q (q (q (w 0xe8612f81e70311 0x2ae410082070c96 0x179c3138547067a 0x58c17b82d104ce) (w 0x8062f481b307a2 0x802103c2670bcd 0x14342fe861907f6 0x137c183850f0a22)) (q (w 0x88451f42018bd2 0x1c2c5588a9491df 0x53425b874f0d02 0x1c4436381ac94d7) (w 0x26f412b4ab9951e 0x1b7633f86dd0e4e 0x246255ec10d0d36 0x13c255826f094e))) (q (q (w 0x179c31382d1060e 0x18542f4850f0bfa 0x1ca255fc20104ce 0x11240a682f71526) (w 0x1ca446389ba8e53 0xd453d83a10c9a 0x2afc2ef83cb002e 0x1434027816305a2)) (q (w 0x6cc2f483070a1e 0x63426f82010cb6 0x1ca647586be8743 0xcf42b582770311) (w 0x18ec0f585e70792 0x6cc13383a10a82 0x143c0b185fd05a2 0x62610085e9060e)))))))) (q (q (q (q (q (q (q (w 0x2ae20d9c02900e9 0x8060338a9505ba 0x1c321d0c0b904ad 0x2ae634f89bb8f16) (w 0x2ae40834abf821a 0x2240494ac19562 0x2b1651583d89587 0x4da563ca09096d)) (q (w 0x125c5354ac980f6 0x2b3637882c09597 0xf2419e8a291595 0x20ec168859705ee) (w 0x18ec27a8a6a9597 0x2b2c48c85e7090a 0x291413782670c2a 0x58c2fe82d1033a))) (q (q (w 0xe6c2cb8307009e 0x20ec286850f0bd2 0x137c17b818d1526 0x28b2522c19b0312) (w 0x18c3de4a2d828a 0x2afc54d4a6b80ce 0x15b427a4abf80ce 0x13e416b83d89597)) (q (w 0x15a40f1864a959f 0x15a62b78a4b06a2 0x80654a81710401 0x28a42b4883d10aa) (w 0x189c314833d03a2 0x9dc13385e70a8e 0x58c17b82d10c2a 0xb4448c85e9031a)))) (q (q (q (w 0x1444286804f0bfa 0x15be0ce83070a1e 0x215419e8a290401 0x196c13b88c7107a) (w 0xb441e483fb0c32 0x80254ac5e905ee 0x21542f3863b09ea 0x196c13b8267107a)) (q (w 0x8062f4818d0c32 0x8041fe83ff0add 0x6342fe82f7152a 0x2914183850f0a1a) (w 0x62626f81890336 0xf52100c9470d35 0x19a400143fd88a2 0x5c455e43ff8cd6))) (q (q (w 0x25f445c80b905ba 0x2a3a2b7c0670bd6 0x27b453d466985ee 0x19a416b82dd1172) (w 0x43434f86830e1a 0x9dc13388590172 0x15bc033816305a2 0x5340cd819d1082)) (q (w 0xc1c287850d0bfa 0x2a4c420456f91a6 0x16bc0c4856f0336 0x62626f818d05ee) (w 0x1a7c2b7c78b0d85 0x19ae17b89ee8b5f 0x1a2434c80e3020d 0xee40a6866b0e62))))) (q (q (q (q (w 0x9dc42c86838172 0x1c3626f8189113e 0x27e2522c3b913dd 0x1a1c1d049f9891e) (w 0xf5c1008106952b 0x2b4617b89f8957b 0x2b4e0ac815d0741 0x212256aca8d09bd)) (q (w 0x1c345688ad504ee 0x5c4449470d8312 0x29fe05c8a9714fe 0x19fc54bc6ef0581) (w 0x66c418822114fe 0x5342f4850f0a1a 0xbdc53e865b1136 0x8844b94a7f8172))) (q (q (w 0x2b463cb869c92e7 0xb040838ad58de2 0x41a56cc0dd15af 0x1d3c340869d0272) (w 0x15fc1c98377096e 0x19c438b832d0926 0x1c7c56c89070cde 0x225c05c89730d12)) (q (w 0x8840a6885f1012 0x1a04566413985ee 0x19c6086866f8d3a 0x66c41882210272) (w 0x114422586831136 0x53432d80b914fe 0x1a244b988288273 0xee44f787310336)))) (q (q (q (w 0x53417b884910aa 0x1c3432d813904ee 0x19ea09cc4df0312 0x4e45244683891e) (w 0xf440c4870d0bd2 0x4e628684ab0bfa 0x19220c4c2d1061d 0x299a1eec3dd1432)) (q (w 0xbdc168830f06f2 0x1444286804f07de 0x293a34ec4df029a 0x2adc12b470d8e96) (w 0x1740864717821a 0x280c3864907816a 0x137c0a682f7091e 0x2b1c54d469d8d3a))) (q (q (w 0x1204325470d8736 0x8e40f181e512e7 0x292c2ef83dc83cb 0xde40b181e507bb) (w 0xb44212830f0672 0x79602783ef0956 0x7924b8c9710e61 0x14340ce86190a1e)) (q (w 0x1a742fe85110bd2 0x12dc52d874a83cb 0x66c0f2469d8736 0xcf42b481d083cb) (w 0x179c44586270c52 0x109418383fb1526 0xbdc1688889105e 0x1444286818d0956)))))) (q (q (q (q (q (w 0xfee0b182670a1e 0xde454983dd1135 0x104c41881891132 0x6740f2819b07f6) (w 0x13c0c6816305ee 0x4e426f850f0a22 0x17a428685fd0c32 0xf760b88a6883cb)) (q (w 0xbdc0cd8a93105d 0x79432d888b031a 0xf9a1fdc4df0272 0x20c22b4c0ad0892) (w 0xbdc501c89b1526 0xf0c48c4a49831a 0xb441378a49060e 0x1a7248cc19b009e))) (q (q (w 0x534532814d05ee 0x63417b84131406 0x7941fd84970cb6 0x297a34ec19b09be) (w 0x292e41e8a4980ce 0x27bc1db84811225 0x12dc3a586890e62 0xb4417b814d0736)) (q (w 0x2762398c2f71496 0xe0420085e70a8e 0xbdc39889191406 0x143c027818d02c6) (w 0x7941fd84970cb6 0x1a74133819b09be 0x13e20f2c5e90bfa 0x17241fb43fb85de)))) (q (q (q (w 0x1a7656a810a8803 0x13d2398c0670215 0x5a444189138bd6 0x1a1425586649233) (w 0x165c09c81e5111e 0x292e05a810c9407 0x12dc31a8211150d 0x1bb43a5879d0586)) (q (w 0xa8430e848f13be 0x1434501888b029a 0x9dc42384df0a22 0x280e0f28139111e) (w 0x220a527c2f71525 0x16dc387838b07ba 0x6b21eec2f705a2 0x99c4f6470f82e2))) (q (q (w 0x1afc306870f1106 0x152431a879f0cfe 0x19c0c681630bfa 0x19fe0ce861d0542) (w 0x1b0438789190351 0x84416186f10d02 0x534150867f07ba 0xb440338a4f1116)) (q (w 0x143c288850d031a 0x1a1413b884709be 0x21fc18381e5111e 0x4e44eb81391406) (w 0xf7602781888273 0x18da33fc07d0129 0x104c4ec46818b86 0x9521eec5ed07ba))))) (q (q (q (q (w 0x12da360c6a1133a 0x42a3cfc3f91266 0xbdc47a49199572 0x267617783e491eb) (w 0x210426f814d11e9 0x23d60f2889f0336 0x233c47a830707b9 0xf7247ac13903ca)) (q (w 0xf0c13385e70a8e 0x17b428785fd060e 0x1eac51a41398272 0x8444ea85b687bb) (w 0x1a24376879d0586 0x534288850d07ba 0x4321eec3790542 0xf7426f450f80ce))) (q (q (w 0x23d425581e50cca 0x1a26247883087bb 0x23d61e382470bcd 0x275622683bf0d05) (w 0x5341ee8a631091 0xc1c13b84df05ee 0x292442043dd8336 0xf74342889f04f6)) (q (w 0x79426f82f7060e 0xb4452a830e83cb 0xb4409c830e87bb 0x12e209cc04f03ca) (w 0x1c1c55841e592aa 0x1d543b184e8861f 0x1a160a4868289bf 0x1af209cc27d0271)))) (q (q (q (w 0x196c2dd49d78f5a 0x27b624083e693b3 0x1022501c99304a5 0xa442f34a358786) (w 0xa2c15b42918526 0xa4e10f82c28517 0x1b0c31a878b0f49 0xa844f388ef0b86)) (q (w 0x23a41ea46c38a96 0x292607e89da93cf 0x85432889790b39 0x108449d4a4f8b02) (w 0x13e41ac84f494b7 0x299652e831c94c7 0xfa2533c2d707c9 0x1eb43ad4a698786))) (q (q (w 0x2a1e0a082be94ff 0x1392549c49f0ca9 0x2b6612b8ac78b8e 0x19c0d785af0219) (w 0x2b7603381ae95b7 0xfe24e1c9c30b39 0x140a56fc2fd093e 0x2b8e1fb8ae18b8a)) (q (w 0x1eaa572c5790ca1 0x26fc3284a7f94fe 0x2b9e3cb87b0937f 0x2ba60e081c50571) (w 0x17f429084db0a31 0x1c00280fa95d7 0x2bb6252840481f7 0x2bbe1e484a30809))))))) (q (q (q (q (q (q (w 0x181c07b83cb0815 0x2bce07b887895e3 0xc7257ac3830b25 0x7a409b4af79576) (w 0x160c2c2898295f3 0x2bf622484c895f7 0x145257fc8fb0639 0x1e5c3c34b0189b6)) (q (w 0x2c163c185a09607 0x140a583c8ed0b39 0x15e42ce4b098af2 0x2c362df85029617) (w 0x138a3afc7970ebd 0x25443d549a19342 0x2546573876a8f57 0x1db24dfc61d137d))) (q (q (w 0x1294268476d8f16 0x11e42694ae7874a 0x11a42664b0f8756 0x275c3b34b118946) (w 0x275e2a586348ecf 0x6342bb82f70a39 0x137e26f872c9627 0x1c2a396c78b0ec1)) (q (w 0xc842d1870b9606 0x19223b0c065073e 0x104451a478b88f6 0x2c0e16b84e6946b) (w 0x142258ac5770a25 0x157c3234b178ece 0x2c6e32388ce9633 0x2c7644585791109)))) (q (q (q (w 0x146258fc2fd1135 0xac27c4b218092 0x2c961cf83209647 0xa593c35309a5) (w 0x19419046798cf2 0x24b62bc892c9653 0x15e42d0870b063d 0x135c2824b2b873e)) (q (w 0x1c9e4c08726965b 0x24b24c0cac50639 0x87c3e9492d893e 0xa342f34b2f8442) (w 0x1bde37c86f69663 0x141a599c39f0b45 0x193259ac2fd09ae 0x27f41fa4b378c36))) (q (q (w 0x187459cc49f1526 0x2cf60f082389677 0x2cfe3dc82230fe5 0x1daa5a0c9510cad) (w 0x11cc1f3476b8f2e 0x2d0e24284cc8f2f 0x144a58ac2f71629 0x1be43564b4589b6)) (q (w 0x137e26f83d48d5b 0x2a4a5a3c4eb0c89 0x25d64ba8b498c3a 0x19145a5c5dd09f5) (w 0x2d3e16e88b8969b 0x58401681e90315 0x18b62a3862c96a3 0xc422cac5430b29))))) (q (q (q (q (w 0xb4c1e7431185a2 0xbc616782f0879f 0xbd2179c2cf05e5 0x58c0d142f5859e) (w 0x164e2a185928347 0x15ca2b8c5410ae1 0x15042ba45738a82 0x62e0b0818a8aeb)) (q (w 0x29520c3c161030d 0x150c57a4a558bfe 0x157629c855c95eb 0x15622adc5390ab5) (w 0x56c0c945598a72 0x6560ad81948327 0xc12173c2c705cd 0x5640bc43058592))) (q (q (w 0x162629d858882f3 0x5ea26cc53d09b1 0x5640be417b82b2 0x28a62f88a2882fb) (w 0xfea565c5f11595 0x38c56f43fb8bee 0x2d362f88b4c95bf 0x24224e3c2cf138d)) (q (w 0x17cc46d49098676 0xdd624e837491b7 0x1d82511c5f71445 0x14ec57d47618446) (w 0x19d633a800295f7 0xa336c66d0005 0x19f401340038ce6 0x19ce36481be804f)))) (q (q (q (w 0x6fa33ec6cb037d 0x1b540ff41bf8d9e 0xa26373828883ff 0xcb2364c7130659) (w 0x1c6419646cb8e2a 0x1b5638d832c8d9f 0xdda196c71d0659 0x1cf421a43778e3e)) (q (w 0x13663ac84d8886b 0x1aaa2e5c7930b95 0x1eb41bb46ab8f5a 0x10d63d6843486ef) (w 0x172a144c7a10511 0x1d5434845cb8f42 0x1a863aa86a08d23 0x19ca0ffc6f903fd))) (q (q (w 0x1e6436446738f32 0x19b63cd866c8d93 0x1b2a33ec79b0cf9 0x1e5435846cb8f36) (w 0x1ade3ca86b68d63 0xa373c7950df9 0x1df40df40038efa 0x1b3e3be86ce837f)) (q (w 0x1a3a345c7490d15 0x1d2437f468f8e92 0x1bf63a487028df3 0x19d237fc7490e89) (w 0x1d2436a46758e92 0x1aa637586a88dab 0x5a35dc6eb0d75 0xb4c00b4335866a)))))) (q (q (q (q (q (w 0xb3e167801685a7 0x5a375c871002d 0xb4400b42c5858a 0xb5616a801685a3) (w 0x5a198c331002d 0x20b400b433b8676 0x1c4e43480168e07 0x5a38ac85d002d)) (q (w 0x21d400b471990fa 0x1c7643080168e37 0x5a38fc86d002d 0x219400b473d8fc6) (w 0x1d2642280168e8b 0xcf200bc7c3002d 0x200c19e4015802a 0x2e005833c8eab))) (q (q (w 0x1d52008c0110679 0x2064375433d9036 0xb1640082c48dd7 0x136216ac16705a9) (w 0x1fec38144d982be 0x1c4e40987128e07 0x1c6238ac8070e29 0x207c38d4719904e)) (q (w 0x1c76405871c8e37 0x1cf238fc8170e3d 0x203c3a2473d8fb6 0x1d263ff87488e8b) (w 0x242200bc7bb002d 0x5c456c47558666 0x5c44c382528eb3 0x8fc11e86e48efb)))) (q (q (q (w 0x96c12a816f0f27 0x2654475877c8f2b 0x4400a88788efb 0xb3a3ccc8cb0016) (w 0x21e23cdc0f101da 0x94a3d0c0f101da 0x1a1c3af87ad958e 0x152c31a87a90f46)) (q (w 0x181428c47bb82e2 0x19223f1c19b0f87 0x177c401c57103da 0x17cc1f383e506b2) (w 0x20b6239881b922a 0x2116112854b1665 0x29da42ec2fd109d 0xfd41fc83c105fe))) (q (q (w 0x21542bc884e90c3 0x200e401864490cb 0x1452434c3a50991 0x287c2d1486d8336) (w 0x1b8439684e490e3 0x5c43dd82530b7e 0xb5c1f548758a96 0x1eec2e1887490fb)) (q (w 0x27ea43ac2970f77 0x36c2054909829a 0x287e14b82c2930f 0x285256ccb51026d) (w 0xc8250ac3bd0776 0x8041ed4b338736 0xc825a9c10d0403 0x1b1c0d84a17942e))))) (q (q (q (q (w 0x251c4de825496ab 0x1b7c53c4b57932a 0x63c0c886e48dbf 0x29e602980988dcb) (w 0xcb24dac4891369 0x102a1ccc3930732 0x122c25a4b598bbe 0x19cc37482a68917)) (q (w 0x1ba611082c2854f 0x2d6e29c853b0b39 0x2d760ad81590355 0xcb25afc6a30f1d) (w 0x1ddc2ae4b618896 0x24d425a4b638daa 0x2d962258489136a 0x2d9e05880dd020d))) (q (q (w 0x122a5b4c44b07a9 0x23a41eb448b8896 0x1d343a589471236 0x5a41324b6b896a) (w 0x2dbe1208b6d815a 0x19225b8c2051679 0x2db40d84b738c52 0x2dd650e8ad1021a)) (q (w 0x118234ac0030d29 0xbca5bbc6c90e7e 0x19c0d84b79806a 0x120406a83e696f7) (w 0x1c2c1904b7d8bea 0x2c2626b8b0896ff 0x2e0603382dd0641 0x2e0e31284970ca9)))) (q (q (q (w 0x42a53cca790219 0x20425c2c05501c2 0x2e1e0ac815f09ca 0x4ea5c4c91b0d31) (w 0x12e25c5c7b70d5a 0x18744eb4b8d88a6 0x2e461208264971f 0x2e4e1ad802f05e5)) (q (w 0x17ec06a813707d6 0x2e5e3108636972b 0x2d4413285e51729 0x152c5204b95826e) (w 0x2bce07c8af29483 0x4325ccc1f90ca5 0xfc0d64b9b815a 0x1b1c35180550216))) (q (q (w 0x1b243b9855a973b 0x2e7e1dd8a708ee7 0x19423b9c5390ee5 0x8c2744ba18b12) (w 0x1c8636487209747 0x4325d2c1d90ab5 0xb1c5474ba78046 0x14f42724ba98592)) (q (w 0x56c0ac81ac9757 0x15541718a32975b 0x2e5e14d8b9685c7 0x2e4205fc695017d) (w 0x104283469582d2 0x7e40fa8b2c975f 0x16c05b810c9763 0xdb41b985029767))))))))) (q (q (q (q (q (q (q (q (w 0x2e9e02d8ba6976b 0x138a5d7c03f175d 0x46c09e4bb789ae 0x2e8e0b98ba29773) (w 0x2eee1a3834b09d1 0x29dc3a180b108c1 0x1de25decaa50d9e 0x2e9629c8ba50da6)) (q (w 0x2efe29f853b0ca1 0x138a5e0c6250ca9 0xd2c2714bc38b8e 0x2ace2fa8ab2978b) (w 0x4f25e3c3c307d5 0x29dc36682bf050e 0xa5c15f4bc9970a 0x2f362a486449797))) (q (q (w 0x124c25b83690ca1 0x2eae29c8baa979f 0xc7a551caa30c69 0x27405f4bd1871a) (w 0x2f5601a82ce97a7 0x2e9c2748631057d 0x2f5e14d82be974f 0x9925dcc1f71771)) (q (w 0x2db40864bd9815a 0x2db63518055173a 0x28605880a107ad 0x2c00a80110e25) (w 0x5cc02d81b0973b 0x43401f8bd297b7 0x2f765ae81af0216 0x6c25efc6a1020d)))) (q (q (q (w 0x2f3a5f0c10d0b5e 0x2dbc0d84be38b7e 0x3541f54b6f821a 0x2b645c84be58786) (w 0x2f560b08bd495b3 0x101a5eecbdb17b9 0x1b1c5b74be7890a 0xbdc5f34b6f8d46)) (q (w 0x2fa6312865297cf 0x239a5f5c6f70581 0x15625f6c341068a 0x16225f7c6d50eee) (w 0x15242de4bf18f02 0x2fd646f810a97e7 0x8643684bf7896a 0x67428a4bf98426))) (q (q (w 0x120444f4bfb8b1a 0x2c008871c97fb 0x2e9a5ffc899002a 0x2db45c880bf02d2) (w 0x1c2447586f70492 0x1a8c085810d013a 0x1d45614ba78e22 0xccc3ea8123001a)) (q (w 0x7040e281e1065e 0x62c179838b073a 0x2d4401a8321026a 0x69407e8b91174e) (w 0x90445b88771042 0x17ec0338be505ae 0x223444e844901aa 0x28241904ac388a6))))) (q (q (q (q (w 0x28745ee4a09896e 0x2e4616186f115a2 0x1c445d3c6f717ad 0x12b424983211306) (w 0x2f5a256c44d08aa 0x28241c68983127e 0x2e4410c861d095a 0x2b0c14b8aa703e6)) (q (w 0x17ec5f282d700ce 0x114c22a844d111a 0x208441182490892 0x22dc43b88cb1192) (w 0x27a40d744ad913a 0x277c3a54aa78582 0x12b62568497096a 0x2b0e3038af30811))) (q (q (w 0x2dba5c8c6f7057d 0x12e250fc6f7143e 0x6442834a0b9416 0x2f7649f82be96df) (w 0x2ba43638a8104e1 0xd418e818b0e22 0x2f9413282d702d2 0x103c17b82b301aa)) (q (w 0x181c49388d5034a 0x2a061e184490482 0x4ec15f8287054d 0x1a6456886ab0de2) (w 0x232441080db0216 0x1a8c5cd8bc695d3 0x12dc504875705ae 0x9941978b789737)))) (q (q (q (w 0xacc06a8be5094e 0xd0c1c68b77085a 0x12ac1e88a811736 0x249c46a88771192) (w 0x86457484490482 0x2a0612480670426 0x2db40868bb31779 0x1edc32a4ae98d46)) (q (w 0xe344c1862515d2 0x112c16e8a090566 0x864540888d08a2 0x21dc46488210426) (w 0x19c45b892711aa 0x2dd45664a818482 0x19c49388d50566 0x212540c2411502))) (q (q (w 0x19b45e4868d06e2 0x285c50582e10082 0x43404e86ad0dee 0x12d43ab86a30216) (w 0x2f044c1409d80ce 0x4d408c843486e3 0x12041328b5111d2 0x10d6311891b0566)) (q (w 0x2232346c3bb07a9 0xe541b88435173e 0x864056809d071a 0x246c086821f0426) (w 0x1d2c3518a1f128e 0x2a0425a87570e9a 0x20840d28241092e 0x235444e88771192)))))) (q (q (q (q (q (w 0x19c45b84ad124e 0x2b4437882be813b 0x12b656a810c886b 0x249e241846f0f31) (w 0xc8250fc6290c99 0xc72540c69f1376 0x15bc0d84acd85c2 0x2d462bb865095d3)) (q (w 0x1464289820903a1 0x19242b385dd0c52 0xcbc2534b6d8c96 0x2760a2809c96eb) (w 0xf9c1f4835705e5 0x2e7e00380c716f3 0x146a4f1c9e313a5 0x2ecc53b451b8b1a))) (q (q (w 0x2725c2cb8516ce 0xb5c18e409d84ee 0x300630e8a049793 0x2c1794c03892e) (w 0xf9c1f48357180b 0x295e52b82be980f 0x302624984890da9 0x302e24984891549)) (q (w 0x2aca5b4c3bb16d1 0x1ca42734c0d8566 0x2eb60ac815f175a 0xc7250bc449142d) (w 0x104c1f34c0f85ee 0xbdc4c34c118786 0x19a64dd8668930f 0x304e32d82b31335)))) (q (q (q (w 0x12d22d7c5af0215 0x237c25b4c1588a6 0x152c5194c17821a 0x31c1684c1988a6) (w 0x307649782c29837 0xb440b28a430679 0xacc1324c1f85aa 0x308e24b89a89843)) (q (w 0x309625a894907ad 0x273a613c9530969 0xf2c16949cf8c3a 0x12d449a86509853) (w 0x30b603f81369857 0x27ea617c6a313d5 0xdf42c94c3192a6 0x30d638283049867))) (q (q (w 0xe3418d836d096d 0x2f6614b8bd8986f 0xb0261cc0d504c9 0xbdc2024bb19762) (w 0x30f61ac82f29877 0x140a5dacbb5096d 0x2ed461fc36906ca 0xb24163831a976b)) (q (w 0x310e24a84b69883 0xc42622c2a10c69 0xb42285c50b0706 0x11c423280a30016) (w 0x311e02683e307d2 0x1341c084030311 0x15e430e840c8807 0x31262f683e8881b))))) (q (q (q (q (w 0x270e2a5861d1385 0x191225ec4bd135d 0x11cc1f249af8cbe 0x31362af86449897) (w 0x1682627c4eb1005 0x2dfc4224c518f12 0xbf45954b7f873e 0x314e02483109657)) (q (w 0x2832023c0471641 0x23e41fa4b2185fa 0xfd262bc74b18ab 0x315c25a4c598b82) (w 0x316e07a840898af 0xc4262ec8f911ad 0x102c62fc4090702 0x140a630c5ff0796))) (q (q (w 0x263a2bdc57b05f6 0x319648d8c63892e 0x2ab425c4c678e96 0xb744b34c698b42) (w 0x319e63384b898d7 0x260a528ca510c71 0x19541b785810c4a 0x23e448d83f30cae)) (q (w 0x158c0c184f498db 0x137e16e84de98df 0x31c628981390a29 0x13d2639c1491319) (w 0x136c53d4c7589b6 0xf0c2054c778a42 0x31ee0d08aea98f3 0x28c43a585c118a9)))) (q (q (q (w 0xe2c2dc4c7d896e 0x28bc25a4c7f8a92 0x148426d8c709903 0x15fc3284c838bfa) (w 0x37c0728678990b 0x321e552832d10c2 0x15fc17c837506ed 0x140a1bac91b11f2)) (q (w 0xb5c1f143779286 0x2cae0318b2a9287 0x2c924c2c4111309 0x26cc5714b2580c6) (w 0x1c1c18f4ae391f2 0x322e239864a9913 0xf62646c0f918f1 0x135c2724c8f941e))) (q (q (w 0x121c1df8c569923 0x23fc31c4c93889a 0x23fe22a855113f6 0x10ce217843307ad) (w 0x32562f584db0bcd 0x1eea5efcbdf0dc5 0xcc1f34c978542 0x326e2f68c9987c6)) (q (w 0x320a64ec201020d 0xb245504c9f8aee 0x5542654ca1858e 0x197c1d884ce9947) (w 0x206040890a994b 0x102a4f8c9f10e0d 0xb1c5084ca78c06 0x7ac0c34ca9859a))))))) (q (q (q (q (q (q (w 0x32b627883ea9957 0x1e5a46cc5f311b1 0x1bdc1614caf8be6 0x271632e89c49963) (w 0x1d92659c3a709a1 0xe042054cb58d0e 0x104c2044cb78812 0x19742534cb98bfe)) (q (w 0x32f60a081369977 0x32fe3c886db04a9 0x33062058381094d 0x1862661c47d1821) (w 0x1afc0d84cc58bfa 0x330e2f48cc2998f 0x33262f4841d0f2d 0x332e1f3835707d1))) (q (q (w 0xb02666c7a913a5 0x25442814ccf843e 0x17f4292861899a3 0x33562908cc499a7) (w 0x102266bc1430581 0x101a66cc405009a 0x104c66c43098612 0x164a66dc5ff0786)) (q (w 0x1464289819f070a 0x105c3308618833f 0x174c0cf8cdd8bfe 0x12c20b840b080e) (w 0x67e2ff830d0a32 0x13e266fc55f09e9 0x12c2054ce185e2 0xb2c05c83d88097)))) (q (q (q (w 0x97c27a4ce3858e 0x176c275861899cb 0xbca673c9151896 0x27ba674c55f0aca) (w 0x27b2675c2cb0592 0x1054676c5f3019a 0x177c4cb4cef8786 0x18a42228122932f)) (q (w 0x31362f88c4c99e3 0x3362679c54911b1 0x192a67ac5d70bbe 0x50c15f4b27964e) (w 0x33e60a984d299ef 0xc2267dc3c707cd 0x7bc2b9430981e6 0x26e625189b899fb))) (q (q (w 0xb4258cc5f11631 0x177c3224cff99b2 0xd3c1a983e31a03 0xe7c2d04d038be6) (w 0x7b42b94d05844a 0x1dbc5238c409a0f 0x281c3784c418a06 0x342e11085a09a13)) (q (w 0x3102686c2a104a5 0x310616682c90af2 0x3042687c9370cad 0x262688c5ed019a) (w 0x25fa689c3af00fe 0x12041f14d158566 0x34660b484f69a2f 0x101268dc58f0b69))))) (q (q (q (q (w 0xccc5ba4d1d8622 0x347e0c681ae96eb 0xfca690c3c90811 0xe2c2674d23893e) (w 0x17c44a54d25890a 0x349e32f897e9297 0x21da694c60704e1 0x11245e64d2b84fa)) (q (w 0x246c5a44d2d89c6 0x11cc2f983e29a5f 0xcc003890a9a63 0x1adc0ca4d33805e) (w 0x7a60f481869a6b 0x1c5269bc2a1057d 0x2224008800b002a 0x10241868c289a73))) (q (q (w 0x4ba614c603080e 0x164a69dc47900fe 0x8ac2da4d3d840a 0x34fe3258a190b1a) (w 0x145428b86030311 0xbf40d3831c9a83 0x10bc19641a7966a 0x181451d4d438696)) (q (w 0x24ee20e893a9477 0x3516229861d1205 0x79c6a3c035030d 0x19142ee84f514f6) (w 0x352632d855f12fe 0x140c28381fb0325 0x353626d87e29a97 0x353e229861d1855)))) (q (q (q (w 0x287e0e88a19143d 0x354605980bb0cf1 0x1cf26a9c4531551 0x1fc40058011002a) (w 0xf1c06382429aab 0x119c1e489b89aaf 0x2e4240888a9373 0x1e4e3c982549ab3)) (q (w 0x356e07a8419080d 0xada6a6c5231a99 0x2d726aec1c10396 0xbf411085070ece) (w 0x14842958815103a 0x34326afc15f02b6 0xc82686c15902ba 0xd3403c4d6194ba))) (q (q (w 0xd3669786da80f3 0x41a6b1c3b91675 0xbf452f4435886a 0xe6c5054a5f80ce) (w 0x18410f86709acb 0x56c17e85069acf 0x3d42054d6982be 0x5640ad8a6c9ad7)) (q (w 0x35b616e84e694db 0x20446b7c15f02b2 0x35ce58183ea9ae3 0x23a26bac2771041) (w 0x6745804d779236 0x139c18a85069603 0x15242724d79835a 0x258e4b183f49af7)))))) (q (q (q (q (q (w 0x2d726bec0610219 0x141c40a4d7f8442 0x360e0c18aca9b03 0x14126c2ca6d0ff1) (w 0xd641784b419682 0x36262428ae49b0f 0x19445728c9f1029 0x187424786509b17)) (q (w 0x146e0cc851a9b1b 0x145e28b83791a81 0x14546a0c3830311 0x35d468687fc9b1f) (w 0x1f8e6c787e29b23 0x29b26c9c9951b21 0x9ec3fc8d930d7e 0x9f44104d959042))) (q (q (w 0x26c26cacd950fb2 0x36665c38d97852e 0x366e1af81ef0ae1 0x20726cec48f0961) (w 0x15bc5364d7f9afe 0x1f645698d9f8dc2 0x208413d87f904fa 0x1f626d0cd750ffa)) (q (w 0x2b4e5698da384fa 0x2d726d2cd750ffa 0x1fe25aec6e10ade 0x180449d4da784f6) (w 0x3684402865d1b53 0x19226d5cd95104a 0x31da6d6c2970902 0x36641294daf87c2)))) (q (q (q (w 0xe6c224881d1a92 0x23ac4a984b7096a 0x361435f86c5132a 0x1f640a6827b091e) (w 0x5640ae860114b6 0x20142f98d750ffa 0x20346ca88251b42 0x177c1f54a5b9b56)) (q (w 0x2b424088d91b33 0x36c616b8549052e 0x139c272825304ae 0x1ff40af815902ba) (w 0x1d5c34385f31aea 0x19aa6d9c74d11d6 0x20446c58d4d0b82 0x20146b488151b66))) (q (q (w 0x123c32d881d1b42 0x20346ca882514b6 0x246c4d988f91b56 0x1d5c3638d850e96) (w 0x196c40e839b096e 0x36544128a5b091e 0x19ae6d5880d029a 0x368a52dc0ad14cd)) (q (w 0x256c35f466b8cd6 0x299e6af866a92b7 0x149418989b31b01 0x29b440e8bad0d7a) (w 0x123c25b839b00ce 0x20446d9815f02b6 0x3684402866b14ce 0x1f640a68d95104a))))) (q (q (q (q (w 0x2b44ad4bad84fa 0x56c40e882d11de 0x1ff4408815902ba 0x1d9c59a495b9aea) (w 0x256c292881514da 0x2eb4406865d083a 0x20940ad8a671022 0x19ac6d088051b2a)) (q (w 0x139a4adc27d0fb2 0x95c1298b871b62 0x1dc43b4868711d6 0x14a44088815166a) (w 0x5640ae815b0a5e 0x17cc6ba87fd02be 0x36544128da1100a 0x256c3fc466b8cd6))) (q (q (w 0x17cc6d6466b8cd6 0x299e1bd84d292b7 0x11825c3c6230b95 0x19ac4104bad8686) (w 0xd942e089ee8cd7 0x18145804d5f979e 0xd2c1a185a29603 0x35bc65a8d909ad3)) (q (w 0x17ac40885ed100a 0x143a6b7c5e9104a 0x1f6405c8d81829a 0x202420b841b101a) (w 0x36166ba87fd0cd6 0x361430c852b1ae1 0x1b84371872d0d42 0x35bc33588090bfe)))) (q (q (q (w 0x1ff4569827b0ff2 0x114c6664ad39aea 0x209440686870542 0x2b4c32d86611b4a) (w 0x1f62569cd750ffa 0x112460880cd14da 0x1a1c35f87a913a6 0x20941508d0d1b26)) (q (w 0x2b4c4028d6f0cb6 0x35d43fe866b1012 0x15bc3968d78999b 0x56c36d86e11366) (w 0x27b20adc15f02b2 0x343412b8825015a 0x1494408881502b6 0x5746668a550a56))) (q (q (w 0x35bc6ba87fd02b2 0x2b4c40284130786 0x56e6d3866b1012 0xe6c0338d6114d9) (w 0xf9c16b8475101a 0x56c40e80ad07d2 0x202420985ed0786 0x5640ae82570cd6)) (q (w 0x369c6cf8d750ffa 0x3644676882482b3 0x2d7433588090786 0x1f6414087f90442) (w 0x19ac404841302b2 0x35fa0acc15b103a 0x369c370856f02b6 0x5646d2880482b7)))))))) (q (q (q (q (q (q (q (w 0xdf42ca415982b6 0xbc20adc5b50b7a 0xeac2de415d806a 0x11dc593415f8aca) (w 0x17cc20887968cd7 0x17dc5c947978786 0x1f661f3813707ca 0x1f820acc1591041)) (q (w 0xb3426c47e19a56 0x13661af8cfc859b 0x32e23fcc5ed1821 0x338c3f047fd8786) (w 0x20262fd8be4900b 0x31c2406cba90fc1 0xd4468148118bfa 0x20562fe8c9486a3))) (q (q (w 0x34ea40ec6071919 0x14e46a1482182aa 0x146e293851a904b 0x2e7a3aac46b0ea9) (w 0x115c17149ed8bf6 0x29b60068c6085c7 0x308a569c53916c5 0x17ac6a44b278292)) (q (w 0x2d8e0a58d6696bb 0x31f21bac49d06e9 0x149c69f4b93891e 0x27b61e389ec973f) (w 0x2fb25aec52b16b9 0xe3c1ba4ba988ae 0x35445b083d486eb 0xe541c68059142a)))) (q (q (q (w 0x56405d831b063a 0x112c228832c96c3 0x2fb626b8a1097cb 0x32b2608c47b1a29) (w 0x19243258ab30bbe 0x308e06a82b30902 0x177c1f580351879 0xacc4c48ab30c96)) (q (w 0x2ace2f9848101aa 0x4da509c0671425 0x95a630c64b1b36 0x1540d64c7182ee) (w 0x8cc2de4c7d8322 0x267c12d4c8d8ace 0x189c2378988992b 0x69e0d384e69973))) (q (q (w 0x1cac4d989bb0e5a 0x135c1dc8a710e4a 0x338e1ac864a999b 0x13d467ec35702b9) (w 0xf646a88be49a07 0xfda686c15914e2 0xbf468ac3c101be 0x13941088c7e9a57)) (q (w 0x26ec39681b1063e 0x32d42734c7f8ade 0x24344724d3b84ae 0xbca6a1c1071a7f) (w 0x3526665803509de 0x29461cd854b14a1 0x135c6b0c2fd0a05 0x2e764598b9c9acf))))) (q (q (q (q (w 0x35be2b382b10c95 0xfda6b8c0df07e9 0x15342714d7585fa 0x306a6bcc5c505b6) (w 0xd241ea4c1b81ae 0xd2647e894708ae 0x156a499c93307f1 0x171427384e303ba)) (q (w 0x299e53384cc9aff 0xf5c1ed82df1429 0x36160ac86310aa2 0x133a6c5c47b0c99) (w 0x16826c8c3ab08f2 0x32126c9c1f503f6 0x10446984c858b82 0x366e47587589b2b))) (q (q (w 0x166c2d081d915a5 0x368649b8ae49b3f 0x19426d1c2a30c6d 0x258a6d2c6230932) (w 0xaf26d3c0e3093e 0x36b63d48dab8dee 0x2a47bc23d11ed 0xfaa6d8c3ad074e)) (q (w 0x42a6d9c5d10bc6 0x12d26dac0e30286 0x24e26dbc4b70686 0x2bea49cc5ff0cb6) (w 0x5643ca4afb82b2 0x1b960ac86e48f2b 0xa1ffc15907fd 0x564336400382b2)))) (q (q (q (w 0x28560ac8a148cdb 0x29da33cc1590cf1 0x56433a4a7782b2 0x1b460ac86d08ceb) (w 0x1b32369c1590da5 0x56433946cd82b2 0x19f60ac867c8ce7 0x21820dfc159037d)) (q (w 0x5641b8486182b2 0x260e0ac898286e3 0xa9a5fcc15917f1 0x5645c242a782b2) (w 0x2ef60ac8bbc970b 0x2f4a05fc159017d 0x5645d24bd382b2 0x31b60ac8c6c974b))) (q (q (w 0x1e4a643c159190d 0x5646a8479382b2 0x35461c6898282b3 0x22726dcc0c50e05) (w 0x1f9a20ac7f5082a 0x105620a84130842 0x36ee43f841b0fc9 0x36f606080c910f1)) (q (w 0x125c4db814913c1 0x370636787429b7f 0xf409e4dc3975a 0x56408d803d8276) (w 0x1aa439f8bad0166 0x36dc1b4832d0d92 0x1aac29d84b5096e 0x2eb637a89530dda)))))) (q (q (q (q (q (w 0x195c0a482bf10ee 0x195431289b511c6 0x1b426e2cdbf092e 0xc042834dc78cea) (w 0x216042813c8a0f 0x36ea6e4c0e907e9 0x11243fc4dbb882a 0x201425a885f10b6)) (q (w 0x23e44a3895319d6 0x1bb437786f5175a 0x36fc0568dc5057e 0x238c4da86550c4a) (w 0x2eb624b86570292 0x136c0cd85230a29 0x371613789a49b7f 0x372e44981711061))) (q (q (w 0x1eda6e6c1590659 0x5245d68b919722 0xb40918134975b 0x16da6e7c0070062) (w 0x2ee26e8c1eb03c2 0x19d453b86d10d4a 0x1b3435b81928d4b 0x374e1cd89c09773)) (q (w 0x30926eac39b0b41 0x1d126ebc4870896 0x229c00a800b0022 0x376e33c832c9bb3) (w 0x3776241846f1aa9 0x377e1c682f90635 0xf2c30380f70811 0x338e1ab8ce29bc3)))) (q (q (q (w 0x2fb26f1c17104ad 0x7b409b4de58e5a 0x58c54c4de783de 0x138a6f4c9a51533) (w 0x1cfc22d4af795ee 0x38c6a1445b8d92 0x2a9239fc1430d93 0x16226f5c48d090e)) (q (w 0xb646ed4ded83f2 0x37c607183f49bdf 0x192a6f9c5c71421 0x63428e4df588f6) (w 0x37e63028dbe9bef 0x15142a1860510d9 0x37ee0b881b090db 0x13f26fec5e90c8d))) (q (q (w 0x380648d8dff8c3a 0x37f24e1c5791385 0x2bea6fec5410a8e 0x380e32988e30936) (w 0x12c2702c0b90211 0x1a8c0844e07892e 0x336c1e18d1c9c13 0x154c4c14e0b8bfe)) (q (w 0x14243b38adc9c1b 0xf0c30385e69c1f 0x96a708c5450a8e 0x27941294e13804a) (w 0x385e17b89a49c2b 0x233a70cc18d15b9 0xcc1784e1b91b2 0x387e2a5859c9c3b))))) (q (q (q (q (w 0x388627a8d4709e5 0x388e2a28541038e 0x229c33083b10b65 0x15142a085431022) (w 0x389e37b8a009c4b 0x8dc11c8e251195 0x232a712c1cd038e 0x71c11c8e250a4a)) (q (w 0x3441684e25839a 0x38ae20b81889c53 0x32626cac3c31b29 0x38b623985f30786) (w 0x21b671281b710d9 0x151c14b82a11c35 0x9ec4654e1b8a82 0xa6414f86d29c4b))) (q (q (w 0x246c47488d69c5f 0x256415e4e3191f2 0x38ce2bc8b2692b3 0x38d611e823f0dc9) (w 0x28741298bdb0356 0x1bbc3788557132a 0xa840b882c314b2 0x233c459814d0c3a)) (q (w 0x198432d8e23114e 0x84443785370c1a 0x8e441d886d117a 0x38de42981cd038e) (w 0x233c4448a8d114d 0x16cc2f485ed0762 0x1fc44298e370c32 0x15042a1827d04ee)))) (q (q (q (w 0x7340e38239046e 0x302a71bce250c02 0x2ebc0578e3994ee 0x43452584b705b6) (w 0x1a844a984e70216 0x1af436288eb1366 0x135c0b881b10d7e 0x388c0a680671166)) (q (w 0x9f413b87f110a6 0x22f4108886f0a6e 0x2a9a71dc83b10da 0x229a71ec14d00ce) (w 0x16cc1c583b11c76 0x15042a186150c22 0x7340e38239046e 0x18462478b20846f))) (q (q (w 0x232c71282371c6d 0x2c8616e8bec846f 0x18ca712c14d0581 0x23ca71bc61f089e) (w 0x321a71dc14301c6 0xefc17082db0b06 0x26cc1f984e71ace 0x1afc35e873711d6)) (q (w 0x19c0b881b118fe 0x9f413b87f110a6 0x84443785370a86 0x22cc26b85b11076) (w 0x71c11c82fd0a56 0x21b445e8237039a 0x8ec12945b1893e 0x22242f68e1b1c22))))))) (q (q (q (q (q (q (w 0x1afc4ca88eb1642 0x22f410881710362 0x226429588b310da 0x9f43f880670b62) (w 0x7340e382391076 0x9dc42945b1846e 0x8dc0db85b110db 0xa5c1508b1a836f)) (q (w 0x45a11bc5410a8e 0x6aa2d8c40b18a6 0x13c0254b1b8dca 0x13e57e83d48097) (w 0x232a57ec2510585 0x150448941b7836e 0x1d9c59649138a8a 0x244c4598c53947e))) (q (q (w 0x68c2bc8005030e 0x214c0e681c7117a 0x22ca0d1c18d1076 0x17a42f588cf0d86) (w 0x144c4538e2b0c32 0x6340d188110342 0x214c30085450672 0x9ec41d822104ee)) (q (w 0x150c0db85b5118e 0xc4c2d041a38a82 0x26cc3c78bed1612 0x1afc35e86c711d6) (w 0x16d446385790442 0x2dec2a08543036e 0x6dc2da88c70442 0x214c0b885410a86)))) (q (q (q (w 0x20ec13e87f104ee 0x68c28a88bd04f6 0x68e30085430a8a 0x68c45985eb1c45) (w 0x19120d1c27704f6 0x26cc6b041c788f6 0x12dc6d0874b0b7e 0x22f424785790736)) (q (w 0x231c2a285431022 0x9f43f8814d0cb6 0x7360d1865d114e 0x97441d89130139) (w 0x1fc432e88a704fe 0x22641e185e704fa 0x18242a28547039a 0x2eb20e6c5e90346))) (q (q (w 0x229c0e688531c36 0x2a520e6c1a30cba 0x12d461587570b86 0xe642a68aae84bb) (w 0x112412e84891812 0x63c32686d10da6 0x5c414b8299053e 0x88445989ab18a6)) (q (w 0x214c41d8e230172 0x734444827704f6 0x15e413e87f1029a 0x229c4638811117a) (w 0x151c2f4865d0cb6 0x15142a085370a86 0x2eb20e6c1a310de 0x19d435c425d8542))))) (q (q (q (q (w 0x974429427f9a96 0xce60e688cf04ee 0x22cc13b827b1c45 0x1eec13d883a8a6f) (w 0x233c13b88530542 0x229c33088c7039a 0x183429b81a30672 0x5a412d41a38346)) (q (w 0xce617e8b08839b 0x1dac46b85c51ac1 0x123c6c687b10e6a 0x125c0a28da08a6f) (w 0x16d61cd8d9c8a8b 0x18743b687b309f9 0x183605c8b568c13 0x343a361c97b1ac1))) (q (q (w 0x1c2c6ea47bb892e 0x153c2a6898290df 0x15042a381c69113 0x12b416141c7914e) (w 0x18cc5398a709133 0x25ee4ff8ae49227 0x3582304c6091611 0x1ec42e289ff8ed6)) (q (w 0xbf42bc8ae512f6 0x29ce0b8825292f7 0x27442982371759 0xe2c307814d0c22) (w 0x150430985430b72 0x14ac3f88067036e 0x14c441d8525117a 0x6c2308c1a3118e)))) (q (q (q (w 0x5c4629c2c313d2 0x52c13b8853046e 0x229c1d887d1043e 0x20ec45980670c22) (w 0x231c298852b0b72 0x184c0db85410a86 0x6de3f881a30c1e 0x5341618c310de9)) (q (w 0x11246fe82970fe2 0x184c2a385410c8a 0x20ec11081a30c1e 0x183c0e381b704f6) (w 0x275a0e3c1a30c26 0x325c43645419b5a 0x233c0d185211166 0x6dc13d883b038e))) (q (q (w 0x37fc4d382bc8a87 0x9dc42982370a8f 0x20ec1108543117a 0x6dc0e388cf04f6) (w 0x9f40d1860f0c26 0x6de16e83d88347 0x19420e3c23d04a5 0x2f4a11bc4930b06)) (q (w 0xb745ab45438046 0xa8467b46118172 0xb74227868c8c27 0xefc24c83f28d1b) (w 0x19d45fc47d185fa 0x5b410c81b08fe3 0x1c8639083a282db 0x20ee06f80b10211)))))) (q (q (q (q (q (w 0x29dc24c849d1549 0xc841a384b890a7 0xa5c67b486d872a 0xb6c5e284b8914f) (w 0x19b436c48b3872a 0x22f6113805d00ae 0xfaa0d1c1a31195 0x2e1436648c788ea)) (q (w 0x233e2bf85a09197 0x19c19049d786ce 0x30c611082bc978b 0x12d425b844d0731) (w 0x37c072867898ff 0x188414e86349b3b 0x384614b864a9bfb 0x2b9270dc04d0311))) (q (q (w 0x53469b4e238c3a 0x1b3c3a1845e9a6f 0x1b3a71fc49d0d9f 0x114425c4e41868e) (w 0xd9c1b6831a9c87 0x391658684fc86db 0xee41a44e478af2 0x2676069899c8693)) (q (w 0x2b94724c5bf0a09 0xb744a24e4b8af2 0x29da726ca71128b 0x3940844e4f8176) (w 0xc0c1fb4e5180aa 0x3032181cd9d0cf2 0x2572606c65f08f6 0x394e24e83f306de)))) (q (q (q (w 0x18d272ac32908bd 0x7d40ca45578aae 0x6c272bc1ad0362 0x10c0d64e5980c2) (w 0x193430d86509cb7 0x304632f8c109cbb 0x65272fc6210c69 0x15e46cf4e618376)) (q (w 0x398e2cd88c49b3f 0x96a732c221035d 0x155a733c29f02ea 0x251c0db45578546) (w 0xb7c17c8dda9cd3 0x34d669a86cc9cd7 0x1462736c67917c9 0x840d84e6f8342))) (q (q (w 0x9d43fb4e718036 0x39d635a8e569ce7 0x39de0b5829f04b5 0xdbc73cc6230659) (w 0x6c273dc6570caa 0x160432b4e7d83b2 0x86c10a86cc9cff 0x115c2278aa4842b)) (q (w 0x3a0623d88a08437 0x2c6e14f82991635 0x39520e3c29d038d 0x7345a64e558646) (w 0x157c693865f052e 0xb6417f8e6a839b 0xfdc01d8e5a9cd7 0x35a43674e5b81d2))))) (q (q (q (q (w 0x7a601681e89ad3 0x275e4eb842f1ad1 0x35a617f80590639 0x13ca741c21f0f71) (w 0x15b40c34e858a3e 0x3a1626d8e849d0f 0x271a0e8c1a303a1 0x68c51149c78346)) (q (w 0x28660d18a189447 0x2a50dc1a31435 0x68c008400b8346 0x560d180148023) (w 0x301a5b6c1a316d9 0x68c6024c078346 0x311e0d18c46980b 0x287a5cfc1a3173d))) (q (q (w 0x68c6d84a1f8346 0x37a60d18de89b63 0x5f20d1c1a31531 0x2c3a44a9983ba) (w 0x3a2e11085a29d13 0x1c7a746c0150e31 0x3a3e00580150022 0x3a2600a80111d11)) (q (w 0x1c0a748c7890b39 0x1912749c00b002a 0x2ebc6a54e9586a6 0x18e61508638975f) (w 0x94a6a5c03b07ed 0x447464e978b86 0xa7c3684e8d8016 0x2e44254e998532)))) (q (q (q (w 0x3a5c31b4e9b8fd2 0x3a762af84f69d2f 0x21521fbc2ff07ed 0x1faa74fc7f30172) (w 0x3a8e4268ea18172 0x3a96115823103a1 0x20a21fbc0e907ed 0x79c3254ea784ea)) (q (w 0x3a4e0088e929d53 0x36dc6ce83650659 0x3fc05b84b70916 0x1d22755c2c9091e) (w 0x152457b4ead8146 0x37be16f8dee9d5f 0x3ac605880b70cf1 0x2e1a759c5810ca5))) (q (q (w 0x2bd46df4b87859a 0x133a6dfc6051a9a 0xaf275ac65f074a 0x16042ce4b999732) (w 0x2ec53b821a9d6f 0x3ae61ec83d50166 0x3aee17e8aff07e5 0xc6a166c2cd0b95)) (q (w 0x19e45c34ebd8686 0x2e1e16f82dd1bde 0x1462166c6790599 0x3afe2948d8f9b1e) (w 0x2cca760caf50a29 0xfca761c01b0046 0x1ce44a988e51d56 0x38c59d4eab8772)))))))))) (q (q (q (q (q (w 0xb740318b7e9d8b 0x3b1e6f783d896ff 0x213a3c5c65d0f15 0x19465728651193e) (w 0x2b9613d827310ad 0x145264fc0630fa9 0x11a43cc4ec98b1a 0xe9c1d687989d97)) (q (w 0x3b3e08e81d09d9b 0x315e248814918ad 0x3b4632f83b109a5 0x3b4e1ba82f91911) (w 0x3b562af852d09e9 0xbc276bc56d03a1 0xccc2544ed986ae 0x3b762428eba9db7))) (q (q (w 0x3b7e27c8d8709e9 0x13226f5ca771bd5 0xcbc19983530952 0x1e3a770c8030c8a) (w 0x15dc28a4ee38dee 0x25242da4ee58ca6 0xbc2774ca711dcf 0x15dc5424a299452)) (q (w 0x2a1617e8d670636 0x361a6b3ce090e75 0x361e27c84f50066 0x35d2704c5511c19) (w 0x2bfe427885d15fe 0x377a4d0c9a107a9 0xf52706c3750e0e 0xda42ce4d2d9a5a)))) (q (q (q (w 0x19bc0854eeb8b46 0x2a06540810a9ddb 0xc7a777c2f11435 0x15244d04ef19376) (w 0x26cc16e84d7150a 0x29c439589bb0e4a 0x11e476549a18772 0x119c23b8e88950b)) (q (w 0xf6412784e69d97 0x93e4a388eb0b96 0x3ada2e5c7af1691 0x15c0844eb7842e) (w 0xee47624ef381ca 0x376e17f8dda9d8b 0x32224ffc9ff0f61 0x32262bc82fd15c6))) (q (q (w 0x3bd622b844f1305 0xbf446b85bf06ed 0x15e4247837792f6 0xbe47358eb89def) (w 0x113c4a3873507e6 0x39c07487af0f62 0x2cec5a4849f123e 0xa8443b83b91d73)) (q (w 0x3bee57288d51df3 0x226277ec3ab05e1 0x22660a58063044a 0xafa77fc3ab09a5) (w 0x9ec77d4f01895a 0x3c0e0a181069df7 0x3c162988529117d 0xdc275fc5fd1d7d))))) (q (q (q (q (w 0x4fc32b836b03fa 0x1cec39c86ad0f6a 0x2e4c62b88e50686 0x5245b2848f0772) (w 0x315e01283d886d7 0x166a783c2790fe9 0xa7c0bd470b8e16 0x422784c25504ae)) (q (w 0x39434d87331a96 0xf6472083d69a97 0x119c23b87989c83 0x2eb414f836a9e17) (w 0x3c360ac8be486d7 0x46c37686ab0279 0x3c4614b81369e1f 0x2e439fc49f0e7d))) (q (q (w 0x1e3a783cae51e0e 0x9ec7834f139962 0x3c5e17f831a9e2b 0x1b442c08217164d) (w 0x3a414f82990cea 0x20147634f19975a 0x1d343a5894706ea 0xee46eb839b096e)) (q (w 0x146c50c8b6c9baf 0x2db61cb86ce8a37 0x1c94383831b07aa 0xdde2bc83769d8f) (w 0x251c4dd8f171a19 0xb741dc87330e6e 0x93c30d8d2c9e2f 0x3c0a127c94711d6)))) (q (q (q (w 0x28643244d2d81c6 0x135c16e824e9e07 0x58476a881e849f 0x2d465a888109dab) (w 0x2582567c169159d 0x6c278dc17105ba 0x152452648dd91ba 0x3c7622483d30c96)) (q (w 0x251c5f2874d0b69 0x27bc17f8d0d02b2 0xee41cd8e0d1e2e 0xe745944f1785ba) (w 0xee477383d69653 0x149429588ae9dcf 0x3ba61dc8ee89e3f 0x23ac4dd876d034d))) (w 0x27bc26b87330e6e 0x20a4425884d1522 0xd3c2fd0772 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(19,124521868339641412000743429),(30,1288081172622163975),(35,9076843046387410083975),(37,9076770979996205637767),(39,6896653158551950739426306333229124),(60,1207024626471903236),(64,66498963782546636447826053),(66,5801437662678226506799820480577542),(78,8412530502476195242009),(80,12544200348019135275027),(95,25389877416323669033009156),(125,117657945956485),(143,1126021967399051411),(156,1121523314164293729),(172,15089819494550180372486),(173,77380144848956866029813934),(174,116561924366501),(175,77380587593332632860598448),(182,1333121018059104264),(188,10773132750418941878276),(189,10773348923201055662084),(190,10773348927599370608644),(195,810742502202318980),(196,117661570228358),(197,1026915284316102788),(201,1324083581899038726),(202,1324114368627269638),(207,75264192600716641195188359),(209,1040433780048076967),(211,564568364401616352491309015092),(217,756695457309204614),(219,1531279404348096532),(223,1806001728584532012),(227,1387177408666705956),(230,6247608628430823146992894694826004),(232,102266259734690),(242,1445708812874547232),(244,98967322140813),(255,15975375790182915948558),(256,1265562078530797588),(259,9224480056518695862439),(266,14610330271413866733609),(269,119688268305299409180672066),(283,1720442134777831503),(289,7748447747163028619411),(295,8458398706496421247146310360514613),(302,8389402677),(319,7261357683376656222098046144528388),(324,15385134029617613914138),(325,1135011022027194523),(328,9076897086833086128283),(329,1441184868859117585),(339,37480611392548597437677612),(354,80273342496835),(358,69288483986830379564173899543330471940),(359,887298196832829572),(360,896305396087570564),(361,950348591616016516),(362,124804368744580),(369,1878069770868924493),(371,11953940565911115702276),(376,116561924366468),(377,125358017388676),(378,125358554259588),(385,8296352310013454361379438493581316),(386,12027736550504854511622),(388,8191327264457945718919),(391,1855538577518755910),(392,126457663250566),(406,15053020595190753755202),(408,923326993851793540),(410,932334193106534532),(412,1612350795918647383),(413,986377388634980484),(414,119860593524899),(420,15385147574503235821645),(422,20737663063),(424,9445872495206566863053),(437,32040113279997874037760022),(438,180326282944580),(440,7748142940296344128765738736795692),(442,227056735150159),(443,508963389050642514),(460,123314603042287727034376258),(464,11363577184513824161817),(486,25637544030),(487,981902380739747986),(494,633900564823228747904940826758),(498,990910679573102740),(502,9261364524272049627284),(507,188022327492615),(509,8560320698775009263749),(510,12544222866021097775172),(511,1751936540138848260),(512,1540278906014556182),(513,14966907031),(515,999917878962077846),(518,4612194984565821636688),(522,119311306506264),(537,1531276106215890964),(538,270233571506176020),(557,262472305979671137239970709570),(581,1585320401255964704),(598,1445673074249859080),(606,76473782561664169179316385),(620,138554573168781),(623,3984951634066867372068),(635,1062977070777794724),(638,210014909112423),(643,1612345298024448007),(645,131407277514886),(647,1261030437799796756),(651,71939646596776409890603142),(653,348491185552484634634799332257669101985954),(667,563010433473847383),(672,4612235519711112560688),(673,25389988159855548839403526),(674,4501514517374382506009),(675,563012082740985904),(683,1711436586065633325),(684,13429734148748914294828),(685,13429788193594314162220),(686,13429788191944442740780),(692,9002984002601855197205),(695,3481897),(696,1080994217999302828),(697,1135039063399170220),(698,1135037413527748780),(701,1612350795918622799),(708,13503521126143398363182),(713,131957436039342),(714,131407076245678),(727,1337586683192983560),(728,40878426359450087458638480498427609236),(730,1585329197751697495),(741,27918311511),(772,563012082741321798),(774,15384967400829514850329),(776,15385039467769401614361),(777,175930249486361),(790,138555311210682),(796,1711436585126035509),(805,1153060608667254972),(807,1540284404713701401),(808,7748497031952146771630088902131764),(820,1914139247603163161),(821,77380587521266241387331744),(822,1769950938648330244),(823,18857984032),(824,216190375977713672),(825,1751958533056086060),(826,1823994134176776196),(827,3318039),(828,1842008532686258180),(829,29319919527919614859722784),(830,1769972931565568044),(831,7674638263316085088398),(832,1711436584052031539),(833,3579082729299630407712),(834,436899747228958790),(835,3547445),(836,963862685744357416),(837,3318029),(838,1531292599561445461),(839,3318031),(840,3514641),(842,1098981675319328805),(843,16980549716),(846,1445673074249875464),(848,3514649),(849,3547417),(850,3189150858733708117910822758813858586238697476),(852,3350811),(853,3383583),(854,3547423),(856,3252517),(859,3252519),(861,3350823),(864,1265544484197122068),(865,1661888742552256599),(867,3547433),(868,3468379745756368805908),(869,14499618272979467206722),(870,1783483730447679532),(871,307041169819187842248950251586),(872,1819512527466643500),(873,1842030525603495980),(874,14942340130748496445506),(878,15384967400829044949012),(879,4612100396326377136148),(882,2150190453584585897409895756611588),(883,3252549),(884,1441214007192395808),(885,80273342496875),(891,3547457),(892,3318085),(894,3318087),(895,3318109),(897,756685010740740136),(901,1481746407194722384),(902,4169401061503957991432),(903,10920927384338228887560),(905,1026900988382969956),(906,954843394345042004),(907,16020111946448387969286152),(908,1134987379439861884),(909,1080944183911415920),(910,963850593599782998),(911,1035908187637710950),(912,2271892347914856037619194541916176),(915,3023189),(916,2924841),(918,3481957),(920,1261030437799796758),(922,3449175),(924,3514711),(926,684627416702812184),(927,47834460266516),(930,1008886589873487968),(932,810728206269186100),(937,74357940935341591244529842),(938,9445872508950864920789),(940,107605761626495690282967060),(942,193520556802080),(943,3449189),(944,508966136084504593),(947,2941225),(949,3449191),(950,3481959),(953,307042983687519092713074475052),(958,15385039458423552778281),(964,3481969),(965,9335178538109449806012),(968,1860053722890649650),(969,51177427936563469212387987540404125700),(970,51177427936563469212387987541813526534),(971,1139534415213011092),(972,136354073264332),(973,887298197302730884),(975,29319919505397767626555414),(976,136349710737540),(981,3137845),(982,107605761626495690752827428),(989,60479649742880),(993,1044962122311188646),(1000,188023401308247),(1004,66498890031626629103747220),(1008,548888),(1009,609136625549358436971187585158),(1016,262463237744567271133242507268),(1020,1121517267924459668),(1022,1121518367436087446),(1025,633901773896676373164203933900),(1026,186922681524277),(1028,990910129817288885),(1030,22012256297),(1032,9187550532977523703905),(1034,9224493560170953719986),(1037,633901773527669423100053332116),(1038,972895731307823239),(1040,1013422626436186257),(1042,15053034108739421585474),(1046,633901773527669425848832401556),(1053,10330568541175852195848),(1058,1657393389933207569),(1065,262472003526792244403747471364),(1070,1035926876180766772),(1072,119998505593084561080893444),(1074,1080990366486618164),(1076,77380144799411771899838671),(1078,12987985061900783452168),(1079,1481746407194632240),(1080,1337631218984419376),(1082,6973432271944817221673),(1084,136349240836228),(1086,9003002017000365129797),(1092,2292182188181463838263381710028846),(1100,508939744919584785),(1107,21476384793),(1113,107607384908447333017559072),(1118,18610530701354691351287750754771795977),(1123,9003024534998502375572),(1125,46525129998359798723265975957856714777),(1127,1657386790648668208),(1131,1540287703718486098),(1132,1139548160517644476),(1133,1139548160517644349),(1134,1589797059492610056),(1135,2892057),(1136,29319919527889374464344072),(1137,25636610142),(1138,1540282755446382614),(1139,114860497212369227316109380),(1140,25636356179),(1141,3416421),(1142,3023205),(1143,10920981453922841731110),(1144,1265563178176659478),(1145,28412966809682178847457288),(1146,9224480056518695886995),(1147,11363577188362718978073),(1148,3383639),(1149,2810185),(1150,3416445),(1151,4612194978516762591264),(1152,37783433354953239219109968),(1153,37783433354953239219109920),(1154,37783433323428041827393568),(1155,1261037034869563397),(1156,1585329197751697433),(1157,8117549265121833009292),(1158,2810137),(1159,1265563178176757782),(1160,1540282755446104086),(1161,37783433354955438108090450),(1162,77380587570808037050065044),(1163,1531274456680013844),(1164,1481701871268839432),(1165,3383679),(1166,3137917),(1167,68725651464252),(1168,14094924821460748582982),(1169,27716862046),(1170,8744567407048492089396),(1171,139104865722574),(1172,9445872512251077689564),(1173,1612349146651205702),(1174,4169428079252760559648),(1175,3121473),(1176,8006643616846426308648),(1177,1589822351347335190),(1178,3137889),(1179,1724931989905735712),(1180,9335174030110970544343),(1181,9445854497302006997205),(1182,27716960350),(1183,21542944862),(1184,3121461),(1185,9003002018649834405957),(1186,1603336998386032676),(1187,3416405),(1188,2892117),(1189,9335137996365948010692),(1190,9445854497302007029976),(1191,23690330206),(1192,3137895),(1193,3514721),(1194,2892097),(1195,436900846270545952),(1196,20737130544),(1197,1153060609606721597),(1198,210015110414430),(1199,3449173),(1200,25692699239112873404039188),(1201,14094852763866106617878),(1202,9445872513900344999997),(1203,29319845709414273399390228),(1204,1477224662940590105),(1205,25636610158),(1206,228702445502496),(1207,3579091732649117876256),(1208,2810177),(1209,1153060608667197628),(1210,68725315600416),(1211,67077591662624),(1212,3137905),(1213,549501283859152983),(1214,136905640345652),(1215,9445872508951536042172),(1216,3136315826187538694152),(1217,262470492037476332793191841836),(1218,9003024538847128756372),(1219,9076770979996204851223),(1220,1153060609606779061),(1221,1540340480276619346),(1222,1585320400987488288),(1223,210014305050718),(1224,1139529467276443796),(1225,20737130528),(1226,3416373),(1227,1153060607593439420),(1228,9445872508950931939516),(1229,1153060609002676412),(1230,1031445275444158597),(1231,2793781),(1232,633898146454499658650490691669),(1233,30528992889958886600376340),(1234,1071984270166769830),(1235,3137857),(1236,60479448154144),(1237,34155880916661280966967316),(1238,3514709),(1239,76473782561672966145056988),(1240,1153060607593250925),(1241,3383655),(1242,25636380763),(1243,25636356147),(1244,1139534415481462938),(1245,3481929),(1246,1531270607113969684),(1247,4612194985664729186352),(1248,508967237341282352),(1249,563012082741321776),(1250,1139548161390158005),(1251,77379554463061318557016224),(1252,14094699632679931117588),(1253,15386444595800473632788),(1254,1445707160989499412),(1255,563012082740887584),(1256,1715904446934171668),(1257,208915598639164),(1258,4612122917624860950560),(1259,7464233777429623036575461338005552),(1260,76473745654672370307825840),(1261,16710533144),(1262,136903425425432),(1263,27716984926),(1264,270245118056071188),(1265,68725651243040),(1266,2531625),(1267,14094843747870624620612),(1268,2629929),(1269,1261090910939324424),(1270,1026939476591943827),(1271,1540284404713799750),(1272,1481737609557983302),(1273,1387154318989631508),(1274,193520556802135),(1275,23019364446),(1276,563003285574426694),(1277,1585329197751697440),(1278,3137879),(1279,1724939137335443543),(1280,21475631152),(1281,270245118056103968),(1282,37783433305411993916112928),(1283,3449161),(1284,3579091732649654616072),(1285,3579082725450534092808),(1286,3579091732649788833800),(1287,1603340847750471748),(1288,13134536697924198768681),(1289,83572547723273),(1290,262468981064678267941168398340),(1291,8153897773728505528328),(1292,139100905914530),(1293,623995533130310267332200071364),(1294,3449129),(1295,76473561164703735578198178),(1296,37783433305410893599178784),(1297,623994323909329235074650570885),(1298,1603349094557589540),(1299,1535780805086429254),(1300,626467786025566783427304521860),(1301,2793801),(1302,193520556703769),(1303,23690428510),(1304,8188076112),(1305,15385071001765033975876),(1306,9076811516241478590614),(1307,1724931989905834064),(1308,136897586765848),(1309,9224471042172615540923),(1310,8117517755318409527443),(1311,10920927384338698674214),(1312,1711436585461653596),(1313,76473634987712128990462130),(1314,1540284404713824326),(1315,3514697),(1316,16711360564),(1317,10330415389651463372805),(1318,13134568224770857803817),(1319,4501514520122959978537),(1320,37783101282034714921107488),(1321,1544788004811014176),(1322,1153058409375523029),(1323,563017030878855200),(1324,4612235516959112167456),(1325,990910679572062229),(1326,2695465),(1327,463924093771915289),(1328,792359005287501339999246712864),(1329,9003056068993060806820),(1330,163282174902280),(1331,9445746396616225054880),(1332,9002984003701568995476),(1333,92368640614409),(1334,9187514495383337353363),(1335,193520556802073),(1336,1531279404817883218),(1337,11363649245956354228265),(1338,40546159957512829663711936759556907028),(1339,1787965337157812228),(1340,5679589725277450111145773069705236),(1341,9187541525778134745284),(1342,3579082729299831734292),(1343,3137893),(1344,2951785314162053398536),(1345,436899744141484052),(1346,136354543149262),(1347,21476155452),(1348,563000536660877332),(1349,563000536660877337),(1350,563003285439946777),(1351,1477219165248233497),(1352,1026919676791791668),(1353,25636585559),(1354,15975263202941212065817),(1355,27917680672),(1356,10773389486384832880644),(1357,1477242806694625288),(1358,12101573072442370629657),(1359,54407860551667615931891737),(1360,1477242806694625348),(1361,114861087508179586625601596),(1362,14610298737421724516418),(1363,216195324652552200),(1364,15385147558010427047996),(1365,8855193813449732988937),(1366,3023201),(1367,34156139337732942207516704),(1368,1477236208819634246),(1369,1153060608130326709),(1370,1261083214357930004),(1371,2531609),(1372,2695449),(1373,2924873),(1374,27808430166941764950343700),(1375,34155733387738089890455572),(1376,250089580561107947760893739028),(1377,9150584978438899777668),(1378,1481731012152557588),(1379,1603340847750209572),(1380,8117414157133011886213),(1381,9335097462319832473764),(1382,1477236207812411397),(1383,6896623450106886374010717850607636),(1384,3449113),(1385,307042076661112988414421516332),(1386,2629913),(1387,216190375977730068),(1388,604183656060397776692957151380),(1389,1771072099553707761684),(1390,1333091880732508185),(1391,188023401275417),(1392,1612349146651058246),(1393,15237506057473788264470),(1394,1384500),(1395,77380144799408473029337248),(1396,1914056232663285768),(1397,1121523316177813670),(1398,74357239914028594649227462),(1399,9076811514592278274246),(1400,118761685827731),(1401,136353871487108),(1402,131957435981998),(1403,3984951637364395507720),(1404,8117414164280978440340),(1405,33551491928950896100589612),(1406,11806154924345126027285),(1407,569506822943260386148250468360),(1408,1071984270167023791),(1409,1603389776018030628),(1410,1855545176266244144),(1411,1607847196761096240),(1412,1612350795918647366),(1413,1657386792527913008),(1414,1612356293946564678),(1415,9445818456959042035872),(1416,9445746396066469306528),(1417,9076838540031285583911),(1418,9076843046387409870919),(1419,1337629569381351462),(1420,9445872513900143747260),(1421,402911936794586906575333554695848488747012),(1422,1080990368634101844),(1423,1080981565830127687),(1424,13134545706773861802025),(1425,73753035317191151377784965),(1426,1477242804748099601),(1427,7382769712),(1428,1477234008655208465),(1429,4169428079251955064849),(1430,1612349146651205670),(1431,131951059410985),(1432,74357940935336641697374386),(1433,1477242806694608904),(1434,1612345298226176038),(1435,9335151509363249086587),(1436,67076048437270),(1437,68725315878934),(1438,1080961229026295973),(1439,8855121781692070961176),(1440,495452590437023782),(1441,9445746396616224669791),(1442,9076870068535266418886),(1443,633901773896676369315980345541),(1444,25636610135),(1445,9261364533069014925476),(1446,77380587570812985120686244),(1447,1135032458745126981),(1448,945861454206631246657212915806),(1449,27808430103891370167140360),(1450,1950085029682249736),(1451,15384967400829514850324),(1452,9261373529272213880982),(1453,202317723689008),(1454,76473745654667421699965096),(1455,3023129),(1456,462838519510479095907933468170666729873429),(1457,22541666254865),(1458,53332421550112),(1459,1261054627055607827),(1460,1531277205727518788),(1461,3579091739247865233428),(1462,2515298597341762042045660530327618),(1463,13208332681418425835527),(1464,1080995314088083621),(1465,9445872510600199241915),(1466,15034212557),(1467,307041169708493863709275947074),(1468,73752887684684622807072900),(1469,1333091880732491801),(1470,1139529467276443829),(1471,4612194980716322430993),(1472,12101519022650443505689),(1473,25636380731),(1474,119996218156275477900427289),(1475,567608602364085761357231023489148872966150),(1476,3137817),(1477,1724930336477102102),(1478,12987070831176964505632),(1479,1711436585461653564),(1480,25703186464),(1481,436896997979717654),(1482,4949472510447700955404735215829140),(1483,208915598639163),(1484,1720550987703746607),(1485,40545916533931333262759113591248592904),(1486,1026940575633997924),(1487,633901773564598946092073427106),(1488,945896811228035281817214500910),(1489,13134568224769045602309),(1490,307042983687456031321362907180),(1491,238052656504864),(1492,14021056788617746849869),(1493,195720251220004),(1494,6510051381),(1495,108209708004949294739423255),(1496,13209309965288424726560),(1497,10330559509787811454981),(1498,108211847827261846859669536),(1499,1603340847884836932),(1500,32038674249289998237229062),(1501,1603336998922854436),(1502,168797668150216573936684183442075429158916),(1503,25636462686),(1504,25636356155),(1505,1603340847750348851),(1506,1477224662806372377),(1507,9003002018100078477460),(1508,180333127974920),(1509,21476384800),(1510,9445872513900345000045),(1511,14094897806459651350560),(1512,1477234009393643528),(1513,25389877416324768745963524),(1514,108312969494662),(1515,175930249535520),(1516,9002826357370356473877),(1517,10920927381589449711621),(1518,67076518019104),(1519,1391629878721429524),(1520,14508622630536774728974344),(1521,14094897793815267631136),(1522,123314344747336099095494722),(1523,972895727079120967),(1524,25636487227),(1525,29058531360),(1526,13134545706772720951337),(1527,2271899778577775274351287710793772),(1528,15053047628335000698926),(1529,9445818460806795624557),(1530,1589788262325731336),(1531,29319919527889374464360456),(1532,1819512527466668073),(1533,9076883579334148505775),(1534,995413179688255574),(1535,981902380337037398),(1536,4612122919274463854624),(1537,563003285909766176),(1538,1026940575633998021),(1539,604183655986736918782690312340),(1540,14942340134597927993410),(1541,14610298741271156064322),(1542,9335137992514435580052),(1543,180333262176264),(1544,1139543212245655733),(1545,1139547611097309365),(1546,12987070831177568526368),(1547,29319919473846178935898120),(1548,126035128889805808591347780),(1549,7859209291242790887558),(1550,209460992016416),(1551,42041825443638678169279933591151755396),(1552,9335151479123860553876),(1553,9445872510600803426485),(1554,29319919527918515347783700),(1555,1932097572764876832),(1556,69823657410009289765077124),(1557,4501501003276764282912),(1558,8117490733720645304465),(1559,1950141653927010312),(1560,175929444237353),(1561,131957436063918),(1562,15053002578593220976646),(1563,12987985061900917964832),(1564,9002970478057132277924),(1565,9076798002144061571143),(1566,130307430326404),(1567,1612345298024800335),(1568,62129319837763),(1569,1585320400517718048),(1570,1711436586065690677),(1571,40546017948455235769150623125876261015),(1572,9187451443338951557268),(1573,9335065929974743072916),(1574,9445872513900143747292),(1575,42540427933790804778730351012907417797),(1576,1914091971422060592),(1577,2213825484169664528392),(1578,1860038328989663254),(1579,12544168821173281521669),(1580,1540298698834763798),(1581,9076798002144061571225),(1582,1860043277261791314),(1583,609136020532996765652402487430),(1584,633901773527669423098173849748),(1585,210014305050721),(1586,227056735281249),(1587,4169428084752466444320),(1588,34156213124709237045723168),(1589,30528956027997586645581844),(1590,68623687457153195983484299110966116396),(1591,73753367372096930460377261),(1592,11363649242107861958661),(1593,193520556761168),(1594,9003074085041173471396),(1595,1121526065091354820),(1596,9076770979996407218326),(1597,1121523316177813639),(1598,10920936384940078211079),(1599,8276094665860639745236720700375072),(1600,549492487162134560),(1601,1121527164602982497),(1602,1720437186371412047),(1603,56826646987983072070380302455355416580),(1604,4169428079254102523912),(1605,9445872506202488479932),(1606,77380587593332631719485585),(1607,107606942218116409841975316),(1608,1603340847884836900),(1609,4612122917624860639254),(1610,1535760461839237140),(1611,563012082606710825),(1612,9003002018649834406021),(1613,9187469459386929922181),(1614,27808430103891370167156756),(1615,136349105725449),(1616,180327491051587),(1617,8302034753247350751377),(1618,76473450434700800018350225),(1619,8523368657784919343254),(1620,1603336997177827369),(1621,1067452079008948356),(1622,604186376475677435718452682900),(1623,9335065929974743187604),(1624,238048294338592),(1625,77379554490087314904318097),(1626,2924853),(1627,9076770979996205965462),(1628,140754468692149),(1629,9482766001496598986958),(1630,990895282047778849),(1631,36875853429412795251048468),(1632,609134207402535274839065378966),(1633,9335174015816044224660),(1634,9445854496202495418584),(1635,1873523836016951304),(1636,9335174021313602404500),(1637,9002984002601856114836),(1638,31133566511758590756814889),(1639,175924612169745),(1640,1724939137335443526),(1641,9445854496203099398360),(1642,9445854496202428293336),(1643,21475229721),(1644,9076798002144061571207),(1645,1121518367436087431),(1646,9187577559523157352663),(1647,76473561187228334476247204),(1648,604184865318429938479590047876),(1649,1153060606586691772),(1650,73753182904656193364926645),(1651,348491185613331859818718580726797480648852),(1652,1139543212782297220),(1653,188022998622275),(1654,1139529467276443801),(1655,139102651064473),(1656,139105066508434),(1657,1139548158973935725),(1658,1130525566757953671),(1659,21475328025),(1660,9445746396616225063065),(1661,9003002018649833898131),(1662,121510263562405),(1663,4990022473165680938140083596443780),(1664,9445872510601273245907),(1665,604186074354943536047626813637),(1666,202317723713553),(1667,1135039063399170237),(1668,2695489),(1669,1657386792661942313),(1670,462801633332184016474644802299873380966406),(1671,495449291633590304),(1672,1121517267924459673),(1673,8892253978219376681096),(1674,1540278906014343187),(1675,9335151498367663227076),(1676,1062977070777794597),(1677,77380144848956864486310063),(1678,609136020754362200886062203014),(1679,1333157302144147464),(1680,9076798003793396162710),(1681,188022327492678),(1682,9445746396612466040913),(1683,9335137994716412084412),(1684,968378385436033174),(1685,1540287703248216083),(1686,153937466564628),(1687,27716984919),(1688,9335065929974743187652),(1689,990911778010693765),(1690,32040297616812779986280454),(1691,1441220606745288729),(1692,981901280825409620),(1693,30528992813381748808515604),(1694,131957436039345),(1695,1265563178176782358),(1696,131406002446470),(1697,28412966877236173258014740),(1698,4612172460519766794272),(1699,887308094182588581),(1700,604185167070210948325298184340),(1701,15348082927575582801927),(1702,127008962560169),(1703,4612181467719021535264),(1704,2150175605558518084890695901233196),(1705,15385147560759206117436),(1706,981897982155882520),(1707,959366236768223379),(1708,76473413523137769741950997),(1709,1013431976379072665),(1710,138551150149807),(1711,945892588104166460805685567520),(1712,1612349146651181143),(1713,68725315903510),(1714,4169401060404446363656),(1715,1544748417559986184),(1716,1477228511097069575),(1717,9076770979996205891737),(1718,1603336999258464292),(1719,9445872508950931742893),(1720,12617996332616565071891),(1721,7221142000137945274116669495328804),(1722,1540287703248683030),(1723,27716730963),(1724,1603343596529541197),(1725,1603411766250586148),(1726,10330361346455935025169),(1727,901327947572999531092253442116),(1728,1261061224729354260),(1729,9335097462319832539309),(1730,462804790492092637801577076495751718273030),(1731,73753035317191154599231637),(1732,1720497661390233703),(1733,9335178535360133865660),(1734,1720443784515035223),(1735,74357498236005668575559814),(1736,9445818456959444689056),(1737,1657386790648406055),(1738,1139534415213011140),(1739,1153060607592603709),(1740,9261364524271848161428),(1741,126041880375618785197236244),(1742,15089828501747556081668),(1743,61147003104702565368812895754579968066),(1744,36876406926330942429200416),(1745,1711436586065559597),(1746,210014103625815),(1747,1720563081526566937),(1748,1153058409375604949),(1749,29058629680),(1750,25568968752),(1751,75264340174670879870623957),(1752,1013429776952729733),(1753,1022438075987951764),(1754,153937466564616),(1755,1585320401457225760),(1756,7859069662060277170216),(1757,1121515609998917656),(1758,136349710721158),(1759,1080990919531282601),(1760,12876304794493026664514),(1761,2515281262251981731508037960171586),(1762,1071984270166769815),(1763,262463237744553761983627837444),(1764,1540282755446358023),(1765,8412679160296561352741),(1766,2150158272886700134584118252052486),(1767,8117549280517546090629),(1768,8892402627796626940069),(1769,508967237542723632),(1770,1657386792662081584),(1771,153825244086834826199631742436361308880902),(1772,1008926177124515936),(1773,2150158273491163044394182490865668),(1774,1139532215585275928),(1775,1477234009930588228),(1776,122060287959187),(1777,11363649242107862130708),(1778,15680196388944639074345),(1779,1067474069577007252),(1780,71939646596761015184359593),(1781,2150175607069896720337864199553028),(1782,13503521126143398363185),(1783,262470492295739758674184388614),(1784,1540282755446358041),(1785,13134536681430517702697),(1786,1153060608667295932),(1787,9076870067985174806567),(1788,130857387729065),(1789,10920927384338698674184),(1790,1711436585125765173),(1791,210015110439015),(1792,227057540669543),(1793,945823973447362953717261746220),(1794,10330559516384411435016),(1795,193520556802128),(1796,2535581007852476998544656895000622),(1797,75264118773202451481403598),(1798,508960090045931588),(1799,33249260383959851418828825),(1800,1153060608667254845),(1801,11363505130768278126597),(1802,1337602078235050020),(1803,1071984270166507591),(1804,1333157302144147481),(1805,117661570228375),(1806,116561924366485),(1807,13577366650333441073200),(1808,604186074354943536044875022504),(1809,1720443784716410974),(1810,175928370397209),(1811,29058932784),(1812,7342619381939397869702),(1813,9187491977934352736390),(1814,9335065929974877429893),(1815,1842030525804879918),(1816,227056064118871),(1817,62129319977008),(1818,2150190453584401461496005454520324),(1819,1711436585126027349),(1820,262472608284849956897687650308),(1821,423386198426460168),(1822,436875554885779481),(1823,2515281263158860604197091989356610),(1824,56494705102122083274512523221138948116),(1825,12986944723789992796192),(1826,14094924823110485860422),(1827,1720571877821046854),(1828,1612356293946564646),(1829,14094924823110016024614),(1830,13135613059886018633764),(1831,119989023840511190087385094),(1832,10330568516986596392967),(1833,14094852772111974023247),(1834,1567320846489067599),(1835,89471357796387604540751878),(1836,10920688686960572833809),(1837,103374078441400680801665031),(1838,945862663575195233759448121438),(1839,1711436585125773371),(1840,1324114368560160774),(1841,13577884562641187070032),(1842,1333127614860410888),(1843,1387164214124453908),(1844,1878056575655624724),(1845,262470492369558261266127536146),(1846,2150175606465360032561454028734468),(1847,9076843046387410583687),(1848,1333091880732368901),(1849,138550612819992),(1850,118485651254114999571906566),(1851,1387137825308483604),(1852,15053097165180512075842),(1853,123324527390597732566097986),(1854,10920963408737201324040),(1855,210014304976943),(1856,1139536064882180192),(1857,684626311486185496),(1858,9003096605238333579460),(1859,76473302878739515617616004),(1860,981897982156111924),(1861,1657386792527724585),(1862,1135026966690889852),(1863,1035947774888738918),(1864,1914091971422289968),(1865,981897982156013608),(1866,77380587633871626241188045),(1867,114859316620739711664037924),(1868,1819512527668027438),(1869,8264952076524132671509),(1870,9335137996365947764900),(1871,8855247886883912065045),(1872,8412399899736201928725),(1873,8412526029114077519893),(1874,1085469776657326242),(1875,92369244815400),(1876,9445872506202152607909),(1877,1062184593820167800035664404501),(1878,6641507992001781465140),(1879,8744211608381459824648),(1880,15089819494548301324294),(1881,210014909112367),(1882,76473450434700800018735264),(1883,202317723697199),(1884,309517049565681176276105658421),(1885,3800452665383399751688),(1886,1477231810236170308),(1887,75264155684703894810968198),(1888,609139043437913678974176051366),(1889,1477242806694223877),(1890,68725315903513),(1891,4594122309728796766225851089852234285143588930),(1892,74357830281905344559308966),(1893,9335065932723052249140),(1894,1117016417277452433),(1895,783720904035360915),(1896,76473450434699700238286993),(1897,508954592018030600),(1898,76473561133181836385869936),(1899,9335119980315284979874),(1900,121510263562372),(1901,122609909481677),(1902,8227711775470338473992),(1903,73753035317191154599231620),(1904,42540427933790804778689814218214670550),(1905,3023169),(1906,115461492616243473594761338),(1907,4169401060405587648532),(1908,4169419077553211760725),(1909,1657386792527716400),(1910,216190375977730056),(1911,5111771407403501709985383521550468),(1912,233651590184968),(1913,1261055726097432583),(1914,2535563671855448907461402672087084),(1915,508963389251969106),(1916,9150148068793314353205),(1917,1135000021944164437),(1918,8892344070006422151300),(1919,77380144799410672119685280),(1920,270233571506159624),(1921,77380587633871626240901282),(1922,1121524411662205030),(1923,136350783955029),(1924,762659319474213650280250245124),(1925,1139547060267884750),(1926,2150175606465360032561456377667590),(1927,794842737959890209553898422286),(1928,990879888884990013),(1929,202863922249760),(1930,11342110805),(1931,2292174759029923264003905579032597),(1932,2292174757820628414914614966501380),(1933,30528513261086227143401492),(1934,59155838735741774290433435736448770069),(1935,1121528814003601508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c864268a911999 0x3752791caf518f5 0x171c4d14f258f12 0x5c478dcf1b1e4f) (w 0xbdc0c68aea9e53 0x6c435b82149e57 0xb7478d4f2d9cae 0x359c6ba4f1b82e2)) (q (w 0x3cbe14b825a9acf 0x1e2a798c2c71bdd 0x15dc4084f338bd2 0x3cde343825a9e6b) (w 0x3ce612d8d970eb1 0x260a79dc6270c91 0x3a1c27c4f3d8b02 0x337a743c5f109e6))) (q (q (w 0x1d342584cdf8be2 0x26cc48d8e4a9e7f 0x3d061028b009c97 0x22da7a1cec10a31) (w 0x15947494f458be2 0x2ade55b825a9e8f 0x192c7a4c56703a1 0x3d2e2ee862917f6)) (q (w 0x1cfc3f54f4d8c92 0x26a27a8cea31e9f 0x7f47874f538b0e 0x1b443538b271402) (w 0x3a433a800317f2 0xdac14f829916ca 0x2ec2478bad0292 0xa5c5d640038166)))) (q (q (q (w 0x1a9e4d389b683fb 0x31da787c1e10b79 0x340e29584db1a06 0x2c6471081e709e9) (w 0x157c2f885d70bb2 0x13d22ecc52b0cb6 0x13d2787ce211e1e 0x19327aace2103c2)) (q (w 0x18627abc62708de 0x9f42124f598c02 0x35827adc6010c32 0x19542df862515f6) (w 0x1a1c3b687b51cee 0x1cdc39c84510896 0xbf446b8a7d0e76 0x3c6c4338f1f1ac3))) (q (q (w 0x137a7aec48f0772 0x22c400144df82e2 0x1f841dc844909be 0x12ac7ad8f5d0172) (w 0xf441f785e90cb6 0x22ec00144df8a92 0x2a4a7afc0b90fc2 0x3d8e39c8f618f6a)) (q (w 0x192430d8f5f11ae 0x123c29283b909be 0x196c2558f5b1eba 0x137e1e883ef0bd2) (w 0x11247af82fd0d09 0x14941dc84df0c96 0x196c2558f5b1eba 0x7f41e883ef0bd2))))) (q (q (q (q (w 0x137c0d3884e89bf 0xfbc1e88f5b0a4a 0x69e255865b0bd2 0x8b417e8a130639) (w 0x1d8c2dd87ed148e 0x13a41d28bfb0b1e 0x15242b38d5503a2 0x192c2ee86270c52)) (q (w 0x1f6c23d878b1336 0xfbc1e88f5b04fa 0xb74300865b0bd2 0x1a1613e87ec89bf) (w 0xbf412787331a45 0x2e426f85250d0a 0x17a41dc8f1b02e2 0x214c1f9424f8cb6))) (q (q (w 0x1a8c47c8d4b1076 0xee43978725128e 0x18a45fd81d089bf 0x9f47a8483b8bba) (w 0x348a127c24f10a7 0x16346a5c9a505ee 0x3d463ed8a19033a 0x395403283430745)) (q (w 0x26847aec31d0636 0x9f47a8868505fa 0x196c2cb862f0772 0x3d7466649a185ba) (w 0x2684292868505fa 0x35a40ac87230e8e 0x2e438487330fc2 0xee478d82dd0efa)))) (q (q (q (w 0x214c14b85970c5e 0x1e2a127c1a7049e 0x17a4292847b1e96 0x1e2e30087ff0cb6) (w 0x135c22489b115ed 0x1e2c427885d1e42 0x19c4268a910cb6 0x23ca3c5c27d0fbe)) (q (w 0x127c071814305ee 0x28640ce858d134a 0x9f43ef87ff0a4a 0x1274758882490a7) (w 0x3aec4c08af701ca 0x217457f8f2109ae 0x19c3c58853109e 0x210c1dc827d0fbe))) (q (q (w 0x93c426884b1522 0x338c0ae41a7834e 0x2c642ee8a7b09ea 0x14ac2af865b0bd2) (w 0xfbc23d8f5a849f 0xf4432d85e90a56 0x69e0d3878b96ba 0xf6439786a31a59)) (q (w 0x1f741dc82dd0172 0x20d2429c82904fa 0x69e0d388530f16 0x26b46ef8d691a19) (w 0x1e2e16e83b9148e 0x28442df848f0ca9 0x23243c587b50ec6 0x352a3c5c2dd10ee)))))) (q (q (q (q (q (w 0x1df40ce858d0e66 0x214e41182971432 0x162c75a83810a25 0x2fec0e881210f32) (w 0x3d3409885670ba2 0x208c429899b0c96 0x214e302847b0cbe 0x7441c0819d0a39)) (q (w 0x189c31484cf0f32 0x159c2d585a50bba 0x208c4cd864b0c92 0x2686302847b0cbe) (w 0x19641f982f90b11 0x2fe46528625090a 0x6540328a3f0faa 0x19d43c086b91cae))) (q (q (w 0x1ccc3d78d6902b2 0x1df40f986bf0e12 0x23242cb82971432 0xb740b8882310ee) (w 0x54c23d80b30176 0x2e43fa878b1156 0x2fe22c4c3b91e36 0x67451f81d1050a)) (q (w 0xbdc33a851d031a 0x1b1c47c83f31cb6 0x133c3b2875b090a 0x16ac2d285d1149a) (w 0x192c4d085490ace 0x232430288530b12 0xb740b8882310ee 0x197c05980bb015a)))) (q (q (q (w 0x1e2c455815308f6 0xee478d80b90fea 0x349418d428589fe 0x1d8c47c8a4707e6) (w 0x230417e8b210eb6 0x197c23d8153050a 0x2e43fa878b1156 0xa161dc82dd1e36)) (q (w 0x1ccc4a38b6116ad 0x39b22c4c7371376 0x2ec05982ff05f2 0x1cd41ec83d513de) (w 0x39743d787b1128e 0xd3c24185b70aee 0xad416b803505e2 0x388427984f51eaa))) (q (q (w 0xee41e8851f09b6 0x1696247855f0be2 0x2324224800314f9 0x112c1b8465990ee) (w 0x123c53e8e7708a2 0x193430d8a928f03 0xbf42af85f10cb2 0x230446b87390f6a)) (q (w 0x20fc14288b70b4a 0x123c464887710ae 0x16961dc81a71156 0x1e0412a85c3046d) (w 0x22ac0fe85a48cb3 0x25fa2d2c1a710ae 0x197c14288b708f6 0x245c2198e3e8f03))))) (q (q (q (q (w 0x1b8c47c89ad07e6 0xb5c16c81cd0db6 0x736255862f0772 0x1a1c3c5ce770f29) (w 0xf644c0872f00b2 0x242a0e6c3b9039a 0x2d340c38007005a 0x11ec62686270abe)) (q (w 0xbf469148538cbe 0x1d1c72a83a29343 0x56403283430e46 0xf546b4831d0636) (w 0x1ccc39b89471376 0x54c42982d71342 0x73405680b90fea 0x388428f88c105fa))) (q (q (w 0x286462681f30bba 0x18bc1dc847b056a 0x208c43b88c90b2e 0xa1445b855f0be2) (w 0x1e0414b865f0956 0x69c42b883f0b4a 0x73628f8c74834f 0x2d42142c2211c65)) (q (w 0x3cda2d2c5dd0c36 0x1e142ce4781852e 0x1b1c47c8e5a90a7 0x2c1c64849a182b2) (w 0x244101823895ff 0x29fc5d54b518132 0x31b43764b61977e 0x123c5d68a01053e)))) (q (q (q (w 0x31d6228844b18db 0x3336030814b17c1 0x343646280031151 0x349635f87331cb5) (w 0x1ec436387351cb5 0xee463a4d4b8f6e 0x123c0b88b610442 0x3b5a719c0b90fc2)) (q (w 0x120c3224e3f8c52 0x289c4024e5d8ad6 0x3882402c3b90592 0x3a2a513c6450bba) (w 0x1bbc15e4e6d8f12 0x3aee1a28ad29d6b 0x42a76bcd0b0b3a 0x19c60b4f2180aa))) (q (q (w 0x53455f4f37829a 0x3d2e1a98802957f 0x192a67cc42319f1 0x38fe50c86491c7e) (w 0x3cda7a5cf4b0c89 0x15247454f518736 0x3b9c1108c749ebb 0xee478d88b1116a)) (q (w 0x8845934c75900a 0xf442908f5a9ebf 0x17a463a8f6587de 0x22bc1bb88b498eb) (w 0x196430d89649ecf 0x1ed471f81f30caa 0x1cec39c84490d0e 0x22fc17e88d714fa))))))) (q (q (q (q (q (q (w 0x123c1dc881f118a 0x112c45d8c6c8cb3 0x3b9c1108ef708a2 0x123c7b388050cb2) (w 0x31d41dc85e91e36 0x25967b288a08cb3 0x1a1c3c48e771dad 0x3904110872f0e56)) (q (w 0xddc53ec49d0932 0x3b5e4518c758af2 0x22a443188a512ca 0x3c6c2f4862f0cb2) (w 0x3c6c7a746598772 0x28a474349658772 0x3a1a514c00902c2 0x15ac0c4800505e2))) (q (q (w 0x2c045138aeb0b22 0x289e71f81c1033a 0x259429084db1452 0x11ec2f483ef07a2) (w 0x2baa4b2c27d0cb2 0x1cbc17b86c71c32 0x28a603383d91302 0x2b2e2b68ea91595)) (q (w 0x22d42bc8a7d1ecd 0x18bc45788b110ce 0x317253ec3b91e36 0x1e2c22f86db0932) (w 0x137c74c8741122e 0xb6416f867514ee 0x359c4c080e501be 0x38fc17e806703e6)))) (q (q (q (w 0x231443988bf0fe6 0x29f431783b9103e 0x8846d5872e89bf 0x2d6c36188ba8e83) (w 0x1fb2361c53b0a7a 0x1b0c39f87e118ea 0x17a431784df0442 0x12ac23d83b91e36)) (q (w 0x137e32c896504fa 0x1fbc66a8f171d45 0xf4474f8e9b084a 0x196605c87e107de) (w 0x1e2e05c87e11a19 0x1d5a4b2ce331dd1 0x35a22dac5b51c4e 0xcb40ac82ff13e2))) (q (q (w 0xf4c228844b1c1a 0xee44b288b10b6a 0x260611080b90fc2 0x29340ac854d1cf5) (w 0x246c3968d2507e6 0x1c94395894711f2 0x1f8416e81710772 0xdd418749f18172)) (q (w 0x3c72187c2f9071e 0x29f6475877d052e 0x137c2f4827d0cb1 0xbfc2c489ee8cb3) (w 0x1b540f981591d32 0x112c71f8e0d065a 0x205c22483d308a2 0xee44c08ef70b6a))))) (q (q (q (q (w 0x88436180b90fc2 0x1b0e24f83768b13 0x19643c585891146 0x162626f85e90772) (w 0xc5c35c8d930329 0x23bc0d883f30cea 0x1afc39987851a4a 0xee44f88a7114fa)) (q (w 0x2e43f080b30176 0x127c16e81710442 0x3a7c05c87ef1d46 0x148426d8a268cb3) (w 0xf443ed847b0cb2 0x137c05c85e907de 0x162613e84ff0b12 0xee474f86c30fd9))) (q (q (w 0x137c2c4827d0172 0x137c39f87dc89bf 0x9f43ee458984fa 0x1624361c0b90cb3) (w 0x377c6e644df89be 0xf4c228844b1ad2 0x39ac02c8a9a8b13 0x12c424684871bde)) (q (w 0x281c4a9858907aa 0x1e143c3878d128e 0x1e2e059839b0772 0x17c0b782df004d) (w 0x246c345867500ee 0x84c32b86d108a2 0xa7c14c8c25043e 0xdac59380e901ce)))) (q (q (q (w 0x320c2bb8bad0292 0xee478d88b5091e 0x9e46288731152 0xee40138d61117d) (w 0xc454848f10e6 0x197446288731152 0x8844e0400389be 0x31b2013c39b091e)) (q (w 0x114422580270a76 0xee411088051dce 0xc465e8be0804f 0x190c3208169005a) (w 0xb5c63b84f91d0e 0x8842f480671452 0x197445084db0a42 0x369472040779e36))) (q (q (w 0x1e0c4a3891b06ea 0x1cba1b5c3b90f0a 0x2641ec805316aa 0x54403e82d702d2) (w 0x31dc27a8e211eaa 0x34141c585490f92 0xee41b58d0b0b3a 0x218c11085e90c5e)) (q (w 0x228426d8521114a 0xdae1dc8f1b004e 0x1b1c4a38acf0355 0x634691873b0e66) (w 0x15dc289851505ee 0x136c03b87e906d6 0x8842f485fd0a42 0x3c6c32e80271142)))))) (q (q (q (q (q (w 0x218c4528ed70772 0x18bc1dc8f1b004e 0x5ac4d040278cba 0x2b4c19687110e0e) (w 0x114422585890afe 0x1e2c2da8d0b0b46 0x1f84110862f0772 0x1de4b2839b0172)) (q (w 0x1dc5df897916b5 0x2eea03bc221091e 0x342a0d5c54d160e 0x1e240d883f3062e) (w 0x1ec43d986c70e6a 0x6ac3678da50f6e 0x23b474541ab8442 0xdae2a683971776))) (q (q (w 0x3a6433a8d4b1525 0x16d60b888a50b13 0x8842da877d1d69 0x16041b586cf0c46) (w 0xee44f88a710356 0x1f8405980bb0c5e 0xb740b888a50172 0x197424f8077061e)) (q (w 0xdd42bf8b04861f 0x74c7104375871e 0x16741cb854915a6 0x1e0a0e9c2211a16) (w 0x1f8431781d31246 0x74e11083750172 0x3b1c0d780591bdd 0xfcc39d88f90d8e)))) (q (q (q (w 0x144c28a82f7031a 0x18bc1dc81d30aee 0x1dc05c87e10166 0x74e26d822106ea) (w 0xbdc18b8d1f15d5 0x1cd43c483f31a16 0x1edc3d887b30d8e 0xfca2dac2211b4a)) (q (w 0x15dc28982f71ec6 0x136c0e986230b6a 0xddc45185fd0a42 0x228445285e90772) (w 0x9c187849f00ee 0xe26f865d0006 0x3a62013c2d71d0d 0x3a46eb41d3842e))) (q (q (w 0x20e40a48b9301ce 0x1974419839b091e 0xc3e001883d09be 0x2cc0a48f191725) (w 0x20cc1cd830f0176 0xc41c882b107a 0x31ca001c4df0cba 0x2cca187ca0112aa)) (q (w 0x6c73884df94ba 0xc3e110830e8b6b 0x38fa321c27d0fbd 0x34fc6da478b88f6) (w 0x190c033849f01c6 0xe0d380031052 0x2c6a402c22117d5 0x32456448ed84a2))))) (q (q (q (q (w 0x25664ac825a92ab 0x27824b2c91b136d 0x3cf46e946a78d4e 0x123c77384510896) (w 0x260614c829f06ea 0x28f24d0c2f109f5 0x280621e83cf0182 0xf3a220c4410245)) (q (w 0x3a2a513c0a90242 0x10b41c58e410e4e 0x30408a83cf0996 0xf4451d8a270262) (w 0x232431783b907de 0x15240a9847b10ee 0xf3a08ac8ab1b16 0x39b2054c0a90886))) (q (q (w 0x39044c1872b072e 0x147439a898a8887 0x1e6454985910f62 0x674221842d0c46) (w 0x232431783b903e6 0x1814110837510ee 0x28ec50081148887 0x15b42b5844303a2)) (q (w 0xfbc1e88d8b0a92 0x8841ba85f11046 0x22ac0a984db08f6 0x2e1c1258f2c822b) (w 0xfcc6e480e7062a 0x251c39a83d911ca 0x1edc3d787b10d8e 0x1fd408a861b1526)))) (q (q (q (w 0xa5c1ba88b70e7e 0x3c6c4c08299053e 0x234441f82210772 0x232443b8857034e) (w 0x45624f84ff0006 0x127c08a83771181 0x69c00188d10772 0x92e39f87f4822b)) (q (w 0x246c4ca89b704a9 0x110e15e86ed0dde 0x20fc08a88d10442 0x1c9e00181a710ae) (w 0x1c9c24c87411c81 0xee443b88c90c5e 0x2eb4468822106ea 0xc42b883f022a))) (q (q (w 0x2a414a4115834e 0x162214ac2451476 0x6ac36785810c46 0x127c4f88a7106d6) (w 0x232431783b9116e 0x94405980bb10ee 0x234403b822106ea 0x23e476341ab907e)) (q (w 0x19d416c82ff07ee 0x7cc2168e991306 0x15b412381d10246 0x18bc1dc864d0bce) (w 0xa4414c829f052e 0xf441f780a90be2 0x1ebc6a582cc86d7 0x136c1b5861b1526)))))))) (q (q (q (q (q (q (q (w 0xee430281ab09ba 0x2ec41188771192 0xdd4128824d0166 0x1fd40a981310442) (w 0x22ac23d82970172 0x2b441f88d100ee 0x1b9458b41ab89fe 0x230417e857911da)) (q (w 0x232414f82990356 0x234441f822110ee 0x45405980bb034e 0x22da0d5c00310ae) (w 0x5ac368424d8ad6 0x26dc33a858104a6 0x26546e48bc10cae 0x1bb437788f91236))) (q (q (w 0x2cc110849f057a 0x21dc41f88d10176 0x69c0d583b91192 0x6ae0018857022a) (w 0x3352166c4111c59 0x17e4611436b8bd6 0x57e32f815e87ef 0x2fea2c4c1671da9)) (q (w 0x17c472e47278c0a 0x1d061658a148e7f 0x382a476c1d91749 0x17c471f49818826) (w 0x1e2e2f8878a9317 0x38224f8c1491725 0x14e44444a018a72 0x28561c78ed29113)))) (q (q (q (w 0x146a4ebcb5b13ad 0xfdc559451b8a4e 0x16262f8858887ef 0x309a513c5391b09) (w 0x15247484a29890a 0x29f60a08b42947b 0xc3a559c48f1ea1 0x3aec2d0430f8736)) (q (w 0x2b3e1d38e929593 0x3d22001c2770005 0x2864324864b0c52 0x52c031810c960b) (w 0x2c5e78a8002960f 0x3b8258dc49f131d 0x3cca5a1c62708ce 0x17841384b55852e))) (q (q (w 0x3c1c08a4b5b8bae 0x2c5c1254115962e 0x92c13a81148497 0x92e0a187f4822b) (w 0x156a58bc50f107d 0x26544e44b878ef2 0xb0440286ef0f6e 0x1af2402c1710442)) (q (w 0x27260b886bf1396 0x195a353c6a7057d 0x52c7764b15962a 0x2f041534b9380c2) (w 0x389415f82130432 0x2fe40d44ba5829a 0x1bd43da8ba48353 0x18bc3fa80b91d56))))) (q (q (q (q (w 0x123c41f88c9022a 0x69c03b88d0974b 0x9d441f811510ae 0x1de00188ab174a) (w 0x45a0d3c4df0361 0x16044d4406d80da 0x2ce60718b3889bf 0x11ec42b89890c36)) (q (w 0x4541dc87f50172 0x6ac13a800300ee 0xb044b888e4822b 0x1fd40718143093e) (w 0x197c468883f0442 0xe0018077022a 0xe00182750355 0x334a03bce4909f9))) (q (q (w 0x3c5400141158cb6 0x6ae10b86d28007 0xd3c17848e5843a 0x7340f38e2092e3) (w 0x2c541f9498989b6 0xf344d24b15893e 0x23e448d89ef05ee 0x11ec5cf4ba5891e)) (q (w 0x197c2cb85890abe 0xacc5b981d08b13 0x17443244b738bea 0x123c6f84bbb8bba) (w 0x34b4071890e9783 0x308e14c88ec97f7 0x67412d8ba50db5 0x12047a68b05052e)))) (q (q (q (w 0xa5c3534c278c0a 0x3d6c4464c5d9e9a 0x18142408c5c98db 0x31d63db88e898bb) (w 0xe742dd822d0f7d 0x20a42c68f370716 0x5342408c5d160a 0x12ac1f78c6d091e)) (q (w 0x1a6262ec0030d2e 0x4344e5c69b1396 0x20fc45b806702e2 0x123c62e865b10ae) (w 0x2fcc3ac4c5d829a 0x1f144ca88eb0762 0x434108821f0d36 0x22040b8806717c2))) (q (q (w 0x2fce4418847105e 0x1c3c72d823d1a69 0x265447c856f04ae 0x1a6434f82130432) (w 0x5c40868be10d36 0x20cc45088a500ce 0x5c44ca8f2e98db 0x20fc45b869b1e9a)) (q (w 0x181449d8b1708e6 0x1a5c27f8c6d162f 0x24ec4254c6d8006 0xc5f98c6d10ae) (w 0x5c438b4c6d8c0a 0x228442580670e2f 0x2c5c42b4cbd9066 0x31b42e48cbd1276)))))) (q (q (q (q (q (w 0xc34b814317e6 0x197c4554b178c0a 0x317458b865b17e7 0x21b411e88ec962f) (w 0x26ec3ab82570eb2 0x1a8c109899511d6 0x4345f0869b0d3e 0x1d660b88067029a)) (q (w 0x5c44ca88eb1e71 0x23b434d8d2c91db 0x22ac32f8c5d88e6 0x215c41f88b70eb2) (w 0x18bc58b8525111a 0x203a58bc5970006 0x149432d893b0eb2 0x1fec40987ff0e2a))) (q (q (w 0x4c004800f1046 0x165c001862f162e 0x1f6c6134b178c0a 0x309e0b880030fca) (w 0x172412b868718e9 0x1fa42478171184e 0x1f94292865b1276 0x1fd43ef87dd0fd6)) (q (w 0xc34b8605162e 0x243e4878106962f 0x3892402c48f1009 0x2f7c12b49cd939a) (w 0x272a5efc23f01be 0x2fe44e649cb82e2 0x1a9c4e6c1710532 0x434728805b0cea)))) (q (q (q (w 0x123c43988c51396 0x272e0a6817117be 0xc9419584610cf5 0x1bfc33a82c90596) (w 0x2f844e6805500b6 0x272c11089ab16c2 0xc317817117be 0x1b42165c48f029a)) (q (w 0x37c487432589be 0xa7c192432b8782 0x2bd428c44df8532 0x23c647881068cf7) (w 0x399c12d81770f25 0x137e0e984de921f 0x22d24e5c9951b35 0x273624782cb1ea2))) (q (q (w 0x17433a84df057d 0x1a8c083810d01ca 0xcac25b87570dee 0x20ac0a683ef0d12) (w 0x273441e839b1072 0x1a7c2bb8c508657 0xbdc086818d134a 0x2afc033839b15b6)) (q (w 0xcac42a88290442 0x6c24e6cb17029a 0x272c4294b619392 0x272e2e18eb290a7) (w 0x22a4613c65d1275 0x3a62628c8d11116 0x139c17086751d66 0x39442e185c7047e))))) (q (q (q (q (w 0x95c12d8ca91756 0x2654475891b0d42 0x6c435f86bd0d8a 0x2eae110817100ce) (w 0x22dc4418c271141 0x31b45d58c5098db 0x20ca5d5c0030c0a 0x32a641f882f184e)) (q (w 0x215c4238c271095 0xc4e68ca91756 0x20a24e6c605162e 0xcae19588551566) (w 0x22d4454865d18b9 0x2dea559c0031116 0x50c3384bab8d7e 0x2acc62ec22100ce))) (q (q (w 0xbca559c32b0a6a 0x55406983e30cd6 0x107414b8b550bbe 0x9525aac4730cba) (w 0x246c4ca890f1396 0x2d5416186ed0dde 0x20ac03180570f7a 0x20d4001882f1072)) (q (w 0x1bbc15f49cb8ce2 0x15c4c9890e997b 0xbfc07284009327 0x265447c890f04aa) (w 0x264c086869b0d32 0x85c11287bd16aa 0x20bc41c882b1396 0x20b40a188350006)))) (q (q (q (w 0x20cc41e841d0cba 0x1a5c559883f105e 0x20a2195c32b0006 0x2734195885518ba) (w 0x34d4477432b962e 0xa7c6e989c90b02 0x1644ac82210532 0x123c5b0822102e2)) (q (w 0x1fbc27f822102e2 0x264e11082c08803 0xd446aa86271005 0x264c0a084d314ce) (w 0x197423988ed0dde 0x1f9420087e9083a 0x1f7c3ee87eb0fe6 0xc34b832b0fea))) (q (q (w 0x36bc212432b962e 0x100608a855f16ba 0x1a6448d848f0cad 0x264e0a68067021a) (w 0x264a4e4c2131305 0x340a4c9cc830aee 0x157c5ae84011276 0x100629085fd0cb6)) (q (w 0x13e44e5c2f71791 0x6340b489bb15d6 0x43456d8be10d3e 0x50c033852109b6) (w 0x264c2008c510442 0x17f4001869707de 0x264e141832b0a42 0x5341f786891a1d))))))) (q (q (q (q (q (q (w 0x11ac23e8e92939b 0x20f41cd89cc9567 0x32a440884010aee 0x264c41f85fd0a42) (w 0x136c001869707de 0x254c63949938656 0xe6c2bb85a10f1a 0x1fa43f98c830442)) (q (w 0x17f42908c270802 0x264c3fa87dd0fca 0xc34b83ef0656 0x3141e389908657) (w 0x273622489fa9327 0x43435187571319 0x2c5e46f8106931b 0x2d56033839b182d))) (q (q (w 0xbbc1fd803107c9 0x3c240871496c3 0x12da5e4c0130012 0x6740e84cd59abe) (w 0x34365fc82c09a07 0x74e15f81d30581 0x347e03d80d3026d 0x3166549849f18b1)) (q (w 0xfd2691c4310731 0x1a8c47c848f18ea 0x18143f14c758d32 0x34c1f547e38336) (w 0x229c7a642eb85d6 0x166a453c8230c0a 0x3bc434f4d25872e 0x34fe5838063073e)))) (q (q (q (w 0x2fec6a5cd770d31 0x2e92696c49f1a5a 0x2e9648d848f11d2 0x3694196854d1a49) (w 0xefc6bc8aa49a4b 0xbca430c3f510c2 0x742734d5f869e 0x359e33a81d29ac3)) (q (w 0x316648d88f918b1 0xcac696827b0fe9 0x34b606287488657 0xb0a6bbcec115d5) (w 0x75614f825b03aa 0x62418e8005004d 0x2bac28a82f70706 0x17f445084db0a42))) (q (q (w 0xc3e18787f2804f 0x35e62f984811e05 0xde41da8db105e5 0x6645824d85869e) (w 0x186c7724d9382c6 0x57a6cdc5d70bba 0x624602800f1d4a 0x145428c83eb0b16)) (q (w 0x17742ef86290c4e 0x149c23985f30bae 0x30141be851c9b4b 0xad41a78d850346) (w 0x189c1f58c61099e 0x3d2c15685dd0bbe 0x11cc26785f318c2 0xe0c008818886fb))))) (q (q (q (q (w 0x68c17485190a2a 0x177c314862707d6 0x148c26d85f30bae 0x206e240881a9b0b) (w 0x36ae34c8c9f0215 0xdf40a0815518b2 0x36aa1bec0e30bae 0x5040aa83b718aa)) (q (w 0x3d2c1ac84cf07d6 0x17cc1be86451006 0x14721bec0e308e6 0x189c25483850702) (w 0x3b6a62ac5d70bba 0x68c62a8803065e 0x130463082b5055a 0xfbc26e882d06fa))) (q (q (w 0xdf623985f3015a 0x32b2260c4731b09 0x11c00881b9078a 0x36fc3f18383040a) (w 0x136c3028d4d1bf2 0x1cfc15681a30a46 0x2b2c26086490c8a 0xdf445b84db0a46)) (q (w 0x17cc19580ad07de 0xbdc6f441a388e6 0x246c6d383f90aee 0x33da102c0e311f2) (w 0xad415682050dda 0x17cc6d28649052e 0x16241f7852708e6 0x2b423981a31b26)))) (q (q (q (w 0x206a0d1c5f30656 0x22aa102c3ef0852 0x1eb20d1c49f0346 0x55465242ad82e2) (w 0x130610f81b086fb 0xcf40088015059d 0xfaa2c4c2ef05d2 0x2c602801505a6)) (q (w 0x2c123d6c33d0022 0x1546b34803833a 0x15605780b50206 0xc44681a30505) (w 0x2e9429182048207 0x2ce20d1c4ab0336 0xe4c36a83bf0c46 0x1d2c6db84b703a6))) (q (q (w 0x23440d1814d0dda 0x68e24788c910ee 0x229a102c19b1749 0x149c10286ed0902) (w 0x40c19580ad0346 0x58c40141038be6 0x8160338db48347 0x40c14148038d32)) (q (w 0x359a081c003111a 0x2bc05a80e501fe 0xc7c16d8dda9037 0x23ac43048a78642) (w 0x218637686ef11f2 0x2ce602b82ff11e5 0x19d40e98c590dd9 0x127c07181431672)))))) (q (q (q (q (q (w 0x2d4464887711a2 0x395a602c32b015e 0x2fcc6024c5582e2 0x169c3264bf38206) (w 0x178c76485151432 0x10a44c84c058bbe 0x66c4118481180a 0x149c25583ef0c0a)) (q (w 0x12ac33380ad0be6 0x2fcc1418003111a 0x39d2081c32b0206 0x3947904bf38cda) (w 0x32960728b38980b 0x215a656c8e907e9 0xbfc6b341038206 0x9ec081486190c2))) (q (q (w 0xbcc00283dc9a9b 0x157c4ec8db306f2 0xf761158ec90aca 0x197420e836b1059) (w 0x2bf657e81b09b0b 0x1a7c350856f0dea 0x5c40134d938216 0x20cc56e81b1031a)) (q (w 0x1bc45038a1d004f 0xcac1f781011036 0x88445288630206 0x154013481b9066) (w 0x316437686bd0e0e 0x22a441982211036 0xfbc6c28863114a 0x3534081832b015a)))) (q (q (q (w 0xbdc16b8eae804f 0x269426a8db30c8a 0x7042c687271076 0x12045828c6d0346) (w 0x32a4407840100ce 0x45432d8525083a 0x2b400183ef004e 0xcac08185fd0bd2)) (q (w 0x53443040279a9a 0xb24247883d106a 0x206e1108d9280ab 0xfd40a68d4b0e61) (w 0x2d402a88f9091e 0x258c1b78bbf015e 0x23e424783f91236 0x123c4b185771906))) (q (q (w 0x156071891b11f2 0x5340858aab096d 0x154247874b0d32 0x3534081832b01c6) (w 0x6746bc4055804e 0x246c5d285a502c6 0x1ed45d045a5891e 0x1ce43bd862303e6)) (q (w 0xfe43368bbd160a 0xe3441588390ff6 0x18bc03383171672 0x165c24780af016a) (w 0x12dc6db810b0892 0x38c24784ff096a 0x169434c874b028a 0x9c02a865b0a4a))))) (q (q (q (q (w 0x353419581030bd2 0x38c0a18d92804f 0x222c417822100ce 0x163470b40558006) (w 0x68c071849f11e6 0x50c23d8067160a 0x169600188071102 0x23e448d88e91781)) (q (w 0xa5c5304861891e 0x11245828f4d0b1a 0x1d2c25b84b50716 0x123c0a688610dda) (w 0x15432d85250b4a 0xc0138807105e 0xcac08185fd0bd2 0x246c65640279a9a))) (q (q (w 0x6641ee405591f2 0x14942fe8b9f0a36 0x196c2408b050b1a 0x4546c241998bd2) (w 0x2fa1eec5e9083a 0xfd417f83c11d86 0x1d2c47c88430f3e 0xe6c25b874f140e)) (q (w 0x8c5e242ff891e 0x39413d8bd31052 0x12dc3a78a0705fe 0x53424788430736) (w 0xc42383dd1096 0xb5c54742ff815a 0x1c1c4d28db305ee 0x21840ce858d0e4e)))) (q (q (q (w 0x12040cc8b051052 0x2b41ee884b0ffe 0xbfc42a85250cb6 0x211c08185e90656) (w 0x42a013c003004e 0x206a02ac0550d32 0x1b1c57e410380ce 0xfc425b41998dee)) (q (w 0x6643888757153a 0xe6c0a682210206 0xac048410380ce 0x1b3217fc2f3005e) (w 0x34041f5451b82d6 0xfd61df83f48b4b 0x1f841ff86930179 0x1a4e01387f4817b))) (q (q (w 0x1f722dac0230b69 0xf743f4827b061e 0x1a4c05680030fca 0x2c0a187c0270656) (w 0x2e9426a8db30eb6 0x120458281a30e4e 0x10043f581710be6 0x1f7c1f7827b0fba)) (q (w 0x2b41ee87e90fb6 0x17cc292865b0656 0xc3c00180270fca 0x8844b7430f8d26) (w 0x170c5cc432b8736 0x1a4e066830e8803 0xe2c2c483850995 0x12419085350a3a))))))))) (q (q (q (q (q (q (q (q (w 0x68408b8053008e 0xf9416b860501e2 0xbc4854047883e 0x15dc3c68d0a8a6b) (w 0x1f5428e8a47073e 0x6840348049008e 0x1e8443c883f022e 0x14d413c85e30c0a)) (q (w 0xf9c1e383c502a6 0x11cc20f83e50be6 0x8943de404791a2 0x11c45545358442) (w 0x142023c693061e 0x1a4e185851d0712 0xcf416982cf1a61 0xeac008800b002a))) (q (q (w 0x11cc2698a670eaa 0x54c3c6c65f083e 0x11e18780471037 0x23b43be80ad10f9) (w 0x296c12d48618be6 0x1b4c5f8487d8efa 0x11e02388aa92c7 0x177c4b7c2f31a61)) (q (w 0x14842698ee106a2 0x11cc32e80cf0222 0x4542fe83dd184e 0x96a067c5f30842) (w 0x9f4023411193ca 0xc4468047861e 0x7362f881cc93cb 0xc02389dd13c9)))) (q (q (q (w 0xf8a4f2c30f01fa 0x296e2f9846b078a 0x265447c891104a9 0x2446083869b0d32) (w 0x26262af851f1311 0x29861db85c51ae5 0x191464d8c3d07c5 0x176430c4aab8be6)) (q (w 0x2cd43b3870e8bb3 0x2ade55b810c95fb 0x2aaa581c3e114f5 0x182e2eb85db0c16) (w 0x313248cc919063d 0x162c1f085890c4e 0x4542af8c8318ee 0xb5c5264b398be6))) (q (q (w 0x2e7e2ef854907d6 0x299c3aa83ab1d25 0x26ba5d0c47309a6 0x29cc2ef85c71af6) (w 0x23ac23985f310c2 0x2e7c3244ba582e2 0x2b45d282971916 0x23ac23985f311da)) (q (w 0x2e962ef83e2973f 0x2e7a5deccb504b5 0xea43e44b9f932a 0x5cc17084e68753) (w 0x24542b287ac82e7 0x25ba3d6c7550be6 0x25be23985f31932 0x25fc5ae85dd19c9))))) (q (q (q (q (w 0x2f06295855f189a 0x34c25f8c5df12dd 0x192461e8c6d8bbe 0x32a613080d71916) (w 0x177c343895b04b5 0x1594648896f0eca 0x37924adc1710a92 0x32b61f186e105ae)) (q (w 0x26bc14b85df121e 0x24c3de4cb59916 0xac017838700c6 0xb5c61e84c915ee) (w 0x312c1d285490b5a 0x339623987ad122a 0x13241db848517f5 0x11cc2b285ab12de))) (q (q (w 0x2fec0948c8a97f7 0x2e8417e8ce5015a 0x1f3c3724ba189ae 0x8f411f821f0f82) (w 0x94c0b681b1035a 0x1d9404986871426 0xac0178297070e 0x19242648c910032)) (q (w 0xe942a485ad187a 0x1eb448a8c4b0bbe 0x11cc30586191992 0x1afc0b8841d0be6) (w 0x1e0425e402b973e 0x132426987650bbe 0x15942d58c9112de 0x5c423985f30a92)))) (q (q (q (w 0x177c656825a897b 0x12f464589af052e 0x2e840b8802b015a 0x3f4239860b0c32) (w 0x36d225ec5f3083a 0x16b60338b9f0d36 0x107408a84bd106e 0x3b7426444bd8be6)) (q (w 0x312c1db83a505ae 0x10742398cc90f5a 0x2cbc50981b08f03 0x11cc2f98ca88f5b) (w 0x12141db88d68f83 0xe2c16b84c91a62 0x23e44dd8969063a 0x2b408686990d3e))) (q (q (w 0x1fac0a180670f02 0x186478f82fd1036 0x10742f984730c16 0xd445f847cf906a) (w 0x2e8623985f31e96 0x31345fdc5d7184d 0x3322625c4730a56 0x107423985f319ce)) (q (w 0x189c5a38a5a9953 0x13ac6364a5b8be6 0x11cc2f98c8b0c92 0x31b619e82d2968f) (w 0x26742ef873f0022 0x11cc2c48d311326 0x19245a38bfa933b 0x2fee20e84730be6)))))) (q (q (q (q (q (w 0x38ea5b9cd6f16e5 0x84c1604cad893e 0x130603284c099cb 0x3662673c5491921) (w 0x17cc4768645015a 0x352e11681d09a03 0xdda6a6c3f7061d 0x19221bbc97b0b82)) (q (w 0x20da4bdc5f3174a 0x177c5e64ba586ee 0x23ac2f98861055a 0x17c1708b3290c3) (w 0x2f3602d8d9c80bf 0x33526b7c05b1495 0x2b6266ac91b11f2 0x12042f980d50566))) (q (q (w 0x1ec439a89ee95b3 0x123c25b8bcf06ca 0x1bee1ff86fa979f 0xbf41db89430639) (w 0x2ebc1fc494391ae 0x35ce46b82fd0b8a 0xefc35b82371549 0x23e446b8d730b82)) (q (w 0x1ade48d8bbf1366 0x35ce29c853b1cc5 0x35e605a80af0cf1 0x358652581771ac1) (w 0x35ee1a9834f09e5 0xbf454743b38766 0x127c2e088d69b0b 0x364e48d88f91526)))) (q (q (q (w 0xdda6ccc49f06ed 0x132a6d2c4cd090a 0xb5c5a64da782ae 0x2b3602e8acc9b57) (w 0x35c26d7c0b50ce9 0x34ac13f4d718782 0x88c72c427f85fa 0x73c0e58b729b6b)) (q (w 0x61417784fa96e7 0x1a241bb883c9b7f 0x37261f78833106e 0x340430d87af1525) (w 0x1d6a549c5f30c8a 0x64405e4d019b26 0x29cc12d8b35047e 0x1cdc46d86870eda))) (q (q (w 0xfac4f785df0e76 0x152424080cd14c2 0x139c0b98c9105ae 0x135c0b882fd1a02) (w 0x22dc41f88c110ae 0x3f42f980031156 0x15242408a9293df 0x9f44f74a6185ae)) (q (w 0x2fb45308c9093df 0x1fd2530c1711a02 0x123c1bb4a9394be 0x212c52f88289a03) (w 0x9fa6e6c84f0fbe 0x1743a588f91366 0xbf450684b700ae 0x374e0818abe84ff))))) (q (q (q (q (w 0x19ce11386730dad 0x3d1a36bcbcb0c91 0x8b44ec85bd0b1e 0x27663fd8c8d03a2) (w 0x41c7338d9d170d 0xf9c16b80ad176e 0x185c26b8d6107c6 0x177c314862713b2)) (q (w 0x1d6c25a84490dae 0x1bb434c86db0e96 0xe541ce86b70f7a 0x135c0a6827f0716) (w 0x20d441587dd0d12 0xfbc317883f106e 0x1faa13fc5970be6 0x308c648468994c2))) (q (q (w 0x1bb43ad82bf1c4a 0x2bf40c781711c62 0x53417e8a0d072a 0x297c34446b780ce) (w 0x1afc4ca88608d13 0x19d435c8e9918aa 0x120458280e503e6 0x19c05780b500aa)) (q (w 0x1fb43ac848f029a 0x21ac45d8817115e 0x18bc2cb827f0d12 0x34043f940558be6) (w 0x22d424786b684ff 0x9fc6e9862f0d13 0x40c16546d785fa 0x1b5c45787ed117e)))) (q (q (q (w 0x6c202ac0551b92 0x884165c3390ece 0x32b236bc53318a2 0x1d6617e86db80ce) (w 0x15445188330fd2 0x196c13f405593de 0x196c141427f8fea 0x37246e986888507)) (q (w 0x18bc17e827f0506 0x201213fc05513de 0x196c0a688bf0206 0x230445788370fda) (w 0x40e02a89ef04fe 0x19c32d86010dad 0x20cc45587e902e2 0x15408188a31142))) (q (q (w 0x27bc6e689ef0006 0x87c0328cc680ab 0x22dc3ea8171173e 0x63c65a41038cbe) (w 0x2b459a895b0322 0x10745cf802b0ed2 0x1fd43ee87eb0fde 0x11cc2f9865f1036)) (q (w 0xcbc254402b8fc2 0x3b8426485df12de 0x11cc2f98ba11686 0xc64685427f883e) (w 0x23ac3c181b117da 0x1dc43b489b30d8e 0x5c42bc82210672 0x197445b883f11a2))))))) (q (q (q (q (q (q (w 0x1862141c3ef04fe 0x197418cc41d0c16 0xac29982830fea 0xae02a84730be6) (w 0x197c41f84bd1069 0x43453e89428507 0x2b434d87090e66 0x10743e78781173e)) (q (w 0x19c32f84730be6 0x1a242d688b68d13 0xac02a865f0506 0xc646cc88d08507) (w 0xb2a18cc4730be6 0x2344110817100ce 0xc6432e88b7107e 0x15401582830a66))) (q (q (w 0x14cc25e86848057 0x22bc32e860b184e 0x154239802b1182 0x217436d89da8057) (w 0xae01588571052 0x9d4549405587ee 0xac32d88ab107e 0x199c02a428380aa)) (q (w 0xa0e01582770506 0xac14182771181 0x194c14b8b368057 0x1ecc2ce8549057a) (w 0x26cc3b686f70f06 0x8842bc83390ee2 0x22dc41f88c111a2 0x11cc02a865d0cbe)))) (q (q (q (w 0x12da015c5f30056 0x42a02ac06511ba 0x5cc05e428398ea 0x16fc34388eb1bc6) (w 0x1d3407480e70b86 0x31cc4f88a310eae 0x684034869281cf 0xf1c1e282d30f32)) (q (w 0x1fc17983eb1b66 0x54468f81370f42 0xa5c073839d0faa 0x3f445b8823175a) (w 0x152074c0cd0c0a 0x1560a7821f073a 0x5ce32a862306e1 0x2fac48d8ce50432))) (q (q (w 0xb2e3ab874b0dee 0x12d422485f301d1 0x39c1c683950596 0x21dc464800301fa) (w 0xc3c45b848f0292 0x8f450140e78492 0x39c01540e997f2 0x38c14140e7907e)) (q (w 0x5040a887f500ce 0x1f5434a80548507 0x3541598b950506 0x123c41f85f30902) (w 0x246c672817280ab 0x1d2c16d82f90dee 0x12dc5048a0d0eae 0x15442b4173891e))))) (q (q (q (q (w 0x6c202ac8ab01ce 0x8845998e8b09c2 0x1e244dd856f0736 0xa0e13e805481cf) (w 0xac1418277061d 0x2c4c6ea405580aa 0x1c243c28a3f0636 0x25b2141c39b0d7e)) (q (w 0x33c18742cb8efa 0x197420e83dd0f82 0x33e02a802b07de 0xfbc13f8d4d0055) (w 0x40c42b427f80aa 0x20fc3c6815704ea 0x154067802b1a9a 0x884337410384fe))) (q (q (w 0x23443fa820502af 0x33c081883f0cbe 0x50456c410380aa 0x9d4015830f0206) (w 0xac02a84ab008e 0x11e16e8c188057 0x35ca02ac155099d 0x268a081c8c50736)) (q (w 0x5c416e8d3b0b92 0x2c00a86ea84ff 0x104420242db8022 0x246c32943198786) (w 0x12f613e88c887bb 0x2b405c8797110d 0x182e20b88c88b5b 0x197c44b847b0992)))) (q (q (q (w 0x182c266466f874a 0x1974464460b88f6 0x30bc3c7460b8c16 0x8841bc859d080e) (w 0x11ec41c84c900ce 0x14e420b865d04f6 0x232430581410a76 0x12f43f7866f118a)) (q (w 0x162c5a2460b912e 0x311413b88508cdf 0x8842ce878511fa 0x14ec29f85391072) (w 0x1ea437b8cf68d13 0x1b5e62282a10d2b 0x2324466827b0d11 0x18cc1ee879c8d13))) (q (q (w 0xe9433084c90892 0x14fc29c8689118a 0x232420b88cd0a76 0x21421eec8970c16) (w 0x295a305c2770542 0x14fc29c860b0286 0x1fbc464860b919a 0x11dc16d4689897a)) (q (w 0x3a5416d476788ce 0x102469085df05b7 0x177c1e482da8f03 0xbdc033891885b7) (w 0x1e0406d82db080a 0x133441c838b0282 0x19742f4827b0992 0x1a243b388c9082e)))))) (q (q (q (q (q (w 0x12f43f7860707ba 0x2d7445842db912e 0x8843d788c511da 0x50c4d485ad0cae) (w 0x9ec13b883910a2 0x1d9c464865d0a76 0x129446487ef0c16 0x225c25e82db090a)) (q (w 0xf7613b88c885b7 0x326c224814517ed 0x101437580db090a 0x104c578881d0816) (w 0xf6a2d6c6070786 0xc4c4a38b5d0892 0x305c466869b118a 0x14e46a2810d16aa))) (q (q (w 0x2e413f88b100ce 0x51429e88511072 0x16b444384971192 0x182e464883900ce) (w 0x182a344c39b1b41 0x2d72305c8c904f6 0x351425a88cd0892 0x2a7446284970a72)) (q (w 0x1a7c35189bb0eae 0x9fc4588145021a 0x19c2d688870172 0x14f4305827b1072) (w 0xf5a2d6c8c910a2 0x112414b860b93e6 0x2d741278995128e 0x9fc08688b10d36)))) (q (q (q (w 0x14f413d883900ce 0x1d9e42888870172 0x2d74033870d1189 0x196c59c470d9072) (w 0x1c342248c2a8f03 0xbdc29d853f04f6 0x1f066688bbe8e1b 0x314167830d1176)) (q (w 0x104c3fc8c9b07c6 0x351422488870786 0x17ac38688cd1206 0x14ec29f88190a72) (w 0x2eda386c2f70a7a 0xc3445d8bbf14fe 0xf8c06282d7059e 0x17b420987f91936))) (q (q (w 0x351422488870786 0x14fc40c85391206 0x14f429d87c08a7f 0x1d9c20981148f83) (w 0x2ab408147678bd2 0x1d9c462839b096e 0x14fc46687c11176 0xbdc24b870d1162)) (q (w 0x14fe46485ad028a 0x1fbc16d88a507ba 0x234a16dc897097a 0x12da1eec8ad0cc2) (w 0x3b8c2cf44bd829e 0x1c9c0b181d08b3f 0x101466c83110a2e 0x17342b385ab0b52))))) (q (q (q (q (w 0x49c5dd86490c96 0xcdc1e489b90242 0x119c31384c9099a 0x145e13785148243) (w 0xcdc0aa81210769 0x119c26484cd0666 0x16ac2ed86188243 0x55409383b5088e)) (q (w 0x13242668333066e 0x22742f486490c8a 0xc23386270242 0x32bc0928446824f) (w 0x4962338627078a 0x221441782211259 0x3d2c445836b0a5e 0x50426486190b56))) (q (q (w 0x192414b8645099a 0x49443f888d0c02 0x133431381210d2e 0x19e2090c12708ce) (w 0x49619680dd01c2 0x49e5488c8f1099 0x111e0b281670bcd 0x16ae42380031091)) (q (w 0x16b644e80030d2d 0x33fa386c003100d 0x267425283191bc2 0x181c1e18411059a) (w 0x1f0616e8bb68ecf 0x192c1ec8549141d 0x49a3e7c94711d6 0x49e4a388eb11da)))) (q (q (q (w 0x136c28e81631a05 0x206e3038d6a900b 0x21865ff80031a71 0x23761bc80110621) (w 0x5419e82cf1b29 0xeb46d88d390022 0x250e2528cb2925b 0x4822e6c5cd1251)) (q (w 0x175c5ac49298946 0x3e407b82ce92b7 0x8641518c5292db 0x199c32549a3829a) (w 0x136c29085129373 0x11c41f149d98bfa 0x113419649ef8b12 0xe400e874093e3))) (q (q (w 0x41c08683db07ae 0x17ec06a8984803b 0x91c07b80aa930b 0xb4c20240ab8796) (w 0x1bbc67b49f385a2 0x1b4c3bc855c941f 0x297e29084f88abb 0x314a530cf3512b9)) (q (w 0xaf253ec21f00ca 0x8842a34a7f8542 0x2ab613b88469527 0x8c05f8d370d6d) (w 0x1a64383810d1b0a 0x37c0728e310dda 0x20bc033814d11e6 0x220c247885b04f6)))))))) (q (q (q (q (q (q (w 0x9f43f28d0105fa 0x1edc0748bea8047 0x5cc1c686550daa 0x216c03381711346) (w 0x28142268905110e 0x123c0a6861d0542 0x924187888f0fca 0x20bc556888504fa)) (q (w 0x8e441802304f6 0x257205fc14b0525 0x1af20b9c577090a 0x1d7c15646b79a5e) (w 0x31143d487a30d0e 0x1f141d885bd0a92 0x1adc0d88211043e 0x222c150861d02e2))) (q (q (w 0x222c2928661192e 0x211c187888f192e 0x9f43f2806704ee 0x8e44180231102) (w 0x8c44282fd1959 0x8e13e87e500ce 0x8e011827b105d 0xab630e854b0dad)) (q (w 0x2ebc3b78a471599 0x2a445e288288d6f 0x17140db476f908e 0x59c28c4aad84fe) (w 0x19846694ad982c6 0x13e46558a7a9627 0x208a59ac52b0bd6 0x35da3edc7db04fa)))) (q (q (q (w 0x157c0e64b378a42 0x58c0078d8e839b 0x11d41f14b3982ce 0x2d161a38ebc9687) (w 0x1d025aac34b08b5 0xbec18d4b5980b2 0x15ac27d42fb987e 0x2e561e4833c970f)) (q (w 0x5842f8855f09f5 0x2cc7274b9f82ce 0x2fde1de83d6975f 0xc4260cc4851875) (w 0x5845314c2386f2 0x13d42b98a6382ce 0x30ee68482c0985f 0x2a760a68221153a))) (q (q (w 0x14741838b95183d 0x58c00780090026 0x2a743814b9582ce 0x145428e852905ee) (w 0x58c00780090026 0x17f41e687db02ce 0xf344c7871e879b 0x125c25b874b1236)) (q (w 0xe6c00780090026 0xf3641187db029a 0x1c7a60fce010dd9 0x33c3864c3f9a02) (w 0x5840e18c2e819f 0x11c79f470d82ce 0x1ffa023c39b08a6 0xcdc3164c2f9872))))) (q (q (q (q (w 0x73c2ff8981088e 0x2e455649818786 0xb642a888e698a3 0x2e461087fe8aa3) (w 0x314e0b08165015a 0x2e462985f50ffd 0x23ac5638c708beb 0x2f82563c177132a)) (q (w 0x1ffa629c14d0442 0x11d41f24c5584ee 0x2604251862c98eb 0x17fc1e18447039e) (w 0x2cde2fe8b369303 0x59c0b185971e85 0x1d22646c5fd0392 0x17a42f78827192e))) (q (q (w 0x17be00780090026 0x2bdc38485c51cd1 0x35440382dd151e 0x59414b8265015a) (w 0x15043ed806702c2 0x152c64b87ff0c3a 0x134a2a0c5ef0442 0x1bdc1d682c10282)) (q (w 0x2a3c69f8711002e 0x8843ed82dd0bea 0x11dc00780090026 0x134a655c3cd101e) (w 0x2e84656cce30252 0x32ac38a8cc31b2a 0x209c32e8b9508ee 0x17f417b850b0a82)))) (q (q (q (w 0x323429487030bde 0x203c20b8b370e26 0x58c0b381c9079a 0x3c00480130b2e) (w 0x5042fa8abc8a17 0x201c06d83b70892 0x101c20284c909a2 0x164c61984a50632)) (q (w 0x105c3ed865d0392 0x58c0b385fd0a3a 0x209c64b8c548633 0x1c0c285831909a3) (w 0x2cdc3898c8d0a52 0x7240b381630b2e 0x2400983cd101e 0x1a8c1024319801e))) (q (q (w 0x1c0c1108e1f0f1e 0x15dc18c880b0fb6 0x59c0e48b370e26 0x24009859702c6) (w 0x14a433d450b801e 0x59c0e485fd0a16 0x33a285c59702c6 0x2cdc28588271d7e)) (q (w 0x59c0b1800f0b2e 0x142e18c880b0392 0x1c4c06784d10e05 0x142c28a85210a52) (w 0x58c2fe83191016 0x3c004801302ce 0xc6613d87fa819f 0x209c13b8749192e)))))) (q (q (q (w 0x134600780090026 0x4dc26c807f1341 0x2264224801702aa 0x36415080b91516) (w 0x70c2cb8749056e 0x203c0e7816702c2 0x201c41380fd079a 0x1f6c009800f0012)) (q (w 0xd6c1a78098839f 0x92462a42b785e2 0x134440985eb039e 0xa5c1508c2e839f) (w 0x151c0b2c16102ca 0x14bc3818221039e 0x134440985eb0e1a 0x33c38f8597104e))) (q (q (w 0x73e00780090026 0x13464ce812914cd 0x14cc5a38a5b1952 0x107432e8601184e) (w 0x369440544d988e6 0x2fec2978a550252 0x4c067871f1952 0x107432e800f0012)) (q (w 0xf3440781cf08e6 0x322c61e897a8a17 0x20b45d084d30252 0x142c26c454188e6) (w 0x33c00485970a82 0x203c20e81cf0cba 0x4d9879a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(14,56497869158019043824780075127055523860),(17,1121521665768611924),(19,9335092931777203462169),(21,1139536064345866327),(30,1288081172622163975),(35,4612194980717128302677),(37,9076770979996205637767),(39,6896653158551950739426306333229124),(42,9445746397716005126289),(47,12101573074643205824517),(54,65287897906426778783719557),(59,14094924823110485860390),(60,1207024626471903236),(64,66498963782546636447826053),(66,5801437662678226506799820480577542),(78,8412530502476195242009),(80,12544200348019135275027),(84,117661972979867),(85,118207835963539),(94,3099161102320341663748),(95,1441184868859060241),(103,136904701141105),(115,15680241424942858838024),(116,1000287590490655056357805555744),(125,117657945956485),(129,202326246514785),(136,1337602078234935316),(138,9335174031760842088664),(143,1126021967399051411),(144,9445872500154973249752),(146,262470492037476332790977060868),(147,567633528452004671244189910801557768970260),(156,1121523314164293729),(171,154488967340064),(172,15089819494550180372486),(173,77380144848956866029813934),(174,116561924366501),(175,9335137996365679403184),(178,1098995418006528061),(182,1333121018059104264),(185,210022761750653),(188,10773132750418941878276),(189,10773348923201055662084),(190,10773348927599370608644),(195,810742502202318980),(196,117661570228358),(197,1026915284316102788),(201,1324083581899038726),(202,1324114368627269638),(204,130868175544350745624223752),(207,75264192600716641195188359),(209,77380587606848379947810983),(211,34155733378734739530481672),(212,1000345016164209719624771862536),(213,15089945617330315075628),(217,756695457309204614),(219,1531279404348096532),(223,1806001728584532012),(227,1387177408666705956),(230,1139543212379906212),(231,138555176542321),(232,102266259734690),(233,14906410425567597207584),(234,11807303344999421444116),(242,1445708812874547232),(244,98967322140813),(254,12684369973),(255,15975375790182915948558),(256,1265562078530797588),(258,153937466695705),(259,9224480056518695862439),(266,14610330271413866733609),(269,119688268305299409180672066),(283,1720442134777831503),(289,7748447747163028619411),(293,16644243489),(294,1139547061073059940),(295,9335174030110769184956),(302,8389402677),(319,3726683702385613021204),(321,566270737003108190863321081952349697998889),(322,62129319977001),(324,15385134029617613914138),(325,1135011022027194523),(328,9076897086833086128283),(329,1441184868859117585),(330,5071206585475893846513996392792251),(339,37480611392548597437677612),(342,563012082606710809),(347,64080337249461892902092932),(354,80273342496835),(357,30527885972708529082277920),(358,1139534415213011077),(359,887298196832829572),(360,896305396087570564),(361,950348591616016516),(362,124804368744580),(365,876630),(369,1878069770868924493),(371,11953940565911115702276),(373,9003002017000365596805),(376,116561924366468),(377,125358017388676),(378,125358554259588),(381,13209345994085242626116),(383,68916446482411162749247630),(385,8296352310013454361379438493581316),(386,12027736550504854511622),(388,8191327264457945718919),(391,1139537711398584407),(392,126457663250566),(396,16711442472),(402,1000289707808124489273134383136),(405,4169401061503286976544),(406,15053020595190753755202),(408,923326993851793540),(410,932334193106534532),(412,1612350795918647383),(413,986377388634980484),(414,119860593524899),(420,15385147574503235821645),(422,20737663063),(424,9445872495206566863053),(437,1153058409308528856),(438,180326282944580),(440,7748142940296344128765738736795692),(442,62128246087728),(443,62129319952471),(446,9335137992517187502225),(460,123314603042287727034376258),(464,11363577184513824161817),(468,8892339564757392293904),(473,604187283280763150677002821838),(486,10939670625),(487,981902380739747986),(494,9482761497890326970464),(498,990910679573102740),(502,9261364524272049627284),(506,1540282755714834454),(507,140754468642997),(509,8560320698775009263749),(510,12544222866021097775172),(511,1751936540138848260),(512,1720550983542923311),(513,14966907031),(515,999917878962077846),(518,4612194984565821636688),(522,119311306506264),(537,1531276106215890964),(538,270233571506176020),(544,122608030015634),(545,423371353878822932),(547,1126035163149123747),(557,262472305979671137239970709570),(581,1585320401255964704),(598,1445673074249859080),(606,1585320401457250321),(608,162730472669201),(616,42540427881791579993145869290943520917),(620,136903493181553),(623,122105677222671446645841952),(635,1062977070777794724),(638,210014909112423),(643,1612345298024448007),(647,1261030437799796756),(651,9076870068535266394263),(653,119687567112829833253822501),(666,92368641335345),(667,563010433473847383),(671,968372883112599577),(672,633901773527669425848832401540),(673,25389988159855548839403526),(674,4501514517374382506009),(680,114860497212371976095178829),(683,1711436586065633325),(684,13429734148748914294828),(685,13429788193594314162220),(686,307042076882518952194490089516),(692,9002984002601855197205),(695,3481897),(696,1080994217999302828),(697,1135039063399170220),(698,1135037413527748780),(701,1612350795918622799),(708,1031444175731146949),(713,131957436039342),(714,131407076245678),(719,11843318662559812943920),(722,633901773675279404486547243156),(725,1139528367697461300),(726,139104865919190),(727,1337586683192983560),(728,40878426359450087458638480498427609236),(730,4169401036213244305413),(741,27918311511),(742,1153060609405583580),(748,42540427931314924737030558413099532456),(762,1139500321626857493),(772,563012082741321798),(773,102770058275970783923052564),(774,15384967400829514850329),(776,15385039467769401614361),(777,175930249486361),(790,138555311210682),(796,1711436585126035509),(801,136901277679640),(805,1153060608667254972),(807,1540284404713701401),(808,7748497031952146771630088902131764),(812,136900472274968),(820,1914139247603163161),(821,77380587521266241387331744),(822,1769950938648330244),(823,74357830281905344760897734),(824,216190375977713672),(825,277330607474187983474303238160),(826,1823994134176776196),(827,3318039),(828,1842008532686258180),(830,1769972931565568044),(831,7674638263316085088398),(832,1711436584052031539),(833,3579082729299630407712),(834,136904633532440),(835,3547445),(836,4501514517374382620704),(837,3318029),(838,1531292599561445461),(839,3318031),(840,3514641),(841,609136323133350497794323972231),(842,25568968729),(843,16980549716),(846,1445673074249875464),(848,3514649),(849,3547417),(850,3189150858733708117910822758813858586238697476),(851,423371353878691860),(852,3350811),(853,3383583),(854,3547423),(856,3252517),(859,5963283469650676715358920657526789),(861,3350823),(864,1265544484197122068),(865,9187235200177556226069),(867,3547433),(868,3468379745756368805908),(869,14499618272979467206722),(870,1783483730447679532),(871,307041169819187842248950251586),(872,1819512527466643500),(873,1842030525603495980),(874,14942340130748496445506),(875,563017030878797849),(877,47833453764633),(878,15384967400829044949012),(879,4612100396326377136148),(882,2150190453584585897409895756611588),(883,3252549),(884,1441214007192395808),(885,80273342496875),(891,3547457),(892,3318085),(893,1463706163987136516),(894,3318087),(895,3318109),(897,756685010740740136),(901,1481746407194722384),(903,10920927384338228887560),(905,1026900988382969956),(906,954843394345042004),(907,250079908047615781915729231880),(908,1134987379439861884),(909,1080944183911415920),(910,963850593599782998),(911,1035908187637710950),(912,2271892347914856037619194541916176),(915,1085495069049110703),(916,2924841),(918,3481957),(920,1261030437799796758),(922,3449175),(924,3514711),(926,684627416702812184),(927,1153060609606852813),(928,32039670540121858879045636),(930,1008886589873487968),(932,810728206269186100),(937,74357940935341591244529842),(938,9445872508950864920789),(940,56630687637529),(942,193520556802080),(943,3449189),(944,508966136084504593),(947,633901773121827541579982348450),(949,3449191),(950,3481959),(951,812157582365157721746906185753),(953,307042983687519092713074475052),(958,15385039458423552778281),(960,76473745654668521815842913),(964,3481969),(965,9445872502354197463202),(966,9335137992516583030937),(968,1860053722890649650),(969,51177427936563469212387987540404125700),(970,51177427936563469212387987541813526534),(971,1139534415213011092),(972,136354073264332),(973,887298197302730884),(975,29319919505397767626555414),(976,136349710737540),(981,3137845),(982,10921553439119171199012),(989,60479649742880),(992,1603340847884836949),(993,1044962122311188646),(999,8458398706495536186236740628414484),(1000,188023401308247),(1004,66498890031626629103747220),(1005,1335320),(1008,548888),(1009,8560329705974331154566),(1016,262463237744567271133242507268),(1020,1121517267924459668),(1022,1121518367436087446),(1025,226505234128921),(1026,74357719596936201284042924),(1028,990910129817288885),(1030,22012256297),(1032,9187550532977523703905),(1034,9224493560170953719986),(1037,972895731106496665),(1038,972895731307823239),(1040,1013422626436186257),(1042,15053034108739421585474),(1046,633901773527669425848832401556),(1053,626473529050466816413817733282),(1058,1657393389933207569),(1065,279807698323486957053413761044),(1070,1035926876180766772),(1072,9335034403677772824780),(1074,1080990366486618164),(1076,77380144799411771899838671),(1078,12987985061900783452168),(1079,1481746407194632240),(1080,1337631218984419376),(1082,6973432271944817221673),(1084,136349240836228),(1086,69292256807205571728195901653097193508),(1092,279807395833728110513388732462),(1107,446468079719961639672241948649216935002116),(1113,107607384908447333017559072),(1118,18610530701354691351287750754771795977),(1123,9003024534998502375572),(1125,46525129998359798723265975957856714777),(1127,1657386790648668208),(1131,1540287703718486098),(1132,1139548160517644476),(1133,1139548160517644349),(1134,1035947775090065607),(1135,2892057),(1136,29319919527889374464344072),(1137,25636610142),(1138,1842034377115516977),(1139,114860497212369227316109380),(1140,25636356179),(1141,3416421),(1142,1032519373351505834276999733268),(1143,10920981453922841731110),(1144,28412966809682178847457300),(1145,28412966809682178847457288),(1146,9224480056518695886995),(1147,11363577188362718978073),(1148,3383639),(1149,2810185),(1150,3416445),(1151,4612194978516762591264),(1152,37783433354953239219109968),(1153,37783433354953239219109920),(1154,37783433323428041827393568),(1155,1261037034869563397),(1156,1585329197751697433),(1157,8117549265121833009292),(1158,2810137),(1159,6247244631740855176926266120110086),(1160,232759023736076107084845989908),(1161,37783433354955438108090450),(1162,77380587570808037050065044),(1163,1531274456680013844),(1164,2951794321361308139528),(1165,3383679),(1166,3137917),(1167,68725651464252),(1168,14094924821460748582982),(1169,27716862046),(1170,8744567407048492089396),(1171,139104865722574),(1172,9445872500154771898583),(1173,1612349146651205702),(1174,626465669999504546960073957460),(1175,3121473),(1176,8006643616846426308648),(1177,1589822351347335190),(1178,3137889),(1179,1724931989905735712),(1180,9335174030110970544343),(1181,9445854497302006997205),(1182,27716960350),(1183,21542944862),(1184,3121461),(1185,77379554463065167384281233),(1186,1603336998386032676),(1187,3416405),(1188,2892117),(1189,9335137996365948010692),(1190,9445854497302007029976),(1191,23690330206),(1192,3137895),(1193,3514721),(1194,8117414157133347430533),(1195,436900846270545952),(1196,270245117921886228),(1197,1130522268155822230),(1198,210015110414430),(1199,3449173),(1200,25692699239112873404039188),(1201,277332120402588641210264829996),(1202,27716730931),(1203,29319845709414273399390228),(1204,1477224662940590105),(1205,25636610158),(1206,968382232652865668),(1207,76472970819351584565772492),(1208,116562259910788),(1209,1153060608667197628),(1210,68725315600416),(1211,67077591662624),(1212,3137905),(1213,77380587498748243787415740),(1214,136905640345652),(1215,9445872508951536042172),(1216,623997044435149728809328746659),(1217,262470492037476332793191841836),(1218,1013430876867567797),(1219,9076770979996204851223),(1220,626471413245770012427306827944),(1221,9445872502353861918882),(1222,29319661219429147002175496),(1223,210014305050718),(1224,1139529467276443796),(1225,139102718173331),(1226,3416373),(1227,1153060607593439420),(1228,9445872508950931939516),(1229,1153060609002676412),(1230,633901773121827541580049457358),(1231,2793781),(1233,37782510733991986998747144),(1234,1071984270166769830),(1235,3137857),(1236,60479448154144),(1237,34155880916661280966967316),(1238,3514709),(1239,76473782561672966145056988),(1240,1153060607593250925),(1241,3383655),(1242,25636380763),(1243,25636356147),(1244,76473708756679523212951740),(1245,3481929),(1246,1531270607113969684),(1247,4612194985664729186352),(1248,508967237341282352),(1249,563012082741321776),(1250,1139548161390158005),(1251,77379554463061318557016224),(1252,2150158270771006118241827769647145),(1253,180333263233032),(1254,1585388572453380128),(1255,563012082740887584),(1256,1715904446934171668),(1257,208915598639164),(1258,4612122917624860950560),(1259,911161349783844494285801537584),(1260,1121527164602982598),(1261,16710533144),(1262,136903425425432),(1263,27716984926),(1264,270245118056071188),(1265,68725651243040),(1266,1139537711398125655),(1267,14094843747870624620612),(1268,2629929),(1269,1261090910939324424),(1270,1026939476591943827),(1271,4949474987839121394242693149343949),(1272,1010196854899879905402200621122),(1273,609133602681357510002217107588),(1274,193520556802135),(1275,23019364446),(1276,563003285574426694),(1277,1585329197751697440),(1278,3137879),(1279,1724939137335443543),(1280,309519165997544756919495245870),(1281,270245118056103968),(1282,37783433305411993916112928),(1283,3449161),(1284,3579091732649654616072),(1285,3579082725450534092808),(1286,3579091732649788833800),(1287,27917778969),(1288,13134536697924198768681),(1289,83572547723273),(1290,62128246087688),(1291,8153897773728505528328),(1292,139100905914530),(1293,623995533130310267332200071364),(1294,3449129),(1295,76473561164703735578198178),(1296,37783433305410893599178784),(1297,623994323909329235074650570885),(1298,1603349094557589540),(1299,56494725401866776300593043830074408966),(1300,1932166842198753312),(1301,2793801),(1302,193520556703769),(1303,23690428510),(1304,8188076112),(1305,15385071001765033975876),(1306,9076811516241478590614),(1307,1724931989905834064),(1308,136897586765848),(1309,9224471042172615540923),(1310,1914160141344555056),(1311,10920927384338698674214),(1312,1711436585461653596),(1313,76473634987712128990462130),(1314,1540284404713824326),(1315,3514697),(1316,16711360564),(1317,10330415389651463372805),(1318,13134568224770857803817),(1319,4501514520122959978537),(1320,37783101282034714921107488),(1321,1544788004811014176),(1322,1153058409375523029),(1323,563017030878855200),(1324,4612235516959112167456),(1325,633901773269419509667948331221),(1326,2695465),(1327,75264635322576059558822052),(1328,945861454206631246657414242398),(1329,1099005867796832419),(1330,163282174902280),(1331,9445746396616225054880),(1332,9002984003701568995476),(1333,92368640614409),(1334,9187514495383337353363),(1335,193520556802073),(1336,1531279404817883218),(1337,11363649245956354228265),(1338,40546159957512829663711936759556907028),(1339,1787965337157812228),(1340,5679589725277450111145773069705236),(1341,9187541525778134745284),(1342,270238520046780433),(1343,175930249486384),(1344,2951785314162053398536),(1345,436899744141484052),(1346,136354543149262),(1347,21476155452),(1348,563000536660877332),(1349,563000536660877337),(1350,563003285439946777),(1351,1477219165248233497),(1352,1026919676791791668),(1353,563012082740985897),(1354,15975263202941212065817),(1355,27917680672),(1356,10773389486384832880644),(1357,1477242806694625288),(1358,508960088904769561),(1359,54407860551667615931891737),(1360,1477242806694625348),(1361,114861087508179586625601596),(1362,14610298737421724516418),(1363,216195324652552200),(1364,15385147558010427047996),(1365,5192923331761757262354301878706386),(1366,12544240880417660805140),(1367,34156139337732942207516704),(1368,1477236208819634246),(1369,9335047913926496157736),(1370,1261083214357930004),(1371,18135842811238431282331656),(1372,2695449),(1373,2924873),(1375,4169401048307872243732),(1376,250089580561107947760893739028),(1377,9150584978438899777668),(1378,1481731012152557588),(1379,15385071001762416197637),(1380,500916249433740749382317311395753122725932),(1381,77380587552798587014054061),(1382,1477236207812550661),(1383,68010121075103512023670824),(1384,3449113),(1385,307042076661112988414421516332),(1386,2629913),(1387,216190375977730068),(1388,1108013067185733795),(1389,1771072099553707761684),(1390,1333091880732508185),(1391,188023401275417),(1392,1612349146651058246),(1393,15237506057473788264470),(1394,1384500),(1395,77380144799408473029337248),(1396,1914056232663285768),(1397,1121523316177813670),(1398,74357239914028594649227462),(1399,9076811514592278274246),(1400,118761685827731),(1401,136353871487108),(1402,131957435981998),(1403,3984951637364395507720),(1404,8117414164280978440340),(1405,33551491928950896100589612),(1406,31133566489221897969254408),(1407,34156213174254881670037540),(1408,1071984270167023791),(1409,616565474747797338796618096853),(1410,77380587606848379209236642),(1411,153933305774097),(1412,1612350795918647366),(1413,1657386792527913008),(1414,1612356293946564678),(1415,9445818456959042035872),(1416,9445746396066469306528),(1417,9187577559523090243800),(1418,945889562248450627204777959506),(1419,1589788262325731348),(1420,9445872513900143747260),(1421,210014305050711),(1422,1080990368634101844),(1423,1080981565830127687),(1424,13134545706773861802025),(1425,73753035317191151377784965),(1426,1477242804748099601),(1427,7382769712),(1428,1477234008655208465),(1429,4169428079251955064849),(1430,1612349146651205670),(1431,131951059410985),(1432,74357940935336641697374386),(1433,1477242806694608904),(1434,616566985794377865346520776836),(1435,75264487748623469882228902),(1436,1108013067185864867),(1437,68725315878934),(1438,1080961229026295973),(1439,8855121781692070961176),(1440,495452590437023782),(1441,9003024536647971258564),(1442,180326148710470),(1444,25636610135),(1445,9261364533069014925476),(1446,77380587570812985120686244),(1447,1135032458745126981),(1448,594274089346039146732810502280),(1449,27808430103891370167140360),(1450,269902968640626434002379194434),(1451,15384967400829514850324),(1452,262468981064678267939490701316),(1453,138001461330070),(1454,76473745654667421699965096),(1455,3023129),(1456,70126147164368727669645445),(1457,22541666254865),(1458,53332421550112),(1459,1261054627055607827),(1460,1531277205727518788),(1461,3579091739247865233428),(1462,2515298597341762042045660530327618),(1463,13208332681418425835527),(1464,1080995314088083621),(1465,9445872508950931792053),(1466,15034212557),(1467,307041169708493863709275947074),(1468,73752887684684622807072900),(1469,1333091880732491801),(1470,1139529467276443829),(1471,4612194980716322430993),(1472,12101519022650443505689),(1473,25636380731),(1474,119996218156275477900427289),(1475,76473561133181838802059428),(1476,3137817),(1477,1724930336477102102),(1478,12987070831176964505632),(1479,1711436585461653564),(1480,25703186464),(1481,216195323780055057),(1483,208915598639163),(1484,1720550987703746607),(1485,40545916533931333262759113591248592904),(1486,1026940575633997924),(1487,1139543212245418147),(1488,633901773527669425848832401617),(1489,13134568224769045602309),(1490,8486258940772507901992),(1491,238052656504864),(1492,14021056788617746849869),(1493,1873523836016951321),(1494,6510051381),(1495,14647097636781151133702),(1496,13209309965288424726560),(1497,10330559509787811454981),(1498,108211847827261846859669536),(1499,1603340847884836932),(1500,32038674249289998237229062),(1501,1153060608063275196),(1502,1607818055877165076),(1503,25636462686),(1504,633901773859782885566607753384),(1505,1603340847750348851),(1506,1477224662806372377),(1507,9003002018100078477460),(1508,139103053307988),(1509,21476384800),(1510,123615875086324775648419849),(1511,106389973568538350619058208),(1512,1477234009393643528),(1513,25389877416324768745963524),(1514,108312969494662),(1515,175930249535520),(1516,9002826357370356473877),(1517,10920927381589449711621),(1518,67076518019104),(1519,26296092093637178211598355),(1520,14508622630536774728974344),(1521,14094897793815267631136),(1522,123314344747336099095494722),(1523,972895727079120967),(1524,25636487227),(1525,29058531360),(1526,13134545706772720951337),(1527,2271899778577775274351287710793772),(1528,76473819383094722090934476),(1529,6003845802397697481859374094794756),(1530,1589788262325731336),(1531,1531274456545263635),(1532,1819512527466668073),(1533,77380587629359780612186300),(1534,995413179688255574),(1535,981902380337037398),(1536,4612122919274463854624),(1537,563003285909766176),(1538,10330568516987066195975),(1539,604183655986736918782690312340),(1540,14942340134597927993410),(1541,14610298741271156064322),(1542,9335137992514435580052),(1543,180333262176264),(1544,1139543212245655733),(1545,1139547611097309365),(1546,12987070831177568526368),(1547,29319919473846178935898120),(1548,9076770979996205047879),(1549,7859209291242790887558),(1550,209460992016416),(1551,176480005791847),(1552,9335151479123860553876),(1553,126457864577158),(1554,29319919527918515347783700),(1555,9335174032859749687509),(1556,69823657410009289765077124),(1557,4501501003276764282912),(1558,8117490733720645304465),(1560,175929444237353),(1561,131957436063918),(1562,15053002578593220976646),(1563,12987985061900917964832),(1564,9002970478057132277924),(1565,22079209504),(1566,130307430326404),(1567,69518621680665626153853015),(1568,62129319837763),(1569,1585320400517718048),(1570,1711436586065690677),(1571,40546017948455235769150623125876261015),(1572,9187451443338951557268),(1573,77380587629366377950486741),(1574,9445872513900143747292),(1575,42540427933790804778730351012907417797),(1576,12544240880417660805145),(1577,34155733257130951447838728),(1579,12544168821173281521669),(1580,27716673558),(1581,9076798002144061571225),(1582,62125158637588),(1583,609136020532996765652402487430),(1584,633901773527669423098173849748),(1585,210014305050721),(1586,227056735281249),(1587,4169428084752466444320),(1588,34156213124709237045723168),(1589,30528956027997586645581844),(1590,65894242622850078675615876),(1591,73753367372096930460377261),(1592,11363649242107861958661),(1593,193520556761168),(1594,1013428677709955220),(1595,1121526065091354820),(1596,9076770979996407218326),(1597,1121523316177813639),(1598,10920936384940078211079),(1599,8276094665860639745236720700375072),(1600,549492487162134560),(1601,1121527164602982497),(1602,1720437186371412047),(1603,56826646987983072070380302455355416580),(1604,4169428079254102523912),(1605,9445872506202488479932),(1607,107606942218116409841975316),(1608,1603340847884836900),(1609,4612122917624860639254),(1610,1535760461839237140),(1611,563012082606710825),(1612,9003002018649834406021),(1613,9187469459386929922181),(1614,27808430103891370167156756),(1615,136349105725449),(1616,180327491051587),(1617,8302034753247350751377),(1618,423386195876323335),(1619,8523368657784919343254),(1620,77380587629359780612186260),(1622,5192923324204900924556801046257813),(1623,9335065929974743187604),(1624,238048294338592),(1627,9076770979996205965462),(1628,140754468692149),(1629,9482766001496598986958),(1630,27917778976),(1631,36875853429412795251048468),(1632,609134207402535274839065378966),(1634,9445854496202495418584),(1636,9335174021313602404500),(1637,9002984002601856114836),(1638,1771072098453726330897),(1639,175924612169745),(1641,9445854496203099398360),(1642,124834577819939200553312288),(1643,21475229721),(1644,9076798002144061571207),(1645,1121518367436087431),(1646,9187577559523157352663),(1647,9335137996365948010660),(1648,604184865318429938479590047876),(1649,1153060606586691772),(1650,175925014896672),(1651,1603411766384828452),(1652,1139543212782297220),(1653,188022998622275),(1654,1139529467276443801),(1655,139102651064473),(1656,139105066508434),(1657,1139548158973935725),(1658,1130525566757953671),(1659,21475328025),(1660,9445854485756329459865),(1661,9003002018649833898131),(1662,121510263562405),(1664,62129319977047),(1666,202317723713553),(1667,1135039063399170237),(1669,1657386792661942313),(1670,14906410421716085186592),(1671,495449291633590304),(1672,1121517267924459673),(1673,8892253978219376681096),(1674,1540278906014343187),(1675,9335151498367663227076),(1676,1062977070777794597),(1677,77380144848956864486310063),(1678,609136020754362200886062203014),(1680,9076798003793396162710),(1681,1010193228122421061514877747227),(1682,67798376576657329583401236832008650818),(1683,9335137994716412084412),(1684,968378385436033174),(1685,1540287703248216083),(1686,7859123705255805616180),(1688,9335065929974743187652),(1689,990911778010693765),(1690,32040297616812779986280454),(1691,1441220606745288729),(1692,981901280825409620),(1693,30528992813381748808515604),(1694,131957436039345),(1695,508945242477723665),(1696,131406002446470),(1697,28412966877236173258014740),(1699,887308094182588581),(1700,604185167070210948325298184340),(1701,8892168410377017901201),(1703,4612181467719021535264),(1704,2150175605558518084890695901233196),(1705,15385147560759206117436),(1706,981897982155882520),(1707,959366236768223379),(1708,76473413523137769741950997),(1709,1013431976379072665),(1710,138551150149807),(1711,125358352932996),(1713,68725315903510),(1714,4169401060404446363656),(1715,6490650879656382460319024048816132),(1716,1477228511097069575),(1717,9076770979996205891737),(1718,1603336999258464292),(1719,10330415394599735599109),(1720,1540282755445891091),(1722,1540287703248683030),(1724,15089733919008555704326),(1725,9003056068993060839629),(1726,10330361346455935025169),(1727,901327947572999531092253442116),(1728,1261061224729354260),(1729,9335097462319832539309),(1730,12101528030948404568089),(1731,73753035317191154599231637),(1732,1720497661390233703),(1733,9335178535360133865660),(1734,1720443784515035223),(1736,9445818456959444689056),(1737,27716804695),(1738,1139534415213011140),(1739,1153060607592603709),(1740,7584145495),(1741,1720513061935964326),(1742,15089828501747556081668),(1743,61147003104702565368812895754579968066),(1744,36876406926330942429200416),(1745,1711436586065559597),(1747,68010268698602297355346065),(1748,1153058409375604949),(1749,77380587570812985120424005),(1750,25568968752),(1751,122406174444903459155230726),(1753,1022438075987951764),(1754,10920981420936351916049),(1755,1585320401457225760),(1756,7859069662060277170216),(1757,1121515609998917656),(1758,136349710721158),(1759,73753182891143744342892677),(1760,12876304794493026664514),(1761,2515281262251981731508037960171586),(1762,1071984270166769815),(1763,262463237744553761983627837444),(1765,8412679160296561352741),(1767,8117549280517546090629),(1768,8892402627796626940069),(1769,34155733464315227883773977),(1770,1657386792662081584),(1772,1008926177124515936),(1774,1139532215585275928),(1776,122060287959187),(1779,1067474069577007252),(1781,2150175607069896720337864199553028),(1782,13503521126143398363185),(1785,13134536681430517702697),(1786,1153060608667295932),(1787,9076870067985174806567),(1789,10920927384338698674184),(1790,1711436585125765173),(1791,210015110439015),(1793,945823973447362953717261746220),(1794,10330559516384411435016),(1795,193520556802128),(1799,33249260383959851418828825),(1800,1153060608667254845),(1801,11363505130768278126597),(1802,1337602078235050020),(1805,117661570228375),(1806,116561924366485),(1807,13577366650333441073200),(1808,604186074354943536044875022504),(1809,1720443784716410974),(1810,175928370397209),(1812,7342619381939397869702),(1813,9187491977934352736390),(1815,1842030525804879918),(1818,2150190453584401461496005454520324),(1819,1711436585126027349),(1820,262472608284849956897687650308),(1822,436875554885779481),(1825,12986944723789992796192),(1826,14094924823110485860422),(1827,1720571877821046854),(1829,1860048775423967270),(1830,13135613059886018633764),(1833,14094852772111974023247),(1834,1567320846489067599),(1835,89471357796387604540751878),(1839,1711436585125773371),(1840,1324114368560160774),(1842,1333127614860410888),(1843,1387164214124453908),(1847,9076843046387410583687),(1849,138550612819992),(1851,1387137825308483604),(1852,15053097165180512075842),(1854,10920963408737201324040),(1855,210014304976943),(1856,1139536064882180192),(1857,684626311486185496),(1858,9003096605238333579460),(1859,626467786025566774630070681732),(1860,981897982156111924),(1861,1657386792527724585),(1862,1135026966690889852),(1863,1035947774888738918),(1865,981897982156013608),(1867,114859316620739711664037924),(1868,1819512527668027438),(1869,8264952076524132671509),(1870,9335137996365947764900),(1871,8855247886883912065045),(1872,8412399899736201928725),(1875,92369244815400),(1878,6641507992001781465140),(1880,15089819494548301324294),(1881,210014909112367),(1882,27917778992),(1883,202317723697199),(1884,309517049565681176276105658421),(1890,68725315903513),(1892,74357830281905344559308966),(1893,9335065932723052249140),(1894,1117016417277452433),(1895,783720904035360915),(1896,76473450434699700238286993),(1900,121510263562372),(1903,73753035317191154599231620),(1905,3023169),(1909,1657386792527716400),(1911,5111771407403501709985383521550468),(1913,1261055726097432583),(1914,2535563671855448907461402672087084),(1916,9150148068793314353205),(1917,1135000021944164437),(1918,8892344070006422151300),(1919,77380144799410672119685280),(1920,270233571506159624),(1922,1121524411662205030),(1924,762659319474213650280250245124),(1925,1139547060267884750),(1926,2150175606465360032561456377667590),(1927,42540245369819033059736523455644205224),(1928,990879888884990013),(1929,202863922249760),(1930,11342110805),(1937,75264487784653366614147207),(1938,1914091971422199856),(1939,30528513261094473547677716),(1940,30528513261094473681936404),(1941,1121523316176773159),(1944,32039855016569794759639046),(1945,1139548161390158012),(1947,3579091732647842619412),(1949,9445872510600199495868),(1952,1044962122512343215),(1953,74357793388417197140197542),(1954,139104865919076),(1960,4169401061502011777044),(1961,423381798903734304),(1963,1139544861982810300),(1964,1153058410180968664),(1966,1657454962584191017),(1967,62129789739049),(1968,28723593303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c2fa829712b1 0x88426c8807039e 0x24007874902e2 0x15246fa450b8026) (w 0x884285857910a6 0x203c32e80cf0e3e 0x201c3ed85f5079a 0x1c4c3a481cf09b2)) (q (w 0xc6400780090026 0x16744bc84fc8633 0x192c30d85490af2 0x884067871f1e66) (w 0x186418c852f0e06 0xc38e84170bfe 0x17a432e84d9100e 0x11ec00780090026))) (q (q (w 0x142e0e783cd101e 0x134c27d83530679 0x240aa82b714ce 0x1e520b3c16702c2) (w 0x1a6c0b5818f132a 0x2c1c6668adb0086 0x59c00b814b1a7e 0x88423d850b052e)) (q (w 0x14bc381823900ea 0x70c2cb87490632 0x3f440c88010392 0x1f6c2fa80cf0e3e) (w 0x105c2ff86191252 0x136440380030e3a 0x197400780130012 0x73c2f483cd101e)))) (q (q (q (w 0xcbc2c9401784ee 0x128c23284cc80eb 0x59e47e8b8e819f 0x70e112814b0585) (w 0x26120e7c14b1af9 0x10442a0431988ea 0x13664d884e2879b 0x4c004801710f1)) (q (w 0x105c2024017801e 0x147438f450b8bfe 0x17be2ff88788a8f 0x355420c80f50816) (w 0xcd4168833b0286 0x17d600b82d30662 0xcec2fa81491bb1 0x17d600b8331066a))) (q (q (w 0x14a43898b810e05 0x1c7c2bb881113b2 0x246c503898f0cae 0xe6c25b874b0e9e) (w 0x129c4f984130e2a 0xcec16a84ab092e 0x17d400b833505a2 0x15e42a3467b8bfe)) (q (w 0x1c0c11089a90aee 0x17d416a827b04de 0x12142ff84170816 0x5c16882d30a16) (w 0x17d618984e28a8f 0xcec33d85471bb1 0x151e00b8331066a 0x21e22a8c4570aa1))))) (q (q (q (q (w 0x106c43c45478a8e 0xcd419885471aaa 0x35aa33dc0170676 0x151c6aa82d305a2) (w 0x5c19d83350662 0x19d22a3c5ef0cf6 0x164a2f7c0b1016e 0x82628c85130412)) (q (w 0x151233dc4131891 0x19c70245458736 0x20062f68b428e1b 0x202e2fe85290411) (w 0xcd416882d50b2e 0x151c5ff8c3f002e 0x5c19d8331066a 0x152c63b8b9c9027))) (q (q (w 0x36645ff48198a92 0xcec19883350a8e 0x79c57c4899802e 0x1c0a0f3cde709f6) (w 0xc38c8c971e2a 0xcc419a854717fe 0x9dc3a480170676 0x17ac2908a1a92b3)) (q (w 0x226438f8959173a 0xc16782d50b2e 0xcc419a854717fe 0x1c7a44cc0170676) (w 0x1074698480b9016 0x107440049599bb2 0x15e429b8dd912f3 0x151c5ff82d3059e)))) (q (q (q (w 0x5c19d8331066a 0x202c38c88990e2a 0xcd416882d50b2e 0x204c4ac480b802e) (w 0xcd4167833b1016 0x1c5400b82d30662 0xb3c4bc480b9132 0x226438a801705a6)) (q (w 0x112430b83e29027 0x1c6430e88191202 0x17f410485210056 0x165c680848f0e3e) (w 0xb4c16882cf05aa 0x202c44c87150bda 0x37641cd854717fe 0xcec19883351026))) (q (q (w 0x31d230bc879002e 0x129466c480b883e 0x20662518cd89027 0x25d244cc14712e9) (w 0x111400a49018286 0x256626d83070bce 0x150e08585430219 0x26166ab83c70521)) (q (w 0x19c34f822115d1 0x268628f820511a2 0x20fc17b86db1139 0x6e410889749363) (w 0x23543f1819b0092 0x50c07e84db061e 0x9ce4d88273113a 0x9cc29186db107d)))))) (q (q (q (q (q (w 0x5f2139c2f7113a 0x19d435786b91cc2 0xfc01080df07fe 0x2b740d8810d0216) (w 0x19b21ffc22100ce 0x1a04539466d815e 0xa4a340c99511fa 0x23f474b4293829e)) (q (w 0x51c16146af932a 0x135c5da46b9843e 0x1074654882c8fc7 0xd646278618905b) (w 0xf9448a85db0bbe 0xf5248ac5f307ce 0x25164a388eb128a 0x12e22d7c5af0361))) (q (q (w 0xc1c337497588aa 0x7840f5815a8cdf 0x8846ea415b8382 0x27666a483e89363) (w 0x27ce0a682a1156d 0x23e04c837f011d 0x280a1bfc56109e5 0x7941494a038542)) (q (w 0x88453f41e5873a 0x12341c6879e8527 0x29fe1e1867a94e7 0xf0c01a80310cf5) (w 0x144c1c284048cf7 0xe142034abd8c06 0xfc0854ae98706 0x11b4005403f80ae)))) (q (q (q (w 0xc1c5764af988fe 0x135c69d4aed8c06 0x2d1e2388efe9687 0xa2e097828b026d) (w 0x2d0a173c34105cd 0x4a44e34b4382e2 0x30f465784730c96 0x36544b7834f059a)) (q (w 0x25be1e186070816 0xf6414b85c509b1 0x13664a388eb0c1a 0x34824e3c38f16d9) (w 0x19842644b6d8946 0x136c52f4b95874a 0x11b41f34a5f8bd6 0x30be06683e697ff))) (q (q (w 0x1766295865b0bb1 0x3d12405c0cd1015 0x246c58a4c3f8bd2 0x51c6674b1591f2) (w 0x339460486d0989f 0x30062478c008da3 0x12dc46fc8df0e61 0x31d62328e8898ab)) (q (w 0x3a223b0c7610f7d 0x101a646c3ad074e 0x299c264810f06f2 0x11e4040410f894a) (w 0x83c04440818666 0x32ce23c8e889957 0x213a44cc21f1131 0x11bc74446098c12))))) (q (q (q (q (w 0x13f417b8b0c996b 0x12144d9891b080e 0x2c3616089a90dda 0x2fa42ce818f1111) (w 0x26cc48d8789165a 0x1bb4379849b0942 0x8840a182c11352 0x21544328f5e9987)) (q (w 0x196c2408bc0998f 0xac4be8d0110aa 0x333e42c83ef0b56 0x333c4278a49061d) (w 0x1eea667c27b10b2 0x1f7a668c39b029a 0xbdc48c4cff99de 0x17fc3fe840501b6))) (q (q (w 0x2832681c3c30826 0x340c2428c55130e 0xf0c03388550736 0x17fc13d88290826) (w 0x26c2684cccf1092 0x2cca68fc85510ca 0x21445488a7116b2 0x33fa02fc84d00be)) (q (w 0x17c5acc8471a12 0x281c641884d0a9a 0x1d3c2bb857f128e 0x12e46348aaf0e9a) (w 0x20a4667884910b2 0x52442a839b04f6 0x9ec41488550442 0xf4c01f854280bf)))) (q (q (q (w 0x5345e2810d15ba 0xe6c42187df00ce 0x1b1c35188290442 0x2abe3c38a070f1e) (w 0x20a41cd8d0b04fa 0x1641824cff84f6 0x1c041cd8ab11666 0x112c2288a910d96)) (q (w 0x2d6442688511086 0x15fc64181491876 0x216402f8cff0aee 0x88427f8ccf1092) (w 0x17e13d882910aa 0x6342718729035d 0x26942a484d50422 0x14942d988110b76))) (q (q (w 0x2c142418cb48d97 0x1ca63ff858b0b1a 0x26941c58a170345 0x68e292865b0d96) (w 0x152437b8bcb0c8d 0xbdc5478af70e22 0x211c4268a910346 0x9ec41480670826)) (q (w 0x45420d87df029a 0x1ca440884d50bba 0x17c292897d0cb6 0x320c42c8ccf1092) (w 0x25f402f865b0e52 0x31943c1405f90b2 0x157c49281a39a3e 0x213c42c827b1052))))))) (q (q (q (q (q (q (w 0x31a2365c4dd00be 0x8842bc8d1f155e 0x20a442785970736 0x3a22394c7df029a) (w 0x1efc237822d1a36 0x286422481e50906 0x93c5ae852b052e 0x1f7c0a6872910aa)) (q (w 0x20a43ff84130836 0x2164667884904f6 0x331a0f2c6cb00be 0x20a44be81e50bb2) (w 0x79602f885904f6 0x79432d81a310a9 0x20a402f884f10b2 0x292439441a384f6))) (q (q (w 0x79613d805f10aa 0x1f043f188b30ee5 0x26cc3a8816d16d2 0x26ec363894711d6) (w 0x135c38887090e0e 0x23ac6bf81b6845b 0x3ac4086869b128e 0x176636a832d0eee)) (q (w 0x1764245894916d1 0x2a3c1c683950602 0x534116c22d0ede 0x211c3ef8a9100ce) (w 0x214442184130836 0x17c4278ccf1092 0x68c426827b1052 0x8b22ecc1e50b2e)))) (q (q (q (w 0x214442183d11522 0x5344148067109a 0x256c334869e845b 0x2b416b896d021a) (w 0x1fe41f18c991556 0x8b442383c30902 0x25f43ff8067029a 0x17c427827b1052)) (q (w 0x176432d85970346 0x2164667884903ca 0x3bfc744405f93b6 0x68e4948ae71d96) (w 0x7961d283ab1d11 0xc4456889eb12b5 0xbd415d80050de2 0x4ac3df8361043e))) (q (q (w 0x26bc325829702aa 0x13242528e890aca 0x68c0a081e508f6 0x105c49486190a66) (w 0x25f41e885ab0bfe 0x137427f88590cba 0x9f43ef8067034a 0x1d220d1c05f1096)) (q (w 0x25bc16680f901ee 0x211c015841d1092 0x212c32e81a50346 0x68e26e885900be) (w 0x8b632e82cd0799 0x68c15dc27b1051 0x1efc1128b2a8347 0x121409084c9191a))))) (q (q (q (q (w 0x11cc625885506ee 0x197442485ab083a 0x212c13e87df10b2 0xf360d1884d00be) (w 0x13a2ecc9290ecd 0x342c2e283130716 0x1e3c2828509090a 0x1b1c4a389b31c96)) (q (w 0x88456e86bf0d7a 0x1a7c51e8b4c809f 0x19a65f0810d02d2 0x2a640ed8f130b39) (w 0x36c586417d82fa 0x17bc359817d0b5e 0x13f20bec2210cd2 0xa5c16186ed1236))) (q (q (w 0x13ac322864b0c36 0x2eca0bec22102fa 0x11ec0a1817d02ae 0x2154421804f0322) (w 0x19c27f852b10ca 0x176442387df1052 0x105c4be86190a5e 0x68c42683cd0bfe)) (q (w 0x17c425827d0cba 0x1ba2027c7ff10b2 0x49c37a85491c22 0x49e086869b0d42) (w 0x31842a481550ec1 0x134a0abc8550c96 0xe2c3df817d82aa 0x1bc4503876f164a)))) (q (q (q (w 0x2b40ab82970586 0x213442a847b024e 0x20a403388471522 0x8843ef81430fbe) (w 0x215411685291052 0x105c08a836b198a 0x13c427830f1092 0x17c425827d0cba)) (q (w 0x3232027c85912fa 0x17e26684d30946 0x17c23489431965 0x49e3df805f82aa) (w 0xc3430b415796fe 0x32644b680c50816 0xf0c23a88010ff2 0x6942998157108e))) (q (q (w 0x17fc13e87df0ffe 0x183c027884d0b2e 0x2edc16b88008347 0x211c3c283c311d6) (w 0x9f43ef8b7f108a 0x213c093804f0a96 0x21340d188290a52 0x29540ab8846824f)) (q (w 0x1f7c027884d024e 0x52c4e7412784fa 0x20a4110805f0f7e 0xdac30c884f0a5e) (w 0x1f7c02781270bd6 0x142a093c5ff04fa 0xf2440c84c91846 0x371a0abc5ff08d2)))))) (q (q (q (q (q (w 0x368c5cb80b701c2 0x211c583810b16ce 0x794264844908ea 0x194c242858502ae) (w 0x246c47e8ad111c6 0xb0437686ef0de2 0x13c42888430c3a 0x17c3df80630296)) (q (w 0x55e427827d0fbe 0x2a4408589870639 0x1bc44238a0715a2 0x334c16085d30bda) (w 0x52c2ff815706d6 0x1f7c02f87bf00c6 0x87c15d415784fa 0x215402f87bf02ae))) (q (q (w 0x50c5f5405f824e 0x8840a189ce824f 0x213c13e87df009e 0xc0418e41579052) (w 0x1d7c2fa892a8347 0x135c3ce87a31366 0x1d2c48d865083b7 0x114c02384b1109a)) (q (w 0x11e1cd804f0c3a 0x20720f2c05d0641 0x2a414843cd861a 0x340c5c6884688d3) (w 0x315435184850eae 0x13ae02780670e62 0x13aa2ecc52b0c31 0x11c42344eb8736)))) (q (q (q (w 0x17dc4f78e88808f 0x183e301866e8beb 0x19462c485611d09 0x3ab2334cb170971) (w 0x2db440c83e71932 0xf0c57685f508ca 0x17d620886030bee 0x32aa0c9c03f0325)) (q (w 0x15c53b466f8712 0x17dc17946cb80ba 0x1d863038c5a8e53 0x17fc20983c30809) (w 0x30142a18bc48ecf 0x18741a4454380ce 0x26cc48d8e448693 0x169c324476f8af2))) (q (q (w 0x125c32b47778c9a 0x101417b85028fc7 0xff2400c3b70b8a 0x147c30743fd85b2) (w 0xc8401d83048c1f 0xe3425848658636 0x1d041ea44b18926 0xc346534925816e)) (q (w 0xbdc2428a0c9293 0x215a4b7c40b0812 0x1824426497d84fa 0x13ac414852f0a52) (w 0x53452a804f10aa 0x1d9c17b897d0fbe 0x277a275c7fd01b6 0x20a43988699092e))))) (q (q (q (q (w 0x1ff406d84eb0a62 0x212c0a68a55009e 0x13ae4be87df00be 0x182630e893d0d31) (w 0x32dc1f38437180d 0x1cc408680db015a 0x14ac41480670c12 0x17b402783c30a62)) (q (w 0x212c0a68a550bfe 0x12144be87df00be 0x1874344460989d6 0x1d42344c14d009e) (w 0xe6c03384b701ce 0x14a41b58829109a 0x182442a8689109e 0x212c0a684eb090a))) (q (q (w 0x25f43ef8a5500be 0x211401b808489d7 0x1e242a381190d1e 0x160409983250d56) (w 0x1bb437980c50afe 0x26a414b82a30536 0x20a41108a5719ae 0x21342a5861d10a2)) (q (w 0x1f7c0a1804f0bea 0xf8c1ad827b12fa 0x13147448c071936 0x17b424284a30976) (w 0x19942fa83c315da 0x13c42a862f09d6 0xbcc0518330810b 0x4661e18c9b0ff2)))) (q (q (q (w 0x311c08c835718e9 0x2142858cdb0ffa 0xf0c3ff85f515da 0x18bc27586650bda) (w 0x9ec0ab4085809e 0xbca042c08510aa 0x326c1f1811996ea 0x17b41e184b50892)) (q (w 0x1f7c4258485029a 0x13c30e8a2f12fa 0x121427580850cc2 0xd5e0698d2c864b) (w 0x1ac42738a8f02f1 0xa6c36688eb140e 0x77c2c2874d0e9e 0x240c61584b5140a))) (q (q (w 0x125c26b814d0c3a 0x13c4288b790032 0x13ac04286611096 0xbdc426897d0fbe) (w 0xf9c22483e905ae 0x1d9c42783c30bda 0xc9466d8357064a 0x1ff405182d082f3)) (q (w 0xaea192c76719b6 0x1d5c351810d00ce 0xd5a25dc14d096a 0x12ec24284c599b6) (w 0x212c4be87df015a 0x112427580850cc2 0x1ffc4b687fc8a53 0x17d42428c808beb)))))))) (q (q (q (q (q (q (q (w 0x112429483e905de 0x534027861d0786 0x198442581790bda 0x25f43ef84eb010a) (w 0x37402e86a482f3 0x33dc083810d03ae 0x1a8c3568bd719ae 0xd5c3db80370dee)) (q (w 0x121425d844d0caa 0x326c3fc8325015a 0x1ffc428884302f2 0x534027861d0786) (w 0x13ac04286611096 0x4620bcc97d0fbe 0x17fc186804b15d6 0x17b41e183e31936))) (q (q (w 0x5e4275866106ae 0x112425d404b810a 0x25f43ef84850096 0x21427586611096) (w 0x3a22025c4c5015a 0x1d9c18381d788da 0xe042c58dc486af 0xd5c21b8e89196e)) (q (w 0x14940258ccb07ce 0x17b42ff808502f2 0x215a025c8570786 0x2f1a025c04b0826) (w 0x1fe2042c5f705de 0xf0c2098c9b064a 0xd5e1c68c4282f3 0x164a105c20b0111)))) (q (q (q (w 0x3240404437841a 0xbc2040c153000e 0x323a017c02f06b6 0x23ac4a382dd0a96) (w 0x7ec1c789828977 0x88456e8bc50b3a 0x263c4a88b08898b 0x14a605a866c89d7)) (q (w 0x1c522fac48f19a9 0x21fa078c0f101da 0x15dc6fb40238046 0x18261108d0b035e) (w 0x19b606e80e114ed 0xf642e485c51a75 0x118c193845c8d13 0x11761378242864f))) (q (q (w 0x2c04106c20d04e1 0x1f0a231c605033a 0xf2c00684db1a82 0xa5412f8ede8d1f) (w 0x177c00385f909b6 0x145214ac3cb078e 0x181414a826b0d1e 0x3dc0c4426b89b6)) (q (w 0x14541388383052b 0x179c147800d0f86 0x181426d824104d6 0x98c6c3468f8bf2) (w 0xa44347845d018e 0x17e426d860504d6 0x7b4061826484d7 0x6740e8818309ea))))) (q (q (q (q (w 0x4c2fc824109b6 0x158c21b445d84d6 0x9c40e8826309ea 0x17e412080a308c6) (w 0x1f0c1c1826b0026 0x181426d845d0a2a 0x13d40f682648147 0x22720f6c5f90306)) (q (w 0x1a3e44688ab13f2 0x2352352cb491121 0xa54231468f8d1e 0xe0c05181ed03a2) (w 0x9ac22e87c30a2a 0x136c302800d0026 0xf3c59840a38482 0x158c19b826503a2))) (q (q (w 0x61427a81891b0e 0x13ca135c5f9000a 0x157c41d87771db2 0xc2c23185930566) (w 0x6843e18515009a 0x360c2fc82410c0a 0xc38e429589b6 0xa5605182950e2a)) (q (w 0xa540c28d871841 0xa562fc824109b6 0x58400b81cd103d 0x38c739430b852a) (w 0x1176185868e8707 0x1f943f481491a9d 0x22741c183f101c6 0xe0e22e830b04ea)))) (q (q (q (w 0x179c1db8b3b11a9 0x99444e81d1051a 0x21e40c28d8703da 0x2b640ce81a10706) (w 0x181422e82f70a32 0x28c2fc824109b6 0xaac0e8430b8616 0xbb40f682650ae6)) (q (w 0x9ac27c84f51b0e 0x58c0d082d1030a 0x181428a85131602 0x28c2fc824109b6) (w 0x60c6c381ec82c7 0x7b62fc824109b6 0x13cc2d385a90991 0x10f421c833305e2))) (q (q (w 0xc2c14785e7079e 0x9dc13a8271084e 0x6843e1804d15ea 0x17e412084db0c0a) (w 0x9ae0b185770146 0x9ac1c1c27710f1 0x9ae0f681d10146 0x2c21e84390991)) (q (w 0x162c2d385a90bce 0xc2c2138573051a 0x361c13b82ed04ca 0x9d40c284f909ea) (w 0x136c30281d104d6 0x58c2bb85f90482 0x1f0a135c1ed052a 0x6742c884631c36)))))) (q (q (q (q (q (w 0x58c12084db04d6 0x9ae13b882282c7 0x17e4637416382c6 0x16241bf8010852b) (w 0x9c414785e7078a 0x9042888189009a 0x1c9c14a81d10bf2 0x18140b18b3909b6)) (q (w 0x61443c428f8b16 0xfec16742958342 0x9dc14a430b89f2 0xa3c28c81a10616) (w 0x2ce426d85f90146 0xc2a147c60502c6 0x144c0d082d1030a 0x28c2fc84db0a2a))) (q (q (w 0xa5630281631672 0x6141bfc6170e35 0x2bd21fdc5f90616 0x6843e1804d08c6) (w 0x28c12084db07f6 0xa5430281631672 0xe0a0b1c295051e 0x28c185828f830a)) (q (w 0x9ae13585f909b6 0xa56302830d1cdd 0x2c155858b0ae5 0x2f54176826509ea) (w 0x17e426d82cf0066 0xc2c14784f88617 0x6740f681d10ea6 0x181428c851315b2)))) (q (q (q (w 0x9ac05185f90482 0xa3e26d8163052a 0x674764863f0ae5 0x1d4c1e481d10bce) (w 0x361c17682650016 0xb440c284f909ea 0x17e4120860503da 0x136c14a826b0146)) (q (w 0x28e0b1828f060e 0x240b08a6319c1 0x58c14a826b0146 0x207a051c5f909b6) (w 0x98c0554017802e 0x147c29088d08157 0xf2452141618146 0x2c1768b8682c7))) (q (q (w 0x1c420f6c5f9030a 0x884033831d024e 0x49e16b87f5107e 0x335c131c9e916f5) (w 0x5a43fa883f0442 0x15ac09384fb04d7 0x7b42a3801504ea 0x90426d860502c6)) (q (w 0xbdc29185210bf2 0x584183830d0146 0x73c5ec81c2824f 0x1a8c36381b102d2) (w 0xe7c18f87110dee 0x1fd441f8c9f0446 0x17e40f6c7d50482 0x28c17b85230a42))))) (q (q (q (q (w 0x179c08e862c851f 0x3dc1e580c30486 0x17e412084db0c0a 0x20fc54e88aa8487) (w 0xccc09188210fea 0x61406882650552 0x904147824305a2 0x5c29185210bf2)) (q (w 0xc3405182f70a3e 0x48e0b081270666 0x10ac097815503d9 0x1ba20f6c26d0812) (w 0x20fc03382438d3a 0x36c09781410fea 0x10fc14b81ed04e2 0x179c13284450876))) (q (q (w 0x13ec1e4802f0066 0x136c30281850016 0x148c29085f90482 0xc1c051850d05ee) (w 0x13ea019c12302c2 0xbc41e589590156 0x136c30280330a8e 0x58418685f90482)) (q (w 0x30c71440338246 0xcc2768d0704ca 0x5c2fc82410246 0x49c18680a30a3e) (w 0x268441f403384ea 0x148c290889d0fea 0x148413987f48157 0x28c019812384ea)))) (q (q (q (w 0x2ae0b480aa824f 0xcc0518275024e 0x97c09180a28067 0x13bc46384288247) (w 0x2aa093c26513b2 0x48c61c80a304ea 0x48e2fc80330482 0x36fc21d835d0015)) (q (w 0xfaa0b0c5f9010a 0x355c4ac82e908fe 0x179c0b082d101ee 0xc3418383c31836) (w 0x136c30280330246 0x147c00b85f90482 0x11f431640338146 0x11141e182e907d6))) (q (q (w 0x15b424089b88247 0xe14402862d056a 0x11142088123002a 0x355c4c28af1081e) (w 0x28c290851f01ee 0x9041e185e70066 0x48e2fc860509b6 0x341a0b0c5470e35)) (q (w 0x36fc132863d06ba 0x6162fc8085030a 0x14746948385086d 0x181407c81a1081e) (w 0x61606b818483db 0x6140b080c70245 0x18141e185e703da 0x147c2fc824109b6))))))) (q (q (q (q (q (q (w 0x992091c0330146 0x5862fc81830562 0x744402819d0419 0x147c00b82410c0a) (w 0x18b20c2c0330146 0x2614222818502c2 0x23d406382411aae 0x7b626d86050bf2)) (q (w 0x23443748ad50409 0x1fd40a1889d107e 0x48c0f680ed040b 0x28c28f85210a46) (w 0x83414b8126841b 0x48c29085f90482 0x28c0f680ed078e 0xcdc2c940c7818e))) (q (q (w 0xa5c10240ed8c5a 0x49c0558264824f 0x14842fc824104ea 0x48c051851f0a46) (w 0x20c4732889a8157 0x7b624f89a8824f 0x20fc46882210286 0x148c28f8577113a)) (q (w 0x48c01984db0a3a 0x18140d080a30a42 0x9d405185210fea 0xdfc06b80aa8247) (w 0x31c051851f0246 0x31e0a1810c8157 0x612068c0d106fd 0x35e13282a9055e)))) (q (q (q (w 0x342091c2970dd1 0x9ac46840c38186 0x148429182750a3e 0x90406b80d18146) (w 0x50c34e40d78bf2 0x2344110820599ae 0x9d43fa80670a3e 0x28c2908523107e)) (q (w 0xaf206bc0d701b6 0xdc2bb859d144e 0x6341c780c30a3a 0x1e2437a8add0c12) (w 0x1a7c35089470ade 0x88443b86050d36 0x31c056806711a2 0x1fd403380d7015a))) (q (q (w 0x223441f88d504ea 0x148c290851f09b6 0xce05580330146 0x148c41f80ad18b9) (w 0x9d43fa851f11a2 0x992055c0a30a42 0x5840c282ab01a2 0xcc2fc82410156)) (q (w 0x2ae06d82048067 0x8843fa80670066 0x147c41f88d104ea 0xce05185230a42) (w 0x28e3f280030fcd 0x30e41780031061 0x31e4198d0b1151 0x3462fb858909e5))))) (q (q (q (q (w 0x35e44680031139 0x5861af835b18ed 0x284c59f886f1535 0x2dc404941858fe6) (w 0x6162bb87dd030a 0x83623284711d25 0x157c7428cfd0399 0xa842fd87fe84bf)) (q (w 0xec402a416582ca 0x12dc2268d5080ab 0xf6a135cdb7096a 0x32541ec426d924a) (w 0xa3e5cf801684e7 0x452154c5e90b59 0x5444aa41158bd2 0xac623d837c8557))) (q (q (w 0x2fea185c65d1951 0xf2440c435b8cba 0xe0e32e882c86fb 0x296a1fdc5f11311) (w 0x17ac5e0442788d6 0x10de1d3892c8857 0x2af221dc5390ab9 0x1064087445d860e)) (q (w 0x119629d8962821f 0x29ca276c4db166d 0xb744a2450d85f2 0x157610f8ccc8a23) (w 0x2f7a2c8c21f1725 0xd0c6e145a9815e 0x18262f689808b5b 0x13622d8ccb70b61)))) (q (q (q (w 0x80c04444d98172 0x2162101c0990122 0x346231ec7f70172 0xf4c31c86af0a92) (w 0x18fe15088fd05ae 0x1952347c00b06fd 0x1a7673c832d0932 0xb4616882d31035)) (q (w 0x1c6e5a489a719ed 0x134c53383ad1739 0x1dde1ca8e428ecf 0x33ea402c65f1915) (w 0x14ac66e4819818a 0x207e1d68e8e9037 0x105c588894309a6 0x109c4ce482182aa))) (q (q (w 0x20b47688540905b 0x34c53386011276 0x22540018885083a 0x55423d865d1042) (w 0x134c58884368a83 0x230221bc15508f6 0x225458888218cba 0x207a416c1550006)) (q (w 0x2084269481f874e 0x55423d882d103e 0x207c20b88c0903f 0x132a40fc003112a) (w 0x2452410c3a7094a 0x197420e8ed10a82 0x55440f88851182 0x2b4353454188f6)))))) (q (q (q (q (q (w 0x19246648297028e 0x3a3c2428627087a 0x1f3423d8a67099a 0x213c20e82a90a82) (w 0x2214460865d07ee 0xd6a21ec8950006 0xe945d083830252 0x10f426181211d1e)) (q (w 0x230420e865d06a2 0x48644a8003110a 0x25ec1ad8ce305e5 0x48426980d30252) (w 0x230420e847b0cba 0x48644a8003110a 0x165c0158f051275 0xf9c1c1830b0bb6))) (q (q (w 0xaa432e841d0242 0x225400188851182 0xd44656412188f6 0x5e43fc84a51d1e) (w 0x24a423d88171b2a 0xaa609084170cba 0x894242893f19ad 0x15941a988bf0992)) (q (w 0x2374285430b8cba 0xd4674784a50992 0x192c2ef861b0616 0x54c09487ed1e66) (w 0x24a42a087cd08f6 0x10f632e8121082e 0x22fc42782250885 0x19ac1d582970566)))) (q (q (q (w 0x299c2668e8f090a 0x11ec056843d09a6 0x197449485410f9a 0x29b221ec121082e) (w 0x130c485812f014e 0xc4428540a7882e 0x19142ef80a719ea 0x17a423d835306aa)) (q (w 0xcbc20b865d1252 0x121405c86a6814f 0x134c26487ed0282 0x197420b847b19f2) (w 0xacc42782970242 0x2aa097c2a9110a 0x22fc2038063044a 0x12945ca83790fda))) (q (q (w 0x4bc0538e8f021e 0x24a42a087cd08f6 0x10f409084170cba 0x4be20b8350814f) (w 0x19ac0a9830b0fd9 0x192c2ef861b025e 0x105c49480a71e66 0x15043e6847b0cba)) (q (w 0x33d468e40a78242 0x4862ef85d7065e 0x266a097c4d90d35 0x29c46042a9852e) (w 0x53446f8908814f 0xc7c173831c8617 0x1d0436581a285cf 0xeec1de82fb154a))))) (q (q (q (q (w 0xd461dc81b68347 0x21021aac47502f1 0x178c4a4437984f6 0x88466b419f833e) (w 0x10f613b804e880f 0xee46ba890d0e19 0x10cc1b38f308987 0x26ec1ec88d712d2)) (q (w 0x1a6434f894711f2 0xd9e17e83b90d36 0x10ce1dc8ac51b09 0x10bc285c49d1e61) (w 0x251c47c891711ae 0x15061dc87090e0e 0x395449085790745 0x251c3b687b5122e))) (q (q (w 0xfcc39987370e72 0x142a1d1c2fd0772 0x15044b483a30932 0x130c07280df05fa) (w 0x2c1c05c843305b2 0xb7c6ce87230e8e 0x37c07283670866 0x21ec46688c30986)) (q (w 0x105c44f83790956 0x223c13e87f70172 0x50c3fb4367883a 0x11146e743a384fa) (w 0x4d40548291102a 0x61c11d82970062 0x7a40f5825704b6 0x112452f8c7702d2)))) (q (q (q (w 0x251c1ec891705ae 0xe8c086869b132a 0x6942f5836709b6 0xee41bc80670c02) (w 0x2e41248417113e 0x223c21e827d0fee 0x2d3c79440a9883a 0x10f405c80a91172)) (q (w 0x107444f888f0772 0x9f43fb8379082e 0x1cbc2e38a948153 0x2e40b88c5104fe) (w 0x1fdc1bc843d0477 0x349212bc8b904fa 0x2a3c33c859906ca 0xb5c6b48a4d0642))) (q (q (w 0x1e3c3fc83e5113e 0x11d4475891b148e 0x1afc35e86c50d8e 0x216405780b51bf6) (w 0x21ec466822104ee 0x2a413e87f700ce 0x95c44783791172 0x2aec6c24291815a)) (q (w 0xf9444f82d71422 0x216426b84750ff2 0x234c58982771186 0x2a413e87f706f2) (w 0x95c44785ed1172 0x2f82148c291015a 0x21641b2c1710286 0x9f43fb806704ee))))))))) (q (q (q (q (q (q (q (q (w 0xd9e14883791172 0x9f43fb806706c9 0x22e421e83790442 0x11d426942918522) (w 0x87c3eb81550762 0xa4446983dd06ce 0x2a412b888f06f2 0x1bec17342578956)) (q (w 0x81607182048523 0x88413e87f700ce 0x128c746436586f2 0x25e40bc82e9094a) (w 0x227c1e1882708ea 0x335a1b2c25706ca 0x19c21b3c6a10dea 0x19c13b863d0746))) (q (q (w 0xd9444783790442 0x8221b2c27d0fee 0xf742ec43a38312 0x95c2f5836511a6) (w 0x2a630084ab0152 0x330a12bcf2712c1 0x1d5c2fa43658af2 0x12da219c6990d46)) (q (w 0xf62222c48f071a 0x251c47c8a45062a 0xee4222874d0e96 0x111605488d4862b) (w 0x22b421983150219 0x123c4564315888a 0x87c55344c3888a 0x150605c86c88a17)))) (q (q (q (w 0x350a21ec43d11a9 0x1fdc31e814d0986 0x10f41248445115a 0x166613e88d48987) (w 0x245c18a844b1e61 0x39434d894707b2 0x534033810d01be 0x16643fb863d0986)) (q (w 0x111445683b9119a 0xc56420843d0492 0x1cb414184d51ad9 0xb740b8872b128e) (w 0x233477d83148507 0xeec1de8f30888b 0x2022261c3db07ae 0x115c39045998902))) (q (q (w 0x397c26245d9889e 0x291c16e854b0aa2 0x1cb43d288eb0f0a 0x13163b189ad0d1a) (w 0x8ec42482771139 0x18f61dd89c68aa3 0x2382364ceb11869 0x2fe471246fb80ce)) (q (w 0x1c8e243848d0daa 0x1d343ebc48f1829 0x1d32404c14d128e 0xf541a08b8d0692) (w 0x11141dc814d1012 0xd2642388490b56 0x1a8c60285ef1a19 0x53442188510dee))))) (q (q (q (q (w 0x11145cb83b907ae 0x202642485ab108e 0x53440487570fad 0x211c42485ab088a) (w 0x30146f58c148faf 0x1ea43d386a312a6 0xf5c05880b70fae 0xee40a6884310a2)) (q (w 0x211c42485ab088a 0x2e5c39147d78692 0x1bdc3a687a7182a 0x1f5c3978947135a) (w 0x211c2d584450692 0x21240a6884310a2 0x41c5e6810c8693 0xcb41cc89748b57))) (q (q (w 0xe6663f848d090e 0x15d2391c04b108d 0x238a0f7c1ef06be 0xc44577435f891e) (w 0x1f5e11089008aeb 0x202614d8dad1cbd 0x1f7a40bc04f10ad 0x212442b827d1202)) (q (w 0x205c11088470096 0x207e07182428097 0x1e1c5038b810c85 0x190e40b854b0b46) (w 0x1f40f98ecf0e91 0x4dc369803700f6 0xa6c1518a770262 0x112410d832d052e)))) (q (q (q (w 0x2a8c0568ba30162 0x23f425d8a330d1a 0x21443ff894711d6 0xde40b854b1086) (w 0x26b414d8ef507a9 0x13542718763098a 0x15dc0fd851d0e82 0x387c0c682f70086)) (q (w 0x2f6c56e816d151e 0x152c35f87090f0a 0xda0b6c0670442 0x9f43ef816d02aa) (w 0xe3c1cf884b0f7e 0x2a44321839b072e 0x205c26e884310a2 0xd2201bc5fd0442))) (q (q (w 0x12a0b6c3d108a6 0xde4278857006e 0x12e2be818f0a09 0x88440b89c3006d) (w 0xd262298722806f 0x17e330841700bd 0x12ee2aa84571225 0xffa262c2f917a1)) (q (w 0x273c3788a1d15a2 0x20a401b82210582 0x50c027884304f6 0x2bac4e58a5e87ff) (w 0x6bc5bd818d02d2 0x6be0338a07143a 0x1f7a271cec5108d 0x2462282c27d07fe)))))) (q (q (q (q (q (w 0x8cc6a5457d873e 0x149449d84e28c87 0x198413e87df009e 0x138e300850510aa) (w 0x20a413e86db0fbd 0x138c282c85d04f6 0x138c02f884889c7 0x138e2f5881a80bf)) (q (w 0x55e02f815710a9 0x55c0d786f119ad 0x17c42a88290442 0x55e13d827d0fbe) (w 0x55c42680370575 0x320201bc05f10aa 0x13a02fc149092e 0x55e01b884b0692))) (q (q (w 0x212c1a4c61d00bd 0x13c346c157006e 0x21240a686828e47 0x1a0e01b884b0e46) (w 0x1d3c3518a070a85 0x210c18984b90eae 0x150e01b884b029a 0xfa4056848f0df5)) (q (w 0x5344248683076e 0x1c8c0b688470bda 0x150c01b884b009e 0x1c8c0b6884905ae) (w 0xfa601b884b009e 0x1a6430e848f1279 0x11241f280ad021a 0x21240a6806707d2)))) (q (q (q (w 0x1c8c0b6884705ae 0xaec01b884b009e 0x1c443188cb087d3 0x2abc1108bc51d16) (w 0x3f4027827b1052 0x212c1cd83e9029a 0x2f1415d4543806e 0x150c4fd874f140e)) (q (w 0x212c1cd83e9029a 0x32022a1c855006e 0x1efe30e8683829a 0x394c1b847ff891e) (w 0x23e448d8ce50aae 0x1d343a586f711fa 0x1eda40bc61d0eae 0x206e1b88983174e))) (q (q (w 0xa8c10c8c1d0aad 0x238c4d38ce48aaf 0x205c5e7881b105b 0x210c42887ff089a) (w 0x18742ab848f120a 0x13c01b884b029a 0x33944d3835e8fff 0x1bd44a985f4902f)) (q (w 0x332c0eb45f58dda 0x16c08680ad07ce 0x17d45eb86cd14ee 0x206c1b18433180a) (w 0xedc1df83c1102e 0x123c48285570ffe 0x53442188510c3a 0x5b442385ed1092))))) (q (q (q (q (w 0x212c391827b1052 0x21220ebc04f006e 0x13c391891b06be 0x320a1afc0371096) (w 0x446c2884f0b16 0xf9c1748749078a 0x11241f280191032 0x43425a80ad17a6)) (q (w 0x1c1c3a58c050216 0x534421835f0d32 0x75c426848f07d2 0x5b442385ed0a86) (w 0x212c027827b1052 0x19c3918849006e 0xd2200cc27b1052 0x211c027816d88a6))) (q (q (w 0xdaa0ebc0371096 0x644ed435f8cca 0x124449989f48033 0x6421081d68783) (w 0x342c0d7878683af 0x8841cd8c830aee 0x840ca81a887d3 0x5342d5881717ae)) (q (w 0x1b2c15d80010d76 0xcb436a8aa5190e 0x254c6b884b7071a 0x1bdc35186c70e6a) (w 0x1ec43da844d08aa 0x15dc6c68c2b0f6e 0xffc42a85251022 0x2144424861d091e)))) (q (q (q (w 0x1f7c0a6804f1086 0x627f80371096 0x1d2c292891b14c1 0x5340238c1510aa) (w 0x13c42380371096 0x1f7c00c8413092e 0x600080371096 0x661c682f91419)) (q (w 0x24141df80219036 0x123c3ff88170aae 0x13c42188510c3a 0x19c01b884b029a) (w 0x21343ef827b1052 0x1a0c42540479092 0x13c30e8157006e 0x11c01b884b092e))) (q (q (w 0x75c3ef800109b6 0xde2da8bd28003 0x2122000c0010a09 0x215c02780010d1a) (w 0x11e07183f88003 0x13e18384a51ab5 0x43408580e11d61 0x2d9c1968aa50d96)) (q (w 0x55e245877706ae 0x1932036c0c900d9 0x7e428440c98baa 0x5140ab419583ea) (w 0x6a623a8ca282af 0x33a0ebc55110fd 0x3acc5f740cf8822 0x238c32983731306))))))) (q (q (q (q (q (q (w 0x77c00f807883eb 0x1e64a4837e803f 0xaee44f8445111d 0xbe606980c506fd) (w 0x1b921abc0af0dc9 0xeec57d40a18142 0x3e407b837e86e7 0xffe30e86d6877f)) (q (w 0x297c27a82e90ae5 0x61c29084db0bd6 0x142612f842a8a0b 0xb0a2a1c0351df9) (w 0x28ac1ed45518b3e 0x1e042f585088b3f 0x260c1c68f368a13 0x16d60a68ce50da2))) (q (q (w 0x16d42eac29911ed 0x1d5c73b87770916 0x1a8435189950dea 0x53405c810d0d36) (w 0x339436945b580ce 0x1bd434e8e7717d2 0x10cc1ca89951236 0x3cdc34d86990d42)) (q (w 0x123c033814d021a 0x339474c82be8867 0x254c6db869c8d07 0x1bb437a85f51236) (w 0x2bc33a86790d06 0x123c6528433016a 0x16d44478413113e 0x1a360a688cd10f6)))) (q (q (q (w 0xdac420827d0fee 0x15dc019800104f6 0x1b4626d85211022 0x2f542198295113d) (w 0x11b41f38819015a 0x16d444780d1078a 0x21ec2c585770d1a 0x29ec2f584f5119a)) (q (w 0x136c40886d10b4e 0x210401980010a42 0x34613e87f704f6 0xcc236c25d0001) (w 0x18b2068c0d10b4f 0x8842a8443f887e 0xbbc417888b0736 0x1b461f488308aa3))) (q (q (w 0x288c177835d18ed 0xdfc29084db16c2 0x136c2f585fd11ea 0x1e1431f8aa886bb) (w 0x8841508dd50dbe 0xd7a31fc7e508a6 0x1fda1afc0d10956 0x169e2d386d784fa)) (q (w 0x17ac2fe80ed11e9 0x14140e281c109b6 0x3c8c1bf46df8066 0x109428281c10dbe) (w 0xcc13d85a701fa 0x148426d88110956 0x3882282c35f01a2 0x1d477745738ae6))))) (q (q (q (q (w 0xefc1bf824708c6 0x17ac2828413052a 0x34429084db1022 0x2a34445407586be) (w 0x187452c450591a6 0xfa442045a7829a 0x141429a85a707d3 0x83c17b8093030a)) (q (w 0x104c2c982091a7a 0xd7c40885fd0836 0x17ac19783b302c2 0x34426d85210956) (w 0x6040148c770a92 0x403a82ed14be 0x17f419783a30066 0x14068852109b6))) (q (q (w 0x14143f9416180ea 0x1b5c31f87dc830b 0xa84546855086bf 0x6141af814d07d2) (w 0x152451188110aee 0x286c5ea827b09ea 0x17ac29084db02c2 0x1d4002800701a2)) (q (w 0x1d613e80330002 0x1eea068c6a31709 0x20442bb81490736 0x20f20b0c52109b6) (w 0x4439827b0b6a 0x9bc57441858066 0x1fcc0c2888a86bf 0xcc18782db02c2)))) (q (q (q (w 0x1b420b0c27d00ea 0x2d841bf418584f6 0x388431d864111ea 0xf0c22e85930382) (w 0x17ac2098a55052a 0x136c290803304f6 0x61444d43e98bfa 0xcc03a830f0fce)) (q (w 0x20440b0827d07d2 0x58603a852109b6 0x58432d827b0a11 0xfec127407580ea) (w 0x20520b0c03304f6 0xa545ea82470796 0x102a0c2c52109b6 0x141d143e984de))) (q (q (w 0x286c0f58187065e 0x17ac2fe8c7714be 0x1e8a1d1c52109b6 0xfee1108c45035e) (w 0x22a43f488ad0c3a 0x3852282c4171066 0x8841fd8b7b0b86 0x18d21fdc0010542)) (q (w 0x142630e825b1282 0x44458e9f0542 0xa8405c85088aa3 0xfee1fd80a88a13) (w 0x5043638b510f59 0x187431a8a590f52 0x7a41fd8a390442 0x154426d8a1b06a6)))))) (q (q (q (q (q (w 0x61c33d80290152 0x152452f816903d6 0x148413e800118ee 0x20ba1a9c0330bd6) (w 0x2a41a987dd0a12 0x9f4282836b0cca 0x19ec0b485490002 0xcc63b81eb030e)) (q (w 0x105c494435394be 0x34fc3e443fb8cba 0x22041d980b90126 0x83c1fd88a90fd2) (w 0x28ec0e88f411602 0x15ac00586270792 0x17ac13e801709b6 0xa433d81e90002))) (q (q (w 0xcc63b81eb030e 0xc1c17b852114be 0x2e42ae420f86a6 0x20cc3f488810f92) (w 0xe24049835f082e 0x67459e82091866 0xa410785190a26 0x7a40f581870cf6)) (q (w 0x17f463b8a5f02d2 0x9f4019800109b6 0x7042b940298a42 0xc1c005816315ea) (w 0x17f4134826f15d6 0xcc29084db0bd6 0xefc1768517077e 0xa429084db0bfa)))) (q (q (q (w 0x58c5b686648127 0x83e176800a82c7 0x38840e28cbb0c59 0x30a41e583590bce) (w 0x1624107837f05e2 0x5c1b5826702c6 0xa401985eb052a 0x144c18385150126)) (q (w 0x58e26d85210bfa 0x8840338a6515b9 0x105c41988a90fd2 0x144c0c682f702c6) (w 0x9f426d85fd0a2a 0x58e01482d70a42 0xa841dd89c7018d 0x251c5ab83d907b6))) (q (q (w 0x22a405c88630e12 0xf6c150863c818f 0x1afc4a38b5707b2 0xbdc28c818d15ba) (w 0x1e1c0638bc5063a 0x88405c8067035e 0x20cc45487e91102 0x17f420b841310c6)) (q (w 0x256a063c52109b6 0x38840c281c115ea 0x148426d85eb09ea 0x50c4d441af8066) (w 0x3484176c48504d3 0x22a43f482211bb2 0x70457a43539066 0xd4c32e85730412))))) (q (q (q (q (w 0xdac57481af06b2 0x24c0b18577018e 0x9f416d802905ae 0x136c2f585fd07de) (w 0x1d401980010a42 0xf3c0038eee8053 0xcdc049c35d0bce 0x164c0768c7b04ce)) (q (w 0x7040e28af509da 0x17ac2fe865d0ae6 0xdac019852109b6 0x22441878664818f) (w 0x31e1ac80c682c7 0x31ec197835d1ddd 0x71457a859301da 0x13d471080350382))) (q (q (w 0x17ac0b1865d018e 0x148413e836b09b6 0x170c62240c78066 0x13d412a854902c7) (w 0x26b40b486870f4e 0xee41ec82730e5e 0xe8a0d7c2a10172 0x197444843538066)) (q (w 0x18b4049435d861e 0xcbc19b8573038a 0x144c0d082670312 0xd741a980c70a2a) (w 0x17ac2fe827d06d6 0x24e019852109b6 0x7141e7862d040d 0xcdc1788573000e)))) (q (q (q (w 0x107471583a3065e 0x68428980330bd6 0x136c2fe85210a2a 0x22a43eb87e8818f) (w 0x31e04980c71066 0x20520c4c0a91159 0x1c07683cf04ce 0xcdc2b98eef038a)) (q (w 0x1464104819d065e 0x148426d85eb0bfa 0x15ca103c41d0066 0x2bd40e08e2106b2) (w 0x136c2f583a3040e 0xe8a103c0330a42 0x704710857306b2 0x148426d85eb15ea))) (q (q (w 0x22041ef85e686a7 0xb5c0e281af01da 0x99c1978a1b0ae6 0xd4c28c8209033a) (w 0x17f406382070fd2 0x24c29084db0bd6 0xa401980010312 0x3cac18e40c780ea)) (q (w 0x183435f8709024e 0xe8a076c83100ce 0x107443f80ed05ae 0x31c3f388910542) (w 0xa404980330002 0x31e13e80750312 0x3ccc0038cf10269 0x338c70e82f108f6)))))))) (q (q (q (q (q (w 0xb5c01780ed052e 0x3c4412d40ed90fe 0x1afc0a0899508f6 0x7a401881b117c2) (w 0x3b452f8e8702d2 0x107443f80b900ce 0x20c43f388910442 0x9f4187835d1136)) (q (w 0x136c0148093018e 0x1d401980010a42 0x10ac58181608053 0x136c32d855f022a) (w 0xa8438d40318a42 0x104c3f488910127 0xcc000827d083a 0x1a92063c0310312))) (q (q (w 0x246c12d8e9b0836 0x31143d4879d0d0e 0x444082a10c3a 0x311458a879c81db) (w 0xa8412985c30b92 0xffc3f34115869a 0x108c20b8001022a 0x297c2a4816901da)) (q (w 0x148401985fd18ee 0x31c018818909b6 0x13d42a18f0e81db 0x49e019828a822b) (w 0x5863f2871b10fd 0x2d5c34d8a6b0219 0x22643dc41e98172 0x5840f487dd0fce)))) (q (q (q (w 0x504000829702aa 0xb5c0188127026a 0x158470e802f0846 0x4542b181d108d2) (w 0x2ce439380330cc2 0x17ac26d84170a42 0x10e440a41278bfa 0xa3409641358c56)) (q (w 0x131c09a83cf1476 0x9140038469024e 0x15840e88e1d05e2 0xbc59c81150ac6) (w 0x17ac2fe84170cc2 0x136c29087270066 0xf541dc8890800f 0x1e8c3f4895f0836))) (q (q (w 0x45615089d31516 0x6bc093c27d0fd1 0x220429085eb1122 0xb5c063800709b6) (w 0x4018818901da 0x158c145412d8066 0xada09ac4f51b0e 0x351c01a81e10366)) (q (w 0x4343e48141026a 0x19c377869b017e 0x1fa474d802f16ae 0x1124096827d052a) (w 0x20cc44082a1022a 0x31c07682d7000e 0xcc00085210bd6 0x1e018818909b6))))) (q (q (q (q (w 0x6144b6843f1851 0x158c53d84f5006a 0x136c29085eb038a 0x9143a98dd8818f) (w 0x31c71081d10ac2 0x1c9c01985fd0c1e 0x203c01884db0a42 0x31e2f580071626)) (q (w 0xa84063871b1121 0x1c13e8b130fd2 0x17ac01480310312 0x9ec03a80330002) (w 0xa64a784b4800f 0xfe2018cec51125 0x534528407594a6 0x1c2459940c78542))) (q (q (w 0x17417080b5158e 0x45660481d281db 0x6dc74c85c11d65 0x1bbc48d89470c1a) (w 0x114408a8c090dda 0x53416e839b12ce 0x6dc1de8674825b 0x17437b894703a6)) (q (w 0x28243ab874d00ae 0x5341cd812d096e 0x15dc3f1412d85ba 0x586779890e826b) (w 0x61611188711b69 0x1c420d7c3ad09a5 0x1940a78b290332 0x1a6c22487ce829f)))) (q (q (w 0x240a0d9c10d16a6 0x19620f0c61f090e 0x9ec13b8001192e 0x1d7c5e1825483d3) (w 0xb743d487a30d0e 0x81e150854b171e 0x1faa111c2a30da5 0x7a600381e904fa)) (w 0xb1c16304a9 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,16979255381),(3,16711999717),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,1966243),(12,3579091736498683510792),(14,56497869158019043824780075127055523860),(15,1207024627612819469),(16,1393940870750534642504843091000015048736505864),(17,1121521665903853652),(19,9335092931777203462169),(20,495449291633688608),(21,1139536064345866327),(23,14228693133),(24,8412679136658001141785),(25,15504023733),(27,18777313042187366711442504163709329414),(30,1288081172622163975),(31,1261029338288168967),(35,1540282755446259737),(37,13208377720165357707305),(39,1040455223410811033),(42,9445818456959444811921),(47,8188076124),(54,7969714099905612619909),(58,29319919527919614054105110),(59,14094924823110485860390),(60,594281042293027106007618306180),(64,123708816695429),(66,8449599695888791535749),(71,7637744768020833730696),(73,68725315641369),(78,8412530502476195242009),(80,31058091872988832152401219494363735365369504915460),(81,1139528367697231896),(83,139103657795686),(84,138555177050236),(85,83016349327368),(94,3099161102320341663748),(95,1441184868859060241),(97,1139528367697362984),(99,37783101282034714921050137),(100,9335178530961013309619),(103,9445746396066402181280),(104,130880867070920388507861017),(107,139104865665236),(115,15680241424942858838024),(116,1000287590490655056357805555744),(118,34156139355750087683940357),(120,954847243776589908),(125,117657945956485),(129,202326246514785),(135,9445746396616157946009),(136,1337602078234935316),(138,6490650879657526347626970867998752),(140,1026943875309674628),(143,1126021967399051411),(144,9261301474976778084557),(145,1441255792191021088),(146,262470492037476332790977060868),(147,136904230830104),(150,2292174759029923254986260091183124),(151,5699991000398908616757949638287385),(154,25637544033),(156,1121523314164293729),(167,29318960121565953266982929),(171,106395802780203537243062297),(172,15089819494550180372486),(173,9445818460808271995045),(174,116561924366501),(175,9335137996365679403184),(176,419274401176634167214013678438018506235924),(177,114859316620748507757060116),(178,117108928127037),(179,1878069771674361916),(182,8389402709),(185,210022761750653),(188,9187478468785342161058),(189,10773348923201055662084),(190,9445746396616225063057),(194,34156139261143708042731537),(195,810742502202318980),(196,138555176222816),(197,1026915284316102788),(201,88866378125544097398915097),(202,1612345296145489967),(204,130868175544350745624223752),(207,616564265785066216123553464455),(209,3992279858616742088600209392421289250542264324),(211,34155733378734739530481672),(212,8302034751048126169233),(213,15089945617330315075628),(215,77379554481080115515359377),(217,42540427780243015090040092231427325960),(219,1531279404348096532),(223,1806001728584532012),(225,1441214007192264721),(227,1387177408666705956),(230,1139543212379906212),(231,1261030437329993745),(232,102266259734690),(233,14906410425567597207584),(234,11807303344999421444116),(235,7896161282199799537689),(237,14056914439506230026321),(240,37782916796576830470152224),(242,1477224662806241285),(243,604183958513357732669514055828),(244,1121523309197795352),(246,60478978392096),(247,138554371768461),(250,519972228317351986096842500730718748360748),(254,12684369973),(255,15975375790182915948558),(256,1265562078530797588),(257,62871743399174749788635270),(258,47831977238536),(259,4612194980716322660372),(260,74357793388417197140459718),(261,113262516625542),(262,8302030245798761267240),(263,1031444175261311109),(266,14610330271413866733609),(269,119688268305299409180672066),(273,15089999660526044921902),(278,76473745650163272652611797),(283,1720442134777831503),(285,454910295165706265),(289,34154368198067297917779976),(293,16644243489),(294,1139547061073059940),(295,9335174030110769184956),(299,30528513261094473681895444),(302,8389402677),(303,76473561187227784720392404),(305,1445681871416754201),(308,60479448154137),(309,58488567378209363114481932416573603872),(310,6896281736338326593711902633959430),(313,25692699239116721896062996),(319,3726683702385613021204),(321,56663333365056991424378066031832596521),(322,62129319977001),(324,15385134029617613914138),(325,76170444013856571874508940),(327,139103590449315),(328,6652877963395630028434681800736772),(329,1441220607819030569),(330,1044962122311327879),(339,37480611392548597437677612),(340,1153060609002676285),(341,990895282383364229),(342,563012082606710809),(344,1139543211977195665),(349,138552828133500),(354,80273342496835),(357,30527885972708529082277920),(358,1139534415213011077),(359,887298196832829572),(360,65289927088808932613865604),(361,950348591616016516),(362,124804368744580),(365,876630),(369,1878069770868924493),(371,99143871148965503038455812),(373,9003002017000365596805),(374,122602928865305),(376,116561924366468),(377,125358017388676),(378,125358554259588),(380,131955690741894),(381,13209345994085242626116),(383,68916446482411162749247630),(385,8296352310013454361379438493581316),(386,12027736550504854511622),(388,8191327264457945718919),(389,4169401060402500149270),(391,1139537711398584407),(392,126457663250566),(394,1134999473396310101),(396,123709488275637),(402,75263823593770421912248452),(403,1567320846489067604),(405,4169401061503286976544),(406,15053020595190753755202),(408,923326993851793540),(410,932334193106534532),(412,1612350795918647383),(413,986377388634980484),(414,119860593524899),(420,8389402716),(424,1531279404482338836),(426,9187491980683735900322),(427,144296838723706290205792430200727596605444),(429,9335174023513430991036),(434,4169428086949744549913),(435,18857984025),(438,180326282944580),(440,7748142940296344128765738736795692),(441,274853821697529830814421303340),(442,62128246087728),(443,62129319952471),(444,138555176222760),(446,9076811514592278274183),(447,131951194325124),(449,9335174029560744943764),(460,8276094665860639745236720230613024),(464,11363577184513824161817),(468,8892339564757392293904),(479,131955824976004),(480,436899747228860438),(486,1040450275608535175),(494,9482761497890326970464),(498,990910679573102740),(500,9076770979996205891751),(502,9261364524272049627284),(506,1540282755714834454),(507,140754468642997),(509,1139547610023682263),(510,1531277205324841037),(511,68726724927513),(512,1720550983542923311),(513,14966907031),(515,175929444081689),(518,4612194984565821636688),(522,119311306506264),(531,77380587557302186171629781),(533,77380587629366377950445736),(537,2231327529009673403642774420660244),(538,270233571506176020),(539,77380587521266242058068052),(541,37480722248663321169739820),(542,16912449588),(544,122608030015634),(545,423371353878822932),(546,138546787311701),(547,1126035163149123747),(557,262472305979671137239970709570),(558,70126220951342823417462991),(561,8560329707621182726294),(562,33854018585804027250196524),(566,12080619617),(581,1585320401255964704),(598,1445673074249859080),(600,193520556802127),(605,4612235513112969232461),(606,1585320401457250321),(608,162730472669201),(609,102762605791365006471888902),(610,1477234009930588168),(616,42540427881791579993145869290943520917),(620,8458398706495535794414775813185561),(623,122105677222671446645841952),(625,1121528813736173783),(629,508963389520461894),(635,1062977070777794724),(638,210014909112423),(643,1612345298024448007),(645,184668477590741000),(646,436896997912608790),(647,1261030437799796756),(648,1878056576125411364),(653,119687567112829833253822501),(660,14499438108649850052614),(666,92368641335345),(667,563010433473847383),(671,968372883112599577),(672,3468379745757778149401),(674,549501283859177497),(675,968354193227153521),(683,4612235513110284541984),(684,13429734148748914294828),(685,13429788193594314162220),(686,184667377609375761),(692,9002984002601855197205),(695,3481897),(696,1080994217999302828),(698,609136020865056176677292982406),(701,1612350795918622799),(702,34154737092412526970413064),(708,1031444175731146949),(712,22541666271249),(714,131407076245678),(716,1139528917520515253),(719,1481734860644581396),(722,633901773675279404486547243156),(724,3209972179399069605907),(725,1012719580152844817852717539348),(726,307041169708493863709477290050),(727,14508622630536774728990728),(728,4990042280206309504203040901742740),(730,32040113270980228550041625),(741,27918311511),(742,1153060609405583580),(746,1387155418434150425),(748,20771459326487225480858085001590751248),(759,14942245541958624911366),(762,1445708812538994720),(772,76171514150221969146683555),(773,102770058275970783923052564),(774,15384967400829514850329),(775,1085494519158989007),(776,15385039467769401614361),(777,175930249486361),(779,80273342496881),(796,1711436585126035509),(801,1085469776657268881),(805,1153060608667254972),(807,1540284404713701401),(808,604187585475324561788092661965),(812,136900472274968),(820,29319845686869884097708052),(821,77380587521266241387331744),(822,1787965337627713540),(823,16040190086),(824,216190375977713672),(825,277330607474187983474303238160),(826,1823994134176776196),(827,3318039),(828,1842008532686258180),(830,1769972931565568044),(831,7674638263316085088398),(832,126035128835757662777286697),(833,14906410421715749642272),(834,136904633532440),(835,3547445),(836,102762421292389724458352660),(837,3318029),(838,5111783779848586068284808666357785),(839,8855419053362740609158),(840,3514641),(841,609136323133350497794323972231),(842,25568968729),(843,16980549716),(846,123324527390593884409659458),(848,3514649),(849,3547417),(851,423371353878691860),(852,3350811),(853,3383583),(854,3547423),(855,15385147558008749203492),(856,3252517),(859,5963283469650676715358920657526789),(860,175925887311889),(861,3350823),(864,1265544484197122068),(865,9187235200177556226069),(867,3547433),(868,2069018730951779147328130038013958),(869,1787965337627672585),(870,1783483730447679532),(871,307041169819187842248950251586),(873,1842030525603495980),(874,14942340130748496445506),(875,138555176222744),(877,47833453764633),(878,15384967400829044949012),(882,2150190453584585897409895756611588),(883,3252549),(884,1441214007192395808),(885,80273342496875),(891,3547457),(892,3318085),(893,29319919527894322736472084),(894,3318087),(895,3318109),(897,756685010740740136),(901,1481746407194722384),(902,10330559516385485201430),(903,10920927384338228887560),(905,1026900988382969956),(906,954843394345042004),(907,250079908047615781915729231880),(908,1134987379439861884),(909,68725315698713),(910,963850593599782998),(911,1035908187637710950),(912,2271892347914856037619194541916176),(915,1085495069049110703),(916,1103499020385951876),(918,3481957),(920,1261030437799796758),(922,3449175),(924,3514711),(926,684627416702812184),(927,1153060609606852813),(928,32039670540121858879045636),(930,1008886589873487968),(938,9445872508950864920789),(940,56630687637529),(942,193520556802080),(944,999917878962176153),(947,5192861427202936664554650370973796),(949,3449191),(950,3481959),(951,227056735281222),(953,307042983687519092713074475052),(955,1585320400853245984),(958,15385039458423552778281),(964,3481969),(965,9445872502354197463202),(966,9335137992516583030937),(968,1860053722890649650),(969,51177427936563469212387987540404125700),(970,51177427936563469212387987541813526534),(971,1139534415213011092),(972,136354073264332),(973,887298197302730884),(975,29319919505397767626555414),(976,136349710737540),(981,3137845),(982,10921553439119171199012),(991,563003286044246041),(992,1603340847884836949),(993,1044962122311188646),(1000,188023401308247),(1004,66498890031626629103747220),(1005,1335320),(1008,548888),(1009,25636487265),(1016,262463237744567271133242507268),(1020,1121517267924459668),(1022,1121518367436087446),(1024,886439425257565840973453123667),(1025,226505234128921),(1026,9335137998564702724284),(1028,68726724976688),(1029,123709353918617),(1030,22012256297),(1032,9187550532977523703905),(1033,74357239914028594649227399),(1035,4612122915423153102880),(1036,1098999269854716051),(1038,972895731307823239),(1039,34155364407820619425718280),(1040,68010194893611054184792209),(1042,15053034108739421585474),(1046,563001633622269984),(1065,279807698323486957053413761044),(1072,9335034403677772824780),(1074,99143944944950097314693188),(1076,77380144799411771899838671),(1078,12987985061900783452168),(1082,6973432271944817221673),(1084,136349240836228),(1086,69292256807205571728195901653097193508),(1092,279807395833728110513388732462),(1100,68725315543057),(1107,446468079719961639672241948649216935002116),(1113,107607384908447333017559072),(1118,18610530701354691351287750754771795977),(1125,46525129998359798723265975957856714777),(1127,1657386790648668208),(1131,1540287703718486098),(1132,1139548160517644476),(1133,1139548160517644349),(1134,1035947775090065607),(1137,25636610142),(1138,1842034377115516977),(1139,114860497212369227316109380),(1140,25636356179),(1141,3416421),(1142,1032519373351505834276999733268),(1143,10920981453922841731110),(1144,28412966809682178847457300),(1145,28412966809682178847457288),(1148,3383639),(1149,2810185),(1150,3416445),(1151,4612194978516762591264),(1154,37783433323428041827393568),(1155,1261037034869563397),(1156,1585329197751697433),(1157,8117549265121833009292),(1160,232759023736076107084845989908),(1164,2951794321361308139528),(1165,3383679),(1166,3137917),(1167,68725651464252),(1169,27716862046),(1171,139104865722574),(1173,1612349146651205702),(1175,3121473),(1176,8006643616846426308648),(1178,3137889),(1179,1724931989905735712),(1180,9335174030110970544343),(1181,9445854497302006997205),(1183,21542944862),(1185,77379554463065167384281233),(1187,3416405),(1188,8523368657784918950023),(1189,9335137996365948010692),(1190,9445854497302007029976),(1193,3514721),(1195,436900846270545952),(1197,1130522268155822230),(1198,210015110414430),(1202,27716730931),(1203,29319845709414273399390228),(1204,1477224662940590105),(1205,25636610158),(1207,4990007617582793320960332178653192),(1208,116562259910788),(1209,1153060608667197628),(1211,67077591662624),(1212,1121520016569286852),(1213,77380587498748243787415740),(1215,9445872508951536042172),(1217,262470492037476332793191841836),(1219,9076770979996204851223),(1221,9445872502353861918882),(1222,29319661219429147002175496),(1223,210014305050718),(1224,1139529467276443796),(1225,139102718173331),(1226,3416373),(1227,1153060607593439420),(1228,9445872508950931939516),(1229,1153060609002676412),(1231,2793781),(1233,37782510733991986998747144),(1234,1071984270166769830),(1235,3137857),(1236,60479448154144),(1237,34155880916661280966967316),(1238,3514709),(1240,1657386792662081577),(1241,3383655),(1242,25636380763),(1243,25636356147),(1244,76473708756679523212951740),(1245,3481929),(1246,1531270607113969684),(1247,4612194985664729186352),(1248,508967237341282352),(1250,1139548161390158005),(1251,307043285808320561773151920194),(1252,2150158270771006118241827769647145),(1254,1585388572453380128),(1255,563012082740887584),(1256,1715904446934171668),(1257,208915598639164),(1258,4612122917624860950560),(1259,911161349783844494285801537584),(1262,136903425425432),(1264,270245118056071188),(1265,68725651243040),(1266,1139537711398125655),(1267,14094843747870624620612),(1268,2629929),(1270,1026939476591943827),(1272,1010196854899879905402200621122),(1273,37782510770018034500403208),(1275,23019364446),(1277,1585329197751697440),(1278,3137879),(1279,1724939137335443543),(1280,309519165997544756919495245870),(1281,562979093835186208),(1282,37783433305411993916112928),(1283,3449161),(1284,3579091732649654616072),(1285,3579082725450534092808),(1286,3579091732649788833800),(1287,27917778969),(1288,13134536697924198768681),(1289,83572547723273),(1290,62128246087688),(1292,139100905914530),(1294,3449129),(1295,76473561164703735578198178),(1296,37783433305410893599178784),(1298,1603349094557589540),(1300,1932166842198753312),(1302,193520556703769),(1304,8188076112),(1306,9076811516241478590614),(1307,1724931989905834064),(1311,10920927384338698674214),(1312,1711436585461653596),(1315,3514697),(1317,10330415389651463372805),(1318,13134568224770857803817),(1319,4501514520122959978537),(1322,1153058409375523029),(1323,563017030878855200),(1326,2695465),(1329,1099005867796832419),(1331,9445746396616225054880),(1332,9002984003701568995476),(1333,92368640614409),(1335,193520556802073),(1336,1531279404817883218),(1338,40546159957512829663711936759556907028),(1339,1787965337157812228),(1340,5679589725277450111145773069705236),(1341,9187541525778134745284),(1342,270238520046780433),(1343,1121514519011033236),(1344,2951785314162053398536),(1345,436899744141484052),(1346,136354543149262),(1347,21476155452),(1348,563000536660877332),(1349,563000536660877337),(1350,563003285439946777),(1351,1477219165248233497),(1353,563012082740985897),(1355,27917680672),(1356,10773389486384832880644),(1359,54407860551667615931891737),(1360,1477242806694625348),(1362,14610298737421724516418),(1363,216195324652552200),(1366,12544240880417660805140),(1369,9335047913926496157736),(1370,1261083214357930004),(1371,18135842811238431282331656),(1372,2695449),(1375,4169401048307872243732),(1376,250089580561107947760893739028),(1377,9150584978438899777668),(1379,15385071001762416197637),(1380,500916249433740749382317311395753122725932),(1381,77380587552798587014054061),(1382,1477236207812550661),(1383,68010121075103512023670824),(1384,3449113),(1385,307042076661112988414421516332),(1386,2629913),(1387,216190375977730068),(1389,1771072099553707761684),(1390,1333091880732508185),(1391,188023401275417),(1392,1612349146651058246),(1393,15237506057473788264470),(1394,1384500),(1395,77380144799408473029337248),(1398,8523409190731657134287),(1399,9076811514592278274246),(1400,118761685827731),(1401,136353871487108),(1404,121510330744965),(1405,33551491928950896100589612),(1406,31133566489221897969254408),(1407,34156213174254881670037540),(1410,77380587606848379209236642),(1411,153933305774097),(1413,1657386792527913008),(1415,9445818456959042035872),(1416,9445746396066469306528),(1420,9445872513900143747260),(1421,210014305050711),(1422,1080990368634101844),(1423,1080981565830127687),(1424,13134545706773861802025),(1425,73753035317191151377784965),(1426,1477242804748099601),(1427,7382769712),(1430,1612349146651205670),(1431,131951059410985),(1434,616566985794377865346520776836),(1436,1108013067185864867),(1440,495452590437023782),(1441,31133566403653505653219348),(1442,180326148710470),(1443,77380144799408472895103136),(1444,25636610135),(1445,9261364533069014925476),(1449,27808430103891370167140360),(1450,269902968640626434002379194434),(1451,15384967400829514850324),(1453,138001461330070),(1454,76473745654667421699965096),(1455,3023129),(1457,22541666254865),(1458,53332421550112),(1459,1261054627055607827),(1460,1531277205727518788),(1461,3579091739247865233428),(1462,9076811514592278274198),(1463,13208332681418425835527),(1465,9445872508950931792053),(1467,307041169708493863709275947074),(1468,73752887684684622807072900),(1469,1333091880732491801),(1470,1139529467276443829),(1472,12101519022650443505689),(1473,25636380731),(1474,119996218156275477900427289),(1476,3137817),(1477,1724930336477102102),(1478,12987070831176964505632),(1479,1711436585461653564),(1480,25703186464),(1482,75264524615086170844102863),(1483,208915598639163),(1484,1720550987703746607),(1485,40545916533931333262759113591248592904),(1488,633901773527669425848832401617),(1490,8486258940772507901992),(1492,14021056788617746849869),(1493,1873523836016951321),(1494,6510051381),(1495,14647097636781151133702),(1496,13209309965288424726560),(1498,108211847827261846859669536),(1500,32038674249289998237229062),(1501,1153060608063275196),(1502,1607818055877165076),(1503,25636462686),(1507,9003002018100078477460),(1508,139103053307988),(1514,108312969494662),(1515,175930249535520),(1518,67076518019104),(1520,14508622630536774728974344),(1521,14094897793815267631136),(1522,123314344747336099095494722),(1523,972895727079120967),(1524,25636487227),(1526,13134545706772720951337),(1527,2271899778577775274351287710793772),(1528,76473819383094722090934476),(1529,6003845802397697481859374094794756),(1530,1589788262325731336),(1531,1531274456545263635),(1532,1819512527466668073),(1534,995413179688255574),(1535,9002997515050207035540),(1536,4612122918174616682528),(1537,563003285909766176),(1538,10330568516987066195975),(1539,604183655986736918782690312340),(1540,14942340134597927993410),(1541,14610298741271156064322),(1542,9335137992514435580052),(1543,180333262176264),(1544,1139543212245655733),(1545,1139547611097309365),(1547,29319919473846178935898120),(1548,9076770979996205047879),(1551,176480005791847),(1554,29319919527918515347783700),(1555,9335174032859749687509),(1556,69823657410009289765077124),(1557,4501501003276764282912),(1558,8117490733720645304465),(1559,9003002018649834406041),(1560,175929444237353),(1563,12987985061900917964832),(1566,130307430326404),(1567,16980549732),(1568,62129319837763),(1570,1711436586065690677),(1572,9187451443338951557268),(1573,77380587629366377950486741),(1574,9445872513900143747292),(1575,21475172369),(1577,34155733257130951447838728),(1578,29319919473851127208026134),(1579,12544168821173281521669),(1580,27716673558),(1583,609136020532996765652402487430),(1585,210014305050721),(1587,4169428084752466444320),(1588,34156213124709237045723168),(1589,30528956027997586645581844),(1590,65894242622850078675615876),(1592,11363649242107861958661),(1593,193520556761168),(1596,9076770979996407218326),(1598,10920936384940078211079),(1602,1720437186371412047),(1604,4169428079254102523912),(1605,9445872506202488479932),(1608,1603340847884836900),(1609,4612122917624860639254),(1611,563012082606710825),(1612,9003002018649834406021),(1613,9187469459386929922181),(1614,27808430103891370167156756),(1615,136349105725449),(1616,180327491051587),(1617,8302034753247350751377),(1618,423386195876323335),(1623,9335065929974743187604),(1627,9076770979996205965462),(1628,140754468692149),(1630,27917778976),(1631,36875853429412795251048468),(1632,609134207402535274839065378966),(1640,62129789739033),(1641,9445854496203099398360),(1643,21475229721),(1644,9076798002144061571207),(1645,1121518367436087431),(1646,9187577559523157352663),(1647,9335137996365948010660),(1649,1153060606586691772),(1650,175925014896672),(1651,1603411766384828452),(1652,1139543212782297220),(1653,188022998622275),(1654,1139529467276443801),(1655,139102651064473),(1657,1139548158973935725),(1659,21475328025),(1660,9445854485756329459865),(1664,62129319977047),(1666,202317723713553),(1669,1657386792661942313),(1671,495449291633590304),(1672,1121517267924459673),(1673,8892253978219376681096),(1674,1540278906014343187),(1675,9335151498367663227076),(1681,1010193228122421061514877747227),(1683,9335137994716412084412),(1685,1540287703248216083),(1689,990911778010693765),(1690,32040297616812779986280454),(1691,1441220606745288729),(1692,981901280825409620),(1699,887308094182588581),(1705,15385147560759206117436),(1706,981897982155882520),(1708,76473413523137769741950997),(1710,138551150149807),(1711,125358352932996),(1713,68725315903510),(1714,4169401060404446363656),(1715,6490650879656382460319024048816132),(1716,1477228511097069575),(1719,10330415394599735599109),(1720,1540282755445891091),(1722,1540287703248683030),(1724,15089733919008555704326),(1725,9003056068993060839629),(1728,1261061224729354260),(1730,12101528030948404568089),(1732,1720497661390233703),(1733,9335178535360133865660),(1736,9445818456959444689056),(1737,27716804695),(1738,1139534415213011140),(1739,1153060607592603709),(1740,7584145495),(1741,1720513061935964326),(1742,15089828501747556081668),(1743,61147003104702565368812895754579968066),(1744,36876406926330942429200416),(1745,1711436586065559597),(1747,68010268698602297355346065),(1748,1153058409375604949),(1749,77380587570812985120424005),(1751,122406174444903459155230726),(1753,1022438075987951764),(1755,1585320401457225760),(1756,7859069662060277170216),(1757,1121515609998917656),(1758,136349710721158),(1760,12876304794493026664514),(1765,8412679160296561352741),(1767,8117549280517546090629),(1768,8892402627796626940069),(1769,34155733464315227883773977),(1774,1139532215585275928),(1776,122060287959187),(1782,13503521126143398363185),(1785,13134536681430517702697),(1786,1153060608667295932),(1789,10920927384338698674184),(1790,1711436585125765173),(1791,210015110439015),(1793,945823973447362953717261746220),(1795,193520556802128),(1799,33249260383959851418828825),(1801,11363505130768278126597),(1805,117661570228375),(1809,1720443784716410974),(1810,175928370397209),(1815,1842030525804879918),(1818,2150190453584401461496005454520324),(1819,1711436585126027349),(1820,262472608284849956897687650308),(1822,436875554885779481),(1827,1720571877821046854),(1830,13135613059886018633764),(1833,14094852772111974023247),(1834,1567320846489067599),(1835,89471357796387604540751878),(1843,1387164214124453908),(1851,1387137825308483604),(1854,10920963408737201324040),(1855,210014304976943),(1856,1139536064882180192),(1857,684626311486185496),(1858,9003096605238333579460),(1861,1657386792527724585),(1865,981897982156013608),(1868,1819512527668027438),(1869,8264952076524132671509),(1870,9335137996365947764900),(1871,8855247886883912065045),(1872,8412399899736201928725),(1875,92369244815400),(1880,15089819494548301324294),(1882,27917778992),(1883,202317723697199),(1884,309517049565681176276105658421),(1890,68725315903513),(1894,1117016417277452433),(1896,76473450434699700238286993),(1905,3023169),(1909,1657386792527716400),(1914,2535563671855448907461402672087084),(1916,9150148068793314353205),(1919,77380144799410672119685280),(1920,270233571506159624),(1924,762659319474213650280250245124),(1925,1139547060267884750),(1926,2150175606465360032561456377667590),(1938,1914091971422199856),(1944,32039855016569794759639046),(1945,1139548161390158012),(1947,3579091732647842619412),(1949,9445872510600199495868),(1952,1044962122512343215),(1953,74357793388417197140197542),(1960,4169401061502011777044),(1961,423381798903734304),(1963,1139544861982810300),(1964,1153058410180968664),(1966,1657454962584191017),(1967,62129789739049),(1968,28723593303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695527 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c07189491125 0x1ba43788ad1020a 0xf9c30b80ad0286 0x11d420e88191932) (w 0x91615080670bda 0x224c133c143103d 0xa8403382450786 0x50c25686e8848b)) (q (w 0x220c05c82a100ce 0x1c1568835048a 0x20f4c1e904f6 0x7a60f4824584ee) (w 0x37ea151c21702c1 0x884156c8ed0d7e 0xade32e806708f6 0x1a0c0c2868b003d))) (q (q (w 0x52c1cf81c3011a 0x15bc3e286910de6 0x105c6fd84370d8a 0x2e443f822100ce) (w 0x432e8171056e 0x1f2a00fc27d061e 0x4340e781410ece 0x19c20b83fb06ce)) (q (w 0x220c44980b90442 0x1974255801f1d02 0x7e13e830f0002 0x250c26983ad1d25) (w 0x1a6c58387bd02aa 0x105c1fd82dd09b2 0x20bc061847b0172 0x432e801f106a)))) (q (q (q (w 0x134c1d68d54803f 0x13a2046c1551286 0x1afc475877d1b2e 0xb7423d808d0f5a) (w 0x277420b83fb02e2 0x7c05187dd0fd6 0x1c000830f05b6 0x2a432e827d04f6)) (q (w 0x21fa00fc27703d2 0x30c44980a30476 0x23b41108baa830b 0x20c444987e71b96) (w 0x9dc0568001045a 0x7c1c184730056 0x7a4054827d0cba 0x222a00fc27b000e))) (q (q (w 0x1fcc44d823b045a 0x445a827d061e 0x7a613e87f2839f 0x20f445a80010476) (w 0x265443e42b79116 0x2d2444d42e182e2 0x107417087af0786 0x30ba1a6c4750542)) (q (w 0x20f41a6841d08ea 0x1124340434d8bda 0x1bbc309435385c2 0x2a415b834d0fe6) (w 0x22d4000883d039e 0xd3423a82e0869b 0x2a415b841d0542 0x20f445a8001039e))))) (q (q (q (q (w 0x9ec003801f04ee 0x24142268020803f 0x123c30e8c01102e 0x73e03389a30043) (w 0x1b8439684531c99 0x1e215bc6e3135a 0x264c64d8079877e 0x104c1a6c3c30902)) (q (w 0x22d411d888a86b3 0xd7613e87f30002 0x32dc34d80db0e61 0x2be446982a106a6) (w 0x22d42fe8c9b0902 0xd7e1e18413029a 0xd7c03c80c516f1 0xd7e2f684130786))) (q (q (w 0x9c46982a1039d 0x5341ae835f1136 0x40b8827d0fe6 0x21cc462883d04ee) (w 0x9ec00388b51152 0xfc412141cf803e 0x19c6e98953096e 0x1ba444986f50736)) (q (w 0x90e0a68c970542 0x16bc1f88751096d 0xe6c0338dd301ce 0x88445c889f02e2) (w 0x33ca121c243029a 0xfac2d182970bbe 0xb5c3c784810dd2 0x69c0cc80ad0de6)))) (q (q (q (w 0xe6c0338c5301ce 0xc3c6e581851126 0x8840a682430bd2 0x9f40e7827b0002) (w 0x1fda121c00704ee 0x1fac3f38c97061e 0x9f40e780070486 0x229a121c2770002)) (q (w 0x59c384435d898a 0x1b0408241678542 0xd7406f823f015e 0xa841cd814d02ce) (w 0x31c226854b01da 0x168c0d5839882cf 0x23f43c487571bfa 0x53434d869f0d46))) (q (q (w 0x1b2c2868aa48357 0xb0a080c0af0202 0x1d5c37b86870546 0x5340838d9d0732) (w 0x3b62a580ed0542 0x1a6c0d589951ccd 0x11340b3810101da 0xa842a580c711fe)) (q (w 0x5341cd80271082 0x20ac41a87dd1062 0x9ec00382431072 0x9dc000827d039e) (w 0x31e1108a96804f 0x2774076c4810ff1 0x59e05680b30203 0x40605680bb0201)))))) (q (q (q (q (q (w 0x6ae11082dd0595 0x15342c08c0b1351 0xb7427442438fc2 0x2f40d58e990486) (w 0x5c43f0867514ee 0x1fdc08081670442 0xb744ee40bd992e 0x40605682d714fe)) (q (w 0x8840b88059034d 0x23ac05e81010fd6 0x9c1f782db018e 0x1c3f582770002) (w 0x9ec13e87dd039e 0xa0c55640bd8292 0x31e3f585fd13ba 0x31c1f784150699))) (q (q (w 0x325c11087f7017a 0x9ec00387dd0fd6 0x9dc000827d039e 0x19c62940bd804e) (w 0x73c13b800102e2 0x219c2da40c7817a 0x400380c71106 0x9c1f782db04ee)) (q (w 0x4b441740c7817a 0x1c063882b106a 0x9dc00081cf04f6 0x2f401383ef05b6) (w 0x39c3798e24818f 0x2e4441822100ce 0x1c06380b9105e 0x73c13b800104f6)))) (q (q (q (w 0x31e0138359017a 0x1fe464d80c500f1 0x4061e1841301cf 0x19c18589871ac9) (w 0x306448c4167829a 0x19c4b780db18aa 0x220c64b888e8357 0x2a3411d88b88487)) (q (w 0x112407342438486 0x90c20983c302ce 0x40e780070bfa 0x31c05e802704ee) (w 0x4044a989cc81cf 0x152c31a882f0f4e 0x53430e82a1151a 0x31c07388351082))) (q (q (w 0x9dc0008027017a 0x9e0e7827b000e 0x2f60a4849712ad 0x95a063c09d0001) (w 0x2282073c27f0b8a 0x50c3f441018476 0x90e11d888082cf 0x22b4187889106b2)) (q (w 0x9dc3f48001192e 0x9c450883304fa 0x1c13d801f039e 0x9e11d8126803f) (w 0x1fa40e7c353141d 0x29541ee82a104fa 0x220420989390b2e 0x149400388a1004e))))) (q (q (q (q (w 0x12ec34e4027803e 0x35a40ac861d1ca6 0x1df438487330f5e 0xee416e82a104e6) (w 0x22944318003062a 0x1fa2139c1a502e2 0x624150827d0e36 0x228413988810056)) (q (w 0x69400380271122 0x9c13d8832804f 0x8ec3f34027848a 0x9f407d42739126) (w 0x2c446c8800a81f7 0xb0c0858e8284ff 0xc7a141c6f70d46 0x274c22484c90716))) (q (q (w 0x284c14187110f52 0x100c13f814102aa 0x174c3e1845d05ee 0x3ec66e84170ba2) (w 0x9dc00080db0542 0x9f400f85250cc2 0x9cc00040fb84de 0x9f413b8023061e)) (q (w 0x3ec05485e919ba 0x1494330893b000e 0x30a07dc5fd003e 0x24ec2f48cdd04f6) (w 0x9fe2fe85250cc2 0x2e415081430869 0x9f413d87dd105e 0x406d85fd1276)))) (q (q (q (w 0x2a4292866104ee 0x3ee00f80fb04fe 0x1c5413fc23b0e79 0x386c07b87130e06) (w 0x1f0c28a804d0b16 0x17f449d80070ba2 0x198413b800101f6 0x9ec13e801f0a4a)) (q (w 0x24c139404d84de 0x3ec049883081f7 0x3ec6b187e681f7 0x9f413b800101b6) (w 0x13466e802304f6 0x7c29286611276 0x61207dc0070bfa 0x2a2139c001061e))) (q (q (w 0x13466e827301f6 0x24ec003827d04f6 0x149433082770bfa 0x952026c027003e) (w 0x1ebc34381610802 0x184439786ef0d36 0x20e4415883506a2 0x3ee15080b91062)) (q (w 0x9cc05480310045 0x24ec13b827d04f6 0x17f400f85250cc2 0x3ec11d8027000e) (w 0x1c01182730152 0x42fe893b04fa 0x1494013866104ee 0x1a9a018c27b003e))))))) (q (q (q (q (q (q (w 0xa8405c80fb8286 0x1bb44b28a0282c3 0x220c0b8814319ee 0x12141508161105e) (w 0x24e42e980a90812 0x1c0188cdd082e 0x42fe893b009a 0x1494013866104ee)) (q (w 0x252018c27b003e 0x105c0cf866f03de 0x1f9c1d885bb0b7a 0x2d240a087b90422) (w 0x1ebc15f86b9057a 0x18bc150877d0dde 0x1fac4ee82dd0002 0x9f413d87dd000e))) (q (q (w 0x9dc2fe893b009a 0x7c29280270cc2 0x17a466e80a2809b 0x58402680a882c3) (w 0x19842fe893b04fa 0xc400f8525004e 0xc624280fa804f 0x3022026c4491609)) (q (w 0xfa20b0c26b10da 0x4e601385fd0272 0x9c0cfc27708d9 0x223c11d86d683df) (w 0x7bc135c8b91082 0x400385ed0bd2 0x2daa139c27b04ee 0x53405c8497009a)))) (q (q (q (w 0x2eea026c23b0ff6 0x2eb45b582970892 0x2e40268727092e 0x16d441a404d829a) (w 0xfbc16d804d10ce 0xa0e0fe8648809b 0x112453885c100bd 0x28443b189ad0506)) (q (w 0xb7400085dd09aa 0xb740b880e68507 0x162c6ee8b0481cf 0x1fac14188110e4e) (w 0x9c02687db0fba 0x4139827d04f6 0x1c00f852504ee 0x11bc2418d38809b))) (q (q (w 0x1c9c0fe8bba8507 0xc2e40382a3960a 0x1c3c2078a290d89 0x26942f1818d04de) (w 0xa0c2c583071022 0x534033830b0892 0x1344ee8883105e 0x104c01385fd04d6)) (q (w 0x4139827b19a6 0x1c00f852504ee 0x9c24082a2809b 0x9cc29282770002) (w 0x22cc34e426b803e 0x23ac48d89530cf2 0x1afc35e86c5016a 0x5c42d48b7b17c2))))) (q (q (q (q (w 0x19c2478019194a 0xe2c2948f3684df 0x8446f685bb0ef6 0x15dc40884d504de) (w 0x123c3468ca50032 0x21ec000859709fe 0x1c45c889f119a 0x53413d884100ce)) (q (w 0x2ce413b826b0dae 0x12ac21285250bfa 0x9cc0268cd304fa 0x2fca026c027003e) (w 0x9ae033870f007e 0x9dc000825d0099 0x2be464c404d804e 0x162c18389a484e7))) (q (q (w 0x1c24406826a8507 0x9ae0b8869b0d7e 0x9cc5bc80c50e31 0xf0c09c83cd0506) (w 0x8ec44785ed0826 0x22e4292809d0002 0x227c13e87f7000e 0x9c00f804d0cb6)) (q (w 0x13432d81ef06f2 0x8f4232409d803e 0x53400c84330e2e 0x84c10c848f00ce) (w 0xb5c74c877c8273 0x2d4624826b0cea 0x9bc1098139015a 0x123c65285e309aa)))) (q (q (q (w 0x4e60a681710b52 0x19d45f989e90d05 0x20442bb8433016a 0x40b885a90272) (w 0x19c65282770c2a 0x1b5c0a6827b1082 0x22e443d88cd0576 0x14942cb800709fe)) (q (w 0xfbc00f804d0cb6 0x1e013809d091e 0x914003825d004d 0x7e4d388e2800f) (w 0x260a013c25d0fed 0x2e4103404d9752 0x4e623d817c813b 0x45c036806905a5))) (q (q (w 0x1b624383f480d3 0x17b41e1841307c5 0x7be079837e82fb 0x81e2398ba109a5) (w 0x4400a854710c1 0x9ae23b84730016 0x30a20f7c1ef1851 0x2ffa0f7c1ef01de)) (q (w 0x334417426f878a 0x9de5128c4484e7 0xa8e110839b0179 0x20ba185c4831215) (w 0x2c636431585ba 0xd36008868e863f 0xd320ebc1d71125 0x5540d7434d802a)))))) (q (q (q (q (q (w 0x2c444a1834c835f 0x328a1acc155035e 0x15fc687435d875a 0xc7e008831e86bf) (w 0x38921b5c57f1401 0x161c68743798dee 0x27821ccc38d0713 0x11f41a643a38532)) (q (w 0x2a3443f43b388d6 0x1cb43d48276879b 0xa8412986e10d0e 0x2e434d8b0684ef) (w 0xf761088dfa879f 0x388c1efc91d171d 0xfc623a881887d3 0x22d41facc1f19ed))) (q (q (w 0x102615083f48803 0x108e2f4865d0c31 0x8742a7817515fd 0x10e62ff8aee8867) (w 0x30c01584810855 0x2d2458d80a9107a 0xfbc56f87390f6a 0x6ba061c007106e)) (q (w 0x2c4474981af88f2 0xa221fc4171286 0xa1c3698d0f1a46 0x1bdc3568cf70276) (w 0x2c9c3db8217043a 0x5342bc849718c6 0x1edc3b88e4688bb 0x18c4325884088d3)))) (q (q (q (w 0x1f0414b84490a92 0x251c475861107b6 0x2c3c749446b8172 0xf8e2c483e288db) (w 0x28dc711420d841a 0x16240be447d892e 0x170461543b38766 0x17405a8108890f)) (q (w 0x13160698db88213 0x132c263c26f159d 0x11d4066893105d2 0x50c3de87dd1016) (w 0x17dc4198141028e 0x35400044d5905e 0xc6618c800081ab 0x20da274c2a101a9))) (q (q (w 0x20f43318579000e 0x10fe0aa843e89db 0x2b9c74984771dfd 0x14262528b948a0b) (w 0x20bc0b6c16d1081 0x1a8437a8d368a27 0x32c54480008a2b 0x9cc056884108a6)) (q (w 0x33dc24b801e8197 0x21040b6882f09d2 0x210200fc0cb0fba 0x144c3fc84490692) (w 0x67c420401f803e 0x5b64a383fc8197 0x19420cfc5cf1695 0xabc00042738bee))))) (q (q (q (q (w 0x9961328000855f 0x206cc24901b1 0x17ec000426184c2 0xff62fc80008693) (w 0x213ac2750001 0x60c00042418482 0x61e12481868307 0x2a7a159c2b30001)) (q (w 0x2df400045138492 0x146660980008a2f 0x2290c9ed0001 0x9245ae4525938a) (w 0x150e1248d5c8a53 0x22a3cc110001 0xfdc000454d9972 0x153e1248d4687ef))) (q (q (w 0x3a6a2a8cc0d0001 0x92474f45618492 0x15ce12489e48ac7 0x2cd22c3cb730001) (w 0x92429f458b8492 0xc3e124830e8a7f 0x2124c2490515 0x166400040338066)) (q (w 0xb944de8c708003 0xf642e483a08517 0x2234003888485cb 0x157c2ee8a7a8b27) (w 0x27022ccc52b1632 0x22522d3c225073e 0xf8a2d7c5930006 0xf8e20883c30bee)))) (q (q (q (w 0x58a111c29b0445 0x1fd20b1c99511fa 0x187470145b581f6 0x11542268bee8b7b) (w 0x187431b8635046e 0xb346748d948b87 0x36dc55245d1900a 0xe00184448bc7)) (q (w 0x365465b8b6d0b11 0x2302222c3c30822 0x14422fcc8d11b32 0x12fc20745fb82e2) (w 0x251c305440b8816 0x5ac73e45fd932a 0x2b9c78584d28c17 0x30dc24589c88c27))) (q (q (w 0x1bbc384874d0582 0xa845fe46158292 0x1c14288948c3f 0x31f452e82e68c57) (w 0x19c37c86750602 0x1a0c07482628c5b 0x2adc05a80af0c5a 0x23f42e140e980ce)) (q (w 0x98e37686ef1236 0x18dc622834b0ab1 0x254c0b045598542 0x15643d187a7140e) (w 0x1a0c5eb86d30ef2 0x3a40b5826319ca 0xa8430e814d00ce 0xa846fa889e81d3)))))))) (q (q (q (q (q (q (q (w 0x9f444e4161852e 0xf7e1ef8dfe84c7 0x319a2bdc57b1b3d 0x7f412745c38292) (w 0x18b6150891e83fb 0x5bc2e3804b0f25 0x18c612d825502d6 0xc7e1e383c5063d)) (q (w 0x35e21e2cad30b45 0x31f22d5c5ab180a 0x16ac33c869f0ade 0x1176071845c8b57) (w 0x10445738b471d25 0x126c250845a8c77 0x18f60fd846488b7 0x99201dc03b0cf1))) (q (q (w 0xe7425e41838306 0x18fe336810a897b 0x20fa23fc47f1859 0x343a262c4c501da) (w 0x15e40a486418736 0x12140038837107a 0x17fc20984c519b2 0x832328c83f0786)) (q (w 0x194441983fb1026 0x17fc20983c30bda 0x2072328c4c5107e 0x194441a84eb05ee) (w 0x12140038837107a 0x17fc20984c519b2 0x32da328c3c3107e 0x336425584a701f2)))) (q (q (q (w 0x1d541e185ff098a 0x194441f84130cb6 0x174409485048ccb 0x1d545bc86651066) (w 0x194432d89390a56 0x20fc20983c30bda 0xd52262c4c5000a 0x20fc00f88330ff6)) (q (w 0x2a1c31d4505898a 0x13a43db86610dee 0x83460388e30a66 0x141424284a50946) (w 0x210420983c30bda 0x1c262801f1066 0x13a41ef4505907e 0x128c1068c07106a))) (q (q (w 0xf0c0038837094a 0x337441e88410826 0x131400f88330a0a 0x20cc1aa883f0bda) (w 0x20fc3fd84c5003e 0x1ef4535857c841b 0x1c41b82fd02aa 0x20c40718141107e)) (q (w 0x30a1aac83d041a 0x83441883550cc2 0x54c3ee40c3907e 0xeb426340c38186) (w 0x7b415f853509d2 0x1edc37b841d0bda 0x210410688311692 0xce441a41ed907e))))) (q (q (q (q (w 0x1ec43b581ed09aa 0x13b4420883d1692 0x132c266865d0cc2 0x1c41b83d10186) (w 0x1074255820d1062 0x2e445a440c3907e 0x30e23a80c283db 0x20dc415883908b9)) (q (w 0x20fc13e87dd000e 0x30c419820d1062 0x20f4215802a8673 0x120410688310672) (w 0x20fc06188330196 0x196c680883c8673 0x30c41980cb0672 0x20c441f8007106e))) (q (q (w 0x1c5d240c3841a 0x20c40618485107e 0xe142d94339841a 0x157c2158ab306f6) (w 0x20f432d80c30a56 0x20c4015883f0672 0x9f441f40c3841a 0x1f7404982448673)) (q (w 0x210410688310672 0x1f72061c83f0186 0x83641f827d07ea 0x20fc10682a10489) (w 0xe8462b8f08841b 0x171c36686b10172 0x10c5dc43558b8a 0xe165a0850306f7)))) (q (q (q (w 0x9121d0c14d0c81 0x1edc343883f06aa 0x1dac1c287af128e 0x15e426e898f0f62) (w 0x1964061882f1072 0x17541224355907e 0x30c41783390fba 0xce43ee4385907e)) (q (w 0x192c32e88331c4a 0x85c2a482bd052e 0x20fc1c283551d6e 0x1e243db86870dee) (w 0x834420898f0f66 0x16740ef82bc841b 0x15e41068355843a 0x1ecc3c487b70dee))) (q (q (w 0x196c215420d931e 0x138c00f8832870b 0x20c41dc88d6803f 0x1cd441f8385003e) (w 0x83441e80c3105e 0x1ec4471884087bf 0xe1441f43df87be 0x836106883d07be)) (q (w 0x20fa1efc0b9160d 0x10ae41b83f5800e 0x125c419420d841a 0x131620c876088bb) (w 0x13d416b816905c9 0x369a172c0b909e6 0xdf418844c78832 0x10e62ff84170872)))))) (q (q (q (q (q (w 0x19741fd8acf0991 0x28044c18841067e 0x166c3de81d90936 0x20ac41c8d050b42) (w 0x13564198417090a 0x19242668297150d 0x194c420861b0cba 0x1e3c37b85791bfe)) (q (w 0x13a620b87831236 0x13543de838b1945 0x105c25084e91a0a 0x125c419883f0bd6) (w 0x20dc2bc820d090a 0x10e474944d587ea 0x1ef465183ad074e 0x1e2441f84171a0a))) (q (q (w 0x20dc2bc8be90f66 0x2b4a22ec48508ba 0x13a410b8eb7139e 0x137441585eb0286) (w 0xfd441b820d090a 0x131c3ee883f0376 0xe2c1cb839f0f7a 0x126c24b8833090a)) (q (w 0xfd422e84d50942 0x85c2d044c7841a 0x131c41f85eb09d2 0x117426a84971066) (w 0x20dc10684850af2 0xe1400f43f587ea 0xb641ca831a803f 0x132409088dc88bb)))) (q (q (q (w 0x20fa090c5df080a 0x7e1fa883d003e 0xfd624d84a10659 0x83400f849f1061) (w 0x8365af8d04803f 0x101600383370871 0x181c1e580f7081d 0x131e122883e8873)) (q (w 0x20bc19c87dd0a26 0x11ec42084490186 0x32c41f4339803e 0xce4419862f0197) (w 0x1c631883689ab 0x13a63a5891b107e 0x20cc224839b1c0e 0x20fa276c01f0672))) (q (q (w 0x20cc276883d03fa 0x135442080c30672 0x27ea281cea709db 0x7c224883d09d2) (w 0x20cc28187dd029a 0xacc127401f8672 0x2104276883f003e 0x200200fc0c309aa)) (q (w 0xce62bc85c11b12 0x18e46a984e10d5d 0x135647e84530542 0x271a1fac22307e9) (w 0x2ec14544e18736 0x210404e86588517 0x30c41784170846 0x1c29985ff106a))))) (q (q (q (q (w 0x131c41f801f0b2e 0x196405c812c813b 0x30c417882b1072 0x274419801f106a) (w 0x68a04ec83f098e 0x1b0c344412d8eee 0x135c2738763135a 0x7c41a8007106e)) (q (w 0xc5412280c3105e 0x20fc00f88350186 0x122c3bb87728347 0x5343a68769176a) (w 0x30c417882b08d6 0x196400f883509ae 0x20dc41e865b0c5e 0x4b41ec448b800e))) (q (q (w 0x9f43ee80b9029a 0x1d8c4d989ad12a6 0x5d424587c10eb6 0x20e40d184c702ee) (w 0x30c41783151056 0x20d426b809d0196 0x20fc0038837003e 0x131c2358658825b)) (q (w 0x196c41b812d0e12 0x20bc065883f000e 0x7c41a80c3062a 0x11b2065c09d107a) (w 0x27441e866115ce 0x32c4198417080a 0x20bc23583ce825b 0x7c41a80c3062a)))) (q (q (q (w 0x4b40a987dd048a 0x20f4330843f0f7a 0x20fc0658833013a 0x197c159864a813b) (w 0x27604e842a8197 0xbec05886cb0435 0x1db41a883d5063a 0x1ccc39b89471376)) (q (w 0xbf426b83b90006 0x1aec35b8302825b 0x126424e84bb065a 0xfcc6ba8d150c3a) (w 0x9f417e87dd025a 0xc4158839062a 0x1c41b84d70772 0x20c4061882f107e))) (q (q (w 0x7e00f8835013a 0x266204ec46704d5 0x1e3406b40c388ee 0x5d62518798825b) (w 0x175c2528aed0241 0x338c5f841a38bbe 0x17cc239897b0c92 0xc0e2bc85a684d7)) (q (w 0x1a0a038c0710055 0x1da18acd6f0cea 0x1de2bc89b31236 0x7a1a8c21706f5) (w 0x19428543cf95ca 0x6340cd801f00cb 0x18c43728506831b 0x171c11e823f02de))))))) (q (q (q (q (q (q (w 0xea1ecc25504b6 0x6e190831b0036 0x239a01dc449123d 0x2302190c94711fa) (w 0x3ae21f9c89d06ee 0x191a1dcc3b90542 0x14ac32d84f50bba 0x11ec1c2442b8abe)) (q (w 0x98c1228c27030a 0x4e221fc27b0c02 0x37ec10f87c70762 0x9ac14b82e10d7e) (w 0x19c20e8473048a 0x10fc295889303ae 0x98c3f3827b003e 0x2eb406341398cb6))) (q (q (w 0x224413187e70a56 0xd5c387443f8272 0x1b1c0868d6f06af 0x152427287650d46) (w 0xa5c14c829f0c96 0x372c0338481087e 0x224c06384d7030a 0x225442f88970a56)) (q (w 0x22440a6865b000e 0x98c3f381a50272 0x1b1c1ab810c830b 0x152427287650d46) (w 0x225c0eb806712e6 0x196c13187e710be 0x1c44a84d709ba 0xa5c14c829f02e2)))) (q (q (q (w 0x224413187e7029a 0x56c2a741d78272 0x17a4003842b0b32 0x187c43f415b8cb6) (w 0x26544a388ed0516 0x75c05a8d6f0d36 0x53414b815b1126 0x6143f381391122)) (q (w 0x56e131865b034a 0x16e05a805b156d 0x1a8c3638c7d0629 0x15242d241d78dee) (w 0x1d945f68c9105ae 0x14a44498dcb03ae 0x2e4057887f0902 0x225442f8897015a))) (q (q (w 0x4e4448814d000e 0x98c32d81a50fce 0x19c55b41d78bd2 0x1f9c09c8891029a) (w 0x56e0eb815b04c6 0xe1427b83e10849 0x56c0b48dcb0abe 0x4e432d85e91eb2)) (q (w 0x9140c28263034a 0x56e32d83f68273 0x4e40c2c27b003d 0x226c315801e8273) (w 0x121c61241d78272 0x1404792869e86af 0x19c55f8adb021a 0x143a1c2c14d0442))))) (q (q (q (q (w 0x1f9c585878f0d46 0xf86003889504c6 0x26cc4ca8e7707b1 0x225c37486ed0dde) (w 0x2e4003889510be 0xf821ecc2630fce 0x2e41ec81610a92 0x1f9c09c889b0442)) (q (w 0x224432e801f04c6 0x3b8c37443d983ae 0x22541ad82971616 0x4e444d8221000e) (w 0xf860eb8891003e 0xf84449857910a5 0x226c1108007112a 0x21fc1c180ad003e))) (q (q (w 0x75c448813907b2 0x189c268889287c3 0x58464586451356 0x11cc05683e10a92) (w 0xf6443f8383083a 0x7c09c889b0bd2 0x9140eb88910cba 0x9ec13187e70286)) (q (w 0x58613c801e8273 0x164021c0430639 0x9e65c5865483af 0x3be07780f310f1) (w 0x3ce31b856904b1 0x4460b881111bf5 0x9666728e2f057d 0x3c63cd880b01e1)))) (q (q (q (w 0x32a0b3c14902cd 0x92a065c47b0ace 0x30a18ec275048a 0x67c32640c38cbe) (w 0xc2e199830a87b3 0xcf21f0c52d1295 0xbd219ec4a3094a 0x109600384e30c12)) (q (w 0x10ae1bf84e310f1 0xb3c317842510f1 0x4a45a3442586fe 0x209c32f826b0f2e) (w 0xbd41798411084a 0x1096167837f0856 0xac215c27b1045 0x5941a98708887f))) (q (q (w 0x1c7c122801f1b0a 0x1c20e827b0fb6 0x1c6438982d71046 0x109438e82e9087e) (w 0x36a221fc2f3059e 0x10fc1bf86610a56 0xbc221fc2cf1046 0xdfc29585eb14c6)) (q (w 0xbd4167843f1046 0x36bc5fc443f887e 0x3cc165825b047e 0x31f40e3814d02ca) (w 0x1cb436386870f4a 0x31c5f681710eca 0xb14375827b003e 0x1c4c21f874505ae)))))) (q (q (q (q (q (w 0x186c003871f0826 0xbd41e185ed088e 0xb3c38e88230bfe 0x16e435f83dc81e7) (w 0x7c2ca877d00ce 0x14c4197829704c2 0x357c61e8b7919c6 0x209c32d893905e6)) (q (w 0x72416b837f01e6 0x17b400383c30e26 0xbd416788230826 0x3ce16787db0e3a) (w 0x9120b2c7db059d 0x361438488eb17da 0x1c4c16b80070e3e 0x61443c816501e6))) (q (q (w 0x912079c2cf1046 0x17ac3ed8a750172 0x1c54229861d059e 0x337c38c843f0e8a) (w 0xdfc16a8bd501e6 0x1bac30b80e882cb 0x137421f8745058a 0x1c64003871f0fb6)) (q (w 0xb541bf852b19be 0x3cc16783d117aa 0x594122827b003e 0x21e4079837f0a56) (w 0x2f240be887881d3 0x1c72079c0e907a2 0x3cc074828f0056 0x146419e812081e7)))) (q (q (q (w 0x105c1fd847b0a4a 0x197c41180070bfe 0xdfc11d80c70e8a 0x1f6c074828f0e26) (w 0x3cc38a80030e3a 0x3ce2158719003e 0x1e620b2c27d10f1 0xcc419a833b02b6)) (q (w 0x56e38c837f01e6 0x345a015c58b0055 0x9ec01541c78be6 0xb541bf879902b6) (w 0xcc419d833501d2 0x71a015c71901e6 0xac38e88790826 0x3a438c80f305a6))) (q (q (w 0x56e4a981568057 0xb420e3c2dd09b1 0xac43087990836 0xcd419887190676) (w 0x8ec0c241c981e6 0xcd4198833b0f32 0x1cf4015871501e6 0xf842c5402b8392)) (q (w 0x72401587128393 0x3a416a837f0f32 0xcd419887190676 0x3ca015c24501e6) (w 0xcbc13940f38026 0x8fe23c835c8393 0x7ba12fc5f104bd 0xb243644017802e))))) (q (q (q (q (w 0x98629c8bee83df 0xdaa00cc48d0031 0xa840b142738b02 0x9ee22985d882c7) (w 0x2e620f0c44d03c1 0x544034428f8c3a 0x4862eb812080d3 0x7a0a7c21f029d)) (q (w 0x14c400f42818502 0x8be117801e8593 0x7a118c231003d 0x14b400f42cb8a5e) (w 0xb46291801e859f 0x7a198c527003d 0x6d400f4235846a 0x8ae115801e836b))) (q (q (w 0x7a114c229003d 0x1ac00f406f80de 0x65e0cb801e80d7 0x7a0cdc19b003d) (w 0x60400f417f82fe 0x7e0dc801e8303 0x61a0c5c1a50315 0x69411c4187834a)) (q (w 0x8e60d285328373 0x7d2039c1a500e5 0xac43c41a58a72 0x13e40f581868057) (w 0x1fc20f5c5eb14f6 0x59413f41f580b2 0x7ae29581ea84ff 0xdfc13f871310f2)))) (q (q (q (w 0x21e40c282d501d2 0x5c403389f284ff 0x1d140c281eb0e26 0xac53f80ad12f2) (w 0x1cf416a80e906fe 0x9fc38a83c302ca 0x188465f427f90f2 0x34545668e350dca)) (q (w 0x2bf426b87090e66 0xb84088821905fa 0x14ac164871300ce 0x1c7c2ed83b70c32) (w 0x1c2f6866112f2 0x1c741bf86eb058a 0x1cf401582a104fe 0x11d41f280ad02ca))) (q (q (w 0x21e2088c87901d2 0x9da088c111083a 0x641968e350aaa 0x19c4ea89a315fa) (w 0x16c2d485ab05fa 0x1c4c0a682a102e2 0x1c38f818503d6 0x3a41bf86eb058a)) (q (w 0x1cf413f871d05aa 0xac088874502ca 0x8ec389402b90f2 0x1c5443c818503d6) (w 0xb54074837f0056 0x21e2015c1650e7a 0xf3a074c02b048a 0xd24132402b8056))))))))) (q (q (q (q (q (q (q (q (w 0x17bc5fb86748223 0x7ae003868482cb 0x8ae118822b03a1 0x28c20d3c221034d) (w 0x26e2118c773071a 0x16fc2a482310b2e 0x114414b829f11aa 0x2da45088a4d0892)) (q (w 0x23ac288877d09aa 0x22ac07e87e1128e 0x1852118c17105ba 0x28fa132c8c905ba) (w 0x9920fac70f03ea 0x2192132c299053e 0x1c141328323072a 0x1b9438482dd02b2))) (q (q (w 0xa6414f86bf03ea 0x39c05d88c90166 0x232414c81f503ae 0x39c05d80b305ba) (w 0x6b20ebc7090d7e 0x1c2435f80590086 0xdbc4d8855a8087 0x2c8452683050646)) (q (w 0x94c37082b70e5a 0x5c416e81bd047a 0x19d45fc8eb4835b 0x1dd40ac8705035a) (w 0xb740b88043175e 0x2cc05d878503ae 0x3f43f088c901ce 0x1cb46f98252835b)))) (q (q (q (w 0xf54397872b0d0e 0x11741c6874117ca 0x10c0ac81ad0636 0x3f43f0870903ae) (w 0x2ec0b882dd1192 0x39fa05dc23101ce 0x281c55286cd06da 0x1e0c3c38baf1236)) (q (w 0xe6c0d38e8b00b2 0xf642a4855f11a2 0x4dc017807d030e 0x53c3ea81510556) (w 0x2da446480fd0fc2 0x22342288449128e 0xe6c7ae414f815a 0x69e45588d11372))) (q (q (w 0x11e44e82fd008d 0xbaa0bac4a502e9 0x249c44686970786 0x105c28441ad865e) (w 0x6440128290837b 0x28746958add0362 0x361403382fd0e6a 0x11404a4025940e)) (q (w 0xb40c340458132 0x74408e80e8805b 0xa0208ec19d0342 0x67600386190472) (w 0x29a20d0cc5f18f1 0xce43c841d185de 0x1dba0ebc9b31236 0x7d648d898f17ce))))) (q (q (q (q (w 0x8c60b88bbd1641 0x5c40d881f50d79 0x330466d42658442 0x1d541e185ff01f2) (w 0x34c07442778cb6 0x682076c0ed1326 0xd0439041a18786 0x15e45648b0a84ff)) (q (w 0xade13e88aa8523 0x3ca162c58512d5 0x572079c009001e 0x8ac2798cdf02be) (w 0x25fc626828d0bba 0x17c42af862f01e6 0x129443440f3859e 0x57e01a818682bb))) (q (q (w 0x54008800b01d1 0x461be85748017 0x2a00acb470015 0x33c00a422b95ce) (w 0x7c200ac41115ce 0x33e0bf807d045e 0x6a0bfc8e50659 0x1dd200dc0b307a6)) (q (w 0xd32059c17b0d62 0x11404b807f010e 0xeb41d3834c810f 0x2cc2ac4087810e) (w 0x2ce0818156812f 0x40e74c828b0ce9 0x168a067c56d019d 0x13671b8eeb009a)))) (q (q (q (w 0x2a0abc2b70fd1 0x54461641f18756 0xa365d787928517 0x60e1fe82af0305) (w 0xabe149831d0581 0x22f215bc0ad0491 0x1bc1bf42d580c6 0x3c074406f80d6)) (q (w 0x2f1a004c0130012 0x2a8401582d7018a 0xefc20782f7061a 0xd8c005400f8786) (w 0xae06980848027 0x46a042c5f703a1 0x27e09f813d013e 0xcb2062c25917c9))) (q (q (w 0x12241ca84af04b2 0x79c01683d88237 0x193409b85dd005e 0x2bec32b402d8be2) (w 0x6140b087f4805f 0x4fe11e83a2827b 0x1bc437a8ad102b5 0x124c2bf83a083a3)) (q (w 0x8f6620886a83cf 0x3282175c49306bd 0xa643a7817f140e 0x2f40a484b705d6) (w 0x112c1cd8497175a 0x5fe1f782db08a2 0x1dac08683170329 0x1edc3d889830d46)))))) (q (q (q (q (q (w 0x343c4d48657071a 0x4fc353829f15f6 0xa043f94195829a 0x1a8c3c489530166) (w 0x1f8c3db87b30f6a 0x2eb414f829915f6 0x21cc4688007117e 0x2ce228844b02fe)) (q (w 0xa7c4cd80131305 0x1a1c0ea4013852e 0x3cec009417f8dee 0x2c140f982970532) (w 0xe62009cbad0012 0xb3c74e41d58926 0x96c45b82d702d2 0x265405c861116ae))) (q (q (w 0xde2140c2bf0dde 0x12dc0318757044e 0x30241c686d9182e 0xa7c74c89830cfa) (w 0x23242cb813f0502 0x56a031c0b910ee 0x195c3db87b50d46 0x6540e882c11bda)) (q (w 0x1dfc05c8597092e 0x61446488770daa 0x75422584510166 0x1144059818500c6) (w 0x1ab404f40638896 0xbc4d487b703ee 0x125c017c1bb0b0a 0x160c687409f8d52)))) (q (q (q (w 0x322059c493071a 0x33c50f40c98bc2 0x2445b8c3f0abe 0x18e031813c819f) (w 0x1dc43db8be31769 0x524031413d8eae 0x246c47481b680c7 0xe24717415b928e)) (q (w 0x124c1c68747175a 0x21dc4648b7708c2 0xa7c14c8672832b 0x254c15f82c1097a) (w 0x26d43db87b50dee 0xe745cd41bb8912 0x33a0eac7d5193e 0x7cc37b876b1762))) (q (q (w 0x26d40dd87b70f62 0x2d6a067c5971192 0x2bcc314858d0572 0xebc0d688db0b6e) (w 0x66c14187990aca 0xa5c06788c10662 0x12240ea8235175a 0x1fd40a68697085a)) (q (w 0x19ca067c88d19de 0xa7c14c808b0b0a 0x2eb405e81d51a1e 0x1a5c0a688c9092e) (w 0x22342cb8cef0fea 0x6b60fc84648117 0x2f4687829f0532 0xe540458497175a))))) (q (q (q (q (w 0x18bc06781950646 0x165c67787f5029a 0x22e2248063111a 0x4ec067c0dd0ce9) (w 0x33420cac1d3007a 0x21920ddc8c10af2 0x137c3a786fd140e 0x53424b8bad145a)) (q (w 0x79c5bb83470736 0x13fc43b88c907de 0x33bc3fa88d10376 0x22c031862f111a) (w 0x1441c384a68377 0x3e4186806b001e 0xb5c5e382f901a6 0x74c37e88650336))) (q (q (w 0x230437b8a070c06 0x7546d087570e9e 0x10b42448623096e 0xfbc1cd81bb0652) (w 0x232434b84ab0892 0x223467787f5029a 0x61404588d100c6 0x1461648938801f)) (q (w 0x3c031c25d11a9 0x27c4c1400f830a 0xa7c14c80b317ca 0x524228844b175a) (w 0x183c0e4879880d7 0x5c45de8bec8117 0x1bfc5fc80bc813f 0x6ee5bb8461071a)))) (q (q (q (w 0x7261a383951411 0x79e593863d1c79 0x1b1c356803d1cad 0x1f8c0b886b50f6e) (w 0x84c0d688b70cfa 0xa8c46881e70116 0x6ec194842d0862 0x2eb414f82990392)) (q (w 0x21dc464825d092e 0x230403383d1029a 0xd1c504408b801e 0xc520d6c1bb0b5a) (w 0x3740ddc6f70d46 0x26d413c87b701c2 0x2cc0d686230862 0x19c0a68bad0532))) (q (q (w 0x232400781ad892e 0x22c1e8825d10ee 0x147c2af82e48117 0xa5c0d341c989b6) (w 0x1bd40e488d10dd2 0x30fc4ca89470f12 0x1a6c34f86a1116e 0x534255850f0476)) (q (w 0x2354045888d0172 0x3c460844904ba 0x1edc06886cc8393 0x2bec59387e30426) (w 0x5345d6829f0532 0x21dc464800f01a3 0x22c44684510896 0x33bc46a408b8392))))))) (q (q (q (q (q (q (w 0x22c3fa825d111a 0x12ac1f780ba8393 0x9440a7874c8177 0x12dc14b829f0532) (w 0x22dc1cd83d10656 0x7241e980bb187e 0x2354007808b0fea 0x1640cc414f84ba)) (q (w 0x2f9400d81590e22 0x23240a4814f092a 0x3c0e4822110ee 0x69a00dc8d10736) (w 0x12dc14b87510f12 0x23441cd84ab0656 0x1e2473b83c480b3 0x88437786f3132a))) (q (q (w 0x52402c84950582 0x114422588770892 0x39c468839b0442 0x974007801b11aa) (w 0x87c593401b8392 0x35ec6e887d50aee 0xbc40c382970516 0x157c7428035175a)) (q (w 0x30fc26d81cd0a3e 0xf4446a80bb116e 0xad40c34059815a 0x3c2248058829f) (w 0x72404587f504ba 0x35ec09a8dd080b3 0x1b7417881870f5e 0x3a140b482d7006a)))) (q (q (q (w 0x136c0e6851f0abe 0x3c07388b7187e 0x7241e8825d11aa 0x6e460801b00b2) (w 0x72443b88c900d5 0xa8c007401b8036 0x16600d8007117e 0x326c52a852b0231)) (q (w 0xf0c0bc817d0826 0x4a035c0090cb6 0x17a4228886b0896 0x1c22488bb0cb6) (w 0x230c02c806b0b26 0x1c12e84ab0892 0xa1444540138036 0x3c22480ad0ff2))) (q (q (w 0x1fda02cc0130036 0x223c3fc80cd070a 0x21cc0d6406b91a6 0x33bc14287f3118a) (w 0x3d7a035c44900d6 0x1c035888b163a 0x6c12e800f00b2 0x4f406240598026)) (q (w 0x53435086a30dea 0x114422580d080d7 0x7a446288730117 0x6c0078059050a) (w 0x6b43f240598026 0x2772062c85b110e 0x2b43fc80c501fa 0x57c27940c58892))))) (q (q (q (q (w 0x34662685dd19be 0x2d0c5f689650eb5 0x5e40be848505ae 0x3b208cc009111e) (w 0x1a6c6c040ed84ee 0x31408c865b11da 0x97400d801300b2 0x1f9209ac449001e)) (q (w 0x4d41f78dbb01da 0x31422484ab0232 0x3c12e801b00b2 0x31600d827d0026) (w 0x21ec46681ad0fed 0x3b620980ec8233 0x46407681fd1105 0x6c00980590956))) (q (q (w 0x466062800f04ba 0x223c441852b1271 0x31408c841b1a22 0x16400d825d0892) (w 0x14ac2af80d0818b 0x432068c65b0bd2 0x1fac033814d00d6 0x34475088b110ce)) (q (w 0x17a432d8b050382 0x22a035c0090892 0x1ac3fb88cd10f6 0x10c17d8f0c80d7) (w 0x1d8c47589b3148e 0xf4c3f08bed0eb6 0x5c416d80e70172 0x9f403583ef09ae)))) (q (q (q (w 0x6c0098059018a 0x1742007c00f04ba 0x220c3cb80150252 0xaa404f40139142) (w 0x326c16b82f3015a 0xf0c0be84130ff2 0x196c58281c101a2 0x29f200dc0090bd2)) (q (w 0x105c21b87c50296 0x221c44087e51d32 0x4c0b881f30036 0x17a458281c101a2) (w 0x228a009c0090cb6 0x3374440401b814e 0x9f400982c914aa 0x1c00d85e90cb6))) (q (q (w 0xecc1c0881c8027 0x1c52a8239084e 0x59c4d440438826 0x197445482210af2) (w 0xbe4021c043090a 0x1c00d81790ff2 0x3b8c12c40598012 0xe7c0a58b1d1a16)) (q (w 0x105c32e84370f8a 0x221c44588810fca 0x61413e800700b2 0xc9c3a386ff0026) (w 0x4e00784490c5e 0x121415080fb0fd1 0x1ae07d87ea80b3 0x1214150805909c6)))))) (q (q (q (q (q (w 0x55426087cc8117 0x1b8433080150ade 0x5c404f825b1146 0x1fe416b80ad0116) (w 0xa84003817902fa 0x1bcc66b408b8012 0x87c03081b10ade 0x101400581af0f8a)) (q (w 0x6f4330888302e2 0x22043f284e3082e 0x10140f8408b8116 0x22040de866119f2) (w 0x22c0c2409f9a22 0xa84221408b813e 0x16602c8188813f 0x1ae24282a100d5))) (q (q (w 0x1fb2062c0fb0fe5 0x1ac06283e901f6 0x128c2c484850542 0x1fe40568059094a) (w 0x624003817902fa 0x102444540598012 0x22c02c85930fca 0x4c13e80598312)) (q (w 0x402009c00f0892 0x7040c2806b81a2 0x242f4865b160a 0x183434d408b824e) (w 0x29f2062c0b9020a 0x3143f587b902e2 0x14188895b01b6 0x4ac1b082d705ea)))) (q (q (q (w 0x33e42698a130282 0xeac0d78645052e 0x14400585651336 0x138c20b81bd07f6) (w 0x17a41e8865b0116 0x59c3384051800e 0x22a411087e900ce 0x31610683de8117)) (q (w 0x112402885610115 0x2d9c365810c8117 0x1edc10b86cd0d46 0x263c4d4813f053e) (w 0x218c452816701f6 0x4062bc87e90ac2 0x1dbc03b835119ad 0x1e3c3c186f702fe))) (q (q (w 0x1384367834b0b36 0x40421784a1027e 0x158443188a502ce 0x22c31787e90af2) (w 0x6c22480511152 0x3c009827d000e 0x68c2b5800a8117 0xa3414b8f330c96)) (q (w 0x175456e86cd0322 0x5ac0b789950ade 0xf7c2ae869b0d3e 0x2cbc1fd878b03e6) (w 0x105c1ac87d310e6 0x22d2080c0090cba 0x1fcc0308101055a 0xd6459787d30ac6))))) (q (q (q (q (w 0xfbc16d865d082e 0x9a418187b880c3 0x1bdc09141058af2 0x342c090878f0c92) (w 0x133426481410716 0x46424281048233 0xfec2f480070af2 0x197420b8359165e)) (q (w 0x53c0cf406180c2 0x15ac39f834f0cd6 0x43c005819d0102 0x17fc030815319f2) (w 0x105c32e83fb0bd2 0x6c028808b030a 0x4c003800f0892 0xf7c56a80be80c3))) (q (q (w 0x25e16f80968117 0x26545ab8e130cf1 0x1bbc07080dd104a 0x3ec67b84350942) (w 0x624150816707fe 0x1843f4856110c6 0x2fe13e800f0026 0x43e150861d17b9)) (q (w 0x13242698141090a 0x1984202800b0756 0x48620b8449037a 0x325c45f85630461) (w 0x2a4c3f941238542 0x4ae03384ac824f 0x49c05c814319ee 0x246c0d241358542)))) (q (q (q (w 0xffc09f86ed0aa6 0x2e4110814319ae 0x4d443587ed117e 0x4d630e800709ba) (w 0xa8409381230801 0x22bc64b88be8247 0x48400381350246 0x1840c48457089e)) (q (w 0x9f405f8013001e 0x17745654013830a 0x159c45086450a56 0x17a432d806b0476) (w 0x197c094801480c3 0x116a00ac7970ba2 0x92c1ff8bdd0696 0xa843fa88771192))) (q (q (w 0x5403c406b8c3a 0x10441e182cd1326 0x3c00988ab111a 0xbdc27588b6817f) (w 0x2b0c40e8445090a 0x10441e18607077e 0x48646088d1059a 0x264c00a8425017e)) (q (w 0x223420882cd1b2a 0x2fe009800f1156 0x2fc46a800f00d5 0x36ac306406b8026) (w 0x43455b869b02d2 0x349c2af82970496 0x2e4033823b116e 0x2ad205fc65f0fea)))))))) (q (q (q (q (q (q (w 0x8d40ba8d130496 0xf7c3ea82b102aa 0x4bc091c7f50172 0x2fc07988b705ba) (w 0x2fe1e887f50cbe 0x4be11089d7131d 0x92c095c12b19ad 0x8843fa81358172)) (q (w 0x22ac03580bf11a2 0x4f60098449001e 0x1edc10886a314f1 0x1fc242898f1352) (w 0x4476687990996 0x3143ea81551042 0x4605c84ff0af2 0x3d0c104840308c5))) (q (q (w 0x15ac16884db0192 0x1ab40ca40c98336 0x95c39781770dee 0x32445b82dd036e) (w 0x1bfc22f83bb0862 0x1a9c19f829709be 0x112424284a502ea 0x21dc464800f1156)) (q (w 0x181c468862f0172 0x2c8c00f40c98026 0x3d0c0748f410302 0x17c416884db052a) (w 0x2b020a0c19b0c0e 0x2bbc5b682f701b6 0x8fc265800b0716 0x2ae4592414f82aa)))) (q (q (q (w 0x20840a7415987be 0xb740ac87d502aa 0x3246f08141116e 0x2e430380111182) (w 0x2fc468824b027a 0x3c45587f500d6 0x932008c0130892 0xa5c3d7864b038e)) (q (w 0x5d425f80fb131e 0x3ee46080b9090a 0x3a20a7c5c109f9 0x554047808700f6) (w 0x1bcc3c489d6810f 0x21a047ccd71352 0x1a8c234408780de 0x10e436582f7021a))) (q (q (w 0x1fc00541598136 0x55476680870132 0x64c03b409980de 0x166c3c787830d46) (w 0x10b427086cf0696 0x1ad472a81590132 0x6fc33e86cd0e86 0x23c108821d042e)) (q (w 0x1f5407d824b027e 0x23244608579018a 0x18bc3fa80b910ee 0x112403580bf11a2) (w 0x3c4558011027a 0x174c20540118026 0x2b5c2b880db143e 0x5041088229045e))))) (q (q (q (q (w 0x1e641838439010e 0x55476684cf0c06 0x1406c40778012 0xcbc037830b0406) (w 0x82c04a400580fe 0x91c1018271036a 0x1fc002800d01ee 0x1fd47668077065e)) (q (w 0x5540cd824b0c06 0x1a8c3368106800b 0x22243888709158e 0x1d0c3808e5510ca) (w 0x85c0df867d0d9a 0x1842006c4e1043a 0x3744ca89470206 0x2b5c377858101c2))) (q (q (w 0xb740068cd7011e 0x189c08f8141116e 0x21dc46483ef085a 0x4fc06484ff0c5e) (w 0x4412588d10172 0x22ac3fa80bf027a 0x4c0358449001e 0x8941b383de801b)) (q (w 0x32400680050faa 0x234409e80110496 0x3c4558449017e 0x1fd403580b907a2) (w 0x184413040058026 0x1bbc4ca825b03ba 0x16d41ff8cf70942 0x1fd405c88770b2e)))) (q (q (q (w 0x1ac22b844f0542 0x36009800511aa 0x1bb4139891b12d5 0x92c1ff8cf7027e) (w 0xa84227800d11a2 0x2e443b800511aa 0x1600987f500d6 0x363ea814717b9)) (q (w 0x184c26683ab02e9 0x70412440118cbe 0x11404a81130112 0x27a035c07f1a26) (w 0x1ac1088233056e 0x187400688d500fe 0x121425281750756 0x54c00888d50542))) (q (q (w 0xf24262400d8832 0xe941d5879900d7 0x10640a9800d0996 0x3c4558005001b) (w 0x303a03bc0130892 0xc2c08b8af100a6 0x1bc405683d3140e 0x12140a98c310886)) (q (w 0x5d403f808101de 0xd643318cef111a 0x3c45584190892 0x1dc4688221000a) (w 0x6e402240878026 0x11046de81c50396 0xa5c0998137014a 0x11240028153010e)))))) (w 0x1fc2518ecd00ee 0x4c00788ab02ea 0x43c00502c2 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139528917520515124),(1,8322211925),(2,118207701295157),(3,2040039),(4,163),(5,14631420108),(6,74962293160181413702737973),(7,118204010307637),(8,626472622171562600512727212192),(9,136903626825781),(10,1139543211977138389),(11,72544072572557683256926340),(12,436896997912608776),(13,139103656788064),(14,56497869158019043824780075127055523860),(15,8560081975006121230376),(16,170158797780176938500015172827519490719752),(17,1121521665903853652),(18,8539149489011801638991632645038105),(19,1134990675491069976),(20,495449291633688608),(21,1031445275377049733),(22,42041622582407463009852172294735437865),(23,5719894552290941365076666863706144),(24,1004335705809428500),(25,15504023604),(27,18777313042187366711442504163709329414),(29,121504424190012),(30,1288081172622163975),(31,1261029338288168967),(33,344407132413689021653023216948731691401257),(34,7674638256168252833927),(35,12618689956779578343449),(37,13208377720165357707305),(38,34714767686530264434085719270672340702952971157548),(39,1040455223410811033),(40,626472924402994983415050838069),(42,9445818456959444811921),(44,623997043549638419136698286133),(45,18135842833758628912242693),(47,8188076124),(48,42041886283444080644969957611329101849),(49,138555108892725),(50,22542538768401),(52,534853873785703163543575216273),(53,1013431976647647385),(54,1540284404982276118),(55,1080944184649654312),(56,76472970765273749857050711),(57,648593671881523241),(58,29319919527919614054105110),(59,132505580314677),(60,72544072545535535401287812),(64,123708816695429),(66,8449581681490282053765),(67,1004420924135153717),(69,3136216737648075808785),(70,5192853998051469881770670122213400),(73,68725315641369),(75,517249969381991904215428989820520913764389),(78,1139534415615606897),(79,563001634024980500),(80,31058091872988832152401219494363735365369504915460),(81,1139528367697231896),(83,139103657795686),(84,138555177050236),(85,83016349327368),(89,56631359037472),(93,614083244893511506117611921449),(94,6510215216),(95,5132063720829440823399707337990197),(97,1139543211977056444),(99,8412152194057900466201),(101,1139543211976794164),(103,14942159951025582161924),(104,626472924403035518565576253481),(106,14295408692),(107,139104865665236),(115,454910295165706260),(116,9798992004),(118,9335174030110433665237),(119,1117010915356762244),(120,8301764500431706292308),(121,633901773564567417596147302440),(128,1551071833202097868389347031977142255583937034360230977556),(130,5608458778883364995120),(132,1261037034399776773),(135,68725785403424),(136,7859159749997756579892),(138,6490650879657526347626970867998752),(140,23386847573715870798892990961454005985267581567017),(141,6490633545776819408144616527405097),(142,8523170473009814397060),(144,626472622134691633112156905607),(145,46528111916192884992434094179900366888),(146,262470492037476332790977060868),(147,72541157550082740483072024),(149,216195324249841684),(150,76473708761177074854789273),(151,7748791629944721977967882940203049),(154,74959009009140525141663769),(156,139104932773974),(160,76473413568238098318508072),(167,210014305050707),(171,15033171992),(173,15386444599651516194836),(174,77380144799410672119767247),(176,1253416),(177,1878069771338424340),(178,1002834193910409017964586123268),(179,15033630753),(182,1878054376632369229),(185,210022761750653),(186,1117016417613045964),(188,9187478468785342161058),(189,10773348923201055662084),(193,1031422182813761588),(194,2039848),(195,774709854475821097),(196,138555176222816),(197,1026915284114505769),(198,127004800450577),(203,96218475716648),(205,15503515688),(208,74357424381469331945603206),(212,8302034751048126169233),(213,4990007617582793082260203461935129),(215,1153045214162165905),(217,42540427780243015090040092231427325960),(221,8782545821618733357365811602407430),(222,9187564039927376830671),(225,1441214007192264721),(230,1139543212379906212),(231,534854476883319672738633031705),(232,11843287130214052151321),(233,14906410425567597207584),(234,41211017322034287974934616350992367641),(235,8377244298097395200828419550756914),(237,14056914439506230026321),(240,4612172460519565484064),(242,1477224662806241285),(244,136905304703000),(245,16710942744),(246,68725315698720),(247,252565763055637102942576877574),(250,15237983500611168903271),(254,76473745654667421162414133),(255,15975375790182915948558),(256,1265562078530797588),(258,47831977238536),(259,633901773527669425848832401568),(263,1031444175261311109),(266,14610330271413866733609),(269,119688268305299409180672066),(273,1842040974185308206),(276,97318524297256),(277,633898146196763218805878522016),(278,76473745650163272652611797),(282,132503030603816),(283,1720442134777831503),(284,1080992019110461481),(285,454910295165706265),(286,126451421151299),(288,1466420),(289,67707667772822829113090073),(290,2039860),(292,76170443977821176980406325),(293,16644243489),(295,9335174030110769184956),(302,8389402677),(303,9335137995816192155860),(304,277331515718263861816842534956),(305,14362550358),(306,4381532833944541188726355824812040),(307,4169356006814040399880),(309,77380587534781988810170556),(310,6896281736338326593711902633959430),(311,1098998720098902164),(313,37783101327077308130410554),(314,1253428),(316,549490833733402646),(317,2535578531065224425210870703341584),(319,2271892347914856037619194072154128),(324,15385134029617613914138),(327,1720550987905073199),(328,61147003104702565368812894654262804524),(329,1441220607819030569),(337,7584096297),(339,37480611392548597437677612),(341,990895282383364229),(343,1441220607818989609),(345,16980090932),(349,138552828133500),(354,210015110357039),(356,136905372803112),(357,136904835899432),(358,1139534415213011077),(360,128108608659496),(361,950348591616016516),(362,2271793298505211346592743012057097),(365,876630),(368,1032508491654038715962998825001),(369,1878069770868924493),(371,99143871148965503038455812),(374,122602928865305),(377,125358017388676),(380,131955690741894),(383,68916446482411162749247630),(388,8191327264457945718919),(391,1139537709519003701),(394,53174799168548894943934784293369430022),(396,123709488275508),(398,426017),(399,117112150016204),(400,15385147566806989971524),(402,75263823593770421912248452),(406,15053020595190753755202),(425,1032507282617142320124358205481),(426,1657500592316989485),(427,33249039131141550169653268),(428,77380107905922524700663953),(429,9335174023513430991036),(434,4169428086949744549913),(440,7748142940296344128765738736795692),(441,274853821697529830814421303340),(442,62128246087728),(443,62129319952471),(445,32039153918680209994088487),(449,9335174029560744943764),(468,8892339564757392293904),(476,4612163447822349778997),(480,436899747228860438),(486,64685353331873199203721241),(487,426024),(495,1261054628464893969),(497,69219305198682468769243342),(498,990910679573102740),(502,9261364524272049627284),(504,1099002018633785491),(505,1117019165787299934),(506,37782843000584538606247982),(507,140754468642868),(510,16443547700),(514,136904298946775),(515,175929444081689),(516,563012082740928537),(518,4612194984565821636688),(522,119311306506264),(529,9335174032859749687512),(531,77380587557302186171629781),(537,4169459613248996679725),(539,77380587521266242058068052),(541,37480722248663321169739820),(542,16912449588),(545,423371353878822932),(562,33854018585804027250196524),(574,4612194981816639914064),(575,7859236316688711581841),(600,193520556802127),(608,162730472669201),(609,102762605791365006471888902),(616,42540427881791579993145869290943520917),(623,122105677222671446645841952),(625,1121528813736173783),(646,436896997912608790),(647,1261030437799796756),(650,1265580221277839385),(651,1139529467276443700),(652,1139547611097309236),(653,119687567112829833253822501),(656,1026939476591665204),(667,563010433473847383),(671,968332750266736665),(672,3468379745757778149401),(673,138551150108725),(674,549501283859177497),(675,1139543212245655604),(678,140754468692020),(680,9335137992513294598196),(683,4612235513110284541984),(688,8264825944947502260245),(689,8855121764102300934165),(695,3481897),(697,1139537705760907317),(701,500955129575731389638615141310786748121154),(707,9445872508950931791924),(712,22541666271249),(719,1481734860644581396),(726,307041169708493863709477290050),(727,1139537163924963430),(728,4990042280206309504203040901742740),(734,115457027923128061063020588),(737,508963389252010064),(741,27918311511),(742,1153060609405583580),(746,1387155418434150425),(753,8032705744873831707122461506551840),(759,14942245541958624911366),(762,1445708812538994720),(764,136355549855831),(765,15385039471619370033193),(766,15384998935372755279892),(773,10920963413135516311560),(775,1085494519158989007),(776,15385039467769401614361),(790,68725651464245),(796,1711436585126035509),(799,119996218070688392208777220),(801,1085469776657268881),(807,1540284404713701401),(820,29319845686869884097708052),(822,1787965337627713540),(826,1823994134176776196),(827,3318039),(831,7674638263316085088398),(833,14906410421715749642272),(835,3547445),(841,609136323133350497794323972231),(842,25568968729),(843,16980549716),(848,3514649),(849,3547417),(852,3350811),(853,3383583),(854,3547423),(856,3252517),(867,3547433),(870,1783483730447679532),(871,307041169819187842248950251586),(873,1842030525603495980),(874,14942340130748496445506),(875,138555176222744),(877,47833453764633),(878,15384967400829044949012),(883,3252549),(884,1441214007192395808),(891,3547457),(893,29319919527894322736472084),(901,1481746407194722384),(902,10330559516385485201430),(912,2271892347914856037619194541916176),(915,1085495069049110703),(916,1103499020385951876),(920,1261030437799796758),(924,3514711),(927,1153060609606852813),(940,56630687637529),(942,193520556802080),(964,3481969),(965,9445872502354197463202),(966,9335137992516583030937),(969,51177427936563469212387987540404125700),(970,51177427936563469212387987541813526534),(971,1139534415213011092),(972,136354073264332),(975,29319919505397767626555414),(976,136349710737540),(981,3137845),(991,563003286044246041),(1000,188023401308247),(1004,66498890031626629103747220),(1008,548888),(1020,1121517267924459668),(1022,1121518367436087446),(1025,226505234128921),(1028,68726724976688),(1029,123709353918617),(1040,68010194893611054184792209),(1042,15053034108739421585474),(1046,563001633622269984),(1082,6973432271944817221673),(1100,68725315543057),(1125,46525129998359798723265975957856714777),(1127,1657386790648668208),(1131,1540287703718486098),(1132,1139548160517644476),(1142,1032519373351505834276999733268),(1143,10920981453922841731110),(1144,28412966809682178847457300),(1145,28412966809682178847457288),(1148,3383639),(1149,2810185),(1150,3416445),(1154,37783433323428041827393568),(1155,1261037034869563397),(1156,1585329197751697433),(1160,232759023736076107084845989908),(1164,2951794321361308139528),(1165,3383679),(1169,27716862046),(1173,1612349146651205702),(1175,3121473),(1178,3137889),(1179,1724931989905735712),(1180,9335174030110970544343),(1181,9445854497302006997205),(1183,21542944862),(1187,3416405),(1190,9445854497302007029976),(1193,3514721),(1198,210015110414430),(1203,29319845709414273399390228),(1204,1477224662940590105),(1208,116562259910788),(1209,1153060608667197628),(1211,67077591662624),(1212,1121520016569286852),(1217,262470492037476332793191841836),(1221,9445872502353861918882),(1222,29319661219429147002175496),(1223,210014305050718),(1224,1139529467276443796),(1225,139102718173331),(1226,3416373),(1227,1153060607593439420),(1231,2793781),(1236,60479448154144),(1241,3383655),(1242,25636380763),(1243,25636356147),(1245,3481929),(1247,4612194985664729186352),(1255,563012082740887584),(1256,1715904446934171668),(1257,208915598639164),(1258,4612122917624860950560),(1262,136903425425432),(1265,68725651243040),(1267,14094843747870624620612),(1272,1010196854899879905402200621122),(1275,23019364446),(1277,1585329197751697440),(1278,3137879),(1279,1724939137335443543),(1282,37783433305411993916112928),(1283,3449161),(1285,3579082725450534092808),(1286,3579091732649788833800),(1290,62128246087688),(1292,139100905914530),(1294,3449129),(1295,76473561164703735578198178),(1296,37783433305410893599178784),(1304,8188076112),(1306,9076811516241478590614),(1312,1711436585461653596),(1317,10330415389651463372805),(1319,4501514520122959978537),(1323,563017030878855200),(1331,9445746396616225054880),(1335,193520556802073),(1339,1787965337157812228),(1342,270238520046780433),(1344,2951785314162053398536),(1345,436899744141484052),(1346,136354543149262),(1347,21476155452),(1349,563000536660877337),(1350,563003285439946777),(1351,1477219165248233497),(1356,10773389486384832880644),(1362,14610298737421724516418),(1363,216195324652552200),(1377,9150584978438899777668),(1384,3449113),(1386,2629913),(1390,1333091880732508185),(1392,1612349146651058246),(1393,15237506057473788264470),(1410,77380587606848379209236642),(1413,1657386792527913008),(1421,210014305050711),(1422,1080990368634101844),(1423,1080981565830127687),(1424,13134545706773861802025),(1427,7382769712),(1430,1612349146651205670),(1442,180326148710470),(1449,27808430103891370167140360),(1450,269902968640626434002379194434),(1451,15384967400829514850324),(1457,22541666254865),(1458,53332421550112),(1459,1261054627055607827),(1462,9076811514592278274198),(1463,13208332681418425835527),(1467,307041169708493863709275947074),(1469,1333091880732491801),(1472,12101519022650443505689),(1473,25636380731),(1474,119996218156275477900427289),(1476,3137817),(1478,12987070831176964505632),(1483,208915598639163),(1494,6510051381),(1495,14647097636781151133702),(1496,13209309965288424726560),(1503,25636462686),(1515,175930249535520),(1518,67076518019104),(1522,123314344747336099095494722),(1530,1589788262325731336),(1532,1819512527466668073),(1536,4612122918174616682528),(1537,563003285909766176),(1554,29319919527918515347783700),(1555,9335174032859749687509),(1556,69823657410009289765077124),(1557,4501501003276764282912),(1560,175929444237353),(1567,16980549732),(1573,77380587629366377950486741),(1575,21475172369),(1578,29319919473851127208026134),(1580,27716673558),(1588,34156213124709237045723168),(1589,30528956027997586645581844),(1593,193520556761168),(1598,10920936384940078211079),(1602,1720437186371412047),(1604,4169428079254102523912),(1609,4612122917624860639254),(1611,563012082606710825),(1614,27808430103891370167156756),(1618,423386195876323335),(1623,9335065929974743187604),(1630,27917778976),(1643,21475229721),(1650,175925014896672),(1651,1603411766384828452),(1653,188022998622275),(1654,1139529467276443801),(1655,139102651064473),(1659,21475328025),(1664,62129319977047),(1669,1657386792661942313),(1689,990911778010693765),(1690,32040297616812779986280454),(1708,76473413523137769741950997),(1714,4169401060404446363656),(1715,6490650879656382460319024048816132),(1720,1540282755445891091),(1724,15089733919008555704326),(1730,12101528030948404568089),(1733,9335178535360133865660),(1737,27716804695),(1741,1720513061935964326),(1742,15089828501747556081668),(1745,1711436586065559597),(1748,1153058409375604949),(1753,1022438075987951764),(1755,1585320401457225760),(1758,136349710721158),(1760,12876304794493026664514),(1767,8117549280517546090629),(1768,8892402627796626940069),(1769,34155733464315227883773977),(1789,10920927384338698674184),(1799,33249260383959851418828825),(1820,262472608284849956897687650308),(1851,1387137825308483604),(1856,1139536064882180192),(1858,9003096605238333579460),(1868,1819512527668027438),(1880,15089819494548301324294),(1883,202317723697199),(1890,68725315903513),(1894,1117016417277452433),(1896,76473450434699700238286993),(1914,2535563671855448907461402672087084),(1916,9150148068793314353205),(1920,270233571506159624),(1944,32039855016569794759639046),(1960,4169401061502011777044),(1961,423381798903734304),(1963,1139544861982810300),(1968,28723593303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695527 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x94c1448baf0a35 0x362a047c9950886 0x15ac03c80958bbe 0x3ac45b8c3f0136) (w 0x137c69a867711de 0x23c14b829f0532 0x188c218813b007a 0x18bc67786cf111a)) (q (w 0x3f443b88c907de 0x5d4040833f0832 0x1aac2bf85810dde 0x15e446086f1143a) (w 0x26dc0a382251352 0x1f5462786ed1236 0x1dc4688005010e 0x4c00788ab090a))) (q (q (w 0x14740248072807b 0x22dc0c6811709b6 0x235404f8c97015a 0x15e44608603007a) (w 0x54c20c89a90aee 0x5d404080ef090a 0x3c4558005028e 0x234404387d5044a)) (q (w 0x140b0801300ee 0x1260358ecc807b 0x5c040804f0769 0x246c3c4812f1182) (w 0x1f5462786ed0de6 0x21dc331862f0092 0x1334265807711a2 0x1420c8153007a)))) (q (q (q (w 0x112400780131156 0x3d42002c00502c2 0x4e05c800f892e 0x8da00bc61d0a89) (w 0xf8a01ec38d126e 0x2b0a024c4a3094a 0xae20883c30056 0x74a035c2df03c9)) (q (w 0x53443b88c9019e 0x234448487570dee 0xe402e80051156 0x1a8c0a68669021a) (w 0x23441cd89090eae 0x359201cc0051156 0x359c02b810b0082 0x53401c80b5015e))) (q (q (w 0x24243ab86f70d46 0x232443b88ab11a2 0xb5201cc7f5000a 0x41c08681f901ba) (w 0x1d5c37b86a30582 0x125c537829f0052 0x21dc002814d175a 0x18fc36640418b2e)) (q (w 0x1a8c66b81f905aa 0xa6401487570dee 0x2eb424b8a6f053e 0x10405a80af029a) (w 0x22ac43b88c9000a 0xe63fa80390b2e 0x22ac3fa80051505 0xe3408d40418072))))) (q (q (q (q (w 0x1a8c37a87570972 0x1ce37d810d0d42 0x29ba03bc4970f7d 0x46a043c14517ea) (w 0x28143d4838d0dee 0xa8430e89d31442 0x1d5c07081ba811f 0x21e0a68a6f010e)) (q (w 0x21dc464800500ce 0x22ac3fa8041015e 0xb6413040398072 0xf5c1ed86330776) (w 0xaa020c94711fa 0x167c035402b8092 0x21d445b406b85be 0x26e0048a188133))) (q (q (w 0x30a204fc00905a5 0x2450f40a58012 0x326004878a818b 0x262a067c0091609) (w 0x2419240d98012 0x3ae004817881b7 0x1a207dc0090c85 0x2407840698012)) (q (w 0x26004811c81e3 0x85c3c9899f02c9 0x1bbc0e982c3043a 0xac44641038bfa) (w 0x32f2083c03908f6 0x1fd405c80050bfa 0x246c0a783d6823b 0x47e34d8699128e)))) (q (q (q (w 0x126c2508f310db9 0x74c26f817b0dde 0x15c02e86750d66 0xa7c05c810d16ce) (w 0x91c6cd85e6825f 0xb4426d819b076e 0x246c46083d70282 0x1a6c34c811f128e)) (q (w 0x14303811d025e 0x137446888771192 0x41c3fa80b90be2 0x1e4090411d8496) (w 0x1e5c166899305f2 0x48601c83c30822 0x38406e805d1acd 0x1cbc64e8b530dee))) (q (q (w 0x2e416e83db0496 0x23240028121111a 0x22dc46887f510ee 0x2a2c44640dd823a) (w 0xe423a802a823b 0x1f5433183588057 0x18e43d486f70386 0x11d401588b70a96)) (q (w 0x2354150811d0822 0xe400288d101ba 0x197c07940dd8fea 0x472079c47b002a) (w 0x1407988d50056 0xae06e87f50072 0x2e416e82010245 0x1fd40028015111a)))))) (q (q (q (q (q (w 0x1a544e940f38072 0xa843fa8005023b 0x22dc079812391aa 0x41a015c0dd0056) (w 0x234411087f5026a 0x48444640dd8056 0x1fd406e88b70476 0x2fc446402b8056)) (q (w 0xe423d802b002a 0xa8408e402b8246 0x8dc49a84b08073 0x16c41e58068817f) (w 0x16140b6898281bb 0xa6405985c10e9a 0x2d9425a8029053e 0x52424b8bad00be))) (q (q (w 0x18a083c88d01e7 0x41c031c02b19de 0x41e4648877000a 0x230208ec60701b9) (w 0x3d5a083c8ab020e 0x48645b8c3f0abe 0x42091c1610055 0x20c0ff401188f6)) (q (w 0x10ec04887b7031e 0x2c84089807f131e 0x132c4468799090a 0x11ec67780dd1042) (w 0xa643ea838b072e 0x313c5858d0b11aa 0x1e0c14983551862 0x2db40fa86ed0eb6)))) (q (q (q (w 0x10642bc80f50c0e 0x2304083802b02a6 0x1fe09188d10442 0x313c3ea80f50239) (w 0x36f44e987a90dee 0x235425283090542 0x1fc0068011150a 0x54c20c80050246)) (q (w 0x262008c02b020e 0x1fe1f387d90bee 0x22ac041c2a311a1 0x2ec01540918246) (w 0x45a04cc8ab0246 0x18c45540bb81de 0x83c4b88dd080c7 0x4843938e85018a))) (q (q (w 0x30fc12f81cd0abe 0xa446a82970aee 0x52424b825d175a 0x183c45b84db0a3e) (w 0x18c4468099116e 0x2444558011000a 0x3341e1807e8053 0xac0a9841908ea)) (q (w 0x33bc46a81610052 0x18e01588d1111a 0x110c03c82970129 0x29424280ad0182) (w 0x279a03fc0f50832 0x13ec48d894705ae 0xaf40c386ed0dde 0x1fc0168297056a))))) (q (q (q (q (w 0x2042b580a5090a 0x3d40278b6d0f32 0x1445b8c3f09b6 0xf440a984190c06) (w 0x2344091822100c6 0xa4015847b0022 0x14c15580ba805b 0x313c0d882970faa)) (q (w 0x2b437786bf1862 0xb40b880e70bf6 0x54c20c800508f6 0x88401480630056) (w 0xa4a016c8d10246 0x14e15089d3125e 0x14091802d11aa 0x13c542402d91a2))) (q (q (w 0xac014802d001a 0x125c1ab400d8022 0xd5a008c1450af2 0x3212014c497028a) (w 0x761eb801d022a 0xeec00e857b0fd9 0x1e241eb82db0b8a 0x1a8c4a389b31236)) (q (w 0x1d343a587510dee 0x259c25c82d90eae 0x170a00ec39b047a 0x14442888b0736) (w 0xae0068413000e 0x2e40a68c6b0039 0x3cc3f6401d8736 0xe6c11e801d0fde)))) (q (q (q (w 0x76317800707de 0x22fc43988c501e5 0x1c002802b003a 0x15c081401d801a) (w 0x218c08f810d025e 0x2e400388a3114a 0x59c20b84131102 0x2d4a015c4170fd2)) (q (w 0xac16f805d02ce 0x104c44087e90172 0x2ec41bd402b882e 0x15e44958b2d0866) (w 0x1a1c4d985d50286 0xf6c39787250dee 0x22a405c802b05ba 0x1fa445288811146))) (q (q (w 0x104c0038005003a 0x223a00ec00d082e 0x1f94442888b002e 0xeec1398028802f) (w 0x251c47e83d70c66 0x27ec510874d053a 0x51430e80b90736 0x2e400880071186)) (q (w 0x1fb423e87f68023 0x5c1cd823d0022 0x102008c0070826 0x28843a682dd054a) (w 0xdca015cb8d12ce 0xa4612829d054a 0xac1ca84971806 0x234c30e80bf028a))))))) (q (q (q (q (q (q (w 0x1fcc45f88730ac6 0x1c00280170022 0x4600e800d0826 0x1fa44408a8b1159) (w 0x105c20980050022 0x852008c01d001a 0xc0448d8a771706 0x27ec6348d650e96)) (q (w 0x2d4057839b00ce 0x216c442800f028a 0x222c0038b1d110e 0x4e009800f8fca) (w 0x1fbc07940178826 0xe6c11e8413001e 0x5e00380170fda 0xe3400ecad50235))) (q (q (w 0x38e2014c6fb021a 0x25a425983bd0602 0x251c4dd875707ae 0xb6434d869f0d46) (w 0x1ac0338b53021a 0x130c2e28b6e8057 0xe344a389b307ae 0xac189869b0d32)) (q (w 0x5140338b53021a 0x21cc46285630057 0x3c00b87f3117e 0x282007c0070826) (w 0x1c3456e8e770baa 0x1a8c3638687128e 0x884685878f0f0a 0x2e4452886300d6)))) (q (q (q (w 0x228c2bc84131102 0xf5a00bc007082e 0x1a644a389b315c2 0x2d4c08683130d36) (w 0x19c05c80170286 0x15e420988810fd2 0x105c00788a31152 0x644707400f800e)) (q (w 0xe3c1ed84c30626 0x140078010802f 0x614006400f801a 0x2b46ac87f88023) (w 0x106165894c805b 0x6aa027c0d30109 0xf0c1cd85ff028a 0xa40d540138026))) (q (q (w 0x21cc03385ff029a 0xa601683c3118a 0x21cc003802b117d 0xa444580b9118a) (w 0x1dc46940298026 0x1fb2009c0290026 0xe6c3f980070b86 0x1400880130fe6)) (q (w 0x3aa009c00f001a 0x76c206402988ea 0xae2bc854b1482 0x2ac3fe80430341) (w 0x1c45188a90442 0x12406d402d8bfe 0xb465782cd08e6 0x14c454402d8786))))) (q (q (q (q (w 0xb6033802d0312 0x129402484710015 0xb420280298052 0x34009800f000a) (w 0x2ac132402d8022 0x228c45488a10442 0x622021c067000e 0x10c21180398072)) (q (w 0x17fc002802d0472 0x1c0088013001e 0xa43f4402d801a 0x8b401581888053) (w 0x1fa420280290fd6 0x1401687ed0fe6 0xa600680070026 0x1e0a015c1f50e49))) (q (q (w 0x17042e28d0b03ae 0xac1eb80170b92 0x15e403382210156 0x22042b088a51152) (w 0x5e00385ff1146 0x462015c007014d 0x17a4003847b05da 0xac2bc82210cba)) (q (w 0x11ec080402b801a 0xac45f888b0172 0xfbc211823905b6 0x5c20280070bfe) (w 0x3c00980110052 0x222a00bc00d000a 0x5c0c480531516 0x340088013000a)))) (q (q (q (w 0x27404640178052 0x1fb424284a5020a 0xa6006865d000e 0x1974014847b0231) (w 0x15e43f484050bd2 0x4400780130442 0x1fcc00680070fda 0x3c0298188801f)) (q (w 0x4c00280170fe6 0x3413e800d0022 0x463f080f2801f 0x2282009c2a1024d) (w 0x2a2c0c440178486 0xae07987e48053 0xb6435808f1185 0x53437d801d0219))) (q (q (w 0x21a00ec38d00ce 0x21ec00e8043815e 0x7603383ef05b6 0x74029c2a113c5) (w 0xf0c2ff801d8356 0x53429584131272 0x104c49c8039030a 0x53403940578a56)) (q (w 0x15c0fe406380ce 0x223c05c806280d7 0x1ac0a6805310f6 0x15c0c283ef05b6) (w 0xf7c1d485b280a7 0x17f4005869b0b1e 0xa5c04d848308de 0x196c127855f00c2)))))) (q (q (q (q (q (w 0xa427188810a56 0x15c02988810ac2 0x9a014c18509c6 0x1fa429584131272) (w 0x1fb43f4802b09c6 0x138c01487e10fde 0x3b40074029800e 0x72015c00d0956)) (q (w 0xf0c0a685ff000a 0x614015800d0826 0x10c031401d801a 0x8ec433404380ce) (w 0xa429f804310b6 0x3400e8005030a 0x3b4006401d801e 0xe40078015001e))) (q (q (w 0x10e00e800d000a 0xf44006847500b1 0x220c740805080a7 0x30c14b8a7c80a3) (w 0x5743e281430016 0x5c411d847b086e 0x5c20b840500a2 0xe432d81850052)) (q (w 0x34007801d0086 0xac0134017800a 0x54029401d802e 0x3c00b801d0fd2) (w 0x1fb43f78010803b 0x55411540118fca 0x105c2028661035e 0x13043dc80110fd2)))) (q (q (q (w 0x1f9459087650d8e 0x1fb43f58171003a 0x140148185002e 0x16007800d000e) (w 0x3e4428a8d1185 0x16006827d0009 0xd2c1a1870b1689 0x1424f889c801b)) (q (w 0x12746e084588023 0xbf41bb800d085e 0xc46488771a02 0xc3c4608579113a) (w 0x36002889d11aa 0x1fd400280931139 0x36468800d002f 0x227446a830f0bf1))) (q (q (w 0x2274006862d000a 0x173c1f6400d800a 0xcb46bc8910803b 0x99a014cca50a1a) (w 0x1454525402b80ce 0xcb40148d9d00ba 0x123c600803d08aa 0x2754150814d0c3a)) (q (w 0x2ddc218813a8073 0x21dc28683c11b6e 0xa2021c4911192 0x10c1508c931b6e) (w 0x1cec47c86ad0e96 0x38c248864f0a82 0x232443b88c105fa 0x22ac0a68005113a))))) (q (q (q (q (w 0xa840f640438fea 0x2274021830f11aa 0x1fd4455814d000a 0xcb46bc86fa8087) (w 0x1cea028c3950b5a 0x37c02887d10376 0x123c65288f3141a 0x19c00c82fd0006)) (q (w 0x3a6467b4053829a 0x33c37b867503e6 0x23c439d805d015e 0x38c0238ca511e6) (w 0x1fd446488770496 0x35c23980030d2e 0xbf400680430cbe 0x227446a830f1182))) (q (q (w 0x1b4a006c011000a 0x2f5c161882503b2 0x1bd44e98635058a 0x1a6435088fd1236) (w 0x18d2008c61d0d36 0x10e30e89d316aa 0x25a006c0170019 0x2d5c308825b03ba)) (q (w 0xa844ca88fd02c6 0x11e2328c2a802f 0x1874110893f055d 0x34041816080af) (w 0x1760b0800c80b3 0x1861ce821f0179 0xf1c18f8693013d 0x1c417983eb1b66)))) (q (q (q (w 0x1f40c38009039a 0xaac09881370f42 0x1843ea815108fe 0xa5c02e80590c0a) (w 0x120444e80030d2e 0xa8446a80d7019a 0x260068005175a 0x16b43e889fd1369)) (q (w 0x2cc3a5875d18e6 0x2446081491b26 0x21dc5d682a10006 0x26002889d1192) (w 0xfcc02b857311a9 0x2274004805d093e 0x3be202bc8d1000a 0x1444e80031192))) (q (q (w 0x19fc022808880b3 0x9242a181e300fa 0x226446a4045826e 0x54c002889d0f1a) (w 0x24455805700ba 0x164446405d801a 0xf9a02ec05d00b3 0x17dc07883f100d2)) (q (w 0xcdc1c382ff1a66 0x6a41e88153065e 0x186066880b083e 0xccc137807b0e51) (w 0x33403084a9008a 0x4b420f81a91016 0xec4002800d02a6 0x16402b80091156)))))))) (q (q (q (q (q (q (q (w 0x227401d805d0faa 0x54c09688d50542 0x244558057000a 0x5bc02d4009801a) (w 0xee0c28008801b 0x227a022c2630fcd 0x241c33a40578272 0x1a8c47c81d31ae2)) (q (w 0x12dc3ab874b0dee 0xe6c0a6848f194a 0x16600388bb10d6 0xb2c06c8229003d) (w 0x16e17e8dd2803f 0x16202ec8f900d9 0x24002805700b6 0x1b9c17340598076))) (q (q (w 0x1c1c55281091bf6 0x12641cb86990d7a 0xddc1ba8c8915c6 0x218c03382fd0af2) (w 0xc00388a3114a 0x2400280570442 0x1402b805901c6 0x55a02cc03b0012)) (q (w 0x16602c803b0546 0x3d8202dc27d0145 0xfe42d687390c46 0x21cc24780750f3e) (w 0x5342868003118a 0x1c45f8b1f01c6 0x16400280571152 0x2402c81e90012)))) (q (q (q (w 0x9ac094820680b3 0x13c4037801e80c3 0x134c39f8979076a 0x175c2ed85cd14ce) (w 0x3240208129032e 0x197423d806106b6 0xe0c17c841d1326 0xd6c21384d0803f)) (q (w 0x10620e865d08f6 0x1c25587590035 0x2402b80590152 0x2c6a030c03b000a) (w 0x1043f588ed0f5e 0x3343f98601184e 0x11ec1c1801f015a 0x197400384ab0036))) (q (q (w 0x2a4030805b0152 0x24002805700b2 0x11541ca8a0a803f 0x1420488948083) (w 0x16600f8009000e 0xec00f82a10055 0x23f4021402b80b2 0x7ac13e801280b3)) (q (w 0x2400f803b0056 0x7c04981e88027 0x14009889b0012 0x7e1e688908027) (w 0xf2007c00f1145 0x97402b402b8926 0x36a201ec0050012 0xb2401e88910cc2))))) (q (q (q (q (w 0x1443f80090026 0x14ac0e7889280b7 0xa8420e86011276 0x2244330805b00ae) (w 0x4c004887f007a 0x5cc2dd403d800a 0x1f1c1d8823500aa 0x112434d87af07be)) (q (w 0x165c30e8a8b002e 0x7c33082c90172 0x24002805707a2 0x15200bc03d0026) (w 0x22c22487c70062 0x198415080b91516 0x1400b8057003e 0x4c004803d07a2))) (q (q (w 0x14c17e8038802f 0x1a6402e8050803f 0x3294286873118aa 0xf4431780e3029a) (w 0xec43588bb091e 0xc60048007002e 0xcb433a85f50d05 0x340148d9d01be)) (q (w 0xb41508455089a 0x123c65280311186 0x22ec435803b029a 0x3600b8009000e) (w 0x3400d80931185 0x360048017000e 0x25cc00dc2b501a1 0x157c004865b0902)))) (q (q (q (w 0x23ec6c240298026 0x2efa016c2c719d6 0x7c29d853d13fe 0x7e0a6848f005a) (w 0x361434183410da9 0x1a7c35089bb0dea 0xbf403389190216 0x32016c49d0932)) (q (w 0x3600b803b0eb2 0x39418a80590ddd 0x1274016801101be 0x43c150801f0932) (w 0x361413f89688023 0x127402187a3140e 0xfe2016c2fd0932 0x2742018c2fd13ee))) (q (q (w 0x1f4446b80430b92 0xa3c3ca40398542 0x1a1c0b187b50c16 0x1ccc39c86f70d8e) (w 0x257201ec2a10e76 0x17242c182550f56 0x3fc01e88d70072 0xa8400f806701ca)) (q (w 0x7c2d7800e8073 0x5c0048007000a 0x3e255800d0076 0x4c004847b0035) (w 0x8c01d8013049e 0x3c4408009000a 0xe4018401b801a 0xa84008814b005a)))))) (q (q (q (q (q (w 0x221c42d801b0576 0x240038005110a 0x3c00680130b2e 0xa006c03b002e) (w 0x3600b800d1d8a 0x264432d8481132d 0x2eb406688c3052e 0x1c3f6842104ba)) (q (w 0x3e00680130012 0x1fac4b9817119cd 0x196c01482970eb6 0x240138bad1b26) (w 0x1400680450026 0x265c676400f801e 0x196c5d682970902 0x4600484210026))) (q (q (w 0x97400686d70011 0x244ee800f0022 0x36a2007c00d0076 0x55c00986610592) (w 0x312a008c009001a 0x2a1c76840178cc2 0x1bbc35f84c10f72 0x343f5817105c2)) (q (w 0x11cc00b826b052e 0x2420e80130cc2 0x55c004818904fa 0xd4c2e54017801a) (w 0x180430c852b0fd6 0x10742f68005008a 0x3400986610542 0x2400b827d0012)))) (q (q (q (w 0x3400781570022 0x3e006800913ba 0x3c00187e10771 0x3400280450fde) (w 0x122002c00904fa 0x982004ca3508ea 0x11544f8400d8942 0x12ac33383f6801f)) (q (w 0xacc46c4011800a 0x1413a4013800a 0x6e0028244802f 0x44200fc005079d) (w 0x35415985170bca 0x740094023800a 0x1421e401d8902 0xa600283f6804f))) (q (q (w 0x145a016c3191155 0x9c1e183ef082a 0x3ec2db4031800a 0x125c51881d50716) (w 0x18a43cc80c50b1e 0x44417484ef0c36 0x40098f570306 0xff424080d50566)) (q (w 0x9c2af8031029a 0x9c00880050482 0x145a000c005005a 0x9c1e180010826) (w 0x35400e4001800a 0x4e2af8011800a 0x2634652803718a9 0x5340338877091e))))) (q (q (q (q (w 0x2344002839b0442 0xf4425584290026 0x444e80170fea 0x22aa009c01f11aa) (w 0x1446a80130a8e 0xa440ef86e88027 0x126437887870b3a 0x23041bb80250af2)) (q (w 0x21dc26e8033063a 0x140338a150442 0x1fd4000889d07a2 0x7c00988d1002e) (w 0x3e407440018036 0x1044004804f01ee 0x9d43fa40098c0e 0x125c5ee4013800a))) (q (q (w 0x1aa40178222803b 0x1154226800f0536 0x187424b805f003a 0x187401588771192) (w 0x418e80331182 0x227400280091156 0x4c36d801e8003 0xcc460800105fa)) (q (w 0x88c5ee4001800a 0x27540208585065a 0x53424785370056 0x2630e82fd00ce) (w 0x600282450001 0xc7400389cf1129 0x1406a4007800a 0x9600282b2803b)))) (q (q (q (w 0x1482013c0050a31 0x14153402b800a 0xbe00280c6805b 0x1532018c0050a8d) (w 0x142a84037800a 0xee0028a988073 0xc6201ec0050b0d 0x140194041800a)) (q (w 0x10e00280ca8067 0x192002c0050639 0xc446a4045828e 0x1260c488d48063) (w 0x2232027c38f119d 0x178a028c0010036 0x160c5688953170a 0x335c59386f10dea))) (q (q (w 0x143a029cb65092e 0x2f9435180e11d62 0xa1c02f87b704f2 0xafc24b86251706) (w 0x864016887703a2 0x14c0598ce5057e 0x1400f887703a2 0xcc46083ef05b6)) (q (w 0x14400b87f51156 0xb401888d0805b 0x260c0ee8b7a805b 0x12c58585a1068a) (w 0x12844d98a1d0f12 0x1bcc2df86230c4a 0x25dc4d486ed0de2 0xc62bc822119ae))))))) (q (q (q (q (q (q (w 0x21dc46080170fea 0xfbc16d80050066 0x2e12016c01f005a 0x12e36685bd1712) (w 0xa6c52b800d17b9 0xb6c00284dd0096 0x230430e887707de 0x84c00b87f50066)) (q (w 0x113c22b801f0432 0x31f2006c051005a 0x15bc05b85ef0076 0x1a6c34f8b530642) (w 0x13740258b8505b2 0x1b34358801f00ce 0x344f1829b17f2 0xb6c00282130432))) (q (q (w 0x230443b805107de 0x5c3fa802d0066 0x2e1410d400d803e 0x368c5cb88ca8077) (w 0x160c47e8ad10076 0x25dc37786f10b0a 0xb6c002800d0582 0x187443b805107de)) (q (w 0x1fd401988c1005a 0x1fd4018801f002e 0xb6c002801f002e 0xcc460887707de) (w 0x6c009400d8036 0x406b82ba805b 0x3444e4031801a 0x4018888d1d8a)))) (q (q (q (w 0x7a000c01b005a 0x22ac00b87f5005e 0xd40c5400d8002 0x3600d800c805f) (w 0xcb414d8eb11e01 0xc622b844f1dea 0x8c1f28567005d 0x10a400084810022)) (q (w 0x3f41f788d5003a 0x7c00988d1001a 0x460068003111a 0xa6c111800f008d) (w 0x19c00480210032 0x232445b8557105a 0x1874247814d10ee 0x7c0098001001a))) (q (q (w 0x2352004c01b0022 0x242cb86670052 0xe0068003111a 0x26fa007c001116d) (w 0x20244c1857f0726 0x88448281e10aae 0x293c43b88c9000a 0x123c00f800f0a96)) (q (w 0xc30e8009001a 0x6c45540038036 0x373c0c540038006 0x6c45b40098072) (w 0x6f4005400d8002 0x2e202847b004e 0x19c0d980ad0011 0x223401e824b05ba))))) (q (q (q (q (w 0x94021800b006e 0x197c07e801508f6 0x12ac024800d0002 0x260168003003e) (w 0x12400481391139 0x9b2004c0030956 0x2e02005c94705c6 0x281c005800f8722)) (q (w 0x164437786f101c2 0xdc2008c2dd189e 0x7ec48d8a07001e 0x313c4d486ed0de2) (w 0x3e006821f008a 0x143c34d815b0d31 0x2dc2508124802b 0xb42c88b63001e))) (q (q (w 0x5410983f4801f 0x19c43b8f010256 0x195c1b48b80802b 0x1bb4378891b140e) (w 0x19b401886cd17ae 0x18742ab806701c2 0x9ec1b489228033 0xb740858a810d32)) (q (w 0x84c7a9401d801a 0x7433680190436 0x2a0200cc067001a 0x64250827b024a) (w 0x115c0078015016e 0xb40338877089e 0x3430e855705ba 0x2a9c0fd89a8801f)))) (q (q (q (w 0x19b433a86cd17f2 0x246c4f3401581c2 0x42c34d8699128e 0x2d4c05880b7002a) (w 0x1b343778ce4802b 0x155c070866d0016 0x2e4f1829b0c3a 0x2a0434d82e30e41)) (q (w 0x128424d800b0216 0x4414d80b7002a 0x155c00789e316a6 0x21dc30e80030956) (w 0x3416e802d00ce 0x104446824b003e 0x2401680fd0006 0x2272004c01b05b6))) (q (q (w 0x2342004c0090036 0x200a004c0090036 0x7c00480e318b2 0x7a004c01b0026) (w 0x2e0168009080e 0x104401582cd00f1 0x242cb80030786 0x7bc547400d8002)) (q (w 0x223428782dd007e 0x445b88c1001a 0x88456e804f06ca 0x28745688789003e) (w 0x2c37886f3140e 0x12ac45b88770092 0x1401680090006 0x3adc026400b8002)))))) (q (q (w 0x251c47e8789111a 0x101c37786f30082 0x142ab88770006 0x7c11088090c3a) (w 0x400488b70a96 0x6c01682db0016 0x402b889c8003 0xc003889c8007)) (w 0x24000801f0442 0x7c1108067040a 0x6c00480170fea 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h32 h36 h44 h52 h58 h59 h63 h64 h78 h91 h92 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3991,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1156 85),Z2207,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u78 Z291 78),Z4115,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u92 Z1440 92),(R u78 Z2374 78),Z3333⟩,⟨Z567,(R u36 Z1775 36),Z2613,Z3644⟩,⟨Z925,(R u101 Z1995 101),(R u63 Z2815 63),Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4011 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1200 32),Z2265,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z421 1),Z4133,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1513 32),(R u63 (R u15 Z2402 15) 63),Z3437⟩,⟨(R u78 Z654 78),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2675,Z3689⟩,⟨(R u91 Z982 91),Z2031,(R (R Z2884 u52 52) u64 64),Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4032,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2317 101),Z3198⟩,⟨⟨(R u78 Z486 78),(R Z4151 u60 60),(R u78 Z486 78),(R u78 Z486 78)⟩,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2468,Z3510⟩,⟨Z777,(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101),Z3745⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),(R u57 Z2924 57),Z3904⟩⟩,⟨⟨⟨Z158,Z4084,Z158,Z158⟩,(R u92 Z1326 92),(R Z2354 u14 14),Z3307⟩,⟨(R u15 Z517 15),(R u36 Z1728 36),Z2560,Z3568⟩,⟨(R u85 (R u65 Z862 65) 85),Z1957,Z2791,Z3780⟩,⟨(R u85 Z1103 85),Z2154,(R u121 Z2941 121),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1168 85),Z2219,(R u92 Z3085 92)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4119,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1470 u31 31),(R u63 Z2385 63),Z3341⟩,⟨(R (R Z589 u28 28) u44 44),Z1809,(R (R Z2619 u52 52) u59 59),Z3653⟩,⟨Z931,(R u101 Z2000 101),Z2829,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1214,(R Z2274 u100 100),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z450 65),Z4137,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u78 Z1532 78),(R (R Z2434 u79 79) u127 127),Z3449⟩,⟨(R u78 Z709 78),(R u37 Z1879 37),Z2682,Z3710⟩,⟨(R Z1010 u28 28),Z2047,Z2888,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1288,Z2329,Z3207⟩,⟨⟨(R u78 Z496 78),(R Z4156 u60 60),(R u78 Z496 78),(R u78 Z496 78)⟩,(R u37 (R u1 Z1672 1) 37),Z2482,Z3517⟩,⟨(R u32 (R u15 Z787 15) 32),(R u37 Z1911 37),Z2753,Z3756⟩,⟨(R u85 Z1065 85),(R u121 Z2102 121),(R u57 Z2928 57),Z3909⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,(R u92 (R u91 Z1370 91) 92),(R u78 Z2359 78),Z3317⟩,⟨(R u15 Z530 15),Z1755,(R (R Z2567 u52 52) u58 58),Z3598⟩,⟨Z883,(R u37 Z1961 37),Z2795,Z3786⟩,⟨(R u85 Z1108 85),Z2167,(R u121 Z2973 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4001,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,Z2250,(R u92 Z3094 92)⟩,⟨⟨Z401,Z4124,Z401,Z401⟩,(R u85 Z1490 85),(R u15 Z2389 15),Z3397⟩,⟨(R u92 Z603 92),(R Z1814 u100 100),Z2639,Z3660⟩,⟨Z946,(R u36 Z2018 36),Z2851,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1221,(R u37 Z2285 37),Z3178⟩,⟨⟨Z463,Z4142,Z463,Z463⟩,Z1544,(R (R Z2456 u44 44) u64 64),Z3491⟩,⟨(R u78 Z720 78),(R u101 Z1890 101),Z2691,Z3716⟩,⟨(R (R Z1015 u28 28) u52 52),Z2057,Z2903,Z3883⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,Z1305,Z2340,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z502 78),(R Z4162 u60 60),(R u78 Z502 78),(R u78 Z502 78)⟩,(R u101 (R u65 Z1698 65) 101),Z2486,Z3524⟩,⟨(R u78 Z814 78),(R u101 Z1933 101),Z2767,Z3761⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2117,(R u121 Z2932 121),Z3913⟩⟩,⟨⟨⟨Z184,Z4093,Z184,Z184⟩,(R u91 Z1393 91),Z2366,Z3322⟩,⟨(R u91 Z546 91),(R Z1760 u100 100),Z2586,Z3616⟩,⟨Z898,(R u37 Z1971 37),Z2802,Z3792⟩,⟨Z1128,Z2188,(R u121 Z2977 121),Z3935⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u32 Z1193 32),Z2256,Z3099⟩,⟨⟨Z405,Z4128,Z405,Z405⟩,(R u32 Z1501 32),(R u63 Z2394 63),Z3432⟩,⟨Z618,(R u36 Z1831 36),Z2644,Z3666⟩,⟨Z969,Z2025,Z2862,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1230 u96 96),(R u101 Z2307 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z475,Z4146,Z475,Z475⟩,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z2461 u44 44) u64 64),Z3505⟩,⟨(R u15 Z742 15),(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37),Z3722⟩,⟨Z1038,(R u57 Z2067 57),Z2909,Z3895⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4048,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1313 u58 58),Z2350,(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨Z509,(R u36 Z1723 36),Z2511,Z3546⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),Z2776,Z3774⟩,⟨(R u21 Z1080 21),(R (R Z2141 u44 44) u58 58),(R u121 Z2936 121),Z3920⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),(R Z4098 u60 60),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u92 (R u91 Z1428 91) 92),(R u78 Z2370 78),Z3327⟩,⟨(R u91 Z558 91),(R u36 Z1770 36),Z2591,Z3620⟩,⟨Z904,(R u101 Z1985 101),(R u63 Z2811 63),Z3817⟩,⟨(R u21 Z1133 21),(R (R Z2195 u44 44) u59 59),(R u121 Z2981 121),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1158 85),Z2214,(R u121 Z3039 121)⟩,⟨⟨Z300,Z4116,Z300,Z300⟩,(R (R u92 Z1446 92) u96 96),(R u78 Z2375 78),Z3335⟩,⟨Z576,Z1785,(R (R Z2615 u52 52) u59 59),Z3649⟩,⟨Z927,(R u101 Z1996 101),(R u63 Z2823 63),Z3826⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4012 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1201,Z2268,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1515 32),Z2409,Z3439⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1873 37),Z2677,Z3696⟩,⟨Z985,Z2035,(R (R Z2885 u52 52) u64 64),Z3876⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u121 Z1271 121),(R u101 Z2320 101),Z3199⟩,⟨⟨(R u78 Z491 78),Z4152,(R u78 Z491 78),(R u78 Z491 78)⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2470,Z3512⟩,⟨(R u32 (R u15 Z783 15) 32),(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101),Z3746⟩,⟨(R u85 Z1061 85),(R u121 Z2093 121),(R u57 Z2925 57),Z3905⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4085,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u92 Z1328 92),(R Z2355 u14 14),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u15 Z519 15),Z1729,(R (R Z2562 u52 52) u58 58),Z3569⟩,⟨(R u85 (R u65 Z868 65) 85),Z1958,Z2792,Z3782⟩,⟨(R u85 Z1104 85),Z2164,(R u121 Z2942 121),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1169 85),Z2220,(R u92 Z3088 92)⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,(R u85 Z1481 85),(R u15 Z2386 15),Z3378⟩,⟨(R (R Z590 u28 28) u44 44),Z1810,Z2626,Z3654⟩,⟨Z932,Z2011,Z2838,Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1215,(R Z2275 u100 100),(R u121 Z3150 121)⟩,⟨⟨Z455,(R Z4138 u60 60),Z455,Z455⟩,Z1533,Z2435,Z3460⟩,⟨(R u78 Z711 78),(R u37 Z1882 37),Z2684,Z3712⟩,⟨(R (R Z1011 u28 28) u52 52),Z2051,Z2897,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1293,Z2330,Z3208⟩,⟨⟨(R u78 Z497 78),(R Z4157 u60 60),(R u78 Z497 78),(R u78 Z497 78)⟩,(R u37 (R u1 Z1677 1) 37),Z2483,Z3519⟩,⟨(R u32 Z794 32),(R u37 Z1913 37),Z2764,Z3758⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3910⟩⟩,⟨⟨⟨Z173,Z4089,Z173,Z173⟩,(R u92 (R u91 Z1372 91) 92),Z2361,Z3318⟩,⟨(R Z536 u27 27),Z1756,Z2579,Z3613⟩,⟨Z894,(R u37 Z1962 37),Z2796,Z3787⟩,⟨(R u85 Z1109 85),Z2168,(R u121 Z2974 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1187 32),Z2252,(R u92 Z3096 92)⟩,⟨⟨Z402,Z4125,Z402,Z402⟩,(R u85 Z1493 85),(R u63 Z2390 63),Z3412⟩,⟨(R u92 Z605 92),(R u36 Z1819 36),Z2641,Z3661⟩,⟨(R Z957 u27 27),Z2019,(R Z2856 u127 127),Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1224,(R u37 Z2287 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z469,Z4143,Z469,Z469⟩,(R u78 Z1545 78),(R Z2457 u44 44),Z3495⟩,⟨(R u78 Z721 78),(R u101 Z1891 101),(R Z2696 u100 100),Z3718⟩,⟨(R u92 Z1017 92),(R Z2058 u100 100),Z2906,Z3884⟩⟩,⟨⟨⟨Z141,Z4045,Z141,Z141⟩,(R (R Z1310 u28 28) u58 58),Z2341,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z503 78),Z4163,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u101 (R u65 Z1703 65) 101),Z2487,Z3525⟩,⟨(R u78 Z816 78),(R u101 Z1934 101),Z2768,Z3762⟩,⟨Z1076,Z2135,(R u121 Z2933 121),Z3914⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4095,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u92 (R u91 Z1422 91) 92),Z2367,Z3323⟩,⟨Z547,(R Z1761 u100 100),Z2588,Z3617⟩,⟨Z899,(R u37 Z1972 37),Z2803,Z3810⟩,⟨Z1129,(R (R Z2191 u44 44) u59 59),(R u121 Z2978 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1195,Z2259,Z3105⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,(R u32 Z1504 32),(R u63 (R u15 Z2398 15) 63),Z3433⟩,⟨(R (R Z643 u5 5) u14 14),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2645,Z3668⟩,⟨(R u91 Z971 91),(R u36 Z2028 36),(R (R Z2880 u52 52) u64 64),Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,(R u101 Z2310 101),Z3186⟩,⟨⟨Z479,Z4148,Z479,Z479⟩,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2464,Z3506⟩,⟨(R (R u15 Z747 15) u31 31),(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37),Z3724⟩,⟨(R u21 Z1044 21),(R u57 Z2070 57),Z2910,Z3899⟩⟩,⟨⟨⟨Z155,Z4081,Z155,Z155⟩,(R (R Z1314 u28 28) u58 58),(R Z2351 u14 14),Z3301⟩,⟨Z512,(R u36 Z1724 36),(R u121 Z2516 121),Z3563⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),Z2777,Z3775⟩,⟨(R u21 Z1081 21),(R (R Z2143 u44 44) u58 58),(R u121 Z2937 121),Z3921⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4099,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u92 (R u91 Z1429 91) 92),(R u78 Z2371 78),Z3328⟩,⟨(R Z560 u79 79),(R u36 Z1771 36),Z2592,Z3632⟩,⟨Z906,(R u101 Z1986 101),Z2812,Z3820⟩,⟨(R u21 Z1142 21),Z2198,(R u121 Z2982 121),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3995,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1159 85),Z2217,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z323 u5 5),Z4117,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1447,Z2382,Z3337⟩,⟨(R Z586 u28 28),Z1791,(R (R Z2616 u52 52) u59 59),Z3651⟩,⟨Z929,(R u101 Z1998 101),(R u63 Z2824 63),Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1202 32),(R Z2271 u100 100),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z437 65),Z4135,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1518,Z2413,Z3445⟩,⟨(R u78 Z698 78),(R u37 Z1874 37),Z2678,Z3707⟩,⟨Z989,Z2045,Z2886,Z3877⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4037,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2322 101),Z3205⟩,⟨⟨(R u78 Z492 78),Z4154,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1659,Z2471,Z3514⟩,⟨(R u15 Z784 15),(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),Z3747⟩,⟨(R u85 Z1062 85),(R u121 Z2096 121),(R u57 Z2926 57),Z3907⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4086,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1339,Z2356,(R (R Z3314 u96 96) u127 127)⟩,⟨Z521,Z1732,(R (R Z2563 u52 52) u58 58),Z3570⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1959 37),Z2793,Z3783⟩,⟨(R u85 Z1106 85),Z2165,(R u121 Z2944 121),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),Z2221,(R u92 Z3091 92)⟩,⟨⟨Z379,(R Z4121 u60 60),Z379,Z379⟩,(R u85 Z1482 85),Z2387,Z3384⟩,⟨(R (R Z591 u28 28) u44 44),Z1811,Z2630,Z3656⟩,⟨Z936,(R u36 Z2016 36),Z2839,Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4021,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1218,Z2276,(R Z3155 u127 127)⟩,⟨⟨Z459,Z4139,Z459,Z459⟩,(R u78 Z1536 78),Z2437,Z3467⟩,⟨(R u78 Z718 78),(R u37 (R Z1888 u5 5) 37),Z2686,Z3713⟩,⟨(R (R Z1013 u28 28) u52 52),Z2052,Z2898,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1294,Z2332,Z3209⟩,⟨⟨(R u78 Z498 78),Z4158,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u37 (R u1 Z1678 1) 37),Z2484,Z3521⟩,⟨(R u32 Z796 32),(R u37 Z1915 37),Z2765,Z3759⟩,⟨(R u85 Z1068 85),(R u121 Z2109 121),(R u121 Z2930 121),Z3911⟩⟩,⟨⟨⟨Z178,Z4090,Z178,Z178⟩,(R u92 (R u91 Z1373 91) 92),(R u78 Z2362 78),Z3319⟩,⟨(R u91 Z541 91),Z1757,Z2580,Z3614⟩,⟨Z896,(R u37 Z1969 37),Z2797,Z3789⟩,⟨(R u85 Z1111 85),Z2169,(R u121 Z2975 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1189,Z2253,(R u92 Z3097 92)⟩,⟨⟨Z403,Z4126,Z403,Z403⟩,Z1496,(R u15 Z2391 15),Z3417⟩,⟨(R u92 Z607 92),(R u36 Z1822 36),Z2642,Z3663⟩,⟨(R Z962 u27 27),(R u36 Z2022 36),(R Z2858 u127 127),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1227,Z2299,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z473,Z4144,Z473,Z473⟩,(R u78 Z1546 78),(R (R Z2458 u44 44) u64 64),Z3500⟩,⟨(R u78 Z722 78),(R u101 Z1894 101),(R Z2699 u100 100),Z3719⟩,⟨(R u92 Z1032 92),(R Z2060 u100 100),Z2907,Z3885⟩⟩,⟨⟨⟨Z149,Z4046,Z149,Z149⟩,(R (R Z1311 u28 28) u58 58),Z2343,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u78 Z504 78),(R Z4165 u60 60),(R u78 Z504 78),(R u78 Z504 78)⟩,(R u101 (R u65 Z1704 65) 101),Z2488,Z3543⟩,⟨(R u78 Z818 78),(R u101 Z1935 101),Z2770,Z3763⟩,⟨(R u21 Z1077 21),(R (R Z2138 u44 44) u58 58),(R u121 Z2934 121),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4096,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u92 (R u91 Z1423 91) 92),(R u78 Z2368 78),Z3325⟩,⟨(R u91 Z548 91),(R Z1762 u100 100),Z2589,Z3618⟩,⟨Z901,(R u37 Z1974 37),Z2804,Z3813⟩,⟨(R u21 Z1130 21),(R (R Z2193 u44 44) u59 59),(R u121 Z2979 121),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4009,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1197 32),Z2261,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u1 Z408 1),(R Z4130 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1507,(R u63 Z2399 63),Z3434⟩,⟨(R u78 Z650 78),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2646,Z3670⟩,⟨(R u91 Z980 91),(R u36 Z2029 36),(R (R Z2881 u52 52) u64 64),Z3873⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4030,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u57 Z1242 57),(R u101 Z2313 101),Z3192⟩,⟨⟨(R Z481 u14 14),Z4149,(R Z481 u14 14),(R Z481 u14 14)⟩,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2465,Z3508⟩,⟨(R (R u15 Z748 15) u31 31),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37),Z3733⟩,⟨(R u21 Z1046 21),(R u57 Z2074 57),Z2911,Z3900⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4082,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u92 Z1316 92),(R Z2352 u14 14),Z3302⟩,⟨(R u15 Z513 15),(R u36 Z1726 36),Z2541,Z3564⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1939 101),Z2778,Z3776⟩,⟨(R u21 Z1083 21),Z2144,(R u121 Z2939 121),Z3922⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4100,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u92 (R u91 Z1430 91) 92),Z2372,Z3329⟩,⟨Z565,(R u36 Z1773 36),Z2593,Z3635⟩,⟨Z908,(R u101 Z1987 101),Z2813,Z3823⟩,⟨(R u21 Z1145 21),Z2201,(R u121 Z3027 121),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3996,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1167 85),Z2218,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z333,Z4118,Z333,Z333⟩,(R u21 Z1455 21),Z2383,Z3339⟩,⟨(R (R Z588 u28 28) u44 44),Z1808,(R (R Z2618 u52 52) u59 59),Z3652⟩,⟨Z930,(R u101 Z1999 101),(R u63 Z2826 63),Z3828⟩⟩,⟨⟨⟨Z61,Z4014,Z61,Z61⟩,Z1205,(R Z2273 u100 100),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z443 65),Z4136,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1525 u14 14),(R (R Z2432 u79 79) u127 127),Z3446⟩,⟨(R u78 Z700 78),(R u37 Z1875 37),Z2680,Z3708⟩,⟨Z992,Z2046,Z2887,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2325,Z3206⟩,⟨⟨Z495,Z4155,Z495,Z495⟩,(R u37 (R u1 Z1666 1) 37),Z2474,Z3515⟩,⟨(R u32 (R u15 Z785 15) 32),(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101),Z3749⟩,⟨(R u85 Z1064 85),(R u121 Z2100 121),(R u57 Z2927 57),Z3908⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4087,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u92 (R u91 Z1369 91) 92),Z2358,(R (R Z3315 u96 96) u127 127)⟩,⟨(R u15 Z525 15),Z1737,(R (R Z2565 u52 52) u58 58),Z3591⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1960 37),Z2794,Z3784⟩,⟨(R u85 Z1107 85),Z2166,(R u121 Z2945 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1171 85),Z2222,(R u92 Z3093 92)⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,(R u85 Z1488 85),(R u63 Z2388 63),Z3388⟩,⟨(R u92 Z597 92),(R Z1813 u100 100),Z2636,Z3658⟩,⟨Z943,(R u36 Z2017 36),Z2842,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1220,(R u37 Z2278 37),Z3158⟩,⟨⟨Z462,Z4141,Z462,Z462⟩,(R u78 Z1543 78),Z2444,Z3488⟩,⟨(R u78 Z719 78),(R u101 Z1889 101),Z2688,Z3715⟩,⟨(R (R Z1014 u28 28) u52 52),Z2053,Z2900,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1296,Z2335,Z3210⟩,⟨⟨Z500,Z4159,Z500,Z500⟩,(R u101 (R u65 Z1692 65) 101),Z2485,Z3522⟩,⟨(R u32 Z797 32),(R u101 Z1932 101),Z2766,Z3760⟩,⟨(R u85 Z1069 85),Z2112,(R u121 Z2931 121),Z3912⟩⟩,⟨⟨⟨Z179,Z4092,Z179,Z179⟩,(R u92 (R u91 Z1375 91) 92),(R u78 Z2365 78),Z3321⟩,⟨Z542,Z1758,Z2583,Z3615⟩,⟨Z897,(R u37 Z1970 37),Z2799,Z3791⟩,⟨(R u85 Z1112 85),Z2170,(R u121 Z2976 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1191 32),Z2255,(R u92 Z3098 92)⟩,⟨⟨Z404,Z4127,Z404,Z404⟩,Z1500,(R u63 (R u15 Z2392 15) 63),Z3428⟩,⟨Z613,(R u36 Z1825 36),Z2643,Z3665⟩,⟨Z968,(R u36 Z2023 36),Z2859,Z3861⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R Z1229 u96 96),(R u101 Z2304 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z474,(R Z4145 u60 60),Z474,Z474⟩,(R Z1548 u96 96),(R (R Z2460 u44 44) u64 64),Z3501⟩,⟨(R u78 Z723 78),(R u101 Z1895 101),Z2700,Z3721⟩,⟨(R u92 Z1033 92),Z2064,Z2908,Z3886⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4047 u60 60),(R u36 Z150 36),(R u36 Z150 36)⟩,(R (R Z1312 u28 28) u58 58),Z2346,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨Z505,Z1712,(R u57 Z2490 57),Z3545⟩,⟨Z821,(R u101 Z1936 101),Z2771,Z3764⟩,⟨(R u21 Z1078 21),(R (R Z2140 u44 44) u58 58),(R u121 Z2935 121),Z3916⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R Z4097 u60 60),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u92 (R u91 Z1424 91) 92),Z2369,Z3326⟩,⟨(R u91 Z554 91),Z1765,Z2590,Z3619⟩,⟨Z903,Z1983,Z2806,Z3816⟩,⟨(R u21 Z1132 21),(R (R Z2194 u44 44) u59 59),(R u121 Z2980 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4010,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u32 Z1199 32),Z2262,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1511 32),(R u63 (R u15 Z2401 15) 63),Z3436⟩,⟨(R u78 Z651 78),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2674,Z3680⟩,⟨Z981,(R u36 Z2030 36),(R Z2883 u64 64),Z3874⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4031 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1245 57),(R u101 Z2316 101),Z3193⟩,⟨⟨(R Z484 u14 14),Z4150,(R Z484 u14 14),(R Z484 u14 14)⟩,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2467,Z3509⟩,⟨(R (R u15 Z749 15) u31 31),Z1905,(R u37 (R u21 Z2720 21) 37),Z3742⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),(R u57 Z2923 57),Z3901⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4083,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u92 Z1325 92),(R Z2353 u14 14),Z3304⟩,⟨Z516,(R u36 Z1727 36),Z2547,Z3566⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),Z2790,Z3778⟩,⟨(R u21 Z1085 21),Z2145,(R u121 Z2940 121),Z3923⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4114,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u92 Z1435 92),(R u78 Z2373 78),Z3331⟩,⟨Z566,(R u36 Z1774 36),Z2594,Z3639⟩,⟨Z922,(R u101 Z1988 101),(R u63 Z2814 63),Z3824⟩,⟨(R Z1154 u31 31),Z2205,(R u121 Z3028 121),Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
