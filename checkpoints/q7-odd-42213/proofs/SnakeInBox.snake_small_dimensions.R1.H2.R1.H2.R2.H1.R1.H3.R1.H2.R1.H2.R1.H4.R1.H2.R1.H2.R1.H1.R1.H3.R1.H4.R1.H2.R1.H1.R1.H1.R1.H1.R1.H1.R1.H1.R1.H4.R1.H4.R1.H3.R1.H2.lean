import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s2690520 : Store4 := (node (node (node (node (node (lf 286725) (lf 12684992677) (lf 14698602707) (lf 2072701)) (node (lf 11342585993) (lf 1107989973884518550) (lf 68725987057741) (lf 3195187)) (node (lf 5838659591) (lf 55530505150469) (lf 60480052543526) (lf 10939990040)) (node (lf 1859747) (lf 1679437) (lf 1080995317913796814) (lf 131953475846196))) (node (node (lf 1089541) (lf 11879702671) (lf 9003002018649834406084) (lf 9335178535360133824700)) (node (lf 2951623176328392572936) (lf 8254906427) (lf 16980386013) (lf 3227975)) (node (lf 17593863946248) (lf 56630687883271) (lf 15638241449) (lf 11275624488)) (node (lf 8412490009117514285188) (lf 1695823) (lf 9445818464107210014896) (lf 14362894422))) (node (node (lf 1105927) (lf 132504104607919) (lf 9076798002144061472918) (lf 3195139)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 123710025212113) (lf 3293533)) (node (lf 14832377997) (lf 14564253893) (lf 68727060930637) (lf 15435874339)) (node (lf 22542538801160) (lf 1712209) (lf 2007219) (lf 126458065109076))) (node (node (lf 7305658333200028598407) (lf 1466515) (lf 549489738181656602) (lf 3178789)) (node (lf 10268876933) (lf 12953575601) (lf 59930162274341) (lf 83572547584016)) (node (lf 12953329817) (lf 1044953874766020744) (lf 9298240007368015970476) (lf 125355600674856)) (node (lf 1433773) (lf 123709085556881) (lf 16443547829) (lf 131956428636256)))) (node (node (node (lf 286739) (lf 15906349229) (lf 1744981) (lf 68727664902236)) (node (lf 9731940485) (lf 1581225) (lf 12839492372788973043788) (lf 3277117)) (node (lf 118207768879239) (lf 14295867589) (lf 9076870068535266394278) (lf 10201096216)) (node (lf 29139809902597) (lf 6241755205) (lf 62129856946257) (lf 14228652116))) (node (node (lf 4630683653) (lf 16040583343) (lf 9003002017000365523092) (lf 999486)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 16980353229) (lf 3195211)) (node (lf 14563877013) (lf 14430101703) (lf 893035) (lf 1573027)) (node (lf 56627600613383) (lf 7449731143) (lf 9445818463007429755056) (lf 15302418532))) (node (node (lf 1543626759) (lf 132504104607913) (lf 119311441764505) (lf 3293443)) (node (lf 46732801122323) (lf 139101174472885) (lf 9445746397716005191840) (lf 3178861)) (node (lf 2214813719) (lf 14027382921) (lf 110016382146554406048989228) (lf 1925283)) (node (lf 128104984289447) (lf 62128917192721) (lf 2023603) (lf 138552693194836))) (node (node (lf 22541666164741) (lf 33538661720085) (lf 14832853147) (lf 3227943)) (node (lf 12147925125) (lf 9445602264933595480224) (lf 59380406452260) (lf 98965710602256)) (node (lf 15101075617) (lf 745551) (lf 62129856897103) (lf 131952670539816)) (node (lf 1433763) (lf 132506252353681) (lf 2023655) (lf 15772450916)))) (node (node (node (lf 1335429) (lf 3288719399) (lf 50583239802900) (lf 68726725247036)) (node (lf 918828891648401540) (lf 12953493657) (lf 139103053766869) (lf 3178821)) (node (lf 963853893275631750) (lf 14295801989) (lf 132506789404901) (lf 123155503644696)) (node (lf 55528894275589) (lf 14832771277) (lf 62129789829200) (lf 15436611686))) (node (node (lf 11074084997) (lf 62125695688745) (lf 5839142934) (lf 141304224555201)) (node (lf 5570207763) (lf 1548349) (lf 122610177982670) (lf 3342667)) (node (lf 14698111123) (lf 14430036103) (lf 1941739) (lf 14227767331)) (node (lf 15503532199) (lf 14027448519) (lf 811091) (lf 1597547))) (node (node (lf 4765048839) (lf 1466419) (lf 15101272277) (lf 3326217)) (node (lf 46732801122309) (lf 16980091061) (lf 1859683) (lf 3342701)) (node (lf 17593931055118) (lf 15638143173) (lf 132507057823949) (lf 16912769148)) (node (lf 385069) (lf 16174948559) (lf 1859795) (lf 14362173526))) (node (node (lf 9731907719) (lf 32988905898004) (lf 14698569883) (lf 3195179)) (node (lf 7822230218758660702340) (lf 680003) (lf 9003074085041039229092) (lf 117657408552976)) (node (lf 1008911880453030032) (lf 1794253) (lf 7449927759) (lf 13087703092)) (node (lf 3288703013) (lf 6107603027) (lf 8389615707) (lf 15772467302)))) (node (node (node (lf 1597575) (lf 7449468967) (lf 134705007239381) (lf 9445872513900345131228)) (node (lf 113261375774854) (lf 1531963) (lf 139103322218709) (lf 3293509)) (node (lf 18143619768329) (lf 125908377182341) (lf 132506789404841) (lf 15771828248)) (node (lf 125905424130181) (lf 13758931085) (lf 132507192107185) (lf 16913006716))) (node (node (lf 11074183301) (lf 11215841098488869093392) (lf 9076798002144061571270) (lf 141304157438144)) (node (lf 12013707411) (lf 1423205656064114732) (lf 6510313504) (lf 3162451)) (node (lf 12684894363) (lf 127007486173319) (lf 1941613) (lf 15033172003)) (node (lf 26940786663461) (lf 16040714439) (lf 2023669) (lf 16913031292))) (node (node (lf 13355786375) (lf 1482931) (lf 1008925627905638552) (lf 3277077)) (node (lf 117108257235091) (lf 516155) (lf 8634112179769926238370) (lf 3342703)) (node (lf 6509830169) (lf 1044953874766020804) (lf 132507057627309) (lf 13087604776)) (node (lf 385059) (lf 15101206733) (lf 16980549861) (lf 125359358771296))) (node (node (lf 9731907717) (lf 1466519) (lf 68725987057755) (lf 3326251)) (node (lf 1677910023) (lf 1728707) (lf 9003074085041038983332) (lf 15771762704)) (node (lf 811043) (lf 1925327) (lf 132507192058063) (lf 125356405981236)) (node (lf 7315234853) (lf 102157552558725185994768402) (lf 16980599003) (lf 16108052592))))) (node (node (node (node (lf 155655) (lf 11611185293) (lf 14430134419) (lf 68727732019261)) (node (lf 11342651529) (lf 1581237) (lf 68725718556749) (lf 3227955)) (node (lf 10268893331) (lf 55531042021381) (lf 56631426072614) (lf 92369177608216)) (node (lf 1351717) (lf 5436448837) (lf 1080995317913600174) (lf 138550545711156))) (node (node (lf 1409359877) (lf 16040468655) (lf 8117540287063797563540) (lf 9445872510601273245884)) (node (lf 6493974569610265067656) (lf 4501284810151336230938) (lf 139103053717709) (lf 3293511)) (node (lf 17593863929864) (lf 12027736550504854511682) (lf 16175145129) (lf 12080021539)) (node (lf 8412526037914533249156) (lf 5436465223) (lf 8892402629997261095088) (lf 15033172035))) (node (node (lf 1543577607) (lf 132503030833321) (lf 9076798001593970114710) (lf 3227907)) (node (lf 1220629) (lf 16980091067) (lf 141302345441441) (lf 3342685)) (node (lf 990879889287708812) (lf 15637995717) (lf 68727060930605) (lf 15436374118)) (node (lf 26391030841352) (lf 62128917192783) (lf 2056439) (lf 14227955796))) (node (node (lf 1122313) (lf 12550824083) (lf 14967087323) (lf 3227941)) (node (lf 14295441557) (lf 12953559217) (lf 59380406698052) (lf 9663963152)) (node (lf 15100813465) (lf 1044953874766004360) (lf 9298226494919463764140) (lf 126455112319016)) (node (lf 1417379) (lf 16175079633) (lf 16443416757) (lf 138553498501216)))) (node (node (node (lf 9518817198302440767492) (lf 15906218125) (lf 51132995624981) (lf 68727664902204)) (node (lf 11611021453) (lf 1581209) (lf 123709890978005) (lf 3309885)) (node (lf 14429659287) (lf 15369609413) (lf 9076843046387410583718) (lf 13087473688)) (node (lf 55528894308389) (lf 7315497029) (lf 62129856946225) (lf 14362869846))) (node (node (lf 4630814725) (lf 16040452239) (lf 9003002018649834291348) (lf 901182)) (node (lf 7674638256168252833928) (lf 12550824091) (lf 123710025195735) (lf 3244363)) (node (lf 7969714099905612644488) (lf 15503843527) (lf 909419) (lf 548899)) (node (lf 10846892702916925472774) (lf 5302181903) (lf 1007715) (lf 15435874371))) (node (node (lf 4764852231) (lf 132503030800529) (lf 15101272279) (lf 3326211)) (node (lf 29138736029701) (lf 12953559213) (lf 9445746397716005126304) (lf 3195245)) (node (lf 4228128795) (lf 15638143175) (lf 110016824881924623630434348) (lf 16107044899)) (node (lf 11879653541) (lf 12396644407632502292496) (lf 2056419) (lf 123159664394326))) (node (node (lf 22541666230281) (lf 32988906012708) (lf 14967070931) (lf 3309863)) (node (lf 14295408773) (lf 1597507) (lf 130307497681061) (lf 12886081552)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 62129856897071) (lf 138549740404776)) (node (lf 1532079) (lf 8855446076609906966672) (lf 2023639) (lf 131956697071716)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 46734747664404) (lf 139105067180253)) (node (lf 1140973575) (lf 12148088985) (lf 14832853205) (lf 3195205)) (node (lf 1253401) (lf 15369543813) (lf 15638257893) (lf 125354526933016)) (node (lf 88255274378863047984037892) (lf 15906513101) (lf 62129789829168) (lf 1572971))) (node (node (lf 13221568645) (lf 26941055115281) (lf 47834259308566) (lf 141303419248833)) (node (lf 3422740499) (lf 68723570860085) (lf 1843297) (lf 3178833)) (node (lf 14698373275) (lf 15503777927) (lf 1958123) (lf 14228414548)) (node (lf 15503581351) (lf 14966989007) (lf 811059) (lf 16107044931))) (node (node (lf 2582715319200744800263) (lf 3959857203) (lf 123709622493337) (lf 3260685)) (node (lf 10182981044251920580612) (lf 16980091053) (lf 6913040483) (lf 3162479)) (node (lf 34087008157710) (lf 14564237449) (lf 132507057823917) (lf 98967321215016)) (node (lf 368675) (lf 14027448465) (lf 1859763) (lf 15772336214))) (node (node (lf 10268778631) (lf 12685058213) (lf 9224371956933029675162) (lf 3244331)) (node (lf 1237015) (lf 811075) (lf 8707908163813707907236) (lf 123154966773776)) (node (lf 303139) (lf 1925325) (lf 7449927727) (lf 116560312827956)) (node (lf 4094042157) (lf 5704933395) (lf 8389615675) (lf 131956831289446)))) (node (node (node (lf 1335443) (lf 4228243471) (lf 121510599237781) (lf 9445872513900345131196)) (node (lf 1187857) (lf 4228358203) (lf 15101305045) (lf 3342661)) (node (lf 18143619751945) (lf 8412670172895966150788) (lf 15638257833) (lf 131951596797976)) (node (lf 125906229502117) (lf 15906611405) (lf 141303419347177) (lf 14227767363))) (node (node (lf 13221666949) (lf 11216124826914795126800) (lf 8191327264458147414166) (lf 141303352131776)) (node (lf 10403111059) (lf 106115557187765) (lf 53332488618016) (lf 3178845)) (node (lf 14832378011) (lf 127008023044231) (lf 68727060930661) (lf 15033720928)) (node (lf 22542605918217) (lf 13893165199) (lf 2056437) (lf 117661971955796))) (node (node (lf 10134610055) (lf 12550840499) (lf 1794139) (lf 3244315)) (node (lf 12147925139) (lf 516143) (lf 1876069) (lf 3252619)) (node (lf 6509830161) (lf 972891882010476680) (lf 139104127590605) (lf 116559507521576)) (node (lf 483375) (lf 16174948557) (lf 16980549845) (lf 126458870415456))) (node (node (lf 10268778629) (lf 1564839) (lf 68725718605909) (lf 3178801)) (node (lf 5838675991) (lf 1859779) (lf 1892455) (lf 131951059927056)) (node (lf 1351843) (lf 1794243) (lf 132507192058031) (lf 126455917625396)) (node (lf 7315365933) (lf 14430150867) (lf 16980598971) (lf 16912449643))))) (node (node (node (node (lf 286727) (lf 15906218149) (lf 14698569875) (lf 68727731888189)) (node (lf 6198790635083801870468) (lf 1482921) (lf 12839366271999406669900) (lf 3178813)) (node (lf 118207768879251) (lf 11953868503918561476612) (lf 60480052314150) (lf 98966247473176)) (node (lf 29140078370853) (lf 6241787981) (lf 1076488969238724782) (lf 1572931))) (node (node (lf 2483101701) (lf 12819226791) (lf 9003002018649834406036) (lf 999534)) (node (lf 7674566190327676371080) (lf 12819341499) (lf 14832804045) (lf 3342663)) (node (lf 10805780629) (lf 12027664488512300269574) (lf 1080992019110461608) (lf 12080930868)) (node (lf 1368103) (lf 7449747535) (lf 9445818464107209818288) (lf 15033983072))) (node (node (lf 2617319431) (lf 106114751766673) (lf 123709622509781) (lf 3252619)) (node (lf 29138736029715) (lf 106115557138605) (lf 9445746397716005191888) (lf 3318163)) (node (lf 990895282853200020) (lf 13356277897) (lf 68726792429645) (lf 876579)) (node (lf 26391030824968) (lf 53331750412305) (lf 2023651) (lf 15772319828))) (node (node (lf 13745036271623) (lf 1482805) (lf 14832853203) (lf 3309861)) (node (lf 117108257235077) (lf 17248559281) (lf 59380406698020) (lf 10939924496)) (node (lf 12953329809) (lf 647245) (lf 1957999) (lf 11275165736)) (node (lf 1532077) (lf 15101206673) (lf 1135041811574325428) (lf 126459138850916)))) (node (node (node (lf 1106053) (lf 8707709976289488437388) (lf 51132995510293) (lf 68727664771132)) (node (lf 13758505101) (lf 1384601) (lf 139103322218715) (lf 3326269)) (node (lf 14429642899) (lf 13758931077) (lf 9076870068535266164902) (lf 116558433779736)) (node (lf 55528088969221) (lf 7315628109) (lf 62129856716849) (lf 15033958496))) (node (node (lf 9463472261) (lf 8781505959783715618958) (lf 1761367) (lf 141304224686305)) (node (lf 1543675923) (lf 16845856923) (lf 123710025162959) (lf 3260747)) (node (lf 1270064576834265106) (lf 13893165191) (lf 876643) (lf 1335363)) (node (lf 10847144907794593103878) (lf 7449731087) (lf 1007699) (lf 15436636262))) (node (node (lf 2617434119) (lf 132504104607889) (lf 123709622509721) (lf 3350935)) (node (lf 46730922074117) (lf 139101174472877) (lf 9445746397715736690848) (lf 3244397)) (node (lf 4228128791) (lf 14564253833) (lf 110016824868412175078228012) (lf 16107462768)) (node (lf 15637749925) (lf 12396716465226540220432) (lf 2056403) (lf 125358687682646))) (node (node (lf 9739988966106397196292) (lf 32988906012692) (lf 16846151899) (lf 3326247)) (node (lf 14295670933) (lf 565315) (lf 130307497435301) (lf 13087408144)) (node (lf 123708011454617) (lf 1695949) (lf 7584211023) (lf 12886376500)) (node (lf 1925295) (lf 1728595) (lf 2056315) (lf 138553766936676)))) (node (node (node (lf 1204359) (lf 7449485359) (lf 414377900465750036) (lf 139105067180221)) (node (lf 96216999387271) (lf 12953395353) (lf 16980353243) (lf 3227973)) (node (lf 18143619768341) (lf 125908377247941) (lf 128108608659625) (lf 126454038577176)) (node (lf 125905692598437) (lf 14832738501) (lf 62129789599792) (lf 1925312))) (node (node (lf 11074117765) (lf 62125695672361) (lf 5839044630) (lf 141304157569248)) (node (lf 5570224147) (lf 68723570810925) (lf 53332555735073) (lf 3211601)) (node (lf 119859250946194) (lf 127008023109831) (lf 1925347) (lf 14362001443)) (node (lf 15503515783) (lf 16040730831) (lf 679987) (lf 16107724912))) (node (node (lf 10134560903) (lf 3557187603) (lf 14564368537) (lf 3178773)) (node (lf 10182981059645083369476) (lf 9298023808194401697964) (lf 106993846205060452603936802) (lf 3211631)) (node (lf 1318945) (lf 15638143185) (lf 139104396091597) (lf 12886278184)) (node (lf 483373) (lf 132506252353743) (lf 1728691) (lf 131955757547606))) (node (node (lf 11342520455) (lf 12148056213) (lf 1810525) (lf 3260715)) (node (lf 1677910035) (lf 1614019) (lf 9003056068993060733092) (lf 125353990062096)) (node (lf 319523) (lf 1695939) (lf 7449731119) (lf 117659824472116)) (node (lf 7315267629) (lf 6107619411) (lf 1007707) (lf 138553901154406)))) (node (node (node (lf 1597587) (lf 7449600047) (lf 134704738771093) (lf 9445872513900345000124)) (node (lf 44533509398537) (lf 8254890043) (lf 139103322218701) (lf 3162439)) (node (lf 17593863946260) (lf 1630279) (lf 16175145189) (lf 138548666662936)) (node (lf 125906229436549) (lf 15906480269) (lf 141303419314353) (lf 14228676692))) (node (node (lf 13221798021) (lf 132503030849705) (lf 9076798002144061571222) (lf 3162371)) (node (lf 14161207443) (lf 12953559227) (lf 6510215200) (lf 3244381)) (node (lf 12684845197) (lf 8486466157489704943750) (lf 62129722662989) (lf 15301640227)) (node (lf 26940786647049) (lf 16040845519) (lf 2007267) (lf 123159530176596))) (node (node (lf 13355901063) (lf 12148170899) (lf 6241869907) (lf 3277083)) (node (lf 14295408787) (lf 12953575611) (lf 59930162520101) (lf 3187075)) (node (lf 53328528744465) (lf 1044949476048404616) (lf 139104127590573) (lf 117659019165736)) (node (lf 483363) (lf 14027432081) (lf 16980549813) (lf 15033262176))) (node (node (lf 11342520453) (lf 1564823) (lf 53332555767885) (lf 3211569)) (node (lf 47830433718279) (lf 1613893) (lf 61029808136231) (lf 138548129792016)) (node (lf 1368227) (lf 1925339) (lf 132507191861423) (lf 12080472116)) (node (lf 11879686309) (lf 14698586323) (lf 16846119099) (lf 16913358972))))) (node (node (node (node (lf 548871) (lf 12684992653) (lf 8043744303020015894674) (lf 68726792364093)) (node (lf 1207006484530044932) (lf 1482905) (lf 12839492374438441861196) (lf 3244349)) (node (lf 10268893319) (lf 11953940561512599404548) (lf 9076870068535266394310) (lf 12886147096)) (node (lf 55528357437477) (lf 7315529805) (lf 1974385) (lf 1597632))) (node (node (lf 4630585349) (lf 16040452263) (lf 9002984002601856041108) (lf 8188182590)) (node (lf 7674638247921714299016) (lf 12685107355) (lf 16980353237) (lf 3162443)) (node (lf 10268876937) (lf 12027736546106338197510) (lf 1925227) (lf 1572899)) (node (lf 56628003282983) (lf 5436465167) (lf 9445818464106941382832) (lf 15301640259))) (node (node (lf 4764803079) (lf 132504104607917) (lf 14564384981) (lf 3260675)) (node (lf 46730922074131) (lf 12953559221) (lf 8302034753247350751392) (lf 3228003)) (node (lf 990895282853150860) (lf 15638077639) (lf 68726792429613) (lf 1335403)) (node (lf 11342766245) (lf 62128917192781) (lf 2023635) (lf 131955623329876))) (node (node (lf 22541666164743) (lf 33538661834773) (lf 16846135515) (lf 3211559)) (node (lf 117110136316053) (lf 17248559265) (lf 55531914428452) (lf 92368640737296)) (node (lf 15100813457) (lf 745549) (lf 7584211047) (lf 15771959336)) (node (lf 1925293) (lf 16174948497) (lf 16577781975) (lf 15301697636)))) (node (node (node (lf 1204357) (lf 1433647) (lf 50583239802948) (lf 563017030879117372)) (node (lf 13758472325) (lf 12953493673) (lf 15101305051) (lf 3350935)) (node (lf 14429642887) (lf 15369674949) (lf 9076870067985174806694) (lf 117657945423896)) (node (lf 55528894341157) (lf 14027432133) (lf 62129722499121) (lf 15302393956))) (node (node (lf 10000343173) (lf 1450033) (lf 5839142982) (lf 141304224686273)) (node (lf 3422724115) (lf 9224227824150620029082) (lf 123160269373646) (lf 3293515)) (node (lf 12550627475) (lf 15503909063) (lf 1007723) (lf 1597603)) (node (lf 127005338443943) (lf 495439944778039310) (lf 1007667) (lf 1925187))) (node (node (lf 4764917767) (lf 8855234388183685070992) (lf 14564384921) (lf 3178761)) (node (lf 46732801155093) (lf 16980123837) (lf 9445746396616225063072) (lf 3309933)) (node (lf 4228079639) (lf 14564335813) (lf 139104396091621) (lf 16912449571)) (node (lf 8560081976655523119240) (lf 15101206735) (lf 2056371) (lf 126458199326806))) (node (node (lf 9740061023700435124228) (lf 29140413874196) (lf 14967070875) (lf 3162411)) (node (lf 117110136283269) (lf 581699) (lf 9003074085041039229124) (lf 116557896908816)) (node (lf 123708011454609) (lf 1679555) (lf 7584210991) (lf 12080144436)) (node (lf 1053944579064430754) (lf 5839167571) (lf 1024123) (lf 15435915366)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 50583239688212) (lf 141304224653501)) (node (lf 113259362508934) (lf 105565197238424) (lf 123709890928845) (lf 3260741)) (node (lf 13745439023113) (lf 125907840311429) (lf 16175145191) (lf 10201423896)) (node (lf 125906229469349) (lf 15906480325) (lf 62129655382064) (lf 16107700336))) (node (node (lf 13221601413) (lf 62125695639569) (lf 122610110881991) (lf 141304157569216)) (node (lf 10134659219) (lf 1423171021246464044) (lf 6510313552) (lf 3244369)) (node (lf 10805797013) (lf 118211393151111) (lf 2056427) (lf 14362632278)) (node (lf 1384489) (lf 14966972615) (lf 67076786634802) (lf 16912449603))) (node (node (lf 11208302727) (lf 11289668610479358230546) (lf 15101272217) (lf 3227925)) (node (lf 10268876947) (lf 1564735) (lf 15504023779) (lf 3285391)) (node (lf 2214797329) (lf 15638143113) (lf 139104396091565) (lf 11274838056)) (node (lf 876589) (lf 123709085573265) (lf 9224480056518695862450) (lf 138552827412566))) (node (node (lf 84122371432581) (lf 9002857884217955877012) (lf 53332555817045) (lf 3309867)) (node (lf 47830433718291) (lf 1630403) (lf 9003074083391570215076) (lf 126453501706256)) (node (lf 417827) (lf 1794255) (lf 110620845065368920025317422) (lf 123157382692916)) (node (lf 4094009381) (lf 5839151123) (lf 1007675) (lf 16107044971)))) (node (node (node (lf 873787397950718084) (lf 11879702695) (lf 134704470204565) (lf 9445872513899808129212)) (node (lf 44533509529617) (lf 4228341811) (lf 15101305037) (lf 3211591)) (node (lf 13745371906056) (lf 56630687948871) (lf 132506789388457) (lf 11274616867)) (node (lf 6641602578041397330052) (lf 8707854109071898083468) (lf 9445818464107210014928) (lf 14362001475))) (node (node (lf 7231862348606289805445) (lf 106114751783057) (lf 9076770979996205891734) (lf 3187075)) (node (lf 14161240211) (lf 139101174472891) (lf 53332488618016) (lf 3277149)) (node (lf 10805747853) (lf 14027382981) (lf 62129722662957) (lf 15302156388)) (node (lf 26391030841380) (lf 16040714383) (lf 2007251) (lf 125358553464916))) (node (node (lf 13356032135) (lf 1532083) (lf 8255152219) (lf 3326235)) (node (lf 117110136283283) (lf 12953575599) (lf 55531981545509) (lf 3219847)) (node (lf 10805780625) (lf 1044953874094915720) (lf 8855504637150434525356) (lf 123156577386536)) (node (lf 10994736881380318609442) (lf 132506252353741) (lf 16443547861) (lf 15772418144))) (node (node (lf 10268844169) (lf 1368215) (lf 68725987057749) (lf 3260721)) (node (lf 5838659603) (lf 55531042086981) (lf 60480052543558) (lf 10200834072)) (node (lf 1466531) (lf 1053962173398220994) (lf 131407143362735) (lf 15772057652)) (node (lf 15906250925) (lf 14295916691) (lf 1135045110511911098) (lf 138554572243056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1882400c31f085d 0x17bc3144803894e 0x201e1f78430900b 0xd72404c5ad0c51) (w 0xe64048480b8a36 0x17842f1831a901b 0x188c2dd861e901f 0x188e067826c8c3f)) (q (w 0x13e2408c4810971 0x1422279c4f30b7a 0x4d227cc5c90ba6 0x50e0a18147054e) (w 0x108a153c5b50861 0x1092211c42b0b7e 0x10ae2ed86190b9a 0x18322e4c3ef0821))) (q (q (w 0x171c22048138bde 0x12b4194843b8876 0x205618884268883 0x1efa40bc0fb0869) (w 0x20663e387c90a9e 0xa4e14982910ea9 0x1aa240dc4d309fd 0x11543c4481d8dbe)) (q (w 0x208629084ee903f 0xa36145828d0ea9 0x1c0c411c2890e0d 0x142a413c28d104b) (w 0x1e4419785e70362 0x142a414c78b0eaa 0x146c3c8482b865e 0x10fa414c7551052)))) (q (q (q (w 0x17bc312482d865e 0x20c62d68624905f 0xc242104833885e 0x20de1f78412906b) (w 0x10ea41cc4570f19 0xc24211483b8662 0x20fe1f184ce907b 0x2062420c54f0c3d)) (q (w 0x210e30e861f0bb6 0xa4c3b682950ea5 0x17742ed87728527 0x19dc36286ae908b) (w 0x20ca423c1df06d6 0x7a1d5c3ab075a 0xb2430e43ad8662 0x193433c48338bba))) (q (q (w 0x16cc273467983be 0xb442ee861c9093 0x213618e842e9097 0x18aa427c5fb03dd) (w 0x176c21248518ace 0xe3c1b04853894e 0x155430f485586be 0xcc421f48578952)) (q (w 0x14362f4850c90b3 0x216e3bb816d0ed9 0x10fa1d6c2f70759 0x5843c6485d8baa) (w 0x14e430f485f82c6 0x20ee255883a90c3 0x18a2431c5f50c51 0x17e423948658b5e))))) (q (q (q (q (w 0x21a62da841290cf 0x133a33bc67703bd 0x159c2ca486b8942 0x21be1dc858490db) (w 0xedc231839506fd 0x11ca438c4cd099e 0x10c2098c4050262 0x129441e48739012)) (q (w 0x21de03f812a90eb 0x21e61e0806306c5 0x14e443dc5ef0c15 0x21fe18784f490fb) (w 0x22060c1818b0e26 0x9b2441c5fd0bad 0x207436a48858b6a 0x190a40ec57706d6))) (q (q (w 0x2c33988878db6 0x13d410285609113 0x221c355488b89de 0x1aaa443c36b0016) (w 0x16ac272488d8db6 0x22462ad84ee911f 0x224e16182d303dd 0x192a44ac18b09cd)) (q (w 0x974060464b8c9a 0x103c2d884e28c9b 0x226612f85d6912f 0x182244dc18b037d) (w 0x17e42eb489d8bde 0x22860c584e8913f 0x1042451c3c90979 0x190c00548a58b5a)))) (q (q (q (w 0x16d420846438c8a 0xba2453c26f0c8b 0x158a10fc225043e 0x8962d085a70726) (w 0x220a454c06b0241 0x3cc08e48838802 0x22b61c586089157 0x77a0d7c1af03dd)) (q (w 0x19cc0ef48899112 0x10442d686088ce7 0x22c62d584e2915f 0x7ba355c6ab06d5) (w 0x16b430642bb8576 0x173c13b48b3881e 0x9ba45bc84b116b 0x33c13748b990d2))) (q (q (w 0x22f60ac84bc9177 0x104a45fc55d09e1 0x18f400548c185fa 0x3ec08e463d8c7e) (w 0x230e1f7842e8c7f 0x22ea462c0f30869 0x482463c17302ee 0x6240e048c982b2)) (q (w 0x233612f82ae9197 0x18fa467c0c30239 0x129c30f48d182aa 0x30c23a842491a7) (w 0x235e18c84f491ab 0x48a46cc53b0c11 0x5940a348db8196 0x237e0c581c091bb)))))) (q (q (q (q (q (w 0x108a470c5af0c19 0x9842eb48e38632 0x6c43aa48e587fe 0x183e2f7860e91cf) (w 0x1092474c0770149 0xfec21e48eb894e 0xab415585d691db 0x150c15a860a8557)) (q (w 0x23a604488e8855b 0x7ba15dc2c50575 0x189215ec2bd0596 0x16b420942c58ade) (w 0x23c617e842291df 0xd8a479c3b1098d 0xfec21348f58062 0x23e62d984e491ef))) (q (q (w 0x159c31248fb84de 0xd7c1f1852491fb 0x10e247fc44b06b6 0x10fa480c4010956) (w 0x17ac08689038806 0x241e2d58608920b 0x1ff415d490989c6 0x1b7c34942bb8592)) (q (w 0x242e1dc85828d27 0x24362b88573108d 0x13fa487c4d70a11 0x159c2c949118ace) (w 0x24562d584fe9227 0x245e24e83d9099d 0x24661ea84ad0999 0x132248dc49f099d)))) (q (q (q (w 0x182a48ec4ab091e 0xb5c402491f8a76 0x248e23a84229243 0x139a492c4a10c39) (w 0x153c30d492785fa 0x1f1c2b387c09253 0x24b62b385009257 0x143a497c0590a15)) (q (w 0xf8c2d349318bce 0x192c00549338a3a 0x24d626985008c97 0x51a49bc33306c1) (w 0x134c2814939806a 0x14e42f686209277 0x1b8411b871a927b 0x250624c8424927f))) (q (q (w 0x250e2a8830b09dd 0xafe16682bf03dd 0x1e5a4a2c4d70a0d 0x1a524a3c6eb046e) (w 0x2236183836b111a 0x13da4a4c53b0a82 0x253630c894b8b96 0x253e01a82030341)) (q (w 0x253a406c0371019 0x14dc2ff494f82f6 0x161629985848bff 0xcf22c0c5330b01) (w 0xbec26c433d85ee 0x101e17c840689b3 0x203a18dc2f50635 0x112c220480f85ea))))) (q (q (q (q (w 0x160e29985828883 0x15822afc5310abd 0x14c42b145618a62 0x6860bd81a08ac7) (w 0x68a0cfc17b033d 0x14cc43741a382f6 0x242e299890a90df 0x152a2a6c5290a99)) (q (w 0x14a42a4454b8a52 0x6ae0ba81aa8a93 0x95a0d6c1750359 0xbc41fc425782ee) (w 0xc1e176830687f3 0xc8a192c2ef0649 0xbbc193432385de 0xc161768304864f))) (q (q (w 0x13522bbc52b0aed 0x5cc0c944d58a5a 0x21fe2ef887e8327 0x23a245fc5d9117d) (w 0x177c46b48e982be 0x25362ec894c91af 0x210a438c2f510e1 0x14a44a448438c02)) (q (w 0x2436295890c9293 0x2a324c6490015 0x191c00546418c82 0x191e33781de8017) (w 0x77a337c67103bd 0x1a0c12b41df8cea 0x95e34082568ce3 0xdaa33ac6a706d5)))) (q (q (q (w 0x1ab41b546818d52 0x1a9e357836a8d07 0xfe21b5c6b106d5 0x1b1c26a43f98d72) (w 0x1a7636e869c89ab 0x191a354c6dd0da5 0x1b7433a46478dba 0xfe636e83f88ceb)) (q (w 0x1902356c6df0d95 0x1b7c33746418dbe 0x95e36f82568cdf 0x195a340c6df0d01) (w 0x1b6c33146578db6 0x19a636d86688cc7 0x1a8234ac6db0d29 0x1b6c33846a18db6))) (q (q (w 0x135636d84d48ce3 0x194a34bc6d70d2d 0x1b5c33f46538dae 0x2e36b800a8cff) (w 0x1a0a0efc6d703bd 0x1b1434c46838dae 0x1a8e36286a28d33 0x1922357c6c50d81)) (q (w 0x1b1435346498d8a 0x197e347865e8d4f 0x1942336c68f0cd9 0x1a3c34646518d1e) (w 0xdd61ba801e8d1b 0x7a17cc2f9003d 0x1ec400f42f585ea 0xbae175801e8d1f))))))) (q (q (q (q (q (q (w 0x7a17bc2f7003d 0xdbc00f42fb85f6 0xdee1bd801e86df 0x7a358c759003d) (w 0x1e7400f46b98f52 0x1b163c3801e8d83 0x7a363c7b9003d 0x1e8400f46cb8f6a)) (q (w 0x1b5e3d6801e8da7 0x7a36dc70b003d 0x1dc400f46dd8f4a 0x7e376801e8dbf) (w 0xdfa00ec01d06fd 0x4c1bf46ed8e5e 0x6600c837e8027 0x13621bfc7490dd9))) (q (q (w 0x1d1c34744d98302 0xbae39682ea8d1f 0x135217dc18105f5 0x1c8435844d582f2) (w 0x1ae639f86b88d63 0x1b12360c7330d81 0x1d4436346c58e52 0x1b2e3a686ca8d8f)) (q (w 0x1b5a369c7370da5 0x1c0436d46d78e86 0x1b7639d86dc8db7 0x7a36fc7250dbd) (w 0xbb44a4401f8dca 0x1bb60c588fa8dcb 0x40e08381030d89 0x1844083c53909ed)))) (q (q (q (w 0x62c424826a8e17 0xffc18882f88e5f 0x176c24c84250846 0x95412988888e93) (w 0x9c413681890eb3 0xf8c18983628ee3 0x23e413547878a3a 0x1e862f4850a8f3b)) (q (w 0x82430e47a58362 0xe5c2e687a98abe 0x10ac2ed84250846 0x148c1b0442b8932) (w 0xe2c42347ad87c6 0x1394273852903ea 0x1e042b3877a8f63 0x1ea63d486188f6b))) (q (q (w 0x1ee611b806b0389 0x10a2424c18b04d5 0x16bc42448fb85fa 0x1a441824949923e) (w 0x138c33a818d12a3 0x253c0a3495389ca 0x241e48384e492ab 0x221e1f983f1110d)) (q (w 0x139a4abc3c7097d 0x8142af49598306 0x2576434826c92b7 0x187c30e81ff109d) (w 0x69c0d48888909f 0x60c0d281be9113 0x25861e084bc92bf 0x258e1e183c706d5))))) (q (q (q (q (w 0x18824b2c5f50c49 0x23413b855f0b9e 0x259e0a3894f0116 0x14f42c849698bba) (w 0x25b62e6843e92d7 0x25be2c6896512c5 0x258c31385f70cf1 0x1e224b8c8630b1a)) (q (w 0x14ac2c949738506 0x5cc0df49758a52 0x1b3c2a6497782ea 0xfc420849798d4e) (w 0x25f64b184bc92f7 0x192a4bfc56d06d5 0x48406680c701f2 0x3d408e49818246))) (q (q (w 0x5544554983818e 0x261623b840e9157 0x6fa4c3c4770971 0x16dc2b384df035a) (w 0x14e42f68593058a 0x11d4183861f0c3a 0x47420884130166 0x19c4438643018e)) (q (w 0x19b44c0869500d2 0xf1c1e1897d0d56 0x11d443040b3930e 0x9da4c0c4bf0b2e) (w 0x262612c80c30306 0xbcc3d3841309ce 0x26024c5c2f105da 0x18ec0ac898b0166)))) (q (q (q (w 0x161c259897712ea 0x2ce14189730bba 0x25f24c0c0630389 0x11f44ab498d930e) (w 0x25a4105880c931f 0x3b431081470852 0x6dc2e785dd094e 0x26461fd81550b0e)) (q (w 0x3b40a3894f04ed 0x6dc4c885dd094e 0x3b44b4499182aa 0x5744c886f1094e) (w 0x25a62c381b702aa 0x1222005c00b0cb1 0x24d24c8c6750d76 0x111c21249938ace))) (q (q (w 0x129c4cbc0ed132b 0x2ce05983fb0bba 0x1e2a42cc0f310b1 0xd6a059c0b30506) (w 0x3b42124999865a 0x267625188349337 0x1b124cfc4d31221 0x26860098019003a)) (q (w 0x1892059c2d10165 0x268e2c8893d927a 0x15b42fb847d108d 0x218c3158629096e) (w 0x22403c80aa934b 0x4c1e980aa934f 0x18a24d4c08900f2 0x19e44d5c5f705b2)))))) (q (q (q (q (q (w 0xa0c3938793131a 0x17744c582350462 0x19c07c81209317 0x5e4272873c931b) (w 0x262c05949ad82e6 0x25a4168815912e6 0x1894150867892d3 0x12f42c6896f12e2)) (q (w 0x1c9c3c282350462 0x2cc4b482830f26 0x11fc44e40b385a2 0x25a629d84e28543) (w 0xbb417987a70f6e 0x25c623f84be92df 0xa824b9c5ef123d 0x1e643c787890a76))) (q (q (w 0x1a1415b42a18506 0x26be14e86471317 0x17c414e867912c5 0x26c63088609097e) (w 0x26ce29d847f120d 0x262a150c0b30541 0xf1c2f8829d0cea 0x165c30886090786)) (q (w 0x25d44d9853b030e 0x25d44be429d88fe 0x16ac2f8895292fb 0x26ce14d880492a7) (w 0xc74197881b0fe9 0x12e446a811c936b 0x16344da843f01e6 0x56422385eb097a)))) (q (q (q (w 0x23561fd85e30fda 0x1844304852f135d 0x26d612c8276935f 0x16ac0c1891f0562) (w 0x10a417e84e309d2 0x14ec1fd85e301da 0x8c413289af08ea 0x235429d89ad046a)) (q (w 0x26c42978608936f 0xfec2f189969363 0x26e614d8626932f 0x26c64d8858f097d) (w 0x111c4d884751335 0x23544db873d02b2 0x2cc4b78231046a 0x235615083fb0bc6))) (q (q (w 0x3bc08e88590d8d 0x11d421280c301be 0x17ac22381590972 0xc1242cc3fb0bc6) (w 0x26c60e284e900d2 0xada4d9c9b30cf1 0x26c40c389b303b6 0x25f433a868d0d22)) (q (w 0x247c3048479096a 0x165c1e183c712a6 0x254e4ba89770a76 0x18324bac2830f1d) (w 0x254c4ba497d8be6 0xa8420488d510b2 0xa8613280b312de 0xd3c1a980950151))))) (q (q (q (q (w 0x109421481ef0da6 0x9dc2ea825b04ba 0x51c4a780890116 0x178c07682c702ca) (w 0x26bc23a847f0f76 0x8c411a86f10f16 0x6dc132822f046e 0x14ec39a87370fa6)) (q (w 0xa744a940958f9a 0xa843e687d7012a 0x256059826512de 0x1402059c53b1139) (w 0x189a12dc56b034e 0x103a12ec213042a 0x18aa14ec2f105da 0x48a150c213042a))) (q (q (w 0x1340e043538186 0x12e242cc0670242 0x1ab433e48d582b2 0x7d41c3823b0a96) (w 0x19d4364854a92a7 0x14a40fa8387135f 0x26be29489ae9363 0x134c4d9c5770c49)) (q (w 0x7540f887b10b56 0x1a0433e86d50476 0x8ec323867a936f 0x26f601484e89377) (w 0xf344dfc6750d65 0x179c19784389383 0x27160fa854a9387 0xa4182864b0d35)))) (q (q (q (w 0x111c21e49c785da 0xa409149c987f6 0x273629684e49397 0x19c614f86710ce5) (w 0x273e087810d0d8d 0x27460ba81730381 0x274e2a282ff112d 0x24262a283831211)) (q (w 0x140a005c00b01a9 0x33409149d5809e 0x134c27249d780d2 0x105c17f888693b3) (w 0x272a443c29d0822 0x1344ea49cb80d2 0x27561c18304809b 0x13a44edc3871389))) (q (q (w 0x192c366869b13aa 0x254c4d646cd8c86 0x134c27149dd83b2 0x26f60c689bc93bf) (w 0x8ea4f0c2830f25 0xd9c1e649e38cfa 0xe344d7436786d2 0x7563d884e503aa)) (q (w 0x1ec61c4838d09d1 0x190c35f80c70911 0x1e124f2c6ab0d06 0x279e3db87b30c5e) (w 0x102c22e80b107f1 0x16dc26985768817 0x18a43128671074a 0x17dc05686a90816)))))))) (q (q (q (q (q (q (q (w 0x26ec09081230cf6 0x7c40de89e10476 0x2752338c2a104ca 0x26dc36a84770d26) (w 0x272c31283a50aee 0x139427485ab0a5a 0x254c4ee867113b2 0x14b625e83850542)) (q (w 0x1e642ee82d11369 0x1ac09180c30506 0x18a42d581d48ce3 0x69414082d710c6) (w 0x3cc33881830382 0x1ac1e2812113a2 0xa840ac84bd0a5a 0x279c46a85eb04b2))) (q (q (w 0x173c30e41d5812a 0x13a420686cc8dab 0xb6432346cd937a 0x276c4d886c910c6) (w 0x60c42c86cd0a52 0x27441e282330ce2 0x1ac0908123015a 0x25415084bd0a5a)) (q (w 0x2182296c15911aa 0x1edc3c284e30592 0x75429682ed05e6 0x1b420eac8d508ea) (w 0x14b629489c50cf2 0x14be297852b0c49 0x1e22338c40d138d 0xe3427146cd932e)))) (q (q (q (w 0x22de2ee88b692a7 0x141a4d8c3e70b45 0x134c02649b7865e 0x276e1f3835c938b) (w 0x18624eec4d109c9 0x2d408f49e18a72 0x13742db83f90816 0x26ec14f829b0c16)) (q (w 0x8ec402852f0cf6 0x97423c847f02ba 0x26ca1fcc1f10bde 0x21c11d80a1078a) (w 0x196435486530cfe 0x35402489c50caa 0x48409180ad0016 0x7c40de818d07f2))) (q (q (w 0x17bc12e848108fe 0x19bc16c88048093 0x7d426981ad0cce 0x272c4de84e70a52) (w 0x48409180ad0016 0x21642f7825d0382 0x12f41d28624810f 0x35629489cc8143)) (q (w 0xfe62a381f30c15 0x19ec11d806b010d 0x3540ac80a10cea 0x120423f82650092) (w 0x17bc1fc825d08f2 0x21e4cb879a8093 0x178c1fd80ed11f5 0x5cc0bc873109ce))))) (q (q (q (q (w 0x1376458860a8817 0xbd21d3c3a70979 0x223c1fc4653807a 0x102c02443f98a8e) (w 0x11d40ea847f010e 0x110a024c09511aa 0x1244ba4087895e 0x7400c86b88093)) (q (w 0x1a40e240958026 0x111c41641d5831a 0xa0c366440b87f6 0x3cc090465588ea) (w 0xb243a882ba8cff 0x13fc16d81ac8577 0xe941d185ab0c56 0x190435586670142))) (q (q (w 0x6fc25e89830c86 0x11dc23e89b50306 0x17743c987270f0a 0x1a423f879905a2) (w 0x6d414046a980ce 0x18ac27f82d70f22 0x2841d283a30b56 0x3d432186ab097a)) (q (w 0x36c08e86c501e6 0x19c35480c301d2 0x1e1423b847d00d2 0x9642f587930e4e) (w 0x48c4c481c48d53 0x1e642ee82d10d52 0x1954141847f0092 0xfec07684288093)))) (q (q (q (w 0x1260ac80488cab 0x18a2354c9551369 0x5ec32946cd85ae 0x21663ca89a08ca7) (w 0x223e1c18387112d 0x1260ac80490971 0xa02458c5f70c4d 0x7417b4955834a)) (q (w 0x262636c857692eb 0x14224cbc3c106c1 0x1e2a4d0c57b0366 0x6436940498092) (w 0x26ce3e9801d0026 0x2a2024c2830091 0x43c21f49b582ca 0x18824dec5eb0662))) (q (q (w 0xfec4e149cb8bf6 0x159431249c3888e 0x145c1978360939b 0x27ae2fd861a93d3) (w 0x26344c189d70c85 0x275e00c8652931b 0x12e24f6c5cb0a0d 0xfc44c249ef8c0e)) (q (w 0x27c623f84b8930b 0x27ce123824103dd 0x225e23f853b112d 0x25d6194833112e9) (w 0x1fe400e80190d95 0x27de06f82f693eb 0x18224fcc30d06c5 0x14d426c49fb8be2)))))) (q (q (q (q (q (w 0xd84019835889b3 0x27fe18d835893fb 0xd6a500c0df084d 0x280e03c830d07ba) (w 0x164a233c4670bfd 0x281627289350372 0x281e198810f0875 0x281626985671409)) (q (w 0x1e6a504c0ed04ed 0x144192429d853a 0xc1c34c86ce9417 0xbe2506c5490d9f) (w 0xe8c27f4a0f8662 0x284e25e8a11874a 0x105a50ac2510b6d 0x68250bc303019a))) (q (q (w 0xf3c2664a19861e 0x28762b3882e9437 0x186250fc53b0b25 0x12642114a218c5a) (w 0x28962a786189447 0x16a2497c057125d 0x42c21e4a278aa2 0x28ae03982f89453)) (q (w 0xd7250cc3111431 0x1a441834a2d8782 0xff42144a2f8c7a 0x28ce1f684309463) (w 0x108a51ac3fb087d 0x15b43124a199432 0x139c0fc89ae946f 0xeae1d583ae9473)))) (q (q (q (w 0x10821d7c3fb0841 0x286251dc451061e 0x3ec4034a1988a2 0x28fe24c861e947b) (w 0x12e2520c3e30b51 0x17bc3134a4388f2 0xbc40678412948b 0xa0c3b74a4785da)) (q (w 0xec2124a49948e 0x56c4514a4b8842 0xf8c22584c4949b 0x3ac1888422949f) (w 0xbcc17684e294a3 0x18b41f484ca94a7 0xcae195850694ab 0x295e17882ef085d))) (q (q (w 0x131a479c4ad11e5 0x26da52cc4ad079e 0x179c21f4a5b8bce 0xbcc176889494bb) (w 0x2986102819e94bf 0x20b2531c2cf0c3d 0x13b4214482d8bce 0x2996187842689db)) (q (w 0x200a533c2c704ed 0x27f44ff48038bb6 0x29041f1844b0aaa 0x25062ed894093ff) (w 0x1332534c4a71495 0xedc21f43d787ae 0x5a42654a6b887a 0x10e402e843c94db))))) (q (q (q (q (w 0xcde19b843a94df 0x12ba301c60309c5 0x2442538c44308de 0x13ba488c2f305de) (w 0x177c5324a73861e 0x26762ed899c94cb 0x228a53ac3fb088e 0x38c4754a7782ba)) (q (w 0xf441b14a798bb6 0x29f652b879e94f7 0xd6a512c5d91449 0x291253fc3d90616) (w 0x9242d44a818ace 0x2a1618784229507 0x20ec00c4a8781ce 0xffc212483b8882))) (q (q (w 0x27ae2a789ea9513 0xcde2568109066d 0x4241988a7f1075 0x30c095483b80e6) (w 0x2a2e1ff8a6494ff 0x24a2546c4ab10cd 0x29bc17b49298bb2 0x10842e68618951f)) (q (w 0xe3e2ed838f0726 0x20b2548c07b06b5 0xed42d04a938806 0x2a5e32b8686952b) (w 0x21e60918879097d 0x13ca54cc4a70841 0x15f42d04a9b8306 0x2a761d9835a8b43)))) (q (q (q (w 0x2a1a54fc0730255 0xc3c1d74a8788aa 0x2a8616b8280875f 0x10f2551c28b0f09) (w 0x17442774aa58802 0x13d453084ee954f 0xd8a530c5bf0ba2 0x3645454aa987c6)) (q (w 0x2aae31688409517 0x12ba556c5eb0501 0x176c2104aaf88c6 0x17ac4764ab18932) (w 0x2ace23a862091db 0x67a55ac6690359 0x111c53e4ab78406 0x29f4524879a94fb))) (q (q (w 0x29263c28aa30e12 0xc6a53ec07906b5 0x2ae61ac89fd072e 0x64009801d0d81) (w 0x3843604abb8f8a 0x88c2c14abd81ae 0x2afe1f784328447 0xd8c1dc80590679)) (q (w 0x179c2054ac186b2 0x22662f488988817 0x6aa561c03d033d 0x2b1627f85030432) (w 0xae2563c4d70f49 0x87414d81df0d12 0xb3c317861e83bf 0x7bc44989ca9593))))))) (q (q (q (q (q (q (w 0x324068864a9397 0x2b3623f88b29597 0x4c00c801d0db5 0x10045464acf8e32) (w 0xf6400c4a8d891a 0x129c3e34ad1879e 0x4c4fa4ad3819e 0x129424989f58ff2)) (q (w 0x1d663ac826c95ab 0x10c21d7c5df075d 0x14545634ad781f6 0x20d624b8834958f) (w 0xad413581f90c21 0x2b661d183268c23 0x29e054813f014d 0x4fe39e853b1359))) (q (q (w 0x1d0256dc10b087d 0x1474289874b125a 0xc92496c17902ea 0x140c2b8867507ea) (w 0x145c34e87410a02 0x14ec182874b0d22 0x1cf44d684e70a8a 0x5dc0ba892d0b6e)) (q (w 0x5e40b980050002 0x162f787450e56 0x48a34ec2830e4d 0x57425e472b80c6) (w 0x249e49384288e8b 0x1392487c1b3121d 0x15944d849ad8a72 0x26c60bc81750a02)))) (q (q (q (w 0x1d0256ec8310861 0x5d418e832f1276 0x1ac0914adf86c2 0x2b8e2af861a95c3) (w 0x2b961fd844714c9 0x16da4dbc4d7136d 0x17bc0bc817707de 0x13942a2830495cf)) (q (w 0x5e40b9800109ce 0x34c32c869715d3 0x24000817704de 0x44c34e872302e6) (w 0x38c22a8a650e7a 0x5e42db83ed0e62 0xe1c25b465982ee 0x11d439c86090a92))) (q (q (w 0xc3c532842908a2 0x1ab4574873d0bbe 0xfb439881d30d26 0x9bc06181790b6e) (w 0x1a74391817302ee 0x1a4e0ae84b88a93 0x135c3a089b10dc6 0x1ce4304853909de)) (q (w 0x2994214845108ea 0x1ab61f685df061e 0x12da4d8c565105d 0x1d042808ae98b12) (w 0x177c18784ef09ae 0x1ce429c853b0e7a 0x5d423a849b0c12 0xc3c2144aeb82f2))))) (q (q (q (q (w 0x2bac3a54aed8bbe 0x1ab61f68aed0d5a 0x1ab409f854913c5 0x25dc11781d903a6) (w 0x9bc06181c100d6 0x5e434e87230b6e 0x5cc0ba873102ee 0x1bfc39382890e3e)) (q (w 0x2b9c2f780050cb2 0x1a74463872282eb 0x152622b883e83b3 0xac4430465982c6) (w 0xe74105855e8d5b 0x21861458726907f 0x7660ec89778dfe 0x1c8c0b9817704dd))) (q (q (w 0x1a5c34449e38d3a 0x187234bc2b9060e 0x17342144ae7894e 0x23c606188f095d7) (w 0x2bbe2e6845514f1 0x415c8a9701a5 0x60ee81d30012 0x2004c3b3099d)) (q (w 0x16da000c1d902ea 0x5e40bb83f50bea 0x2bc61c28488952f 0x5dc4f1800104d5) (w 0x634e872302e6 0x2bce1f18451099d 0x76439884990c62 0x141a57ac1750e9e)))) (q (q (q (w 0xe742af8741125a 0x15942b385c30b96 0x187430f820b063a 0xb3c0a3843515ba) (w 0x2bd43a589e30186 0x1cc424c86310bb6 0x3ec0ba874f03b2 0x1ce23a0c1690002)) (q (w 0x4393874111aa 0x1abc57888bc925b 0x7740e982b90d16 0x10ba0bac1d902ea) (w 0x74e05083a30b5a 0x5dc54b817504d5 0x434e872302e6 0x17a44874001925a))) (q (q (w 0x1ce43a0872682e7 0x30c47540018002 0x7760828a9282eb 0x1ce62aa83df0b51) (w 0x26523a0c44f1059 0x129c475c3fb0bb6 0x1bfc0678731121f 0x1cd44f180c310c2)) (q (w 0x1d3c34e87230002 0x1d3e16788568dff 0x1cd45328adf0e79 0x141f384470002) (w 0x2744031806b0dc6 0x16dc1f680010e6a 0x1cc40bb85ef02f2 0x1634e8723118e)))))) (q (q (q (q (q (w 0x1c9c00282890e3d 0x278c06189770dfe 0x111c532813e800b 0xfec37f80050e96) (w 0x439a81d90e62 0x161978ac68003 0x64f180c30001 0x5d209fc10b14d5)) (q (w 0x2a8c38441758bb6 0x5e617984d482ef 0xeba0ecca4702ed 0x115454542f3888e) (w 0x77622781dc875f 0x195226ac62f0e9d 0x177c51d46558bc6 0xe3e1c8838e8d3b))) (q (q (w 0x27aa371c44b14b1 0x11443a446ff8bb2 0x1c7e24189d28e13 0x25e2391c44f1075) (w 0x7c41fc47278a52 0x1cc631689fe87f3 0x242239ac385111d 0x2dc481473d870a)) (q (w 0x11dc23e836a8e93 0x1d3e26988948e97 0x187c45b85cd09d9 0x3b416884a70c3a) (w 0x20ee00e89d689db 0x72c1a785a70afa 0xe5c0d0855f039a 0x109421481ef007a)))) (q (q (q (w 0x17ec2fc817b040a 0x22dc30f85370b9a 0x129c07682d11096 0x20fc0a341cb8bb6) (w 0x9ba1a7c61f039b 0x19c0e0483f8322 0x451748618352 0x22561cb861e911f)) (q (w 0x10ca45bc3e5099d 0x132a463c3f701ee 0x192c4bf490387c6 0x16b41fa83f70c4a) (w 0x1fa404a49098002 0xf8c22884c4812b 0x25de02281aa925b 0x48c09080ad138d))) (q (q (w 0x3dc21849798002 0x126c0b484ce92ff 0x265631983e308a2 0x1092077c0ef13ed) (w 0x3be07784290682 0x274624188ad081d 0x12e24e9c5b10861 0x7e42a549d782b6)) (q (w 0x278e2d884e709c6 0x64009801d003d 0x2426449eb8df2 0x27de25086208013) (w 0x27fe1ef849f0995 0x28be10882190b29 0x2ac251dc5ad146d 0x33c3764a47888a))))) (q (q (q (q (w 0x1bb420688a094b3 0x2a2e0c5853b120e 0x13941c5853f108d 0x2402549c00109ce) (w 0x29f254bc5e7065e 0x3ec56e4a7d8622 0x2b7e35283269547 0x10a257ac2530c45)) (q (w 0x12e257bc5bd0ba2 0x243257cc4bd070a 0x44d2490d8002 0x1dc60008770934b) (w 0x18f2444c0011111 0x4320463d8002 0x192e000864a8c83 0x1922321c0010c85))) (q (q (w 0x433b46498002 0x19e600086788cef 0x191a339c0010ce5 0x433746478002) (w 0x221e00088868cdf 0x26ea423c001108d 0x44c649bb8002 0x19c60008670931b)) (q (w 0x2a4f2c00113c9 0x44e3400b8002 0x14b6000852c938f 0x1d620efc00103bd) (w 0x456547598002 0x15b42b887f28003 0x2bee0c7890c9597 0x1afa57ec0f30861)))) (q (q (q (w 0x26da35fcaf10d06 0x145428449b78a26 0x1d7257fc4d70362 0x168a580c7cd0316) (w 0x7f42d14b038b0a 0x18f43274b05840a 0x6aa583c06f0c9f 0x1b72584c6730cd2)) (q (w 0x1f7c00e80130032 0x2c36325836a9617 0x2c3e2548495159d 0x10f2588c16505d1) (w 0x2c4e20185eb021a 0x9ba44ac3951129 0x8240a34b158316 0x5f40d74b178416))) (q (q (w 0x42c47641af8a1a 0x19d435d848491db 0x8240ff82e89633 0x21de22788769637) (w 0xc4407284550845 0x108c017835a963b 0x62c4534b1f8622 0x14cc1f1859e9643)) (q (w 0x176430d4b238a62 0x2bfa592c5310a6e 0x187c3fe4aff8bd2 0x2c9e298847508fe) (w 0x14c42ef851314e5 0x9343fc4a738a6a 0x176c30d4b298df2 0x1a42595c5310a6e))))))))) (q (q (q (q (q (q (q (q (w 0x10344ea82190c8e 0x13a42cb8593004e 0x241c44d81c50dda 0x14ec4a482b50566) (w 0x1a841934b2d8316 0x177430d4b2f8d56 0x252598c5310a6e 0x187c59284751642)) (q (w 0x14c41be837906e6 0x2ca60358b289667 0x13ba59ac2590bad 0x14d4298830f0bbe) (w 0x2c9c0ae84be966f 0x1f1414882c7159e 0xf045918b371616 0x13bc278859f1586))) (q (q (w 0x14d4298853303ce 0xdf41bc824d13d6 0x55c09049eb86e6 0x27ae28e89ea964f) (w 0x13bc27882831585 0x14c40f389eb0b3a 0x1474277459d8a6a 0x2cde067811e93d7)) (q (w 0xf04585847f096d 0x14cc28e859f1646 0x14c41be837906e6 0x17643e287fd05ca) (w 0x2a8a2cec59d0bbe 0x26fc1e54b238ace 0x2ce62b38adc937f 0x28743fe82cf1649)))) (q (q (q (w 0xb943f4859d0ff2 0x2c962a188468b3b 0x267a59dc0c5138d 0x1fe42928361063a) (w 0x1ac37c824d07ca 0x136c3b384fb00c6 0x2cca59ec44b0b3a 0x2cc43e2877f019e)) (q (w 0x1dfa599c531147e 0x7140c58b3f8506 0x16743b3822f167a 0x165418e8a2c967b) (w 0x1fe42928567133e 0x18c03586f9049a 0x62c3a782fd038a 0x2cf458580490efe))) (q (q (w 0x1d9c26d84fb045e 0xdcc1bc837d1366 0xa2c38c4a2d8b3a 0x14ec5944a2d945a) (w 0x167411789d9038a 0x2ce43fc4b298ece 0x1d9c03586f9049a 0x45c2e44b39945a)) (q (w 0x187c59c87c508ea 0x2b3c59487fd1656 0x8bc0c581c50516 0x14c41be837906e6) (w 0xb8c1728a2d0ece 0x16761448b3f0b3a 0x175a516c3c90b29 0x14d429b83fb0bd6))))) (q (q (q (q (w 0x2cae0b784ce9653 0x29cc3bf889b0129 0x1d9c46187c50506 0x141c0d281b1063a) (w 0xdcc11785e90a12 0x296c3e9837d06f2 0x16743f885330a6a 0x2ce618e850c9187)) (q (w 0x2b7a59ec5e90a0d 0x22743fe4adf8c96 0x143a5a0c4750932 0x14d429985e7065e) (w 0x2cfa5a1c59d0fe2 0x2cb43fe4b459136 0xb8c141861b0efe 0x14dc2988527045e))) (q (q (w 0xa0418e88c4968f 0x2d262f4850f118b 0x17045a481a51689 0x1d9c3fc8095168e) (w 0x8bc28d85170a26 0x14d41be837906e6 0x14cc170859d0fe2 0x12444d877e85c3)) (q (w 0x7243b38513012a 0xb844d98b43034a 0xdf41bc8373045e 0x252170c59d0fe2) (w 0x7243b38513168a 0xde41b9822f034a 0x7262ce87f106fa 0x24243e2853d1681)))) (q (q (q (w 0x10d421780fd07de 0x1f4c04a84cf03aa 0xcbc289834b068e 0x149c1be837906e6) (w 0x93c0b7831d0f5e 0x7b40f3822f0ff2 0x72428782e10fbe 0x16743f885e90a6a)) (q (w 0x1fc428b87670a66 0xde41be8acf0b3a 0x230c28d88c306e6 0x726172859d0fe2) (w 0x149c23d847f137d 0x172402441e78f5e 0x18c43108b0b08ea 0xdf41bc83730a6e))) (q (q (w 0x29cc3e2424f8a62 0x7b415d8b3085c3 0x2b0c27741ed8ffa 0xa2c0e442bb89e2) (w 0xd1e1fb85b68393 0x1e521b9c475097d 0x35c17b41c98392 0xde60af812b01c2)) (q (w 0x292a1bec3fb148d 0x167624c85db07f6 0x13922e4c475081d 0x50a461c1f703f6) (w 0xd82484c0370076 0x9544444a4780fe 0x15cc3394ac384a6 0x291e2278a469663)))))) (q (q (q (q (q (w 0x1822036c64f00d9 0x29fa327c5f108f6 0xfbc403841101e6 0x2d0e33c86d894ff) (w 0x19aa2b5c56b108d 0x11e44864b458c92 0x2d2e0c18270968f 0x211a0dcc1b90a01)) (q (w 0x14f44234b4d8536 0xbf44914b4f8a7e 0x9bc45089070186 0x2cea5a8c18b0a76) (w 0x1d1437c4b3b819e 0x16943a2c3c107ce 0x1f7c0e485310a66 0xe40cf4b538ff2))) (q (q (w 0x16941f18b5296ab 0x1fe40e485310a66 0x11e425b4b538e32 0x2d5e3d785270d56) (w 0x14cc0e487450b45 0x1e5431987df0a62 0x177c59447458ff2 0x2d66129826a9653)) (q (w 0xc125adc5710c49 0x22ec1378b5d8196 0x2d8612e89ba96bf 0x1a446d81d502ba) (w 0x2d7c12982550c86 0x62c3d785270d2a 0xf3423c869296bf 0x2d7c35b8b570d56)))) (q (q (q (w 0x276443085450a8e 0x1ebc293818b0e9e 0x1fc459f85ef16b6 0x148c28b87e90ece) (w 0x1f7c3fe87450a3a 0x1e545a986330c5e 0x24ea1e6c7f90e32 0x2572349c1a90642)) (q (w 0x28ec2174745819e 0x179c4db47f98746 0x18c41678b32936f 0x1d9c2938b2c9667) (w 0x1ff459f8b2d879a 0x1c643ef87951666 0xa41824b3f8ece 0x62c45086ed0f62))) (q (q (w 0x1a6434282b71516 0x201414d86770c8e 0x14ec304891f0a4e 0x1e5459987fd0bde) (w 0x8d411887190fbe 0x2cfe1e68767167e 0x149c23d82d9108d 0x15bc2f7860d0f5e)) (q (w 0x11825a9c3cd0ada 0x181c42383f10296 0x29cc3e28b530536 0x149c2cb85430a82) (w 0x15b42b788050f5e 0x2d5e1e685ef0c4a 0x7dc0e2806b03cd 0x1ebc293847b108e))))) (q (q (q (q (w 0xa6c17081e7870a 0x2d5c2c486090c16 0x2014312856f0ada 0x1e5459987fd0bde) (w 0x1c643b383cd0fbe 0x2d5e3f88b3f0fd2 0x20dc5afc11b0389 0x13c43e982fd0306)) (q (w 0x14cc2898a5b09de 0x2d5a299c5350a62 0x2ccc3fe85ef11fa 0x1d9c1e687df0f2a) (w 0x120c5a645358e32 0x162c304860b08f6 0x149c40286250ada 0x2cd241bc5ef0f5e))) (q (q (w 0x20dc3fe4b358bce 0x1c643ef87951666 0x20de1e682350462 0x23f43f487f105c2) (w 0x1e5459987fd0bde 0x14d459f87190fbe 0x2012170c3cd0ece 0x1ff42f7862516a6)) (q (w 0x19ca29ac7191666 0x150c29a829b131a 0x15bc40287af0a4e 0x2ccc3fe85ef0c4a) (w 0x79a29ac3cd0e32 0x182430585970536 0x14d20f3c3cd0e32 0x15bc2b681e70a82)))) (q (q (q (w 0x1ff42f788050c4a 0x79e38c83cd1666 0xf2a29ac98d0d55 0x79c3ca454380d6) (w 0x29cc3f441e78fbe 0x2cfe1e6853b14e7 0x191c3428b2d056d 0x11442114b2d8a4e)) (q (w 0x13a43bf82fd01da 0x1d9c5968187056a 0x182c5a0829b14e6 0x18943f8856f167e) (w 0x1ff42f7880511fa 0x1d9c1e687951666 0x1fc2596c7c50e32 0x79c5964b3f967e))) (q (q (w 0x79e17087670fbe 0x1ff42f7858b0c49 0xf343ef87951666 0xb863b381e70e32) (w 0x99e376826716a1 0x1fa40bc8a151651 0x2b5c3e9844504ce 0x19cc304845d056e)) (q (w 0x182c14d86470d0a 0x1e5459987fd0bde 0x149c38c8767079a 0xadc4508a7282f3) (w 0x1a140bc86a70712 0xa6c3f886770c8e 0x1ebc293880511fa 0x182451b82350462))))))) (q (q (q (q (q (q (w 0x2ccc3fe85ef0c16 0x1c643b383cd0f2a 0x79c41b87c505c2 0x1dfa0bcc7df0ece) (w 0x188442385dd15ea 0x162425b847508ee 0x14c429385370ade 0x14f429f87190f5e)) (q (w 0x13845af41e7879a 0x12d42d6840f0822 0x79a133c5950c4a 0xb3c1e682670ada) (w 0x22320f3c7950e32 0x17d42078411019a 0xf0c2c486250b5a 0x1ebc29384b7078e))) (q (q (w 0x11d415bc719079a 0xb863f485d90c42 0x14c429b82cf03ce 0xf0c29a41e78f2a) (w 0x261c3d78527097a 0x1f4e1e6853d0e32 0x11d43efc2cf0c41 0x176429885370972)) (q (w 0x1ff40f387d30fd2 0x77c4d241e78f2a 0x149c133856f0b12 0x79c0fd83cd0f5e) (w 0x33c59041df8e32 0xb840ef87d284cf 0x14c429b81e70562 0x5640bc41df8ffa)))) (q (q (q (w 0x163c0bc84bd0e32 0xf343b3817903be 0x1e54167880283bf 0x1ff40f3c5310a6e) (w 0x163e25382f285c3 0x77e0ef82e10f89 0x17741278115100d 0x29643bf81ed0092)) (q (w 0x1ff43ca82cf09b6 0x1fa42ec853283db 0x14d2127c7fd03da 0x149c12782e1930e) (w 0x15b448987f10f5e 0x1c642cb83c70b26 0x17dc423424f879a 0xf0c2c686250bea))) (q (q (w 0x14ce3d78527078e 0x1fa416785d90c41 0x12f425b81ed08ea 0x1c6429885370a66) (w 0x1e5411a82310ffa 0x1f120f6c3cd049e 0x77c3fe81ed03ce 0xada0efc76702f2)) (q (w 0x79e1e6853b08fe 0x17bc1e688fd167d 0x1be20f3c1e70f8a 0x1e543dc82e902ca) (w 0xb5c14d884703ee 0x1ebc2938805058a 0x12cc30086350392 0x120423c8a370b0e))))) (q (q (q (q (w 0x79c304860b0562 0x77c2f783cd0e32 0x9ba0bcc76702f2 0x3f432541c9854e) (w 0x1a432141df81ee 0x17cc159860a83cf 0x5e2127c84703db 0x211a0bcc7950512)) (q (w 0x2440a342b788fa 0x18c42508a62879b 0x14c607588e28a4f 0x5e63ca828b02f1) (w 0x1402299c3e90b49 0x159c47e85358b56 0x191c34282b88a6f 0x85c10e85008be7))) (q (q (w 0x1be612889548c6b 0x13c238cc3c106b5 0x34432147678bb2 0x19c07e811e8eff) (w 0x192c19084328f2b 0x254c20747af83be 0x117c2db47c585fe 0x1f4e1d4882e88bf)) (q (w 0xf8c22c47e9885e 0x121a22cc35f06ba 0x194403747f186d2 0x71410881ac80df) (w 0x127c42c46518382 0x1440e047fd891e 0x1284481834e906f 0x1892471c1690c62)))) (q (q (q (w 0x223a481c6210bda 0x181c1384953804e 0x238e16788e292ab 0xf3c1f280130121) (w 0x51c105855b0bf2 0xb3c2ec861d0996 0x5a431884a10a4e 0x145c22c49a582f2)) (q (w 0x213c10f828088b3 0x18c430e82e90b86 0x18aa10fc1790bb2 0x18b42a44a1585ae) (w 0x2c86143876c94e7 0x2cb651e8b298e0e 0x2cce28b83e306b1 0x16a259fc2830e09))) (q (q (w 0x6b25a0c54f0a3a 0x211a5a6c1bf09fa 0x19ca5a8c31f034e 0xa2c59f4ab5956a) (w 0x2d4e5968a3d167f 0x142a5abc64b0e95 0xea42c84b5f836a 0x20e453f4b638746)) (q (w 0x28f4383483980c6 0x6140f9827094ff 0x2d94150867296cb 0xea42fa836a96cf) (w 0x254a5b4c62b0c52 0x9c40e285b31186 0xb6c339818504de 0x254e4d58b6716d2)))))) (q (q (q (q (q (w 0x190c20884130712 0xfbc217804f0c96 0x14bc5b3c177100e 0x19425b5c80701fe) (w 0x1e5c3348b6d91fa 0x7cc1088aab0ce6 0x1e3c2d782530562 0x9c40e281c10f1a)) (q (w 0x624181802704de 0x1044209847516d6 0x201c1f7842f009e 0x15bc3cb4b6b8a5e) (w 0xb6c449862b1556 0x6143c78673041e 0x5e425087290316 0x1cbc0fd82b896df))) (q (q (w 0xb6c4324b7189d2 0x1a1c15c867304d6 0x18b42a785a496e7 0x8d4375879707d2) (w 0x15945a6822f0466 0x2aac3cb4b4d83a2 0xe1413585910562 0x189424385af071a)) (q (w 0x1e3c5b98b4d12ca 0x10344d58b6f16e2 0x201c1f7842f009e 0x1284343852f0c02) (w 0x8d45398796890f 0x26ac5b78b73038a 0x217c25084871072 0x1b0c321852f0c02)))) (q (q (q (w 0x32432086670002 0x201c1f7842f009e 0x1e340bb8b6b01a2 0x121e51e8a7f165a) (w 0x254a343c28b0e09 0x13c0bb864b0c86 0xe2438b8807085e 0x20e61f784110826)) (q (w 0x1b5610f85d90da9 0x19bc38d866716d9 0xac40f982111556 0x70438985af04a6) (w 0x9c1378271038a 0x3fc41c81890606 0x1c5c403842f009e 0xfbc20884750826))) (q (q (w 0x194403184589073 0x62c4ec834f0e2a 0x87a22cc40909b6 0x18742e785ed0d9a) (w 0x87e38086310bb2 0x62c27482fd08b1 0x30c318821f0e26 0x199c25082cf02d2)) (q (w 0x5dc06480d10c82 0x10b441c85270a72 0x13c18e80f3147a 0x87e40383ef085e) (w 0x3fe40380ff16cd 0x87a22cc56f0c55 0x87e5a984870516 0xc0c137825516cd))))) (q (q (q (q (w 0x20e61f784130316 0x121c10f828b0e21 0x20bc3fd421f947a 0x20bc15c44878a56) (w 0x19a4342865109fa 0x8445b286730c8e 0x9c40e081c504a6 0x13c0c4802704de)) (q (w 0xfbc2098807085e 0x3fe24380ff0ca3 0xea4355847b08c1 0x201441789d1029e) (w 0x121c3cc814f8bde 0x13c06880c90c86 0xa2c38e495382ee 0x3243218953029e))) (q (q (w 0x13c0bb80ff01a2 0x121c40383ef085e 0x3fe51e821f16a6 0x2da41d1814d0979) (w 0x17dc14d8628829f 0x9541368697043f 0x104c0c4818516ce 0x104423f883908fa)) (q (w 0x2d9a243c52f07de 0x121c13782550ca2 0x53c3a544878a5e 0x2da20a7c52f08fa) (w 0x12e425b814d0706 0x121c000814f081e 0x10bc027852f02ee 0x28f45a9880707de)))) (q (q (q (w 0x8c433940ff81fe 0x11ec355414f846a 0x147427944878906 0x12843c646518a9e) (w 0x20e61598b588d2f 0x223a3f8c3650fe1 0x254e20884130712 0x1c4a4e8c5af0c11)) (q (w 0x253251ec78f0516 0x153c42082b11696 0x1966250865894e7 0x4042198047106d) (w 0x18b4317878c8203 0x29fe01a8ab68867 0x1412555c0630385 0x18b43c04ab7834e))) (q (q (w 0x172c2774b2d8eee 0x2d3628884ee9697 0x2d325a9c55d033d 0x5e40f74b4d89ae) (w 0x21c60bc887083df 0x224a112c1790449 0x5e4445489382f2 0xaf60bc82bc9117)) (q (w 0x4a15fc179057d 0x5e4427401382f2 0x660bc8018909f 0x26a200ec1790039) (w 0x5e44f949a982f2 0x25d60bc897493e7 0x2b42391c1790e45 0x5e44e54ad182f2)))))))) (q (q (q (q (q (q (q (w 0x20ee0bc883a9397 0x1b7a0bcc179035d 0x85c52241af8026 0x191c4c54b598432) (w 0x2d96167834e9317 0x18841ce8b170abd 0x6436b4b67828e 0xd6a5b4c013003a)) (q (w 0x146c1ac4b6b8102 0x6be00c81ae96db 0xbf43854b6f803a 0x4c00e86b08e17) (w 0x2dce0268ac496e3 0x9aa5bac089007d 0x33c3bb4b778b5e 0x20c3d64b798e22))) (q (q (w 0x134c27347ad88ae 0x1c6c067878096f7 0x1de4067871296fb 0x22c046855e96ff) (w 0x29025c0c1470c42 0x14ec2744b838a46 0x8f412181ee970b 0x2e26144876c970f)) (q (w 0x1c6625e80630e31 0x169a230c5f108c1 0x254a5c5c3e30a46 0x645b84b8d8056) (w 0x2e3e16e81ee96e3 0x2e3a5c8c0fb0e09 0x115c54f4b8f85be 0x31c066864a953f)))) (q (q (q (w 0x2e562b786269727 0x9aa3e2c4d30f89 0xf542654b9783f2 0x18b43cc44cb8c5a) (w 0x15bc2c94b998c66 0x201c07d88269737 0x17645a540ff81fe 0x201e512851f0a9e)) (q (w 0x2e7613681f70325 0xba2471c9a511c5 0xc341ad49a593e6 0x7ec4c54b9f87b2) (w 0x22fa5d1c21d1743 0x18b45124195832a 0x24562b38914917f 0x2e962a7851f09e1))) (q (q (w 0x13125d3c55d03dd 0xdb41b883930962 0x2e6a5d4c7a90c32 0x7c42c94bab84ba) (w 0x2c962a08b24975b 0x2ebe247849f0039 0x1db25d8c5ab1525 0xe944df4bb3859e)) (q (w 0x13ca4dfc5970b26 0x6ba5dac5510616 0x2dba0d7c48f175e 0x257224ec48d093a) (w 0x171427a4bb78056 0xeec1ad4bb98b72 0x120c23d88468777 0x137e26f84129777))))) (q (q (q (q (w 0x29025dec3db0b51 0xc7c5864a419572 0x242c3d24ab98642 0x254c0158412977f) (w 0x2e341384bc184de 0x2d2c30c495d92ba 0x2d2e2ec855b0616 0xa6c5c6c1f70be5)) (q (w 0x5ec5d2874c9787 0x2f1623e8410974b 0x2f1e30f85391141 0x22a25e4c9170abd) (w 0x57457048a982ba 0x2f2e158827095c3 0x1ab613886ad0dd9 0x67a5e6c2551175))) (q (q (w 0x15e42d342018402 0x2f461678924979f 0x18a42b7856d1761 0x13d25d8c9ab0c56) (w 0x2d4e2ec84ef16a6 0x2f4e189819d09e9 0xc2c41d83d10b51 0x13c427785f913e6)) (q (w 0x176449486ff0b96 0x2d0241dc51d0a9e 0x9544a9492987c6 0x1bfc4f9495383b2) (w 0x224618588908dff 0x7ba5e7c3d1179d 0x268430f8bd58aae 0x2f5e30e85cb0bf6)))) (q (q (q (w 0x7ba195c5790655 0x2f662e585fb1342 0x18625d3c5fb174d 0xaea5edc55b0952) (w 0x48215dc6190b96 0x2d140d64bdd80ce 0x2f861c987a897bf 0x224c30e8ba70c3d)) (q (w 0x2f865f08618974f 0x15aa5d3c4a1174d 0x2341cf456b8ad2 0x156c18584a907ba) (w 0x2f960c2826a97c7 0xabc05f8471080d 0x2af205fc25f1132 0x112c54b42af81c6))) (q (q (w 0x112622488ec880f 0x2ed2238c4450b39 0xe24338459d8a3a 0x13b62f084ec8ce3) (w 0x196239cc62d0e71 0x6045d246598c5a 0x23b62f08bd29133 0x2682494c62d1251)) (q (w 0x145c19549a18bd2 0x2a5e2ec8bda8657 0x2b5a296c1f50a59 0xbb44474abd87ea) (w 0x1b60bb806c911f 0x2e9a56fc2ef15bd 0x178c0774ba58bb2 0x2236176888c81df)))))) (q (q (q (q (q (w 0x2c92597c2ef165d 0x14a45a74b258a52 0x2ae61778ab8969f 0x1cc22b5c52b0ad5) (w 0xbbc5a847319252 0x2a4e06a8a929253 0x22620e5c4ed0395 0x17ec5ea44ed8bb2)) (q (w 0x224c44cc61d0c3e 0xf442be85a69127 0x2b06560859e96a3 0x2e9e2fc848d1751) (w 0x2b7a5dac07306c1 0x164a5e9c56d0ace 0xf3c0094bd583f6 0x6241374bdb87b2))) (q (q (w 0x259e168896697cf 0xbda03bc0770255 0x28541404be98666 0x142c28685d30aca) (w 0x10bc218831d01e6 0x16f430e4a158bd2 0x270425e4beb8b96 0x2fbe129852c97db)) (q (w 0x9ba356c18b0d59 0x11742174bf184aa 0x2fce35186a715b2 0x6b25fac0fd0861) (w 0x17e430c4bf7808a 0x2d4c01c8a2297f3 0x144c187887f08a2 0xffc4294bfb89ae)))) (q (q (q (w 0x129c5314bfd81ba 0x2d4c01c893894c7 0x129c289830f10fe 0xe42114bff89ae) (w 0xba411f884e9803 0xdfa427c2df047f 0x145c5eb832b0aaa 0x17e430f8beb0bd2)) (q (w 0x192c4b14bd78c3a 0x2b7c21782f107ea 0x300e29784bd0786 0xba2602c3f5085d) (w 0x301e16788930482 0x1faa604c1590c7d 0x12f2605c7810dda 0x9441404c0d83a6))) (q (q (w 0x30461d48ade981f 0x9b45c781b3181d 0x17a415882cd057e 0x15740d981ee981f) (w 0x1bb416b87130502 0x17b42fd85390c52 0x1c0c30e861f0b9e 0x240a609c5e90e02)) (q (w 0x300a60ac5390b12 0x842da82550202 0x144c4408b5304de 0x1bb438984d7061e) (w 0x304c317871b182a 0x176c25c84bd08ea 0x1c0c3838c0f0e1a 0x1c1438080ff09f6))))) (q (q (q (q (w 0x176c2538c129103 0x3fc3868701181e 0x3fc253870c96a7 0x1a1410e86469827) (w 0x87c15c88651206 0x9c413785390a7e 0x1a16300818b0dda 0x1c0c3428bff0e25)) (q (w 0x3fc38685db0e2e 0x1c1438080f3181e 0x18bc38d8c1302aa 0x1c14079888116a6) (w 0x141a440cc090e0e 0x135c56e85650a26 0xc74137818b0e26 0x17a44408435054e))) (q (q (w 0x220660487050e06 0x1e2245bc451116d 0x62c0e44b5381fe 0x2d4c3c68bfb0f1e) (w 0x1d543b680fb1102 0x141c1a088708393 0x14e440c85930aca 0x135c28984f109ea)) (q (w 0x62c0de87bf0bb2 0x1bbc13783e50306 0x3ec08f806b054e 0x1ef4318863f02aa) (w 0x3fc30087730eb6 0x144c43f48718bd2 0x62c3ec8b5389ae 0x3ec153826f0306)))) (q (q (q (w 0x724438875f0eee 0x2fec37a4c0f9102 0xa9c137818b116e 0x126407d811f00d6) (w 0x22dc3744bfb8c62 0x2fec07d811f00d6 0x8fa5fdc6310932 0x10c4167880905ae)) (q (w 0x3ec08e81570dce 0x12642ed8bfb0e42 0x21c460788d10c62 0x1c1c0e4c1c91102) (w 0x6cc2bf8b4890e3 0x156c5c781ef159e 0x17e437687130aba 0x187429c85cf0bf6))) (q (q (w 0x1c0c3828a3f17d6 0x126438085db0c62 0xb3c07f870d0e22 0x72644081c910e2) (w 0x15fe26b819911ad 0x159428684f91189 0x16b4404862505ae 0x142227cc5e9142a)) (q (w 0xbdc3d24871977e 0x7a4438488185f6 0x21c60d885e90302 0x2a8c2b28b390869) (w 0x23160e481b101f6 0x2346138818f0eb1 0x23160e4851b1189 0xa0250ac02709cd))))))) (q (q (q (q (q (q (w 0x2314383425f84be 0x6c428d84f8918b 0x2efe129826c9673 0x7260e482891189) (w 0x2a12462c0dd0dbd 0x27345a44a8588a2 0x1b342e585cf0bda 0x114421545cf8bda)) (q (w 0x1a72366c0c309b6 0x2fee24c8b498b9a 0x30c3668a850f1d 0x2502366c4990392) (w 0x5e2607c5cd08a2 0x2a8c21a8565063a 0x187416982c301f6 0x146424c85db181e))) (q (q (w 0x1e340e480c30d9a 0xb0e0c5879c82f3 0xbd2169c16714a9 0xc541bf8019003a) (w 0x6cc44943158632 0x1e240bc82968633 0x6c427c417981fe 0x11c59746cd8a32)) (q (w 0x2a8c0908af90752 0x3ec0ac8817157a 0xc623cec52f09f6 0x1e740bc431982fa) (w 0xccc2e887a482f3 0x114428d870910a6 0x18ec061851b10e2 0x1e2414b81c902f2)))) (q (q (q (w 0x5e60bc843301fe 0x2b741d4804715bd 0x3140658117086a 0x2b646028af08e13) (w 0x23223cec6a50d86 0x5e427d870901f6 0x173c30e41798392 0xc6616784a70632)) (q (w 0x300a3d2c3410a0d 0x31406580fd022a 0x15941a887a490e3 0x17b421488530c4a) (w 0x129c5f5861d0b9a 0x176c06185e9059e 0xd3a3d2c1c902f2 0xef4283832b0a26))) (q (q (w 0x11bc1ce8abb076e 0x238c5f58145028e 0xb3c25081690a4e 0x1c2443888c894ab) (w 0x10bc0808c1095e3 0x13942d585b10c4a 0x180429c88190316 0x11d446a481981fe)) (q (w 0x1f1c40c8ac91807 0x1ef4144875b15e2 0x3fc3d285e914aa 0x31406580c309f6) (w 0x8fa3d2c1790392 0x51c58b880d171e 0x237c3ec480d859e 0x2f4c187806700a2))))) (q (q (q (q (w 0x10c421a83ed0852 0xa243af80fb1546 0x1ef43f085db094e 0x31406580c301fe) (w 0x1e9431786310392 0x27b4310481982f2 0x214c57681cd06a2 0xc742b281550852)) (q (w 0x10d456e812107da 0x13ec43887090862 0xd4625385db0186 0x77c25c879d0979) (w 0x1c2446480fd022a 0x18042f483510f66 0x18bc06584fb01fe 0x2bc43e34351859e))) (q (q (w 0x13ec07f881906a2 0x5e43d2862f0392 0xd4607e8bdc82f3 0x2b741d483f51381) (w 0x1c2621a88a90862 0x1dda3cec1790ed9 0x203457547a582b2 0x18c40b485270c3a)) (q (w 0x1e94406c4a7059e 0x3fc3b98725108a 0x173e0d985ce8f4b 0x22c0e68b811396) (w 0x22e0b2814717fe 0x1ddc3d288a30dd2 0xb3c2538289101a 0x1dcc0e480c30f02)))) (q (q (q (w 0x5e407f88450e4a 0x30c40647a58f3a 0x1e9431783189033 0x5e43b988450f3a) (w 0x128c5b7417981fe 0xfd421843198922 0x30c40687068f3b 0x1c342ed87010392)) (q (w 0x5e4388817901fe 0x62c5a987128f4b 0xb3c045480d8306 0x1c040e480c3094e) (w 0x3fc0bc870d0bb6 0x2ce452686e10e0e 0x22e3d281790e36 0x12442518bcf159d))) (q (q (w 0xafc0df8bd7045e 0x145c2ed87010c5e 0x1c1c3828703101a 0x145c27c81a50366) (w 0x5e407f870d0d9a 0x5e6071808b8116 0x1b12030c3bf00c1 0x18428746cd8516)) (q (w 0x1cc18480190672 0x1b32030c5e9036a 0x288c24c8061163a 0x25041fe83ff0ba2) (w 0x25041f68afd08a6 0x186045845302f2 0x184039c28b0f19 0xac439740618116)))))) (q (q (q (q (q (w 0x152219cc2fd02f3 0xb0a2a4c62d0932 0x289430c87d90a72 0x211606188fa8f4b) (w 0x214e2ed86ad0e5e 0x9c2464c18b09c9 0x262246fc72f11e2 0xa2c04548f18cf2)) (q (w 0x23ee07f80610f12 0x262607184a7069d 0xc3c28e8aa714c9 0x271a4e5c5db0a9e) (w 0x10824f6c27104aa 0x29562ed849107fa 0x10ba553c18b13b1 0x21144504aeb8b62))) (q (q (w 0xfb42d88926908b 0x176c1678ae6924f 0x2bc62da842e95cf 0xc5257ec2111375) (w 0x201e51288070bf2 0x1f6a58bc5f913e9 0x5b42a44b39954e 0x214c2e687a497af)) (q (w 0xbf445047a58bb6 0x173429c842917ff 0xac430e861f181f 0x176c35680c30f4a) (w 0x224c16f8c068f4b 0x16cc4d68a209127 0x176c42988490b9a 0x18724d6c18b0932)))) (q (q (q (w 0x26b41588a3f181e 0x12642ed86ad0186 0x28862e68420935b 0x176c21480c314e5) (w 0x301e1de85a4947f 0x2d5627b8b550851 0x2bcc4a08155119d 0x2262467c49908a2)) (q (w 0x128c5854899857e 0x30464038c0f8922 0x6545c385a103dd 0x147c2a785cb0bf6) (w 0xff40928424832b 0x201a092c4510962 0x11544ce4195832a 0x6417a84208b43))) (q (q (w 0x39406c838f06fe 0x10ac2678ba70b9a 0x176c229816d1752 0x2c5c3d4438f8932) (w 0x30c0b48b64900f 0x1e024cec7eb0d5a 0x12643b4899d0396 0x114c0b68008933b)) (q (w 0x176c5a4861c962f 0x2c325a4c2cf0932 0xf3c2624b0d87ea 0x126458b838e96cb) (w 0x11441ec84c4974f 0x304e2c285a49753 0x6460bc37f05f1 0x2ff429885cd152e))))) (q (q (q (q (w 0xc5624c83151562 0x1e963af84a70f49 0x1dda54bc1cb0ea5 0xffc5154ab18396) (w 0x2bea60cc4250256 0x276431289ab157a 0x298c57385390bda 0xa3404587030ec6)) (q (w 0x1d543a9875715f2 0xa2c0ac870295f7 0x2bee0e5875515f6 0x12e44e38475178d) (w 0x5e25e3c0ff15f2 0x4040568bc7138e 0x1ab406189270862 0x3fc57c84b908ea))) (q (q (w 0x3062056c18b0bb6 0x224a0bcc455163a 0x1c02449c1550bb6 0x4544498bc78516) (w 0x1ab406189270862 0x2b4253818b0bb6 0x5e458e81029127 0x56438384a701c6)) (q (w 0x306639481550bb6 0x3cc08a81790e0d 0x1ab406189270862 0x1ca40aa818b0bb6) (w 0x2b60568893094e 0x1c22449c1cb0ed9 0x14bc382870981f6 0x295c2c3828b0506)))) (q (q (q (w 0x2cfa60dc4bd15f2 0x2bec0568c1b02b2 0x2b657d80ad1126 0x12f414587090e25) (w 0x1e9c3f3858715f2 0x1f9c0ac8a3c8fcf 0x2b6056878f0ec2 0x2ac405687a50fb1)) (q (w 0x11545da40ad815a 0x1f9e28b8bce8f4b 0x28fa51eca630ea9 0x289651285cd061e) (w 0xb24166851d0575 0xaee420854f0bb6 0x289415d82d10ed9 0x2b605684a71082))) (q (q (w 0x1e3a15dc2cf0ea9 0xac416182c9859e 0x28965fb81be8587 0x14e415d82c31765) (w 0xb0e2d0808a8577 0x1da45b888fd0ec6 0xac442982c8947f 0x2dbc16187b48593)) (q (w 0x17e43128a3f0592 0xaec30c85cd0bda 0xaee05682d10bb6 0x28f41648a630ed9) (w 0xdb43d486150b9a 0x2b415d82d10bb6 0x5ac11f42bb894e 0x228c0aa898882d7)))))))))) (q (q (q (w 0x1c842ed816b0dce 0x72c04542c38ed2 0xb5c3b182c30593 0x18742f6862911fa) (w 0x1d5425387690bb6 0x176c42286ac8587 0x1bd40b5808a8c2b 0x1fac47e88a30fca)) (q (w 0x1ea630e85ed0e7e 0x228c045816b0dd1 0x18543c087250f6a 0x173430f85390f52) (w 0x17b431482d70c4a 0x1f920b5c5db0c3a 0x1ed430a8c0b11fa 0x108406181290392))) (q (q (w 0x2c6c2af88950852 0x189416b816b02aa 0x173430f85390c52 0x72c2ed861d0bda) (w 0x129c05682bb0586 0x173430a88928253 0x176c30f861d0a72 0xb0c09484a70f1e)) (q (w 0xd6a094c0ad0576 0x115403f83ed109a 0xb445d9416b8b42 0xb0e022806c8577) (w 0x21622d0c5ed13c1 0x29541ad86c5065a 0x1fc1d7816b163a 0x185618780ff103e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(2,127008962699433),(4,9445746396616225054880),(5,25389877416323669033009156),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(36,8412530502476195242009),(38,56631425687559),(48,9335092949921024442455),(54,885524789128048197636),(55,15089616805076205092868),(57,15033639008),(59,65287897906426778783719557),(67,609134207218054320003948789910),(69,1139537711398584407),(74,1026940575633997924),(80,67076719501344),(83,7674638250120938897544),(86,77380587593328234008477783),(89,68727060865116),(95,5071206585475893846513996392792251),(106,7181475876),(119,66498779337645340180627590),(127,712789),(128,391858250309730311),(129,105563385159812),(131,9003042556542897651821),(146,4949465083714417979362274683658393),(148,633901773084929547081001738327),(152,1126021967399051411),(159,9076770979996205965465),(161,8117549265121833009292),(167,14610330271413866733609),(181,626462042853065778451702751319),(185,1071984270167023791),(186,1139529467276443669),(187,548888),(188,604181237950387025266483576980),(201,10773348923201055662084),(202,5192923332063693573856379245240482),(207,810742502202318980),(208,1026915284316102788),(209,1026919682362613892),(213,1324083581899038726),(214,1324114368627269638),(215,8302030241950336450612),(220,4058747620857078947877),(228,9335092931777203462164),(229,140754468642997),(230,72544293960510362747142292),(233,436896998047211552),(234,454889953395154949),(236,5704802357),(238,127008022667411),(239,15089828501747556081668),(243,119988322751631005075972102),(246,68726724976693),(247,102266259734690),(256,851279296895164548),(271,499771),(273,131957436039345),(274,633901471333153050184327233708),(287,42540427918928269018182463084981125265),(295,20771378196846996932004104412875571244),(299,1769946542883889170),(301,508963389318750249),(302,8187682863),(303,1107989974488498326),(307,3726656680787848798233),(326,1253416),(329,10268082216),(334,14227832899),(336,401455),(339,5838888982),(341,9076897086833086128283),(342,563017031214342189),(343,84122639843412),(347,17614238568165740802326436309092384812),(349,16980090932),(350,106115557081250),(351,1139516821281816738),(353,1438954134037080383492),(354,8188207151),(356,9445872503452903604311),(361,9335137992517187502225),(368,2150175604047250129907966034575385),(373,80273342496835),(377,125908847091925),(378,887298196832829572),(379,896305396087570564),(380,950348591616016516),(381,124804368744580),(386,1459212463857246212),(387,1459221259950268420),(394,633901773121827541580049457358),(396,9335047913926496256052),(397,1026937276964839556),(401,1468229559387799623),(402,1468220762757849094),(403,1468229558850871302),(405,1108018014988288207),(411,8302007728900203028615),(412,887313037219242025),(414,1035945575865442438),(419,549493036447842323),(423,633901773527669423098173849748),(424,391835709717291015),(425,81915763957768),(435,1513271053555212304),(437,15053020595190753755202),(439,923326993851793540),(441,121502545084448),(442,932334193106534532),(444,534850247008244319655849689222),(445,986377388634980484),(446,1139534415213011140),(447,119860593524899),(455,42540427909027167736238370999454146713),(467,53331615809551),(469,495443793135919174),(470,968383332164452484),(471,125908376821907),(477,7969930302377627345032),(486,544755279439118145865087320196),(491,77379554490087314904318097),(508,68726255132717),(515,127008694296791),(517,127008023158934),(529,990910679573102740),(533,633901773527669425848832401556),(537,141304224686176),(541,999917878962077846),(544,123709488226454),(548,122060220833945),(556,7583809583),(559,441403896880578610),(560,563000537063768090),(563,138555311235258),(568,1139534415213011077),(579,119688268305299409180672066),(590,9335065932723052249140),(613,76473450434700800018735264),(618,139104395829441),(620,15436906723),(622,563009333827764284),(623,3726688205987186515988),(630,1139536611148849264),(633,1062977070777794724),(636,127558852329559),(646,1071984270166769830),(659,139104060448961),(662,37480832969660160073408558),(663,107),(664,1031445275444158597),(665,77380144857966263972266129),(666,67627347927078),(667,7584145446),(673,831924723608170158328480210953),(676,9335137992516583030937),(677,13429788193594314162220),(678,13429788191944442740780),(687,1080994217999302828),(688,1135039063399170220),(689,1135037413527748780),(693,279808000370424893023302664236),(699,13503521126143398363182),(703,8560329707623531487365),(704,131957436235982),(705,131957436039342),(706,131407076245678),(711,139103590605013),(718,132506520756388),(720,9445872510600198709357),(740,121501739794500),(743,138004212867159),(761,4575269945379467411500),(767,138555311210682),(769,4612240016713468903485),(775,68726725247036),(776,563000534513369133),(778,5132016672760644650058849130258519),(783,1153060608667254972),(785,382838957232504857),(794,56631426015279),(798,1751936540138848260),(799,47830903496724),(800,1769950938648330244),(801,1787965337157812228),(802,50583239548948),(803,1751958533056086060),(804,1823994134176776196),(805,1842008532686258180),(806,7748447747163028619411),(807,68726725238869),(808,1139543212245418148),(809,108312969494662),(810,990910129817288885),(811,3252501),(812,139104395993241),(815,3350811),(817,3252517),(820,3252519),(822,3350823),(823,1769972931565568044),(824,418872699906048006),(825,1783483730447679532),(826,14352044320389790793794),(827,1819512527466643500),(828,1842030525603495980),(831,83015275585544),(832,14499618272979467206722),(833,14794766178158820032578),(834,42041784819391696456697147685259780116),(835,106114952101912),(838,3350845),(839,80273342496875),(841,463926292795170823),(842,3252549),(843,139103053545568),(844,3318085),(846,1031448024491663570),(848,3252551),(849,3318087),(851,14942340130748496445506),(852,604183656060397776692957151380),(853,14610298737421724516418),(854,77380587498685011130130452),(855,3318109),(856,756685010740740136),(860,1026900988382969956),(863,2515281262251981731508037960171586),(864,954843394345042004),(866,105562915258500),(867,1134987379439861884),(869,1080944183911415920),(870,84122438516868),(871,1643868844672458756),(873,963850593599782998),(874,348491185207636623302928506920387826942102),(875,1035908187637710950),(877,684627416702812184),(878,1008886589873487968),(879,810728206269186100),(881,1013430876867518624),(882,37783101318059662709923844),(886,486444288650321940),(892,1107989972004528167),(895,633901773564567400001813487778),(900,2271892348216976812057309395361817),(901,604183958513105492052281958460),(908,7969885260327395000329),(911,68726255427661),(913,1031448024155627655),(915,307042076661112988414421516332),(917,75318694191124),(919,454900949786730537),(920,626470506219336878835851903152),(922,55531042119757),(924,9335137996365679403184),(926,68726255394893),(928,1040449725516685462),(930,382843355748802585),(932,9076770979995400183955),(933,123314344747336099095494722),(935,463926291520200745),(940,2150098844208105591415719610859524),(947,9335115478367811158180),(952,2150098844208105591415721020260358),(959,119989023840511190087385094),(963,8892362091552226476165),(970,391835709247488007),(974,6107619350),(976,1044962122311188646),(978,8560248631284359962759),(982,1085491218543354009),(983,1012666085185398941849200246788),(984,55531578957860),(986,1080990366486618164),(988,508929300297359377),(994,463926292661289037),(1001,8389255239),(1007,9335178535360133824705),(1011,1153054011261837488),(1012,68725315878991),(1016,1567320846489067599),(1020,62128246104143),(1022,123709890871488),(1024,56630687973455),(1025,1139548160517644476),(1026,1024062),(1027,5192923329948036491539030673555568),(1028,679998),(1029,8523332619641111781512),(1030,69823325080296518278488088),(1031,1103494072113733764),(1032,68725986926624),(1033,8389361724),(1034,9002984002601855647877),(1035,5839044633),(1036,76473561115160292661411861),(1037,60480052568134),(1038,2271904730338006202848682145497134),(1039,119309897769044),(1040,9003074083391570215081),(1041,11342643224),(1042,10200875032),(1043,327704),(1044,1017919075747807272),(1045,9076843046387410722982),(1046,1040450275608510614),(1047,1024110),(1048,901203),(1049,9445872513898734166197),(1050,9003024536647971258573),(1051,319778115947659271),(1052,68723436593188),(1053,77380587593330981445533858),(1054,990910679573176468),(1055,454892702778163205),(1056,9445872508951536042172),(1057,633901773896568258178059108436),(1059,262470492037476332793191841836),(1060,454896551270432809),(1061,1153060609606779061),(1062,13355376722),(1063,42540427918928269018173448738900803729),(1064,7584145470),(1066,1044953874564694152),(1067,1153060609002676412),(1068,119860593524928),(1069,810736453881167924),(1070,9076770979995400429718),(1071,10805780576),(1072,463893304023654407),(1073,745534),(1074,507955),(1075,9335052421375286984858),(1076,46733808001044),(1077,9445872500154570506400),(1078,62129319837744),(1079,131407076188334),(1080,279805280065956307777127374869),(1081,5838979094),(1082,118761551667348),(1083,7932820611758193541265),(1084,574469467454236214166309511188),(1085,8389492796),(1086,15905824828),(1087,1044961022799683748),(1088,70126220694607953212260484),(1089,74357940935341591244529842),(1090,45633759518740),(1091,262473817100029646078455365636),(1092,2150190453584585897409895756611588),(1093,623995533130310267332200071364),(1094,32040223973969267557703684),(1095,3689691126247949647876),(1096,9335151507164830122189),(1098,1153060606586691772),(1099,4612194980717128228932),(1100,633901773675301922483341738146),(1101,454892702644117542),(1102,8389492828),(1103,76473634987712128990462130),(1104,486444289657053225),(1105,62128916791313),(1106,67626139820052),(1107,414377898519330836),(1108,436871705521209361),(1109,88520819679252),(1110,563017029805252677),(1111,563009333223923732),(1112,7382483003),(1113,563000536661000252),(1114,9261364506677514371220),(1115,9445746396616023343249),(1116,382843355278901268),(1117,382835108740366361),(1118,6510215193),(1119,9335178533710396661980),(1120,108307600261140),(1121,55531914371117),(1122,7859123705255805616180),(1123,47833453633555),(1124,486444291670319145),(1125,238713322789208069),(1126,1126004373065261210),(1127,633901773564549396599895433238),(1128,2150185501824502583400235148558340),(1129,1153060608667197628),(1130,6510313497),(1131,8560320698775009263749),(1132,563017031214735452),(1133,238708374114467845),(1134,8117436690524311527564),(1135,544758907138594382882588139556),(1136,68725651243059),(1137,1139534415682609300),(1138,9224480056518695886995),(1139,127006479278120),(1140,936832844864536709),(1141,1139531666433941652),(1142,1044961022799421573),(1143,67625669918740),(1144,277332120402588641210264829996),(1145,68010194893611054185111712),(1146,8560262142083107954821),(1147,9002984003701568995476),(1148,59380406312996),(1149,1139537711398125655),(1150,8188207207),(1151,569521335144996176270544142472),(1152,9076811514592278274246),(1153,9335151509363249086574),(1154,118761685827731),(1155,563009333827960868),(1156,8117549285463603429509),(1157,131957435981998),(1158,33551491928950896100589612),(1159,139102651064468),(1160,7584145475),(1161,62129655570480),(1162,67627549253702),(1163,9445872500154570481824),(1164,77380144799408473029337248),(1165,9445746394416664912032),(1166,9445746396066469306528),(1167,563017031214735420),(1168,1564797),(1169,972894630654935133),(1170,9445872513900345041084),(1171,73752592523232903128834084),(1172,17614360255194815450199064448174727207),(1173,1080990368634101844),(1174,9445818456959444811989),(1175,9076843046387410083975),(1176,8781690634858913120422),(1177,9445818464106740195504),(1178,60480052568102),(1179,8560329700476370092167),(1180,8117414159882596286597),(1181,56631627399206),(1182,9335151500565007941741),(1183,8855121781692070961176),(1184,9335065929974743187604),(1185,9003096603039176081613),(1186,9076870068535266418886),(1187,1080969473349263401),(1188,4612194980714644938793),(1189,9261364533069014925476),(1190,77380587570812985120686244),(1191,125355601207437),(1192,1747442840008957956),(1193,247613700556247612757293187076),(1194,4612176961917619044372),(1195,508960090381459488),(1196,90716488089668),(1197,1080994217999302821),(1198,2028451434957260099604201764700166),(1199,91820294275113),(1200,14026547232),(1201,123314603042287727034376258),(1202,901211),(1203,42041784868921391234249543559689699473),(1204,563012082607079492),(1205,508967237811044429),(1206,9261373529272213880982),(1207,138553766846531),(1208,563003285440167968),(1209,68727060865084),(1210,8043748802220791185540),(1211,1324083581899038729),(1212,25390246427772384673071110),(1213,50583642480660),(1214,68725651243067),(1215,47834258939923),(1216,75319768064036),(1217,46731391868947),(1218,53332421550148),(1219,53332421550112),(1221,3910984495093021786156),(1222,14647097636780345917465),(1223,508960089911697440),(1224,307041169708493863709275947074),(1225,62129320009766),(1226,132506252386497),(1227,1044953874094424145),(1228,7969930302377627287687),(1229,9003002018649834406069),(1230,5192923328738667936551984424091760),(1231,62129320009798),(1232,1085495069049110703),(1233,76473561092628545260077136),(1234,633898145016045481903791554720),(1235,936845490254913669),(1236,8043699247229109936261),(1237,59),(1238,633901773564549396592580796457),(1239,307042983687519092713074475052),(1240,1958013),(1241,981902380337037398),(1242,7674714826158011170952),(1243,130857387729111),(1244,67077591769147),(1245,33853833920188962826453008),(1246,118761685926023),(1247,2292179712301200800060995304554512),(1248,277330608654923736974124138512),(1249,127008492937429),(1250,56631627014151),(1251,3099395315889445421062),(1252,1108007568553975958),(1253,9335137994715808047252),(1254,1958010),(1255,1135025313731870844),(1256,68726725247027),(1257,6644490262),(1258,1459212464192790532),(1259,6510313489),(1260,59380540940324),(1261,8892375587506359509128),(1262,124801818337316),(1263,59380540940356),(1265,110016824881920224040419396),(1266,168797668150216573936684183442075429158916),(1267,141295566585923),(1268,8892371093803612373128),(1269,9003096605238199337156),(1270,207996898736437491427413622790),(1271,563009883315085344),(1272,68725986992160),(1273,1085473625552068770),(1274,1080983771162443888),(1275,9335178535360133865660),(1276,8560262142083711697029),(1277,68726725247067),(1278,1044953874766020741),(1279,9445818456959444689056),(1280,73752444949314404689027219),(1281,972890232742617221),(1282,508966138433806377),(1283,122060287959175),(1284,9002970478057132277924),(1285,1468220762757849127),(1286,33853944789819434383802372),(1287,7933050320628762165380),(1288,56631426162767),(1289,463924644199129120),(1290,454917440850173957),(1291,454914145603756037),(1292,68010194880076613185478804),(1293,9445746397715736682656),(1294,8389533799),(1295,563012083211083824),(1296,9261364524272049627332),(1297,9335065929974743072916),(1298,88859811093664354722414601),(1299,77380144830940816776732848),(1300,9076798002144061571225),(1301,7785255666367503343748),(1302,508967237542346769),(1303,62127776063527),(1304,9003002020299101733012),(1305,14160683030),(1306,9076770979996407218326),(1307,8188207183),(1308,20605305834443262574221866140749561922),(1309,7583981647),(1312,42540184500304883287636205883685912752),(1313,68725987041312),(1314,8389509182),(1315,8560257638483614703761),(1316,1777731),(1317,9003002018649834406021),(1318,7584096273),(1319,9445818456959444811991),(1320,120960776315013),(1321,7248584771),(1322,1139531116745236676),(1323,712771),(1324,3984951630216428855321),(1325,1071984270166999255),(1326,8523368657784919343254),(1327,55529833930793),(1328,70126147096801536703266948),(1330,1031443076219551892),(1331,9002880402216092729492),(1332,9335151498367663227013),(1333,9076770979996205965462),(1334,9445746397716005126337),(1335,9076798002144061571207),(1336,609134207107351335363994149014),(1337,633901773564567414845756317716),(1338,139102651064525),(1339,62128916733969),(1340,1139529467276443801),(1341,8892375597402702774408),(1342,7969952820925654245509),(1343,98967322140813),(1344,68727060881470),(1345,77380144848956864553558185),(1346,1031448024491663508),(1347,1031445275242569881),(1348,9003002018649833898131),(1349,4612194980716322660393),(1350,1139534415481462938),(1351,4990022473165680938140083596443780),(1352,7969930297429825101957),(1353,2292162378722577750530310229311524),(1354,77380144848956864620781744),(1355,9445872493554278236200),(1356,9335151498367663227076),(1357,1062977070777794597),(1358,8228220748206714683528),(1359,8301755493232384573575),(1360,1107983376009314367),(1361,7382687769),(1362,9076798003793396162710),(1363,486445391383273513),(1364,8892375602351109079176),(1365,75319768064038),(1366,968378385436033174),(1367,123160269398222),(1369,9335178535360133562461),(1370,32040297616812779986280454),(1371,495452588557590569),(1372,262474421489161483201370275844),(1373,981901280825409620),(1374,6107619353),(1375,47834460635158),(1376,5192893616968946864282996160725188),(1377,2150190453584401461496005454520324),(1378,10847149439983603220486),(1379,127008962560169),(1380,1139543212715376833),(1381,131956831281231),(1382,563003285440069692),(1383,981897982155882520),(1384,123709689569415),(1385,76473413523137769741950997),(1386,1080985420899663984),(1387,5839142937),(1388,1468229559052197894),(1389,9076770979996205891737),(1390,7382687766),(1391,3763487110841554223108),(1392,436871705521192977),(1393,5192923331761572848961157552636076),(1394,125908511531156),(1395,1153060609606721729),(1396,508967788103868508),(1397,6644490310),(1398,1031445275242807444),(1399,139105066983577),(1400,5839044659),(1401,9445818456959310536864),(1402,382838957635182617),(1403,1022438075987951764),(1404,6510190624),(1406,33853833920188962692194320),(1407,130857387729065),(1408,8412679160296561352741),(1409,596758434119235748101247860910),(1410,8892402627796626940069),(1411,19948751844240868136501252),(1412,32038674249289998237229062),(1413,1008926177124515936),(1414,2150150844642001512495151921020932),(1415,1139532215585275928),(1416,9445602264933595480209),(1417,122060287959187),(1418,454892702778335252),(1419,77379554481078466382405785),(1420,262472305979671137239970709570),(1422,120960574496901),(1423,8117540287063663362181),(1424,12886155316),(1425,62129319895065),(1426,309519165997544756919495245870),(1427,13745371881480),(1428,12885327896),(1429,77379554481080115716956305),(1430,9482765963555997745204),(1431,32040297760945562395926534),(1432,14610321264217631965228),(1433,8892371098751481725124),(1434,75566866777478066846974133),(1435,382835107062530056),(1436,69521499255630490960830505),(1437,2804215876716876439558),(1438,1071984270166999238),(1440,9445872508951535943856),(1441,1652879341253935148),(1442,1328598175166021636),(1443,2535576054278599099717986134999084),(1444,9445872502354197782721),(1445,9445872504003733717197),(1446,9003096605238333579460),(1447,279807395833728110513388732462),(1448,9445818460806728515759),(1449,127008962683044),(1450,332154806985943009991273135773549839351976),(1451,2150175606465360032561454028734468),(1452,8388993063),(1453,8188125263),(1454,97926090784100854744162325),(1455,9076843046387410583687),(1456,36876370046332150395273232),(1457,62129655373895),(1458,9445746397716005191887),(1459,5132068673496845767985538316632212),(1460,1035947774888738918),(1461,7969930297429825233041),(1462,8523368653935823323305),(1463,981897982156111924),(1464,981897982156013608),(1465,10847149439983603220503),(1466,7231862348606625349765),(1467,67623992074276),(1468,8264952076524132671509),(1469,56631627382820),(1470,8855247886883912065045),(1471,8412526029114077519893),(1472,42041906573286160531337529889851080849),(1473,9445818463006959730857),(1474,563012082606833700),(1475,1085469776657326242),(1476,12080980020),(1477,9445818464106471358633),(1478,4575269945379467411493),(1479,106115691282594),(1480,810731501649297431),(1481,15089819494548301324294),(1482,67077793103919),(1483,490925348289396781),(1484,141303419248764),(1485,62129655119919),(1486,722987208043732520057752944644),(1487,8302007723402040770693),(1488,4021867623168180912174),(1489,33551713361930227492012084),(1490,9445872502354197463202),(1491,5192923328738667936552535522287769),(1492,9445746397716005167309),(1493,67077793480751),(1494,508967238280519717),(1495,123709890871443),(1496,34156065568769945427755044),(1499,3136216737647807332357),(1500,1112516666678870180),(1501,2535563671855448907461402672087084),(1502,9445818463007429730480),(1503,32989308690452),(1504,2028451434957260068077355105665030),(1505,4575269946479180365861),(1506,436895898602676244),(1507,12953346072),(1508,5192923328738999991462708691435680),(1509,103907405889556),(1510,382835107800752147),(1512,9445872513900345041089),(1513,4169464099250867585028),(1514,508967235126427693),(1515,9335137992516583301273),(1516,626473529050466816413817733282),(1517,123709689569413),(1518,184665178586136583),(1519,30830043577577798159613956),(1520,633901773896676373164203933905),(1521,139103590523025),(1522,270245118056177705),(1523,238718270792957957),(1524,1040440926202380420),(1525,1153060608063275196),(1526,2271892348217087479010952770486288),(1527,307042983687456028572718080046),(1528,29139474219027),(1529,67294317474597231892442090324395311110),(1530,47834258939911),(1532,9445872510601273245915),(1533,1139548709803794645),(1534,139102718173331),(1535,887268506998317097),(1536,8117540287062857785477),(1537,14831853593),(1538,6107619398),(1539,77380144848951916751347888),(1540,53332152623124),(1542,53332153065504),(1543,9335061429123894853728),(1544,5192923329040936280440190381924448),(1545,633898146602645627224366383278),(1546,76473561092628545260068945),(1547,65894242622850078675615876),(1548,1139527816598790177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690520,get4 s2690520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x185415d8265052d 0x228c23a83c10dd6 0x1e5c60c84b9097a 0xa5e0568129059e) (w 0x30c22a81c90ec5 0x17b4576842111fa 0x12e423a861d0b9a 0x2a5c18785db04ca)) (q (w 0x115421041c98ed2 0x18742e68615861e 0x176c25c84750f53 0x12f457c8708908b) (w 0x211438d87f70f66 0x2b409482970392 0x1c262ed87a88393 0x1c5457680c30c7d))) (q (q (w 0x1c242ed861d0b9a 0x17b447e87090592 0x72425c84750c3a 0x72614b81290bb6) (w 0xa2c164c1590e35 0x176c510861c8e13 0x57411f86f68f53 0x18a438a874305ae)) (q (w 0x55430e85ed11fa 0x72c2ed808b094e 0xa5c05687090516 0x173c3c841c98392) (w 0x17b42fd88fd03de 0x176c30f861d0aba 0x7243cb84a70e52 0x4a609480ad052e)))) (q (q (q (w 0x1ac41ad832d16e1 0x2c7403f816b14aa 0xf041878455075e 0x5ae25c84bd08ea) (w 0x244a0e4c45514c9 0x1e3214bc8fd0b42 0x1f6a2d0c129059e 0x17b403085cf91fa)) (q (w 0x4a43f085db0c3a 0x129c0e585a1015a 0x7345778802815b 0xb3c25380e302c2) (w 0x253c45a88028253 0x3b41738147039a 0x2c8c3b1808b05cf 0x129c16781290e06))) (q (q (w 0x176c3aa862f0ed2 0x2ca22d0c4b3015a 0x207c21182fd0e5e 0x129c089878f01fe) (w 0x166c401470981c6 0x29e436285cd0f4a 0xac440f8b1d17fa 0xfd4217831d0e12)) (q (w 0x12f41e081d30d7e 0x279c07f8af90972 0x168430085870f26 0x12cc056862f094e) (w 0x1c263d889908b37 0x249c21880f302f1 0x166c0aa8b210316 0x1ca42ed84a701c6))))) (q (q (q (q (w 0x2b4317878f0b42 0x2af44c8459b8966 0x2be425c84bd03a6 0x166c38380ff03a7) (w 0x161c30089e70f26 0x56425980ad0c5e 0x2b4317859b0e0e 0x27b4397459b8966)) (q (w 0x18ea3d2c18b1092 0x166c25980ad0252 0x200e03481de8253 0x206a422c06911b5) (w 0x15a62b48853863e 0x2702449c0ed12cd 0x264425c84b702ba 0x176c44948b594ae))) (q (q (w 0x2b2c4294893894e 0x1bec449808b0fe6 0x1c6c606815502ba 0x1d3c1c589d890a7) (w 0x22c3c087f30316 0x5540ae86fb1126 0x4a438d85a115f2 0x2fbc44d48938b36)) (q (w 0x134c4ec84fd0b6e 0x22c3c087f30316 0x2594217821d0506 0x22d41fa85f510c6) (w 0x180438d88531126 0x14bc2d0812901fe 0x176c17344fd8b36 0x2812173c2cf094e)))) (q (q (q (w 0x22c38a8567127a 0x176c25382cf05ce 0x228406589d490a7 0x3054502877b0d0a) (w 0x3fc04584a7059e 0x1a44173852f0bb6 0x18044c88675096e 0x214c2978a5701fe)) (q (w 0x16842cd812909fa 0x1aea449c4b3015a 0x8c411a85f70c8e 0x12dc2ca86250912) (w 0x180444983c30ada 0x13f429785a101fe 0xb3c43886849127 0x176c04587b5094e))) (q (q (w 0xfd421889650a5e 0x214c17385f511fa 0x16842cd812909fa 0x2f4a342c4b3015a) (w 0x10bc218804f01ee 0xe240c684e30b62 0x14f425b85910e12 0x1a144498365078e)) (q (w 0x180429784fd10a6 0x2b42d0812901fe 0x18ec2cd8a570966 0x13f62cd84b3015a) (w 0xb9c0458b230fc9 0x13f43f5878f0e26 0x12cc056859b0252 0x3b416886a88253)))))) (q (q (q (q (q (w 0x22a173c4a70bb6 0x17d447e87630506 0x12f437386bf02d6 0x180460688a30972) (w 0x1d943ab812901fe 0x12cc056862f0ed2 0x272a0b5caf90eaa 0x4a407f80e3103e)) (q (w 0x13f625980ad0c5e 0x13f43838abd0d7d 0x1e4c60684b9097a 0x18042c3862f13ce) (w 0x13f625980ad01fe 0x15de312821d0aed 0x10bc218804f165d 0x38c0b081788b37))) (q (q (w 0x5e407d871a82f3 0x5e607985db0e9a 0x168622a80e30845 0x26041ae4685861e) (w 0xc3c5a985130306 0x6b403481c28d53 0x1a14354871503be 0x2fcc193866b0d4a)) (q (w 0x13c0bc88fd0b1a 0x10bc218821d063a 0xfd42fa886312ca 0x14bc606863b0d7e) (w 0x12e425e84750782 0x13f407f860114ae 0x12cc056812902d6 0x129c342416b95f2)))) (q (q (q (w 0xb22094c12902f3 0xb2625980ad0c5e 0x159c428814d15b9 0x564141808b0e2a) (w 0xb260b581290592 0x4a416481590e0d 0x6d4286412982d6 0x135c2898b3c82d7)) (q (w 0x159c4b242c9863a 0x18ee16d862a89fb 0x1a1609481b70519 0x192a354c62f1505) (w 0x209a384c0cb018a 0x21c60948853836e 0x224e290830f06b9 0x2af440b831f0d7d))) (q (q (w 0x14bc25e84b915f2 0x21c407f860114ae 0x1fbc3d581d2916b 0x21c407f8601116a) (w 0x28520e9c6850116 0x21fa342c8db0322 0x9c27448b58a42 0xa140e94927804a)) (q (w 0x4a643881590252 0xebc1878be906bd 0x5ec2bf84550106 0x4c17c41d396a6) (w 0x17140e3828090e3 0x30c5e541c78ba6 0x172c2ed8af70c42 0x74c0cb808a927b))))) (q (q (q (q (w 0x26b43c7419796a6 0x15245eb885b0eaa 0x26b438241d38866 0x10cc0e987030e26) (w 0x216e31681ca83a7 0x233e07d8a33119d 0x10cc05641d383a6 0x4a40e940ad8252)) (q (w 0x2b020e9c0ad0c5a 0x253e2a7830f0a3a 0xf8c4a781cb03a5 0x10b4056862d08a2) (w 0x39c229842a815b 0xd601a819e81cf 0x2dc41c7830f14a9 0x18c40b68b17122e))) (q (q (w 0x1d7c3aa84510932 0x74e21680ad0252 0x74c3818b230ed1 0xa6c3d241d3815a) (w 0xa0c49487771162 0x24d44b2853f0a7a 0x1e342b38a05133e 0x1a4c3f087dd01fe)) (q (w 0x1f640e980ad0252 0x4a438881790252 0x2b409487e11646 0x1ad42a181c482f3) (w 0x1fe4393868103f2 0x25944898595070e 0x2c8c3f0438f8ace 0x2e9a3fcc1290a87)))) (q (q (q (w 0x1e5c38d894f8c62 0x2e9c3894967885a 0xa5a4c0c42d0f1e 0x1db24c4c4990bb6) (w 0x22da073c70701ce 0x2e9c49f89ad82de 0x260435680e71312 0x1264216842b0186)) (q (w 0x1db2073c96708a2 0xa1c458829b0f4a 0x267c49a89651252 0x281429f853d0d26) (w 0x1e4c383878f0ace 0x3fc4b380e70c62 0x39e056817903a6 0x39c591899d0f2d))) (q (q (w 0x1e5a29ec0ad02f2 0x259e31889299646 0x39c0bc80ad0a7a 0xd8c02c835881cf) (w 0x1e5c3188b488a7b 0x16cc0dc82969303 0xaec2b3827104da 0xc3c2ed87a90562)) (q (w 0x126454280c308a2 0x168438341b99302 0x126418781b90c62 0xa5c4b381b8852f) (w 0x2b40e9817901ce 0x1ab40e5877a81cf 0x1d8c318842b0186 0x2b43f284510932))))))) (q (q (q (q (q (q (w 0x1e4409480e70fb6 0x18c457340ad81ce 0x1264056869d0b9a 0x1e4409480e70fb6) (w 0xa243c640ad81ce 0x4a414a878c81cf 0x2c240c78a9282f3 0x21444d58321042e)) (q (w 0x159c4cf893512ca 0x5e438841b989a6 0x4920bcc0ad0252 0x152449687ad076e) (w 0x10cc24c85db085a 0x5e405688230252 0x6dc2b481b8824b 0x1e3c3cb87930373))) (q (q (w 0x6dc149842d129e 0x4940bc8177015a 0x1c5c0bb81b882f3 0x1c120dcc71b0e26) (w 0x5e438381b9051e 0x2b2092c0ad024a 0x233a0bcc12901ce 0x4940bc81290866)) (q (w 0x5e43fc812482f3 0x2459188068373 0x12642ed8169122e 0x4940dc863108a2) (w 0x4940bc892902f2 0xf441ed8012824b 0x3f4190843482f3 0x6e61fb897e81fb)))) (q (q (q (w 0x13b424c8195117d 0x214c05641958b0e 0x656316819483a7 0x9243548a951821) (w 0x1e3428f854f0866 0x1e5a149c1290a86 0xa4c0ca8b230512 0x496056812503a6)) (q (w 0x4943c882890159 0x49616e88cc815b 0x1e34056828300c1 0x23ec05640618252) (w 0x256c13b41298252 0x216c03041958c42 0x130c17341d38252 0x72e03081290396))) (q (q (w 0x18820d6c2190359 0x17541688195072e 0x176c4a08a230b9a 0x74c0e581290932) (w 0x65609480ed00c2 0x6560ca82850251 0xbe4568833306b1 0x286434e8a5501be)) (q (w 0x674030849908a2 0x13bc0cb855d0252 0x2d4c187851302f6 0x176c056819509ae) (w 0x2b6323867a80c3 0x1d0206fc8631761 0x111421c41298216 0x153c293419587f6))))) (q (q (q (q (w 0x72e2bc8944832f 0x10e20e9c63314d9 0x14ac41742938b7e 0xb464428410852f) (w 0x2c12173c0cf0239 0x7841b683db0b0a 0x130e5758a108857 0x82c1028137007d)) (q (w 0x157c19f834905ee 0x16e42ec843914de 0x2ec09c861d0c3e 0xf8c34e8be0807f) (w 0x176c1fe848d0bf2 0x13240b4878a826f 0x10f219fc0ff091a 0x1ca430e803f0b72))) (q (q (w 0x100454681690272 0x13242fc8371067e 0xfe24684c507c6 0x4e63c480610f15) (w 0xfc09b81690f11 0xfe24684c9098a 0x47406188e30f11 0x55c22587bb01f6)) (q (w 0x4de01f870d0dde 0xdac07a80f90c95 0xd261678788867f 0x3401780990145) (w 0x7840ff820b01e2 0x187c2ec855f069e 0x59c16983490c3a 0x4c41b88377026e)))) (q (q (q (w 0x28e2fc848d1096 0x28c2228ae70271 0x2572051c03f0bf2 0x175a098c5b504aa) (w 0xa0209bc17f0302 0x112c01f42d380be 0x1dd21a4c4ab0c62 0x1b021a7c77301fe)) (q (w 0x147e03084ed81fe 0x1d722a1c0ff0e65 0x1c3c14480cf0dda 0xd3c29c80ff0f9a) (w 0x18742ec828b1066 0x17e4573848d059e 0x152631883490a4e 0x5143ad80c30dd9))) (q (q (w 0x28c3df846f0512 0xd3c2ec828b0a92 0x5a4573861d0a72 0x20cc1a482cf0a4e) (w 0x28e31885f9091a 0x62c4ec85390a4d 0x22c1a783498f82 0x18421686311066)) (q (w 0x15260308772891b 0x114457982cd1791 0x12642ed861d0c32 0x1284246455f8c62) (w 0xa242af875b0f7e 0x12342ec8bd0891b 0xe3c3e3448d8c62 0x1804174822f0dfe)))))) (q (q (q (q (q (w 0x1d6c3e1879b09b6 0x189c16b82cf0512 0x1c340cb87c11256 0x12cc141808b17f6) (w 0x65e24685ed0c62 0xa243ad83490f7d 0x65c14185490116 0x184399419780c2)) (q (w 0xd240b481968693 0xd261948438832f 0x5a444a800906fd 0x11141be8499059e) (w 0x2631887370e66 0x26f44ba890505e9 0x11141be847114ea 0x20621c7c0a307f6))) (q (q (w 0x1f34356848d8bb6 0x12641c787750eba 0x12b4265438f8c62 0x51c0e6839d1576) (w 0x30c167852702d2 0x12843df86310d5a 0xe3c3dd875b0ee6 0x28c0cb82830012)) (q (w 0x25341668034871f 0xc2c2ad839f0c3e 0x2d9201ac63107b2 0xd455d82cd895a) (w 0x28c250844b0c62 0xe3c0cb82830f76 0x6545898a8e806b 0x11142388315095a)))) (q (q (q (w 0x2e920cac5eb07f6 0x55c37882cf109e 0xc562ec86310246 0x126418a81550245) (w 0x28c0ca870f091a 0x26b437843158c62 0x1c3c3ae831500d6 0x18c424c80a3032a)) (q (w 0x28c004838f006a 0x189a004c289032e 0xa0c3ba40358a6a 0x2d020cac0ff019e) (w 0xe0c1e54197849a 0x8bc23a8597082e 0x1adc16782e9047e 0x2e3c4d983a1131a))) (q (q (w 0x149c29c855d0ab6 0x12cc2ec81970faa 0x1cdc0b7879f0146 0x48c03586f107ca) (w 0xa243ae870f032a 0x65e318800901fe 0x1c3c0ca8475114d 0x1dd414481971602)) (q (w 0x1ab400480ff0506 0x1d7431881970f9a 0x1dd438781950512 0x65e00480ff0506) (w 0x1bc4079806b023d 0x1284167823f0daa 0x1f342ec855d171e 0x1dd43ae87370dda))))) (q (q (q (q (w 0x149c29c819702aa 0x3fc38781950506 0x2631880090512 0x656256844b0691) (w 0xbe20cbc4750c89 0x6545038b1313fa 0x17ac22583cf0652 0x12b450d423f895a)) (q (w 0x1ac59343158896 0x7c1f2886a8693 0xbe421f80f30692 0x6400e801312ea) (w 0x245c18a8b7106fe 0xa24051863102d2 0xe3e004844b0bd6 0x2da417a89751665))) (q (q (w 0x6400e801313ea 0x5a448b44458896 0x11c6004844b0c62 0x11c456784a10599) (w 0x18c4004844b071e 0x17ac56d40098146 0xe3e14580088147 0x11c62b382370b29)) (q (w 0xfa1ebc4ad07ad 0x16e4149403f8956 0x12362e1896c8527 0x132e18a88ab0881) (w 0x10ec21f846b095d 0x149e2b6862a88d7 0x1526087810d05e9 0x8e09080230239)))) (q (q (q (w 0x4740918043110d 0xad45f2455d942e 0xe140fb88468abf 0x262a2b4c597037e) (w 0xdaa2b4c569046a 0x11c281458588f2 0x18664e28121008a 0x100c130810d0181)) (q (w 0x195632a86c08c8b 0x1e2a354c47508fe 0x1b442a646b781fe 0xf1c4b546d58cf2) (w 0x3fc03087bc8e83 0x5f40c0850a8f53 0x1cdc2f3832f0f5b 0x1dd4030834e8ff3))) (q (q (w 0x2066247837e900f 0x7c419286a10ce5 0x208e4ec891316c6 0x61c4ec81f5037d) (w 0x6040be89309067 0xfec2ed81369097 0x206624f8818909f 0x5c008801b0d89)) (q (w 0x21ae085843a90b7 0x183a425c32f1095 0xbf4270842308ea 0xc2c2ad84f689c3) (w 0x22162ec818102f6 0x10423bfc0c90efd 0x2256064888787e6 0x21fa455c68d0571)))))))) (q (q (q (q (q (q (q (w 0x22fe0c0817b0a3a 0x2336380828b10b5 0x854056c0ad0471 0xacc2cb8591119f) (w 0x282439248e38a76 0xac4240884703da 0x5ec0bf860b0c12 0x270a47dc7470e5a)) (q (w 0x2d3a494c84b077a 0x21444d582170bea 0x134c29b84e30c4a 0xbcc21086b905fa) (w 0x1cb40ac84b908ea 0x23341d083fb088e 0x6c49486d70ace 0x1b4c2ed80170022))) (q (q (w 0x5c00d80110a3e 0x17e42f5884e9253 0x1b4c53a892906fe 0x5c00d80110a3e) (w 0x2c240fc8822909f 0x17dc31a826f162a 0x14431288510b5e 0x134c4cf8935019e)) (q (w 0x17642ee86b90dbe 0x10042fc85eb026e 0x4428f86d30e8e 0x159c46680170036) (w 0x2d3c0ac8a12826f 0x23343a3872d1046 0x214431a85f70bea 0x18942d584ff00a2)))) (q (q (q (w 0x2f12494c5370ace 0x1a8435286ab1726 0x22141bf83a1064a 0x13fc02889290e7e) (w 0x14dc2d585ad0bea 0x147c3a3872d0c4a 0x2334008801b002e 0x13fa09bc1370ace)) (q (w 0x1892442c5011416 0x62c45d89298b5e 0x212c2b280490dbe 0x1ae428d86b10da6) (w 0x1d0c28f87f90a26 0x5c008801b026e 0x4de4278733119a 0x144c5a985430ff1))) (q (q (w 0xa44392454382f6 0x1b042f18a66909f 0x5fc00d804901fe 0x24ae0bd80170022) (w 0x30c495828f0e41 0x24c634d8304925b 0x136c466892d0d89 0x1c9400b801b0022)) (q (w 0x1cdc0ef8430925b 0x108c18284470d36 0x11d424082fd0b62 0x1cb448384e909ca) (w 0x5c00d80110d82 0x111c5fa873683bf 0x183c27085ad0ce2 0x77c13484dd123e))))) (q (q (q (q (w 0x33c06580c50d82 0x4dc3a8853b125a 0x30c00b801b0022 0x11e44fd41df919a) (w 0xfb440087af06d6 0x15841c0839b15da 0x1cdc36b84f70a72 0x2b945a985df061e)) (q (w 0x33c06580c50d82 0x5c008801b03c6 0x1d1c396818102f6 0x13da1cdc0c30ea2) (w 0x1d440c0830f10fa 0x5fc2f082770562 0x1c2c45944dd82f6 0xac426e873308fe))) (q (q (w 0xe6c39285e104ee 0x30c46681df0e7e 0x6040bd817f0b0e 0x18220efc1370ea2) (w 0x105c2d682fd020e 0x6040bd847f0822 0x1b0407684dc820f 0x4dc3a885e1020e)) (q (w 0x77c00b801b0022 0x16bc302826c820f 0xf0c11888fa8737 0xab42b585910b26) (w 0x7b444e84790736 0x13dc29c85610702 0x22d418786d70d62 0x78c2c38b530bbe)))) (q (q (q (w 0x1d44396818102f6 0x41c36f81df026e 0x78e00b801b0022 0xac44683c3096d) (w 0x229c208841707e2 0x11fc45785410e8e 0x41c36f81e30e66 0x6c00881df0e7e)) (q (w 0x41e09b8751002e 0xa5435886ed109d 0x4400d870110b6 0x3b449541e3802e) (w 0x4402480ff0d82 0x1c9436280170036 0x78c26d86b10dda 0x1d440ef81070a76))) (q (q (w 0x5c00d8011026e 0x20fa083c7290512 0x108a09bc19111f2 0xa0c39441df8936) (w 0x136e14186c483c7 0x121432483f517e9 0x1abc06580cf018a 0xa04145811089bb)) (q (w 0x5f40bf89210bd2 0x147c3a8885b085a 0x1d0c00b801b0022 0x131e22884c68223) (w 0x147c3a88a1d0221 0x44600b801b0022 0x138624b848b06fd 0x1b5a2b5c48b0d39)))))) (q (q (q (q (q (w 0x1d442a18605943a 0x44c083873b0012 0x4400d8017178e 0xb6c02888228a87) (w 0x159c540899f126a 0x1b8c2c1884b0dae 0x14ec0f6874703d2 0x1ae40b488d908ea)) (q (w 0x17bc08886d30a86 0x1d440f186df0b0e 0x6c00b80110012 0x41c39d8bc70226) (w 0x25841ad400990b6 0x4461f28b6a820f 0xdec1ba844d095d 0x17ac21f41e38012))) (q (q (w 0x42c00482f905ee 0x17ac22141e383c6 0xbe417b810b03c6 0x33432441e38012) (w 0xe3c3634543818e 0x141c11385828d5f 0x19c0f3470b8a16 0x70412a8253029e)) (q (w 0x79e0c58b151136 0x11d42b4847b0ca9 0x14ec46c891f146e 0xb6c1c786c70bde) (w 0x1b7c0248b0b05b2 0x10b417a82eb0d1e 0x6941b7837b10b2 0x78c36d81b10d62)))) (q (q (q (w 0x17ac38585130d72 0xbec00482f706ea 0x130425745698b0e 0x111c4e1842306b6) (w 0x30c06780630d82 0x15a40c581e70382 0xbd41bd82eb0d1e 0x144c35c81e30db6)) (q (w 0xbdc1ba85eb0e16 0x6942c382fb0012 0x26d20f3c1b10d62 0x12ba260c35506ae) (w 0x130421c882f0d5e 0x1ac40c587b9003e 0xdbc1bd885905f2 0x88c2b281e30db6))) (q (q (w 0x79c28785830456 0x17ac38585130d72 0xbec00482f706ea 0xdec42c82890b0e) (w 0x79e004837506de 0x21640f382830dbd 0x241b7837b06ea 0xe3c41786c683cf)) (q (w 0xdbc1bd837510b2 0x79c36b85670012 0x13060f386048447 0x15a635586a11109) (w 0xdec1ba838f10b1 0x2792302c00906de 0x12e457c8a130046 0x13fc0288159023a))))) (q (q (q (q (w 0x14dc47e85ab0bea 0xbac347844301e6 0x159c2f582f905ee 0x79c36b81e30db6) (w 0xdd41118b0b0982 0x12bc004837b06de 0x241ba837b0446 0x79e363880503c7)) (q (w 0x78c31442238c0a 0x214459a86d68983 0xbe417d84c10bda 0x240f385dd03c6) (w 0xade0fb82b683cf 0x9b2260c15905cd 0x10442b788bb056e 0x202431588650bee))) (q (q (w 0xbac34780cf0c52 0x218c29381e70dbe 0xdbc1ba82231616 0x79e0f1800906f6) (w 0xbe417b810b010d 0x2b3c004837b06ea 0xdd41bd822303ce 0x79e2f5800906de)) (q (w 0x2014257837d0d8d 0x1b041bd837505ea 0x78e00481e303ce 0x1b040f184470871) (w 0xbe417b85eb03ce 0x1c6409041e38012 0x29920f3c43f01e6 0x248a111c6c1055e)))) (q (q (q (w 0x62c37689070186 0x1b0411186b90a76 0x26cc17c82f501fe 0xdec1b7837503c6) (w 0x126c34e42238012 0x26cc17c80ff0d82 0xdec1b7837503c6 0x11440ef42af8012)) (q (w 0x2a2c37686c10186 0xabc35c853b05ea 0x147c36342af8012 0xdd40f189b3055e) (w 0xabe004837b06de 0x147c36384550445 0x78c4d980ff0d82 0x241bd836f06ea))) (q (q (w 0xade29d86ec8447 0x108c2ef80c30d72 0x1b1c17c82f50842 0x26cc07f86c10a3e) (w 0xdec1b7837503c6 0x88c36d8c030012 0xdbc1ba82af1616 0x1b5a302c00906f6)) (q (w 0x190c289867304b6 0x32c06281011116 0x9bc2d585ad012a 0x274430489070c22) (w 0xbec2c384750832 0x1b0417a82eb0d1e 0x181411186db01fe 0x26cc28f86c703da))))))) (q (q (q (q (q (q (w 0xdec1b7837503c6 0x4044e344198012 0x13941c480c50b62 0x1ae45c282b7120e) (w 0x1b1c17c841915da 0x26cc07f86c10a3e 0xdec11186db03c6 0x1066004836f06ea)) (q (w 0x195604a8c0315d9 0xabc58582f90316 0x78c4d980ff0d82 0x241bd836f06ea) (w 0x1952357c2230db6 0xbe435784190a76 0x147c36382af1616 0x78c4d980ff0d82))) (q (q (w 0xdd41bd82230db6 0x29a20cc00906de 0x7840fe80a78132 0x29a0fecb5509ee) (w 0x7f42b081ff03c2 0x254445835506ae 0x106c57082b7003e 0x181420c80c3083a)) (q (w 0x1b1c36082230db6 0xabc585851f01fe 0xbd417d8587036e 0xdec0f189b305f2) (w 0x994004836f06ea 0x148428f888a814f 0x7fe17d85df03fb 0xfac0ae872b06b9)))) (q (q (q (w 0xfe44674223803e 0xd741e085910b2e 0x161c111809b0102 0x1ac417b82f50d1e) (w 0x1b1c29d81ed1616 0xdd40f189b30a3e 0x88e004837b06de 0x47430c80f7160d)) (q (w 0x56407bc4d30246 0x4dc58582eb0136 0x1ac4111851b0dae 0x147c363853b014e) (w 0xdbc1ba81e31366 0x3da09bc00906f6 0x1a144bc8b07018a 0x1b5c26989df0c32))) (q (q (w 0xbd41e083c71016 0x29dc00f808105ee 0x26cc28f86c70a76 0xdd41bd82eb03c6) (w 0x29c358800906de 0x63c5bb40f7897a 0x9aa111c2ad056a 0x139425a85b311c6)) (q (w 0xabe111853b120e 0x16b41cd81150861 0xd5629d891f0c1e 0xabc1aa8269026d) (w 0x1b1c53b801f01ee 0x115458586db0a3e 0x78c4d9868f08a2 0x241b7837506f6))))) (q (q (q (q (w 0x7a07bc409014e 0xdd45858a77026e 0x4de004837b06de 0x27c5b689130dad) (w 0x2417b82f50782 0x1b5c28d870a855f 0x161c15785910ace 0x44400f837505f6)) (q (w 0x18fc00482f505ee 0x14ec05386b1026e 0xdbc1ba81e31366 0x446061800906f6) (w 0x1b1c08885a1159d 0x108421185b90bb6 0x161c0ff86b901ee 0x78c4d982f905ea))) (q (q (w 0x241b7837506f6 0x2b3a088c0a70d62 0x9a409b8859052a 0x14ec24d89070c1e) (w 0x177c2ed86b90d8e 0x241b7837506f6 0x44423a80a70d62 0xd7c04083ea83ff)) (q (w 0x4dc35c429586b2 0xa5407186db0a42 0xdd417b82f50b0e 0x29c358800906de) (w 0xbd4213849b0186 0x240ff811105f2 0x3dc0fe80948223 0xbec2c381ff0222)))) (q (q (q (w 0xdec0f189b305ea 0x1ac4004836f06ea 0x13b44d94095814e 0xdbc1bd81e3012a) (w 0x1b7a04ac00906ea 0x25604a80a789b6 0x29ba07bc45303bd 0x178c51841118956)) (q (w 0x77e018835c826f 0x13bc1028393033e 0x15b441741fd9116 0x18cc1f48b2a83ff) (w 0xabe4708848852b 0x12fa1aac4d31425 0xcd40e543578902 0xf601e8c008397))) (q (q (w 0x4a19aca9d0875 0x4a1cdc4a50926 0xf601e84970916 0x1e821f4c5e31401) (w 0x3ec1a443eb89ae 0xfa61ff83e88833 0x2cca20dc4ab1549 0x124c212441d865e)) (q (w 0x122e2d58602884f 0x16dc0c683f71619 0x38c07b44b589ce 0x131e24d84c681ef) (w 0x136e0f981f104e1 0x4a301c5591779 0x2dba302c9750652 0xece23183b30722)))))) (q (q (q (q (q (w 0x2dba115c22b0131 0x15b45dd463f893e 0x42408286de8cab 0xf4c1dd88e88213) (w 0x13f434043bb80f6 0x217414046af8d3e 0x140427f81a5063a 0x263c50985688e33)) (q (w 0xf541ef8b6e8ad3 0x27fc0d784c887ab 0x12ac1ea472b9232 0x18fa1eac4c9099e) (w 0x246439583d50956 0x27f436f463f82d2 0x1c1420c86e88e57 0x28120b6c16d02de))) (q (q (w 0x28743c044198a76 0x201c3c187338ef6 0x20bc3c147af885a 0x159421688071003) (w 0x11d4579480b8b3e 0xf8c4058539113a 0x3fc3b9816d0f5e 0x10b440387830ea6)) (q (w 0x28743bd480b8512 0x18cc3d748238f06 0x121430447af9016 0xe3c3c14485964a) (w 0x112c31f47338e66 0x1ebc39986330eea 0x1cce1668b6e8c7f 0x14fc48981f113b1)))) (q (q (q (w 0x12ee0ad84ba83e3 0xc74197899f0ef5 0x202e35788848f5f 0xaf4165857b0449) (w 0xaf61ed8a26844b 0x97e2f582dd04bd 0x1bfe12082bf0dfd 0x175a060c2630181)) (q (w 0x2dc05c843d08da 0x72e2f381ca8173 0x8aa131c15d0245 0x12843bb422b877e) (w 0x212e2f58a28877f 0x212a427c3c1097d 0x101c5b7484b889e 0x56425f485b879e))) (q (q (w 0x1814232884a90bb 0x21ac1d983910e4a 0x21721d9c3b3089e 0xecc38284750782) (w 0x1ddc1e781ae8767 0x1c120d7c3910766 0x126c3bb43b382b2 0x1dd407f8773096e)) (q (w 0x6be23a83c1035e 0x1d4a232c5531699 0xdf43bb485d931a 0xe0c17f84b70ee6) (w 0xbf43c188070712 0x18bc15f883a86fb 0x1db431786fe90d7 0x6bc5fc46ff8e4a))))) (q (q (q (q (w 0xaf42d48b5116de 0x1bfc3b6862f10d6 0x1764392854f0a3a 0x15944db87b4857b) (w 0x176415d89a30dff 0x21f615e8781100e 0x1cca0d7c3c1035e 0x112c318803f1696)) (q (w 0x29343c04733900e 0x8d43a948af857a 0x14e43bd8593000a 0xaec3108569108e) (w 0x18ac2f685ab05b6 0x263c4c389ab0c4a 0x1bfc216877d0ede 0x176415e87810742))) (q (q (w 0x1dcc3b687330eee 0x1c140ac880705e6 0x181445786e9148e 0x1ddc0d7872516de) (w 0x22ce3b688070e66 0x156c44885cb0fbd 0x143a948b58bb2 0x211c44282350ef6)) (q (w 0x18944d582a10b56 0x1df4340869f085a 0x164c1e383c30ede 0x188429c86ff10fa) (w 0x176415e87810576 0x22cc2fc880708b6 0x1db43998777116a 0x1c12150c495000b)))) (q (q (q (w 0x22bc3748a4711aa 0x201c23a84a90c0a 0x140d782a10e4a 0x1db2002c005077e) (w 0xf1c40541af871e 0xa8631289a30b56 0x103c25b83830d5d 0x16ac2d68475110a)) (q (w 0x1dbc16786250542 0x1dec2ec842d0efa 0x6bc3bb80050a26 0x1bfc3b683a10f02) (w 0x1dca150c807057a 0xa8640382a10b1e 0x15a438c810b0765 0x16ac2fa82d70bd6))) (q (q (w 0x1dbc3b988fd0c56 0xefe403842d0efa 0xefc403831905e5 0x14289877b0542) (w 0x1bfc3c081af0eee 0x1892150c807057a 0xf0c35788850b56 0x113c38288bd078e)) (q (w 0x6bc3bb86ff0542 0x1dbc00285130ef6 0x1e04403842d0efa 0x89c2854005857a) (w 0x179c19784d70a26 0x28aa113c5810b06 0xa2c3b642a180f6 0x2b8a18cc3b3057b))))))))) (q (q (q (q (q (q (q (q (w 0xc6c4d4824505ca 0x58416783d306b6 0x141b98b66848b 0xcd21b9c5bf0b9a) (w 0xdcc070831b0212 0x181412286e90792 0x17342c3800516de 0xc641fd84010b7e)) (q (w 0x201c20182a1089e 0x1db40b082cf0e4a 0x384507835a8213 0x18840e683970726) (w 0xb3c0b081090952 0x17343b68587000a 0x100c150844f0b7e 0x12e2084c725100e))) (q (q (w 0xb944d341618632 0xf040b28b8101e2 0x187445184bd0dd2 0x424167816108ea) (w 0x1db42c380050632 0xfec20185bf0b9a 0xaec4924109900e 0x16fc08487770c62)) (q (w 0x2372084c76d0b9a 0x11d401b803b0576 0x1c140ac84b9020e 0x10fc04a810b00f2) (w 0x1ba42f589bd120a 0x1de440387af149a 0x1ddc3b68109000a 0xa2442e4107835e)))) (q (q (q (w 0x2172084c1590ede 0x73638281590ede 0x12f41e181090d55 0x1dbc0ac898f130e) (w 0x6bc3bb876d0efa 0x113c38284470ee6 0xe7a083c807020e 0x1312084c30d011e)) (q (w 0x2cb41f1844b093a 0x41c3c088070eee 0x24c0968150848b 0x6ac5b980030127) (w 0x2b243b640038a06 0xc0c384e50a72 0x1a0c355865d0cd2 0x26ac57c8573121a))) (q (q (w 0x116c231881b1426 0x1dbc259815b095e 0xc7408387810efa 0xcbc3bd84d30652) (w 0x201c37480050ef2 0x6ae0d787768007 0x2e3c11640038006 0x206c2818565034a)) (q (w 0x4cc2ab89f303de 0x100424a88670c3e 0x1c9415d84d50c0a 0xcbc3bd84d3063a) (w 0xcc404b80050ef2 0x18bc40383290006 0xe08387810eda 0xa2c099c1cd0d55))))) (q (q (q (q (w 0x295422d877305fe 0xd2c1a189df0c0a 0x169c29c85550a46 0x1dbc317824d0b4a) (w 0xc1f387250efa 0x41c3c085650ae2 0x1de419482451036 0xcbc3bd831d000a)) (q (w 0x73a0d7c76d100e 0x204125852312b2 0x9160d2893a839f 0xd8c17e84d3039e) (w 0x143bc85230102 0xf9c197877b063a 0x10dc08387810006 0x1db20d7c807035e))) (q (q (w 0xc0838781049a 0x1e04317876c839f 0x26ac486424b820e 0x18141be818708b6) (w 0x14e42aa89df09ca 0x1dbc40d85650b4a 0x1dec269831d0e4a 0x1de43008807065e)) (q (w 0x1e0400183e7000a 0x73c0d78753020e 0xd545f640038496 0x278c2094187930e) (w 0x1d45c9835d05fa 0x22a40c340418082 0x148c28b87530ef6 0xf0458f89fd0ee6)))) (q (q (q (w 0x12e425e8af908ea 0x43c38286df02b2 0x241423580f30216 0x201c3be876f0bd6) (w 0xc08387810ef2 0x61e00281ab0966 0x2c420d7c1590355 0xf1437481cf849a)) (q (w 0xa245c781cd0d56 0x11d415d8ac90aae 0x12e425e8af9130e 0x113c3b98705035e) (w 0x1df43b78187088e 0x1db431788070e4a 0x61e0d581070f02 0x104c06380931725))) (q (q (w 0x1f41ae82fd13c6 0x197c36481cd0a46 0x1d2c4e086750d56 0x12e425e8af9130e) (w 0x5643b986df1356 0x111c079810d021e 0x212c21c84430e0a 0x201c3be876f0bd6)) (q (w 0xc30080050ef2 0x61c1e883a10356 0x5c2049c1070f02 0x24241ae40c78512) (w 0xf320d7c6df00fa 0x168c2d385570c2e 0x3c322812f170e 0xc6c1ae806306a6)))))) (q (q (q (q (q (w 0x10406381af001e 0x26c36481cd0a46 0x1d2c4e086750d56 0x1dbc2238773130e) (w 0xc3bc87250efa 0xe841bb836d0966 0xef4083878107a2 0x11d457c84bd0226)) (q (w 0x201c0ac80050972 0x31e0d58601030e 0x1dcc0e689870d55 0x1b7c4fe8b1f0a46) (w 0x11d40638905137a 0x44c0ac84b915f2 0xe84001877d0ede 0x24c083878107a2))) (q (q (w 0x24e0d58187100e 0x24c382844f027d 0x24e0c388070bd6 0xbf4063ca3913bd) (w 0x10436f807d06ba 0x1dbc33a836b0d92 0xd9a020c4d30efa 0xa7c05782570d6a)) (q (w 0x16dc25b841102ba 0x17d423b8863130e 0x1aac02081cc815f 0x1df43b787c5015e) (w 0xfb41e883a10006 0x201c1fd87730806 0x1dec26986010356 0x41c3c085d10656)))) (q (q (q (w 0x1de404985c7030e 0x4ca020c705000a 0x1f141d0877d0ede 0x104291877907da) (w 0x6ac40383fb0ee6 0x1744195877b000a 0x171c0c381070f02 0xfb438280af0126)) (q (w 0xcac3bd877909a6 0x61c08387810ba2 0xfec3b980050b8e 0x1060d588070126) (w 0xd6c17e8985018d 0x1f14020844f0542 0xcac3b9877b09a6 0xfb42e8840307f6))) (q (q (w 0xe841e880930b8e 0x1e0400181ab030e 0x1dbc0028779020e 0xe30088070e4a) (w 0x18a2002c5110395 0x2e8c41740418aee 0x2014409829b0c12 0xcec52e40938bde)) (q (w 0x1d41968892815f 0x9343198532818f 0x111c1fd89bc820f 0x4fe07588c48267) (w 0x11d40b041878266 0x12b424b8b6e8357 0x6ae23181ab0eee 0x12ac256830916dd))))) (q (q (q (q (w 0x13a20d7c1ab0846 0x151c30581cb83ee 0x20440508479108e 0x8740ac82d90972) (w 0x6bc3bb8805105e 0xbf43c187790bde 0x109421185db0bbe 0xfec3be876f0356)) (q (w 0x15220d5c2bd0e0a 0x108c2dc843d0622 0x6ac1fd8725084a 0xc4458986de835f) (w 0x108a0e6c1ab0266 0x1c143bb81cd1806 0xdea0e6c49b057a 0x181418884730176))) (q (q (w 0xa4c21e8a6f07f6 0x109421185b90b76 0x6ac1fd8725039a 0x2ec25281ae8177) (w 0x160a05dc447030e 0x152420541878452 0xe8c26141ab8622 0x87c10e8b42835f)) (q (w 0x17bc4b288050082 0x92e0138304839b 0x3d607a80f90c85 0x95e3db80610f35) (w 0xa7e2f4833316bd 0x142218cc2830f31 0x17a405f827b030e 0xd0e13f864c866b)))) (q (q (q (w 0x6cc0b982290501 0x250c19a41738bd2 0xa041dc82a5003a 0x96426b85e90f42) (w 0x100c1ff85cd0bc2 0x72114c405017a 0x13c41cb85610656 0xb04139833589ea)) (q (w 0x178426b85e9017e 0x100c1ff85cd03ca 0x8a428440bf880a 0x135c2f480bf04f6) (w 0x242c4a1801c817f 0x17f43d085090772 0x135c12c80bf0bae 0x8a60f585e10bd2))) (q (q (w 0x8a41a182750669 0x175c15585fb0bfa 0x135c2f481e5017e 0x9da05fc5e104b2) (w 0x66c278820901b6 0x96426b81b303de 0x36e05f801b0bc2 0x9d42788553030d)) (q (w 0x2dc0b9828103de 0x2fc00d85e104b2 0x36c28487a10772 0x9da05bc5e909ae) (w 0x17840cd84f10412 0x22442fc801c83cb 0x1f2455f87d68413 0x82423380ef105e))))))) (q (q (q (q (q (q (w 0x3cc08680bd0bae 0x2dc0f281ef02e6 0x142418e83b90aca 0x6c05f80db0f42) (w 0x96426b85e9002a 0x135c14f40b78bc2 0xec14f82f4817b 0x135c0cd81e509ea)) (q (w 0x2fe05b85e104b2 0x2f436080ff0da5 0x2f626b88ed016e 0x36e00488bf0e99) (w 0x3be27a88d705e9 0x141c0da82f7033a 0x2dc2f084d70a12 0x7962f480bd01b6))) (q (q (w 0x674104c0950d95 0x242a077c5e101de 0x6d43d0805d02e6 0x2dc12c84d701de) (w 0x3be0f280bd01b6 0x13bc2a7882f0631 0x7942b280ef061e 0x2f62f084d7017a)) (q (w 0x3be2f4833b16bd 0x4c16085790ac1 0x194c18b827709e2 0x178426b82f50076) (w 0x1b74354889c8077 0x1b2c2a786c7088a 0x14e40f1836f06ea 0xec27a84ef033a)))) (q (q (q (w 0x6cc05f81ef1106 0x13ec28585070f5a 0x2dc2f082590bd2 0xcbc26b80bd01de) (w 0x243a6403b817a 0x2f6200889e816f 0x188201dc5130075 0x61c14040bf8946)) (q (w 0x3fc38741738a1e 0x3fc3ae41878e1a 0xe7a0f2c75b03c7 0x7ac2ff422994fe) (w 0x11ec23042739216 0xc3c232427587e2 0xf6c1b1427b8bbe 0xb0614d8ba08557))) (q (q (w 0x1de43c089690f05 0xc660b783d6862f 0x5ec2a7851d0ecd 0x26004874d0302) (w 0x5ee402821d105d 0x15fa0c0c499181d 0x3b409f43358a2a 0xcee2ec8890827f)) (q (w 0x18521a1c4971751 0x114441a434b8bbe 0xb3622582cc86cf 0x1072088c4010221) (w 0x176c05f43738896 0xdf6317883a817f 0x1b521d9c62f1131 0xf6442d43bf8a52))))) (q (q (q (q (w 0xb0629482c0879b 0x2f62200c52b11e1 0xdfc22244058b86 0x10760628bf0881f) (w 0x37a212c3850d7d 0x37441e40d581aa 0x294110809881bf 0x8a42ce40998156)) (q (w 0x123c0e940a58aa2 0x886189835c83a7 0x1212114c0130411 0x10de33a86bb0bde) (w 0x103a222c47f0c19 0xdcc00284070616 0x28a002c58709f6 0x1f6a051c2f705f2))) (q (q (w 0x1e221b9c7d90e9e 0xe94200440f8d6e 0x12dc486821d0b12 0x13d222dc805105e) (w 0x20aa230c5130626 0x11962f384d70a26 0x47a233c0dd1511 0x1f02239c069019a)) (q (w 0x12163e780ff00c2 0xe141b584790795 0x12661d2882e870b 0xdaa24ec10f1559) (w 0x1843ad44a98d1a 0x87428244c38ed6 0x126c52844e9842e 0x14a61fe856a8a1f)))) (q (q (q (w 0x2bb219ec5170679 0xc3c0fe45338926 0x7f62ef84d716a6 0x158608e88030245) (w 0x158a1abc96306ad 0x262a105c20b073a 0x20bc4d585470ae6 0xf5423a889d0c1a)) (q (w 0x18cc3be85ef02d2 0x1dec00187830896 0x26541a7439d8a2e 0x230c43d439d873a) (w 0x257c28443d58a8e 0x15a628984d716a6 0x15943da833302d5 0xcce001878282d7))) (q (q (w 0x122c2b5c67512a1 0x2364307818d0be2 0xf2a245c53b120e 0x1acc059847f02ae) (w 0x287c2cb83a50cea 0x193c38f876f0efa 0x262a1e5c3330a76 0x8c411a89731356)) (q (w 0xccc3be83cb0aef 0x263451b86aa8797 0x193c3b7877d0bde 0xccc29d871f0796) (w 0x6f400581228797 0x1a6c125400b831a 0xd444e389790ac2 0x158457584e28ac3)))))) (q (q (q (q (q (w 0x2d8c05d8775118e 0x1dcc29d876f06ca 0x2c2cb43658666 0x3014325836b0e7a) (w 0x14ec3b7877d118e 0xccc1a8818d0796 0x2c0dc8ade8017 0x6341e5836506a2)) (q (w 0x1ec40dc85608017 0x1dbc0058907170a 0x2ec3ba83330a76 0x564005c3cb0ee6) (w 0x70c33581ac86a3 0x10c402781190c92 0x122c58c845d180a 0x287c2cb873d074a))) (q (q (w 0x14ec3b7877d03aa 0x1dd419981b906a2 0xf2c3b9800b0176 0x1c14199877d0aee) (w 0x46623a889c8017 0xcca0d6c2bd0015 0x1dca0d6c1ad0832 0xd4623a847f0b42)) (q (w 0xde21b2c07d13f1 0x21fa1bcc33100fe 0xf2e2e88a610062 0x4b40a8804b15b1) (w 0xdac355865f0d42 0x6e440b80a1117a 0x17bc27d82d901f6 0x120423c877d0ede)))) (q (q (q (w 0x2014089808b0f06 0x12e4089808b0f06 0x2274160860c8097 0x56402541518bde) (w 0xb062b28aa28097 0x1dcc319816d15e5 0x1ddc3a9878101fe 0x1dcc24d8b890eda)) (q (w 0x29820b6c77701fe 0x222c1b68367007a 0x135c5a9830f0a26 0x1d4c00587790bbe) (w 0x2e228858709f6 0xa7c13988e50dbd 0x2bfc19a8ac70a52 0x146c2f485df09ae))) (q (q (w 0x146c0b58aa2807b 0x1ddc07f87730016 0x22c025816d0b0e 0x3ec4e9416b8226) (w 0x4fc21182fd062e 0x2c01e849b02d6 0x1dcc0b6858708a2 0x22c025877701fe)) (q (w 0xc400400b8226 0x1dd43bc89b70aca 0x11fc46a40038016 0xf34482872a807b) (w 0x11fc049404b8896 0x14340da804b0eee 0x1df428b882f0aca 0x1dcc19781ad0f02))))) (q (q (q (q (w 0xc19987750176 0xe0058b890ea6 0xe00182bd0e09 0x16da005c0e100ed) (w 0x12e26989350df2 0x2ae203bc4510a1d 0x3ec343413f8046 0xa8a0b5c76d0862)) (q (w 0x5340a488890c0e 0x284c21a893b096e 0xfdc25a8ab9035e 0x5ac2da85ad07ea) (w 0x2dec2a28547031a 0x1de4269869313be 0x1dbc3be82fd061e 0x1dec1a788070f06))) (q (q (w 0x1dea0a4c42d0006 0x211a0b5c00316b6 0x7042a381a71356 0x15ac013802b09ca) (w 0x3fc3b7877d096a 0x1a4c1fa85b10b6a 0x16b40b580030ef6 0x5ae21688070f06)) (q (w 0x5ac240873d096d 0x5ae21688070f06 0x120425b83870c11 0x30c604870482db) (w 0x1de42ef84290696 0x10b41a783ed02d6 0x5ae0b084750292 0x5ac1a88b910861)))) (q (q (q (w 0x201c3c1814902c2 0x6e409f4149885a 0x4fe0ac881701f6 0x1db40a482890ea5) (w 0xf9c04088928293 0x11fc3be809282c3 0x5243ba80bb0ee6 0x18bc4d240bb8666)) (q (w 0xe7428e87788293 0x70c0d2825e82d7 0x18fa0c6c22f13e6 0x1db405d87770006) (w 0x2ec3bb876d02d6 0x1db41c7882282d7 0x1ddc001816b0f02 0x144c0fe40038176))) (q (q (w 0x16540fa80ac8177 0x18d432340ad8b22 0x152c4d786c910c6 0x22b20b5c4d313b2) (w 0xe2c2b041ad8712 0x1efa0d7c4e709ca 0xd7a0fac06101fe 0x2bc10441fd8356)) (q (w 0x97e48a88fc815f 0xa139c7e90b35 0x3fc3e442a3858e 0x1ac4dd42bd8fae) (w 0xc5e0d689c6858f 0xcce07580dd0411 0x243219ac0eb1029 0xb8c112434b856a)))))))) (q (q (q (q (q (w 0x18407f87c6844b 0x2b4c47587c685c7 0x25f21a7c0c3019e 0xe2c50643518566) (w 0x181c5ff842286cf 0xcb41ac438788ea 0xf361418002873b 0xe8c023813f15bd)) (q (w 0x10d40dc84bd15f2 0xe8e52181210046 0x24343f584d307a9 0x20bc4d5847905e6) (w 0x29ac25c8af915aa 0x102c22383fb0fe6 0x3cc07d87d50bd6 0xfd63ff81590f66))) (q (q (w 0x235445e83a50709 0x190432586b5105e 0x48401180c500ce 0x1f1c1fa8349023a) (w 0x1fdc1448769007a 0x1f843ff81590f66 0x16b458a8bc08047 0x263435580a10b5e)) (q (w 0x3e44c38af91306 0x1da2050c159023a 0x1fdc05083858512 0xb8c3ea834f0f66) (w 0x136405c820887eb 0xbcc4758a4b095e 0x11d420589c914d6 0x26f408e84b901e6)))) (q (q (q (w 0x1f1c22383fb0bb6 0x1f542f5834f07ea 0x1f840ac802305c6 0x8c145871a8047) (w 0x9541a34023879a 0x1d3c18086428173 0x19cc48687eb01fa 0x1f4c2af869d0802)) (q (w 0x10d4153817b07da 0x2a8c4d581b90862 0xc24d80fb157a 0xe3c3ff87b30fee) (w 0xd6a07ec0ff0f8e 0x3f202fc05f00ae 0x9143f540fd8506 0x125c16b82f3155a))) (q (q (w 0xc7430287f3100a 0x434482882d0836 0x112c3ff80b704c2 0x143a122c3fb0bd6) (w 0x91410482e38896 0x112c1c783fb137a 0x7b4327834a848b 0x42429c882f10f6)) (q (w 0xf641c087b3093e 0x1fcc180c2830006 0xd1e3e3838f0ffe 0xd1c197851313f9) (w 0x1bea1a3c44b07b2 0x18c03c812102ae 0xf3c220835b01e6 0x112c05b89f50c0a))))) (q (q (q (q (w 0x22404c434b8626 0x55403186fb07ca 0x2df408e8b370692 0x106c07982830006) (w 0x44c1a3834b06ee 0x343e385eb0896 0x26401b8362868f 0x1bec1f2816f00f2)) (q (w 0x3422580f30692 0x27d201bc0b7047e 0x8fc01b841b0602 0x1ffc05b87f30a4a) (w 0x17ac22581b7071e 0xde12283470f8e 0x18c1418b7d0245 0x280c1ad86fb02ae))) (q (q (w 0x11044fa83d9061a 0x172205bc44b0226 0xbf40ca86e307da 0x1e4501835b13ea) (w 0xd2437d83e502de 0x101c19780b701e6 0x1f1c2f5844b006e 0x4341044037848a)) (q (w 0x2eec20840b7821e 0x2b2c2d985b10abe 0xc5be882f0a06 0xb6c5568283034a) (w 0x1fcc40282d705b2 0x100c482882d063a 0x1ffc3d987f704c2 0x2302180c44b071e)))) (q (q (q (w 0x2ab4141805f16fa 0xfb42f7862905ae 0xc0410489bd0baa 0x110420d89f507b2) (w 0x9143e38037016e 0x3f43ea844b0bd6 0xe14089838f0ffe 0x8e011828b0e36)) (q (w 0xde28b832f13f9 0x2464267849f0025 0x112c3198169123a 0x91c301405f87c6) (w 0x51c28b822481fb 0x1bb44ec80c30f82 0x8963ad87bf0316 0x33c3ae86ed0f99))) (q (w 0x5a4319822501fe 0x23c08480a50a72 0x441f18289093e 0x9941c7805f061a) (w 0x11f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1474612),(2,1085494519159070935),(4,16980418723),(5,7969714099905612619909),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,16107708528),(26,60480052248614),(27,8892371093803612373125),(29,15504023733),(30,68725986992153),(31,9445872500154771898583),(32,1648384541343924302),(36,8412530502476195242009),(37,609123928839411511883624915026),(38,56631425687559),(47,1085491219684401285),(48,16980287575),(54,885524789128048197636),(55,15089616805076205092868),(57,15033639008),(59,15101239429),(67,609134207218054320003948789910),(69,1139537711398584407),(71,596755108835249446680713928729),(73,68726591029300),(74,80273342496881),(76,62871743399174749788635270),(80,262472607915870032281940992020),(81,65289927088808932613865604),(82,596756318056230483889422237864),(83,80273342496820),(86,279807698249605407915045617680),(87,594281042293027106007618306180),(89,68727060865116),(91,131955824976004),(92,549493036447866899),(93,623994323872435739779399057576),(94,76473634987712128990503090),(95,9335178530960543686844),(96,7748474768760792842387),(99,8449568166842706763911),(106,508962287659761700),(109,15369674915),(111,990910679573176467),(115,15033770080),(119,1044962122311327879),(122,1787965337627713540),(123,123709353918617),(126,9445818460806594437293),(127,712789),(128,391858250309730311),(129,105563385159812),(131,8892402629996791210129),(136,9076811514592278274183),(140,14832083052),(146,1126006022332702874),(148,127008023134361),(152,247613699965983328697571246086),(153,14430150791),(155,8117553797861740028052),(156,139102583783508),(159,32040334685965505014628377),(161,8117549265121833009292),(164,626470504780333200254396809376),(167,14610330271413866733609),(168,563000535184474158),(176,8892362084953949020305),(181,168798665334916930863479291514783621546020),(182,68727664812109),(185,4990067043540972845739513788809366),(186,1139529467276443669),(187,548888),(188,132505782591621),(189,1024047),(192,1139532216055480416),(195,117661972496408),(198,596752085819598017475958349832),(201,10773348923201055662084),(202,1108009217821393103),(203,121501739540500),(207,810742502202318980),(208,1026915284316102788),(209,1026919682362613892),(213,1040449725718372514),(214,68727664648261),(215,16783491338352677472135071119521816594),(220,5838675987),(227,1022421580360491158),(228,1031441426750316692),(229,486444289657118765),(230,309518863655463439163103617068),(231,9445818439365111021713),(233,8892344075504651468993),(234,454889953395154949),(236,5704802357),(238,127008022667411),(239,8560226107788530851973),(241,117659019157544),(242,117661972627496),(243,4990007617582793537187541258862617),(246,68726724976693),(247,102266259734690),(248,62129320009773),(250,139103522553943),(254,574474001664461023261721116808),(255,8389533775),(256,851279296895164548),(260,131951194325124),(261,138554371768461),(271,499771),(272,8560320688878397751429),(273,563012082606710829),(275,1080995317578129614),(276,8855419053362740609158),(277,16040190086),(287,1044958823038181538),(293,1459212463857246217),(295,20771378196846996932004104412875571244),(299,68175560081475),(301,508963389318750249),(302,8187682863),(303,7584145478),(305,436862909092601864),(307,3726656680787848798233),(313,37782843032117433988694092),(314,68725584338970),(317,1085494519158972589),(326,1253416),(329,1103503968993730758),(330,8892344074404938391697),(331,1024107),(334,14227832899),(335,127558852821127),(336,950348592085876873),(337,12953559092),(339,5838888982),(341,8892375597402568556680),(342,563017031214342189),(343,4612140932571314167849),(347,4612194980714175078420),(349,16980090932),(350,138552828133500),(351,1139516821281816738),(352,16039731225),(353,1438954134037080383492),(354,8188207151),(355,2271892336428547960621492194189321),(356,130857387728967),(358,1153045214430683343),(360,414377898989232148),(361,9076694405056497369223),(368,2150175604047250129907966034575385),(369,123709488275589),(371,382835107532316694),(373,80273342496835),(377,125908847091925),(378,887298196832829572),(379,896305396087570564),(380,950348591616016516),(381,124804368744580),(386,1459212463857246212),(387,1459221259950268420),(394,1153045214095073440),(395,37783433246851450099875846),(396,77379554463065167384551569),(397,1026937276964839556),(401,1468229559387799623),(402,1468220762757849094),(403,1468229558850871302),(405,1108018014988288207),(409,131955690741894),(410,1098997070630109317),(411,8302007728900203028615),(412,887313037219242025),(413,1139538264443338957),(414,8892380099902751432838),(415,262470492037476332790977060868),(417,1153045214564884685),(420,22541666271249),(424,68725651234869),(425,81915763957768),(426,463926293466570784),(427,8275532637455768428794750962253856),(434,8560262142083711967365),(435,4132561619850535206916),(437,15053020595190753755202),(439,923326993851793540),(441,69521647351997886754103337),(442,932334193106534532),(444,65289927255447067098792081),(445,986377388634980484),(446,9335137994714264338594),(447,119860593524899),(451,4381527881580363850244113905917993),(455,16980385985),(461,121510330744965),(462,8560262142083846406279),(465,37782843009597782892945430),(467,53331615809551),(469,495443793135919174),(470,968383332164452484),(471,125908376821907),(473,76473561187221734990135458),(477,7969925792727800356997),(479,37480722248663321169739820),(485,574473397090852727759310225545),(486,1581108),(490,68726255534125),(491,77379554463065167384281233),(500,972894630655205523),(501,1044962122512515238),(508,68726255132717),(512,33854018585804027250196524),(514,76473819441645366543745186),(515,127008694296791),(517,127008023158934),(519,14363033792),(525,9076811514592278274198),(526,29139474259987),(529,990910679573102740),(530,307041169708493863709477290050),(531,9002997515050207035540),(533,8892375605099149762725),(537,141304224686176),(539,170159960956082823346942273597896275738670),(541,999917878962077846),(544,123709488226454),(546,563017030140862524),(548,122060220833945),(556,7583809583),(557,2535571100704868747823406798815276),(559,441403896880578610),(560,9003051565393433100421),(562,127008962699430),(563,1098999269854716051),(565,74357203020540446961614998),(568,508963388110741521),(569,382828509992763397),(578,139103657705574),(579,119688268305299409180672066),(582,1130522268155822230),(588,8389271631),(590,968378385436033159),(596,11695713173775615361090),(605,53332488618001),(608,436895896656093206),(609,756672912958324776),(611,1013431976244936864),(613,9445746393866840514580),(618,139104395829441),(620,15436906723),(621,29140346839060),(622,8214613602077204696530230297436181),(623,3726688205987186515988),(624,1013431426489106595),(628,56629546967087),(630,954843394345042007),(633,1062977070777794724),(636,127558852329559),(638,7584145499),(646,1071984270166769830),(647,123709555384453),(655,1139490979067232343),(659,7583948862),(660,125909182669013),(662,37480832969660160073408558),(663,107),(664,1031445275444158597),(665,1031444725486993556),(666,67627347927078),(667,7584145446),(670,1044953874766004359),(673,14942245541958624911366),(676,968382232652865668),(677,13429788193594314162220),(678,13429788191944442740780),(686,262473817100029646079260827668),(687,562979093835259945),(689,1135037413527748780),(692,74357719596936202289545257),(693,262470492258846274375257702404),(706,1010196854899879905402200621122),(711,139103590605013),(718,132506520756388),(720,120960574849177),(743,1035951067785732192),(761,4575269945379467411500),(767,138555311210682),(769,9445818460806594298029),(770,981902929958592674),(776,563000534513369133),(780,3800484196624749502471),(783,1153060608667254972),(785,382838957232504857),(794,56631426015279),(797,901167),(798,1751936540138848260),(800,1769950938648330244),(801,1787965337157812228),(802,118207835963539),(803,1751958533056086060),(804,1823994134176776196),(805,1842008532686258180),(807,68726725238869),(808,1139543212245418148),(809,108312969494662),(810,20771479621279251839931340023090495532),(811,3252501),(812,139104395993241),(817,3252517),(820,3252519),(822,3350823),(823,1769972931565568044),(824,418872699906048006),(825,1783483730447679532),(827,1819512527466643500),(828,1842030525603495980),(831,83015275585544),(832,14499618272979467206722),(833,14794766178158820032578),(834,3726683684792017559557),(838,3350845),(839,80273342496875),(842,3252549),(843,139103053545568),(844,3318085),(846,1031448024491663570),(848,3252551),(849,3318087),(851,14942340130748496445506),(853,14610298737421724516418),(854,77380587498685011130130452),(855,98833855195094783976112194),(856,756685010740740136),(860,1026900988382969956),(864,954843394345042004),(866,105562915258500),(867,1134987379439861884),(870,84122438516868),(871,1643868844672458756),(873,963850593599782998),(875,1035908187637710950),(877,684627416702812184),(878,1008886589873487968),(881,1013430876867518624),(882,37783101318059662709923844),(886,486444288650321940),(900,15089733919008555704326),(901,74357793388417197140459718),(911,68726255427661),(913,1031448024155627655),(915,307042076661112988414421516332),(919,454900949786730537),(920,626470506219336878835851903152),(922,55531042119757),(924,9335137996365679403184),(928,508967237811183693),(930,382843355748802585),(932,9076770979995400183955),(933,123314344747336099095494722),(935,463926291520200745),(940,2150098844208105591415719610859524),(952,2150098844208105591415721020260358),(959,14647097636781151133702),(963,8892362091552226476165),(970,391835709247488007),(974,6107619350),(978,30528476340580330452099078),(980,139103254085719),(984,55531578957860),(988,508929300297359377),(994,463926292661289037),(1001,8389255239),(1007,9335178535360133824705),(1011,1153054011261837488),(1012,68725315878991),(1016,1567320846489067599),(1020,127558852304982),(1022,123709890871488),(1026,1024062),(1028,679998),(1030,69823325080296518278488088),(1031,1103494072113733764),(1035,5839044633),(1036,123709890871459),(1038,2271904730338006202848682145497134),(1039,119309897769044),(1040,9003074083391570215081),(1042,10200875032),(1043,327704),(1044,1017919075747807272),(1046,1040450275608510614),(1047,1024110),(1048,901203),(1049,463926289976598566),(1051,319778115947659271),(1052,68723436593188),(1055,454892702778163205),(1056,9445872508951536042172),(1057,633901773896568258178059108436),(1058,238713322386694149),(1059,262470492037476332793191841836),(1060,454896551270432809),(1062,13355376722),(1063,114905475416096),(1064,7584145470),(1065,1384472),(1066,1044953874564694152),(1067,1153060609002676412),(1068,119860593524928),(1071,10805780576),(1072,463893304023654407),(1073,745534),(1074,507955),(1076,46733808001044),(1077,9335137994714264223906),(1078,62129319837744),(1079,131407076188334),(1080,65894242622850079749456006),(1081,5838979094),(1082,118761551667348),(1083,7932820611758193541265),(1084,574469467454236214166309511188),(1085,8389492796),(1087,1044961022799683748),(1088,70126220694607953212260484),(1090,12027772588649064611918),(1091,50583239294995),(1092,2150190453584585897409895756611588),(1094,32040223973969267557703684),(1095,3689691126247949647876),(1098,50583239565331),(1099,4612194980717128228932),(1101,454892702644117542),(1102,8389492828),(1104,486444289657053225),(1106,67626139820052),(1107,414377898519330836),(1108,436871705521209361),(1109,1842040421409570860),(1112,7382483003),(1115,9445746396616023343249),(1116,382843355278901268),(1117,382835108740366361),(1118,6510215193),(1120,108307600261140),(1121,55531914371117),(1124,486444291670319145),(1125,238713322789208069),(1126,1335320),(1128,2150185501824502583400235148558340),(1129,1153060608667197628),(1130,6510313497),(1133,238708374114467845),(1135,544758907138594382882588139556),(1139,127006479278120),(1141,1139531666433941652),(1142,1044961022799421573),(1143,67625669918740),(1145,68010194893611054185111712),(1146,8560262142083107954821),(1147,9002984003701568995476),(1150,8188207207),(1151,569521335144996176270544142472),(1152,9076811514592278274246),(1153,9335151509363249086574),(1154,118761685827731),(1155,563009333827960868),(1158,33551491928950896100589612),(1159,139102651064468),(1160,7584145475),(1161,62129655570480),(1163,9445872500154570481824),(1165,9445746394416664912032),(1166,9445746396066469306528),(1168,1564797),(1171,59380405968901),(1172,901171),(1175,9076843046387410083975),(1176,1837514832556367876),(1177,9445818464106740195504),(1178,60480052568102),(1179,8560329700476370092167),(1180,8117414159882596286597),(1181,56631627399206),(1182,626468994877572400713564594212),(1183,8855121781692070961176),(1187,1080969473349263401),(1188,4612194980714644938793),(1189,9261364533069014925476),(1193,247613700556247612757293187076),(1194,4612176961917619044372),(1195,508960090381459488),(1201,123314603042287727034376258),(1202,901211),(1204,563012082607079492),(1207,138553766846531),(1208,563003285440167968),(1209,68727060865084),(1211,1324083581899038729),(1213,50583642480660),(1217,46731391868947),(1218,53332421550148),(1219,53332421550112),(1221,3910984495093021786156),(1222,14647097636780345917465),(1223,508960089911697440),(1224,307041169708493863709275947074),(1225,62129320009766),(1226,132506252386497),(1227,1044953874094424145),(1228,7969930302377627287687),(1229,9003002018649834406069),(1231,62129320009798),(1232,1085495069049110703),(1235,936845490254913669),(1237,59),(1239,307042983687519092713074475052),(1240,1958013),(1243,130857387729111),(1244,67077591769147),(1245,33853833920188962826453008),(1246,118761685926023),(1247,2292179712301200800060995304554512),(1248,277330608654923736974124138512),(1249,127008492937429),(1250,56631627014151),(1251,3099395315889445421062),(1254,1958010),(1255,1135025313731870844),(1259,6510313489),(1260,59380540940324),(1261,8892375587506359509128),(1262,124801818337316),(1263,59380540940356),(1266,168797668150216573936684183442075429158916),(1268,8892371093803612373128),(1269,9003096605238199337156),(1271,563009883315085344),(1272,68725986992160),(1273,1085473625552068770),(1275,9335178535360133865660),(1278,1044953874766020741),(1279,9445818456959444689056),(1281,972890232742617221),(1288,56631426162767),(1289,463924644199129120),(1294,8389533799),(1295,563012083211083824),(1298,88859811093664354722414601),(1302,508967237542346769),(1303,62127776063527),(1306,9076770979996407218326),(1307,8188207183),(1309,7583981647),(1312,42540184500304883287636205883685912752),(1313,68725987041312),(1314,8389509182),(1316,1777731),(1317,9003002018649834406021),(1318,7584096273),(1319,9445818456959444811991),(1320,120960776315013),(1321,7248584771),(1322,1139531116745236676),(1323,712771),(1324,3984951630216428855321),(1325,1071984270166999255),(1327,55529833930793),(1328,70126147096801536703266948),(1330,1031443076219551892),(1332,9335151498367663227013),(1333,9076770979996205965462),(1336,609134207107351335363994149014),(1337,633901773564567414845756317716),(1338,139102651064525),(1339,62128916733969),(1341,8892375597402702774408),(1342,7969952820925654245509),(1346,1031448024491663508),(1347,1031445275242569881),(1352,7969930297429825101957),(1353,2292162378722577750530310229311524),(1356,9335151498367663227076),(1357,1062977070777794597),(1358,8228220748206714683528),(1359,8301755493232384573575),(1360,1107983376009314367),(1361,7382687769),(1363,486445391383273513),(1364,8892375602351109079176),(1365,75319768064038),(1366,968378385436033174),(1367,123160269398222),(1369,9335178535360133562461),(1370,32040297616812779986280454),(1371,495452588557590569),(1373,981901280825409620),(1374,6107619353),(1377,2150190453584401461496005454520324),(1378,10847149439983603220486),(1382,563003285440069692),(1383,981897982155882520),(1384,123709689569415),(1387,5839142937),(1391,3763487110841554223108),(1392,436871705521192977),(1394,125908511531156),(1396,508967788103868508),(1398,1031445275242807444),(1400,5839044659),(1402,382838957635182617),(1403,1022438075987951764),(1404,6510190624),(1406,33853833920188962692194320),(1408,8412679160296561352741),(1409,596758434119235748101247860910),(1410,8892402627796626940069),(1412,32038674249289998237229062),(1413,1008926177124515936),(1415,1139532215585275928),(1417,122060287959187),(1418,454892702778335252),(1420,262472305979671137239970709570),(1422,120960574496901),(1425,62129319895065),(1426,309519165997544756919495245870),(1428,12885327896),(1432,14610321264217631965228),(1435,382835107062530056),(1436,69521499255630490960830505),(1437,2804215876716876439558),(1442,1328598175166021636),(1443,2535576054278599099717986134999084),(1446,9003096605238333579460),(1449,127008962683044),(1451,2150175606465360032561454028734468),(1452,8388993063),(1453,8188125263),(1454,97926090784100854744162325),(1456,36876370046332150395273232),(1457,62129655373895),(1464,981897982156013608),(1466,7231862348606625349765),(1468,8264952076524132671509),(1469,56631627382820),(1471,8412526029114077519893),(1473,9445818463006959730857),(1474,563012082606833700),(1477,9445818464106471358633),(1478,4575269945379467411493),(1479,106115691282594),(1482,67077793103919),(1483,490925348289396781),(1484,141303419248764),(1485,62129655119919),(1486,722987208043732520057752944644),(1487,8302007723402040770693),(1493,67077793480751),(1494,508967238280519717),(1495,123709890871443),(1499,3136216737647807332357),(1500,1112516666678870180),(1501,2535563671855448907461402672087084),(1503,32989308690452),(1505,4575269946479180365861),(1510,382835107800752147),(1514,508967235126427693),(1517,123709689569413),(1518,184665178586136583),(1519,30830043577577798159613956),(1521,139103590523025),(1523,238718270792957957),(1525,1153060608063275196),(1534,139102718173331),(1537,14831853593),(1539,77380144848951916751347888),(1540,53332152623124),(1545,633898146602645627224366383278),(1547,65894242622850078675615876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec554833d173d 0xc341b6800d08ae 0x1d6c1a486ee8213 0xf32112c0ff01f6) (w 0x17c0848187011e 0x23c2588342811f 0x17c319836d06e2 0x42644e871c811f)) (q (w 0x9162668463099d 0xc061f1863302d2 0x2c04186c0cf114d 0x9344d3433d8f76) (w 0x14740c3833d044a 0xedc23a89fd0516 0xa0c26684cf0006 0xa24180801302d2))) (q (q (w 0x82a180c3e30c66 0x2a411581071266 0x5bc12680790156 0x3600683e30c66) (w 0x89412482c11715 0x33c09140a98c66 0x1d74141806b0006 0x1bc4055c1570f76)) (q (w 0xa241c7800d0152 0x1dc1808457030e 0x36011805f011e 0x158a02fc2fd1535) (w 0xba408389330596 0x20bc047c2d70aca 0x2ac378824d0c52 0xa241c782bd0bde)))) (q (q (q (w 0x18cc145818702d2 0x20140478aa28153 0xa240548225049a 0xe3c15e863302d2) (w 0x8c4ca828b030e 0x152417b8358811f 0xd62054c10f021a 0x181400c801d05ea)) (q (w 0x112c11f80a90836 0xc6404240ab8bd6 0x112c480836106fe 0x12ac0e94107802e) (w 0xa2c083832906fe 0xf8c31982890156 0x9141bf41078bd6 0xdfa0e9c16f0632))) (q (q (w 0xd2419480f30836 0x74c042801f11fe 0x5c14587210db6 0xc6c22585eb0036) (w 0x11d459b809283a7 0x18c04280f3052a 0xbdc17c88ff087e 0x112c36086c70db6)) (q (w 0x241420d86048127 0x82e2f5844b021a 0x43c08884410031 0xaba088c5eb0896) (w 0x11d417480030562 0x93445b82d70506 0x24c042880502de 0x1ae417b86b111fe))))) (q (q (q (q (w 0x147428b80a30d8e 0x2ac10582f50a46 0x112c1f18633071e 0x24e088852f0bd6) (w 0xdfc27084ab149d 0x74a055c3fb032a 0x41c28e85230a2e 0x23c2f580930156)) (q (w 0x3401183e30c66 0x112c0b4891a801b 0x1fe2047c3e30c66 0x156460940938a2e) (w 0xb745c782df13e6 0x5a44ff40ab86da 0xdc41b686330962 0x36011800d011e))) (q (q (w 0x5b422d814b04e9 0x17bc402821f0972 0x23e23f889d03f6 0xad443d81f904e1) (w 0x3ec0ac83a2820f 0x5be16d88468223 0x2aa0cac5391139 0x2ae1ed86030a2e)) (q (w 0x18bc5c7855711a5 0x89646a870e83a7 0xf44603422b8f96 0x18142214295895e) (w 0x8ac46a87a88597 0xa2c13e82cb030e 0x17342fc81d3052a 0x27cc055861b0b86)))) (q (q (q (w 0x155c30f847505ba 0x229a055c62f171e 0xa2c0e9c26516f2 0x1d7c3ec87bd0316) (w 0x9f646a81868457 0x270214ac8d50e19 0x18ac0ad83a50e6a 0x1c4c43184b9096e)) (q (w 0x14bc14e829511aa 0xb5c006822b0516 0x11d401182df10d6 0x3405585db079a) (w 0x18bc5c785570c3e 0x2c52055c2890046 0x235457c835513ca 0x2184342886310ca))) (q (q (w 0x1b5c38084d302b2 0x147c0c580930516 0x1cec14487210e7e 0x5c39687470012) (w 0xb5c300801b0022 0x8ac15f80aa8457 0xf34006802305be 0xe24486862a8157)) (q (w 0x294c4ec89df031e 0x284389422b90c6 0x1e9c3b0884316fe 0x187c29c82650456) (w 0x2a9c389422b88ea 0x3d426042958e06 0xac0c586730eb6 0x27644ef8635031e)))))) (q (q (q (q (q (w 0x282015ca5309a6 0x1e9c3b0884316fe 0xa6411582950056 0x176c29c855703de) (w 0x11d41d9861f0b76 0xae011862f04ca 0x56c174824d0dc1 0xac46a84b902aa)) (q (w 0x18bc0558289079a 0x286297802306fa 0x17ec30989f30b49 0x9e421c85d7077a) (w 0x6041e88a6b0652 0x176c1fd84470766 0x1ab20c0c5eb0c5e 0x1ef45bc81d308ea))) (q (q (w 0x1d7c3ec818b0302 0x1f020c0c62f04ca 0xecc35685db019e 0x1c540ac84b908ea) (w 0x60405087630fca 0x18bc144837d09b2 0x286011800d079a 0x8920c0caf91321)) (q (w 0x14bc015827d00c2 0x1ea43e5402b890a 0x34050802b03a7 0x8c1be8289079a) (w 0x2b841c58b3a8057 0x1bc43a7886113b2 0x1d743e68b010e1e 0x57420e81ae8143)))) (q (q (q (w 0x1c3437784d30316 0x3fc0fa84c304ae 0x12140e980a100c2 0x11d418640a18c02) (w 0x2b8437a818b0d5a 0xa2c01541af819e 0x1d740d787ba8057 0x166452d81d3030e)) (q (w 0x22c28b862f049a 0x29643dd41f584ca 0x8960c3875d0f9a 0xcbc285827f14e1) (w 0x176c29c832b044a 0xecc30f8beb0b7e 0x145c1be862f0512 0xa2c132808b0bd2))) (q (q (w 0x226c03586f4844b 0x1d7a0c6c22f031a 0x1c4a0c6c18d11aa 0x9fc0c687031192) (w 0x7d428684d1034a 0x73c09d82e90b32 0x145c317828906fa 0x14e419784750516)) (q (w 0x63641884108277 0xcac285827f010d 0x4ec30d85bd0b7e 0x145c317832f094e) (w 0xcf2043c4690bd2 0x11d4043870f094e 0xa241be8125044a 0x21e132828b0116))))) (q (q (q (q (w 0x125410680130345 0x155c07e861f0282 0x27cc0a481ef0fce 0xa241be8265010e) (w 0x2c2a043c5170c5e 0x11d40aa85a9109e 0x27cc0a4855701fa 0x17e420283b30656)) (q (w 0x21c2dd85cb0bf6 0x3401585170bd2 0x8c31780ab079a 0x16c1f380968057) (w 0x174c11685a70502 0x26842bd81b30fce 0x2aea02dc5170bd2 0x12545b88b0b035e))) (q (q (w 0x1c52043c4a7161e 0x2ac0e74097852a 0x1ef207ec0230c5e 0x23543af87d904ce) (w 0x15f42d28539012e 0x1354253808707a2 0x11d401182410c5e 0xa2c1e6800d01fa)) (q (w 0xa24015824100b6 0x8c1be862f0156 0x18143a486b8810f 0x111c4758a4b137a) (w 0x170c2dd85cd0bf2 0xc1207ec8430f7e 0x19cc33c86950e96 0x235450983891356)))) (q (q (q (w 0x27644ef8685031e 0x49629784d314a6 0x1f0409dc0c311d5 0x4943b181af0d5a) (w 0x49459c875e824b 0x1d840d780fc824b 0x73c05081250fb2 0x187c29c8555012e)) (q (w 0x554145805b010e 0x7ac10782410292 0x34144837d0056 0x2ac011862f079a) (w 0x314338402b859e 0x21843a788d5023a 0x1d0c38080f302b2 0x1cdc049828b155a))) (q (q (w 0x1c8439f851f0316 0x5f4004873b0512 0x6c0bf8011002e 0x3401180ab0056) (w 0xe2c125402b879a 0x269a02dc9d916f6 0x21e12683e702ca 0x271a050c6f70dae)) (q (w 0x62c4ec8b7b0716 0x1ae404386f48157 0x22a403380a10156 0x11d452840a1818a) (w 0x1ac43ad88d5088e 0x47409082e70142 0x21c37940a182b2 0x2843af86dd0692))))))) (q (q (q (q (q (q (w 0xc140478444810f 0xb64339874f0d2a 0x15142a3880505b6 0x1b6c04b85ef0042) (w 0x1c4c38887030e2a 0x43404381770e3a 0x21e29780f3021e 0x195c047802901a5)) (q (w 0x2124137874f0162 0xb6c16c85b70ce6 0x62c2698547100a 0x1c0c38a80970bde) (w 0x5dc38e87130e22 0x62c43080aa8143 0x111c1c340ab818a 0x30c05587c111aa))) (q (q (w 0x1ae2069c849162a 0x1efc2238335137a 0x2ac58a40d381a6 0x2ae06987f50fda) (w 0x2c54136808f0fd9 0x23e05580cf03b2 0x2ae4d583d51219 0x134c2408479105e)) (q (w 0x1d5c3b1876111aa 0xc5a047c08f0ed6 0x2c5445d83730162 0x62c26985b710c2) (w 0x1d7c3ec87db0bde 0x984050808f0fc6 0x14bc12885c10baa 0x20e412e82c6811f)))) (q (q (q (w 0x62c419889b0382 0x1d7c3ec87db0bde 0x17bc5b040b18fc6 0x5aa069c83907f2) (w 0x27641c689ab06aa 0x1fd446a81591066 0x226c52f852f01a6 0x34e0c581c100d6)) (q (w 0x243403581850381 0x11e441789ab1382 0x235445e8b5b0902 0x1e9c3f687e50bde) (w 0x34e29780b101a6 0x24d424084790155 0x1d8c3b088d509a6 0x2c4069876b0eae))) (q (q (w 0x11c19240ab8a5e 0x19cc0e0893b0d42 0x201402582db0ae2 0x62c2a385b504a6) (w 0x1c5404b80a10bde 0x2ac38e87130e06 0x21c0478281034a 0xf34015800d0046)) (q (w 0x12e216852f0bd6 0xe1a043c481168d 0x62c48386ed0186 0x29442338094811f) (w 0x2861f084ce812f 0xaba055c18b11bd 0x1e5a055c0ab08ea 0x2dc05740238046))))) (q (q (q (q (w 0x2c62e8829e815f 0x241a024c0490005 0x4a069c18b070e 0x100207ec49f091e) (w 0x2a441641258752 0x526156824e8283 0x24da0b2c3fd084d 0x2ebc17b416b925e)) (q (w 0x2f6c4fe40fd81fa 0xf641e7885882fb 0xf3c56888708347 0x4c60b41af87b2) (w 0x7400c82288367 0x2860b380a0839f 0x28448e83d7039d 0x2861eb87fd02ce))) (q (q (w 0x2c920d9c0190365 0x128c0e741eb8ada 0xf640e741f58922 0xad45cb860a839f) (w 0xf642558b70841b 0xc5422584cf0992 0x129422380de841f 0x8962a98b0281bf)) (q (w 0x1daa114c5870019 0x161c402822b8056 0x145c01b8140845b 0x22f416b83c10096) (w 0x1c84413822d0226 0xfec114875f0b0e 0x1d6c23a82f3088e 0x1d7c46a88268097)))) (q (q (q (w 0x1c0a025c04b0452 0x130c088822d851a 0x1d7c3b2804b0eba 0x9d4423404b8452) (w 0x7ec16d814b0932 0x183425c84b702da 0x11fc2f7889d100a 0x12c115814b9356)) (q (w 0x1d7c2c387650eae 0x5640f3404b8452 0xfec390832f0356 0x23f43b141e78bd6) (w 0x79e025876903ce 0x79c115c1110eb9 0xa3438185ef0eca 0x79c223822a83cf))) (q (q (w 0x79e3b2828d0e06 0x11d44b4869d0ec1 0xfb42d8889d035a 0x26ac2188b25086e) (w 0x3ec55e856f0ada 0x1da43b287571546 0x1d7c2f784090096 0x37c105422b83ce)) (q (w 0x26f428786b101bf 0x209c115875d07f6 0x79c3af84510e42 0x130c099875c83cf) (w 0x1da404b840903ce 0x111c3b585db0096 0x10240f384c30eba 0x4ce0f3876b094e)))))) (q (q (q (q (q (w 0x2dc16584030d61 0x29dc37341e78e42 0x8ae025876900f2 0x7dc2d689b90571) (w 0x33c3a284131172 0x1a0c14186890006 0x26143b088970e82 0x8ac1ae82fd0626)) (q (w 0x1d7c4fe844f0e06 0x15941de83b503ce 0xdb41bb83a1047e 0x1d5c385850701de) (w 0x4cc3ad87210eca 0xcbc2f5804b0ed2 0x1d6c06783cc83cf 0xcfa0fbc7030266))) (q (q (w 0x11f423b811d0786 0x1d5c46a8159117a 0x1d6c02587690eca 0x1c0c0fb822b8266) (w 0x101c0be422f8042 0x8bc3af844b0483 0x79c2e88129065e 0x8ac0ac8684845f)) (q (w 0x10fc225875f09a2 0x12c19785eb016e 0x4a438184d70ec2 0x8bc0fb83cd0ba2) (w 0x79e0f385d10252 0x16cc2d884df1175 0x2eb427241f7819e 0xf24037422b8a7e)))) (q (q (q (w 0x3b4001406f92c6 0x8be2dd894a81db 0x9362b7825d0b29 0x244a127c2910005) (w 0x9dc001425783f2 0x3c613280f084cf 0xa13ac80f0005 0x177400140e981d2)) (q (w 0x9e613285e484ef 0xa13ec5e30005 0xa3c001427f8bc2 0xa1614280028507) (w 0xa143c2870005 0x66c001425984b2 0x6760ce80028337 0xb520cfc265033d))) (q (q (w 0x2a1c001428f84ca 0xa561328a608523 0x22a14ec8ed0005 0x994100408b84ca) (w 0xafe1f480028403 0x29209bc1370005 0xec00140a584ca 0x2ee13280ba8077)) (q (w 0xa132c2650795 0x21a441f40039336 0x16d445d42c78606 0x9c01282cb8826) (w 0xb3e26b8460804f 0xb5626985671109 0x28dc3278bab0291 0x1c7c0a4c5ef0a76))))) (q (q (q (q (w 0x3445db827085bb 0xba6145870e85bf 0x236c0a6c14d1009 0x3441c782bd004e) (w 0xe7a179c2e90f76 0x121a046c08d0616 0xfc4372430181ea 0xc0444e84170822)) (q (w 0x7fc15e4301819e 0xc020ffc00d071e 0xaf43dd879f0fa2 0x7fc00682f3071e) (w 0x4c40338b3703ff 0x1eec067879f04da 0x120c30389be8263 0x16b40d642f388f6))) (q (q (w 0x104420b83f3111e 0x6f45e686428603 0x1ac18082f3029e 0x7fc59b847300ce) (w 0x12cc15b81310566 0xe3c15e879f0fa2 0x1d72098c7bb019e 0xf3417481310512)) (q (w 0x32c5f34131801a 0x73e1e781ce837b 0x1744072820109ed 0x2520ffc4210846) (w 0xfec4de800d0a1e 0x6c06f42018896 0x1b12100c20101bf 0x112c1fd89bd05c6)))) (q (q (q (w 0x2e0a06fc0df0402 0x4a100c6330492 0xc42ce8bb90836 0xb8e22587870626) (w 0x4543218af90d55 0x251c55542e98196 0x6d417c8a03173e 0x106c42c843f120a)) (q (w 0x6943aa87290bd6 0x1a5c37142f38882 0xb9c02443018c6e 0x27f453e85130f12) (w 0x22a437588bd0782 0x42c05b870702b2 0x262173c0f3085a 0x22403c80a10602))) (q (q (w 0x68c1a486eb02ce 0x3cc173878d080e 0x1b1408587070eaa 0x1e32044c10f021a) (w 0xdc1e083e3117a 0x43438386c50112 0x26da044c10b021e 0x1d44404099844e)) (q (w 0x68c42a8365120a 0x1ca4197851b0896 0x28625684ab10b2 0x24140a080b10d89) (w 0xcbc28b844b006e 0x12ac42c83df0e52 0x17440b94037895a 0x22441682f30baa)))))))) (q (q (q (q (q (q (q (w 0xdc2f3832f0896 0x20a201bc4ad0142 0x10ec2e88089036e 0x10b4197844b0872) (w 0x22601b85e709f6 0x286185855113d5 0x152c15c868d0da1 0x43e03381c48163)) (q (w 0x59e28e817906c5 0x1e2a0b9c0e30391 0xd6c18e83ed085e 0xfec1d782a1061e) (w 0x68e14580db08aa 0x1bca0e4c3b10025 0x1d7c3ed87e108e2 0xf4c1d880bb096e))) (q (q (w 0x11d41c881b307a2 0x36c0d181af0782 0xc3c2d083af07fa 0xe4c1d881b28177) (w 0x177c290882106be 0xff42e88455061e 0x68c1d780db0542 0xa5419d81c885cf)) (q (w 0x2fa0e4c5d106be 0x6cc0fa839303fe 0x2fe1fe85cd0bbe 0x129c2ef81ff0c41) (w 0x8dc2cb41f58b9a 0x1843ae87d50de2 0x2fc1e981f50a72 0xc3c05d81c90a3a)))) (q (q (q (w 0xf0415083fb08aa 0xebc1fe80db0346 0x251c43640bb85ce 0x12dc3af87db0fc2) (w 0x144c23a83c1049e 0xf441e983b106be 0x2ec14883910366 0xa840d181af05ce)) (q (w 0xebc18780db07fa 0xf4c4cc40bb88aa 0x2ee05d8172817f 0x1f4017826514c9) (w 0x29ec00c4173861e 0xa5417c80a100ea 0x14c423385d107fa 0xc3c2ef80db0842))) (q (q (w 0xf4406341a38a3a 0xffc0d9829505f2 0x31e28e830f01b6 0x6be00c83d10739) (w 0xf9c00f815d10f1 0xbdc36d86dd06b2 0x31c53280c301ba 0x126c23a80bb01b6)) (q (w 0x68c2528493035e 0x59a0e4c30f0a3a 0x68c24981c902e6 0xdd20b3c51d061e) (w 0x17440d981af053a 0x3b443a8a6502ca 0xafc28e85df01b6 0x14f20b2c30f02ce))))) (q (q (q (q (w 0x1b820b3c1af07b6 0xf9c05d815902b6 0x6ca0b9c3c1097a 0x14ca0d1c3ff07fa) (w 0x5cc07341af8186 0x48a0d9c16508a2 0x1d7c03581af02ae 0x1bcc58580bb0e22)) (q (w 0xf440d1817307ce 0x6cc0b2845107b6 0x59422880e682e7 0x46608c8aec81cf) (w 0xfb4132884d06b9 0x1f2c0b9851d061e 0x59422880e7088e 0x67c01c81188367))) (q (q (w 0x39c29c85530233 0x111c0e987e30366 0x167a0e4c16508a2 0xd741dc85a305ca) (w 0x7d628e830f0062 0x7d40cf82c11609 0x1e340b9851d0392 0x1f2c05d871101ce)) (q (w 0x7260b28451088e 0x5cc18784a50149 0x91c11240a581ce 0x2bb4075819f03c2) (w 0x1e340b9851d0926 0x29458581b301ce 0x2960e4816508a2 0x2d3413d85390231)))) (q (q (q (w 0x1f8c18785df014a 0x1144073844703a6 0x2b5a052c1b302ca 0x1c443e5826f0b6a) (w 0x6cc0d784470176 0x140208cc16508a2 0x2e444486431662 0x6140c485ef03da)) (q (w 0x1e8c0d787950232 0x21fc26881b30fba 0x147418784f30a72 0x2945a987db0f96) (w 0x2ec38880e70ebe 0x114422381d30fc6 0x15414040b982ca 0xcb402ac35d00ae))) (q (q (w 0x2e3c07580dd0dba 0x227423a878d15da 0x2ee40d9817301b6 0x154c29c887f0ba6) (w 0x1f8c28e830f09e6 0x2e4585844703a6 0x2942ce816508a2 0x17602e82d2814b)) (q (w 0x2e62a9819b09e5 0x114405283cd0f19 0xff406340a582ca 0x11d446a80a4818f) (w 0x300c08440e790a6 0xc3c32884f30a72 0x2ec23a80a50a3a 0x67c0ca81f48213)))))) (q (q (q (q (q (w 0x124c56789b1160a 0x147438e8707094a 0x2ec073847502e6 0x129c0528c030212) (w 0x14e44d8859e81cf 0x18e43cc8475113a 0x111c20483cd0272 0x39c0b2817308a2)) (q (w 0x17402a40e78a3a 0x1b6c131801e80ab 0x426578826e80bb 0xd740b0806300b9) (w 0x2ec06d80dd05ee 0x67c05280c302e6 0x177c18784ef0aa6 0x17628e887f0072))) (q (q (w 0xc7408482890f15 0x67c02e807506ba 0x13bc0c180390aa6 0x147418785df10fe) (w 0x59422380c302e6 0x1b4c490805480bb 0x5cc28e87d701ba 0x24f401c85d30b8a)) (q (w 0xc3c0c18165088e 0x42602e84eb01ce 0x3cc58281c7033d 0x18a4153856505ae) (w 0x9bc2d781090c4a 0x17406181730a3a 0x15201cc0390306 0x37431482fb05ae)))) (q (q (q (w 0x14742f785d30b8a 0x194438e805d02e6 0x3ac05d830f0072 0xb5c4048ad68213) (w 0x1f5c06e82fb00aa 0xbea08cc5d30b8a 0x464490805501ba 0xe4328810901d6)) (q (w 0xc3c02e85c50ba6 0x5cc0b284470a3a 0x21c55b86788073 0x11e424082b506d6) (w 0x1d740f6889d10f6 0x10bc3e887d70f9e 0xc41ae831d1492 0x14e42a783a10656))) (q (q (w 0xfb40d180c70332 0x21fc27780a10b8e 0x177c01c8af715da 0x594223851d061e) (w 0xc607380a502e6 0x1c404881710285 0x68c17c832d06ba 0x4dc050829d07fe)) (q (w 0x177c06d8af715da 0x39c0b984510176 0xf34187851d0172 0xc407681650062) (w 0xe603880be8063 0x9ba02acabd027d 0x131a02ec1bb1586 0x3d4090409187c6))))) (q (q (q (q (w 0x29609987548143 0x2d8c1e386af0649 0x1f7a05cc5670b22 0xe3c3af80b90a72) (w 0x23f412f85ed00a2 0x2e63ab87650a6e 0x1d52028c0511611 0x3fc3b585d90172)) (q (w 0x2e650e80a50eb6 0x16bc15886230575 0x1d5205fc6251206 0x2e43b480c78096) (w 0x144c0f381e48173 0xc2c10540dd814a 0x5f40b583590d62 0x101c2258005039e))) (q (q (w 0x179c28984d70e42 0x3743aa40e7865e 0xc3205cc0b90ec6 0xb2a06ec0cf12aa) (w 0x13bc27882fd0306 0x28bc29a40eb819e 0x14d2084c567049a 0x110a08cc25d0422)) (q (w 0x4ce2f58403021a 0x4de1168c030171 0x4fe05280ff0eb5 0x2dc20b0c3cd0ea9) (w 0x1d7c05c849f091e 0x159c0c64165826e 0x1d8c23a804b0ed2 0x1d6c0b080cf01ce)))) (q (q (q (w 0x1d7c05c8703014a 0x1d5409f875d026e 0x1ac41898a908097 0x18141e78441020a) (w 0x1c8c24f848f02ca 0x4fc3ae844b0096 0x1c8405c81370ebe 0x2e606182668097)) (q (w 0x249c23b806f0979 0x47409184b90086 0xf0c2fb816e80df 0x1d9425e86250c56) (w 0x8ac4c789870eae 0x2943ad804b0ec2 0x1ba073c0c70ed2 0x12f42c484e3081a))) (q (q (w 0x1d5c3b280e70972 0x31c3b4804b0ec2 0xa3438180a50eb6 0x1bc0fb83cc80df) (w 0x1d8414687030eaa 0x564052875b0096 0x1daa037c28d0e06 0x1d8423a84a10166)) (q (w 0x5241e640e78096 0x83c318876b0e3e 0x1d5c3b2816901ce 0x12c3b080a50eb6) (w 0x1bc3af80c70ed2 0x344163404b8eaa 0x31e0fd81ca80df 0x2943ad804b03c5))))))) (q (q (q (q (q (q (w 0x29632589308097 0x39e24c85710755 0x23da082c0ff0e19 0x287438d402f805e) (w 0x1c5c0bb814a826f 0x5dc16e413f8e1a 0xa1402541498e2e 0x596152828e82c3)) (q (w 0x1c6c370893f1459 0x5c60bc835a82df 0x5ce1cb839306b5 0x230a0bcc29b1161) (w 0x2e342f9826f0b66 0x65651281c482fb 0x6662a281ad13bd 0xdfa0cdc22f0c41))) (q (q (w 0xbd20d1c4ab095a 0x80439441af8e52 0x82406f831b072e 0x1d3c1e641b385ea) (w 0xbf40d9804b035e 0x10b410480930dae 0xa4a0d7c6b905ea 0x14e4278859f10de)) (q (w 0x6ce2628475113a 0x68c0d986330e51 0x24185851d0d8e 0x24c22583e3035e) (w 0x7a432982fb0412 0x8220d1c42d05ea 0xbd439481af932a 0x68e0d186d309da)))) (q (q (q (w 0x1ca20d9c74f0091 0x26ba0ddc04b0506 0x51c23f81551426 0x3c406782b1082e) (w 0x7e40d981bb0e8a 0x134c4c28b7b13be 0x24c46686d70226 0xbf417580950412)) (q (w 0xe541c086b905ea 0x68c36e831b0732 0x822078c4ed0d82 0x1ca2049c2f50126) (w 0x1b5c0d9804b0512 0x1b7417a82fd0126 0xbd446686b90346 0x9cc3f481cc8127))) (q (q (w 0x139c0fd85450b62 0x62c3a7872f1142 0x3b4151826682ab 0x184363815504ea) (w 0x194c17e868f012a 0x24c35c82f502fe 0xbd439480f10612 0x3c6144804a8127)) (q (w 0x24e17a87290126 0x2b3420b82b10171 0x33c46640b988fe 0x11fc05c8155882e) (w 0x243a840b982fe 0x9fa004c2f50126 0x2423f80b902aa 0x1b7432982fd0d82))))) (q (q (q (q (w 0x2617a80930346 0x2205cc5eb1541 0x2604982f501b6 0x1b1c04a802b0d89) (w 0x36e291804a8127 0x2a0aac3e3039d 0x9f4001400b82be 0x3f640c80fc8007)) (q (w 0x20720bfc0df0e61 0xbb42b541a38a56 0x6ee22783788367 0xb8a08cc2150231) (w 0x15bc0f541c78a3a 0x2c60fd80b08393 0x9a073c31f01cd 0x134c30c4027819a))) (q (q (w 0x72e1b481cc819b 0x12a047c08f0155 0x92402541cd8486 0x78628a804a839f) (w 0x12a0f1c5190095 0x8f402541e58a36 0x206040804a83cf 0x12a041c0830095)) (q (w 0x6c4025407580ea 0x12e03e804a8363 0x67a03ec1b70341 0x6dc292419f836e) (w 0x2160db80848343 0x6de225815506b1 0x13d42778205033d 0x7ae0d8850a83d3)))) (q (q (q (w 0x20e227808306bd 0x10fa0f6c35311ed 0x1b040f685b90cfe 0xbe417b800912e2) (w 0x27c436041ed8126 0x12fc1e08359088e 0xdec0db8b0b0126 0x82406d836f06ea)) (q (w 0x276a0fac00905ee 0x7b2040c0db0102 0xd7c1ac80630782 0x7d423f86c1088e) (w 0x1b6c040801f02ba 0x36c0db8b0b0106 0xbdc04982090012 0x261ba837b06de))) (q (q (w 0x7e3c780bb0f11 0x1b72040c5e903d5 0x24c04a803d001a 0xf636686db0d8a) (w 0x20e0c580dd0dd9 0x1ae405589ef011d 0x1b041048031088e 0x2560788093007a)) (q (w 0x16cc05dc60709c9 0x2bf206ec26f04e2 0x5760e281c107f2 0x1b6c36281590129) (w 0x37c36e40958d9a 0x25601e86c1012a 0x4020d7c1af0d89 0x40613587a50b6a)))))) (q (q (q (q (q (w 0x1b74049868f0221 0x1b4c36686db035e 0xf43604093812a 0x25605380938126) (w 0x32c08f802504dd 0x29e2da8952804b 0x104c0d7c389060d 0x27140228b36836f)) (q (w 0x7ae0788798808b 0x19220f6c27d04cd 0x10f20fac543110e 0x7ba0fcc4430682) (w 0x1ee20e6c1cd03ce 0x18438641838306 0x22c24241e78e3a 0x14ec04741ef885a))) (q (q (w 0xfec2ed8a6883ff 0x81620585ce8403 0xed40b589fd0129 0x26dc28984d7044e) (w 0x2da0b5c32f0bce 0x2c542d782050402 0x7fc3f1890f0186 0x162c49442018fc2)) (q (w 0xb1433b8649021e 0x16bc12a82531186 0x7dc03786ed04e2 0x1f743d180cf1176) (w 0x8020fbc7e10316 0x7de0fb87bd088e 0x2eac3d884dd0ced 0x2cc4b982b3056e)))) (q (q (q (w 0x1f8c2f7853b0446 0x1e8c0fb87cb03a6 0x7de3f0818b0fba 0x47a052c1d50149) (w 0x1912023c047009e 0x11b423785d7083e 0x28d426c82610c0a 0x15240d581f90dba)) (q (w 0x17ac39d83110612 0x2942027c3fb137a 0x217c0a241d58736 0x4bc06041f98562) (w 0x79419781fc8183 0x67e215819e825f 0x7f6185851d0555 0x226a017c033005d))) (q (q (w 0xce1188a1f0432 0xfaa100c2b3177d 0x20ba102c1b103c2 0xe3c3c44209921a) (w 0xac417e87448417 0x83e067884114e6 0x4c00e80190125 0x6400980948127)) (q (w 0x117422f4013803a 0x84624f8012803b 0x12f210ac38f0e39 0x9c07a42198786) (w 0x8961898b748447 0x134c06683251589 0x89e0ac871c819b 0x105a02acaf900a9))))) (q (q (q (q (w 0x2c4a02fc26f00be 0x1c401e8133069a 0xd44339403d80f2 0x1c60ec88950c86) (w 0x1c9c2a686cf1309 0x16542c983c303f6 0x263c10c82e08457 0x24e4133422d82b2)) (q (w 0x1e4112422f81d2 0xd5c3554079833a 0x19c06286430c96 0x8644228121023a) (w 0x12044ab42259486 0x290c19f8224846f 0x56411b88450432 0x54e1d38152844b))) (q (q (w 0x252080c18b0201 0x4600d8011002e 0x5e58c8611108d 0xba200dc0e50d99) (w 0x48c09080c501f2 0x87c57a40e582b2 0x5e60bc85f28243 0x2e612880b910c9)) (q (w 0x211a10fc1850389 0x9ba11ec90d0c76 0x3aa121c26d1786 0x91e26b85110a9e) (w 0x1952124c15f10ed 0x124c009424d8ade 0xad4339424f894a 0xca40b842518566)))) (q (q (q (w 0x754025831106ee 0x16d40de836682e3 0x33c20884170c12 0x4a131c0cf114a) (w 0x99622584410836 0x8fa135c0110c09 0x44051423f8022 0x6ae00881aa8147)) (q (w 0x2a20ddc0110375 0x440a040a98022 0x9d600883ac8283 0x732097c011025d) (w 0x4400441cd8022 0x1ce4135817e8013 0x46225862d007e 0x67a0bfc32f0481))) (q (q (w 0x14740fe859d00f6 0x11ac2e8832a833f 0x179c227810b0252 0x113419b4129865e) (w 0x69c08c81c28483 0x9ee1998ae48387 0x20da141c1bb087d 0x1422142c32700ce)) (q (w 0x78626b81b103c2 0x6a046c5510119 0xe4009401b81b2 0xf4c00940d994aa) (w 0xa3e0c084b88513 0x12e02580750129 0x1c4a03acac31091 0x28dc35342918062))))))))) (q (q (q (q (q (q (q (q (w 0x2cc33b848108f2 0x2f52149c5ef0566 0x17a40f041f383e6 0xa5624287f483c3) (w 0x1e2a14dc0890f21 0x7643cd429d871e 0x2ad446580f48543 0x9c2151c0f90ce6)) (q (w 0x1f2212bc4db04ae 0x144280420b8416 0x9b42d9825309fe 0xa743eb405182f2) (w 0x7ce0f98256853b 0x7ca12bc1790ee1 0x53408f41f38ace 0x25ec423414d8246))) (q (q (w 0x804417856d049a 0x79e07f81e6849b 0x91a152cbfd0129 0x8740d142478bb2) (w 0x20bc40284790932 0x17bc46a88bd02da 0xad42a3887a8347 0x1fbc08887da8557)) (q (w 0x15cc16d8a448567 0xafe3d487e2856f 0x132160c4db0be5 0x1363b8826d0b66) (w 0x226a077c0ef0129 0x9762f7825d16b2 0x14e08d811500a5 0x4563ec838f0fd9)))) (q (q (q (w 0x27c04e88db0141 0xefc2c885930472 0x276337867d0ce6 0x56404fc0f90239) (w 0x17cc13881910eb2 0x1f2a050c26d04a6 0x82c3de40f9853a 0x1a2c15c826c8323)) (q (w 0x2e5443186a70b5e 0x258a11cc1db0a4e 0x16bc2fa826d1156 0x8e410985950c4a) (w 0xb1e2b7874103b6 0x1a841918053051d 0x33c1b586ab0e12 0x84c2ca83c312ca))) (q (q (w 0xb1c22c82170436 0x20a2029c56f0e82 0x85e3c8821389ae 0x284286856502f1) (w 0x79410b878f11ce 0x2863c58791065e 0x30c067890f0f11 0x2863cc878b0142)) (q (w 0x10e41b084030095 0x112c2038155006e 0xde19781e50bce 0x28402982130f1d) (w 0x1e443c580370f1a 0xac3c8405381e2 0xac3c540a18fea 0x47423a813a8427))))) (q (q (q (q (w 0x102c079815911aa 0x4ee02980a10426 0x7ac09d80f10f11 0x48c11186728277) (w 0x33c0ac89ab023a 0x15d40138b56842f 0x260c31d8123013e 0x33c10b815911aa)) (q (w 0x3c43c6413b8276 0x73c5cc8a40842f 0x37c1f18037000a 0x78c19782170896) (w 0x8c09d80f90142 0x1e6a002c52f00a6 0x24140ec804b025e 0x1eac524879f065e))) (q (q (w 0x4ee015878880a7 0x5aa0f1c2050f7d 0x14c0024205920a 0x140f781ea800b) (w 0x176c6018a4a800b 0x1e420f7c3fb088e 0x18c097421b81e2 0x102c0798447023e)) (q (w 0x4be1fd844702ea 0x2e42b282430c55 0x47407981b10a1a 0x7940eb81d102b2) (w 0x1e320bac21b065e 0x86c0ba80f1006e 0x63c4ee8080806f 0x33c09d81e30a7e)))) (q (q (q (w 0x86c19781e5006e 0x7ac002821b025e 0x22c078878a800b 0x160f58005052a) (w 0x111c0f789bd0549 0x8b43e0403787f6 0x2841c787db006e 0x1eac29780050f22)) (q (w 0x17d41628672806f 0x211408e828f01ea 0x2060ac89ab0432 0x111c2ed81ab1531) (w 0xf7414440a187f6 0xe9431d8672825f 0xa8404041759382 0xae451b84a88363))) (q (q (w 0x8b40d841d788ee 0x3d45ee41b18542 0xb1433b86730c92 0x22f410c84250bea) (w 0x3140ac89ab11aa 0x6c406780c58196 0x5d207ac2a10056 0x261c116898d15f2)) (q (w 0x2b840ac89ab117a 0x14bc07a8789019e 0x77c16740f58542 0xef409980950626) (w 0x144c04c829f076a 0x1f6426b85d9136e 0xe3c015858703ee 0x2243c64175865e)))))) (q (q (q (q (q (w 0xdc05080f502ea 0x1a45a24089800a 0x8d40e28195021e 0x1e3a07ac18503a2) (w 0x7ec376810f8056 0x4ec067824704e2 0x28415080f50046 0x1401b8185083a)) (q (w 0x19c5ef40378112 0x7140df841d00d2 0x2260c281d1046a 0x22f437e83c114f9) (w 0x3cc4e787e31152 0xcbc20580df088e 0x4b416d81528143 0x2be432d86730d56))) (q (q (w 0x260c4c689ab130e 0x1f243fd87b7044e 0xa8c08f40f58142 0x94c1ad82c500c6) (w 0x22e458a82fd0b5e 0x161c0b587ed0316 0x101c006890502aa 0x1edc07a87e30896)) (q (w 0x1f24067832f0ff6 0x1e6400287f50142 0x27344db40f5806e 0x16bc0fd86ed0fda) (w 0x3d40c2826f04e2 0x1fd405087c9019e 0x20201bc037000a 0x1f4406287d10f3e)))) (q (q (q (w 0x1e7c109808901f2 0x1401b82950116 0x94c1c481d68103 0xc3445c82710b5e) (w 0x202044c0cf04de 0x1407c8213045a 0xa5404587d10f3e 0x30243eb4081806e)) (q (w 0x2af410c81808117 0x1fec3db82270972 0x1222050c7d701fe 0x1e7425c8af90d86) (w 0x19c08b811b0e12 0x1fb40d2818b0382 0x1ffc28b803109f2 0xa54002808b0142))) (q (q (w 0x1f5c07f82bd0f6e 0x2b7a045c081006e 0x6e4153856d037a 0x1e5407d8aa3102e) (w 0x22c15f8005001a 0x2043cc80370fae 0x15b42d88a928143 0x26ac0c58873043a)) (q (w 0x2af407d8aa315ae 0x30c24d8a850fda 0x22c15f800d0142 0xaf43db80050f32) (w 0x1601b80810fae 0xfec25389bd012d 0x22f201bc5db088e 0x5c40258275132e))))) (q (q (q (q (w 0xdc01180db17fa 0x7cc0284037888e 0x11c192404b8ace 0xf0c11c86af09d2) (w 0x7cc0258109078e 0x13f421240518a5e 0x56446a88bd0432 0xa8402880cf0103)) (q (w 0x2aca045c52f000a 0x33c136805f0562 0x17e2ec80eb0b96 0x223431082b105bd) (w 0x10441c4847508ee 0x16bc2da8b5b0826 0x153c07585cb00be 0x33c011810f0bb2))) (q (q (w 0x19b434f80cc812f 0x157423e874b0d02 0x134c29789871426 0x33c29780970143) (w 0x8c09d80db02b2 0x1401b82a10116 0x1e7c0408212806f 0xdc00284090fa2)) (q (w 0x33c02882128117 0xdc3cf808b0f76 0x3c409c4037800a 0xde01b842d01fe) (w 0x14bc48884090101 0x94c4dd4051800a 0x230c5708b150232 0xe2c3d289c7014a)))) (q (q (q (w 0x134c430841d13b2 0x43c52f818b0e9e 0x102402880230062 0x14600280370a5e) (w 0x144150852f0101 0xf1c1154081800a 0x159c0bc82310212 0x9b42d788fc8117)) (q (w 0x2240c581890116 0xa8404080cf03e6 0x1401b80510a5e 0x25c28e810e8103) (w 0x94c05840898046 0x2c54376827105fe 0x33c044818b0e9e 0x14429780810276))) (q (q (w 0x2201bc005006e 0x111c19a89bd17fa 0x22ea004c5db07f6 0x14606780a7173a) (w 0x7cc04e83830159 0x1c9a040c0cf0ace 0x16ac2fa8a110706 0x46416281091736)) (q (w 0x20606781f30102 0x1a640fa80b5036d 0x14433086650c7a 0x18ec5c64051819e) (w 0x63c00e85f7121a 0x225413687c50b6e 0x33c12a80b5083a 0x1fc40c6401d89a6))))))) (q (q (q (q (q (q (w 0x1af434f80cd0ae2 0x192432186410cd6 0x27c0138051003a 0x76067811d0246) (w 0x153c107819700bd 0x8c087843301b6 0x2044774089819e 0x22402581db058a)) (q (w 0x11449d4081819e 0x1bca022c0cf008e 0x73400885a707ce 0x5e40be85650532) (w 0x10cc06d88d11186 0x46269804b0046 0x11400885730c75 0x740ab808100de))) (q (q (w 0x240c880cf085a 0x18410540118a5e 0x760e980f901fe 0x2400881d90321) (w 0x163c3ec4009803a 0x1e34015858703ee 0x94c160401181be 0x6f416f81c3038a)) (q (w 0x11e06780690312 0xb443a28699035d 0x20606785f30cee 0x33c43080a71175) (w 0x69c16d80348113 0x153c02f40358ae6 0x159c011810f0a3a 0x94c2fb82d90c4e)))) (q (q (q (w 0xd404481850102 0x440c8852f008e 0x5f202fc009003a 0x62c58a827104a6) (w 0x644067852f00be 0x2401a801d0022 0x9c02180508013 0x46067811d0246)) (q (w 0x2600280370011 0xc413d401d83d6 0xde22383fb137a 0x2d6c29686af05a9) (w 0x46458a85af04a6 0x27641c580a5138e 0x62c3a78861083a 0x10b400e80370fda))) (q (q (w 0x1f2400287fb0f6e 0x89c02a401d8012 0x2400e87d70ff6 0x284008401d800a) (w 0x1407f80cf044e 0x4600487b7003a 0x10e04481850101 0x10c022817d11a1)) (q (w 0x1fec0238121006a 0x7400880cf0f6e 0x8a008c009000a 0x1f5c3cc89951646) (w 0x95a00ec7e301be 0x1f22021c56703e6 0x240088005003a 0x159c31d804a803b))))) (q (q (q (q (w 0x33c3fd8799001a 0x13408f40458fc6 0x7cc021817900ce 0x33c3cc800d0ace) (w 0x11401a87b70ff6 0x1400887e3003a 0x290c42340058012 0xb1429782ad046e)) (q (w 0x68c0ac89ab0432 0x2600285ef00a6 0x1400482970221 0x41c03287088013) (w 0x8f4072836b1382 0x26ac5218481143a 0x460ac88d5117a 0x1c3d38b091275))) (q (q (w 0x168a003c23d05de 0x21ec3c78539039e 0xc400382b50556 0xf04011856501b6) (w 0x290c2408a1d105e 0x235415b88bd1356 0x17bc5ad852f02b2 0x42003c0050012)) (q (w 0x17bc5ad80070542 0x1e00280090a5e 0x92004c4810b09 0x343c54011854e) (w 0x343c4401d8f96 0x3c414d878a804b 0x1e2201ac007042e 0x343c5804581be)))) (q (q (q (w 0x22e449d8192808f 0x2aa41b082fd063a 0x36c031802712ee 0x19a40a680cf07c6) (w 0x112c10086730cc6 0x33c083801d056e 0x28740118217008e 0x14bc0038005006a)) (q (w 0x1e440f0878e800f 0x6b4020896901e2 0x1b6432488470642 0x83433c86770fa6) (w 0x14bc40b80110aca 0x16c41fb82d905b6 0x201455185b505e2 0x2af407d85ef15ae))) (q (q (w 0x7a2003c005000e 0xc3c2ef84d70a26 0x7fc50e87cd0f9e 0x1e2c4ca80770046) (w 0x1c00280df08a2 0xd61978204804f 0x1bb2025c1310f15 0x1a445c287b116ba)) (q (w 0x191c0c5853b0166 0xab44d582c50f7e 0x161c50e87c1006a 0x12c22585ef008e) (w 0x15c428240478f86 0x1740388bbb0fa6 0x19c4f48791056e 0x112c0a6806300d2)))))) (q (q (q (q (q (w 0x33c100810703b2 0x914108404d87c6 0x18cc2658169099e 0x112c01183e3009a) (w 0x120c0fa404d819e 0x19dc126806900ce 0x14bc02682c5029a 0x33c0ec81070402)) (q (w 0x17bc003804b008e 0xa4a013c027000a 0x17bc15689490066 0x16cc12584e68067) (w 0x11e0c58b15029a 0x16f4127832b06e5 0x32c47b8423060a 0x151434a80470186))) (q (q (w 0x974055808f04a2 0x102401887d9009e 0x1f6a023c5eb088e 0x7dc50e87d9006a) (w 0x1f2c22380470046 0x1d3c0d140478a5e 0x1ac072404d94be 0x1343d3804f9382)) (q (w 0x11e40d980230062 0x23542408159108a 0x13645e84990812 0x29243cf803512dd) (w 0x161c50e82250f56 0x18042978047009a 0x1360678082808f 0x159448689b70fb5)))) (q (q (q (w 0x14623d8483105e 0x6241f88a3b1119 0x104420b82630a82 0x1f64028889d061a) (w 0x33c02681070402 0x14bc15087cb0f7a 0x1264027404d808e 0x22f4112848108f2)) (q (w 0x14bc026804f91aa 0x9c00380470542 0x23d40f44027800a 0x11e5a984d70a26) (w 0x1ecc0aa89110f56 0xc418785290bbe 0x1362288a5f0f4e 0x724142826910f5))) (q (q (w 0x1b6419087950082 0x19e43e986a30c92 0x14bc40b855f0cee 0xa9c1fb82d905b6) (w 0x201455e8aa30022 0x17bc02680fb15ae 0x9607f80248083 0x1e52026ca3b0fd1)) (q (w 0x190c142887b04d2 0xfdc40b8b250d4a 0x26ac33c86730022 0xb1407d8ad7157a) (w 0x94156804d143a 0x17bc02082a10f86 0x9c003800501fe 0x6b43a787d88023))))) (q (q (q (q (w 0x1f4c00b80310802 0xb6416d87bd0abe 0x8c153843507de 0x20140278abd1546) (w 0xa5c2f780fb15ae 0xacc16487d8802f 0x28740fb84350aca 0x161c07d82251546)) (q (w 0x4452b8297002e 0x160038005004e 0x1e2af85af0559 0x62c15787b10201) (w 0x5e00288248023 0x1c1a012c14b0e19 0x1c1a013c71d0056 0x34383402b842a))) (q (q (w 0x142c38711001b 0x36002800c8083 0x522027ca1d0e29 0xd40274051800a) (w 0x142c380510e26 0x1c34225800d0056 0x36002871101be 0x5542ef830f008d)) (q (w 0x1c6c0ff87130a52 0x79c00b84510082 0x1c4400681870e1e 0x10409b402b800a) (w 0x1c54006870f03ce 0x8ea006c0050056 0x10040ca84990976 0x19bc33386470cf6)))) (q (q (q (w 0x62c41c82ab04ba 0x3441780050e2e 0x43405c402b802e 0x70404a8b15034a) (w 0xc1412580210052 0x1514303802b0e9e 0xfec055808f137a 0x19e434d8409088e)) (q (w 0x62c41c871704ba 0x1400b87130556 0x3438b8177004a 0x86002870f000a) (w 0x860108005004d 0x1c6c0108031027d 0x140138005001a 0xac2d880ba8043))) (q (q (w 0xad40c581cb04e6 0x5b407f87170022 0x79c2f7800d002e 0x572012c0050042) (w 0x9402d808713ae 0x5ec41782510d2a 0x62c41c871702ee 0x3407f8011056a)) (q (w 0x1401081e7002e 0x941488104804b 0x86002871b0042 0x4cc01e82210129) (w 0x6d41de870d02de 0x2642238565076a 0x144c01a89b708ca 0x142c3800d065e)))))))) (q (q (q (q (q (q (w 0x13c012c0170042 0x1c5c0bb80330e26 0x1400680170042 0x12bc0178a9c804f) (w 0x270c48280af14aa 0x111c1fd85db0356 0x2ba42724029865e 0x16bc2d9840d0c4a)) (q (w 0x34397884904e2 0xae00b80210316 0x32444d82c30389 0xac2f9817d046a) (w 0x26ac06a8a4d05b6 0x5dc014870d00de 0x161c00684b30e2e 0x14013871d0042))) (q (q (w 0xd62014c0170316 0xae2238a55025e 0x1c34037817900e9 0xbf418e816f0056) (w 0x267c2b3825b0a02 0x68426981f10e9e 0x5dc38980290e2a 0x842c3800d0e2e)) (q (w 0x14013871d002e 0x4bc53e80948053 0x295406c826b0e92 0x111c53a8ae5061e) (w 0x22240a7821e8057 0x324068877f00da 0x18ec29b81a90086 0x26c015870d1356)))) (q (q (q (w 0x9438a856702de 0x1c5c0bb85eb0052 0x5c0108587001a 0x1438780270e3a) (w 0x15a42c684b6804b 0x1c4c33c85650012 0xcc026817b105e 0x1c006871702ee)) (q (w 0x3fc386880d1072 0x940f380170042 0x79c02785e9000a 0x1600280250042) (w 0x9e42eb4007851a 0x191413a400989b2 0x12bc557846f163a 0x28d44de801b0892))) (q (q (w 0x1408583fb14d6 0x4137400d8bd6 0x6fc0d281a90172 0x1e4411e8233030a) (w 0x1e5c1e2874b0252 0x261c25e84b915f2 0x44c0bb815b149a 0x26ac29780050216)) (q (w 0x230401c4001800e 0x35c23583ed0146 0x6ec141800b0186 0x17ac00086eb0492) (w 0x343c480050216 0x113c00240018f1a 0x67c00440018002 0x1c00286370bfe))))) (q (q (q (q (w 0x5cc2df89f68013 0x25413a89bd091a 0x4d415482808017 0x1ff421f81450baa) (w 0x54120805900ae 0x217c09585eb0836 0x36085844d0966 0x77407e8009099d)) (q (w 0x304220826502aa 0x25448282610806 0x42c22685eb0836 0x1ec0024009800a) (w 0x4ac158800d0012 0x217c08580df089a 0x5e00080050966 0x81c2ea81650939))) (q (q (w 0x15c0068143087e 0x17ac20d801500b2 0x217c085844d0256 0x11d400280010966) (w 0x1e642f780170c1a 0x3c0168142802b 0x11d400a8009001f 0x1e642f780170c1a)) (q (w 0x37c226812b0836 0x12cc42f85eb0216 0x1e42004c001000a 0x77418e879704be) (w 0x3404a89050cb2 0x4ac00484a1001e 0x113408585eb0836 0x1400084b310be)))) (q (q (q (w 0x217c0858a9e801b 0x5600280010966 0x245c1a28617073d 0x23cc09e809302aa) (w 0x5404a89050c8a 0x24250800f001a 0x42c2f5841b0256 0x422684b310be)) (q (w 0x37420a4009800a 0x1e3c1f682fd0316 0xcc439189bd06b6 0x17ac20d800702aa) (w 0x14000844d0216 0x49c07187890186 0x2407080d7012a 0xce43c7400d800a))) (q (q (w 0xcc4391800b06b6 0x64093800702aa 0x42c2f5841b0482 0x35c04a8001089a) (w 0x1e64002800901c2 0x6002828b001a 0x4002828b0f15 0x103c14580048013)) (q (w 0xc441dd81d48017 0x3e1458798801b 0x440ad89ef01a5 0x1400f86eb103e) (w 0xa2c004800701fe 0x24030800f01c6 0x34081400f800a 0x38c40f807f0256)))))) (q (q (w 0x2407f828b02be 0x14039800f000a 0xcac23784b0801b 0x1e4426880910bd2) (w 0x1d3c27381f90046 0x7c0c580ab03fe 0x12cc00380ff0002 0x126c071816308a6)) (w 0xa2c3cc80f705fa 0x24030800d000a 0xb 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,990910679573217332),(2,1744949),(5,14363033653),(9,14631420108),(14,117655261151318),(17,1966192),(24,16175112405),(27,15369691349),(29,15504023604),(31,9445872500154771898583),(34,123709488103508),(36,8412152194057900466201),(37,123709421158486),(48,16980287575),(60,1031405688260173876),(62,1026915284114505769),(66,5608458792079585214505),(70,8892362088802911101073),(84,8560262145932203843716),(91,131955824976004),(94,76473634987712128990503090),(95,76473561164703731282518041),(99,55529901105197),(115,68726389661775),(116,10000310324),(118,14295408692),(119,8560329705974398075012),(120,1581096),(127,712789),(136,563008234047856665),(138,1026926826234871904),(146,33854018585800178959499308),(156,139102583783508),(160,70126220906306277052383364),(165,563008234047840322),(168,563000535184474158),(170,15101280465),(176,426024),(179,8892375598502818381959),(189,1024047),(191,8560329705424709935237),(193,743156063674769425),(204,563017030543646797),(205,626471413061293559543624073380),(206,125905155432500),(208,1080992019110461481),(214,68727664648261),(227,72846230253995294234689669),(246,7859159749997756579892),(254,1085493418774864008),(260,37782732297602098212061228),(261,123709286219860),(264,123709890969806),(276,16175079617),(278,34156065550752798139031577),(279,73752592410659409078820916),(286,262474421489120950804388724780),(287,127558450077903),(300,1466420),(306,1108009217821343894),(307,9002857882567748780084),(315,16980549684),(318,16443416628),(319,16443547700),(323,1253428),(333,123709488103526),(334,123709420437590),(347,8389451823),(349,16980090932),(358,1153045214430683343),(394,1153045214095073440),(420,22541666271249),(486,1581108),(490,68726255534125),(525,9076811514592278274198),(539,170159960956082823346942273597896275738670),(620,15436906723),(663,107),(843,139103053545568),(853,14610298737421724516418),(911,68726255427661),(1026,1024062),(1035,5839044633),(1047,1024110),(1064,7584145470),(1067,1153060609002676412),(1085,8389492796),(1102,8389492828),(1130,6510313497),(1154,118761685827731),(1166,9445746396066469306528),(1207,138553766846531),(1209,68727060865084),(1219,53332421550112),(1221,3910984495093021786156),(1222,14647097636780345917465),(1225,62129320009766),(1237,59),(1278,1044953874766020741),(1294,8389533799),(1307,8188207183),(1361,7382687769),(1374,6107619353),(1387,5839142937),(1404,6510190624),(1428,12885327896),(1484,141303419248764),(1493,67077793480751),(1521,139103590523025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x600280010015 0x1600083cd0f31 0x4e2003c0010799 0x1401b8409079a) (w 0x414340058002 0xc450e80228013 0x1401d83cd0f22 0x126c00140058002)) (q (w 0x403c40038002 0x3600082668017 0x9da007c00101d9 0x413e40118002) (w 0x5e000827e802b 0x67200cc00104b1 0x415d401b8002 0x860008048803f))) (q (q (w 0x262a012c0011651 0x401d40278002 0xae00081508053 0x582016c00101d1) (w 0x40f6402f8002 0x6000822e8063 0x5c00d802d0019 0x1c383400d8032)) (q (w 0xb5c428401b8012 0x1400387888067 0x1aac2b880be806b 0x153c57c8475131a) (w 0x1e6446a8159130e 0x5c3c2878d0f2e 0x1c0148791005e 0x52c3c640378a5e)))) (q (q (q (w 0x14bc01b80070f0a 0x1e14116878c806f 0x14bc01b8007005e 0x21201bc0350036) (w 0xc2c0fe808d02ce 0xf8c132841b093e 0x17ac017851d0896 0xe628e823f038e)) (q (w 0xd24016800b0dd5 0x44c01c80f30152 0xf8c225851d005e 0x66a005c0070f2e) (w 0x2f8c18586eb0306 0xbc00b82650ab6 0x3405b84a10bd6 0x2c3cc8587003e))) (q (q (w 0x28743c8400d800e 0x2c00680070052 0x6c01b80050096 0x1407f8034800b) (w 0xbc0108706800b 0x1c002878d0012 0x2e03087988013 0x3600480ff0f12)) (q (w 0x2401287930221 0x1c3c68007001a 0x1fac114878e8013 0x1e3a006c0050012) (w 0x17440774017800e 0x5fc1978141120a 0x861f1844b0a2e 0x2411480450011))))) (q (q (q (q (w 0x215c16680128053 0xfc259801f0d2e 0x2e643cc80090896 0x4e00482290012) (w 0x1c7c23d89ab0411 0x201200fc4d307aa 0x1e1415b801f0056 0x4c00480210f22)) (q (w 0x842009c029001a 0x5a418a84cf123a 0x2431983e30896 0x24259801d0026) (w 0x1c00540138046 0x8f2005c0ff0416 0x760098abd1356 0x2a8a00fc2f115ad))) (q (q (w 0xf5400e40218a56 0x17bc269819901ce 0x4c0068021003e 0x26ac0bd8124803b) (w 0x7e0098aa3102e 0x2b5c00f85b107a9 0x360068013003a 0x4c005c00b0011)) (q (w 0x2411480248027 0xc4101807c803b 0x3c00a81470002 0x3400e4001800a) (w 0x1e3a006c0230026 0x3e00284b3022a 0xa02009c9930019 0x5544fe80b70066)))) (q (q (q (w 0x342c380090896 0x4405e85eb0032 0xa742f580190f32 0x161c27d81a109b2) (w 0x4c0d2831d001a 0x1c0028009001e 0xbc2b384d309fe 0x3e004800f001a)) (q (w 0xa7400780070535 0x1400b400f8012 0x1c14d80088023 0x3c006882f0ace) (w 0x17542288002800f 0xac40b480f10002 0x12c44e887b08ea 0x1f3429d878b0012))) (q (q (w 0x14007800d000e 0x31a001c00b0003 0x12cc21b8027035a 0x2eac51b800901fe) (w 0x4001853b0bde 0x6c55e89ab001a 0x444b9860112de 0x140008003001a)) (w 0xa5e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h32 h44 h47 h52 h58 h59 h60 h63 h64 h78 h91 h92 h100
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690520 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1107 85),(R u121 Z2102 121),Z3158⟩,⟨(R u100 Z186 100),(R u91 Z1393 91),Z2343,Z3555⟩,⟨(R u15 Z530 15),Z1731,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3921⟩,⟨(R u85 (R u65 Z875 65) 85),Z1905,(R Z2853 u127 127),Z4046⟩⟩,⟨⟨Z35,(R u85 Z1158 85),Z2164,Z3209⟩,⟨(R Z375 u136 136),(R u21 Z1462 21),(R u78 Z2371 78),Z3645⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1785,(R u100 Z2689 100),Z3982⟩,⟨Z932,Z1958,Z2907,Z4084⟩⟩,⟨⟨Z88,Z1217,Z2221,Z3319⟩,⟨Z455,Z1533,Z2463,Z3747⟩,⟨(R u78 Z712 78),(R u100 Z1846 100),Z2767,Z4003⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2011,(R u121 Z2934 121),Z4117⟩⟩,⟨⟨Z139,(R u121 (R u91 Z1277 91) 121),(R (R Z2299 u47 47) u173 173),Z3488⟩,⟨(R u78 Z496 78),(R u92 Z1637 92),Z2560,Z3895⟩,⟨(R u78 Z815 78),(R u100 Z1869 100),Z2803,Z4026⟩,⟨(R u85 Z1060 85),Z2052,(R u121 Z2981 121),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1111 85),Z2117,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z284 78),(R u92 (R u91 Z1425 91) 92),(R Z2354 u14 14),Z3602⟩,⟨Z547,(R u100 Z1749 100),Z2642,Z3926⟩,⟨Z897,(R u37 Z1910 37),Z2862,(R Z4068 u32 32)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1170 85),Z2168,(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z404,(R u85 Z1487 85),(R u78 Z2375 78),Z3663⟩,⟨(R u92 Z607 92),(R u100 Z1796 100),(R u37 (R u21 Z2710 21) 37),(R Z3988 u32 32)⟩,⟨Z946,(R u37 Z1970 37),Z2911,Z4088⟩⟩,⟨⟨(R u1 Z99 1),Z1226,Z2253,Z3325⟩,⟨Z469,Z1539,Z2484,Z3810⟩,⟨(R u15 Z725 15),(R u100 Z1851 100),Z2776,Z4008⟩,⟨Z1022,Z2031,(R u121 Z2938 121),Z4122⟩⟩,⟨⟨Z155,Z1305,(R u101 Z2311 101),Z3501⟩,⟨(R u78 Z502 78),Z1656,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3901⟩,⟨(R u78 Z819 78),(R u37 Z1879 37),Z2812,Z4030⟩,⟨(R u85 Z1065 85),Z2057,(R u121 (R u91 Z3040 91) 121),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1130 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z296 u69 69),(R u92 Z1432 92),Z2361,Z3632⟩,⟨(R Z560 u79 79),(R u100 Z1753 100),Z2674,Z3931⟩,⟨Z903,(R u101 Z1933 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4072 u32 32)⟩⟩,⟨⟨(R u65 Z64 65),Z1189,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3306⟩,⟨(R u1 Z415 1),Z1500,(R (R Z2434 u79 79) u127 127),Z3670⟩,⟨(R u78 Z651 78),(R u100 Z1800 100),(R u101 (R u85 Z2736 85) 101),Z3995⟩,⟨(R u91 Z971 91),(R u101 Z1985 101),(R u57 Z2926 57),Z4093⟩⟩,⟨⟨(R u1 Z104 1),Z1235,(R u100 Z2260 100),Z3359⟩,⟨Z479,(R u78 Z1545 78),Z2488,Z3817⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R u100 Z1858 100),Z2791,Z4014⟩,⟨(R u21 Z1044 21),(R u100 Z2043 100),(R u121 Z2942 121),Z4127⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3519⟩,⟨Z509,(R u37 (R u1 Z1677 1) 37),Z2589,Z3908⟩,⟨(R Z828 u79 79),(R u101 Z1891 101),(R u63 Z2823 63),Z4037⟩,⟨(R u21 Z1077 21),(R u57 Z2070 57),(R u57 Z3111 57),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1142 21),Z2155,Z3205⟩,⟨(R (R Z352 u69 69) u79 79),Z1447,Z2367,Z3639⟩,⟨Z570,Z1758,Z2680,Z3935⟩,⟨Z925,(R u101 Z1938 101),Z2889,(R Z4077 u32 32)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1203 u32 32),Z2217,(R (R Z3313 u124 124) u127 127)⟩,⟨(R u65 Z440 65),(R (R Z1524 u14 14) u32 32),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3697⟩,⟨(R u78 Z700 78),Z1810,Z2753,Z3999⟩,⟨Z990,(R u101 Z1996 101),(R u121 Z2930 121),Z4100⟩⟩,⟨⟨(R u65 Z118 65),(R u121 (R u91 Z1265 91) 121),(R Z2272 u124 124),Z3417⟩,⟨Z489,(R u63 (R u15 Z1569 15) 63),Z2537,Z3825⟩,⟨(R u15 Z784 15),(R u100 Z1865 100),Z2795,Z4021⟩,⟨(R u21 Z1049 21),(R u100 Z2048 100),(R u121 Z2977 121),Z4133⟩⟩,⟨⟨(R u100 Z180 100),(R u92 (R u91 Z1370 91) 92),Z2332,Z3525⟩,⟨(R u15 Z517 15),(R u101 (R u65 Z1703 65) 101),Z2593,Z3913⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1896 101),Z2838,Z4042⟩,⟨(R u21 Z1083 21),Z2086,(R u121 Z3137 121),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1108 85),(R u121 Z2106 121),Z3167⟩,⟨(R u100 Z187 100),(R u92 (R u91 Z1421 91) 92),Z2346,Z3557⟩,⟨(R u91 Z541 91),Z1732,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3922⟩,⟨Z883,(R u37 Z1906 37),(R Z2856 u127 127),Z4048⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1159 85),Z2165,Z3210⟩,⟨Z400,(R Z1470 u157 157),Z2372,Z3649⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1786 u36 36),(R u100 Z2692 100),Z3983⟩,⟨Z933,(R u37 Z1959 37),Z2908,Z4085⟩⟩,⟨⟨(R u1 Z90 1),Z1221,Z2222,Z3321⟩,⟨Z459,(R u78 Z1536 78),Z2480,Z3749⟩,⟨(R u78 Z719 78),(R u100 Z1847 100),Z2768,Z4004⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2019,(R u121 Z2935 121),Z4118⟩⟩,⟨⟨Z141,(R u121 Z1280 121),(R u101 Z2304 101),Z3491⟩,⟨(R u78 Z498 78),(R u92 Z1643 92),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3898⟩,⟨(R u78 Z816 78),(R u100 Z1870 100),Z2804,Z4027⟩,⟨(R u85 Z1061 85),(R u100 Z2054 100),(R u121 Z2982 121),Z4139⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1112 85),Z2124,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z287 78),(R u92 (R u91 Z1426 91) 92),Z2356,Z3603⟩,⟨(R u91 Z548 91),(R u100 Z1750 100),Z2644,Z3927⟩,⟨Z898,(R u37 Z1911 37),Z2863,(R Z4069 u32 32)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1171 85),Z2169,(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z405,(R u85 Z1490 85),Z2409,Z3665⟩,⟨Z613,(R u100 Z1797 100),(R u37 (R u21 Z2716 21) 37),Z3989⟩,⟨(R Z957 u27 27),(R u37 Z1971 37),(R u57 Z2923 57),Z4089⟩⟩,⟨⟨(R u1 Z101 1),Z1227,(R u100 Z2254 100),Z3327⟩,⟨Z473,(R u78 Z1540 78),Z2485,Z3811⟩,⟨(R u15 Z727 15),(R u100 Z1852 100),Z2777,Z4009⟩,⟨(R u92 Z1026 92),(R Z2033 u36 36),(R u121 Z2939 121),Z4124⟩⟩,⟨⟨Z158,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3505⟩,⟨(R u78 Z503 78),Z1659,Z2574,(R Z3903 u32 32)⟩,⟨Z820,(R u37 (R Z1888 u5 5) 37),Z2813,Z4032⟩,⟨(R u85 Z1066 85),Z2061,(R u121 (R u91 Z3041 91) 121),Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1131 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3192⟩,⟨(R u15 Z305 15),(R u92 Z1434 92),(R u78 Z2362 78),Z3633⟩,⟨Z565,(R u100 Z1754 100),(R u100 Z2676 100),Z3932⟩,⟨Z906,(R u101 Z1934 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4073 u32 32)⟩⟩,⟨⟨(R u65 Z65 65),Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3310⟩,⟨(R u1 Z420 1),Z1507,Z2435,Z3689⟩,⟨(R u78 Z654 78),(R u100 Z1801 100),(R u101 (R u85 Z2742 85) 101),Z3996⟩,⟨(R u91 Z980 91),(R u101 Z1986 101),(R u57 Z2927 57),Z4095⟩⟩,⟨⟨(R Z113 u131 131),(R u57 Z1242 57),Z2262,Z3376⟩,⟨(R Z481 u14 14),(R u78 Z1546 78),(R u57 Z2490 57),Z3818⟩,⟨(R (R (R u15 Z748 15) u47 47) u143 143),(R u100 Z1859 100),Z2792,Z4017⟩,⟨(R u21 Z1045 21),(R u100 Z2044 100),(R u121 Z2943 121),Z4128⟩⟩,⟨⟨(R u100 Z176 100),(R u92 Z1325 92),Z2325,Z3521⟩,⟨Z512,(R u37 (R u1 Z1678 1) 37),Z2590,Z3909⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),(R u63 Z2824 63),Z4039⟩,⟨(R u21 Z1078 21),(R u57 Z2074 57),(R u57 Z3112 57),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1143 21),Z2156,Z3206⟩,⟨Z353,(R u21 Z1449 21),(R u78 Z2368 78),Z3641⟩,⟨Z576,Z1763,(R u100 Z2683 100),Z3936⟩,⟨Z927,(R u101 Z1939 101),Z2896,Z4081⟩⟩,⟨⟨(R u65 Z70 65),(R Z1206 u32 32),Z2218,(R (R Z3315 u124 124) u127 127)⟩,⟨(R u65 Z443 65),Z1527,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3742⟩,⟨(R u78 Z701 78),Z1811,Z2764,Z4000⟩,⟨Z992,(R u101 Z1997 101),(R u121 Z2931 121),Z4114⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1268 121),Z2276,Z3445⟩,⟨(R u78 Z491 78),(R u63 (R u15 Z1573 15) 63),Z2541,Z3854⟩,⟨(R u15 Z786 15),(R u100 Z1866 100),Z2796,Z4023⟩,⟨(R u21 Z1050 21),(R u100 Z2049 100),(R u121 Z2978 121),Z4134⟩⟩,⟨⟨(R u100 Z182 100),(R u92 (R u91 Z1372 91) 92),Z2335,Z3545⟩,⟨(R u15 Z519 15),(R u101 (R u65 Z1704 65) 101),Z2594,Z3914⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),Z2839,Z4043⟩,⟨(R u21 Z1085 21),(R u121 Z2093 121),(R u121 Z3138 121),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1109 85),(R u121 Z2109 121),Z3168⟩,⟨Z188,(R u92 (R u91 Z1422 91) 92),(R Z2351 u14 14),Z3598⟩,⟨Z542,(R Z1734 u36 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3923⟩,⟨Z894,(R u37 Z1907 37),(R Z2858 u127 127),(R Z4065 u32 32)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1166 85),Z2166,(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z401,(R u85 Z1475 85),(R u78 Z2373 78),Z3651⟩,⟨(R u92 Z603 92),(R Z1787 u36 36),(R Z2695 u124 124),Z3984⟩,⟨Z936,(R u37 Z1961 37),Z2909,Z4086⟩⟩,⟨⟨(R u1 Z91 1),Z1222,Z2250,Z3322⟩,⟨Z462,Z1537,Z2482,Z3756⟩,⟨(R u78 Z720 78),(R u100 Z1848 100),Z2770,Z4005⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2020,(R u121 Z2936 121),Z4119⟩⟩,⟨⟨Z146,Z1288,(R u101 Z2307 101),Z3495⟩,⟨Z500,(R u92 Z1650 92),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3899⟩,⟨(R u78 Z817 78),(R u37 Z1873 37),Z2806,Z4028⟩,⟨(R u85 Z1062 85),(R u100 Z2055 100),(R Z2998 u124 124),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1128,Z2135,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z288 78),(R u92 (R u91 Z1428 91) 92),Z2358,Z3604⟩,⟨(R u91 Z554 91),(R u100 Z1751 100),Z2645,Z3929⟩,⟨Z899,(R u37 Z1913 37),Z2869,(R Z4070 u32 32)⟩⟩,⟨⟨(R u65 Z62 65),Z1180,Z2170,Z3304⟩,⟨(R u1 Z408 1),(R u85 Z1493 85),Z2413,Z3666⟩,⟨(R (R Z643 u5 5) u14 14),(R u100 Z1798 100),(R u37 (R u21 Z2719 21) 37),Z3991⟩,⟨(R Z962 u27 27),(R u37 Z1974 37),(R u57 Z2924 57),Z4090⟩⟩,⟨⟨(R u1 Z102 1),Z1228,Z2256,Z3328⟩,⟨Z474,Z1541,Z2486,Z3813⟩,⟨(R u15 Z730 15),(R u100 Z1853 100),Z2778,Z4010⟩,⟨(R u92 Z1030 92),(R Z2034 u36 36),(R u121 Z2940 121),Z4125⟩⟩,⟨⟨(R Z163 u36 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3506⟩,⟨(R u78 Z504 78),(R u37 (R u1 Z1666 1) 37),Z2586,Z3905⟩,⟨Z822,(R u101 Z1889 101),(R u63 Z2814 63),(R Z4035 u32 32)⟩,⟨(R u85 Z1068 85),Z2064,Z3105,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1133 21),(R (R Z2142 u58 58) u170 170),Z3193⟩,⟨Z332,(R u92 Z1437 92),(R u78 Z2365 78),Z3635⟩,⟨Z566,Z1755,Z2677,Z3933⟩,⟨Z922,(R u101 Z1936 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4074 u32 32)⟩⟩,⟨⟨(R u65 Z67 65),Z1195,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R (R Z3311 u124 124) u127 127)⟩,⟨(R u1 Z421 1),Z1518,Z2450,Z3690⟩,⟨(R (R Z670 u69 69) u79 79),Z1808,(R u101 (R u85 Z2745 85) 101),Z3997⟩,⟨(R u91 Z982 91),(R u101 Z1987 101),(R u57 Z2928 57),Z4096⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),(R u100 Z2264 100),Z3412⟩,⟨(R Z484 u14 14),Z1548,Z2511,Z3820⟩,⟨Z777,(R u100 Z1861 100),Z2793,(R Z4019 u32 32)⟩,⟨(R u21 Z1046 21),Z2045,(R u121 Z2944 121),Z4129⟩⟩,⟨⟨(R u100 Z177 100),(R u92 Z1328 92),Z2329,Z3522⟩,⟨(R u15 Z513 15),(R u101 (R u65 Z1692 65) 101),Z2591,Z3910⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),(R u63 Z2826 63),Z4040⟩,⟨(R u21 Z1080 21),(R u57 Z2076 57),(R u63 (R u57 Z3117 57) 63),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1144 21),Z2159,Z3207⟩,⟨Z372,(R u21 Z1456 21),Z2369,Z3642⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1765,(R u100 Z2685 100),Z3938⟩,⟨Z929,(R u101 Z1941 101),Z2903,Z4082⟩⟩,⟨⟨(R u65 Z71 65),Z1215,Z2219,Z3317⟩,⟨(R u65 Z447 65),(R u78 Z1529 78),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3745⟩,⟨(R u78 Z705 78),Z1817,Z2765,Z4001⟩,⟨Z1001,(R u101 Z1998 101),(R u121 Z2932 121),Z4115⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),(R u37 Z2281 37),Z3446⟩,⟨(R u78 Z492 78),(R u91 Z1580 91),Z2548,Z3866⟩,⟨Z795,(R u100 Z1867 100),Z2797,Z4024⟩,⟨(R u21 Z1053 21),(R u100 Z2050 100),(R u121 Z2979 121),Z4135⟩⟩,⟨⟨(R u100 Z183 100),(R u92 (R u91 Z1373 91) 92),Z2340,Z3546⟩,⟨Z521,Z1712,Z2613,Z3916⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1901 101),Z2842,Z4044⟩,⟨(R u85 Z1103 85),(R u121 Z2096 121),(R u121 Z3150 121),Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1110 85),Z2112,Z3178⟩,⟨(R (R Z272 u5 5) u14 14),(R u92 (R u91 Z1423 91) 92),(R Z2353 u14 14),Z3601⟩,⟨(R u91 Z546 91),(R Z1735 u36 36),Z2641,(R Z3925 u32 32)⟩,⟨Z896,(R u37 Z1908 37),Z2859,(R Z4066 u32 32)⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1168 85),Z2167,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z402,(R u85 Z1481 85),(R u78 Z2374 78),Z3661⟩,⟨(R u92 Z605 92),(R Z1788 u36 36),Z2700,(R Z3987 u32 32)⟩,⟨Z943,(R u37 Z1962 37),Z2910,Z4087⟩⟩,⟨⟨(R u1 Z92 1),Z1223,(R u100 Z2251 100),Z3323⟩,⟨Z463,(R u78 Z1538 78),Z2483,Z3769⟩,⟨(R u78 Z723 78),(R u100 Z1850 100),Z2771,Z4007⟩,⟨(R u92 Z1017 92),Z2025,(R u121 Z2937 121),Z4120⟩⟩,⟨⟨Z149,Z1294,(R u101 Z2310 101),Z3500⟩,⟨Z501,(R u92 Z1651 92),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3900⟩,⟨(R u78 Z818 78),(R u37 Z1875 37),(R u63 Z2811 63),Z4029⟩,⟨(R u85 Z1064 85),(R u100 Z2056 100),(R u121 Z3039 121),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u78 Z291 78),(R u92 Z1431 92),(R u78 Z2359 78),Z3613⟩,⟨(R u91 Z558 91),(R u100 Z1752 100),Z2646,Z3930⟩,⟨Z901,(R u101 Z1932 101),Z2875,(R Z4071 u32 32)⟩⟩,⟨⟨(R u65 Z63 65),Z1182,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3305⟩,⟨(R u1 Z414 1),Z1496,(R (R Z2432 u79 79) u127 127),Z3668⟩,⟨(R u78 Z650 78),(R u100 Z1799 100),(R u37 (R u21 Z2720 21) 37),Z3992⟩,⟨Z969,(R (R Z1983 u47 47) u167 167),(R u57 Z2925 57),Z4092⟩⟩,⟨⟨(R u1 Z103 1),Z1231,(R u100 Z2258 100),Z3351⟩,⟨Z475,(R u78 Z1542 78),Z2487,Z3816⟩,⟨(R u15 Z736 15),(R u100 Z1855 100),Z2790,Z4013⟩,⟨Z1038,(R u100 Z2042 100),(R u121 Z2941 121),Z4126⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3517⟩,⟨Z505,(R u37 (R u1 Z1672 1) 37),Z2588,Z3907⟩,⟨Z823,(R u101 Z1890 101),(R u63 Z2815 63),Z4036⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2067 57),(R u63 (R u57 Z3106 57) 63),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1140 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3199⟩,⟨(R (R Z348 u69 69) u79 79),(R (R u92 Z1446 92) u124 124),Z2366,Z3637⟩,⟨Z567,Z1757,(R u100 Z2679 100),Z3934⟩,⟨Z924,(R u101 Z1937 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4075 u32 32)⟩⟩,⟨⟨(R u65 Z68 65),Z1201,Z2201,(R (R Z3312 u124 124) u127 127)⟩,⟨(R u65 Z434 65),(R (R Z1521 u14 14) u32 32),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3691⟩,⟨(R u78 Z698 78),Z1809,(R u101 (R u85 Z2746 85) 101),Z3998⟩,⟨Z989,(R u101 Z1995 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4099⟩⟩,⟨⟨(R u65 Z117 65),(R Z1256 u27 27),(R u100 Z2267 100),Z3415⟩,⟨(R u78 Z486 78),Z1553,(R u121 Z2516 121),Z3823⟩,⟨(R u15 Z782 15),(R u100 Z1864 100),Z2794,Z4020⟩,⟨(R u21 Z1048 21),Z2046,(R u121 Z2945 121),Z4131⟩⟩,⟨⟨Z178,Z1339,Z2330,Z3524⟩,⟨Z516,(R u101 (R u65 Z1698 65) 101),Z2592,Z3911⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1895 101),Z2829,Z4041⟩,⟨(R u21 Z1081 21),(R u57 Z2080 57),(R u63 (R u57 Z3118 57) 63),Z4154⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1156 85),Z2163,Z3208⟩,⟨Z373,(R u21 Z1458 21),(R u78 Z2370 78),Z3644⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1782,Z2686,Z3981⟩,⟨Z930,Z1957,Z2906,Z4083⟩⟩,⟨⟨Z87,Z1216,Z2220,Z3318⟩,⟨(R u65 Z450 65),Z1530,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u78 Z708 78),(R u100 Z1845 100),Z2766,Z4002⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z2000 101),(R u121 Z2933 121),Z4116⟩⟩,⟨⟨(R u65 Z130 65),(R u121 (R u91 Z1274 91) 121),(R u37 Z2284 37),Z3449⟩,⟨Z495,(R u91 Z1584 91),Z2551,Z3868⟩,⟨(R u78 Z814 78),(R u100 Z1868 100),Z2802,Z4025⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2051,(R u121 Z2980 121),Z4136⟩⟩,⟨⟨(R u100 Z185 100),(R u92 (R u91 Z1375 91) 92),Z2341,Z3548⟩,⟨(R u15 Z525 15),Z1729,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3920⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R Z1904 u69 69) 101),Z2851,Z4045⟩,⟨(R u85 Z1106 85),(R u121 Z2100 121),(R Z3155 u127 127),Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
