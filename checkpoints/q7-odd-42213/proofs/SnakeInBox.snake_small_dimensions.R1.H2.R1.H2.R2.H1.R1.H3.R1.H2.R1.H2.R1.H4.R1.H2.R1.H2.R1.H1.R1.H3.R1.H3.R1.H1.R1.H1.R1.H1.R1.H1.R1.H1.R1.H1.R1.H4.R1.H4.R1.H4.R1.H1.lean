import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 128104447402121) (lf 5839151123) (lf 3187075)) (node (lf 918828892453707908) (lf 11879653521) (lf 53332690001951) (lf 3162467)) (node (lf 14429642899) (lf 34638576148511) (lf 8781695141208057757862) (lf 1597603)) (node (lf 1859747) (lf 57179973926980) (lf 7315726385) (lf 16644595832))) (node (node (lf 873787397950718084) (lf 1433763) (lf 52232641372183) (lf 3162391)) (node (lf 936845489248239752) (lf 1482805) (lf 122610245099679) (lf 100065222246416)) (node (lf 10067542152) (lf 105015911309471) (lf 860261) (lf 1335422)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 2007219) (lf 136353804124246))) (node (node (lf 1543577607) (lf 15906218125) (lf 6376104027) (lf 3309861)) (node (lf 29139004465157) (lf 279253966913847318) (lf 17248821457) (lf 13087506460)) (node (lf 414348759850500108) (lf 1613893) (lf 1925227) (lf 13087703092)) (node (lf 88858040197222780681601030) (lf 7449747535) (lf 16712130743) (lf 15436071014))) (node (node (lf 2751537159) (lf 12819226767) (lf 6510321749) (lf 3244351)) (node (lf 14295670933) (lf 1564859) (lf 9003074085041038983332) (lf 117658348077086)) (node (lf 999903581552459918) (lf 6912860231) (lf 7315693613) (lf 12214689846)) (node (lf 1384489) (lf 6510223439) (lf 8255283293) (lf 1384489)))) (node (node (node (lf 286727) (lf 1044928033423917192) (lf 8043744303020015894674) (lf 3260675)) (node (lf 113810124972175) (lf 3959857203) (lf 69825364451415) (lf 3211631)) (node (lf 12282159239) (lf 69823216672815) (lf 1908841) (lf 14362632278)) (node (lf 55528894308389) (lf 745549) (lf 60480119504944) (lf 123159530176596))) (node (node (lf 4630585349) (lf 1417261) (lf 51682885550102) (lf 3326231)) (node (lf 5570207763) (lf 252230719546621972) (lf 1843297) (lf 123154966773776)) (node (lf 10404368998033204142098) (lf 17248542897) (lf 7047258153) (lf 13087604776)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 2023603) (lf 15033262176))) (node (node (lf 2617434119) (lf 3288719375) (lf 8255168603) (lf 3309863)) (node (lf 10182836931262867980292) (lf 855784546461073558) (lf 15504023779) (lf 125354795368476)) (node (lf 34636831121435) (lf 6778691653) (lf 1007723) (lf 125356405981236)) (node (lf 96218610196615) (lf 7449862223) (lf 2039929) (lf 1925246))) (node (node (lf 9731907719) (lf 1450033) (lf 6241820749) (lf 3178821)) (node (lf 1237015) (lf 12819325083) (lf 56631493189671) (lf 10604077086)) (node (lf 53328528793617) (lf 6912794631) (lf 7449927759) (lf 14227767363)) (node (lf 31339370061863) (lf 794705) (lf 8188166236) (lf 31339370061863)))) (node (node (node (lf 1204357) (lf 483375) (lf 50583239802948) (lf 3350935)) (node (lf 927837190414786694) (lf 92484965266054652776169490) (lf 52232641437727) (lf 3252619)) (node (lf 118209782145171) (lf 11732696719070832541726) (lf 57731273498665) (lf 15436374118)) (node (lf 88255274378863047984037892) (lf 1679555) (lf 1007667) (lf 15772319828))) (node (node (lf 11074084997) (lf 11879686309) (lf 15101255893) (lf 3211553)) (node (lf 14161207443) (lf 1098977826827436180) (lf 53332555735073) (lf 136349106503696)) (node (lf 102815008792731) (lf 565315) (lf 8121032745) (lf 125355600674856)) (node (lf 30239724216359) (lf 7315496973) (lf 1728691) (lf 126459138850916))) (node (node (lf 13355786375) (lf 7449468967) (lf 14967070875) (lf 3244331)) (node (lf 14295408787) (lf 1107989974220062870) (lf 486445941139456036) (lf 136349911810076)) (node (lf 52229017165847) (lf 55531042021381) (lf 2056427) (lf 136351522422836)) (node (lf 127004935774343) (lf 14966972615) (lf 2056315) (lf 127004935774343))) (node (node (lf 11342520453) (lf 26941055115281) (lf 123709890863261) (lf 3162443)) (node (lf 30238650327047) (lf 1532085) (lf 468430992672604198) (lf 11274616867)) (node (lf 1335331) (lf 127008023109831) (lf 69826438291535) (lf 15033172035)) (node (lf 3837174995301750325284) (lf 123709085573265) (lf 69826438225983) (lf 3837174995301750325284)))) (node (node (node (lf 1335431) (lf 1433773) (lf 14832804037) (lf 3178773)) (node (lf 792713258540826760) (lf 12550856883) (lf 105785658228184424664121374) (lf 86871082516496)) (node (lf 7896026205551422750854) (lf 12819325087) (lf 8121032807) (lf 1925283)) (node (lf 125905692598437) (lf 1794255) (lf 67076786634802) (lf 125358687682646))) (node (node (lf 13221666949) (lf 11611185293) (lf 1843413) (lf 3178789)) (node (lf 1220629) (lf 34638307581975) (lf 53332622835744) (lf 10940022812)) (node (lf 981886983818403986) (lf 1614019) (lf 136904835899561) (lf 136350717116456)) (node (lf 56628540153895) (lf 15906611405) (lf 16443547861) (lf 15301853284))) (node (node (lf 13355901063) (lf 12819243183) (lf 6241869909) (lf 3178801)) (node (lf 12147990677) (lf 66524279136297) (lf 9003074085041039229092) (lf 98966650126366)) (node (lf 87421577519247) (lf 954875284410613892) (lf 893005) (lf 117659958689846)) (node (lf 127005875298439) (lf 16040714383) (lf 8523833435) (lf 127005875298439))) (node (node (lf 9887797121271134789636) (lf 11879702697) (lf 69825498701915) (lf 3342667)) (node (lf 10256632915856606773254) (lf 1482909) (lf 127008828350631) (lf 12214255651)) (node (lf 811043) (lf 5436399685) (lf 131407344681134) (lf 1925187)) (node (lf 3837174995301750308872) (lf 5839167571) (lf 69826371108926) (lf 3837174995301750308872))))) (node (node (node (node (lf 155653) (lf 128104984289445) (lf 14430150867) (lf 3195139)) (node (lf 1171471) (lf 797232803100295312) (lf 69825498701903) (lf 3228003)) (node (lf 10671546503) (lf 69823216705591) (lf 9076843046387410583718) (lf 14227767331)) (node (lf 1351717) (lf 57179302821896) (lf 7315529777) (lf 1032259))) (node (node (lf 1089541) (lf 1925295) (lf 51682885648454) (lf 3211543)) (node (lf 1204243) (lf 29140480991253) (lf 122609976598687) (lf 13087408144)) (node (lf 1269787) (lf 105015642808479) (lf 7047258153) (lf 98967321215016)) (node (lf 125906229502117) (lf 1679437) (lf 2056439) (lf 14362329174))) (node (node (lf 2617319431) (lf 1433647) (lf 6241869907) (lf 3326245)) (node (lf 46731190509573) (lf 105015642841255) (lf 1153045214564942032) (lf 116558702215196)) (node (lf 10537312397) (lf 5704884293) (lf 893035) (lf 116560312827956)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 16577781975) (lf 16643981419))) (node (node (lf 2751537157) (lf 16040583343) (lf 53332555767837) (lf 3277119)) (node (lf 117110136348821) (lf 1532059) (lf 1892455) (lf 123155906297886)) (node (lf 999903581552427150) (lf 5302181895) (lf 130307833036972) (lf 15772074038)) (node (lf 26940786663461) (lf 6510223437) (lf 8188166236) (lf 26940786663461)))) (node (node (node (lf 286739) (lf 1044931881915957384) (lf 1744981) (lf 3293443)) (node (lf 96217938911367) (lf 3557187603) (lf 52232909938719) (lf 3285391)) (node (lf 14429642887) (lf 69823216672799) (lf 7047274597) (lf 15033172003)) (node (lf 55528088969221) (lf 876635) (lf 59380607877168) (lf 125358553464916))) (node (node (lf 2483200005) (lf 3288703013) (lf 14430036119) (lf 3244315)) (node (lf 1812127763) (lf 29140413874196) (lf 53332690051153) (lf 125353990062096)) (node (lf 10404369013426366930962) (lf 2105521) (lf 991337) (lf 116559507521576)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 2056371) (lf 15772418144))) (node (node (lf 4764917767) (lf 7449485359) (lf 8255135771) (lf 3326247)) (node (lf 10182981046450943836164) (lf 1107989974220161190) (lf 1876069) (lf 126454307012636)) (node (lf 52229017165851) (lf 5704818693) (lf 1941739) (lf 126455917625396)) (node (lf 127005338443943) (lf 7449731087) (lf 17249018101) (lf 16644030584))) (node (node (lf 11342520455) (lf 26941189333009) (lf 51132995575837) (lf 3227973)) (node (lf 30238650327059) (lf 16845889723) (lf 61029808136231) (lf 15771877406)) (node (lf 53328528777233) (lf 56630687948871) (lf 7449927727) (lf 14228676692)) (node (lf 31339370061861) (lf 6510223377) (lf 884828) (lf 31339370061861)))) (node (node (node (lf 1335429) (lf 876591) (lf 50583239802900) (lf 3260681)) (node (lf 1187857) (lf 12282405043) (lf 69825364418591) (lf 3187075)) (node (lf 100615985488007) (lf 11732696719070832476190) (lf 8121032807) (lf 876579)) (node (lf 88255274414894044026257412) (lf 1794253) (lf 811091) (lf 136353669906516))) (node (node (lf 13221568645) (lf 1450157) (lf 1761493) (lf 3244321)) (node (lf 12013756563) (lf 1499191) (lf 53332622934096) (lf 9664708624)) (node (lf 120407194837147) (lf 581699) (lf 136904835916005) (lf 126455112319016)) (node (lf 25841275035655) (lf 14027432077) (lf 9224480056518695862450) (lf 15301697636))) (node (node (lf 11208351879) (lf 7449600047) (lf 1810525) (lf 3260715)) (node (lf 117108525670547) (lf 9076653868811560468630) (lf 468429893160960036) (lf 10470015004)) (node (lf 52231030448159) (lf 97926681115943859833552900) (lf 1941613) (lf 12080627764)) (node (lf 100617059360903) (lf 16040714439) (lf 1040507) (lf 100617059360903))) (node (node (lf 11342585993) (lf 3288703017) (lf 1008927827197264028) (lf 3195211)) (node (lf 47830836371463) (lf 1532061) (lf 495453140528185382) (lf 11275624488)) (node (lf 303139) (lf 127008023044231) (lf 69826438291503) (lf 15033983072)) (node (lf 3837138962656239321096) (lf 123709085556881) (lf 69827176546398) (lf 3837138962656239321096)))) (node (node (node (lf 1597575) (lf 1417379) (lf 9003002017000365523092) (lf 3227925)) (node (lf 936828446616682632) (lf 12282388627) (lf 105785658223678075989245982) (lf 10939924496)) (node (lf 1237141) (lf 12819292335) (lf 66527500754985) (lf 16643981347)) (node (lf 99517145063557) (lf 1925327) (lf 2023669) (lf 126458199326806))) (node (node (lf 13221798021) (lf 15906218149) (lf 2040021) (lf 3195173)) (node (lf 29139004465171) (lf 279253966913945638) (lf 53332488618016) (lf 92369446043676)) (node (lf 1286173) (lf 1630403) (lf 136355080093924) (lf 11275321384)) (node (lf 56627600613383) (lf 15906480269) (lf 16443547829) (lf 15435915366))) (node (node (lf 13356032135) (lf 12819226791) (lf 51133398294557) (lf 3277107)) (node (lf 14295474325) (lf 66524279119913) (lf 8707908163813707907236) (lf 100066161770526)) (node (lf 855771350710796430) (lf 1026932878448541828) (lf 892973) (lf 123157516910646)) (node (lf 6715398561535624495238) (lf 1712209) (lf 8523833403) (lf 6715398561535624495238))) (node (node (lf 86321394720901) (lf 11879702673) (lf 53332690034719) (lf 3211615)) (node (lf 10256777031044682629126) (lf 1417373) (lf 131407143297191) (lf 12215148598)) (node (lf 1351843) (lf 4765294601) (lf 7449976937) (lf 1597547)) (node (lf 97318121824421) (lf 6107603027) (lf 17249018081) (lf 97318121824421))))) (node (node (node (node (lf 286725) (lf 792726454291169416) (lf 14295916691) (lf 3227907)) (node (lf 87420906365063) (lf 1466419) (lf 53332689936415) (lf 3309923)) (node (lf 12282224791) (lf 69823216705567) (lf 9076870068535266164902) (lf 14228414548)) (node (lf 29140078370853) (lf 57179973926920) (lf 60480388137040) (lf 1597566))) (node (node (lf 1409359877) (lf 1532067) (lf 51682885648406) (lf 3277079)) (node (lf 1543675923) (lf 30789882757156) (lf 1008928926708973774) (lf 116557896908816)) (node (lf 17044376608787) (lf 1564849) (lf 8121032805) (lf 100066832859176)) (node (lf 125905692565637) (lf 5436448837) (lf 2023651) (lf 125359358771296))) (node (node (lf 4764803079) (lf 3288719399) (lf 8255152219) (lf 3211559)) (node (lf 46732801187861) (lf 100617327796375) (lf 6913040483) (lf 117658213859356)) (node (lf 990878240020267148) (lf 6778626117) (lf 909419) (lf 117659824472116)) (node (lf 88859811120685952352403462) (lf 7449731143) (lf 16577781943) (lf 16644923512))) (node (node (lf 2751602697) (lf 16040452239) (lf 6510321741) (lf 3309887)) (node (lf 117110136283269) (lf 2056379) (lf 61029808365639) (lf 125354929586206)) (node (lf 18144022470673) (lf 6912925767) (lf 1957999) (lf 136351656640566)) (node (lf 31338833174565) (lf 663629) (lf 999532) (lf 31338833174565)))) (node (node (node (lf 9518817198302440767492) (lf 1044931881915941000) (lf 51132995624981) (lf 3318163)) (node (lf 113810124955783) (lf 3959873587) (lf 69825364451359) (lf 3309935)) (node (lf 14429905047) (lf 69823216607263) (lf 66527500755045) (lf 15033720928)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 1007715) (lf 126458065109076))) (node (node (lf 4630683653) (lf 7315267629) (lf 122609976533143) (lf 3326235)) (node (lf 3422740499) (lf 30789882642452) (lf 53332690051105) (lf 126453501706256)) (node (lf 10404369013426501148690) (lf 17181425840) (lf 8121032745) (lf 117659019165736)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 1859795) (lf 136354475212896))) (node (node (lf 4765048839) (lf 4228243495) (lf 4501428942933745877018) (lf 3162411)) (node (lf 10537312403) (lf 1107989974220161174) (lf 59930162520133) (lf 10469859356)) (node (lf 18144022421519) (lf 6778560517) (lf 1958123) (lf 12080472116)) (node (lf 100616656707719) (lf 4058707078566841466894) (lf 17249018089) (lf 100616656707719))) (node (node (lf 9731907717) (lf 3288719401) (lf 6241820701) (lf 3342661)) (node (lf 47830836371475) (lf 12550824091) (lf 495453140528414790) (lf 136350046027806)) (node (lf 1297054836638056464) (lf 56630687883271) (lf 8523735119) (lf 14362001475)) (node (lf 26940786647049) (lf 663569) (lf 69827243663455) (lf 26940786647049)))) (node (node (node (lf 1597573) (lf 876603) (lf 46734747664404) (lf 3244301)) (node (lf 26940249612297) (lf 12550840499) (lf 69825364353055) (lf 3219847)) (node (lf 118209782210711) (lf 11732696719070564040734) (lf 860263) (lf 1925155)) (node (lf 99517413531813) (lf 1925325) (lf 811059) (lf 14228111444))) (node (node (lf 11074117765) (lf 15906250925) (lf 1843415) (lf 3293473)) (node (lf 14161240211) (lf 34638307680279) (lf 53332622934048) (lf 86871887822876)) (node (lf 102814874558611) (lf 680003) (lf 128108608659625) (lf 11275165736)) (node (lf 56628003282983) (lf 15906480325) (lf 16712114405) (lf 15772450916))) (node (node (lf 13355835527) (lf 4058562945784431820814) (lf 53332555817045) (lf 3309867)) (node (lf 117110136283283) (lf 31339772813353) (lf 486445941139210276) (lf 10940039198)) (node (lf 2287540397372235497486) (lf 125907840311429) (lf 893029) (lf 13087719478)) (node (lf 127005875364007) (lf 13893165199) (lf 1007707) (lf 127005875364007))) (node (node (lf 756683911430455428) (lf 3288670225) (lf 1826911) (lf 3244363)) (node (lf 47832447049751) (lf 12550840477) (lf 135805324288167) (lf 12080021539)) (node (lf 319523) (lf 963883583311200390) (lf 110621361574202983892762670) (lf 15302418532)) (node (lf 3837174991453258285064) (lf 123159329751244) (lf 69827176546366) (lf 3837174991453258285064)))) (node (node (node (lf 1335443) (lf 1532077) (lf 1761367) (lf 3277077)) (node (lf 936845489248256140) (lf 12550824083) (lf 123710025195679) (lf 92368640737296)) (node (lf 1237129) (lf 12819292319) (lf 7047274537) (lf 16644333688)) (node (lf 125906229469349) (lf 1794243) (lf 2007267) (lf 14362173526))) (node (node (lf 7231862348606289805445) (lf 1417357) (lf 2040033) (lf 3227941)) (node (lf 46731190509587) (lf 279253966913945622) (lf 17248821471) (lf 98966515908636)) (node (lf 51129237069845) (lf 1728707) (lf 136355080093864) (lf 100067638165556)) (node (lf 56628540203047) (lf 5436465223) (lf 16443416757) (lf 15772467302))) (node (node (lf 1122313) (lf 11745419407) (lf 6241869853) (lf 3309875)) (node (lf 12147925125) (lf 4228341811) (lf 9003056068993060733092) (lf 13087522846)) (node (lf 999886538786652302) (lf 1630279) (lf 7315497005) (lf 125356540198966)) (node (lf 8486285992611741450374) (lf 6510223439) (lf 8255135803) (lf 8486285992611741450374))) (node (node (lf 95118293082253) (lf 11879686313) (lf 53332690001999) (lf 3318163)) (node (lf 10671546515) (lf 12148121757) (lf 9076870068535266394310) (lf 548899)) (node (lf 1368227) (lf 5436399625) (lf 7449976913) (lf 1925315)) (node (lf 92919941079177) (lf 5704933395) (lf 17249009888) (lf 92919941079177))))) (node (node (node (node (lf 155655) (lf 1044931881915957412) (lf 14430134419) (lf 3252619)) (node (lf 96217938927759) (lf 3691421747) (lf 69825498701855) (lf 3342691)) (node (lf 14429708439) (lf 34638307647519) (lf 9076870067985174806694) (lf 14362001443)) (node (lf 29139809902597) (lf 57179973910536) (lf 60480388137008) (lf 117661971955796))) (node (node (lf 2483101701) (lf 1053944579064430754) (lf 47834259308566) (lf 3293463)) (node (lf 3422724115) (lf 30789882757140) (lf 1008928926708908190) (lf 117657408552976)) (node (lf 32437673631771) (lf 2105535) (lf 66527500738601) (lf 11274838056)) (node (lf 125906229436549) (lf 6241787981) (lf 2023635) (lf 126458870415456))) (node (node (lf 4764852231) (lf 4228259887) (lf 6376087635) (lf 3227943)) (node (lf 46732801122309) (lf 135801968320663) (lf 106993846205060452603936802) (lf 123155772080156)) (node (lf 1302559) (lf 5167947781) (lf 876643) (lf 123157382692916)) (node (lf 100617059377319) (lf 5302181903) (lf 16577650871) (lf 1032299))) (node (node (lf 9740061023700435124228) (lf 8781505959783715618958) (lf 6510321693) (lf 3350935)) (node (lf 7822230220957683957892) (lf 12819325107) (lf 61029808365607) (lf 126454441230366)) (node (lf 53328528793629) (lf 5839052807) (lf 8523735143) (lf 12214845494)) (node (lf 22542605918217) (lf 6510223437) (lf 999516) (lf 22542605918217)))) (node (node (node (lf 1106053) (lf 385069) (lf 51132995510293) (lf 3326211)) (node (lf 113811198828687) (lf 3691405331) (lf 69825364418639) (lf 3342703)) (node (lf 100615985488019) (lf 11732412989545260630046) (lf 7047274597) (lf 15302156388)) (node (lf 55528894275589) (lf 1695949) (lf 1007699) (lf 14227955796))) (node (node (lf 4630814725) (lf 7315234853) (lf 9076798001593970114710) (lf 3178785)) (node (lf 3025491222364862709779) (lf 12148170901) (lf 53332689952801) (lf 15771762704)) (node (lf 87421711769747) (lf 1597507) (lf 860201) (lf 123156577386536)) (node (lf 1368103) (lf 7315628109) (lf 1859763) (lf 15033417824))) (node (node (lf 11208302727) (lf 3154436111) (lf 14832853147) (lf 3195179)) (node (lf 12147925139) (lf 1107986125593821334) (lf 486445941139456068) (lf 15771861020)) (node (lf 34636831121431) (lf 55531042086981) (lf 1925347) (lf 15772057652)) (node (lf 127005875314855) (lf 14966989007) (lf 1153058410315284712) (lf 127005875314855))) (node (node (lf 92918464454789) (lf 3288719377) (lf 123709890977949) (lf 3227975)) (node (lf 47832446984211) (lf 16845856923) (lf 495453140528414758) (lf 10604232734)) (node (lf 1297089471455658000) (lf 98531217821735768159698950) (lf 8523735087) (lf 14362894422)) (node (lf 57728186064937) (lf 6510223377) (lf 69827243532351) (lf 57728186064937)))) (node (node (node (lf 1204359) (lf 10994736881380318609442) (lf 50583239688212) (lf 3326221)) (node (lf 2951695233922430500872) (lf 12148170899) (lf 105784551419033653416149022) (lf 85771570872336)) (node (lf 118209782145159) (lf 12819325111) (lf 7047274537) (lf 1335403)) (node (lf 95119098552453) (lf 1695939) (lf 679987) (lf 123159664394326))) (node (node (lf 11074183301) (lf 1417381) (lf 2040023) (lf 3326241)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 436900847076114464) (lf 10469269532)) (node (lf 981886983952629915) (lf 811075) (lf 136904835915945) (lf 15771959336)) (node (lf 30239321546759) (lf 13758931085) (lf 16712114357) (lf 136354743648356))) (node (node (lf 11208417415) (lf 11879702695) (lf 6510321755) (lf 3326251)) (node (lf 10537312389) (lf 66524279136309) (lf 9003074085041039229124) (lf 92369580261406)) (node (lf 3468267126628559306766) (lf 125908377182341) (lf 7315693613) (lf 116560447045686)) (node (lf 127005338427527) (lf 16040845519) (lf 1007675) (lf 127005338427527))) (node (node (lf 9887797121270329483268) (lf 11215841098488869093392) (lf 53332690034775) (lf 3293515)) (node (lf 47832446984199) (lf 1482925) (lf 128108608413863) (lf 12080930868)) (node (lf 417827) (lf 1035941177349128326) (lf 131407143362735) (lf 15436636262)) (node (lf 3837174995301750325256) (lf 1728595) (lf 69827176415294) (lf 3837174995301750325256)))) (node (node (node (lf 1597587) (lf 1925293) (lf 52232641470487) (lf 3326229)) (node (lf 936845489248256136) (lf 6863008549520194945170) (lf 123710025097375) (lf 98965710602256)) (node (lf 1220745) (lf 12819226783) (lf 8121032805) (lf 1032227)) (node (lf 125905424130181) (lf 1925339) (lf 2007251) (lf 15772336214))) (node (node (lf 1105927) (lf 1941677) (lf 136354475983060) (lf 3260709)) (node (lf 46732801122323) (lf 252231819058266134) (lf 17248821469) (lf 100066027552796)) (node (lf 51129505521685) (lf 1859779) (lf 136355080077480) (lf 12080144436)) (node (lf 56628540137479) (lf 6376005711) (lf 16712130791) (lf 136354877866086))) (node (node (lf 1140924423) (lf 16040452263) (lf 53332555767885) (lf 3211583)) (node (lf 14295408773) (lf 549473243359494170) (lf 9003074083391570215076) (lf 116558836432926)) (node (lf 999903581552459926) (lf 5839118407) (lf 7315693645) (lf 126456051843126)) (node (lf 8486322024707295297670) (lf 663631) (lf 138004414546106) (lf 8486322024707295297670))) (node (node (lf 112710479126669) (lf 11879686289) (lf 69825498701911) (lf 3342687)) (node (lf 12282159251) (lf 1564735) (lf 9076870068535266394278) (lf 1335363)) (node (lf 1466531) (lf 5436383241) (lf 7449976881) (lf 16643981379)) (node (lf 97318121824393) (lf 6107619411) (lf 3162371) (lf 97318121824393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108a3e6c3650845 0x1d7a3e7c36b08fa 0x16a416847d18a26 0xa4c16642c98592) (w 0x1f4e2e985f685a3 0xfe421247d58616 0x178c2c784108faf 0xd2429084d48fb3)) (q (w 0x163c2fb47db8aaa 0x1f7e1b284288fbb 0x13823f0c4870fa9 0xaea26dc4db0b3a) (w 0x64410b83090362 0x180430386390ca2 0x138600685ff0c0a 0x13fa3f1c2650121))) (q (q (w 0x17d23f2c5a90b5e 0x164415e47e78ace 0x165c21247e98bee 0x1fb614382bc8fd7) (w 0xfe420947ef81ea 0x33c06e80208fe3 0x1fd62e985e68fe7 0x1fde07e81030041)) (q (w 0x1fe61fc80f5084d 0x1fee14d82990271 0xc6618c831f044d 0x1cba3fec6950ce5) (w 0xaa23ffc72b0872 0x171c166480185ae 0x20162c785f29007 0x188c07c48078846)))) (q (q (q (w 0x1af407086c29013 0x203613e82269017 0x1e4a400c2871001 0x189a407c75101c2) (w 0x3843ca460d8c1a 0x19f433b46278ea6 0x204610b838d0caa 0xf1e1e383cb100d)) (q (w 0xf2e10b86110cad 0x195e18e81cd0591 0xb32403c0cd0241 0x165426948138536) (w 0x36406d8742902b 0x1844314480b9016 0x1c743c080208c53 0x205e0e382c88f03))) (q (q (w 0x82240cc5b10835 0x17da40dc17b02fa 0x16c4167481d8bb2 0x195410b481f8b4e) (w 0x20862b385f88cab 0x208e13e81950419 0x209636a86dd0041 0x209e083810b0202)) (q (w 0x1c243b787f70dc1 0x171c16747f7904e 0x20a60be817f0df6 0x20ae08480ff0041) (w 0x179a416c7850ece 0x1144252482f88ce 0x11460b1815b07a2 0x1812252c597054d))))) (q (q (q (q (w 0x3432888318d22 0x137411d85629067 0x8ec106483589ae 0x16ca11ac563046a) (w 0x20c433a48378bbe 0xac2418c38d001a 0xa1c15241a18342 0x20ee34886749073)) (q (w 0xac241ec58d09a1 0x11fc211483f8526 0x210e14382ba9083 0x2da307c6110c1d) (w 0x164c2674611852e 0x8dc11348458822 0xa4c16882b10642 0x148c0c481f0908f))) (q (q (w 0x212e14c82269093 0x134a426c5d30bc5 0x1d72294c1890a52 0xfe4211484f8aaa) (w 0x214e1f484ba90a3 0x215619682fb0631 0x173a42bc3490821 0x154c2f148598b6e)) (q (w 0x3242ec4d910b7 0x2172302c6070c0a 0x16d426b46078b6a 0x624303879890bb) (w 0xeb42f146078306 0x75442582cc90bf 0xbac2d9486182fa 0x218e0e5822685d7)))) (q (q (q (w 0x21961f4852f0709 0x85a433c2810141 0xd0426e48339066 0x1ee41a4841690d3) (w 0x21b61f4838090d7 0x178a328c651042d 0x133a437c4130b1e 0x19d41c648718b1a)) (q (w 0x21ce17882268ceb 0xbd617e82f5044d 0x104417ec58f0bcd 0xd24290838090eb) (w 0x2ce059829e90ef 0x17da43cc3f50141 0x17fc006487b8b22 0xfe442045ff8c02))) (q (q (w 0x21f623186be8c03 0x181243fc287057d 0xd5c26e48818046 0x22162d082cc9107) (w 0x221e15385910bcd 0x1cea444c31d08a1 0x16ca445c72d08fe 0x2da446c4050536)) (q (w 0x1022069c0d3025e 0x15542f540b5816a 0x224606282a6911f 0x178a449c1670969) (w 0xf5444448958aaa 0x10dc370889786ea 0x2266254805b0676 0x2cc2ef80b50b65)))))) (q (q (q (q (q (w 0xcec228815d05d2 0xdd41cc83d50167 0x5f421b879f016b 0xa84254805b0676) (w 0xf441ba489b8816 0x10dc370889b113b 0x180444c805b0676 0x172c27c835d0b7e)) (q (w 0x1b7c21b88969133 0x12a402d833b0876 0x1b7c21b80b4912f 0xcec0be843b0f22) (w 0x2d615084a900b6 0x16c19d843706e9 0x16fc44b80b507a2 0x2d644c85cb09f2))) (q (q (w 0x10a214fc29f106d 0x1b7c083878708fe 0x16ca44bc0e906ba 0xbaa176c2ef05da) (w 0xa7c176816105ce 0x41414fc0fd0812 0xe641ea86010dc2 0x10ec44b843706ea)) (q (w 0xcec1ae85bf02fa 0x172c15084f900b6 0x10b444e42e7816a 0xdd2175c05b0676) (w 0xb9c1cd86eb020e 0x16c19d80b505d6 0xb9e2ad85e4816b 0x12e2175c4870851)))) (q (q (q (w 0x121c0a782ef87d2 0xbac24385d30bee 0x12ca216c0b506ba 0x2266230889787d2) (w 0x121c21d842d0f0e 0x2ca05ac437016a 0x1fe4377833b053e 0x12a41ae817d0ece)) (q (w 0x1e8c3ca87c90542 0x12a408288888167 0x10b602e8120853f 0x120444b47f981d2) (w 0xf54059829f0dde 0x1e8c1ba839907a2 0x10ec3ca843708c2 0xcec2df85cb016a))) (q (q (w 0x19ea059c4f900b6 0x126c05ac38d0ffa 0x126e097815c853f 0x4e23fec43b0e85) (w 0x22260b1816101fa 0x1d0c1fc88410ea5 0x10dc059835d0e8a 0xbe409c40b38876)) (q (w 0x58c07e840905da 0x1bbc176c32702c2 0xd74428847f0902 0xf441cc85b70876) (w 0x16c19d837507aa 0x1f8417686e09083 0xbb62db833b0eb2 0x75444dc2f710e5))))) (q (q (q (q (w 0x13e442087a305da 0xe641cd817d0876 0x2cc1ba83d507a2 0x16c21b833b0b7e) (w 0x1f8444486de85db 0xc9c11381d50eae 0x1e5417b82f905e2 0xe6c21d817d05da)) (q (w 0xdd41ea83d10732 0x16c21b833b0166 0xbb63ed87988167 0x1b7a420c0b10811) (w 0x11fc233889302c2 0x22263c387950d86 0x21aa44ec4610fe9 0x22743a986d3018a))) (q (q (w 0xb8c444886b88c2 0xf541e882f305c2 0xf460b584b485c7 0x1a94444c47f08ce) (w 0x21ac3c387950d86 0x8dc119820d00e6 0xe6c171822705f6 0xfa423384b285c7)) (q (w 0x1b0c44fc47f10d7 0xdd2450c7870f2a 0x173c2da843705c6 0x5f40ed88590876) (w 0x13dc02d833b0b7e 0x181c39642e38166 0x174c300874505da 0x1806230843706ba)))) (q (q (q (w 0x1cec303c1890fb5 0x180630087530f72 0x3a408282eb0dbd 0x174c2fb82ff059a) (w 0x18043c3879508fe 0x16842da85b7086e 0x16fc0e7843b0b9e 0x2cc27c84f706ba)) (q (w 0x1f8442a86de85d7 0x5f420e87571142 0x10dc3c348598876 0x1e5421d88591147) (w 0x16dc30048598876 0x21642df85cf0b6a 0xb8c11182570396 0x13dc27c80b305d6))) (q (q (w 0xb8e21e87ae8167 0xed426c42eb8166 0x154c26c44f989ba 0x216608282cc8c03) (w 0x1342452c46d0bcd 0x1fc2453c2a90b2a 0x22ae06288a988da 0x16ca0d0c1a110e5)) (q (w 0xe7c2a7877d1082 0x164c27648418aa2 0x226a456c42710e7 0xe12457c32d04f6) (w 0x159c2f948b187da 0x22d623684129167 0x16fc29984c90a05 0x179c2e987ca916f))))))) (q (q (q (q (q (q (w 0xbcc17d82269173 0x22f61a084de9177 0x229245fc4c509dd 0x16c16748c18ba6) (w 0xf4c2bc48c380b2 0x231e2b38586918b 0x23262b885731021 0x13fa465c59309e1)) (q (w 0x6e427948cd8992 0x22fa468c567119f 0x124c3ea48d38ace 0xcb418d88ba91ab) (w 0x15540f284d091af 0x17ca0f2c4c511a6 0x43441448d98ba6 0x95c08481dc9053))) (q (q (w 0x236e16582cd02fa 0x141a46ec5550bc9 0x23862b288df86ba 0x235a471c2ff0fa5) (w 0xe1a472c22704fe 0x23a603288e787da 0xc64475c2570659 0x99a476c2f71136)) (q (w 0x23b418c827b010e 0xb2a133c2f71136 0x232c21348ed83aa 0xedc1dd84d691df) (w 0x235437640818102 0x1f2c3b287a1076f 0x1fcc0e9889a91e3 0x1afc36086cf11e7)))) (q (q (q (w 0x1fc43b748f585f2 0x226c3f8879e91ef 0x171c47b87f303a6 0x1d9a47bc0b905a2) (w 0x11b447b88f98fea 0x23cc3ab48f591ea 0x23d4070876b0f22 0x58c47848f385b2)) (q (w 0x14c0e98435097a 0x23cc3e287811136 0x1f22479c0cf01ba 0x1e4447ac6cf1182) (w 0xcb412b889b11ef 0x23ce07082f911e6 0xb643aa82c7106d 0x1df419e833f073a))) (q (q (w 0x23cc02b87f30f02 0xbc406e80cf055e 0xcfc1ce8836855f 0x11b434b47f3867a) (w 0x1fd40f980650d4a 0x1f6e3ed87b8906f 0x26429888370f2a 0x69c01a80310872)) (q (w 0x95c12e87f31056 0x60c14981af0446 0x10e442047f3858e 0xb1c08687f31136) (w 0xb1e14982f105f2 0x48402e853103e5 0xac41638183035e 0x11b43ab41f38526))))) (q (q (q (q (w 0x1afc3b384390fea 0xbe416c81f3058f 0x1fce23688b883e7 0xbe436884390f26) (w 0x7ce15781f3106f 0x1e42479c4930fad 0x1b3c3e484391182 0x1e3247dc2f91136)) (q (w 0x124c3e948fd8ace 0x1e341fc879a91ff 0x7cc12d88fa9203 0x1e541fc87a283e7) (w 0x20ac08d81a091f7 0xa4c16582cf0636 0x241618d889a9207 0x241e17c88c10d89))) (q (q (w 0x10e421a88fb0f0e 0x242e24987de9213 0xb2407481050dbe 0x240c2e28901120a) (w 0x1dac3c882d90eae 0x23ec48483f90f26 0x1ad247dc4350872 0x1bac44d4901916a)) (q (w 0xc7417f87d30926 0x1f2444d49098636 0x109a484c31b1212 0x3a43e0890d86ca) (w 0xb24074890c921f 0x1e2c46086c89223 0x1b2c460878c9227 0xb244878911122b)))) (q (q (q (w 0x23ec21c890905f2 0x210444d48fb83e6 0x171416582cf0636 0x10e40f9829311f6) (w 0x230436841f3886a 0x1d9a47dc7930f96 0xb643ab86bf1182 0xb643b148fb91f6)) (q (w 0xbe416349098f8a 0x22d436842c785b2 0x244605c80d9121f 0x23ea48bc0510a05) (w 0x7cc47dc43905f2 0x1e1c48387a283e7 0x7ce21c843503e6 0x241e086876f1055))) (q (q (w 0xfe43e984931201 0x2466283853c9203 0x246e368846d0821 0x246a48ec4530fe9) (w 0x1edc1a483f905f2 0x10e43c984350f42 0x246e21e81f30b76 0x247e2ce85af0561)) (q (w 0xe1a307c60f0019 0xfb42c5492180ca 0xb1e163891a9247 0x249618d88eb0595) (w 0x43437588f30f3d 0x23a2493c0e9020a 0x79448a48e98692 0x23cc3b549139226)))))) (q (q (q (q (q (w 0x20ac483882d0dba 0x1b7615980e9020a 0x23a63dc88e90d65 0xc743e984930dd5) (w 0x249c168890785fe 0x226c3c8879f0f92 0x24562cd8293124a 0xc9c44d88ed1225)) (q (w 0x244e296829305f2 0xb2c12e809f11d1 0xc9c44d832b1226 0x23a62968293023a) (w 0x23a4489c32705a1 0x24962e988dc91d3 0x24ae3ca89298f16 0xb3c27e81d906e9))) (q (q (w 0x1f240f289270f7a 0x15341cd877d0f6a 0x14b429f892b11d2 0x16742dd89150982) (w 0x10e421a81f30b36 0xa4c21e81e11236 0x76416741e5858e 0xb1e482832c83e7)) (q (w 0x20ac15880350141 0x20ae149811b023a 0x23a62b3836509e5 0x1aaa41bc43d106d) (w 0x241613a86ad11a6 0xb2248ac2750d65 0xabe41b85c9055e 0xb1c47bc2f911ed)))) (q (q (q (w 0x97404f8904858f 0xc9c44d82cb03aa 0x166c1498269124e 0x16ec08e87db0b76) (w 0xb2c0ea878c9237 0x124c193889b0fbe 0x1e443c387950dbe 0x3a4149859b1236)) (q (w 0x246e13482c7020a 0x210448181d50341 0x24540d389050b8a 0x5448d882b0562) (w 0x9a4149811b0dba 0x1b762cd89128343 0x77412e80810139 0x16942e280750a7a))) (q (q (w 0x6ac16482d1009e 0xac417b83270062 0xa4c09086dd05f2 0x27648082ec8103) (w 0x2743c384930dbd 0x1f6c313409d8fa6 0xb4417f831d013a 0x2e4150859b0b76)) (q (w 0xc9c157409d81b2 0x7840d08081013a 0x13042e481e903d6 0x20dc21c8435058e) (w 0x2060f2826903de 0x23ea04ec3f91219 0xac2040c081087a 0xb2a0d0c5bb034e))))) (q (q (q (q (w 0x96c16741e584be 0x16220f4c29305a2 0xb420f5c3ed0ace 0x8dc15841ef8b8a) (w 0x440078118855f 0x6bc17f82c88233 0xb2412e8162858f 0xb2236ec32305db)) (q (w 0x131427847db84ae 0x1aaa41bc3651057 0xc64196484184ea 0x240602b82ca91f7) (w 0x20a2481c56709e5 0x22a438248298566 0x5fc15880b901c2 0x2304382490582f6))) (q (q (w 0xbe435c89050b7a 0x241641487090e42 0xb64489c43d0e39 0x20604089050df6) (w 0x1b62482c4390e85 0x2456074810511e6 0x22ec12c82570592 0x1d3c46086bd11ae)) (q (w 0xb6c040875304b3 0x2184474874a9237 0xbec48a82c9035e 0x1d4c29688c10d7a) (w 0x2043a7891b064e 0xb6c040890505b6 0xb240d788e89237 0x241412c8915064e)))) (q (q (q (w 0x17143a9874b0a36 0x96604082db1236 0xb6c12c84350e89 0x3a43eb42598102) (w 0x4143768493120b 0x22d248dc259122b 0x246c3e5492b818a 0x10e43c9491b84b2)) (q (w 0x246e12c891b125b 0x1f6e18d87db0659 0x1b4421c88ab0f25 0x246c3ed87c51176) (w 0x24be12c80810ea2 0x1efa498c5650a0d 0xb240ea842306ca 0xfe43e283271176))) (q (q (w 0x17da499c7cb0926 0x24cc3c9493585fe 0x97445d49338872 0xc740b182c9126f) (w 0x22ac36889330dda 0x24bc21c84bd0f26 0x2043a887c51236 0xc74164491b84b2)) (q (w 0xb240d784f2925f 0x246c21a87a09267 0x1cf212cc43d04b2 0x1d9248dc75105b2) (w 0x10f448d82db05aa 0x17d212cc08104b2 0xb6c489491b8ba6 0x20604082590dee)))))))) (q (q (q (q (q (q (q (w 0x9661c6883b0cd5 0xd601a82390355 0xd21ecc3d90fc5 0x15442ef403582f6) (w 0xdde19d83768aa3 0x10221bac33b06e9 0xce41ac4409867a 0xd6e19c835a86b3)) (q (w 0x77a0edc17d03b5 0x5f40ee41df82fa 0x15e62a6857883bb 0x6aa2b1c54b0ac5) (w 0x5ec0d441ab82f6 0x6b60bd81ac8353 0x20fa2efc5c105a1 0x153446247e38b6e))) (q (q (w 0x7060ba81c09077 0x70a0e2c1750389 0x5dc148417582ea 0xa4619883528387) (w 0x15d21a9c33306dd 0x151c263436f8a8a 0x6460b98190898f 0x195a0c9c1730325)) (q (w 0x1c8441645758226 0x20b62e088588caf 0x20da41fc5b91105 0x1714430450f8a1e) (w 0x8d62a58234906f 0xf1a285c50b11a5 0x119c44943c7891e 0x21862fd88b890b3)))) (q (q (q (w 0x2322441c51511d1 0x7a442348c58a8a 0x7ae28a81ea83d3 0x1382423c51711a1) (w 0x182c00644e182e6 0x180e301800c8c17 0x85a006c6090019 0x193c10b46098c9a)) (q (w 0x85e32982168c9b 0x70a327c65b0385 0x19c41c641c38cba 0x196e339838c8ca7) (w 0xe3232ec6770719 0x1a0c263438d8cf2 0x19ce34384c68ce3 0x131a33bc685098d))) (q (q (w 0x1a4c31044c78d02 0x182634986088c43 0x131a329c6930ca5 0x1a5431d44c78d26) (w 0x180e34a86028c77 0x196a326c6950c99 0x1a4430d465b8d2a 0x18f6348863c8c37)) (q (w 0x19aa323c6910c8d 0x1a44337466b8d22 0x19c634886708cdf 0x184a31fc68b0c7d) (w 0x1a2c00646138d16 0x85e3458216801b 0x182a31ac67d0c69 0x19f432e460b8cfa))))) (q (q (q (q (w 0x190e33386428cbb 0x192a316c6670c59 0x199c30f464b8cce 0x185e33386168c3f) (w 0x8231bc6670c6d 0xe5c01046678efa 0xcf619e8020872f 0x8219cc3390041)) (q (w 0xcbc01046798ef6 0xcee19d8020865f 0x8219fc33f0041 0xe7401043918722) (w 0x19f63948020873b 0x82340c7750041 0x1e1401046838ed6 0x1a1e3b780208d0b))) (q (q (w 0x82345c7550041 0x1dcc01046918eee 0x1a563a080208d27 0x82351c6a30041) (w 0x7c1d040218d82 0x1b0638083a0803f 0xe8200ac0150741 0x1c64360401b8036)) (q (w 0x199e38c86668743 0xcba33cc7170cf1 0x60419f432f8dfe 0x19ce0bc8672867f) (w 0x131a33bc1790ced 0x5e433844c782f2 0x19f6379867c8ce3 0x1a0a340c70f0d01)))) (q (q (q (w 0x1c8434246838e0a 0x1a1e38486868d0b 0x1a42345c6fb0d15 0x1c3434946918e22) (w 0x1a5637b86948d27 0x8234dc69b0d45 0x20dc16440218d72 0x1b060c488a68d47)) (q (w 0x1c062f5855309bd 0x1c660c488150549 0xac415780310355 0x6c00f87808e53) (w 0xce23a0c7c5002a 0x1e023aac10901fe 0x140a3b5c10901fe 0x1dce0e7876f8b8a))) (q (q (w 0x1dd618582d70fdd 0xb5c3bbc287054d 0x1df61b2874a8ef7 0x10a420083670c09) (w 0x122c32e4785884a 0xd243dc48158922 0x229e0cd82b0906f 0x14943dc48c98526)) (q (w 0x42407f867c8a4b 0x42407f869491a3 0x244e295892291a7 0x106a49cc1890549) (w 0x164449c493b8682 0x16342f1493991ba 0xfec418493d89a2 0xfa41c3483187fa)))))) (q (q (q (q (q (w 0x6d40dd8832927f 0x9fc13d8226836b 0x159c0dc84ee9067 0x11e440e4941898a) (w 0xf841f3838c9287 0x2ae055812887cf 0x1ac24a2c47b0969 0x251e38e87c51066)) (q (w 0xaf24a4c3fb0825 0xc74166494b851e 0x171c1498115129b 0xc441088314929f) (w 0x1d9c18e86ee8423 0xc5622a89448623 0x16624a2c5970579 0x121c2fc44cd899a))) (q (q (w 0x1ec05049518616 0x176c22f881092a7 0x17e42fb84b30ada 0x6dc15f49559286) (w 0x25662b384ec92af 0x17da4adc07d0131 0x15142c2495d860a 0x159c2c2495f8a86)) (q (w 0x258e2aa84ce92c3 0x25962a185490bc9 0x179a4b3c5490bc5 0x92c2fa49698bae) (w 0xcc4208496b848e 0x92c2fc496d866a 0xb426a496f848e 0x25c62a384d089ab)))) (q (q (q (w 0x13c24b3c54312cd 0x91445f49738096 0x1244b948bf8496 0x13560c584d492e7) (w 0x25d62a485450be5 0x25ca4bbc3af099d 0x150c4b84979898a 0x25ee2b085e492e3)) (q (w 0x25ea438c8710bc9 0x7d22b0c561107a 0x6c340497b8056 0x17aa4bec015003e) (w 0x121c3e9497f845a 0x260e2e382d09303 0x38e20180e30835 0x1f62201c5db0be9))) (q (q (w 0x179a4c2c3a50752 0x6c34349878baa 0x26263cf801f002a 0x19724c5c3fb0821) (w 0x19d24c6c48308f2 0x161a4c7c48308f2 0x15542c5499186de 0x22bc131889a9327)) (q (w 0xbe435c426784ce 0x265e15a8598932b 0x1e4436f82670d49 0x17542f149998e0a) (w 0x13f412f81da9337 0x159c373499d8a06 0xd142af84ce933f 0x157c1a787d8868b))))) (q (q (q (q (w 0xf041de84ec899f 0x268e24284b89343 0x17aa4d2c1c70595 0xbac27f49a78aa6) (w 0x26a624086d685d7 0x3e24d5c4870e75 0xb224d6c00d0c4a 0x10f439c49af81d2)) (q (w 0x26ce2e281f29363 0xd244dac55510e1 0x26e625487fe936f 0x159c27982c70be9) (w 0x26f61b289bb8ba6 0xbfc18e88ff0dad 0x26f439981d90592 0x19f416b87250e76))) (q (q (w 0x36406680d70e46 0x46c39688a90d76 0x1cea4dec0b9086a 0x3a408286d711e6) (w 0xbe446086ba937f 0x1c9416b87230e76 0x48421a872d137e 0x26e421e8739137a)) (q (w 0x26e429589b09373 0x1f6c16b87249363 0x1aec17c88bb0e46 0x26e637987371182) (w 0x97416b82c90e49 0x1aec17c88bb0e46 0x12f419388c102c6 0x10f408e87391372)))) (q (q (q (w 0x26e64d886f30e6e 0xa6c32888810cf9 0x171435182cd0452 0x108c02783650e66) (w 0xbfc18683050592 0x1c9407480f301da 0x1cdc46a88f30fa6 0xfe439a87270de2)) (q (w 0x26c44dc86d70926 0x220421a872c9103 0x245e02789169103 0x12a43ff88810e75) (w 0x1cc628f87308fff 0x772440c48710b1 0x13ee02d825f09f6 0x162a4d8c35f0ce9))) (q (q (w 0x11d425949b987de 0x15a41b084ec937b 0x270628c8732937f 0x270e0b583ef0975) (w 0x271612e85c503b9 0x231a03ec07d0141 0x5a417748c78a26 0x272624384b2938f)) (q (w 0x1cec24381670971 0x272e1f4831d0dae 0xe4c11e806d10f1 0x9fc14d87fb0cfa) (w 0x7742e286a3059a 0xb24029825d0112 0x1b5c082816302be 0x11d40b581670d3a))))))) (q (q (q (q (q (q (w 0x119c4e584b30976 0x1cbc1f487370276 0x24dc0b1427f8ffe 0x1fee16486f30e6e) (w 0x11d43fd89ab0dad 0x1cbc1f484b30e5e 0x1fee13f86bb0ffe 0x1cb436b84810965)) (q (w 0xfa43fd810d020a 0x19d23fdc7ff0e5e 0x10a4011835f0f0a 0x1c9c37880e911a2) (w 0xbec35148798e6a 0x1741c283650e66 0x21e2468c7370242 0x1cb446881051352))) (q (q (w 0x1194395843301b6 0xfa43fd846108ae 0x9fc35d87ff0e5e 0x1cea13fc7390a56) (w 0xbfc18e86d71302 0x9fe3ff872f04fe 0x222c3fdc4610965 0x9fc21b843b0e56)) (q (w 0x9fe3ff872f07d2 0x6bc43cc8cb0f99 0x1f7c17f80e90592 0x232e1b285190fa6) (w 0x17ac2ad85591021 0x1aec121846712d2 0x1bc439b82f91136 0x11e437987350e4e)))) (q (q (q (w 0x1ce416b87230906 0x1cbc39d888b086e 0x1bc613f87250ffe 0x1aea468c5bf0b9d) (w 0x1ffc39782f910d6 0x2264395486b8de2 0x1c8c16b87390876 0x1c943ff872f10d6)) (q (w 0x1cb213fc6f104fe 0x2e421646f1886e 0x13f405984fe8fff 0x21ae1fc87cc8167) (w 0x24de06b806d0241 0x217629984c910b9 0x22da0f2c26303c9 0x24042ef49a983b2))) (q (q (w 0x162a480c2930b82 0x132405949ab87d2 0x173a4e5c5bf0a66 0xf324e6c5bf0a66) (w 0x15b41af83c7878e 0x11042238412879b 0x273e2e98598888f 0x224a4b6c46112d9)) (q (w 0x14ac43649d18902 0x13fa4e9c3310666 0x274c3b849d583f6 0x274a4ebc43913a7) (w 0x14ac1c149d3886a 0x109c074812100ba 0xcc419a83330eda 0x1da420a80b913a6))))) (q (q (q (q (w 0x274e4eb8331066a 0x1dc24ebc0730241 0x10ec21e876912da 0x276e035820a93b3) (w 0x4824e9c9d30efd 0x1ac09049dd81c2 0x274e4ec89d293bf 0x158a4ecc2870b31)) (q (w 0x132426e42418482 0xcd4199842293c3 0x2796230841093c7 0x130a4f3c1cf0411) (w 0x4824f4c47507b6 0x171c16949eb8172 0x27be0e782ce93db 0x27c607085bd0561))) (q (q (w 0xa4c4f9c5bb0561 0x67406782b093eb 0xccc4ac49f78b76 0x191c0e24959866e) (w 0x27ee0ce89f493f3 0x1a0a4fec7eb057d 0x1a0a4ffc0cf01ba 0x512500c0cd01ae)) (q (w 0x203203fc47100fe 0x1714165480d84f2 0x28161fc84269407 0x13fc28085c306e9) (w 0xebc220838c940f 0xc0c18488109413 0x283601d81a89417 0x13b427882510381)))) (q (q (q (w 0x283e26487728383 0x183a4dfc515137d 0x1842508c0bf018e 0x4e206ac40501aa) (w 0x1fac15e42e985d2 0x284e17082268c23 0x1794015860f1411 0x285615285e7054e)) (q (w 0x20ba174c2e902b9 0xbc4d64a178ba6 0xa9c15682870516 0x14d450749ad881e) (w 0x3dc4ab8190941f 0x1954328860b0c7a 0xa9411785ea9433 0xafc02684269437))) (q (q (w 0xfe42cc4a1d81ee 0x10dc21d87070e06 0x287e2e9817902ee 0x2692510c0dd0341) (w 0xd942784a238636 0x247648e841a944b 0x229a513c5bd01c2 0x24f2072c5bd01ca)) (q (w 0x10e438548a78aaa 0x230438187f508ce 0x24f638f82f90d6e 0xb2a466c1d51199) (w 0x28a62e281d50636 0x224a42dc45310b5 0x28ae2318893890e 0xe02402c8050849)))))) (q (q (q (q (q (w 0x6541034a2d875a 0x28be1da8358832b 0x28c62e9847f1165 0x28ce2e9847f0be5) (w 0x1fc250fca1f0e3d 0xd2443a4a3588c2 0x13741da8234946f 0xde42594a3989b2)) (q (w 0x3e40b480669477 0x1421483850972 0xd7c295800b0012 0x194c30983dd08fa) (w 0x32c30c861d0c42 0xebc21c870b08ce 0xb5c16d85e50bce 0x14155843b0e36))) (q (q (w 0x1c4c37e81730016 0x1bd42cc83ff0e06 0x160bb8179127a 0x13fc004c3d306e9) (w 0x19e08489de8017 0x1bd40b980050549 0x1dca002c177127a 0x174c38f46138016)) (q (w 0x5dc0b982a48c43 0x1237ec93d0dea 0x7441ba40058c42 0x5dc4e7871e8c43) (w 0x1600283f902f2 0x5cc0bb80c50555 0x10fa0b9c93d0dea 0x11fc25a4177883a)))) (q (q (q (w 0x1c2e2ec859882f3 0x2012389c5c51199 0x3a42d7842911c2 0x11fc2e282c90596) (w 0x233618d82c88e3f 0x28f600284330e0d 0x5cc35b87db1175 0x1be40868a3d0e06)) (q (w 0x1bd438a817105ae 0x1c6c0028707127a 0x158a0b8c6fd143e 0x10d42fe41738772) (w 0x5c450f80050e0e 0x5c619b8676800b 0x19ca1dcc3370ce1 0xcdc2634671866e))) (q (q (w 0x9061dd8240898f 0x38a1ddc0e113fd 0x143441540e38b7a 0x19de28689788ce7) (w 0x2822059c5bf0165 0x145c4a046b78a86 0x133e23484ce8deb 0xf322b0c22b0ac1)) (q (w 0x169428243cd891e 0xa5c4fb45018a02 0x1be623489848a0b 0xf3237ec47f0f99) (w 0x62440043cd87be 0x115422f838c8e07 0x1c5629889c08e0f 0xad430786710b31))))) (q (q (q (q (w 0x1f4c1b3836501de 0x144e98423084a 0xfe41a4834b0e37 0xaa249ec3f90822) (w 0xfe442b418f831e 0x25e62e085ce9283 0xc4394806b0679 0x24ea4c2c17b0b62)) (q (w 0x24ee211838107ee 0x13ca4bec7b512f9 0xd9c2b384270092 0xe3432e860f02e2) (w 0x27060028593079a 0x1cea4fbc5930825 0x3c07349ff8a4e 0x19ec24c4a09802e))) (q (q (w 0xd1251ec65b143f 0xa3c15f43458b26 0x217c2084a3f81de 0x9441b7485f88d2) (w 0x17fc30c80c89483 0xefc1c24a43800a 0x64a522c35f10a2 0x143c3cb422b8456)) (q (w 0x6bc0e587a70866 0x1e9444d880d040a 0xa5403880130f56 0x1aba523c0e50336) (w 0x1f24367879f1112 0xbe41968281101a 0x292e23389c29493 0x292600985fd1491)))) (q (q (q (w 0xc643678a170f91 0x203412f8204949b 0x2922527c54d1136 0xa4c08c8a4d052a) (w 0x4c17b82f901ca 0x137c120803c81cb 0x394090424186ae 0x10cc21d8241148e)) (q (w 0x16f4038819b123e 0x11cc20d40e581c2 0x9061c8839d0672 0x164283853b0411) (w 0xa5c527824100ae 0x247c2d4817f0b62 0xbe417885bd0562 0x14ee1ad841a852b))) (q (q (w 0x1f4c36988590ddd 0x121c24087a2948f 0x1b8423f86ee9493 0xbfc5238a499492) (w 0xcb2526c5fd065a 0x80c5264a518bfa 0x12041774a4d85f2 0x1e7c375816514a7)) (q (w 0xa0440686af0d9e 0x29560bd82f905e2 0x15c52a8a4d13b5 0x47414a84330206) (w 0x293607080e50876 0x155452ac4670bd5 0x296636887b714af 0x12d4240888f0f31))))))))) (q (q (q (q (q (q (q (q (w 0x109252dc16708ce 0x12042aa84d10b26 0x296e52d86c90d8a 0x1b9435a8467114d) (w 0x59c5294a5b94b6 0x29642958a5a94a7 0x293412080fd14b3 0x3a417c84330b7a)) (q (w 0x47414a818302f6 0x293607080e50876 0x101419e810314b1 0xa540bd8183149a) (w 0x10ec21980e501c2 0xa5608e80e905f2 0x1e7c3de8a490fbd 0x1641028507101a))) (q (q (w 0x293c120810300ae 0x247c2d4817f0b62 0xa54282819d0562 0x3842de80e9023a) (w 0xbe4178843301ca 0x277e4ef8240852b 0x674158817f0b62 0x39407085bd0a0a)) (q (w 0x277a526c29505f2 0xac40bf85b1052e 0xbe407280e10b7a 0x10144c2812093bf) (w 0xe7c1ad84730836 0xbe407085bd072a 0xe4c227853a86b7 0x35620280d5026e)))) (q (q (q (w 0x35209bc29513b9 0x261412040d58b7a 0x9060bd80e10b7a 0x90406a831914a1) (w 0xd6c406813700d6 0xa5452689df02f6 0x38417b82f105f2 0x12d209bc43b01ca)) (q (w 0x20f446e42419492 0x14243d282958aaa 0x8141058183033a 0x1a4c28280d486b7) (w 0x356070811d00d6 0x14641b2882b0f49 0x72c34987a70a0a 0x3541ad81af0392))) (q (q (w 0xbe4219879701ca 0x1eac178880d1136 0x10ec09b87ad0e1a 0x39621d85fc81ab) (w 0x203417b8319065a 0x1eac38680d505e2 0x3f434940d5826e 0x5ac35a41378206)) (q (w 0x5a434b41c98d32 0x135a0e4c1c902ce 0x1a6a0b9c41902e6 0x1abc00d8015003e) (w 0x3bc07b8a4286b7 0x91412885888727 0x98411e8a128833 0x5160af815d028a))))) (q (q (q (q (w 0xaf415d804901f5 0xeb42ab8810847b 0x98600284d309a2 0x113e2ec84890be5) (w 0x14244848f1021 0xfcc1f880148a77 0x16742d6841a87e3 0x12e41d384b487e7)) (q (w 0x20ae00288c48b5b 0x6d241ec00512a9 0x142ff41b5800a 0x36002800c8bff) (w 0x20c2301c0050c05 0x143074831800a 0x181600286048c1f 0x1952305c0050c15))) (q (q (w 0x141e54655800a 0x194600286508797 0x1932304c0050c11 0x1410b464d800a) (w 0x1e160028784842f 0x282a408c0051021 0x144d648c5800a 0x26160028a1492ab)) (q (w 0x28624d6c0051421 0xf744084005800a 0x10ec21987a093bb 0x282e066878093bf) (w 0x1e02508c0730d59 0x5d2509c0cd01ae 0x195250ac60b0c92 0x3cc2124a198c16)))) (q (q (q (w 0x17244ef88a2949b 0x293e3f282ce9147 0x13240e7853509fd 0x2966039820494a3) (w 0x190252dc9ad0719 0x1d9a52ec1910c16 0xfa42c44a5f92f2 0x298e23f85f894c3)) (q (w 0x1a4a532c5bf0f81 0x1eac00f80150036 0x29a6307838c94cf 0x29ae1ee835f0701) (w 0x29b60de83091085 0x218a537c1890551 0x434166486382fa 0x2972538c5b10b4e))) (q (q (w 0x297615282a70056 0x16442e982a70ea5 0xefc2c24a738bce 0x108a53ac56d0be6) (w 0x29e62478a7786be 0xd941b389ad0ce1 0x2026301880894f7 0x290a53ec18d0549)) (q (w 0x11dc33a4a7f814a 0x71c4254a8188fa 0x212e2e082c9059a 0x2a0e23680c5110d) (w 0x2f4542c34314d1 0xfe445484110186 0x27ba543c36706be 0x6bc46f49ef8b8a)))))) (q (q (q (q (q (w 0x2a2e21e87aa9513 0x1f22546c1cf0a0d 0x2a462308a8f8fea 0x1f4a549c5c514a1) (w 0xbfc3e48a9588fe 0x2a6623a8896952f 0x275254dc53509b1 0x80e2a7854d0406)) (q (w 0x153427f805b09f9 0x36436749d58a9e 0x141a54ec0b91152 0x2743c84a9f86ea) (w 0x6e42874aa18876 0x2a9608682ce9547 0x2a760708a9d0f21 0x2a9e2e9847f1279))) (q (q (w 0x199a3f6c2d70fd9 0x1f22554c0ff0212 0x299c3cf83f90dfa 0x10ec21e84370f22) (w 0x2aae1cf839b072a 0x1e423f3c5d30fcd 0x114c5474aad9522 0x16244f485f2951f)) (q (w 0x2a3c3e485670ba6 0x9a428b8aad0f56 0x1fd24f4c32b0e6e 0x145c2f985890956) (w 0x5ca547c5d30ace 0x11d41ed84c30a7a 0x153c10f85f30b12 0x299a0b9c5d30b72)))) (q (q (q (w 0x1f242b38173151e 0xe6c1ca826913d2 0x1ed428b84e3073e 0x20420b9c32b0e6e) (w 0x10dc4c444c38ab6 0xe6c1ca8a3313d3 0x2a2c2b38173073e 0xac20b9c7c902e6)) (q (w 0xc2c1604a9d953a 0x1bac3b189090372 0x24260748107021a 0x1d3c4c186f50ec5) (w 0x10cc3c883490a52 0x1cdc26283251212 0x26243e481730b92 0x14a61ca839b073e))) (q (q (w 0x27a237ac10d0591 0x1f141ca839b073e 0xa4c54e45298a52 0x230451387909213) (w 0x1b3c48481ab0076 0x236c2cd85a705f2 0x87c55187630526 0x5cc26584e3064a)) (q (w 0xee29487c90e6e 0x3a4082890b0dd5 0x9a40f881af0592 0x14a43e48511064a) (w 0x1cdc16d81730312 0x2a820d5c03b0e9e 0x6bc28545a781d2 0x6ac3e285a70592))))) (q (q (q (q (w 0x5cc29487c9064a 0x6e416a81f08357 0x1d3c0c481ab0ec6 0x5cc28882690076) (w 0x1554491403b8e6e 0x6ae13481ea82e7 0xe7c1cd828106b6 0xee3e4803b072a)) (q (w 0x144621e80b314cd 0x136c26b859b0405 0x1f22101c54f0a96 0x166c26c4529924a) (w 0x62427f87b50b4f 0x7dc0fc81af0306 0x24262a7854b0a9a 0x242e26c8a0d09ad))) (q (q (w 0x248e2a7854b043e 0x14444f4c52b0f89 0xe7c2a7803b0f7a 0x28362a683950736) (w 0x140427e81fb0b4d 0xd041f6838106ba 0x153c2a5854d0406 0xa041ad803b0f7a)) (q (w 0x7ee1ca839f0736 0x182c09080b9031d 0x28fc07b83030caa 0x15042e1879f0f92) (w 0xafc07482bb0ef2 0x10cc3c84203850e 0xd741ba88770b4f 0xaec129820309fa)))) (q (q (q (w 0x7443b182d7050e 0x1f140d781cf03fe 0x153c01d87bd0a22 0x162c2ab85890a9a) (w 0x9a4140835b07da 0xe7c50681fb12fa 0x8220ffc39b072a 0x281c028800f035a)) (q (w 0x153410f81ff0a02 0xec3de854f0736 0x7ee1508a0d03f6 0x3a40868a050f3d) (w 0x1e441ae81db059a 0x16842dc84fd13aa 0x60c3da84d90b36 0x88c0d781f11092))) (q (q (w 0x1f1439b82db0a96 0xe6c1cf854f0a22 0x281a0ffc54d072a 0x1741cd812100b2) (w 0x2e42a6854f0a02 0x248c3b1897d0e06 0x7fc27f859b0b8a 0x7ec39b82db1212)) (q (w 0x9a428887c5141a 0xe7c1cd83950a9a 0xec3de83250a9e 0xc0c29d41fb8542) (w 0x1004052871b057a 0x7fe2e987790a82 0x2614101c3030fa5 0x17941d781ff000a))))))) (q (q (q (q (q (q (w 0xa1c3bc85410fea 0x10d43d541ff8ba6 0x15342e188df10ca 0xf340ff45578a9e) (w 0x62416a85570f3e 0x6dc0d88187030a 0xa1c152877b03ce 0x79e01d87bd05aa)) (q (w 0x79c0fb87f9057d 0x1424134877b0172 0x1cdc14382d503f6 0x17bc2cc41e78f8a) (w 0x14cc294897c83ff 0x1ef41cf839b072a 0x79c3e445298076 0x1f220f3c1fb0a52))) (q (q (w 0x1e7c37584290926 0x3a4086810506ba 0x1d8c2e282c90a0e 0xc942a7854d03ce) (w 0x4820f3c03b0f7a 0x249c367855781ae 0x174c21c8791114a 0x199c55488128dd7)) (q (w 0x1e441ab803c8ccf 0x1b3c54880d700f6 0xe543758a67142e 0x1ed43e4839f0736) (w 0xa0c0c1818900ba 0x1f1416d81f103ee 0x1cdc2848223043e 0x7643338269035e)))) (q (q (q (w 0xec3de81e709ea 0xa9a141c32503f6 0xa1c09083258172 0x15c02787c505b6) (w 0x14a4141876303b6 0x7ec111873703ce 0x79e16b883880af 0xd6a111c0ef0849)) (q (w 0x9a4284828102e6 0x7ec02b853512fa 0x1ef41cd8395073e 0x20413f403b8076) (w 0x119c21c87aa80af 0x1f2436785d30bce 0x5ce01d874f05f2 0x23d20fdc8c10d9d))) (q (q (w 0x1e4401d874f05f2 0x21ec15d403b82e6 0x15342e28a8c82e7 0x41416442838a9e) (w 0x14a614982ca86b7 0xb22333c1070241 0xd9443c46cf822a 0xdb407b88ee8e07)) (q (w 0x175422c85e28e37 0x204e17f89ae8ff3 0x212621a83650f3d 0x179243bc56b1021) (w 0x2aac3de48798ba6 0xe6c1ca851111bf 0xe7e2a6854f073e 0x1e44288c4611281))))) (q (q (q (q (w 0x2a2c21b843b0f3e 0x1ed429988de8a9b 0x1aba1cfc39f0a9a 0xc74367454d84ea) (w 0x1b3e23f84b28d5f 0xd9442348df87d2 0x15602a8376908f 0x28da477c4570965)) (q (w 0x11fc46548f588c2 0x248e14482a49213 0x26be24185710be5 0x19b6307866d0521) (w 0x262e1a484591315 0x101414d810f01a5 0x43e12681f681a7 0x275632881b70c09))) (q (q (w 0x28162ea84410bc5 0x2044503c5d70bc9 0x289e2b78650941b 0xa0c164805906e9) (w 0x22ca1cdc39b039e 0x8b42c24a8b8ba6 0x4a416f4a9d8b12 0x2a8614482de8253)) (q (w 0x1612141c2830f79 0x2a8e2ac85e3074e 0x217a0fdc2f903f5 0x10d43cf4aa987f2) (w 0x23de21c88f69557 0x1dda556c34b0c1d 0x13d44424aaf818a 0x6a426d84df0a7a)))) (q (q (q (w 0x152c1ca821f06b2 0x87e164839f0a9e 0x174036854d03ed 0x1ed439b821f0dd6) (w 0x6bc47b85d311ba 0x10e43c889270592 0xe6c47487bc843f 0x249c16481af043e)) (q (w 0x241c20e84390f22 0x2874534421f9556 0xfe422c80bf14f2 0x1de42a084390f22) (w 0xa941d7802b050e 0x174c2f3877b0bca 0x1d3c1cf87c5050e 0x2aac10f876311ee))) (q (q (w 0x7ec3c8421f8f56 0x212414141fb8872 0x249c499428386ba 0x241c1cd87bd0ace) (w 0x107421c87910506 0x1d3c16b876300ae 0x2aac1cf87c503f6 0x7ee3e487ab043e)) (q (w 0x7ee0fd839f13d1 0x1c6210fc45311bd 0x163427742838692 0x17f21cac5671166) (w 0xcb40fd84a9073e 0xee0fd8a970076 0x18121cdc0710aad 0x6fc38d439f81ee)))))) (q (q (q (q (q (w 0x93412984ee89eb 0x8f400686248a83 0xc0c184864c8a97 0x11842f3454d8c62) (w 0x1bae0c488388a9f 0x1e7c2d38a9103f5 0x31c302403b8076 0x169e16b887e83f7)) (q (w 0x1c661e483bf0b11 0x1f5c211804b14fd 0x109a39bc9d307f2 0x15642c5474f8786) (w 0x25dc20847638df2 0x193c2cc4779869e 0x1662327c549042a 0xf1446c4791888a))) (q (q (w 0x193e2a3864e8f3f 0xe323d5c459130d 0x1f023dac60f1316 0x712168c2d10b8a) (w 0x9160fa81f9048a 0xc4a3dec04d03e9 0x83c0e247c58cbe 0x914115819303ee)) (q (w 0xe343258244841f 0x1f262a284eb078a 0x182c3228641041d 0x8ac0fb48498c06) (w 0x182c0e1422b83ea 0x174c554838c8387 0x1b1a43fc489091e 0xd2420a488585f2)))) (q (q (q (w 0x83a483c3f911ef 0x194c33a86390c8e 0x166415b822a924f 0x18e4325820e9267) (w 0x249a4bbc4c70ce2 0x2b44bb8599088a 0x111449949279092 0x29a2222c6710c82)) (q (w 0x249a499c34b06be 0xeac1fc834b06be 0x108c435837b0096 0x1112435c7d707f2) (w 0xd2c499860f0c16 0x3bc1b2837b07f2 0x108c43583ab0096 0x11164e987d707f2))) (q (q (w 0x1d4c435c2f90da5 0x104c2228414924f 0x1b32222c90707f2 0x11143a682f9116a) (w 0x27e4328444587f2 0xef41e28584920f 0xbe423686c69317 0xe54163882093d3)) (q (w 0x102c2e48176872b 0x1116222808113f3 0x168c2e889350599 0xc6c0be82268b47) (w 0xec16682cf062e 0x116c2358a688ba3 0x944bd446b8186 0x9401581f8926b))))) (q (q (q (q (w 0x15242a3859892f7 0x11643e488d89523 0x7d402589d308d2 0x111439b80250056) (w 0x1f5c1fc84230542 0x1f2415c87d28f93 0x1cdc012802b03ea 0x11b415087d7088a)) (q (w 0x1f2404089e88f93 0x27a61a1838c8f93 0x91254bc26b0ca1 0x230453f4aab86ca) (w 0x1044211802d0096 0x11144e983f90fae 0xab23e4c7c90542 0x176c4ae4ab1830a))) (q (q (w 0x2ac44b7865092bb 0xf142ec838c92df 0x7e2558c5f90bee 0xc34328818506f6) (w 0x25be4ae896f1562 0x2072558c22d03f1 0x61427089330606 0xa1c07788010312)) (q (w 0xeac3eb84230096 0x2ace1fc8413082a 0xd0c4998a7b0e15 0x1c2e05f83f90692) (w 0x2ad601683491091 0x2ace40081871565 0x104c20a83ab12dd 0x108c025860f0c0a)))) (q (q (q (w 0x274c40487d707f2 0x1f5c1fc84230096 0x2ade14582a692df 0x61c156496f92de) (w 0x2aee1bd8aaa9573 0x1386143818509c1 0x102c55ec5c9087d 0x13860c484e0957f)) (q (w 0xd9401587b51091 0xb2402e81af03ea 0x2e43a6873d0242 0x183c3da86709093) (w 0xad42cc84e5126a 0xbfc1e288490572 0x174c3e988d910be 0x274c222874d014a))) (q (q (w 0x108c02580e90f92 0x25ba15ac7d707f2 0x19d23dac9751572 0xe1c2cc83a70bb2) (w 0xd7c3858a7b0822 0x2e41fc812100ba 0x274c06380bf0c0a 0x25d407481890546)) (q (w 0x1f5c21187b50096 0x17455545d987f2 0x180c32285d90242 0x1ed405c80c7017e) (w 0x108c02580e913a6 0xa922ecc7d707f2 0x2acc063820309c2 0x25d42ec828701de)))))))) (q (q (q (q (q (q (q (w 0x1f5c211804b056a 0x1d1a15ac9d307f2 0x1f2415a808105b6 0x176613983ca856b) (w 0x172415a84a9087d 0x24ca15ac41d0816 0x10541d589d308b2 0xfe4211804b0826)) (q (w 0x19740b847b58fae 0x21261af83650f93 0x5c42cc485f8b32 0xb6c55b87b492df) (w 0x1ed615a84450f8e 0x2aae139826d0ca1 0x2ace23484590ce9 0x2ad2138c271152d))) (q (q (w 0x17a254bc36506f6 0x93c0ab4ab58bae 0xd7c559424f849a 0x31c30283f90846) (w 0x55a560c7c713a6 0x9c4124824702de 0x5bc0a6809682af 0x2945604097849e)) (q (w 0x1f5c1fc84230096 0x55c04b81f6829b 0x166422585dd0ca2 0x24cc0c282a300f2) (w 0xde453d83431576 0x202406283f906f6 0x191430286330c2a 0x29402580c70c06)))) (q (q (q (w 0xb6c0a6841113a6 0x1f5c1fc84230f8e 0x1ed415a82db0506 0x2a5c235841080f3) (w 0x3432783f906be 0x12c05289d30e6e 0x25e3eb83f90846 0xd941c6864b0389)) (q (w 0x30c493414d86be 0x1e43da82b5012e 0x1e404087ae80f3 0x5c43c84079856a) (w 0x10540c483ab1266 0xa1c54888010826 0x200204bc36507f2 0x25a0abc0c7030e))) (q (q (w 0x104204bc1570c16 0x166455985d513d2 0xfe41438a9114f6 0x1814307828306be) (w 0x3bc07b809702ae 0xeb42f5409785b2 0x25e4e98096838b 0x11b44b387ab150d)) (q (w 0x108c04b84450e6e 0x1e43eb89d307f2 0x93e2c885e28493 0xe342cc85d70bb1) (w 0xe9c55984590772 0x25ec4e9835f070e 0x6e40d8802d0822 0x940fa82b71522))))) (q (q (q (q (w 0x25c22282490056 0x1e416c87d70846 0x155426a427187f2 0x25c222824904e2) (w 0xfe403c87d70846 0x25e51d841080f3 0x26b420a8ab71265 0xfe422a845f0e0e)) (q (w 0x274c3e3809706be 0xb6c3eb84230096 0x25e03c82b507f2 0x103c39b8025127d) (w 0x1e42318097088a 0x104451d8422812f 0x1e604b807907f2 0x24ca04bc05303b9))) (q (q (w 0x26b2124c34306ce 0x9241c6842701e6 0x122c05f83f90686 0x1143de42718922) (w 0x26b407984270507 0xfe4248848b071a 0x12402081f4856b 0x162a141c283084e)) (q (w 0x11161f3838d075a 0xd4435b828b0c1d 0x104c20a86c10552 0x2024213444b8312) (w 0xa2c1e1845f8922 0x1054154844b06a2 0xd460c489d307f2 0x246a225c2db0eed)))) (q (q (q (w 0x15143e38493061e 0x117c1c644d58426 0x183c33184d51266 0xfe41458289001a) (w 0x104c23482a713a6 0xfe416d8415088e 0x6cc13681f688bf 0xe120d9c81100c2)) (q (w 0xefc21385d98082 0x6cc30ac3c30bbb 0x6144e9828912ca 0x117c15382db0506) (w 0xb6c223841308d2 0x6ce16d8ab907f2 0xad44048abb084d 0x103c2f48543075a))) (q (q (w 0xa0c30186450b22 0x2fc06383f90546 0x20243a7445f93a6 0xa0c30282b51566) (w 0x274c05f80c707f2 0x104426a82b588d2 0xa0c006866308be 0xb6c4e982890546)) (q (w 0x6cc05f80c707f2 0x29ec224859888bf 0x9c440484270492 0x2a4405f80c713a6) (w 0x13560d9845f07f2 0x185432d8271143d 0x7141fc8a9113a6 0x103c26a87f50f56)))))) (q (q (q (q (q (w 0x193e03c81b308be 0xd9c35bc06110c9 0x135603c84d50c9e 0x1244327c0f9084d) (w 0x341c686250786 0x31c4e983f9135a 0x5bc0aa400d817e 0x2044095826b048e)) (q (w 0x7dc1dc85990bae 0x114026836d008e 0x18dc31680f3084e 0x11e54889d3071a) (w 0xee40dd836d1205 0x11c24c85d30b32 0x274c559865b0cf6 0x110423083f91522))) (q (q (w 0x844094404788d2 0xee4330862b0ca2 0x161413685e10b32 0x10402481f709e6) (w 0xf242478491084e 0x3402383c3077e 0x110423482b5030a 0x117c54884d50822)) (q (w 0x24ac03c81b3017e 0x215a023c3f905b6 0x25c41418351056a 0x1e41fc80470312) (w 0xefc1c0404785b6 0x103c55981298786 0x112c05f86051522 0x274c1fc8287143a)))) (q (q (q (w 0xe32095c2db02ae 0x1c620aac9d3038a 0xa1c16d82a503da 0x5541e183bf070a) (w 0x26b409584110f56 0x2a4403c89d30896 0xb6c1fc8287143a 0xdec1074047808e)) (q (w 0x1a4a095c427121a 0x3b405741558212 0x159c4b740af824a 0x12421341258bda) (w 0xd9c0b7c0610456 0x430a865d0c82 0x91e02989c48367 0x122c24881b314d1))) (q (q (w 0x1904324812a84d7 0x20540d9812b814a 0xad6245802d04d6 0xfe44048a97084d) (w 0x4ac1a8c02d13a6 0xb41a181b30cba 0xa0a095c9d307f2 0x29c0e189f50306)) (q (w 0x274c10a8a910f66 0x2f423541c38172 0x112e077894a842b 0x2ab40ffc28f03fe) (w 0x7d222fc3f902e2 0x28fc307802f0052 0x11ac0dc845e88d7 0x109c022822a88bf))))) (q (q (q (q (w 0x18ec30180f7036e 0x89e01d822688d7 0x1a8a18cc03b0631 0xec0f4448b8076) (w 0x135601d885483d3 0x20d217ac03b05e9 0xec44d45ed8076 0x18ae01d88ba8c4b)) (q (w 0x2392320c03b11ad 0xec47d46618076 0x1b0601d88ae8d47 0x20ca00ac03b0029) (w 0xec00d47378076 0x7e01d801e8037 0x2032133c03b04cd 0xec1f847918076))) (q (q (w 0x51601d814487e3 0x218a3dac03b1095 0xb7c1e5403b8076 0xa342cc40ab8156) (w 0x28fc49a80c88f7b 0x29240828120901b 0x8bc0c948338ece 0x212e205843e906b)) (q (w 0x55242ac4a913f1 0x288415785d101fe 0x1e9c14985bb0b8a 0x2043ad87a50e8e) (w 0x259c3d5812a82ab 0x1e40238615081e 0xdec4bb486387f2 0x29405384270b32)))) (q (q (q (w 0xb402383f906a2 0x11c03c812b0892 0x294404435190c6 0x70c3b0480993a6) (w 0x20243a741c38e9a 0x70c03c886306a2 0xd461fc8047005a 0xad23a7c0410455)) (q (w 0xb40e183510686 0x55403c89d307f2 0xd4602380b910aa 0x194c31f83c302dd) (w 0x3240e186190c3a 0x5be4e980070002 0xf0c42489cf1479 0x20245218427014e))) (q (q (w 0xf0c32741c393a6 0x1914324865b0c1a 0xc012802b048a 0x70e0b789d30386) (w 0x16ec08285c503d1 0x1ecc3b086e90f76 0x5540e187170e9a 0x9b42c541c38172)) (q (w 0xdf40f4c58506de 0x29c21385990bc2 0x5545218a7f041e 0x1f1c32e868d0172) (w 0xac122420f93a6 0x191c1dc820f004a 0x12443e38ab30c7a 0x11a40b781c30926))))))) (q (q (q (q (q (q (w 0xd44208846d0882 0x274c02383f902aa 0x55642a80b900f2 0x3dc0b7c367084d) (w 0x7c2107c3f90387 0xdfc55581e9106a 0xb6402382b70456 0x8bc5584351851a)) (q (w 0x8ac0d886550bd2 0xa341a8842706f6 0xe3431c84490b32 0x17fc305887f0ce2) (w 0x1e4107860f0c0a 0x11c16c846b0d12 0x2912107c3f913a6 0xf0c21380e9085a))) (q (q (w 0x1e41fc80bd041e 0xb420781550172 0x28f422485e6841f 0xe4c21383c30fea) (w 0x11c03c83f9041e 0x103c0aa885513a6 0xd0c2078967005a 0x19541398588841f)) (q (w 0xde452081b10602 0x9ac3468a3f0896 0x124c01689d3102a 0x109c03c80470922) (w 0x55416c820f01ea 0x103c4b381c507f2 0x274c2348a3c841f 0x9cc29d422b8882)))) (q (q (q (w 0x1664521828d12f6 0xee40db81b103fe 0x11a4559861f101a 0xfe443f85d308da) (w 0x1e416c89d3008e 0x104442a80790456 0x7fe1fc8155041e 0x1664338862d0155)) (q (w 0xae413985850bc2 0x25ec49a81b1056e 0x274c023846d0726 0x83c1e484110882) (w 0x7fc1e18427077e 0xfe40aa82d900f2 0x195413985868157 0x112c2cc83010bc2))) (q (q (w 0x175c3de40a7814e 0x8ae139897a83ff 0x8ac06482d9014d 0x29040d881ff0caa) (w 0x186c1dc868d101a 0x11b42348ab3102a 0x11c05584930922 0xb64107841113a6)) (q (w 0x29e03c83f902aa 0x2ae23682f90d99 0x83c20880a70e9a 0x1ada053c04707f2) (w 0x7141c6860f06ca 0x11dc23e89d3017a 0x2794016846100f2 0x294064415587f2))))) (q (q (q (q (w 0x274c1c6861f121a 0x259c0aa81c5005a 0x11c1fc846113ca 0x1e423b847d014e) (w 0x1b1c46087ae8193 0x2040aac74705f2 0x28f2107c0c9008e 0x8ae4e980790f56)) (q (w 0xdb40dd874f084d 0x8aa135c63b0c06 0x19ec03c84990712 0x274c05e80c304d6) (w 0x109a115c3f9008e 0x9ae1e186151012 0x9ac064822b014d 0xfe403c820f0186))) (q (q (w 0x18140c982828193 0x1d8c4bf8aab0c7a 0x2ad44e9804707f2 0x11c06482b5075a) (w 0x30c05e807913a6 0xfe4107846d0822 0x1224247812a817b 0x11b420880bd0926)) (q (w 0x83c023807907f2 0x1ad408282ec817b 0x3264ca82f90c4a 0x3240c9c2f90d7d) (w 0xe0a064c7e705fe 0x414090805d0efa 0x4ac064873d0db2 0x249c2498489091e)))) (q (q (q (w 0x1e423a8047017a 0x83c05384e30172 0xaec2b58312817b 0x233c278859512d2) (w 0x11ac32f83650372 0x11b403c860f10fe 0x11c4e989351486 0x29c0dc8a3f0e36)) (q (w 0x3261fc820f017a 0x4ae1fc80f51219 0x29e05380bd0192 0x29c3a680ab12cd) (w 0x22a449340a7808e 0x58a055c0a7008e 0xc7416482cd048e 0x1ad405ec293020a))) (q (q (w 0xb22064c2f90d7e 0x78406441138226 0x5f412e862a8193 0x83e18e82c902c6) (w 0x1cf435e86d9020a 0x6cc22f40c98192 0x11c1fc887f0cba 0x1e4247848913a6)) (q (w 0x1d320d9c2d908d2 0x3240d986cd05f2 0xfe43f888a9082a 0x124c0538475008e) (w 0x215c023c0790156 0x22143a3407987f2 0x103c4da8046814f 0x1784266407980f2)))))) (q (q (q (q (w 0xfe403c88f68157 0x11b442b4047808e 0x32610a841480f3 0x6ce14382d71439) (w 0x9e4312422b935a 0x9ae02f8384848f 0x18dc4d6824902da 0x2fc06289d3088a)) (q (w 0xad6023873a8507 0x5fc0bd89f30e1d 0x9be137816c856f 0xbb620e84a91095) (w 0x18943c8831f0659 0x9a426a431385e2 0x1d4c06282830da6 0x17f442984af0626))) (q (q (w 0x120423e84771492 0x1c842e4841d0952 0xa0e1fc82b50822 0x6742dd891f0e01) (w 0x9242ee860486a3 0x175c2ad8651147a 0x179c2f582430892 0x2fc13886d30c56)) (q (w 0xd0c1a88753018a 0x10441a0802d0506 0xfe405c87b90e42 0x1fc415a89d31282) (w 0x18cc137865084e3 0x234174816284df 0xfe4115408d8206 0x7064b981c08457)))) (q (q (q (w 0x1d7201ec07b0079 0x1644152428386a2 0x1c944478282856b 0xd043f880b9008e) (w 0x19c2141c3f90822 0x14d44f042e98796 0xdbe274817486a3 0xac215ac2b50bcd)) (q (w 0x20921bcc17f02f6 0xd421bdc01d0026 0x1dea1a8c5bb033a 0x5ba1c4c38d0456) (w 0x35c349416f81e6 0x22fc4084393819a 0x19fc4d68414888b 0x110451e84990756))) (w 0x4a41c38381008a 0x28f41df82d712aa 0x109c234844113a6 0x94ca3d0786)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(4,131406002446470),(5,609136625549358436973200851078),(6,17614197995917986568899581996653780998),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(26,125355601207437),(29,1040433780048076967),(30,59243416400319521383055493),(35,544992735355641897),(42,126457663250575),(43,15100870713),(51,100616656552071),(60,55531042127901),(62,7674638263315883761800),(63,8301958157414907936913),(64,15099961385),(70,67103426701360601070977159),(75,1035923583082487951),(78,56630687997974),(83,123151745187868),(85,4021845122763840856114),(87,26297162067843298661400595),(89,9187550532977523703905),(90,12950091770787864870978),(94,999899734738272415),(100,2150165700527083429826656962060294),(105,959367336615452819),(106,123159597981865),(113,8117535783463230546077),(114,17248813269),(135,31434395851961616512131080),(137,855784545655709831),(140,963870386419851397),(146,122106193754026809466961970),(148,51839470439953784771251630139589643392881302358620739997022797830),(149,463918596079673375),(155,1008893737839919200),(162,549711874340248885204465402004),(166,17614096576439003012277370320161398790),(170,123151745458228),(171,4464494902046164852741),(183,47834258989063),(184,222108194734179),(185,4685896367175817945126),(186,10847144907794660253702),(187,136354475966551),(188,572010485164728352),(199,3726494533608875917317),(200,10773348923201055662084),(201,100067705274396),(202,8560104498502420471974),(208,1031423832416747653),(212,810742502202318980),(213,97315302727697),(214,1026919682631049348),(217,4464503924088960884743),(218,2150190453584585897409895756611588),(224,727940178971584252433408524311),(225,47834259185671),(226,6174646341),(228,711654512695975969),(237,819750800968704134),(238,1035923583082487942),(239,1035927981531652230),(242,1108016912255041711),(243,66524144902180),(244,906210193905181372408134221865),(245,69825900970001),(247,1040435979809628310),(249,9076838516396282527879),(253,119989023840511190087385094),(255,53881573171255),(257,69825297080375),(263,999899733261787286),(264,1432213954964668446),(266,262471398990104467994314973190),(267,1806001728584532012),(271,121504558489687),(273,423386199232012307),(275,102266259734690),(277,1012671525351600718481382088725),(282,1067480668727222408),(286,688320656035441644330211852306),(288,963857188186193952),(290,5963285945831437142463892603076614),(291,99517681967266),(292,262470492369558261266127536146),(295,7248511027),(300,11990861078954968186946),(304,17614380564842425028692158333682303012),(307,1153021021282099345),(309,468418346409402375),(311,980480549788283978516755890204),(312,311997463817137342027762688085),(319,11274756136),(321,450664882657796472815768739894),(328,11953940565911115702276),(330,6980149284),(335,2555846082063747991168796903096350),(343,1098977826827509908),(346,50581293408292),(347,99516742271076),(355,100615380787239),(356,104465886920854),(360,7010587006257308090470),(369,16711139424),(371,999469),(372,32040297805993102333558828),(373,616568497283720817802066059390),(374,136345952116821),(375,6510329888),(378,99517480583325),(382,753747),(392,105011816611870),(393,1153021021751885983),(394,436899197338517535),(396,105014904504479),(402,81917374799922),(407,80273342496835),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(418,57181383319629),(424,1040457421158785193),(425,12027736550504854511622),(428,116561924366468),(429,104465886920863),(439,88859700516782703827542022),(442,117661570228358),(443,126457663250566),(444,134152566628500),(445,89620801962014),(452,20106723594520343998977902949198913589),(454,15053020595190753755202),(456,923326993851793540),(457,1008892638194090080),(458,6752183940747769995358),(459,932334193106534532),(461,92919269867653),(462,986377388634980484),(463,119989097627488584571437060),(464,119860593524899),(475,9150296699128104280119),(476,218259904036963),(477,99515802632276),(483,38387453479846891496267846),(485,1842030525603495980),(486,8523538511),(488,436900847075696657),(492,131401304367238),(499,15053020599039849799746),(504,1013429776952729733),(505,1022438075987951764),(513,69826370846779),(516,981902380739747986),(524,57179973738535),(534,10067542025),(546,144297005627761392682585259239464449220652),(547,52232909922324),(549,391847256200241171),(551,69826371084375),(552,67707742001203571594543246),(581,1040435979809554582),(589,8191070527389523140750),(594,45633491083284),(609,269902968419197943425664499758),(611,213861857525859),(615,6778691661),(618,1153018272503029917),(621,1062977070777794724),(624,1416241610797576531044503415009550893200752644),(634,468430991934283783),(636,9003056068993060806820),(637,131404995559591),(640,1071984270166769830),(642,125906229469331),(645,69825901404198),(647,56631627538470),(648,55531847475285),(658,125352782274665),(660,1107989974220185766),(669,2576128491667288936085707345477676),(672,468430992672546863),(677,14290539747243178506192709895837499396),(678,10662790090035141468204),(679,8188076117),(680,16846110906),(683,86321730224261),(688,57181383041069),(689,15906472108),(698,100616656642183),(700,16040706222),(721,9261089781600605954142),(723,544965795038674966),(726,53332622811168),(744,1107986125593870486),(748,468418346409451527),(751,1121500773102297238),(758,9003056068993060798660),(767,1751936540138848260),(768,9003056068993060470893),(769,1769950938648330244),(770,1787965337157812228),(771,55531041890345),(772,1751958533056086060),(773,1823994134176776196),(775,1842008532686258180),(776,3468379733113595944982),(777,4990047236500344315675665480597638),(779,3350797),(781,3252501),(784,8523359645637123842215),(786,12148129954),(787,81922072674356),(788,3350807),(789,11678269597),(790,3350811),(794,3318049),(795,3350817),(797,3219749),(798,3252517),(800,1153022121733275805),(801,3350821),(803,3252519),(805,3350823),(806,1769972931565568044),(808,1783483730447679532),(809,14352044320389790793794),(810,1819512527466643500),(811,83021987299382),(813,14499618272979467206722),(814,14942340130748496445506),(816,77378115468386087327735953),(819,118208171507848),(821,3252549),(822,247613398103503846055725809668),(823,3252551),(824,224307217989731),(825,544992186539229222),(826,14610298737421724516418),(827,544992186538844167),(828,80273342496875),(830,756685010740740136),(832,1026900988382969956),(833,954843394345042004),(834,80273342496894),(835,963850593599782998),(837,819735405523927094),(840,1035908187637710950),(841,1008886589873487968),(842,810728206269186100),(845,657604719426961424),(849,1153018273174143135),(855,118209782268063),(859,53331011903495),(864,1153025970359517329),(871,572010485164728400),(878,999899734335545494),(885,454894352381419561),(888,136900472651816),(890,118210252169382),(892,5704917069),(894,572013784035156050),(897,468430992404308006),(899,123314344747336099095494722),(901,172881056431560996360063363657586268348422),(905,8781695141208258961583),(906,126455112474729),(908,57180980633648),(911,69822476669742844266422359),(916,73752887527039391577047177),(920,1026913082138239016),(923,102266460979345),(928,1117012568181407864),(938,887309742778802308),(949,1116993323036344440),(951,8560329705973257527462),(953,8560329705973257527465),(954,4686017978109585170463),(955,30790016999444),(956,3837377684775725842509),(957,66524144902164),(960,1116972980930379896),(962,14647138180723541983236),(968,102266461036706),(975,69825297244231),(981,745557),(986,75262642858011976906588310),(994,14462814841979846115358),(996,262474119626695511910847709250),(998,56631157776466),(999,463924093772251215),(1000,1035927977974374454),(1001,8523595838),(1002,69825297047583),(1003,51682885672982),(1004,59379802611780),(1005,140749770711190),(1006,69825297276990),(1007,56631157776406),(1008,69825498374175),(1009,1121496924677243028),(1010,1071984270166614182),(1011,8523669566),(1012,4685896367175817945110),(1013,51682885394454),(1014,544969643463712790),(1015,3210012722792375951391),(1016,50583374045204),(1017,136347495604253),(1018,1040476),(1019,83021986971678),(1020,7248502869),(1021,53332622876752),(1022,136901277941812),(1023,10066501641),(1024,544965795038658580),(1025,968378385771675798),(1026,572017632124526614),(1027,86321730314376),(1028,1992383480595245744132),(1029,81919253839900),(1031,1116974629257904180),(1032,262470492037476332793191841836),(1033,100616454529047),(1035,855784546259771542),(1036,9003002016999425859732),(1037,127554691555464),(1038,69825297342526),(1039,116010759012502),(1040,69825901346878),(1041,1044934630963486856),(1042,711649014467035166),(1043,118207634505758),(1044,14429905059),(1045,314470321470415540720478142508),(1046,1121500773102272671),(1047,8188076061),(1048,262468981064678267941168398340),(1049,64682992198187303939334198),(1051,125352781979717),(1052,30790016999460),(1053,16040648878),(1054,21103644608692307073844409395480739884),(1055,8560320698775009263749),(1056,1026899886588960809),(1057,279253966913970214),(1058,3984965149814021595204),(1059,572013783363805225),(1060,262473515126851682402793218114),(1062,8523710556),(1063,125356540272694),(1064,51682885673030),(1065,6510313504),(1067,55531511914578),(1068,53332622434333),(1069,15906611322),(1070,1121526065091354820),(1071,20272877118753166036968185995280793650),(1072,141302344646748),(1074,53331011903496),(1075,936841640957542536),(1076,9003056068993060470853),(1077,12147736604),(1078,57181114777668),(1079,59379802611732),(1080,59380608049220),(1081,495453140528291910),(1082,6174711876),(1083,2251609940426824538008949281472556),(1084,1040492),(1085,69825297104947),(1086,6715317457704702353462),(1087,123315119551120691188899906),(1088,69825498177565),(1089,69825901289510),(1091,50581293408276),(1092,572010484828708881),(1093,963862685744357416),(1094,75566940623001156706558099),(1095,827484),(1096,382836758209249309),(1097,572010485164269597),(1098,8188108892),(1099,6510329948),(1100,6510329941),(1102,8523620437),(1103,69825498636317),(1104,963886878959607892),(1105,16710811732),(1106,8187977757),(1107,57181383393316),(1108,47834460299284),(1109,47834460495901),(1110,4058752127208035762198),(1112,57179302404104),(1113,69827176489054),(1114,46734747344916),(1115,1121523316177813670),(1116,16643981404),(1118,9003074083391569952837),(1119,468430992873758767),(1120,8523522077),(1121,1107994922022486151),(1122,2576128490155799620174094440783916),(1123,572023680378134576),(1124,9002835366219214913669),(1125,6752080354657738408023),(1126,100617059352726),(1127,4058752127206894788649),(1128,1153058410180968679),(1129,824257697989820468),(1130,69824827285535),(1132,8523726942),(1133,74357424264358147099336872),(1134,999525),(1135,69825498677335),(1136,9076838540034976899143),(1137,12818833502),(1139,57179168186376),(1140,572014334193623078),(1141,140750240473255),(1142,9076838520244908998831),(1143,53332622925904),(1144,1117010367547162744),(1145,572004987136368662),(1146,6778789973),(1147,55531042127892),(1148,12214566966),(1150,1035944471051493460),(1151,69824827342879),(1152,1121500773102297223),(1154,83019436843093),(1155,262474118076966323544475885574),(1156,6752080354657738432599),(1157,604186074354943536044875022504),(1158,56630687973398),(1159,9150287688078209990676),(1160,9150400294014161690706),(1161,66527701630993),(1162,74960153004551357302759509),(1163,9076843046387410083975),(1164,614092617205154558101236809894),(1165,8523726910),(1166,9002970490152766570623),(1167,124806717800596),(1168,468418346275381265),(1169,32439351549988),(1170,1040485),(1172,125358553686100),(1173,46734747541533),(1174,136354542321748),(1175,100616455315606),(1176,9076838540037124833391),(1178,3837174991453258162181),(1179,86321730297989),(1180,55529095733289),(1181,4949452701289053749914950640992326),(1182,38387896201707409774387255),(1183,57181114761224),(1184,55531511930965),(1185,69825498669118),(1186,373832857690759190),(1187,1116994974048518160),(1188,50583642480660),(1190,1107986125593763990),(1191,118209782390943),(1192,572017632325591071),(1193,7674638254518985359493),(1195,2066283061725517496327),(1196,69825968529475),(1197,6494033123002691993736),(1198,69825297080351),(1199,7181500496),(1200,572016533284118608),(1201,57181383442500),(1202,107),(1203,876636),(1204,753723),(1205,69827176046639),(1206,6510256195),(1208,58830852235300),(1209,468430992672219143),(1210,8523702366),(1212,1153058410180968631),(1213,3837174995301750185989),(1214,1026940575633997924),(1215,6174416941),(1216,69825498431519),(1217,968378385771700374),(1218,20272877106370138091775182026859233286),(1219,753755),(1220,981902380337037398),(1221,59380607868999),(1222,122408425186410819356295234),(1223,119688342092277903713206338),(1224,906210193905181372407999758382),(1225,57181383295024),(1226,12148039708),(1227,4501446951832817950743),(1228,9445687828371732676624),(1229,7248511067),(1230,609136625549358428175966994566),(1231,1035914784237543454),(1232,468430992672694351),(1233,436893149621911583),(1234,9076653868811560542377),(1235,1941596),(1236,9187519006128649724039),(1237,59380608016432),(1238,15089819494550180372486),(1239,572024229798355023),(1240,119687567256963715040862274),(1241,1040432131183132807),(1242,6980149316),(1243,6980149333),(1244,486445940870610961),(1245,6752183940747769995334),(1246,122602056810576),(1247,6913015887),(1248,172881056776399106286575917414674170265604),(1249,53332488200209),(1251,53332622434321),(1252,572010485164671007),(1253,1121527164602982497),(1254,1153058410180960485),(1256,436899747228540957),(1257,67),(1258,17613609726801645310645872814238875652),(1259,92918800089233),(1260,549493036112338997),(1261,1044931881915957383),(1262,2150175605558518084890695901233196),(1263,14295171158),(1265,6308945987),(1267,8560329682331811217544),(1269,10067443733),(1270,7932955736241568268438),(1271,1040432131183288470),(1272,117110136520868),(1275,54432000286740),(1277,1031424932129874068),(1278,3468379729814993813526),(1279,756674014751826021),(1280,954849442665644116),(1281,1040435979809603750),(1282,7248535643),(1283,884795),(1284,954862087519248519),(1285,9150292207624044707960),(1286,267427088340627182875866153004),(1287,1040457421293019305),(1288,1035920832222511120),(1289,1116979029250982008),(1290,252559716987521837668862312452),(1291,8523620381),(1292,262463237744553761983627837444),(1293,414361955600842797),(1294,3210102794784923336711),(1296,125906229543045),(1297,1107986125593895081),(1298,468430992672743462),(1299,14610393324560650289196),(1300,127005875388591),(1301,572010484694507549),(1302,490949539357368390),(1303,130306356584580),(1304,69825901371479),(1305,69826371133527),(1306,53332153114644),(1307,6778749013),(1308,73753035317191151713550472),(1311,391843957598109715),(1315,711654509541834814),(1316,117658348167263),(1317,6509797393),(1318,423386199231815687),(1319,74357719601440899416244374),(1320,9076870067985376010409),(1321,53332152672285),(1322,7248551965),(1323,6778789917),(1324,792726454291169425),(1325,2150158272886700134584118252052486),(1326,2028404385377269767271806780194822),(1327,9445854496202494558262),(1328,60480119644208),(1329,572017632325853246),(1330,136905774579814),(1331,1008926177124515936),(1332,262470492037476332790507159556),(1333,468427693399597124),(1334,4685936896273862271023),(1335,3726494533608876089364),(1336,118211661512887),(1337,98962220974100),(1338,572024230133956687),(1339,51682885648463),(1340,69824827506767),(1341,247617931981227830882779701269),(1342,454894352247177261),(1344,119687567288493311217205314),(1345,46733002711069),(1346,2150158272886700103058918511525892),(1348,9076870067985173766183),(1349,8523669598),(1350,74357719596934552016576681),(1351,572013784034836521),(1352,7181320242),(1353,1071983720276615337),(1354,69825498636350),(1356,14966071388),(1357,73753182900152593737392292),(1358,60480119504941),(1359,609138438938087858917432672390),(1360,549473243359518746),(1361,67077592121421),(1362,1108003718115508390),(1363,4685909894469455093815),(1364,67076048461901),(1365,1783483730447704105),(1367,382836758343491613),(1369,14610298739071461736514),(1374,123159665344633),(1375,123159664599125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274c22084910711 0xdbc2cc438988d2 0x9c4236886a86df 0xc8411344498ea6) (w 0x71c31543218646 0x1c84377831106b6 0x283c3e043238ece 0x3b4213890d06ba)) (q (w 0x1e0c1a588370c0a 0x105222fc3f902de 0x2acc22f816f001a 0x11041fc83230922) (w 0x11a43c180470e76 0x1d9c138846d0da6 0xe24094416f8892 0xfe417c87530366))) (q (q (w 0x1b4c23084690882 0x1e0c0b7827108da 0x7c00d80208253 0x4bc0a2416f802a) (w 0xc8e2ea844c84e3 0x1c4035812f0d29 0x51637b8121028a 0x3221c4c8570dc9)) (q (w 0x116c1fc835f0492 0x29ec2ea85988193 0x2acc20888570492 0x116e18b82268893) (w 0x20da22fc4630da5 0xfb41c386850a0a 0x1acc02e807100d6 0x1b4a235c9d70242)))) (q (q (q (w 0x11ac05c80d91152 0x4a43a987d701d2 0x26d2235c0470e76 0x1f0450787b9106e) (w 0x11c39d835d06ca 0x12461fc87670846 0x1e0c06386050891 0xd7c07781b3050e)) (q (w 0x1f5c1fc84910846 0x922224c12908d6 0x1054209846b88b2 0x124407784230892) (w 0x4a43eb878307f2 0x11262b585888253 0x28fc225824d02e9 0x124617c86ba82eb))) (q (q (w 0x24340ba860f0186 0x1b5c05e87250386 0x192c1fc84750926 0x9fc393812910fe) (w 0xd2c1c14499808e 0x294090860f00ba 0x21fc24c80e90842 0x1c940e180b90e4e)) (q (w 0x4a424986d7017a 0x12661fc804708ea 0x1c9449e82150921 0x12c1b2873303de) (w 0x1f5c21182ff01d2 0x1c9c2e984990bee 0x4a402383f914f2 0x3bc4868174842b))))) (q (q (q (q (w 0x192439281c30c1e 0x1b5c32e838d017a 0x1c9c23a84930912 0x2bc064449184fe) (w 0xc7435d887b0dae 0x1c9c0f782f905fe 0xd9439983f90826 0x1c94077846a815f)) (q (w 0x108c074804b015e 0xeac1a584910fae 0x29e410a84150826 0x11c1fc87270e46) (w 0x73c50140af8252 0x17bc184836e8193 0x5c210ac2bd057e 0xb74055859909ca))) (q (q (w 0x2ae2e985f3140e 0x94c18780ed0491 0xf14198865d0cca 0xb761fc84230be6) (w 0x2ac16e80ef0491 0x17cc19883c50cba 0x11a422c84150846 0x174c3e987f10fae)) (q (w 0x64a055c12907f2 0x1b220c9c28308da 0xbe446085e50aaa 0x7fa141c5d313f6) (w 0x231429d87e702e2 0x179412185550ab6 0x2aa432e83f90c4a 0x274c24784890ba6)))) (q (q (q (w 0x64e09482830326 0x4a40c988c11329 0x109a141c0b90327 0x183c077828f10be) (w 0x1afc16ec34b0692 0x21fc01f8575082a 0x37423480210d6a 0x64c3f880d9019e)) (q (w 0x274c1fc85d31152 0xa0c09484890926 0x40c0904193815e 0x3f4138428380d6) (w 0xa3c2aa885e84e3 0x1cf401183670c1e 0x3a40828695084e 0x1af4229814504e2))) (q (q (w 0x2aa446087f50bca 0x274c1fc85d310fe 0xa0c37b848908ea 0x4a405784930db2) (w 0x1e4435141458326 0x15d416e873c86df 0x35c0668695007e 0x21fc55486bd082a)) (q (w 0x174c0a280b91152 0x124c24481930db2 0x274c057812907f2 0x64e18d845a828b) (w 0x1a5c16ec40f11cd 0x1cc17c88c10fea 0x1f5c074812100ba 0x2bc0a281290156)))))) (q (q (q (q (q (w 0x11ae05c80aa88b7 0x1fd222dc14508b6 0x51409480ab05ba 0x48402e80730d3e) (w 0x2bc0a287d701d2 0x2ae0a2846b08b6 0xd2c20a80250705 0x5161a58a84815f)) (q (w 0x9c216ec56f0be9 0x1041c1445b803a 0x217a020c367084e 0xccc1fc85d308b2) (w 0x283c41d8a5088d7 0x11a400644918b8a 0x2ac1fc8041082a 0xfe420881290912))) (q (q (w 0x12662168386801b 0x73c31588e90d95 0x1b7449781af02fa 0x11d4082812908da) (w 0xd7450786e6899b 0x27ba272c427121a 0x5c43738599050a 0x139407484211376)) (q (w 0x124c1fc83490dca 0xeac32e81290ba6 0xcc4094848f0912 0xa1607484e482e3) (w 0x5c600684cd02e1 0x25cc35584911421 0x109c1c289c107da 0x26b44eb824900ba)))) (q (q (q (w 0x1fc405c80bf13d6 0xcc4055812907f2 0xd0c1a581050dba 0x11d41a1838d0692) (w 0x123c00681710662 0x1a62266c1290912 0x174039838507da 0x1fc405f89eb0492)) (q (w 0xe2414283310156 0x124c1fc8171099a 0x5c600681290912 0xcc4124828b08d5) (w 0x1c434542498692 0x1bec141812104e2 0x51414582aa850b 0x35c066868b007e))) (q (q (w 0x3a41738191050a 0xd2c1a48249084e 0x124c36d8475008e 0x122424785d31552) (w 0x1afc198887f0c86 0xfe405581291256 0x34207845302e2 0x161a006c1290fea)) (q (w 0x1b7431541718ade 0x1aec39281050de6 0x11d405583f91256 0x3409484930dae) (w 0x1814559400d808e 0x105420880bf018e 0x2aa422c8248850b 0xf14124c2850ba6))))) (q (q (q (q (w 0x274c211804b11b2 0x31c50c404b87f2 0x12c3fa428b817e 0x3405581290fae) (w 0x5f4497837a801b 0x29e4124404b8032 0x19c2124c12907f2 0xc0c326859914fa)) (q (w 0x1914325824d0bde 0xd9410a82bf057a 0xa1c16b83f90842 0xaae1d38380842b) (w 0x3bc3078145071a 0x11c10a8427015e 0x344e983f90366 0x4a424784890156))) (q (q (w 0x6cc1248850808f 0x344e980ab07f2 0x4942c24047808e 0xe341a783a5075a) (w 0x4a41438489091e 0x31c305822b0822 0x104c05f89d30366 0x2ac00683f9008e)) (q (w 0x2bc3858850815f 0xa1c02384110826 0x4a44e983f90366 0x364b2800d0156) (w 0x1904023c2790c55 0x1bdc3f1871c8157 0x2c28140af82f6 0x21a41c1400b8a6e)))) (q (q (q (w 0x85641d84fe8253 0x8ae012802d127d 0x1eda124c2631075 0x1b4423689fb10ae) (w 0xd3e05c83f905f2 0x1a4c4128a2b0041 0xdee082810901fe 0xe2614982af0ba1)) (q (w 0x1f8c0cd843d06f5 0x17042db82f90712 0xcb20cdc0b9069e 0x1b642fd831d008e) (w 0xd3e23f84930e8e 0xa6c4f786fd0e95 0x241409080710d2a 0xfe4033843d0e8e))) (q (q (w 0x17ec0554067869e 0x19e05c8066869f 0x11fc1bdc43d0e8d 0x12d40b386d88713) (w 0xf4434f43a5820a 0x118c1d280b913ae 0x1af41c4843d0e8e 0x2bc0cd875100ce)) (q (w 0x288c31240678172 0xa4c3e585c10337 0x2e405780670ea6 0x344874067801a) (w 0x64c4d2438987f2 0x170414982af0c4a 0xa4c0cd43a58b6e 0xe2408d83a48337))))))) (q (q (q (q (q (q (w 0xe9408d8378874b 0x66a1bcc3890b6e 0x17041bc82cf02fa 0x19c14982f90712) (w 0x1f9412487728337 0xb3c2d782c90a6e 0x118420943798b82 0xfe41a787470713)) (q (w 0x174c44a43a58dee 0xe9445486bc874f 0x34033819b0ea2 0x66e29b88d080cf) (w 0xe9607e81030f01 0x1e021d6c49f0e81 0x1c43c043c580d6 0xe021e8c2830242))) (q (q (w 0x218418944218752 0x1bb417c86d108da 0x10fc38e87cb11aa 0x19c3b2841d0816) (w 0x3f43454313801a 0x127e21e831288d7 0x2a9a266c46110ad 0x1e436344e588c2)) (q (w 0x16561fc84e50ad7 0xbe41fc85110ad5 0xed42b1449f893e 0x15ae2e6820c8a23) (w 0x137426c823f0a21 0x67429c85b7123e 0x144405c88b48a23 0x17761fc875d0d7e)))) (q (q (q (w 0x10f43d284e50f71 0x28bc26c45118a22 0xfe445a86c68bd3 0x2e421e83890bdf) (w 0xbe42ee83f90a22 0xc4e0338313093e 0x1d7a24fc6051501 0x5c2288c75b1462)) (q (w 0x156426145dd92d6 0x2c00781ac8987 0x166c104820b0462 0x11c400f460d8b3a) (w 0x13943a9401f88de 0x19c39e843d0e8e 0x19e00683130ea2 0xdd40e5857909f9))) (q (q (w 0x982189c5bf0016 0x9442fa46158b1a 0x18fe1ac85ec8c3f 0x134a310c62109fd) (w 0x13142cc84150546 0xa8e1a4806707f2 0xde2269c5650a01 0x12f41384379839e)) (q (w 0x9c638e83d1097e 0x73c00543d18172 0x140619087b48017 0x1a12235c10308d5) (w 0xcea321c10301fa 0x1c411a464f9186 0x95c0ef4235876a 0x1efa0efc20d0412))))) (q (q (q (q (w 0x82600687b70546 0xb2437682ff11fd 0x174c10481cf125e 0x282c1384209801a) (w 0x124212bc39b0aea 0x1efc151c1cf119a 0x95c37684931166 0x245445586d10412)) (q (w 0x19c3d687cb0ba6 0x23cc3d74209801a 0x3a408285fb0dc6 0x18ac45586c684af) (w 0xed6386831d102e 0xed437184931165 0x1ebc1bc85d30f4e 0x19c10482570bf6))) (q (q (w 0x1edc0cf82048413 0xcac31589b70396 0x22ac368809d0f7e 0x1c4074871d00ce) (w 0x1f2c46a86ed074a 0x51420a41cb801a 0x274247848901de 0x95e2e983f91166)) (q (w 0x276c29a88f70f6d 0x95c3df81d10656 0x9c40668781007e 0x22ac368839b07a2) (w 0x1f2c46a86ed0396 0x19c1fc87ad0eca 0x72e10489d3001a 0x67c12bc4c91471)))) (q (q (q (w 0x172c2e689b70f4a 0x1c4074809d0f4e 0x1b8c08180fd0d26 0x17ec3ad87af11aa) (w 0xa12138c2090396 0x3bc07b83b5828a 0x22cc04e848f0912 0xf462e989d307f2)) (q (w 0x13242f6838f0625 0x239c1a083490f4a 0x275c141805d0d52 0x2354371841d0242) (w 0x19c3d783d10f4e 0x744195820a8627 0x17341898393023e 0x1e9c45586c70b96))) (q (q (w 0x17ec3ad87af07a2 0x19c10481cb04e2 0x72e29a89e6823f 0x20420e8c56d1021) (w 0x47a104c46908b2 0x95c0ef427185da 0xed20efc5b5033e 0x95e1fc847d08ee)) (q (w 0x3a40828a490fad 0x1c42b542ed883a 0x9f414d8685046e 0x12c2ba8501059a) (w 0x120423f8a490622 0x12e2e082b3083a 0xbb40258899023d 0x77a025c11f04e2)))))) (q (q (q (q (q (w 0x20dc20841df8a72 0x3f4342807103be 0x107423f8a490206 0x3a43eb846107f2) (w 0x77e08f82710096 0x1c41ec849b0d09 0x4844eb82830da6 0x272c20980b9018a)) (q (w 0x215c04e87b90f82 0xa0e230806707f2 0x3bc12bc0f704ad 0x11fc52487670506) (w 0xa0e033841d08ea 0x225a176c46111bd 0x47c23082710506 0x12e4e9804b03be))) (q (q (w 0x2ac26a83b70ec9 0x47e38e88ab0da2 0x22ac3c882f30da1 0x12c3e5871d023e) (w 0x2a08fc00d00ce 0x16d44bc400b8b82 0x3fc16741df8a72 0x2c48b860c84e3)) (q (w 0x66c2ce85c1039e 0x1b2a141c1df0a6e 0x1e9c388834f00f2 0x13141a4896280f3) (w 0xbcc141807885e7 0x1e615083f9083a 0x1654371804709a9 0x1d6c3d7870d11aa)))) (q (q (q (w 0x2042023c079087a 0x11c0334079831a 0xfe4266811f0096 0xa0e05586c8808f) (w 0x77c179c43d0f49 0x14441e887a68627 0xbcc2da819b087a 0x12c08f80470626)) (q (w 0xc4e08f82e300ce 0xa0e3ae870f0505 0x16d40ef819b0a21 0x12a427288ab0506) (w 0x11c08f804b00ce 0x11c3dc819b8626 0x2fc12b809c808f 0x299404ec7cd0826))) (q (q (w 0x14e42da85cf14be 0x12c03383f9008e 0xc4c23089d3023e 0xdac53440478336) (w 0xd74269404b86da 0x66e08286ec823f 0x1b4a0efc83b1395 0x10f43ad4257818a)) (q (w 0xc4e21e870c8507 0x24821a7c18709c1 0x624268436d87d6 0x6e416a88428727) (w 0xede0328864876b 0x512004c0091339 0x8dc0d441458662 0xf4604582268663))))) (q (q (q (q (w 0x18521ecc8910da1 0x17e42fb856f0ada 0xf84259441192ba 0x126e29087b6882b) (w 0x1cc2262c2db04fd 0xa6450144cd8a5a 0x206c3c8820a89a7 0x13864ff87b88417)) (q (w 0x32280c52d0e75 0x144c00645118a56 0x15ae08287da8a73 0x1b8a10ac2150a05) (w 0x144c3d84595863a 0x18562e28a4e8c1b 0x47a11bc23709b1 0xc84245411f835e))) (q (q (w 0x13f40ec83748643 0x21da332c57909fe 0x614152467b8ad2 0x1a2603081f68cff) (w 0x2a7a34fc0690f01 0x23e047808b04ca 0x2882132c0db1401 0x41423546bd8526)) (q (w 0xd16290834488d7 0x271a19ac3351061 0xcdc42446fb890e 0x23600b808c866f) (w 0x12a261c5430985 0x151433d404b8666 0x23e12e808e8cf7 0x5d22d1c5ab0b45)))) (q (q (q (w 0xd9c0a64007800e 0x5d616a834e829b 0xcda130c97104c1 0xe6404643378a8e) (w 0xd3e066845a811b 0x29a20a6c3330299 0xeb2199c3e500c6 0x124c37643ad893a)) (q (w 0xe04199838288b7 0x8a432843338a5e 0x16ae2bb8374893b 0x1c0639d851b0f81) (w 0x1c2e2d285af0599 0x14363dc850d0f81 0x1242306c51f0c19 0x144c3a5449184c6))) (q (q (w 0x5fc0be82ce8e37 0x1d060ea82268e63 0xc823a7c1870489 0x26a190c5c50e62) (w 0x26e099815907e2 0x1dca0acc08902c5 0x2e29b800b00b2 0x184a1f8c4c91535)) (q (w 0x2a4a309c1cf0b8a 0x1ec04d44918922 0xffc1a2867480f7 0xa9a04dc4250f0a) (w 0x16bc50143458512 0xd742b282ff0a0e 0x109421488050fba 0x47c40247318b8a)))))))) (q (q (q (q (q (q (q (w 0xafc0268428823f 0x3a4398476381ee 0x1ec602c82c88efb 0xa422d5c5ab0a05) (w 0x3a416346698cd2 0x6240c28004858f 0x9aa3dac9d3050e 0xffc212426b87da)) (q (w 0x186406547bb8912 0x289a2ffc9d30bfe 0xf942c585890aba 0x1e122aec6751556) (w 0xa92079c60501e6 0x88a30cc5ff0056 0x100421242238802 0x210a3dec5ff1012))) (q (q (w 0x108a3ebc3090362 0x20163ee85f911c2 0x202606880df0d25 0xf12406c4390e8d) (w 0x3dc4ab43c580e2 0x17dc20f8124902b 0xc0c2ed8403057a 0xa1c40a81750c16)) (q (w 0x206e0c9848a824b 0x22f2418c03309bd 0x3040c748358aa6 0x9fe16a827e831f) (w 0x3d4249830b0c21 0x20de18186548c23 0x20540dc8a3f0bfd 0x6e43bd8935050e)))) (q (q (q (w 0x212e11185fe9093 0x1f3242ac105125d 0x106a42fc8b30b1e 0x3b4079486381c2) (w 0x25d43e340ed8f0a 0x91413988c481e7 0x18c49f802f03f2 0x217c20087dd0c1e)) (q (w 0x91632e8649071a 0x137c26d84c90a79 0xd042a981830c93 0x194490858b03f2) (w 0x59c377486984ea 0x4fc3bd48778da6 0x21ee2b3844e827f 0x1a1230cc6190ef5))) (q (q (w 0xd7c04d487f81a2 0x8ae11585fe8137 0x5ec0be8a590d35 0x221600e80130032) (w 0xa421cfc0ef073d 0x226e1c283810052 0x1f0230cc2870c31 0xc5c26948af8a32)) (q (w 0x251448644d38416 0x22b415c84f2916b 0x6bc49786e28573 0x22b4279849301d2) (w 0x22ee1b2856710be 0x17e204dc09b0851 0x171429448bd8aca 0x2942ff4529839e))))) (q (q (q (q (w 0xd5c40c81a0919b 0x196630486588343 0x1eca208c81d0821 0xfa44af43938726) (w 0x20661ea81628f67 0x151c2a2851b09dd 0x234628d84ec903b 0x1792252c4a50825)) (q (w 0x6c44ea45e58986 0x23862eb884311af 0x19d4559845d0bfd 0xb7a472c9d30c0a) (w 0x14bc5304127824e 0x1de1d8807691d3 0x108a169c10d05a5 0xec64d083bf0b26))) (q (q (w 0x161e2aa85230b0d 0x13fc27e805b03b5 0x76e12d88ea80b7 0x246212dc43d0f41) (w 0x1d02475c35d0aca 0x1d06264850702fa 0x17e2479c30d05b9 0x297247bc4830ada)) (q (w 0x13f247dc55b0aaa 0x240e2df84c90a66 0x1ef2401c31d1005 0x114c4d347bd9096) (w 0xd5c0d0891f09be 0x10920d0c5bd034e 0x194422183b9132e 0x80c2b682530986)))) (q (q (q (w 0x174c46c87d31166 0x107c15e44438ab6 0xee432a828d03fe 0x19d432e82dd0fce) (w 0x110c2478441118a 0xebe2ad83af0ba6 0x82221c4570719 0x1184233868301c6)) (q (w 0xfb443440e388a6 0x1e54518878c920b 0x243e451843d0f12 0xabc0c988ed0c49) (w 0x16dc48782930e0a 0x7cc1dd42af8b82 0xa4c48782af0236 0x294c45141f38b82))) (q (q (w 0x1b7a157c43d0f12 0x1b0c2e082af129a 0x170416781d904ca 0x23b629984dc855f) (w 0x10dc21e88a10f11 0x176c13049158276 0x17dc4a1856f0b1a 0x228c23f88f714c6)) (q (w 0x1cac0c485090ed2 0x76416482ff0a6e 0x1d0c48a86c304ca 0x7ce21e878903e6) (w 0x14602888bd0a0d 0x140a130c43d0f11 0x17040f986150492 0x76416482af0b5e)))))) (q (q (q (q (q (w 0x7ce48a86c304ca 0x10dc1e982630cc9 0x1e2c29989a90c2a 0x9940ec82c903e6) (w 0x16bc2e089150d86 0x7ce08d8795055e 0x5a4090806d0d49 0x9261f4847f0972)) (q (w 0x1c1440d82330659 0x1a0c02881208467 0xb0c18e86df0492 0x16bc14d823305fe) (w 0x1e5423f81f30b82 0x14621e87891146 0x1b0c33080750241 0x76436f824914a6))) (q (q (w 0x87402882cf129a 0x1704382881b0432 0x228c29b879503e6 0x1cc2028c43d0f12) (w 0x18ac45041f388fe 0x14407481f303aa 0x10dc21e88a30f12 0x1462e687950e0a)) (q (w 0xb2c2d785ab0fc9 0x1b0c193862b03aa 0x170438285cf1102 0x1e5408681050dbe) (w 0x28ca0f9c0510212 0x1674119c0b30aca 0x144086878703e6 0x1c1431541f38f2a)))) (q (q (q (w 0x122c13186148493 0x924157c21903aa 0x1b0a028c05103e6 0x1e5402881f3942e) (w 0x1754261405184c2 0x119c4b485e70493 0x9262eb824884c3 0x243a161ca310f29)) (q (w 0x91c102405180a2 0x5f40ef88b6848f 0xeac15541df8442 0x15542c1889a8557) (w 0x2d605a8496864f 0xcb60bd817f13e1 0xa1c05f80c70a95 0x6fc33b82be892f))) (q (q (w 0x194431e86050322 0x7ea2a5c7170dfe 0xfac24c41fb817e 0x6fc1b484f28933) (w 0x105c05c84988b57 0x2fc1fe84128933 0x16ac24c81450b9b 0x1c5c25985f108f2)) (q (w 0x1a6c28c846107d6 0x128c0b187210112 0xbfc00c8013003a 0x84062877a8933) (w 0xe84250815f0266 0x64009801d0932 0x1504408413385fe 0x1c5c37f859307f6))))) (q (q (q (q (w 0xfac4de81628743 0x4c00e869b0122 0x5b2048c2210032 0x11d425a87210a9a) (w 0xfec19142218e2e 0x12d40b686310cb6 0xafa191c7170dfe 0x180c0df83690bb2)) (q (w 0x214c0b684af0c62 0x8840af81230646 0x118450d80910126 0xe3c17f82870dfe) (w 0x1dec06280c7017e 0x1fdc09983a30a32 0x6400e80130d0e 0x10dc38e40918daa))) (q (q (w 0x10d438680910247 0x4c00c801d0d0e 0x4ce28c83848123 0x1a1c21b877b0f01) (w 0x125c00c8013003a 0x1bfc0488843037e 0x24416b81228123 0x4c00c801d0d0e)) (q (w 0x48e21986828123 0x4c00e86870122 0x2ec2a540918032 0x1dec41c8a1b12d2) (w 0x63e143818f08ce 0x1a6c02e83eb0265 0x994110c9d70242 0x143c0de818f0d72)))) (q (q (q (w 0x1bcc21c870d06ca 0x64009801d0dd6 0x74110418f8816 0x23820dec0190026) (w 0x297432a858d0a82 0x119c50d89690bce 0x30430582870e2e 0x88637f877b0176)) (q (w 0x884191c4390e19 0x64009801d0042 0xd940de42218a32 0x6f4424867c837b) (w 0x88409d84390e1a 0x146427a818f064a 0xa1c00c8013003a 0x10ec38e418f8816))) (q (q (w 0x6f20c7c18f037b 0x63e0c7822185ae 0x10a42c784011309 0x1bfc27a8365121a) (w 0x3a411082870e2e 0xc962848091031e 0xa0402e88b10d35 0x1bcc103820b06ca)) (q (w 0x7428c82bf0372 0x5f40bd80190026 0x88419281bd044a 0x244143818f01d2) (w 0x1c342728684831f 0x64009801d087a 0x1c74048818f0e0a 0x2440c787050a72))))))) (q (q (q (q (q (q (w 0x1cc473869a8123 0x64009801d00ba 0x4ac21b8686831f 0x24400c8013003a) (w 0x6f621d86828257 0x64009801d0256 0x1c2430886848257 0xb5c00c801d0026)) (q (w 0x7400986830866 0x4ac3c080910032 0x88600c801d0026 0x54e25981530975) (w 0x11ec18a81490899 0x1be41f383a10baa 0x118450d83cb02a6 0x144c14387170dfe))) (q (q (w 0x526183830105ae 0x13a419a85d513b1 0x4cc1a58343028a 0x8141f6805d031e) (w 0x1c5c0be817b110a 0x3c407588430442 0x1bcc0488287057a 0x1e0416b8519076a)) (q (w 0x6400e80130256 0x1a6c47d89128267 0x3c409982690502 0xed415e86f301d6) (w 0xb5c04882870dfe 0x74009812b0f02 0x10d438641338032 0x88429c86870292)))) (q (q (q (w 0x244099812b0f02 0x2460098019003a 0x159c3f388131159 0xc7447f88248257) (w 0x64009801d05fe 0x1f7c24988248267 0x4cc16480e908d6 0x1a2c39088290e12)) (q (w 0x64009801d0122 0xbf4209409182fa 0xadc0a4c0b90267 0x10d4386846111ea) (w 0x5ec37b89f10e0a 0x1c1429c868702fe 0x5ec04886f713e2 0x6400e801302fe))) (q (q (w 0x10dc3f88708831f 0x27c4382899508da 0x1c742db82b10172 0x24437b817f031e) (w 0x16344d7409182f6 0x15c41b0851909da 0x1c220c7c0910e42 0x1c7439084371462)) (q (w 0x123c46c418f831e 0x89621a86868443 0x1c3439085710442 0x64009801d031e) (w 0x5ec27c40918122 0x63e26c85630302 0x5f40bf85c705a5 0x1a4451887208443))))) (q (q (q (q (w 0x4c0bf801d1406 0x884384817d0032 0x1c8424388e282ff 0x640bf831d104a) (w 0x743458013003a 0x26a0bfc0190026 0x1a4204dc7170dfe 0xd344b142218122)) (q (w 0x1484212809b0b26 0xade0ef82208137 0xb4e00c8013003a 0x63a18ac09b0e1e) (w 0x63e0c0817b0436 0x9141c3883503d1 0x14d433e82d900c6 0x19743c2868d031e))) (q (q (w 0xd7c1b384650cea 0x1c441ff84290966 0x6040bd87df084a 0x5fc1f487170dfe) (w 0x14ac00686830b72 0x7400983150f02 0x26e04d870f0032 0x10ec0c7c8f50e09)) (q (w 0x4c00e81df0d02 0x24604887110032 0x8ac17c877b0d29 0x3425984670d72) (w 0x3bc04887810a56 0x4c00e809b01ee 0x2460bf83e90032 0x4c04881230d0d)))) (q (q (q (w 0xfa43fd8019003a 0x26e32c82768123 0x1c8423f84330d0d 0x24400c8013003a) (w 0x4c00e822083bf 0xc0c201421b8032 0x1a040ef818e8443 0x63e00c8013003a)) (q (w 0x8ae0ef84610e09 0x213418183090985 0x1c843f384790906 0x4c00e85c30d22) (w 0xe02122c6ff0032 0xd741fe8061028a 0x14d428381ff0cfa 0xee42b284c309fe))) (q (q (w 0x1f9c2fa82dd0e22 0x156c2ac8675118a 0x4c00e884d0ba6 0x1bfc0c0817d0032) (w 0x5f629584cb0e2e 0x1ae417c87ed0d29 0x740a9816702a2 0x9de25d80190026)) (q (w 0xc561a185590fb1 0x1c5c37f817d053d 0x5f62958315001a 0x1c82192c7f7085d) (w 0x1c821a5c0910906 0x9dc1a5817d08f2 0x14ac0068687048a 0x64009801d0f02)))))) (q (q (q (q (q (w 0x1c14048817f07d2 0xadc115818f03be 0x63c00c8013003a 0xb4c288878082fb) (w 0x1c1400c8013003a 0xa7a115c18f03be 0x1c5c37f884d140a 0x137c2cf8324856f)) (q (w 0x91413b82b70aa6 0x11d40c0817b08c2 0xd041158687031e 0xf0c1ae83870686) (w 0x5fc0ef8705070a 0x4c3c0852b02fa 0x2441f48019003a 0x741158687086e))) (q (q (w 0x24e2048c0190026 0x115c4cd417b898a 0x5fe230886e82fb 0xed20c0c0910625) (w 0x244191418f8616 0x77c288870483bf 0x4c00c81810f02 0x740098225003a)) (q (w 0x4e048870d0032 0x2a3200cc5590bc5 0x20842fc86910aca 0x246009833b067e) (w 0x299a0c0c4690629 0x10bc3fb8435090e 0xe441cb833b073a 0x1a0a0efc41d067a)))) (q (q (q (w 0x10d42198a671132 0x4c1c8839d072e 0xc2c345422588ea 0x8ae20e810d0fee) (w 0x12cc2c689bf0e0d 0xe1a122c3e91166 0x1c1c1a184170ffe 0xf2c1228483131a)) (q (w 0x29842c2822d0caa 0xfa418183090ace 0x1a0c295868b0d22 0x171c2e18a670f02) (w 0x10bc21a84370866 0xcbc33c822b044a 0xe741cb833d0676 0x15e2112c0130722))) (q (q (w 0x8ae28184fd04be 0x1a0a0efc47503bd 0x38c2368a670862 0xce417c80210fea) (w 0x4c1c8839d072e 0x254424b877a81c7 0x210c0df841d065e 0x171c34580e30d2a)) (q (w 0x8942e186910ace 0x10cc34184370f02 0x6fc21a8a66837f 0x4c1c8839d072e) (w 0x122c114883c837f 0xc741f486910ade 0x11d425388210bf2 0xcbc33c810d085e))))) (q (q (q (q (w 0x299c112833d0676 0x4c1ce8391072e 0x17e449886908453 0x3a421784751042) (w 0xa1c42182bd035e 0x1a5421a82290d16 0xcf419d833f01c6 0x48c0df82250026)) (q (w 0x10bc23a80908247 0xb5c34585c7021a 0x48c0718695098a 0xcec11284370f02) (w 0x2463428013067a 0x119422b847d1021 0x162c25d84b90496 0x10f453340e38b0a))) (q (q (w 0x155442e897c8247 0xe5c09141bf8aa6 0x48e009839d0722 0x26241fc86fd0d09) (w 0xe741c883970122 0x21c2091c1230026 0x1a440df85210692 0xce41cb83910246)) (q (w 0x17b20dfc013073a 0x6fc4be85b50a66 0xce419f81230d22 0x4c1ce8391072e) (w 0x6fe29089b68247 0x14fa091c1230379 0x6f628384fd039e 0x115c112c43914cd)))) (q (q (q (w 0xfa423b84b28453 0x8a421c8a67048b 0x2624295800d0d06 0xe741c883970122) (w 0x8a609187810026 0x10a41a6839f0d15 0x12b41af8a6b037a 0x38c32888110d22)) (q (w 0x281c2b2824b0cf6 0x1a042aa85850b16 0x99420d859b0b72 0x1194233816f05ce) (w 0xcfc1f485e708a6 0xcec19c832f0cf2 0x14ac0068683067a 0xe441cb80911312))) (q (q (w 0x48c3c08013073a 0x3434182250452 0xe5c04889890a56 0x1e04009839d0722) (w 0x14d4348416f8246 0x226c1528365098a 0x17b426f866b0306 0x15644be8a810b72)) (q (w 0xcfc2f585530aaa 0x1a0c19c832f0cf2 0x5bc2c8852b001a 0x48c3c083e90966) (w 0xe441cb80911312 0x1a0c1128013073a 0x48c3c0852b001a 0xe441cb80911312))))))))) (q (q (q (q (q (q (q (q (w 0xbd212fc013073a 0x11f42f582490486 0x299c23983e90966 0x16f4070841b0872) (w 0xce4197825f0d2a 0x14ac0068683067a 0x2624091878102de 0xe741c883970122)) (q (w 0x16f4431425f8026 0x20442568a7684cb 0x162c0c6824b01c6 0xfa423284d10b0a) (w 0x10e42dc8a670d02 0x8a419786790836 0x17842eb858f0b1a 0x114c132869502de))) (q (q (w 0x14ac006868304be 0x2444c481230f02 0xcf41ce8391072e 0x892071c0130672) (w 0x38c06d802108ce 0x14ac006868304be 0x2444c481230f02 0x4c1ce83970722)) (q (w 0x2462b688d88043 0x42434340e38e32 0x1a4343412381fe 0xfac03b416f80da) (w 0x18b430b812d0282 0x1f1c25d83a9071a 0x179c2ea89690f06 0x3042f582b5045e)))) (q (q (q (w 0x119c1508a730176 0x7da03bc47d028e 0x1cec02e82550af6 0x275c41981af0106) (w 0xc4408282c902c6 0x18140d987670422 0x196c4088a810cbe 0x51c20e87830f8e)) (q (w 0x25a42ac847d08ea 0x8bc2f385d50b1e 0x2ec06085eb056a 0x1acc23382a114e6) (w 0x243203bc07702d6 0x132c52e88af12e6 0x20e3e081e10f06 0x1ee4286855f0889))) (q (q (w 0x1f1c3e087cf0106 0x16342c889690f06 0x8bc2f385d50b1e 0x29cc05d85eb056a) (w 0x127a096c4670542 0xd042ac84b30082 0x132426f850107d2 0x16e42a987830f8e)) (q (w 0x1c040da8a248083 0x6243dc80410f82 0x16343c187c70e76 0x8bc0c185e70b1e) (w 0x1dc52440418bd6 0x1ee42af804b0846 0x1f1c3e08083025a 0x163c2c68591083a))))) (q (q (q (q (w 0x17ac11785e70baa 0x2e406080bb0082 0x1e5415a82a114e6 0x12e23389691506) (w 0x15543dc85b907e1 0x30405d80410096 0x17ac53981830aa6 0x2a0c4b48795056a)) (q (w 0x1e52020c2a108ce 0x119425d404b8876 0x12c3e5407787c6 0x4b613d862a8107) (w 0x5062e88299044d 0x3220b5c4330f29 0x3260e7820b0532 0x1c0427081a31035))) (q (q (w 0x29244e3418d8e42 0x82e32b8120836b 0xf6c35980730141 0x8c411c84b3138e) (w 0x6bc38140a1835a 0xb243e088af035b 0x2840cc81931036 0x12043b387210cae)) (q (w 0x1ee429288a68143 0x2860c180a1033e 0x119c36985fd0155 0x3542e487210142) (w 0x21fa050c7af0ece 0xd6c0fe8121006e 0x1bbc1888575020a 0x1d4c16b87670142)))) (q (q (q (w 0x20c3ca843901aa 0x1e5201bc16b0f46 0x20e410540ab8872 0x46415980a08333) (w 0x1d9a050c7a30dde 0x28408281199072 0x36c0c1811d0332 0x3543a980410da6)) (q (w 0x462050c7af0f46 0x1bba08cc183125e 0x1cc3598119036a 0x36c050812103fa) (w 0x3543a980410da6 0x1e8c01b80ab0f5e 0xde041879502d6 0x1b4a050c2a10661))) (q (q (w 0x2843a982f910b2 0x59c12041198dde 0x4620ccc86b08ce 0x4660b580371492) (w 0x1b4c0dac5fd09a9 0x17f4133420b8e42 0x9a41058a4b0d66 0x2843a9853103f2)) (q (w 0x1cec2e481830e42 0x82e3d7812100ba 0xb4416484750359 0x1d9c18880bd031a) (w 0x82c26282d90ea6 0xdc39d8119028e 0x5ac3d180830f5e 0x46401881208233)))))) (q (q (q (q (q (w 0xb6c02086d28233 0x5ac3d1862701b6 0xdc39d80830f2a 0x28601b80a0831b) (w 0xaa41b384010bfd 0x20cc3f58429084a 0x28401180311072 0x3a40c681830082)) (q (w 0xc6041816b0f46 0x6843dc8a5710d5 0x66437740418f5e 0xc43a980410c86) (w 0x63408c816b0f2a 0x294c37740318f5e 0x1d4c3b3810510d6 0x46401884c505b2))) (q (q (w 0x1e8c04180370e76 0x2ac3d7818d02d6 0x19d447289868063 0x16d426488ec806f) (w 0x299417589028083 0x15b410440838992 0x46621b87448143 0x10ac157883b0c29)) (q (w 0x13cc0d7812a82d7 0x136411a84dc8257 0x11fc08c418d833e 0x4663a8843d0e8e) (w 0x46608c88990ff9 0x235a0ccc8f50e85 0x9cc2c541a1851a 0x22543a441ad8a5e)))) (q (q (q (w 0x1d4c08c87508417 0x8462da89cc8233 0xdea096c12d0c81 0x2da08cc7510232) (w 0x171c2174225853a 0x343a14229822a 0x8c621a84390e8a 0x105a11ac487096d)) (q (w 0x10ba11cc0b90686 0xd4a125c5b1058a 0x9561c08387008a 0x254a12fc4830829) (w 0x14ac118406f80de 0xb3a13bc74704cb 0x9ee2e3829b0222 0xa7646c857d0965))) (q (q (w 0xdda154c47b1021 0xc742ba81cf1032 0xf744d142b5925e 0xb461318578856f) (w 0xcca169c3bd0761 0x702175c3ff0802 0x70621484230b26 0x68c17ac23f09b1)) (q (w 0xb8405881ee8347 0x2c417285b28163 0x16ec14984c90b8a 0x7540d182268163) (w 0x2c400e85bb0992 0x68e2dd81a283ab 0x13fc0d181e5044d 0x171400e80b103aa))))) (q (q (q (q (w 0x1dba00ec2930992 0x13242e281d91186 0xe5c11540b18526 0x13242e280b10676) (w 0x7600986bd003a 0xa4c35e82710c9d 0x171400e801309ee 0x2c60f28740803b)) (q (w 0x68e2a883990af1 0x2c2084c1091365 0x1714178862505ee 0x7600e80130526) (w 0x1e1c3a288910d89 0x14ac29787388163 0x1e4c1ec875083ab 0x8c6118875083df))) (q (q (w 0x1d0c3a8800d0e89 0xb861a4884484e3 0x70a041c5330105 0x115c4ee42e58b2e) (w 0xc4e2d684b50972 0x182c42683470841 0x15cc41586550556 0x7fc27382ba862b)) (q (w 0x122418a841f051a 0x15143e9844b116a 0xc8e27a836513a6 0x88c3e683ff0629) (w 0x13d419183030be2 0xc564e9854506ca 0xaac42683a91459 0x1f4c12988d88557)))) (q (q (q (w 0x48e08681228647 0x205a041c4e30105 0x454401431b8636 0x8c621e8230864b) (w 0x233a197c2d50fad 0x7840bd43318a36 0x3b64f180ec82f7 0x1ed20dec5c50379)) (q (w 0x1604193433385aa 0xce6297855c864f 0x104219dc9d3092d 0x784482433d92e2) (w 0xd1e2978868867f 0xc5c0c987910329 0x65600981cf0a52 0xc5e32e82dd0ca9))) (q (q (w 0x166200ac0150041 0x17a21a5ca910f92 0x13242dd8351033a 0x1c9400e8722869b) (w 0x8bc41c43518a62 0x174c2f2435390f2 0x175422085e686b7 0xdee0c982ca86c3)) (q (w 0x1e7a18fc31f0c55 0xeac00c43918786 0xf041df88d88033 0xd4e16b8352872f) (w 0x936126825309e5 0x81a1cec3750455 0x81e0ce82f10f22 0x1142064c4910191))))))) (q (q (q (q (q (q (w 0x23c131837500b2 0x18fa1d0c83b07a6 0x26741c783b1801e 0xe841dec4c90456) (w 0xf0618e882c877f 0x104c1fd83fd0289 0xc2c3f44145882e 0xf660e784d287a7)) (q (w 0xc8a1eec4570fe9 0x121420a43f188fe 0x100e2e4811887fb 0x107413889ab1019) (w 0x4642e485550a46 0x105611887468823 0x10cc3a1852308c2 0x148c17084110e8a))) (q (q (w 0x1d1421987430aaa 0x10cc0cc42e18822 0x8c629182308333 0x9c411881990e8d) (w 0x4642e485230816 0x7b44c588648233 0x16342eb84d11022 0x9b4291873f0e9a)) (q (w 0x15540be82e104e6 0x203446e888f08ca 0x4663a481190e86 0x184a0bec5d30415) (w 0x132429a80c9122e 0x9dc3a840c98b8a 0x69417a41998806 0x8a40ec81df09ee)))) (q (q (q (w 0x29c416485a10536 0x121c36c831d064a 0x13243a985c508ea 0x226437b810d1036) (w 0x1d0c08c835104e2 0x1d440cc81e10566 0x87c20d41df8806 0x76434a80df06ae)) (q (w 0x223416682c90b62 0x17143e985a305fe 0x1d4c0cc874508fe 0x77c2dc84c90866) (w 0xfdc48e41ed8232 0x16e41ab847f084a 0x46406f84330e8a 0x6640f680e911a6))) (q (q (w 0x1c7a08cc1df0ea6 0x5f20ccc47f11c6 0xbfc2fa85651526 0x4343a182c908c2) (w 0x174c0cc87450866 0x1d4c08c8723039e 0x100c3a8852b082a 0x12420080f88233)) (q (w 0xe3438187cd0c52 0x178a07cc3e3095e 0x5f623284b30752 0x4643a589090ea5) (w 0x1d4a0ccc4030ea2 0x22643a141df890e 0x7b60cc87450866 0x11843a141df83be))))) (q (q (q (q (w 0x1d1210fc4330417 0x666429821f0332 0x10bc02982b503b9 0x171c53882c90dba) (w 0x46408a831d02c6 0x87e0ef86d91532 0x1f7c16983ff01f1 0x1cfc3a684b30f9a)) (q (w 0x1d2c28c81df0566 0x87c3a281990232 0x1d4a07cc4030ea2 0x87c3a280f908fe) (w 0x3e425681ec81f3 0x46438d84150332 0x14f207cc4030ea2 0x46626b84df033e))) (q (q (w 0x5b20ccc98d11b1 0xb7a0efc6530c5e 0x7b62ed8303051a 0x130a0d6c55b0359) (w 0x82c3fa421f88f2 0xd6a105c7470866 0xf741818309079a 0x1cf423f873f0fa6)) (q (w 0x1d1c105874501f2 0xf8423e84b281f3 0x3e607c87528417 0x1d42118c46110a5) (w 0x3e607c840304ca 0x16142c4822d0135 0x1561ea80548137 0xecc1fa83cf0119)))) (q (q (q (w 0x214034809f0132 0x99631280f8811b 0x2052138c2f101f1 0xf2418b427385ca) (w 0x68213bc7d30bea 0xa4c4f841a1851e 0x3f607e8020851b 0xd4c3e9817d1189)) (q (w 0x65430642b58ba6 0x820cac509099a 0x14443ca40ff81fe 0x144436142d38f46) (w 0x14443c642df8d8a 0x8fc11b42e18f36 0x2134243829c846f 0x3e214ec461047f))) (q (q (w 0x8bc15642e585f2 0xc3440842ad90f2 0x119c36142f1860a 0x197c18742f588c2) (w 0x69c48543178c9a 0x17b42b1835909b2 0x8640eb8375071e 0x132402d84ff09fa)) (q (w 0x75e21d875680b7 0x1324119432588c2 0x8ce14187670a66 0x8ce11984370eb1) (w 0xd460ec87b11351 0x242a1acc00b06f1 0x5ac1ac43798ac6 0x14cc26481cf141e)))))) (q (q (q (q (q (w 0x5ae27d816a86b3 0x18fa1a8c35106e9 0x16cc21b84090022 0xe641bc821d0346) (w 0x16fc0f28579071e 0x2cc1ac843b003a 0x462da85330992 0x6a41c7800f0739)) (q (w 0x217402085ed0476 0x14cc26485b50b7e 0x140c16281208083 0xcc1bc82191076) (w 0x16d42df83550072 0x14cc26480b3003a 0xabc2bc403986b2 0xe431f8755071e))) (q (q (w 0x10ec009801d0082 0x14cc26480b306b2 0x92a01cc0110b6a 0x5ac281822b07ae) (w 0x2cc1ac80110072 0x8cc29984c90b7e 0xe62bb862a8023 0xe416883510455)) (q (w 0x4c29984c90b7e 0xe4389862a8073 0x1443cb88ab0d8e 0x3e4299843b086e) (w 0x8442fd8013003a 0x2a008c0110466 0xb242d787730856 0x14dc0e785bf0596)))) (q (q (q (w 0xe608e83d88017 0x20ec3b985af13de 0x2e005853704c6 0x2c30a85370071) (w 0x75a005c537039e 0xc94008875d146e 0x2e21e800b0eb6 0xa0c00888f50eb9)) (q (w 0x28a4312403983ae 0x10ec02840418526 0x47601c88f50167 0x2cc0b5c2ed0f31) (w 0xe4008811d0f72 0x4c02040b3886e 0x1e94303872e8083 0x1e22020c04101f2))) (q (q (w 0xe4020811d8876 0x2cc21e80110016 0x84447a87b88017 0x8aa008c43d0f5e) (w 0x63431f838f0742 0x13240418a490073 0x23d41f487b90966 0x1ebc23080110b96)) (q (w 0x14dc20585bf087a 0x14cc1df80828023 0x12cc3dc8a490992 0xacc2df83e911ea) (w 0x16dc008840b0016 0x10621e87af08c2 0xfe421e83890f5d 0x17544d840b38f46))))) (q (q (q (q (w 0xfe44e9859910a2 0x138c33883a31502 0x70c0fd8857135a 0x11844e980b3050e) (w 0x1e8c1fc804101f2 0x22020c00b0f8e 0x16d402085330762 0x215c3dc84c90106)) (q (w 0x441fc840b0b7e 0x1e8c230800b0566 0x26025843705c6 0x4607b83670851) (w 0x16d426480391395 0x283201cc5370b7e 0x15bc2b6804185ce 0x12cc22b84651466))) (q (q (w 0x11fc2e989d307d2 0x1e3c01c878b0aaa 0x10f43c487870012 0x12c3ea86de8097) (w 0x1e243c3800908fe 0x10ec21b800b087a 0x2c27280088097 0x23d43cc40838096)) (q (w 0x243f086e10072 0x20c20584a90016 0x10f43cb40398096 0x1ea429080468107) (w 0x2ce21e804b05e6 0x1b8c11583a10c41 0x63431f88d5071e 0x10f405985b50992)))) (q (q (q (w 0x102c00585bf0012 0x14dc01c80830096 0xaec024833a8073 0xe2025c287057a) (w 0x11b40534039886e 0xe43978607146e 0x23541d086e28107 0x14cc02d8009077a)) (q (w 0x20c3d285b50992 0xe400582b30b7e 0x10f421b87970816 0x26b4559814480b7) (w 0x274c4ec86710772 0x16c21e811c8107 0xaf40d082c080b7 0x6dc14540a793a6))) (q (q (w 0x210c537867f1246 0x62414389d3065e 0x3de17c82f48167 0xef43f083a10dc1) (w 0x132429989cb0012 0x16dc47a8799031b 0x12a400582b30b7e 0x10ec21b87870072)) (q (w 0x16d40c641a180b6 0x10dc25482b30b7e 0x2c01c805b0876 0x6343038798831b) (w 0x1cb43c381a101f2 0x63621d84370072 0x63407b86cf0011 0x3de02d83e90876)))))))) (q (q (q (q (q (q (w 0xe413f89390e55 0x10ec02d88f50016 0x22005c0f701f2 0x16c005878b02d6) (w 0x22005c43b086e 0x2c4e585651466 0x52004c05b031a 0x11c400f846f0036)) (q (w 0x29c2ad824e8017 0x15b42614015857a 0x7e32986688037 0x243998a310de1) (w 0x226a01cc43d0e5e 0x1cea02dc5550ab2 0x157c33a40398072 0x30450e860514ba))) (q (q (w 0x17ac2c785d50176 0xa1c50d85e70ef6 0x118c42940a78416 0x296c0a240f782ce) (w 0x54c0a887ec82d7 0x63625981518976 0xd6a0d0c4350e5d 0x68e110848f0612)) (q (w 0x6a622788d91236 0x7020ebc4330e59 0xe439c41e586ca 0x36606c80f88073) (w 0x3e2108c5df01f1 0x25ac2c4422b852e 0xf941c342338ade 0x2b421340198032)))) (q (q (q (w 0x181412682eb0696 0x2a8c2c3837d06fe 0x25ac16e82330672 0x174c29882130ade) (w 0x274c0318061079a 0x2b64e983cd06b6 0x3b41cf8663061d 0xdf40d68651042e)) (q (w 0x108c3e98323084a 0x2b41c583ff0912 0x3e2056c9d300c6 0xbdc07c42138562) (w 0x38607080f88477 0x3e2073c2a101cd 0x37407c40cf819e 0x92e2db80f881bb))) (q (q (w 0x3e2126c5bb01f1 0x67407c424f8526 0x69e0d380f8833b 0x3e213fc82301f1) (w 0x244407c42838fc6 0xa4e36080f88517 0x3e214bc72901f1 0x253c07c42af9306)) (q (w 0xaee4cc80f88563 0x3e2133c26701f1 0xeec07c42c19202 0xbae4fd80f8858b) (w 0x3e2179c50501f1 0xa8450440d581aa 0xbe635e80f885ef 0x3e205ec0bd01f1))))) (q (q (q (q (w 0xcb407c4247848e 0x7be15081ee861f 0x2c2192c34d01f1 0x7407c40b18542) (w 0x81e10380f8803b 0x3e2150c8c901f1 0x65407c428d851a 0x656091812081f3)) (q (w 0xcb63c980090f19 0x7e219dc07310cd 0x1e21a6c52d04ea 0x1f7428f833d0ef2) (w 0x15bc2b685f70b1a 0xb9416f40798bf2 0xb4c3fa833d88da 0x1021aac78706a3))) (q (q (w 0x155453a87f90bba 0xde626783598ba6 0xb4c3c3876d0f3a 0x18ac16f438b8a3e) (w 0x6bc27785931256 0x159c3f382ff0592 0x48c18d82a30f36 0x14ac16980570e12)) (q (w 0x1e1c1aa838b0f32 0xe3e23681328547 0xe6c09082df0172 0x20421ccc05700e2) (w 0x1234178439d860a 0x41437082f1892a 0x1e6c54587e70732 0xa8c038819f0396)))) (q (q (q (w 0x1db43ce82e70302 0x1e6416985d300ae 0xd420e5c7870716 0x1e1c0e5875905ae) (w 0x18242b382208397 0x6442cc8639098e 0x249412180c7081a 0x18ac3bd88390bce)) (q (w 0xa8e1a985d3050e 0xb4a1a8c30b0fd9 0xd5414380b10546 0x1e1c0e5875903c2) (w 0xde2058c79d0e12 0xf2405a42a38a3e 0xde62e985f50fa6 0x276219ec33d0f0d))) (q (q (w 0xcc4338877b081a 0xe4429683590ada 0xcf41a982090796 0x1db43ce83090606) (w 0x174c058872d0eb2 0xd2a198c78708d2 0xa1c059877b081a 0x125423484590ba6)) (q (w 0x1d643f382e50fa6 0x11b416f80b10e5a 0x12a40e5833106f2 0x1e1c22c876d08d2) (w 0x2c62e985e70f3a 0x19541c283630c15 0x17ac2eb82490b06 0x2c416940b38bce)))))) (q (q (q (q (q (w 0xcc63ed862a8163 0x136a19ec4470169 0xe142ce81af11d6 0xd040c185530b12) (w 0x244c1f6833f03ee 0x9d403288e7069a 0xd360f0852b0b92 0xde60fb8a890709)) (q (w 0x1a1a01ec0d70079 0x42401e8123100e 0xf626484df0b42 0xcd401e83410509) (w 0x13241bc805d00c2 0x15942b3857d0f36 0x60c2a9876d0f3a 0xcd4142403d830e))) (q (q (w 0x254a142c06106fe 0xa64091816f0e6e 0x6bc16582c90536 0xbfc1ed828503ee) (w 0x61c01e891b0b12 0x6043b687090f3a 0x241a01ec52b01c6 0xa1411985890ace)) (q (w 0x7c40fc804300c6 0x102091c5d31246 0x48c01e87f902e2 0x174c17382b301c6) (w 0xd643cc834d0d4e 0x1e743b681810a56 0x1fe453a8040807b 0xc1405a416f8ba6)))) (q (q (q (w 0x41436e40b58412 0xd8405a84950dc2 0x246c23a862b0fea 0x25ac0b7857f11b2) (w 0x14ac3b687090f3a 0x5c62e982e70302 0x1e6c29e8601118d 0x166c2d285c50306)) (q (w 0x5c4071803d0246 0xd6417382df0f32 0x1e742e484a91506 0x14ac05882b30eda) (w 0x174c3c381cb0302 0xf61aa81e105a6 0x2d408284950dc1 0x18ac2f383610636))) (q (q (w 0x5bc2bf88d91236 0x1db4384879d12d6 0x65205ac5d305ce 0xa04039806f0286) (w 0xf6c1f686a70676 0x1e6c05a85670b12 0xb4c1c587990192 0x1cb41aa8a8305be)) (q (w 0x12a42958181007a 0xf605881cb0f0e 0xf2037c30302e9 0x96c3cb80b18872) (w 0x32625480b58f2e 0x119c2f38549014d 0x1daa053c2d713a6 0x10a2071c7b705f2))))) (q (q (q (q (w 0x47e2f889fd023e 0x6140f8822d10f1 0xb7c368412385b6 0x1f2c44986d08287) (w 0xd7c472416f85ca 0x1fd42348a4d0846 0x124c1fc80c7017e 0x257419181d082e3)) (q (w 0x1164173849311b2 0x174c0b887f108d2 0x5c63bf87c30f96 0x1f2c0c2c49310bd) (w 0x760b8801d0f7e 0x740b8c1bf0f6d 0x48200ec5110eca 0xbec36841959426))) (q (q (w 0x10d43d687cb1456 0x171c3c0829b0ba2 0xfac11a41cb821a 0x1a435887cb08c6) (w 0x4ec0b380e70242 0x64a073c0170816 0x1c7408682c905f6 0x1ac44a3895a8277)) (q (w 0x5044e381d1843a 0x4ec029804f03a6 0x1b442e3871d090e 0x72c21a87ad01ce) (w 0x1eda027c7cb021a 0x17ac1a485530232 0x168428e8461070e 0x206c2e8870b0f7e)))) (w 0xcc1f582fb0326 0x1ce409086b100ba 0x1c741cd8a13126e 0xf801e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9683563503006389360226722564636575695824484450308),(3,88859811269310238687559699),(4,2040039),(5,123709890871453),(6,66527433515093),(7,5030646703519091872855667912745045),(8,51682885427207),(9,163),(10,262471095910000251708071133188),(12,67077189246984),(13,38387490440890681653674030),(14,1116940542048387103),(15,2150183033198864486649485104529412),(16,9798992004),(24,11073994836),(26,125355601207437),(27,8032096669911247673334984368766980),(28,11275272232),(29,1040433780048076967),(30,1013427578130604118),(32,302090014493877492542045962286),(35,761166618121920597),(37,212951378718400715111855800341),(39,614083246000455774773017223199),(40,136903426236500),(42,15436669071),(43,15100870713),(45,11953981109303415275590),(51,761165517469425716),(55,21103644531930654356122563617545666566),(59,6510190624),(60,1416262034386604003983869871148015184788234271),(61,557121078272726585324201902213),(62,7674638263315883761800),(63,8301958157414907936913),(64,15099961385),(65,20272877123707948434871768471413628934),(70,8264934065977940910215),(71,74357461319992923332534415),(72,8523595855),(75,1035923583082487951),(77,272378849014286535341637959696),(78,17614360272527487563360339795240214581),(80,2576140874392449195289967728115756),(83,36573585103536239895969821),(85,15100526676),(86,4686017978109786398729),(87,824248351939559476),(88,123709420413014),(89,17614380542549831402221255022528757764),(90,14362083414),(94,999899733865783348),(100,15101247574),(103,10000425012),(105,959367336615452819),(106,123159597883444),(108,10537312308),(110,10000310324),(112,14295408692),(113,9150409302312928182324),(114,17248813269),(118,1787980734951317508),(121,876638),(123,53332018454557),(124,1026921328475447348),(126,87421308944516),(127,100615448477828),(132,127005875388551),(135,31434395851961616512131080),(137,855784545655709831),(142,136904230830164),(143,4706090994732827725839411467182102),(145,38387859353233815333314598),(146,1416241616447383727768004864296556215620747268),(147,4501284809600976281629),(148,604184865318429912084599324680),(149,55313042215817147497242694),(150,1153022120793710737),(153,6174711828),(155,1008893737839919200),(159,4464530930843183751197),(161,1117010369560412188),(162,3911124121526621863942),(164,9999974485),(166,262470492369517728868474404903),(168,299610809463483430437764112415),(169,436899746759041055),(170,123151745458228),(171,4464494902046164852741),(172,8191286718314182787217),(181,2150163226158272814053233936211974),(183,9150125545847710449695),(184,136354743648341),(185,4685896367175817945126),(186,21103644531929143198848045331077283846),(187,136354475966551),(188,572010485164728352),(189,66527231909929),(190,67076719624269),(191,59380138156052),(192,696397),(194,69825901289503),(198,36573585126067982062493727),(199,4685936895723972141087),(200,10773348923201055662084),(201,105015642783906),(202,9150292208173934755960),(204,122408425204430165802319938),(205,1116993323036246046),(206,125905424130100),(208,118208775061544),(209,314470018943812737931145633847),(211,125905155432500),(212,572017631654592567),(213,97315302727697),(214,5369077801),(217,4464503924088960884743),(218,9150593963644364775581),(222,74962182506742967994728631),(223,827477),(224,727940178971566247381821734952),(225,47834259185671),(226,6174646341),(228,711654512695975969),(232,74959784096699728287170576),(234,16644374633),(235,117109263351848),(237,17181302951),(238,1035923583082487942),(239,2150158270771006118228082599100432),(242,88859885128365020432220200),(243,66524144902180),(244,906210193905181372408134221865),(245,69825900970001),(246,69822948237338),(247,74961222938221778007662642),(249,954848891433132116),(253,14647097636781151133702),(255,53881573171255),(257,69825297080375),(259,8560320667435773739060),(260,262471398990104467996261335084),(261,53332488675407),(263,999899733261787286),(264,1121500773102043188),(265,1098976176620339252),(266,9076843046387410387110),(267,1806001728584532012),(269,1884323),(271,314469716786167323619024650286),(272,69826370822199),(273,51682885427219),(274,7748474768760792842387),(275,102266259734690),(276,8191322758108935544991),(277,12013690932),(280,6510256160),(281,572024229865324591),(283,1099005867797004461),(284,81919790981197),(285,1417268),(286,688320656035441644330211852306),(287,69825498677279),(288,963857188186193952),(290,53332488708183),(291,6235747184622798176308),(292,554002682785316910),(293,16712114228),(294,16443547700),(295,12282388532),(298,98531291680774055686422596),(299,702630816807034901),(300,11990861078954968186946),(301,123709420404822),(303,69825498677327),(304,4021827100117920235549),(306,11678269492),(307,1153010575720194100),(309,57179302404103),(311,980480549788283978516755890204),(312,1531956),(313,391843957598134279),(315,2576168109073202752659176873738284),(317,118209782268051),(319,1044930232648269876),(321,1121496923536261172),(325,9150256162880818397236),(326,117110270623796),(328,11953940565911115702276),(329,1153025969084309556),(330,6980149284),(331,73752887513523093794529332),(334,69825498619935),(335,2555846082063747991168796903096350),(336,9002835359620735737908),(337,4686017988558032904258),(340,17614238573113873849913672600012554271),(341,69825968316486),(342,571987942558769172),(343,968378385771446324),(344,118209782210612),(346,21103948867120189582488760444699205685),(347,53331615809567),(348,33249297426088228964261943),(349,9445687775043271245840),(352,1121500773101920308),(353,954819752361648212),(354,81922609545268),(355,100609542119447),(356,104465886920854),(360,16040706239),(361,117661972283513),(366,69827176153135),(368,1035945576267456614),(369,16711139424),(370,1286196),(371,999469),(372,32040297805993102333558828),(373,1031424931324395572),(374,69825498636373),(375,6510329888),(376,314468810017930061362114166815),(377,125905423982644),(378,116558702321757),(379,954848892909838389),(380,125906363392052),(382,753747),(391,14295523380),(392,105011816611870),(393,262472608247911428357827690528),(394,314470321507367581709695901740),(395,32038858770779428822024222),(396,105014904504479),(397,100617059377302),(399,105014233391261),(400,1040432130780553366),(401,8523595823),(402,70126220964851420188672052),(403,11953981098307762044977),(406,116556286443604),(407,571987392802971689),(408,1153022120793710742),(409,17614035657403322253988199937570127876),(411,3689794720588882346055),(412,980486898419909052674674737193),(414,17614218290706688381977924330357768212),(415,74962403858596472123891729),(418,32439351549972),(419,614092012409910543210219118609),(421,2474706541639984282934696663859250),(422,9076829475103979151377),(423,999920074226901139),(424,4686017960517264728086),(425,572023676820955181),(429,4685878361574072598574),(438,468427692124217361),(439,9445570729839324053663),(442,117661570228358),(443,126457663250566),(445,9076622340864987152546),(452,53332018872340),(454,15053020595190753755202),(455,5704491028),(456,8523472967),(457,68912756696696125531791401),(458,6752183940747769995358),(459,8523489359),(462,21103644591356310488466181658297860127),(466,1116980128896811128),(467,8523653212),(470,9150598493085333971064),(471,2576135922632550344226242493349943),(474,463904850171043881),(475,53331011903505),(476,218259904036963),(480,136901480038559),(482,1116985626119446648),(483,38387453479846891496267846),(485,1842030525603495980),(486,8523538511),(488,6862963503626974257287),(489,4685896363877215756310),(499,15053020599039849799746),(504,69825498636335),(505,1022438075987951764),(510,53332488609823),(524,57179973738535),(534,10067542025),(545,123314344747336098625716290),(547,52232909922324),(548,468430991464464431),(549,391847256200241171),(551,69826371084375),(557,9150296699128104345687),(559,702630817612669013),(581,1040435979809554582),(589,136354743648361),(590,1783520567308533806),(594,414377898720796692),(609,4021795574920528740398),(618,1153018272503029917),(626,572010484829167671),(634,468430991934283783),(645,69825901404198),(648,8120885333),(669,2576128491667288936085707345477676),(679,8188076117),(683,86321730224261),(688,57181383041069),(693,140749770711199),(714,1008911332173152286),(723,544965795038674966),(742,50583239565331),(744,1107986125593870486),(759,8264843959346146222100),(767,3099179116718851145732),(769,1769950938648330244),(770,1787965337157812228),(771,55531041890345),(773,1823994134176776196),(775,1842008532686258180),(780,299606879015556997112169381894),(781,3252501),(783,572024227046481959),(789,11678269597),(794,3318049),(795,3350817),(797,3219749),(800,1153022121733275805),(803,3252519),(804,74962403890190398388502692),(805,3350823),(806,1769972931565568044),(808,1783483730447679532),(810,1819512527466643500),(813,14499618272979467206722),(814,14942340130748496445506),(819,118208171507848),(821,3252549),(822,247613398103503846055725809668),(823,3252551),(824,224307217989731),(825,544992186539229222),(826,14610298737421724516418),(831,252230719546695721),(833,954843394345042004),(834,80273342496894),(836,3837174995301750325255),(841,1008886589873487968),(847,9150242665829321703544),(849,1153018273174143135),(855,118209782268063),(859,53331011903495),(878,999899734335545494),(890,118210252169382),(893,69825498177553),(899,123314344747336099095494722),(901,124807321936022),(906,126455112474729),(908,57180980633648),(920,69822218338743175975985174),(935,48851238468251133071118254148711137285),(945,3468379729814993911815),(949,1116993323036344440),(954,4686017978109585170463),(955,30790016999444),(957,66524144902164),(958,69822218338756372330168407),(960,1116972980930379896),(968,102266461036706),(981,745557),(985,7181500513),(989,69825095983126),(990,232759024621416237632183123972),(994,14462814841979846115358),(998,56631157776466),(1000,1035927977974374454),(1001,8523595838),(1002,69825297047583),(1005,140749770711190),(1008,69825498374175),(1011,8523669566),(1014,544969643463712790),(1015,3210012722792375951391),(1017,136347495604253),(1018,1040476),(1024,544965795038658580),(1026,609136323133165828765366542398),(1028,1008923424519667808),(1029,81919253839900),(1031,1116974629257904180),(1032,262470492037476332793191841836),(1034,3209985700644520271879),(1035,855784546259771542),(1037,1040432130780577942),(1038,544994385696464934),(1039,116010759012502),(1043,118207634505758),(1044,14429905059),(1047,8188076061),(1048,73753182891143741054197893),(1051,122106193731488467680346156),(1052,30790016999460),(1055,8560320698775009263749),(1056,1026899886588960809),(1057,279253966913970214),(1059,572013783363805225),(1061,232759024621528827622867386372),(1062,8523710556),(1063,125356540272694),(1065,6510313504),(1066,12282282143),(1069,15906611322),(1071,69825901346903),(1072,141302344646748),(1074,53331011903496),(1078,57181114777668),(1081,495453140528291910),(1082,6174711876),(1083,711654511488016417),(1084,1040492),(1085,69825901322327),(1086,6715317457704702353462),(1088,69825498177565),(1089,69825901289510),(1091,50581293408276),(1092,572010484828708881),(1093,963862685744357416),(1097,572010485164269597),(1099,6510329948),(1100,6510329941),(1101,97926828761958442332684358),(1102,8523620437),(1103,69825498636317),(1105,16710811732),(1106,8187977757),(1108,47834460299284),(1109,47834460495901),(1110,4058752127208035762198),(1111,126452293902441),(1113,69827176489054),(1116,16643981404),(1117,67706597978764545673134167),(1119,468430992873758767),(1120,8523522077),(1122,2576128490155799620174094440783916),(1125,6752080354657738408023),(1126,3099179117818564100100),(1127,4058752127206894788649),(1128,4464607518428148318249),(1130,69824827285535),(1131,2150098843603716459575852614696964),(1132,8523726942),(1133,74357424264358147099336872),(1135,69825498677335),(1139,57179168186376),(1140,60479649480745),(1143,53332622925904),(1144,1117010367547162744),(1145,69827176030239),(1146,6778789973),(1148,12214566966),(1150,1035944471051493460),(1151,69824827342879),(1155,262474118076966323544475885574),(1165,8523726910),(1169,32439351549988),(1170,1040485),(1172,125358553686100),(1174,136354542321748),(1180,55529095733289),(1181,4949452701289053749914950640992326),(1183,57181114761224),(1184,55531511930965),(1188,50583642480660),(1190,1107986125593763990),(1192,572017632325591071),(1196,69825968529475),(1198,69825297080351),(1200,572016533284118608),(1202,107),(1203,876636),(1204,753723),(1206,6510256195),(1213,3837174995301750185989),(1215,6174416941),(1216,69825498431519),(1218,20272877106370138091775182026859233286),(1222,122408425186410819356295234),(1223,119688342092277903713206338),(1224,906210193905181372407999758382),(1225,57181383295024),(1231,1035914784237543454),(1238,15089819494550180372486),(1244,486445940870610961),(1246,122602056810576),(1249,53332488200209),(1251,53332622434321),(1252,572010485164671007),(1256,436899747228540957),(1257,67),(1260,549493036112338997),(1263,14295171158),(1270,7932955736241568268438),(1275,54432000286740),(1278,3468379729814993813526),(1283,884795),(1289,1116979029250982008),(1290,252559716987521837668862312452),(1291,8523620381),(1293,414361955600842797),(1297,1107986125593895081),(1300,127005875388591),(1301,572010484694507549),(1304,69825901371479),(1306,53332153114644),(1311,391843957598109715),(1315,711654509541834814),(1316,117658348167263),(1317,6509797393),(1321,53332152672285),(1322,7248551965),(1328,60480119644208),(1334,4685936896273862271023),(1340,69824827506767),(1344,119687567288493311217205314),(1349,8523669598),(1351,572013784034836521),(1354,69825498636350),(1358,60480119504941),(1360,549473243359518746),(1361,67077592121421),(1362,1108003718115508390),(1367,382836758343491613),(1369,14610298739071461736514),(1374,123159665344633),(1375,123159664599125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb400780f70da1 0x13c08685c7086a 0x3e00e87650f42 0x760db80f1057d) (w 0x1e5a019c5c9067d 0x39e233804f8872 0x39c07bc7f50f45 0x87a073c2e50d8a)) (q (w 0x118445141198466 0x179c3d0825b0f2e 0x58a09dc7a30ba6 0x41416486dd012e) (w 0x210a0a0c31d012f 0x6de16b825104a6 0x72e296826d0b12 0x74e3c3803d157d))) (q (q (w 0x1122073c13b01ce 0x119c44341f184da 0xdac4398422843b 0x183a10fc47d0ad2) (w 0x227c39d4045808a 0x1aea116c4390e5e 0xcc2116c22d05ca 0xad43928235820a)) (q (w 0x1bcc39a83cd0bfa 0x107444585c90e4e 0x237c22b873b0e5e 0x10e4397873b045a) (w 0x17f4096422d8d76 0x1f844e387250d3a 0x8b436b84810e76 0x1cbc2e486f30d76)))) (q (q (q (w 0x285c39d422d8872 0x8b621c872f045a 0x75a129c48712b9 0x1cea0ebc039045a) (w 0x6840eb872b113a 0x123424a838c8343 0x684288872c845b 0xe601c81d70e56)) (q (w 0x10ba0d0c03f0289 0x4462e384070222 0x12642180490fd9 0x1a220ebc1fb0289) (w 0xc043f741fb8a62 0xc2430f884284b7 0xd1c2cd834c850b 0x226a14cc1e10b92))) (q (q (w 0x123c1e342cb8cd6 0xaa216fc3970ae2 0x112154c313056e 0x1161c38381004a) (w 0x30409e81ed0009 0xd4c14287771072 0x1614385d30fea 0x14d4138803b040d)) (q (w 0xc241a988368077 0x14d413f803a827b 0x81e230875683db 0x1d5a13fca070ca9) (w 0x14443ac42b790fa 0x5a435343018eae 0xcd621980e68627 0x1e22106c20d0071))))) (q (q (q (q (w 0x10d419a833b82aa 0x292c369433581ce 0xd563fa834d8d66 0x1b41acc2e505ea) (w 0x90c06180b286c3 0xb943698265071e 0x1c84051846112fe 0x274c34287950f8e)) (q (w 0x30e17282f48167 0xd8402e80b30fea 0x1a41ac40b38866 0xcd407384330166) (w 0x62c099878a8167 0x175c11788d712f6 0x259417a85e70bd6 0x10cc10982e5049a))) (q (q (w 0x274c05180cf0456 0x28e010818305b2 0xd52099c43306c1 0xb9421982f505ca) (w 0x62c03480a28317 0x2cc0fc81f70266 0xb6402e833501ce 0x28e01c852d0072)) (q (w 0x2ce219820711f1 0x434157823b0325 0x39c05180b31052 0xbd444b40a3866a) (w 0x11d419a80d901c2 0x38417a81488167 0x58a099c33501b2 0x21404681498652)))) (q (q (q (w 0x12ec0b386df0576 0x292c35284a907d2 0xb1440580d905ea 0x4cc162810b01c2) (w 0x2ce19a80e70166 0x1b7c17f89810f29 0x1d5c158810d055e 0x54c00a41338866)) (q (w 0x1b7c341802307d2 0x3a408381010216 0x30c16c878f0242 0x5601c81330866) (w 0x1b24372816710a5 0xd042a986488047 0x9340d388750bd6 0x11842e482e50046))) (q (q (w 0x404085802111ea 0x5600a8121020e 0x52011c10d0241 0xcd407380a30166) (w 0x12a406a80c2802b 0x1e5447e8a608147 0x1bbc43b82a88167 0x175c2ac855b04ce)) (q (w 0x1fd42f385eb069a 0x12a42fe801312ce 0xb9413282430b92 0x54051801313a6) (w 0xe9c3db4015866a 0x39c00a84370f96 0x91c0ed82648147 0x67421b85fd078a)))))) (q (q (q (q (q (w 0x4c25480a305e6 0x30c0738335002a 0x28e19a84a901aa 0x48403a85fd04cd) (w 0x1d638e8781019e 0x58c0ad84a10271 0xc6403a80170116 0x1e4c51586ed104e)) (q (w 0x9c411d84a90866 0x1c7417286d104ca 0x270c35840178f96 0x1d6233866700da) (w 0x119c03a88930dd9 0xb94368801701ba 0x1f2c051833501ce 0x560738437002a))) (q (q (w 0x5e38e85fd0525 0xb9400a88890da1 0x5c35840758f96 0x1c7411d831900ea) (w 0x28c43c440178952 0xbd421d86d080eb 0x235437140a388ce 0x235436f40c38eb6)) (q (w 0x1444067c2d30602 0x39e20e88f1083a 0x1074288892905a5 0x5406187ae8203) (w 0x4ce28888f08217 0x99c15d85110e39 0x4ca09cc093028e 0x62e00a8133883a)))) (q (q (q (w 0x4e40c580cf0f25 0x10f400a841d0872 0x4e628887f2819f 0x1e4c1f682990201) (w 0x10e40a181390d4a 0x15c01c82e5019e 0x33e00a841d087a 0x21e43fa8925075d)) (q (w 0x4063c787570f2a 0x404288846d10c1 0x10744e984390286 0x33c02b82e5002a) (w 0x23f411040cf887a 0x117443c803b0986 0x24943fa83cd0f16 0x40600987570f2a))) (q (q (w 0x126c28a803b0f7d 0x50c080851100ce 0x4c13282430872 0x5420e89d30bf6) (w 0xee067823b05ca 0x8ec099871d06dd 0x19e00a851104e2 0x1c143c886a301cd)) (q (w 0x8ec00a80670872 0x33c01d843d04e2 0x5420e843f0077 0x33e187870480cf) (w 0x1b8c36381650d51 0x82c13041018392 0x1aca099c4670bd6 0x4e62338a4b0fea))))) (q (q (q (q (w 0xc0c477801b10f1 0x11fc54a83ef11b2 0x4e436986970d7e 0x90c172801513a6) (w 0x179a00dc01304ca 0xb6443c8555075e 0x35421d80390f5a 0x1ea43ad87890ba6)) (q (w 0x544e9801b0f5e 0x4e6296800c8037 0x50e00488470f4d 0x55601d81550035) (w 0x227436989c30d65 0xb9400d815508c2 0x2744377401b8076 0x291a0aac7f50da6))) (q (q (w 0x292414982ff05ca 0x5420e801304ce 0x4c00d82670216 0x5c3d6401b8076) (w 0x42e01d810a802f 0x39600d803b01c9 0xb9407282f502a9 0x17f2072c0150216)) (q (w 0x42e00d803b0b92 0xb943fa843b05e9 0xec072810b002e 0x994121813281cb) (w 0x55606786c30217 0x54033830f0215 0x39417286d313a6 0x86c08586d280cf)))) (q (q (q (w 0x274c07280670012 0x472033c2e5002a 0x1b1c3d785d3114a 0x19e01d82e500ce) (w 0xec03385fd0035 0x17ac2aa87b88037 0x97404c810102f2 0xa5c1bd88db006a)) (q (w 0x92c1e085c10506 0x8ec0c982e505ea 0x6c12782651452 0x1eda01ac33b002a) (w 0xbd400a80351282 0x6c05782e50676 0x5bc00b86ec806b 0x5e172833b05ea))) (q (q (w 0x5c10882c101fd 0x2bc0c9803505f2 0x1e4a00bc01b0476 0xa843b5403580a2) (w 0x288c18d859b0b82 0x2bc1328035002e 0x1e5200bc01b049e 0xbac07c800d0fea)) (q (w 0x55201ac01b002a 0x4e4172801513a6 0xbd400b80350072 0x5e17280150676) (w 0x19d2018c7f50061 0x87c1f483650596 0x119422b86cb052a 0x274c4b2803108ce))))))) (q (q (q (q (q (q (w 0xa340c1840b05ca 0x28a406a8715002a 0x93c00b830f04ca 0x159c09540318036) (w 0x1c5400a83650f5e 0x99451487a701aa 0x6c1278017061e 0x28c45c40318062)) (q (w 0x5a01ac2e50062 0x1eb401a80178876 0x1f6a00bc031002e 0x9943e5892501c6) (w 0x6c00b843d015e 0x217c05e845a8063 0x1efc00a82eb097a 0x93c1328a290f96))) (q (q (w 0x6c00b843d015e 0x66c16440318062 0x142c54581af0926 0x1efc3e580310f6e) (w 0x2bc13281931452 0x10f4127823b002a 0x5a018c01b002e 0x61436f40358872)) (q (w 0x144400d8105006a 0xa5a01dc0150062 0x174440b81210b36 0x64c132824f0076) (w 0x540188511019e 0x1b7a01dc01b0476 0x124c05e80518872 0xec17588b308ea)))) (q (q (q (w 0x5c00d80150a22 0x1e343ca85d30062 0x33c1328a29006a 0x6c12780310a22) (w 0xd940954017802a 0xc6295801b8ace 0x5428880e10f2a 0x68c3f34035802e)) (q (w 0x174c4e988b310f6 0x144401a87570ace 0xb4c00b80e1002a 0x5400b80e1083a) (w 0xee21e880e806b 0xfe401a843d0515 0xd401d8017002a 0x5403a8035802e))) (q (q (w 0x214a01dc01701c2 0xec3ca406785ea 0x17ba01dc01701c2 0xec06c80b9146a) (w 0xd600b8035002a 0x1f2c01dc8af0019 0x266035803880eb 0x142424d832503a9)) (q (w 0x38406e852b0f7e 0x422051c035002e 0x2e445440af849e 0x3400b80d90da2) (w 0x27a051c0150146 0x21426084bd0292 0x1a4067810304ce 0x5dc0738017058a))))) (q (q (q (q (w 0xb1401a878d015e 0x5400b80e10146 0xe402b8346813f 0x1ac0f6405787da) (w 0x24943c5824d00ae 0x5dc04f86a505a6 0x5419680cf083a 0x28c16280350f1a)) (q (w 0x1b2a02bc01701c2 0x15c004878d1152 0x2e406c80e1006a 0x1aa200ac015002e) (w 0x1ebc09686410356 0x10f43d3875b0d8e 0x292200bc0090436 0x2410d87cd046a))) (q (q (w 0x237c3e04035883a 0x11841fc8009006a 0x1d7c5188766806b 0xd600b8009006a) (w 0x243658a310da5 0x25a00bc017006a 0x120452480470622 0x1d9c3e6851508ea)) (q (w 0x107417687c10f8e 0x1b8a01ac00907f2 0x11c23a84930282 0x243d3851510be) (w 0x1d6c3d785fb0f52 0x22ac00b85fb006a 0x274c04e4017802a 0x28c43e383f9002a)))) (q (q (q (w 0x1f0201ac461002e 0x5c004803509ca 0x11a02bc2e3006b 0x1ea400487a70a2a) (w 0x50a023c035087a 0x11c02b8039006a 0x4ea00bc43d002e 0x5e2e48017086e)) (q (w 0x10dc09d82c30659 0x5c21e87890b92 0x271c35640178876 0x100430c40358dce) (w 0x11e16b8287102a 0x16642e982491321 0x28fc1dc868f03c6 0xa1c19986510796))) (q (q (w 0xcda02bc189030e 0x179c3de85590882 0x96c50381ff0ef6 0xb5c14388150bae) (w 0x9b41be81f680d7 0x1ac02b81cb0362 0x19fc29889d306ca 0x61c02382d7050e)) (q (w 0x3d44fe40578312 0x25e2ac896080d7 0x1a9204ec02b1199 0x27e35386b10a22) (w 0x28e02580490289 0x6f2057c51703e1 0xdac16f40098012 0x33e2ac8326817b)))))) (q (q (q (q (q (w 0xe206ac5190629 0x65c01c40d984fa 0x38613c803881bb 0xe2071c2810071) (w 0x1cc01c40e58a6a 0x1c6038803880e7 0xe2073c2010071 0x73c01c40f5838e)) (q (w 0x3fe0cf803881f3 0xe2080c1fd0071 0x81401c4109839a 0x42e0f081dc8073) (w 0x49208ec54304ed 0x3e4281412585aa 0x16e426f412b8b8a 0x5062e38aa48277))) (q (q (w 0x20420a1c08702c1 0x119424184ab0466 0x16424541498ba6 0x166095819306ea) (w 0x142095c2d70029 0x130a028c51111aa 0x55643c87f508ba 0x246a0b0c3f30275)) (q (w 0x20120b2c8ff133e 0xb2416782ff0b5e 0x171407c873101d2 0xbbc21c875a82df) (w 0x343ab814f829e 0x14ac16b88ff0926 0x5bc191835b0f76 0xb6c4e983cd12ba)))) (q (q (q (w 0x10e437141778926 0x1b7c0b78a4902f3 0x5dc29586db001a 0x5de20e82d705b6) (w 0x124c52481790dbd 0x1d3a0bcc41d02de 0x191c076800100c6 0x206c2b7849c81db)) (q (w 0xce422787bb01d2 0x124c4ae80f301da 0x1ad2079c2b30026 0x17f434c8a17025a) (w 0x10e42dc833f0dc6 0x4c2e489250dca 0x5e407986df0a56 0x3ce29583cd13a6))) (q (q (w 0x11fc46f84570569 0x1ba436d80510186 0x1eea028c3cd13a6 0xc8c1ad8493029e) (w 0x1dd44ae875711fe 0xf3407980510926 0x30e0bb851113a6 0x1e9c2fe812d0069)) (q (w 0x17240aa84390d96 0x343c689d30026 0x1f4c182830d079a 0x23543af852b0926) (w 0x59201ac0c30dce 0xd9445684f3058e 0xd4289856709c6 0xd601a818500a2))))) (q (q (q (q (w 0x248c153802b0321 0x14631d864d0512 0x85427f82630de9 0xb22061c0f90992) (w 0x2852079c109022e 0xd443ad4117818e 0x3f20a7c0e9021a 0x4d411240fd8206)) (q (w 0x132407f883e8207 0x53c371413581ca 0x4c41e88020829f 0x4c60af8163025e) (w 0xd9406a82b91235 0x1eb43ad82d706a6 0x4a20b2c015002e 0x16e402e80e70202))) (q (q (w 0x19cc40487a50242 0x1c2c16481af0212 0x124c371831d020a 0xaac1c6864b03ca) (w 0x1ea43b8836510f6 0x1eb405e800d0f12 0x39e0b282b3002e 0x1bc305806303e9)) (q (w 0x13d41da8a3f027a 0xb6c45d875b0372 0x1ea43b8801501ce 0x1eb428980170f5a) (w 0x124c0b74063802e 0x1e9c082806f8dc6 0xc7403740e780c6 0x1e9c07c80e70592)))) (q (q (q (w 0x23fc2ca406f80c6 0x10b2073c2c905fe 0x6bc0ec81f51012 0x1e9c371810501ce) (w 0x540c482db00c6 0x1bc293800d0f12 0x1942080c0170f5a 0x1ea40d7812301da)) (q (w 0xb6c0c489230566 0x124c1918527002a 0x1eb4031806f0202 0x1df40734109802e) (w 0x1e9c08084930212 0xd400a410180c6 0x42600b87ad028e 0xd5c09d885b0835))) (q (q (w 0x14c400687891012 0x16c414d8693034a 0x1e9426485d30b42 0x39c0ec83210202) (w 0x1bc08486e3020a 0x18c3d380170f5a 0x4243718105129a 0x1be03187a70b8a)) (q (w 0x80c181844b1309 0x1662073c2870ba6 0xf2c0aa8671008e 0x1dc413983cd01ce) (w 0xa1c1a980630f52 0x1bc3ad812b050a 0x40600b87ad0ba6 0xc64113808f02b5)))))))) (q (q (q (q (q (q (q (w 0x40c05b82370b52 0x2643498405025e 0x1436380db0242 0x14409b8645000e) (w 0xa1408080e5026a 0x1ea4386877106a6 0x4ac46a86e30ba6 0x1eb420e806f0eb6)) (q (w 0x1e9c26484cb002e 0x543c485b900c6 0x276407382e8800b 0x541a982850366) (w 0x132c00283f914f2 0x18c2e987a90ee2 0x1eb4037875b0256 0x24943d24005802e))) (q (q (w 0x2002002c7af000a 0x1f12016c02f005a 0xf0c21240638c9a 0x143cb406f884e) (w 0x39e55786d2811f 0x1c604c80710041 0x1d6203ec07300f9 0x11204cc757001a)) (q (w 0x1163bd80bf081e 0x43401080710aad 0x40e062838e8203 0x24fc01380251001) (w 0xbf41c44027805a 0x394061410988c2 0x441118a148247 0x1fbc240806b060e)))) (q (q (q (w 0x1ae1b3826a8023 0x4a603b8a8105dd 0x4ae05387bd0ef5 0x191c00380cb0ef5) (w 0x1ada09bc2d70c36 0x11ec0b5413b86d2 0x22640c0813b07fa 0x42a0aac46113a6)) (q (w 0x924550410b84ba 0x1340fb826d0986 0x75c0f4806110ca 0x52c32e86750d1a) (w 0x274c1fe815308f6 0xfa425d88990302 0x52e230852d05b6 0xf7c03083630709))) (q (q (w 0x54e2eb854e80c3 0x173430289690ca1 0xf0c468415b93a6 0x15642c9829f0ad2) (w 0x25b40bf8389088e 0x5ae23b88ee82cb 0x5361f48419029a 0xa1c40a85ff0eed)) (q (w 0x14c085417785b6 0x2e044800a80a7 0x22614780a5057d 0x210c0a985cd11ad) (w 0x11844b389d305b2 0x42e143867e814b 0x2ec32a80610c15 0x87452a896904c2))))) (q (q (q (q (w 0x37c010417988ce 0x9a426a86de81bf 0x11843ca80b3090e 0x17f41f482ef0976) (w 0x2ce00984a90b92 0x1aba0bfc45f0f29 0x1dec3ab418581f2 0x1a120c4c0b9030a)) (q (w 0x4420c5c0cd01ae 0x174038838506ba 0x10bc1eb85068223 0x3e40a0881f0b5e) (w 0x6461b885c3021a 0x3ca0cbc2310f29 0x624090419b863a 0x41c1a780710166))) (q (q (w 0x121c22982310dbe 0x65c17784bb08ea 0x482033c06707d2 0x19d40eb803f0316) (w 0x8c11c87c708f6 0x5443b3810d0222 0x66c0c540b388ea 0x62a0a8c1110046)) (q (w 0x1c433380b90342 0x28c17f815f025e 0x41c0a8876705ae 0x274c20e80b30dde) (w 0x1bba059c4750f8e 0x1c641fe8269036a 0x12b425485c90166 0x2ce44c8013095e)))) (q (q (q (w 0x3cc166829b0201 0xfc01040f38b8e 0x2e406680d7028a 0x3ac08b877a807f) (w 0x6dc2b881730092 0xb5c4a8830b07a6 0x8e0888022819b 0xd7405b85a9085d)) (q (w 0x1c41c28407025e 0x1b6c333810700ba 0x11d425784870046 0x97c4b2803f112e) (w 0xd0c49f403f8166 0x162404d88c5012a 0x2561818309153a 0x11e424380a30be2))) (q (q (w 0xb5c4e9841d095e 0x2cc01f889704be 0xfe03384610f66 0x188c20b802d0c05) (w 0x274c024823d0096 0x26e2e6828705ae 0x28e17f84ad0fa5 0x12cc35283db00f9)) (q (w 0x1b7c06c848702d2 0x3cc051831d0326 0xad203ec013021a 0x1e3c25684570122) (w 0x130a051c7950ed2 0x174c4268969050a 0x97c16b876908f2 0x1f43ab80a3112e)))))) (q (q (q (q (q (w 0xfe01f879500ce 0x1afa03ec1030da5 0x40c35a40a38206 0x1ab40ac83768167) (w 0x10c2788185063a 0x8a41ae838500be 0x27dc209814507ee 0x45401180b905ee)) (q (w 0x121c24184750166 0x1f425684af0146 0x8e01f896500ce 0x1e2021c2b7112d) (w 0x1bd4364825305fe 0x61407c81230d6a 0x118c08683950d96 0x1fd42e389d308aa))) (q (q (w 0x1f4011804312ca 0xb5c0734023807e 0x17433386b48087 0x103c3838387019a) (w 0x1b343bd80450172 0x274c09f84b1095a 0x19c01f80230086 0x12bc4e98094808b)) (q (w 0x1ecc2f884790906 0x10c02284870136 0x1074033803f0046 0x1e52011c045112e) (w 0x14ac01f802303e6 0x56c06381648047 0x11840aa8899035a 0x1f041f4813b015e)))) (q (q (q (w 0xfe20e89650046 0x174c1f481191131 0x10e0a9884d04be 0x274c01f804588c2) (w 0x17e086842c807f 0xcc2033c9d30089 0x52c3778079822a 0x8c25485c90bfa)) (q (w 0x1d9c01f84e312ca 0x129201fc0670026 0xfc022817f04ae 0xfe01182db13a6) (w 0x25a408580630149 0xb6c1f4818d0396 0x274c02187c702ae 0xfe01f802308c2))) (q (q (w 0x10e2b7826d11d1 0x524022c0911021 0xab42328457068a 0x1e54021878f13a6) (w 0x18e01182db007e 0x11202fc05f127d 0x1b7a022c48704a6 0x115c0d6804500f2)) (q (w 0x2e402f83ab0bfa 0x17241f4804300c6 0x1e3c01189d30952 0x4c01f87570f2a) (w 0xbe01782908087 0x11607285c70185 0x1e4a02fc56f0141 0x19e20e806393be))))) (q (q (q (q (w 0x18a03cc6fb0d61 0x10d43d6841d08c2 0x14c4f64063802e 0x14e02a82290b62) (w 0x135202ac0130631 0x4c315407d8026 0x25600986408123 0x4b204dc0131035)) (q (w 0x4c18f40a18026 0x29600981308147 0x58a009c01300b1 0x277a029c9bd00a6) (w 0x3140844059883a 0x1eb436880590f26 0x1d940c786ec80b3 0x162057c10d020e))) (q (q (w 0x3840484059886a 0x1bb42fe807d80fa 0x1eb41f480631392 0x2a3a059c0590f96) (w 0x21c04840b784ea 0x11d40b180b70d62 0x1d941da84b305fe 0x2bc02c83e900c6)) (q (w 0x14a043c7ad0f96 0xfa40318087063a 0x1f2c3df80b3015e 0x3c03340538f5a) (w 0x2cc02986ed031e 0x1812029c7cb0f7e 0x14a033c0f101d6 0x6044084053886a)))) (q (q (q (w 0x2264241847912d2 0xa1c16a867f065e 0x1e4c3e1877f00c6 0xc82043c7cb0866) (w 0x14c043876505f6 0x1bb408380590f5a 0x1eb403187cb047e 0x14e00b84350166)) (q (w 0x11e44c683e7012d 0x8642bb801280b3 0x171407c821509fe 0x1b42009c4c901ca) (w 0x15a412c40638122 0x16e2c5858900b6 0x119417383cd1189 0x174c3e9889711de))) (q (q (w 0x1dfc3b283e908fe 0x14c3d087cb0f86 0x25e2b58090810f 0x25c05080790dd9) (w 0x17f450b86d1010e 0x48203cc4a90f96 0x154052408780e2 0x29606880de80ab)) (q (w 0x36c08280d3010d 0x2be036869e810f 0x1e4059c4390f59 0x14c45587a0816f) (w 0x30e36880b70f26 0x242062c0a302c5 0x284c08d80c50116 0x6bc44187be8117))))))) (q (q (q (q (q (q (w 0xcac106803901ca 0x22c09083a501fe 0x12f425f834f00e2 0x1f2c03e80530f42) (w 0x1e4c0b880790f5a 0x23c406180790166 0x24b43d6408b80a6 0x22ac03140b380f2)) (q (w 0xc7408282c901ea 0x22c159800f0dda 0x18e02987a10166 0xfe42e983cd0105) (w 0x1f0c23a885f0c0e 0x1e843b283f90386 0x20a045c06300a6 0x181c2e9827503d6))) (q (q (w 0x20e1e683f90386 0xeb40ae800b069d 0x1ac4057812f00fe 0x1e43d687c30106) (w 0x1d9403188d50dda 0x742005c0530f42 0x22c06b8055010a 0xa1c0f78121032a)) (q (w 0x2dc3c980830d62 0x2043b288d50dda 0x1e8403180790f5a 0x2a02ac7c300a6) (w 0x1ac402a80691426 0x2dc3c981ef0106 0x18c04087a10f86 0xa1c02980790f5a)))) (q (q (q (w 0x242005c7cb0eca 0x1fc1d680a30286 0x1ac406b806d00f6 0x2dc3c9808303de) (w 0x1f0c46a86ed074a 0x14c03180810f42 0x1e43d68765050e 0x83a005c00b0f96)) (q (w 0x2c0828097097a 0x1e8405988ab0da2 0x14e03c87ad00a6 0x2e00582b3001d) (w 0x2cc00580530dd9 0xaac4c6400b802e 0x5e02c8a8a801f 0x14e2b684830be5))) (q (q (w 0x156005803f0f29 0x18e136810f05b9 0x9544918555005d 0x19ac33786550082) (w 0x263423c847f08c2 0x1dc17784bb131e 0x162a017c5d307d2 0x25a450d855904de)) (q (w 0x1ac09584ad1502 0x4409b863302da 0x274c1438027014e 0x20e2008c00b07d2) (w 0x3bc037842700ae 0x72c0bc8177008e 0x6b416d89d3004e 0x912020c00b07d2))))) (q (q (q (q (w 0x158413f404788ae 0x7c33588bf019e 0xa433a865d00b6 0x6ec279401f870a) (w 0x764089402986d2 0x16e3bd800a80af 0x15b402f89491021 0xd141e5822d11b2)) (q (w 0x1254144834a80d3 0x1b62e987d3023a 0xc14178805f11b1 0x21e43d5840d00da) (w 0x1a42e982e70fea 0x6042e982e711e6 0x17e00582db037e 0x100407787bb0695))) (q (q (w 0x20e42ac8187024a 0xa1c00582db10f2 0x274c1e6817b0ba6 0xc5c3e9406d8016) (w 0x2b400c80630a76 0x2c16d85d305ce 0x1e9c011879a80c7 0x8c3c3406f8016)) (q (w 0x1e8a03bc00b0f12 0x2c3ca87af007e 0x2c01f878c80f3 0x150c2a3839280f7) (w 0x20601f875680ff 0x169c27583e30331 0x9407d8383070e 0x1f844e98003005a)))) (q (q (q (w 0x2362001c00b0a32 0x166427384e9001e 0xa1c2e980890152 0x3e005851905ae) (w 0x3c06580010005 0x274c10b86550c3a 0x2c16b8a1714da 0xaf4024809c8003)) (q (w 0xb5c14383031246 0x188c00040038016 0x602d80030c9a 0x246a007c3530015) (w 0x2f416b80d5118a 0x146443d83650556 0x7141c040258016 0x5a041c3e308ca))) (q (q (w 0x110a00bc00b0a26 0xa8c005408588ca 0x256417888b28113 0x144c3f38aa305ce) (w 0x22e2e9800b0ace 0x114c0c1855302c1 0x28e4b48923140e 0x2a633f859105cd)) (q (w 0x2a056c52b0015 0x2c604780af8162 0x37401040b3886a 0x364004803906e6) (w 0x26c2d782d100e2 0x6440a086f504f6 0x16a004c0f9021a 0x239c35440398172)))))) (q (q (q (q (q (w 0x482038c05d00e6 0x41c0a740398072 0xd2403880390016 0x243ad84330f12) (w 0x2cc3d787a70f4a 0x2ba01cc0ad0162 0x1244d64071886a 0x1f541858069045a)) (q (w 0xa14363807d0dc6 0x3c0c088c10bfa 0x1ea44e985c90ba6 0x10cc3c4800b05ae) (w 0x170c091875b0093 0x1c404787af0f4e 0x10e400240398072 0x144449480698072))) (q (q (w 0x1444055800b0072 0x1c60058039000a 0x4e00580130601 0x239c035802d0cd9) (w 0x1740398019013e 0x174c20e89d30b92 0x2c29585110f2a 0x3a408f87ec8033)) (q (w 0x6a405c80190242 0x144322800700b6 0xb5c2e98353050a 0x1a43ca878f0026) (w 0x274c03884cb01ca 0x2c01c8511083a 0x1c21c82e0800f 0x2c01c841d000a)))) (q (q (q (w 0xa9404e82a6800b 0x4e21987a2800f 0x14ac00881370251 0x144e982d7014e) (w 0x1d8c42540118016 0xa1c15382a50056 0x9a00cc00b05ae 0x2c00280110a56)) (q (w 0x46271840b0026 0x14008852b0f65 0x252008c00b09c6 0x24407087670bfa) (w 0x138c00284a90b92 0x482009c00b0022 0x213c052813501fa 0x38c36d8a55011a))) (q (q (w 0x12ec350816700e6 0x119c25483e91496 0x902013c4e3000a 0x9c07c885510ee) (w 0x4400986d308ce 0x4e2718005083a 0x1d9c3d180450011 0x62004c0110026)) (q (w 0x46005847f014e 0x138c00280090816 0x1afc03e80348027 0x17242fe816f0016) (w 0x2423f800b0952 0x285c00984e3000a 0x4e27180050012 0x1b8200cc4330d89))))) (q (q (q (q (w 0x1f8400c807d0866 0x12a400585c90bfa 0x4c00484e3000a 0x174c2718005105e) (w 0x28418940198012 0x220436285fd05de 0x3e442a86e11492 0x1425485c90eb2)) (q (w 0x64005800909c6 0x2af2004c4330026 0x2427180050952 0x138c00280230016) (w 0x23a004c00b0012 0x20c00f40138872 0x11c1f4821f10da 0x274c3d987c106ca))) (q (q (w 0x10e4047840b0012 0x23a00cc00b0a56 0x643d1401f94a6 0x191443d865a8033) (w 0xd942b882ab0382 0x1d7c3b087d111b2 0x274c005847f0022 0x102c00980118012)) (q (w 0x21c01a40278032 0x240058a170d96 0x23c23f800b1196 0x9e01380190872) (w 0x1e742058a170001 0x1e6c00c800f14da 0x2c00482d7004e 0x2a2a000c027009e)))) (q (q (q (w 0x285c36280871492 0x2d4004879b0032 0x601380010eb2 0x42007c0750f29) (w 0x92008c00b0a22 0xc0428883530f1e 0x17240078011000a 0x2c004800113a6)) (q (w 0x401d8794801f 0x1e32008c00b0012 0x40048005113a 0xc400740058022) (w 0x1600580050022 0x74a007c5fd012d 0x6000800b000a 0x2c00084330045))) (q (q (w 0x421a8048800b 0x4421a87ae8023 0x1d6a008c001000a 0x40088005086a) (w 0x3cc17f891a800b 0x1bc03c810d0ace 0x10cc0028009083a 0x1b1a002c001086a)) (q (w 0x107403b80050206 0x42198023086a 0x146403740058016 0x1074004800b0866) (w 0x421a80050002 0x5d42ed81268003 0x7415e81e701d6 0xb6c4e982870616))))))))) (q (q (q (q (q (q (w 0x1e9a002c00b0002 0x15c4467400980f6 0x1e2008c0010722 0x2200cc4350866) (w 0x22ca004c433086a 0x174c09e89d300b2 0x6e440e810b0796 0xed4181800b05b6)) (q (w 0x75a011c001065e 0x1e2410485670052 0x42c00886510046 0x6e41da881d0606) (w 0xcbc21a84330012 0x2c00082db13a6 0x2a004c41d0032 0x10d4219875b0102))) (q (q (w 0x1fb2004c0090023 0x14185801d000e 0x2c00082db050e 0x19340428968800b) (w 0xbc0b686310c6e 0xfa4029878b0532 0x42c2e98a171272 0xfc197878f000a)) (q (w 0x416d89d300aa 0x10cc00484e30016 0x12540338ab2800b 0x743ea87ed02b6) (w 0x1b8c19781570616 0x274c3d787890f52 0x416d810b050e 0x10cc00284350016)))) (q (q (q (w 0x27641fd88c4800f 0x194430583b900c2 0x6605f8303027a 0x246c02583c90679) (w 0x416d89d30fa6 0x10d43c4401d8016 0x16c00c801c8047 0x174c04481570302)) (q (w 0x274c3d787a9065e 0x8c0a384e3083a 0x10cc002810b000e 0x2c00082db0012) (w 0x1b0a002c011086a 0x121c44088970086 0x10cc02a803f0dbe 0x1e00282b30016))) (q (q (w 0x1b8c3c4808b00bd 0x44e984330f5e 0x1e21a800712ca 0xfc417800f0d85) (w 0x1e42e9800b0b92 0x1400384350866 0x3c3634009883a 0x10cc00487890206)) (q (w 0x17240028007086a 0x2c000852d0016 0x143f087a2800b 0x5c0b6802e800f) (w 0x274c32a83cb0c6a 0x285c005800105b6 0xb6c00183448013 0x22001c00b0002))))) (q (q (q (q (w 0x14c1f487990532 0x285c2e980031272 0xb6c085840b065e 0x1c3ce800b0002) (w 0xe00287a3000a 0x2003c9d30265 0x1ecc20580030082 0x274c30280368007)) (q (w 0x1400180128013 0xd7c07686748007 0x114c232893b06ca 0xfa4023800f912e) (w 0xb6c4e9875d0b72 0x120400587610002 0x7c35f80db011e 0x24e400180050eb2))) (q (q (w 0x46005800105b6 0x14c0be81df005d 0x285c1f8847f1462 0x11c05489d30ba6) (w 0x4e005800105b6 0x1d742dc833f0ece 0x1d8400082db0b92 0x14005808f0eb2)) (q (w 0xb6c49c80030022 0xe21c800b0002 0xc0028abd0015 0x2c0028003007a) (w 0x6a42b3806c8023 0xb4c00881390f1e 0x44e980030132 0xca001c0050016)))) (q (q (q (w 0x46005800105b6 0x172400bc5fd0141 0x241a00cc0030016 0x1e64128804d0146) (w 0x29840fb834109d6 0x1941b683b71326 0x2a400c86a704ea 0x416d80db07d2)) (q (w 0x1e7400182b30016 0x66002808f0d8a 0x17f414e80970dc1 0x23c00c87870f46) (w 0x1b14001800b0b92 0x6600280c9000a 0x1405a846701ed 0x120400740198032))) (q (q (w 0x5ac00182b313a6 0x2c00c800105b6 0x3c00986b2801f 0x36c2e483e9067e) (w 0xb6c00c87b30b72 0x1bba00ec00b0002 0x2c2e485fd012e 0x24c1f4800f0026)) (q (w 0xc2dc87b3003a 0x36c00c8005011e 0x15640a681f6801f 0x21044dc83b700ca) (w 0x1fc00182b30d56 0x2c00082db0032 0x2c00082db1272 0x200ec005011e)))))) (q (q (q (w 0x7200fc00b02f6 0xc2e4800f002e 0x5f41ce400f8016 0x2a5423f83cd0026) (w 0x2a44e983f10ba6 0x416d8019008e 0x16e400886d30016 0x3c002808f0d9a)) (q (w 0x4400f86c88023 0x22007c439001e 0x156420c826d03f6 0x2ec1f480070416) (w 0x87452a89650182 0xb6c002808f08ce 0x3c00580190002 0x20c449440058872))) (q (q (w 0x154c01081210e16 0x168414d81830172 0xb344918345140e 0xc7402b85c500c6) (w 0xd43c68147020a 0x143ca878f0036 0xc1598019001a 0x2c00082db13a6)) (q (w 0x54000800b0a5a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h36 h44 h56 h58 h59 h62 h64 h76 h80 h92 h94 h96 h108 h120 h127 h188
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1025,(R u57 Z2080 57),Z3318⟩,⟨(R Z298 u69 69),(R u96 Z1225 96),Z2389,Z3765⟩,⟨(R u76 Z542 76),Z1565,Z2643,Z3992⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u56 Z2872 56),Z4098⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1065 85),Z2188,Z3422⟩,⟨(R Z405 u80 80),Z1288,Z2421,Z3902⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1591,(R u56 (R u36 Z2659 36) 56),(R Z4016 u127 127)⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),(R u121 Z2934 121),Z4130⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1112 85),(R u37 Z2278 37),Z3495⟩,⟨Z476,(R (R Z1366 u59 59) u155 155),(R u108 Z2478 108),Z3948⟩,⟨(R (R Z695 u30 30) u142 142),Z1712,Z2700,Z4037⟩,⟨Z957,(R u37 Z1961 37),(R u121 Z3029 121),(R Z4153 u127 127)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1169 85),(R u62 Z2341 62),Z3609⟩,⟨(R u76 Z501 76),(R u94 (R u85 Z1475 85) 94),Z2593,Z3971⟩,⟨(R Z774 u80 80),(R u36 Z1771 36),(R u62 Z2771 62),Z4059⟩,⟨Z989,(R u56 Z2019 56),(R u62 Z3166 62),Z989⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R Z1039 u92 92),Z2112,Z3323⟩,⟨Z335,(R u57 Z1242 57),Z2394,Z3820⟩,⟨(R u76 Z546 76),Z1571,Z2647,Z3998⟩,⟨Z898,(R u37 Z1875 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4115⟩⟩,⟨⟨(R u1 Z39 1),Z1076,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3430⟩,⟨(R u1 Z415 1),(R (R Z1312 u58 58) u154 154),Z2435,Z3909⟩,⟨(R Z640 u5 5),(R u96 Z1641 96),(R u36 Z2663 36),Z4021⟩,⟨Z930,(R u37 Z1908 37),(R u121 Z2938 121),Z4135⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1132 21),(R u37 Z2290 37),Z3505⟩,⟨(R Z480 u12 12),(R Z1388 u92 92),(R u121 Z2516 121),Z3953⟩,⟨Z727,(R u36 Z1726 36),(R u37 (R u21 Z2720 21) 37),Z4042⟩,⟨Z968,(R u37 Z1972 37),Z3052,(R Z4161 u127 127)⟩⟩,⟨⟨(R u76 Z172 76),Z1182,(R u62 Z2346 62),Z3632⟩,⟨Z512,(R u85 Z1487 85),Z2610,Z3975⟩,⟨Z786,(R u36 Z1775 36),(R u56 Z2812 56),Z4081⟩,⟨Z994,(R u56 (R u36 Z2028 36) 56),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z994⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1050 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3328⟩,⟨(R Z349 u69 69),Z1256,Z2400,Z3854⟩,⟨Z554,(R Z1576 u32 32),Z2651,Z4004⟩,⟨Z906,(R u101 Z1890 101),(R u57 Z2925 57),Z4119⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1103 85),(R u108 Z2250 108),Z3470⟩,⟨(R u65 Z447 65),(R Z1338 u92 92),Z2450,Z3915⟩,⟨Z647,(R u37 (R u1 Z1666 1) 37),(R u36 Z2667 36),Z4026⟩,⟨Z941,(R u37 Z1915 37),(R u121 Z2944 121),Z4141⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1142 21),(R u101 Z2317 101),Z3521⟩,⟨(R u76 Z489 76),(R Z1392 u92 92),(R (R Z2563 u58 58) u178 178),Z3958⟩,⟨Z731,Z1732,(R u101 (R u85 Z2746 85) 101),Z4047⟩,⟨Z972,(R u101 Z1995 101),Z3105,Z972⟩⟩,⟨⟨(R u76 Z181 76),Z1194,Z2370,Z3661⟩,⟨Z529,(R u96 (R u94 Z1527 94) 96),(R (R Z2618 u59 59) u179 179),Z3981⟩,⟨Z830,Z1808,Z2823,Z4085⟩,⟨(R Z1011 u148 148),Z2046,Z3231,(R Z1011 u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1060 85),(R u108 Z2154 108),Z3412⟩,⟨(R Z400 u80 80),(R u121 Z1274 121),Z2406,Z3897⟩,⟨Z564,(R u96 Z1582 96),(R u36 Z2655 36),Z4008⟩,⟨Z922,(R u101 Z1895 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4125⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1108 85),(R u108 (R u76 Z2262 76) 108),Z3488⟩,⟨Z459,Z1358,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3942⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1692 65) 101),Z2688,Z4031⟩,⟨Z945,(R u101 Z1939 101),(R u121 Z2980 121),(R Z4147 u127 127)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1157 85),(R u62 Z2335 62),Z3545⟩,⟨(R u76 Z497 76),Z1403,Z2589,Z3964⟩,⟨Z761,(R Z1760 u100 100),(R u62 (R u56 Z2767 56) 62),Z4055⟩,⟨Z982,(R u101 Z2000 101),(R u57 Z3117 57),Z982⟩⟩,⟨⟨(R Z272 u5 5),(R u96 Z1213 96),Z2385,Z3670⟩,⟨(R Z533 u12 12),(R u96 (R u94 Z1538 94) 96),Z2636,Z3985⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1819 36),(R (R Z2856 u120 120) u127 127),Z4092⟩,⟨(R Z1015 u148 148),(R u57 Z2067 57),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1015 u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1028,(R u121 Z2093 121),Z3319⟩,⟨Z300,(R Z1231 u120 120),Z2390,Z3769⟩,⟨(R u76 Z543 76),Z1566,Z2644,Z3995⟩,⟨Z883,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u56 Z2875 56),(R Z4101 u127 127)⟩⟩,⟨⟨Z35,(R u85 Z1068 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3424⟩,⟨Z406,Z1296,Z2426,Z3905⟩,⟨Z618,Z1596,(R u56 Z2660 56),Z4017⟩,⟨Z927,Z1905,(R u121 Z2935 121),(R Z4132 u127 127)⟩⟩,⟨⟨(R u1 Z91 1),Z1129,(R u37 Z2281 37),Z3496⟩,⟨Z477,Z1378,(R Z2485 u80 80),Z3950⟩,⟨(R u94 Z714 94),(R u36 Z1723 36),(R u37 (R u21 Z2710 21) 37),Z4039⟩,⟨Z959,(R u37 Z1969 37),(R u121 Z3039 121),Z4156⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1170 85),Z2342,Z3610⟩,⟨Z504,(R u94 (R u85 Z1481 85) 94),Z2594,Z3972⟩,⟨(R Z775 u80 80),(R u36 Z1772 36),(R (R Z2803 u120 120) u126 126),Z4060⟩,⟨Z990,(R u36 Z2022 36),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z990⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R Z1040 u92 92),Z2117,Z3325⟩,⟨Z343,(R u57 Z1245 57),Z2395,Z3823⟩,⟨(R u76 Z547 76),Z1572,(R u56 Z2648 56),Z3999⟩,⟨Z899,(R u37 Z1885 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4116⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1077 21),(R u108 Z2205 108),Z3445⟩,⟨(R u1 Z417 1),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2437,Z3910⟩,⟨(R Z643 u5 5),(R u96 (R u94 Z1647 94) 96),(R u56 (R u36 Z2664 36) 56),Z4023⟩,⟨Z932,(R u37 Z1910 37),(R u121 Z2941 121),Z4136⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1133 21),(R u37 Z2296 37),Z3506⟩,⟨(R Z481 u12 12),(R Z1389 u92 92),Z2541,Z3954⟩,⟨Z728,(R u36 Z1727 36),(R u101 (R u85 Z2736 85) 101),Z4043⟩,⟨Z969,(R u37 Z1974 37),(R u108 Z3090 108),(R Z4166 u127 127)⟩⟩,⟨⟨(R u76 Z175 76),Z1188,Z2347,Z3635⟩,⟨Z524,(R u85 Z1488 85),Z2613,Z3976⟩,⟨Z792,Z1782,(R u56 Z2813 56),Z4082⟩,⟨Z1000,(R u36 Z2029 36),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1052 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3355⟩,⟨Z353,(R u121 Z1265 121),Z2401,Z3866⟩,⟨Z555,(R Z1577 u32 32),(R u56 Z2652 56),Z4005⟩,⟨Z908,(R u101 Z1891 101),(R u57 Z2926 57),Z4121⟩⟩,⟨⟨(R u65 Z65 65),(R u94 (R u85 Z1104 85) 94),(R u108 (R u76 Z2253 76) 108),Z3471⟩,⟨(R u65 Z449 65),Z1341,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3917 u127 127)⟩,⟨Z648,(R u37 (R u1 Z1672 1) 37),Z2675,Z4027⟩,⟨Z942,(R u101 Z1935 101),(R u121 Z2945 121),Z4142⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1144 21),Z2329,Z3522⟩,⟨Z492,Z1393,(R (R Z2565 u58 58) u178 178),(R Z3960 u127 127)⟩,⟨Z734,Z1737,Z2753,(R Z4049 u127 127)⟩,⟨Z979,(R u101 Z1996 101),(R u62 (R u57 Z3106 57) 62),Z979⟩⟩,⟨⟨(R u76 Z184 76),(R u56 Z1195 56),(R Z2379 u126 126),Z3663⟩,⟨Z530,(R u96 (R u94 Z1529 94) 96),(R (R Z2619 u59 59) u179 179),Z3982⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,Z2824,Z4086⟩,⟨(R Z1012 u148 148),Z2052,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1012 u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1061 85),Z2168,Z3415⟩,⟨(R Z401 u80 80),(R u121 Z1277 121),Z2408,Z3899⟩,⟨(R u108 (R u76 Z595 76) 108),(R u96 Z1584 96),Z2656,Z4011⟩,⟨Z923,(R u101 Z1896 101),(R u121 Z2930 121),Z4126⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),(R u108 (R u76 Z2265 76) 108),Z3489⟩,⟨Z465,(R (R Z1363 u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3943⟩,⟨Z671,(R u101 (R u65 Z1698 65) 101),(R (R Z2694 u100 100) u120 120),(R Z4033 u127 127)⟩,⟨Z946,(R u101 Z1941 101),(R u121 Z2981 121),Z4148⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1166 85),Z2336,Z3559⟩,⟨(R u76 Z498 76),Z1409,Z2590,Z3965⟩,⟨(R Z771 u80 80),(R Z1761 u100 100),(R u62 (R u56 Z2768 56) 62),Z4056⟩,⟨Z983,Z2011,(R u57 Z3118 57),Z983⟩⟩,⟨⟨Z284,(R u96 Z1216 96),Z2386,Z3752⟩,⟨(R Z534 u12 12),(R u96 (R u94 Z1540 94) 96),Z2639,Z3986⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1822 36),(R u56 Z2860 56),Z4093⟩,⟨Z1016,(R u57 Z2070 57),(R u96 Z3309 96),Z1016⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1036 u92 92),(R u121 Z2100 121),Z3321⟩,⟨Z331,Z1235,Z2391,Z3773⟩,⟨(R u76 Z544 76),Z1569,Z2645,Z3996⟩,⟨Z894,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u56 Z2880 56) u64 64) u184 184),(R Z4102 u127 127)⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1069 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3427⟩,⟨(R u1 Z408 1),(R (R (R Z1310 u30 30) u58 58) u154 154),(R Z2429 u127 127),Z3907⟩,⟨Z619,(R u96 (R u94 Z1634 94) 96),(R u36 Z2661 36),Z4018⟩,⟨Z928,(R u37 Z1906 37),(R u121 Z2936 121),Z4133⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1130 21),(R u37 Z2284 37),Z3500⟩,⟨Z478,Z1381,(R u57 Z2490 57),Z3951⟩,⟨(R Z719 u80 80),(R u36 Z1724 36),(R u37 (R u21 Z2716 21) 37),Z4040⟩,⟨Z962,(R u37 Z1970 37),(R u121 Z3040 121),Z4157⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1171 85),(R u62 Z2343 62),Z3611⟩,⟨Z505,(R u94 (R u85 Z1482 85) 94),Z2606,Z3973⟩,⟨Z779,(R u36 Z1773 36),Z2806,Z4062⟩,⟨Z991,(R u56 (R u36 Z2023 36) 56),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z991⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1041 u92 92),Z2124,Z3326⟩,⟨Z344,(R u57 Z1248 57),Z2398,Z3824⟩,⟨(R u76 Z548 76),Z1573,Z2649,Z4000⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z4117⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1080 21),Z2214,Z3449⟩,⟨(R u1 Z420 1),(R (R (R Z1314 u30 30) u58 58) u154 154),Z2439,Z3911⟩,⟨(R Z644 u5 5),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u56 Z2665 56),Z4024⟩,⟨Z934,(R u37 Z1911 37),(R u121 Z2942 121),Z4138⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1140 21),(R Z2299 u173 173),Z3517⟩,⟨(R u76 Z486 76),(R Z1390 u92 92),Z2547,Z3955⟩,⟨Z729,(R u36 Z1728 36),(R u101 (R u85 Z2742 85) 101),Z4044⟩,⟨Z970,(R Z1983 u167 167),(R u108 Z3095 108),Z970⟩⟩,⟨⟨(R u76 Z178 76),(R u56 Z1189 56),(R u62 Z2348 62),Z3641⟩,⟨Z525,(R u85 Z1490 85),(R (R Z2615 u59 59) u179 179),Z3978⟩,⟨(R (R Z798 u12 12) u32 32),Z1785,(R u56 Z2814 56),Z4083⟩,⟨Z1001,(R u56 (R u36 Z2030 36) 56),Z3225,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1057 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3375⟩,⟨Z370,(R u121 Z1268 121),Z2402,Z3868⟩,⟨Z557,(R Z1578 u32 32),(R u56 (R u36 Z2653 36) 56),Z4006⟩,⟨Z920,(R u101 Z1892 101),(R u57 Z2927 57),(R Z4123 u127 127)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1106 85),(R u108 (R u76 Z2256 76) 108),Z3473⟩,⟨(R u65 Z450 65),Z1353,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3940⟩,⟨Z650,(R u37 (R u1 Z1677 1) 37),Z2677,Z4028⟩,⟨Z943,(R u101 Z1937 101),(R u121 Z2974 121),Z4143⟩⟩,⟨⟨(R u65 Z127 65),(R Z1154 u151 151),Z2330,Z3524⟩,⟨Z495,Z1396,(R (R Z2567 u58 58) u178 178),Z3962⟩,⟨(R Z745 u143 143),Z1757,(R u62 (R u56 Z2764 56) 62),Z4052⟩,⟨Z980,(R u101 Z1997 101),(R u62 (R u57 Z3111 57) 62),Z980⟩⟩,⟨⟨(R Z190 u100 100),(R u56 Z1201 56),Z2382,Z3665⟩,⟨Z531,(R u94 Z1532 94),Z2629,Z3983⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1813 u100 100),Z2832,Z4088⟩,⟨(R Z1013 u148 148),(R (R Z2058 u100 100) u120 120),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1013 u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1062 85),Z2170,Z3417⟩,⟨(R Z403 u80 80),(R u121 Z1280 121),Z2412,Z3900⟩,⟨(R u108 (R u76 Z600 76) 108),(R u96 Z1585 96),(R u36 Z2657 36),Z4012⟩,⟨Z924,(R u101 Z1898 101),(R u121 Z2932 121),Z4127⟩⟩,⟨⟨Z87,(R u94 (R u85 Z1110 85) 94),(R u108 (R u76 Z2268 76) 108),Z3491⟩,⟨Z466,(R (R Z1364 u59 59) u155 155),(R u108 Z2467 108),Z3944⟩,⟨Z678,(R u101 (R u65 Z1703 65) 101),(R (R Z2698 u100 100) u120 120),Z4034⟩,⟨Z954,(R u37 Z1959 37),(R u121 Z2982 121),Z4149⟩⟩,⟨⟨Z141,(R u85 Z1167 85),(R u62 Z2339 62),Z3560⟩,⟨(R u76 Z499 76),(R u21 Z1458 21),Z2591,Z3968⟩,⟨(R Z772 u80 80),Z1765,(R u56 Z2769 56),Z4057⟩,⟨Z985,(R u36 Z2016 36),(R u57 Z3124 57),Z985⟩⟩,⟨⟨Z287,(R u96 Z1219 96),Z2387,Z3756⟩,⟨(R u76 Z539 76),(R u94 Z1543 94),Z2641,Z3989⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1825 36),(R u56 Z2862 56),Z4094⟩,⟨Z1018,(R u57 Z2074 57),(R (R (R Z3311 u120 120) u126 126) u127 127),Z1018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1037 u92 92),(R u121 Z2106 121),Z3322⟩,⟨Z334,(R u57 Z1239 57),Z2392,Z3774⟩,⟨(R u76 Z545 76),Z1570,Z2646,Z3997⟩,⟨Z897,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4114⟩⟩,⟨⟨(R u1 Z38 1),(R u85 (R Z1075 u69 69) 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3428⟩,⟨(R u1 Z414 1),(R (R (R Z1311 u30 30) u58 58) u154 154),(R Z2432 u127 127),Z3908⟩,⟨Z621,(R u96 (R u94 Z1636 94) 96),Z2662,Z4020⟩,⟨Z929,(R u37 Z1907 37),(R u121 Z2937 121),Z4134⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1131 21),(R u37 Z2287 37),Z3501⟩,⟨Z479,Z1387,Z2511,Z3952⟩,⟨Z724,(R u36 Z1725 36),(R u37 (R u21 Z2719 21) 37),Z4041⟩,⟨Z967,(R u37 Z1971 37),(R u121 Z3041 121),(R Z4160 u127 127)⟩⟩,⟨⟨(R Z162 u12 12),Z1180,(R u62 Z2345 62),Z3613⟩,⟨Z510,(R u85 Z1484 85),Z2607,Z3974⟩,⟨Z781,(R u36 Z1774 36),(R u56 Z2811 56),(R Z4064 u127 127)⟩,⟨Z992,(R u56 Z2025 56),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z992⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1044 21),Z2135,Z3327⟩,⟨Z346,(R u57 Z1251 57),Z2399,Z3825⟩,⟨Z550,(R Z1574 u32 32),(R u36 Z2650 36),Z4002⟩,⟨Z903,(R u101 Z1889 101),(R u57 Z2924 57),Z4118⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1083 21),Z2222,Z3469⟩,⟨(R Z429 u137 137),(R u94 Z1320 94),Z2444,Z3913⟩,⟨Z645,Z1659,(R u56 (R u36 Z2666 36) 56),Z4025⟩,⟨Z936,(R u37 Z1913 37),(R u121 Z2943 121),(R Z4140 u127 127)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1141 21),(R u101 Z2311 101),Z3519⟩,⟨(R u76 Z488 76),(R Z1391 u92 92),(R (R Z2562 u58 58) u178 178),Z3956⟩,⟨Z730,Z1729,(R u101 (R u85 Z2745 85) 101),Z4045⟩,⟨Z971,(R u101 Z1986 101),(R Z3100 u92 92),Z971⟩⟩,⟨⟨Z179,(R u56 Z1192 56),Z2359,Z3645⟩,⟨Z528,(R u85 Z1493 85),(R (R Z2616 u59 59) u179 179),(R Z3980 u127 127)⟩,⟨(R (R Z803 u12 12) u32 32),Z1791,(R u56 Z2815 56),Z4084⟩,⟨Z1007,(R u56 Z2031 56),Z3227,Z1007⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 (R Z1059 u5 5) 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3380⟩,⟨(R Z376 u136 136),(R u121 Z1271 121),Z2404,Z3896⟩,⟨Z558,(R u96 Z1580 96),(R u56 Z2654 56),Z4007⟩,⟨Z921,(R u101 Z1894 101),(R u57 Z2928 57),Z4124⟩⟩,⟨⟨(R u65 Z69 65),(R u94 (R u85 Z1107 85) 94),(R u108 (R u76 Z2259 76) 108),Z3475⟩,⟨Z455,Z1355,(R (R Z2459 u64 64) u176 176),Z3941⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1678 1) 37),Z2682,Z4029⟩,⟨Z944,(R u101 Z1938 101),(R u121 Z2976 121),Z4145⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1156 85),(R u62 Z2332 62),Z3525⟩,⟨(R u76 Z496 76),Z1398,Z2588,Z3963⟩,⟨(R Z748 u143 143),Z1758,(R u56 Z2766 56),Z4054⟩,⟨Z981,(R u101 Z1998 101),(R u62 (R u57 Z3112 57) 62),Z981⟩⟩,⟨⟨(R Z270 u5 5),(R Z1203 u32 32),Z2383,Z3668⟩,⟨Z532,(R u96 (R u94 Z1537 94) 96),Z2630,Z3984⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1814 u100 100),Z2851,Z4090⟩,⟨(R Z1014 u148 148),Z2064,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1014 u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1064 85),Z2183,Z3420⟩,⟨(R Z404 u80 80),Z1282,Z2417,Z3901⟩,⟨(R u108 (R u76 Z606 76) 108),(R u96 Z1587 96),(R u56 Z2658 56),(R Z4015 u127 127)⟩,⟨Z925,(R u101 Z1901 101),(R u121 Z2933 121),Z4128⟩⟩,⟨⟨Z88,(R u94 (R u85 Z1111 85) 94),(R u108 (R Z2270 u100 100) 108),Z3493⟩,⟨Z469,(R (R Z1365 u59 59) u155 155),(R u108 Z2473 108),Z3945⟩,⟨Z684,(R u101 (R u65 Z1704 65) 101),(R (R Z2699 u100 100) u120 120),Z4036⟩,⟨Z956,(R u37 Z1960 37),(R u121 Z3027 121),Z4151⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1168 85),Z2340,Z3608⟩,⟨(R u76 Z500 76),(R (R Z1470 u30 30) u157 157),Z2592,Z3970⟩,⟨(R Z773 u80 80),(R u36 Z1770 36),(R u62 Z2770 62),Z4058⟩,⟨Z988,(R u56 (R u36 Z2017 36) 56),(R (R Z3155 u126 126) u127 127),Z988⟩⟩,⟨⟨Z288,(R u96 Z1222 96),Z2388,Z3757⟩,⟨(R u76 Z541 76),Z1553,Z2642,Z3991⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1831 36),(R u56 Z2863 56),Z4097⟩,⟨Z1021,(R u57 Z2076 57),Z3317,Z1021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
