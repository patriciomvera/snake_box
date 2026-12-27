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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772418144) (lf 57349) (lf 57349)) (lf 22542605918217) (lf 14027448463) (lf 2023635)) (node (lf 112710479126669) (lf 16040452239) (lf 9076798001593970114710) (lf 3227925)) (node (lf 30238650327059) (lf 1531963) (lf 14966972575) (lf 85771570872336)) (node (lf 999903581552459918) (lf 125908377182341) (lf 860261) (lf 1925283))) (node (node (lf 2483101701) (lf 1044931881915941000) (lf 6510223377) (lf 16712130791)) (node (lf 927837191354310790) (lf 11879686289) (lf 14967087323) (lf 3260709)) (node (lf 14429642887) (lf 102266662387868) (lf 15504023779) (lf 10940022812)) (node (lf 1859747) (lf 1035941177349128326) (lf 1925227) (lf 12080144436))) (node (node (lf 4764803079) (lf 3288703013) (lf 14698586323) (lf 2056379)) (node (lf 3025491222364862709779) (lf 6863008549520194945170) (lf 6510321741) (lf 3211583)) (node (lf 10404369013426366930962) (lf 105015911309471) (lf 1892455) (lf 98966650126366)) (node (lf 125906229502117) (lf 1925325) (lf 130307833233580) (lf 12214689846))) (node (node (lf 1122313) (lf 7449485359) (lf 16443416725) (lf 1126035162746568894)) (node (lf 10537312403) (lf 279253966913945622) (lf 53332690001951) (lf 3162451)) (node (lf 34636831121435) (lf 811075) (lf 8781695141208057757862) (lf 12215148598)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 60480119504944) (lf 117661971955796)))) (node (node (node (node (lf 1106053) (lf 15772450916) (lf 1106053) (lf 1106053)) (lf 3837138962656239321096) (lf 16040845519) (lf 2056371)) (node (lf 918828892453707908) (lf 3288719401) (lf 1843413) (lf 3277079)) (node (lf 47830836371463) (lf 1532059) (lf 53332690051105) (lf 98965710602256)) (node (lf 53328528793617) (lf 1630279) (lf 991337) (lf 100066832859176))) (node (node (lf 4630814725) (lf 10994736881380318609442) (lf 123709085556881) (lf 2023607)) (node (lf 97316511015049) (lf 3691421747) (lf 16846119067) (lf 3227943)) (node (lf 118209782145171) (lf 1432179320012849182) (lf 486445941139456036) (lf 13087506460)) (node (lf 55528894308389) (lf 5436383241) (lf 1007723) (lf 123157382692916))) (node (node (lf 4765048839) (lf 1450157) (lf 1744981) (lf 999516)) (node (lf 14161240211) (lf 30789882757140) (lf 51132995575837) (lf 3178821)) (node (lf 120407194820755) (lf 12819292335) (lf 61029808136231) (lf 117658348077086)) (node (lf 8412490009117514285188) (lf 1794243) (lf 7449927727) (lf 14228676692))) (node (node (lf 2751602697) (lf 4228243471) (lf 52232641470487) (lf 3187075)) (node (lf 117110136283283) (lf 100617327796375) (lf 12913153249393756454942) (lf 3162467)) (node (lf 52229017165847) (lf 1859779) (lf 1908841) (lf 14227767331)) (node (lf 127005338443943) (lf 14832738445) (lf 1007667) (lf 14227955796)))) (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 6510223439) (lf 9224480056518695862450)) (node (lf 96217938927759) (lf 3288702993) (lf 1794139) (lf 3326235)) (node (lf 10256777031044682629126) (lf 16845856923) (lf 53332622934048) (lf 117657408552976)) (node (lf 1335331) (lf 6912925767) (lf 136904835916005) (lf 117659019165736))) (node (node (lf 11074117765) (lf 1925293) (lf 1728595) (lf 2039929)) (node (lf 936845489248256136) (lf 3691405331) (lf 6510321755) (lf 3195179)) (node (lf 7896026205551422750854) (lf 12819325087) (lf 130307766132901) (lf 125354795368476)) (node (lf 88255274378863047984037892) (lf 57179973926920) (lf 2056427) (lf 15772057652))) (node (node (lf 13355786375) (lf 15906218149) (lf 50583239802900) (lf 17249034463)) (node (lf 46731190509587) (lf 12148170917) (lf 121510330736797) (lf 3293509)) (node (lf 1286173) (lf 2105535) (lf 495453140528185382) (lf 10604077086)) (node (lf 25841275035655) (lf 5436448837) (lf 131407143362735) (lf 15033983072))) (node (node (lf 9731907717) (lf 12819243183) (lf 51682885648406) (lf 3260675)) (node (lf 12147925125) (lf 1107989974220161174) (lf 15101321423) (lf 3162479)) (node (lf 2287540397372235497486) (lf 6778691653) (lf 57731273498665) (lf 15033172003)) (node (lf 100617059360903) (lf 5436465223) (lf 67076786634802) (lf 125358687682646)))) (node (node (node (lf 1597587) (lf 792726454291169416) (lf 663629) (lf 16443547861)) (node (lf 113810124955783) (lf 97318524493969) (lf 6376087635) (lf 3326241)) (node (lf 10671546503) (lf 1482925) (lf 1153045214564942032) (lf 15771762704)) (node (lf 811043) (lf 56630687883271) (lf 136355080093924) (lf 11275165736))) (node (node (lf 7231862348606289805445) (lf 1532067) (lf 6107619411) (lf 1007707)) (node (lf 3422724115) (lf 12148170899) (lf 6241869853) (lf 3326251)) (node (lf 10067542152) (lf 1564855) (lf 8707908163813707907236) (lf 136349911810076)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 892973) (lf 117659958689846))) (node (node (lf 11208417415) (lf 1433647) (lf 14295916693) (lf 1153058960071049406)) (node (lf 46732801187861) (lf 34638307680279) (lf 1826911) (lf 3195211)) (node (lf 10537361549) (lf 1597507) (lf 128108608413863) (lf 11275624488)) (node (lf 56627600613383) (lf 7315497029) (lf 7315726385) (lf 1597547))) (node (node (lf 9887797121271134789636) (lf 11745419407) (lf 14967038103) (lf 3350935)) (node (lf 117110136348821) (lf 31339772813353) (lf 14967070879) (lf 3342703)) (node (lf 122606218043535) (lf 97926681115943859833552900) (lf 8121032807) (lf 15435874339)) (node (lf 8486285992611741450374) (lf 7449731143) (lf 2007251) (lf 136353804124246))))) (node (node (node (node (node (lf 155653) (lf 136354475212896) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 14966972615) (lf 2023603)) (node (lf 112710479093893) (lf 8781505959783715618958) (lf 1761493) (lf 3277077)) (node (lf 47830836371475) (lf 549473243359494170) (lf 8265145767599913156766) (lf 86871082516496)) (node (lf 999903581552427150) (lf 954875284410613892) (lf 7047258153) (lf 16643981347))) (node (node (lf 4630585349) (lf 385069) (lf 663569) (lf 16712130743)) (node (lf 1187857) (lf 11879653521) (lf 14832853147) (lf 3309861)) (node (lf 14429905047) (lf 1564735) (lf 8634112179769926238370) (lf 92369446043676)) (node (lf 1351717) (lf 5436399685) (lf 893035) (lf 13087703092))) (node (node (lf 4764852231) (lf 7315267629) (lf 14295916691) (lf 8255283293)) (node (lf 10403111059) (lf 1482805) (lf 53332555702301) (lf 3244351)) (node (lf 87421711769747) (lf 12819325111) (lf 61029808365639) (lf 100066161770526)) (node (lf 125905692565637) (lf 1695939) (lf 130307833036972) (lf 15772074038))) (node (node (lf 1140924423) (lf 4228243495) (lf 9003002017000365523092) (lf 2105593)) (node (lf 12147925139) (lf 252231819058266134) (lf 53332689936415) (lf 3211615)) (node (lf 52229017165851) (lf 1614019) (lf 9076843046387410583718) (lf 1597475)) (node (lf 88859811120685952352403462) (lf 15906480325) (lf 59380607877168) (lf 123159530176596)))) (node (node (node (node (lf 1204357) (lf 136354743648356) (lf 1204357) (lf 1204357)) (lf 3837174991453258285064) (lf 14966972559) (lf 1859795)) (node (lf 87420906365063) (lf 3288719377) (lf 2040021) (lf 3293463)) (node (lf 47832447049751) (lf 2056379) (lf 53332689952801) (lf 100065222246416)) (node (lf 53328528777233) (lf 5839118407) (lf 8121032745) (lf 11274838056))) (node (node (lf 10000343173) (lf 1433773) (lf 123159329751244) (lf 16577781975)) (node (lf 792713258540826760) (lf 3959857203) (lf 9224371956933029675162) (lf 3309863)) (node (lf 100615985488007) (lf 1432179320012783646) (lf 468429893160960036) (lf 116558702215196)) (node (lf 55528088969221) (lf 57179973926980) (lf 1941739) (lf 125356405981236))) (node (node (lf 9597689991) (lf 15906250925) (lf 51132995624981) (lf 8188166236)) (node (lf 7748434236364146507923) (lf 252230719546621972) (lf 6241820701) (lf 3195205)) (node (lf 981886983952629915) (lf 12819292319) (lf 495453140528414790) (lf 123155906297886)) (node (lf 8412526040113556504708) (lf 1925339) (lf 13503516619794991923246) (lf 14362001475))) (node (node (lf 9740061023700435124228) (lf 7449600047) (lf 47834326425623) (lf 3195139)) (node (lf 10537312389) (lf 135801968320663) (lf 12913148743045081579550) (lf 3228003)) (node (lf 52231030448159) (lf 1613893) (lf 7047274597) (lf 14228414548)) (node (lf 100616656707719) (lf 15906480269) (lf 811091) (lf 15772319828)))) (node (node (node (node (lf 1335431) (lf 16643981419) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 663631) (lf 16712114405)) (node (lf 113810124972175) (lf 3288670225) (lf 6376104027) (lf 3178785)) (node (lf 10671546515) (lf 1532085) (lf 53332622835744) (lf 123154966773776)) (node (lf 303139) (lf 5839052807) (lf 128108608659625) (lf 123156577386536))) (node (node (lf 13221601413) (lf 1433763) (lf 5839167571) (lf 17249018089)) (node (lf 936845489248239752) (lf 92484965266054652776169490) (lf 53332555816989) (lf 3244331)) (node (lf 1237141) (lf 1564859) (lf 128108474179749) (lf 126454307012636)) (node (lf 88255274414894044026257412) (lf 57179973910536) (lf 1941613) (lf 136351522422836))) (node (node (lf 10134610055) (lf 1417357) (lf 46734747664404) (lf 17249001711)) (node (lf 46732801122323) (lf 12148056213) (lf 1008927827197329564) (lf 3342661)) (node (lf 51129237069845) (lf 17248542897) (lf 131407277777123) (lf 15771877406)) (node (lf 56628003282983) (lf 6241787981) (lf 16040714415) (lf 15302418532))) (node (node (lf 11342520453) (lf 11879702671) (lf 47834259308566) (lf 3293443)) (node (lf 14295408773) (lf 1107986125593821334) (lf 15101321375) (lf 3211631)) (node (lf 3468267126628559306766) (lf 5704818693) (lf 8121032807) (lf 15033720928)) (node (lf 127005875364007) (lf 6376005711) (lf 2023669) (lf 126458199326806)))) (node (node (node (lf 873787397950718084) (lf 1044931881915957412) (lf 6510223437) (lf 16443547829)) (node (lf 113811198828687) (lf 11879702673) (lf 8255168603) (lf 3178789)) (node (lf 12282224791) (lf 1482909) (lf 1859683) (lf 136349106503696)) (node (lf 1351843) (lf 98531217821735768159698950) (lf 128108541542568) (lf 15771959336))) (node (node (lf 1105927) (lf 1925307) (lf 5839151123) (lf 1007675)) (node (lf 5570207763) (lf 12550856883) (lf 53332555767885) (lf 3309873)) (node (lf 1269787) (lf 12819226783) (lf 9003056068993060733092) (lf 10603487262)) (node (lf 99517145063557) (lf 1695949) (lf 7315693645) (lf 123157516910646))) (node (node (lf 13355901063) (lf 3288719399) (lf 14832804037) (lf 1153058960070918334)) (node (lf 46732801122309) (lf 30239992635415) (lf 53332690034775) (lf 3244363)) (node (lf 14832345229) (lf 565315) (lf 131407143297191) (lf 12080021539)) (node (lf 56628540203047) (lf 7315628109) (lf 7315529777) (lf 1925315))) (node (node (lf 86321394720901) (lf 16040452263) (lf 16577650887) (lf 3211529)) (node (lf 117110136283269) (lf 66524279136309) (lf 14967038159) (lf 3252619)) (node (lf 855771350710796430) (lf 125908377247941) (lf 66527500754985) (lf 15436374118)) (node (lf 8486322024707295297670) (lf 7449862223) (lf 2007219) (lf 125359358771296))))) (node (node (node (node (node (lf 155655) (lf 126459138850916) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 16040714439) (lf 2056419)) (node (lf 774704907479523460) (lf 1450033) (lf 1843415) (lf 3326229)) (node (lf 47832446984211) (lf 1564859) (lf 1843297) (lf 10939924496)) (node (lf 18144022470673) (lf 1026932878448541828) (lf 8121032805) (lf 16644333688))) (node (node (lf 2483200005) (lf 483375) (lf 6510223377) (lf 2023655)) (node (lf 26940249612297) (lf 797232803100295312) (lf 14967070875) (lf 3326245)) (node (lf 100615985488019) (lf 34638576148511) (lf 1876069) (lf 98966515908636)) (node (lf 29140078370853) (lf 4765294601) (lf 909419) (lf 116560312827956))) (node (node (lf 2617434119) (lf 7315234853) (lf 14430134419) (lf 8188166236)) (node (lf 14161207443) (lf 29140480991253) (lf 6510321693) (lf 3277119)) (node (lf 102815008792731) (lf 12819325087) (lf 61029808365607) (lf 13087522846)) (node (lf 125906229436549) (lf 1794255) (lf 1957999) (lf 136351656640566))) (node (node (lf 2751537159) (lf 3154436111) (lf 1761367) (lf 2105569)) (node (lf 14295408787) (lf 279253966913847318) (lf 52232909938719) (lf 3318163)) (node (lf 18144022421519) (lf 1630403) (lf 9076870068535266164902) (lf 1335363)) (node (lf 100617059377319) (lf 13758931085) (lf 1007715) (lf 125358553464916)))) (node (node (node (node (lf 1335429) (lf 15435915366) (lf 1335429) (lf 1335429)) (lf 3837174995301750325256) (lf 16040714383) (lf 1859763)) (node (lf 96216999387271) (lf 26941055115281) (lf 2040033) (lf 3326231)) (node (lf 47832446984199) (lf 12819325083) (lf 53332555735073) (lf 13087408144)) (node (lf 1297054836638056464) (lf 6912860231) (lf 860201) (lf 13087604776))) (node (node (lf 11074084997) (lf 1417379) (lf 123159329751184) (lf 16577781943)) (node (lf 936828446616682632) (lf 3557187603) (lf 1810525) (lf 3326247)) (node (lf 118209782210711) (lf 1432179319744348190) (lf 486445941139210276) (lf 117658213859356)) (node (lf 55528894341157) (lf 43985163288584) (lf 1958123) (lf 126455917625396))) (node (node (lf 10134560903) (lf 1417381) (lf 51132995510293) (lf 884828)) (node (lf 1220629) (lf 29140413874196) (lf 6241755165) (lf 3227973)) (node (lf 981886983818403986) (lf 12819226783) (lf 495453140528414758) (lf 125354929586206)) (node (lf 1368103) (lf 1053962173398220994) (lf 16040911055) (lf 14362894422))) (node (node (lf 9731907719) (lf 4058562945784431820814) (lf 52232641372183) (lf 3227907)) (node (lf 12147990677) (lf 855784546461073558) (lf 15101321435) (lf 3309923)) (node (lf 52231030431771) (lf 5704884293) (lf 66527500755045) (lf 14362001443)) (node (lf 127005875314855) (lf 8707854109071898083468) (lf 811059) (lf 136353669906516)))) (node (node (node (node (lf 1597575) (lf 16644923512) (lf 1597575) (lf 1597575)) (lf 128104447402121) (lf 6510223439) (lf 16712114389)) (node (lf 113811198713999) (lf 11215841098488869093392) (lf 6241869907) (lf 3211553)) (node (lf 12282159251) (lf 1532061) (lf 53332488618016) (lf 125353990062096)) (node (lf 319523) (lf 6912794631) (lf 136904835915945) (lf 125355600674856))) (node (node (lf 13221666949) (lf 1532079) (lf 6107603027) (lf 1153058410315284712)) (node (lf 1204243) (lf 12282405043) (lf 6241869909) (lf 3260715)) (node (lf 1237129) (lf 12819292335) (lf 9003074085041039229124) (lf 10469859356)) (node (lf 99517413531813) (lf 647245) (lf 893029) (lf 13087719478))) (node (node (lf 11208351879) (lf 1941677) (lf 50583239688212) (lf 17248936127)) (node (lf 29139004465157) (lf 1098977826827436180) (lf 1008927827197264028) (lf 3227975)) (node (lf 51129505521685) (lf 2105521) (lf 131407277777095) (lf 136350046027806)) (node (lf 30239321546759) (lf 7315529805) (lf 1076488969238724782) (lf 15436636262))) (node (node (lf 11342585993) (lf 16040468655) (lf 51682885550102) (lf 3318163)) (node (lf 14295670933) (lf 1107989974220062870) (lf 14967070935) (lf 3285391)) (node (lf 87421577519247) (lf 6778560517) (lf 860263) (lf 15301640227)) (node (lf 127005875298439) (lf 7449747535) (lf 2056437) (lf 14362173526)))) (node (node (node (lf 1089541) (lf 1044928033423917192) (lf 53331750395921) (lf 16443416757)) (node (lf 927828394321764486) (lf 11879686313) (lf 8255135771) (lf 3195173)) (node (lf 14429708439) (lf 1417373) (lf 6913040483) (lf 86871887822876)) (node (lf 1368227) (lf 127008023044231) (lf 136355080093864) (lf 136350717116456))) (node (node (lf 1543577607) (lf 1053944579064430754) (lf 102157552558725185994768402) (lf 8255135803)) (node (lf 1812127763) (lf 12282388627) (lf 6510321749) (lf 3277107)) (node (lf 32437673631771) (lf 1564847) (lf 9003074083391570215076) (lf 10940039198)) (node (lf 125906229469349) (lf 1679555) (lf 7315693613) (lf 125356540198966))) (node (node (lf 13356032135) (lf 4228259887) (lf 16443482325) (lf 1153058959534047422)) (node (lf 10182836931262867980292) (lf 34638307581975) (lf 53332690034719) (lf 3293515)) (node (lf 990878240020267148) (lf 581699) (lf 9076870068535266394310) (lf 12080930868)) (node (lf 56628540137479) (lf 14027432133) (lf 60480388137040) (lf 16643981379))) (node (node (lf 95117487743109) (lf 12819226767) (lf 14430036119) (lf 3244301)) (node (lf 7822230220957683957892) (lf 66524279136297) (lf 122609976598687) (lf 3187075)) (node (lf 999886538786652302) (lf 117111747289221) (lf 7047274537) (lf 1925155)) (node (lf 1384489) (lf 14966989007) (lf 2056439) (lf 126458870415456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301697636) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3837174995301750325284) (lf 13893165199) (lf 2056403)) (node (lf 918828891648401540) (lf 26941189333009) (lf 2040023) (lf 3211543)) (node (lf 30238650327047) (lf 1532083) (lf 53332690051153) (lf 92368640737296)) (node (lf 53328528793629) (lf 1026937276495052932) (lf 66527500738601) (lf 98967321215016))) (node (node (lf 4630683653) (lf 876603) (lf 123709085573265) (lf 2023639)) (node (lf 2951695233922430500872) (lf 1466419) (lf 14698569883) (lf 3211559)) (node (lf 118208171532435) (lf 34638307647519) (lf 486445941139456068) (lf 100066027552796)) (node (lf 29139809902597) (lf 5436399625) (lf 876643) (lf 117659824472116))) (node (node (lf 4764917767) (lf 11879686309) (lf 8043744303020015894674) (lf 999532)) (node (lf 12013756563) (lf 30789882757156) (lf 6241820749) (lf 3350935)) (node (lf 120407194837147) (lf 105015642808479) (lf 56631493189671) (lf 116558836432926)) (node (lf 6641602578041397330052) (lf 1925327) (lf 7449927759) (lf 14227767363))) (node (node (lf 2751537157) (lf 7449468967) (lf 52232641470535) (lf 3162371)) (node (lf 117108525670547) (lf 279253416822489110) (lf 52232641437727) (lf 3342687)) (node (lf 34636831121431) (lf 1728707) (lf 9076870067985174806694) (lf 1597603)) (node (lf 96218610196615) (lf 15906611405) (lf 1007699) (lf 126458065109076)))) (node (node (node (node (lf 1597573) (lf 15772467302) (lf 1597573) (lf 1597573)) (lf 3837174995301750308872) (lf 1712209) (lf 1728691)) (node (lf 113809185431687) (lf 3288703017) (lf 136354475983060) (lf 3244315)) (node (lf 10256632915856606773254) (lf 12550824091) (lf 53332622934096) (lf 116557896908816)) (node (lf 1297089471455658000) (lf 5302181895) (lf 8121032745) (lf 116559507521576))) (node (node (lf 13221568645) (lf 1532077) (lf 123159329734800) (lf 16577650871)) (node (lf 936845489248256140) (lf 3959873587) (lf 53332555817045) (lf 3162411)) (node (lf 118209782145159) (lf 12819325111) (lf 125909316706469) (lf 123155772080156)) (node (lf 55528894275589) (lf 57179302821896) (lf 1925347) (lf 12080472116))) (node (node (lf 11208302727) (lf 11611185293) (lf 50583239802948) (lf 17249034479)) (node (lf 29139004465171) (lf 30789882642452) (lf 121510733455517) (lf 3260741)) (node (lf 981886983952621714) (lf 1564849) (lf 468430992672604198) (lf 126454441230366)) (node (lf 30239724216359) (lf 1679437) (lf 16040911023) (lf 15033172035))) (node (node (lf 11342520455) (lf 11879702695) (lf 51682885648454) (lf 3252619)) (node (lf 14295474325) (lf 1107989974220161190) (lf 15101321431) (lf 3342691)) (node (lf 52231030431767) (lf 6778626117) (lf 7047274597) (lf 14362632278)) (node (lf 127004935774343) (lf 1695823) (lf 679987) (lf 123159664394326)))) (node (node (node (lf 1335443) (lf 128104447385737) (lf 6510223437) (lf 16712114357)) (node (lf 96217938911367) (lf 11879702697) (lf 8255152219) (lf 3244321)) (node (lf 14429642899) (lf 12550840477) (lf 17248821471) (lf 126453501706256)) (node (lf 417827) (lf 56630687948871) (lf 136904835899561) (lf 126455112319016))) (node (node (lf 13221798021) (lf 1925295) (lf 5704933395) (lf 2056315)) (node (lf 1543675923) (lf 12550840499) (lf 51133398294557) (lf 3309867)) (node (lf 1220745) (lf 12819292319) (lf 9003074085041039229092) (lf 15771861020)) (node (lf 95119098552453) (lf 745549) (lf 893005) (lf 116560447045686))) (node (node (lf 13355835527) (lf 15906218125) (lf 14832804051) (lf 1153058960071049438)) (node (lf 46731190509573) (lf 1499191) (lf 1008927826794610844) (lf 3162443)) (node (lf 10537361557) (lf 17181425840) (lf 131407277777063) (lf 11274616867)) (node (lf 56628540153895) (lf 6241755205) (lf 7449976913) (lf 1925187))) (node (node (lf 756683911430455428) (lf 12819226791) (lf 14967038151) (lf 3326211)) (node (lf 117108525670533) (lf 9076653868811560468630) (lf 122610245099679) (lf 3309935)) (node (lf 122606218076311) (lf 55531042021381) (lf 7047274537) (lf 15302156388)) (node (lf 6715398561535624495238) (lf 6375989319) (lf 2007267) (lf 15772336214)))) (node (node (node (lf 1409359877) (lf 1044931881915957384) (lf 794705) (lf 2040055)) (node (lf 927837190414786694) (lf 97318390276241) (lf 4501428942933745877018) (lf 3227941)) (node (lf 12282159239) (lf 12148121757) (lf 106993846205060452603936802) (lf 10469269532)) (node (lf 1466531) (lf 963883583311200390) (lf 136355080077480) (lf 100067638165556))) (node (node (lf 2617319431) (lf 1417261) (lf 14430150867) (lf 2056411)) (node (lf 3422740499) (lf 12550824083) (lf 53332555767837) (lf 3309875)) (node (lf 10404368998033204142098) (lf 1564831) (lf 9003074085041038983332) (lf 92369580261406)) (node (lf 125905424130181) (lf 1794253) (lf 130307497500845) (lf 126456051843126))) (node (node (lf 7305658333200028598407) (lf 3288719375) (lf 14295802005) (lf 1153056760510791870)) (node (lf 10182981046450943836164) (lf 279253966913945638) (lf 53332690001999) (lf 3342667)) (node (lf 1302559) (lf 680003) (lf 9076870068535266394278) (lf 12214255651)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 60480388137008) (lf 16644595832))) (node (node (lf 112709673787525) (lf 16040583343) (lf 122609976533143) (lf 3178773)) (node (lf 1237015) (lf 66524279119913) (lf 14967038111) (lf 3219847)) (node (lf 999903581552459926) (lf 125907840311429) (lf 8121032805) (lf 1335403)) (node (lf 26940786663461) (lf 16040730831) (lf 2023651) (lf 15033262176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efa40bc39108dd 0x180c17a48198ae6 0xad417842ed85da 0x206e219847085eb) (w 0x207632285e7089d 0x16d41b885810a59 0xccc19e823c903f 0x21e1f280868667)) (q (w 0x20862a785ed05c5 0x14fa411c39108e9 0x157a29cc5390bee 0x53a29fc6030c1a) (w 0xb82184c15d0612 0x17bc23848258bd2 0x13c427683cc904f 0x20ae15482e09053))) (q (q (w 0x10cc228482d8216 0x38c078801a905f 0x44c08c801a9063 0x10cc08584729067) (w 0xaf415d814c906b 0xcc419d823c906f 0x20e628e854a8663 0x5ea41dc6ff0db1)) (q (w 0x12243c9483d867e 0x1782420c78f107f 0xd2c17648438ae6 0x18a41a582f0908b) (w 0x212617d82ca908f 0x6d40de88090479 0x15b43fd484b8336 0x213e343810e909b)))) (q (q (q (w 0x1caa428c1b50479 0x8f2429c72501ea 0x1fac1994855853a 0x99416f48578ed6) (w 0xaa4424426984d2 0x1e3c07a87869093 0x1ecc07a87ec90b3 0x19d633a868a90b7)) (q (w 0xee435b86e50db9 0xcfc1ab468b8452 0x8a433c86b890bb 0x217e31482f08d73) (w 0xcdc430c1eb05d9 0x2196070813890c7 0xbc2433c33f0305 0x17b42954869857a))) (q (q (w 0x3b407787a490d7 0x19e4346485390a6 0x1e143ef801a8d1b 0xd0e1a1823c90db) (w 0x21be0cd819d0439 0x8a2438c62905e5 0x13cc43346b78d6e 0x1cf43a2801a90cf)) (q (w 0x47409081170e8b 0x1f34419874890e7 0xbca419c8730ede 0x67c3b088738c5e) (w 0x45400d4875833a 0x4740c14877823e 0x21ee2da87e490f3 0x1acc43ec6fb0cd9))))) (q (q (q (q (w 0x9442e1487f800e 0x882440c5350a76 0x92e2e1824b04a2 0xee4003887d0db5) (w 0x21f6304866084a3 0x2202428c85105a9 0xaa416348838702 0x221e37d86da910b)) (q (w 0xb52444c5e50a51 0xaa416f488b856a 0x19de33c8676911b 0x184233cc2b90195) (w 0x17ac293488f8c7e 0x93411e4891889e 0xad417a82d50682 0x224e15d86108683))) (q (q (w 0x8f244ac1a9040d 0x36422848978576 0x16d43de4899897e 0x2276219846e9137) (w 0x8f244fc41f0a29 0xc7419848a18c82 0xdc422748a386ae 0x229e30b8634914b)) (q (w 0x19b6337866d000d 0x5fa337c6130a69 0x225c1784145828a 0x8f2454c19d03e6) (w 0x16d43ca48ab83d2 0x22be2c683b0915b 0x21fc11448b1883e 0x22ce1b8845490ff)))) (q (q (q (w 0x8a245ac41f0755 0x179429346b38d66 0x1b6e36d83b8916f 0x8f245cc3130479) (w 0x214218bc31f062e 0xc7e2d886090616 0x113c428c5e70c91 0x13e40a384aa9177)) (q (w 0x31c16048bd8c7e 0xb0621580b2818f 0x199e3348667000d 0x1142334c14302fd) (w 0x12fc28848bf897e 0x230e19c86589183 0x1982450c5b11141 0xaa417148c589f2))) (q (q (w 0x11cc2f782e2918f 0x232e1c0853a9193 0x1922466c34b0cc1 0x234616488cf8bd2) (w 0x234e22182bd0c21 0x39e07381430195 0x2ac05880810855 0x235e03880ac91ab)) (q (w 0x2c405583e10855 0x236e0a1817a91b3 0xb2246ec5b50c99 0x107c1d848df81b2) (w 0x238e0c3851091c3 0xe7a472c5b50c89 0xc3c30848e78806 0x11fc47343118622)))))) (q (q (q (q (q (w 0x16e4323447f86ca 0x23a620f851291cf 0x12f4475c41f0a1d 0x23be030813891db) (w 0x138447548f181fe 0xee441d86e291e7 0x1ec46b44eb89d6 0x23d613c809e9077)) (q (w 0x22e247bc48b0f49 0x62c28848b98632 0x143a47dc4c511f3 0x195a47ec41f098a) (w 0x17d4243839f0806 0x1741b286210c6a 0x23fe331855b0ab2 0x1f82480c1a9103d))) (q (q (w 0xf8c29b4903890e 0x46c17849058a76 0xb2c2f68528920f 0x242e265882e9213) (w 0x9e4050490d81b2 0x24462f5854a921f 0xa6c45c491388e6 0x108c1d8491586ae)) (q (w 0x246604d8180922f 0x158a48dc4cb08a1 0x247631085910a42 0xa9248fc5cf0479) (w 0xd5c13a89218492 0x92418a823c9247 0xc7411e492586ae 0x136432d4927862a)))) (q (q (q (w 0x24ae279865a9253 0x1532496c36b0a79 0x1bfc365492f8a3a 0x16c02e82f28d97) (w 0x24ce2f5854e9263 0x154249ac5210abd 0xcd4493493783ae 0x48c43a493986ae)) (q (w 0x9bc08f81f890eb 0x24ee17782f1033a 0x159a49ec5b50c8d 0x25062e2893f8712) (w 0xce432c855705dd 0x25162da852c9287 0x251e0e680ff05e5 0xd5a4a4c4230765))) (q (q (w 0x22e4198894b84de 0x244141494d8632 0x22e44a683310536 0xcf445c494d8632) (w 0x11ca4a8c915129f 0xce417749539266 0x18a417a49558c52 0x205417e87c312af)) (q (w 0x19941ab826f1172 0x256e332835692b3 0x1f6c4aec8b904de 0x25664ac80591062) (w 0x4e4030858f0411 0x1962104c1a3039a 0x9bc45c88a10b5a 0xc64175866506ae))))) (q (q (q (q (w 0x82615a82d50412 0xbf410487c312b9 0x82440a895c8413 0x205445c420992b2) (w 0x1f0c45c42eb84ee 0xbac17e833904ee 0xad44aa42098412 0x1fb417e87b705d7)) (q (w 0xbf417587b892b3 0x2564219895d8ff2 0x11ca4acc4850912 0x258607f895f8722) (w 0x1f0a175c20905d5 0x1ce24b1c81505fa 0x259606680ed1236 0x253a4b3c0510ac5))) (q (q (w 0x16c09c496992c6 0x13c42b3839f00a2 0x189432c865f0c0a 0x22e413a896b890a) (w 0x25b633287df06ae 0x1a42118389115d 0xa6c139871b00be 0x4dc418895b1172)) (q (w 0x258c3ef896d0266 0x22be10482eb12d2 0x25aa4b6c3890761 0x17a4b5c7b506aa) (w 0x4cc09b883112da 0x1c2c034842312d6 0x22e414d827504e6 0xbf44ad858f0f6a)))) (q (q (q (w 0x258c1048969115e 0x1a448b405f85d6 0x22e414d870b1063 0x253c3df839112b6) (w 0x1c6a457c2fd0b1e 0x15f445c829b1062 0x1d52418c3571022 0x20c4239810b067e)) (q (w 0x20443e283910cca 0xbac4b1805f115e 0x12144ae820912b2 0x159c2ce405f8412) (w 0x17dc30682d48413 0xd5c13a865885d7 0x19dc00348318666 0x22be03483b28cef))) (q (q (w 0x253c32c827512b5 0x108c2f149599172 0x17cc2fa895892bb 0x12344b1866500be) (w 0xcd44a582ee92b3 0x17d42f988c29297 0xad44a588b90b5a 0x123402f86650be6)) (q (w 0xe442a8405f92b2 0x25a6149870e92b3 0x19944b5c33906ad 0xd5a4b6c05f050a) (w 0x60a4b7c815129e 0x19944b749718122 0x25be02f8285091a 0x18c44b1894f12b5))))))) (q (q (q (q (q (q (w 0x17c142896d12de 0xd0e1a4834280bf 0x256e30d81c505a9 0xbca4b6c27b05dd) (w 0x25be15a82f504ee 0xb524b9c62d05e9 0x240984975849a 0x171433041318016)) (q (w 0xbb413c818292ef 0x9bc1764347868e 0x25ee1a182f492f3 0xe444bec51d0a9d) (w 0x1fc48788d692ff 0xbbc32d882909e2 0x18a44bd49818c52 0x255e19c895692f7))) (q (q (w 0x2aa4c1c8a10cb1 0x1c524c2c04f00aa 0x16417749878526 0x21d616b88749313) (w 0x262e0ce819f12a9 0xbf44c6c48d0f09 0x17e02f898b0ec2 0x22824c5c4890f49)) (q (w 0x24a432f898f84ea 0x24a607f881b09b2 0xbb415d826f0479 0xd5c124892905e2) (w 0xbfc02f87b10672 0xbfc02f898b0cca 0x12143d349298c52 0x24a602f82ff1252)))) (q (q (q (w 0x246a4c5c0ff1035 0x8d4190499181b2 0x182432c49938456 0x265e4a58275132b) (w 0x20a24ccc33906ae 0xaec4c0865b0852 0x266411e88a1054a 0x7f419c83570492)) (q (w 0x21dc08f811b102a 0x1f7e33289290fbe 0xce44cc892106ad 0x21de24487ec9053) (w 0x248619a897906ad 0x1ce4244890d0fd9 0x1f7c4908815124e 0x1f7e494805f0f66))) (q (q (w 0x1f7a4bcc279124d 0x1fe23efc6290cca 0x123449487df090a 0x1ecc17e879e8fbf) (w 0xbfc17c87c49253 0x1234494c9291303 0x26323efc05f0fbe 0x17c3ef875d05fe)) (q (w 0xee444386cc80bf 0xad408d88468fbf 0x2636302853c910f 0x197632e85fd0cbd) (w 0x243a043c033010d 0x15447a465f80aa 0x17562d685d491eb 0x148a1d0c3650741))))) (q (q (q (q (w 0xd941cf452386d2 0x111e1b38446873f 0xe121c1c3630705 0xd8c1c3438586c6) (w 0x7de0ce81f6870f 0x7e20fdc19d03f5 0x16ac2e141f9833a 0x17062d585c08b87)) (q (w 0x71a0e4c19b0391 0x66c0e541c78336 0x243e31182f48397 0x31a445c6171115) (w 0x6540ef40c7861e 0x78e0ca81e283bf 0xaca0f0c19503c1 0xd7c21e42b3832e))) (q (q (w 0xde61ad8378861f 0x172a1cdc35d0735 0x169c28f443d8b4a 0x6c60c981b08a3f) (w 0x218a0d9c1930365 0x188c483412b8256 0x218e30c88ca8b97 0x22a2465c56f12fd)) (q (w 0x17d418f48a98c5a 0x92e2d5824a863f 0x220a483c66512a1 0x18a44a148838c32) (w 0xd064b783409287 0x1a339c673000d 0x19c4003466b8cd6 0x19c63578228800f)))) (q (q (q (w 0x8a2357c6b10451 0x1af415942298d6a 0xace35f82b28d63 0xee235ac6d70771) (w 0x1b741dc46bd8db2 0xee636f83b88d7f 0x147a187c6e1061d 0x1bbc28f46d78dd6)) (q (w 0x1b76376851e8db3 0x1bc228fc6e90a3d 0x1bf433846df8dfa 0x1ad637e86b48ce3) (w 0x147a187c6fd061d 0x1bfc34e451f8dfa 0x19ae37f866a8d3b 0x1af2357c6ff0d5d))) (q (q (w 0x1bec34046bd8dfe 0x1a7e37d869e8d03 0x1b32354c6fb0d51 0x1bec36a46cd8df6) (w 0x1b5e37d86d68dab 0x1b3a350c6f50d41 0x1bd400346cf8dea 0x8a637a8228800f)) (q (w 0x19ca368c6e50da1 0x1b9435f46738dca 0x1a9636386a48d7f 0x1ab2348c6c70d21) (w 0x1b1c34246ad8d8e 0x1a6636386988d0b 0x6a363c7db0035 0xd9c00d43c38786)))))) (q (q (q (q (q (w 0xd8e1b1801a86cf 0x6a370c7630035 0xd6400d46e58fb2 0xd961b2801a86b3) (w 0x6a1b4c3690035 0xf2400d43bd877a 0x1ba63c6801a8793 0x6a375c7d30035)) (q (w 0x1f3400d46ed8f92 0x1bc63da801a8ddf 0x6a37ac7d50035 0x1e8c00d46fb8fa2) (w 0x1bfe386801a8dfb 0xf3200dc7290035 0x1d9c1e640198032 0x3e00783cc8e1b))) (q (q (w 0x1c3200ac0150799 0x1e0436343cd8f02 0x148e0d085228d8f 0x1b82063c19f018d) (w 0x1dfc37246e18322 0xd663b283588dcb 0x1b621b4c1a106d1 0x66436e46d98332)) (q (w 0x147e0cc851e8dbb 0x1ba236bc1990dad 0x1ddc37546e98eb2 0x1bb63b586ec8dd7) (w 0x1bc2377c76f0ddd 0x1dec37a46f18ec2 0x1bee3b986fa8deb 0x1bfa37ec75d0df9)))) (q (q (q (w 0x1c8400d46ff8e0a 0x1c1645482ec8037 0x14f2386c1a91211 0x1d8e32687298b66) (w 0x1d9e0d4886b058d 0x1e3615682ab10fd 0xb544ba802d0391 0x5400c886c8f47)) (q (w 0xd8a3dac815001e 0x21b23e4c11f022a 0x158a3e6c11f022a 0x1f4e0f687d18c5a) (w 0xb223eac2fb1059 0x1f6e17d87d98552 0x21ae0de82b905a9 0x1eb2454c34310bd))) (q (q (w 0xe4c33649098722 0x254623884750876 0x25fe27384e50d7d 0x1ba24ccc1bb05a9) (w 0x1bf24cdc11f022a 0x25724cec11f022a 0x9244c7499f8b12 0x196c4d0c65d131f)) (q (w 0x26960d482c69347 0x26924d3c36b08c5 0x19124d2c93d0bd2 0x9424d4c5290bca) (w 0xeca128c437086a 0x136424049ab883e 0x74c0ec887e935b 0xa8414d823c935f))))) (q (q (q (q (w 0x105420d83b89363 0x2f605e813e8837 0x12cc4d9c4dd0a21 0x171426c86568967) (w 0x20544d8871a936b 0xac417049b78f0a 0x162c2c1880a9373 0x26f6257844e9377)) (q (w 0x89619482250659 0xca619c833f0e85 0x8f2196c4af1365 0x22c0c149b384ea) (w 0xf9404449bf90da 0x27060eb854e87cb 0x17724e1c1d505c5 0x1dd24e2c5a30b4a))) (q (q (w 0x271e0c981990a52 0x191a4e4c5b50a4d 0x106a4e5c5a30b52 0xce433049cd8c72) (w 0x27462d48644939f 0x19824e9c63b0c91 0xd6c22749d58c4e 0x9c29649d786be)) (q (w 0x27662d385288a5b 0x276e12e825b05c9 0x82a4e8c5a313a1 0x153a4eec1950326) (w 0x96c49749df808e 0x1144ef492f84c2 0x14b60d5852c93bf 0x112c24a80bb061d)))) (q (q (q (w 0x278628e89de861f 0x27624f1c43f08c5 0x16f432349d98b46 0x279e45b864693cb) (w 0xd8a4f4c4110761 0x22244f249eb806e 0x9410549e58b7a 0x6400a86ea93db)) (q (w 0x90c32649ef801e 0x27ce31782f493e3 0x20724f5c19b13d5 0x19224fac3d107aa) (w 0x5437749f78c72 0x27e63fb8019001e 0xb824fdc6050cc1 0x111424049fd855e))) (q (q (w 0x26f621a89bc93ff 0x177a500c4ff0e8d 0x16d42f14a03887a 0x281e2028660940b) (w 0x253448a827f1171 0x107620e8514929b 0x28262d685b10cad 0x1972505c60905a9)) (q (w 0xc6445c83330b9e 0x283e18d8720941b 0x3e607c80fb0035 0x1fac3a3894d0e1d) (w 0x253438a4a118ed6 0x18e43224a139012 0x3e607480f8942b 0x158c2ae827b03ed)))))))) (q (q (q (q (q (q (q (w 0x148e2d7852283ef 0x149a50bc6510c21 0xb8a293c36f0b76 0xfc42a54a1983ba) (w 0x138c28943f587ea 0x28760f282ee9437 0x153250fc5b30c99 0x18dc2f286610b8a)) (q (w 0x23fc2af4a218c92 0xe8247fc61f0aba 0x11fa2aac555080a 0x30c0a7447f80b6) (w 0x135c1df84d28187 0x1e8c2ce853489a7 0x1504318813908b6 0x138439f445b81ea))) (q (q (w 0x16cc4b0845a89af 0x134c324864d0bce 0x116e25685050636 0x288e27086270f21) (w 0x289608981190dd1 0x1e72513c04f0dd1 0x16d44f34a29891a 0x2102516c3711457)) (q (w 0x24844924a2f8a0a 0x1e24492c6650672 0x1c8c076878705f6 0x121409987911216) (w 0x28c63ac879b019a 0x197412486411365 0x199419c83570cb6 0x26ce3ac879b0c5a)))) (q (q (q (w 0xbec3c386651419 0xe443cb89b30f12 0x206c21984d908e6 0x4e424280ff0f22) (w 0x28bc246879d1462 0x28a24d9c7590f36 0xbec3c34a0d8b12 0x289e15e8a269453)) (q (w 0x1e42514ca290f11 0x16cc29c4a2f890a 0x259e02789669463 0xce419e88b91451) (w 0x28a63ac879b06ae 0x34406b839310fd 0x132c4e983b10b72 0x1c8c211899f1216))) (q (q (w 0x22e418d870704b2 0x1e2c3ab879b120e 0x249a43fc7590f32 0x1e243918629132e) (w 0x21fc3c382fb1322 0x10cc3ac879b069e 0x1e743328a29050a 0x28344d98061091a)) (q (w 0x21062828841145e 0x7e243fc57f0f29 0x241e02e827b0ab6 0x249a4cbc4250bc5) (w 0x143a418c31d1062 0xe342a549b389b2 0x138440d4a0d8b8e 0x28ce085881a9453))))) (q (q (q (q (w 0x7143068a1f0a6d 0x1e5a50fc61b12b6 0x3c450f4a358af2 0xdc29981c8943f) (w 0x28e61f585c2946f 0x72616a89750391 0x28ee0c584250a29 0x28f613c862d03f1)) (q (w 0x23a251fc1890a21 0x1c41604a418312 0x20dc37483bf04a6 0x1c1417882a1057a) (w 0x9e404981f90c5a 0x60c0bf82ed00aa 0x61c383873f0236 0x143c28a84d90316))) (q (q (w 0x1e6c0a884c50672 0xb064208793083e 0x1d643cd89790305 0x241c240497985da) (w 0xbc4304860f0cc2 0x1cfc2708a230f22 0xbb43c984d912f2 0x21043c9841f0a1e)) (q (w 0x143a4bcc2c10e46 0x1e4439f8a2389c2 0x107c4bc81230236 0x1b6a4bcc8410f26) (w 0x11d400e838b12a2 0x1e2c3ab80ff1336 0xc743824a438f32 0x1841d883910f2e)))) (q (q (q (w 0x290a522c79b0272 0x1e44522811b09ae 0x13043c7848301de 0x107c4bc84bd0962) (w 0xb0439188410f26 0x135e19c879d0b12 0x249a4bcc4bd0a1d 0x24e408d884504de)) (q (w 0x25e427086630e7e 0x121c24587910f1e 0x107c160872309ae 0x21043c987590f36) (w 0x135e49988168583 0x216422d89a70755 0xe4417d84490f0e 0x1e5c3ce848f0af2))) (q (q (w 0x180430186250c3e 0x1e4c20f85f30bfe 0xb043c487911082 0x16e42db868a88b7) (w 0x96426289d30c9a 0x1e6c18d88b90e46 0x1d643cc878b0eae 0x21043c982fb0f0e)) (q (w 0x217242cc2c10f12 0x21643ce86631346 0x136c39f833f08b6 0x1d643c884e109be) (w 0x116e26c88410f26 0x198439f828110f1 0x192428a8637030e 0x22e41998723097a)))))) (q (q (q (q (q (w 0x1d643cd83190636 0x1e7417d87870c4e 0x116c24184870f1e 0x1e244208793083e) (w 0x18d222dc4d90582 0x23f439148598c42 0x116c42087930636 0x122c476878e90f3)) (q (w 0x21e43c382fb0f3a 0xb043c488410f26 0x121c3c842c188b6 0x2106290853688b7) (w 0x4e243cc433102d 0x268e075893380e2 0x19be2c885210cdd 0x243a4b6c27f12d9))) (q (q (w 0x262615a86231312 0x7cc2e7899512a9 0x290e02c81f8932b 0x228a522c41f0bc5) (w 0x18d2523c3151362 0x249a524c6210b22 0x228c19f865d04ea 0x14ae1b8852a9147)) (q (w 0x1972525c6630cb5 0x15ac2944a4d84ea 0x5dc0ae456b8a3a 0x124c24c845082ef) (w 0x29462908610949f 0x60a4ebc4bd13ad 0x294e19e865d0502 0x22d2471c4e111c5)))) (q (q (q (w 0x29561ad835d0b12 0x21aa52bc4f10cb9 0x29543e74a598c36 0x295252dc48914ab) (w 0x16241d74a55890a 0x11cc07f813900c2 0xd6c1af835d0f96 0x1f1c22980cd14aa)) (q (w 0x295652d835b06be 0x4e252dc4f30cb9 0x17142a54a5d80ea 0x29861c1853a94bf) (w 0x12343e389d70f9d 0x1bc10f49d78916 0x295652a87dc94c7 0x4e2532c0f50271))) (q (q (w 0x275c52a4a6780de 0x295615485f093af 0x32a534c4f30a31 0x45c07182b9088a) (w 0x29b612b85c294d7 0x170a537c5210a75 0xd742374a7184aa 0x12f42274a7386be)) (q (w 0x29de0f6821c94eb 0x18d253cc5b30bc5 0x7342a74a7b8cc6 0x29fe19c82ec94fb) (w 0xb52540c1ed05e5 0xb52541c0f50c3a 0x2a1e15a8a858c36 0x186c0de80e305a9))))) (q (q (q (q (w 0x13be27786569513 0x2332545c6a903c5 0x6f454348cd8c52 0x2a3e41382e2951b) (w 0x5400780190dd9 0x3c43764a918fd6 0x3ac3764a9381c6 0xa5c42a4a9581c2)) (q (w 0x2a5e31682ee90ab 0x157254cc43308e5 0x124c1dc4a9b8c4a 0x18b444943db87b6) (w 0x2a7601b81c69127 0x283254fc5210fa5 0x36c33b4a0d8aea 0x12f445d4aa181a6))) (q (q (w 0x110c07486789547 0xc36186814c81d3 0x8f233cc82705c1 0x19dc1ed4aa5860a) (w 0x19241648647004a 0x46c04e4aa7858e 0x27647a82ed00a6 0x5f23c6c78d0591)) (q (w 0x624289430d861a 0x2aae2df853c9553 0x164c54f4aad86fe 0x4344e181b0953f) (w 0x1adc35986730d3e 0x2ac6122864c955f 0x2ace140840d0ba9 0x252a558cab1058d)))) (q (q (q (w 0x199449388310c12 0x1242394ab58c52 0x17c255bc10d05c6 0x21ac3704ab98866) (w 0x11d2435c06f00e6 0x3c44ad4abb8712 0x47c08a86e1157b 0xcd450e4abf856a)) (q (w 0x6541c8854e943b 0x16d42944ac18332 0x271e2da89c69587 0x3ec4cc4ac58eea) (w 0x64c29540fb8c3a 0x454370452b8332 0x64445c4999823e 0x3c43704ac78efa))) (q (q (w 0x16d44d44ac981c6 0x1de40ca88ca9597 0x1dd419a82ef03e6 0x25bc091876d157e) (w 0x11c24b7c629056a 0x24d255fc66109b2 0xcd4177493583e6 0x2b1a566c62d03e6)) (q (w 0x163c3ab496f92de 0x2b3e30782d4958f 0x1e0a568c4870ed9 0x6d410d4ad38b12) (w 0x2b561f18382836b 0x2b5e33086070901 0x2ae60cc81971571 0x15a40cc81931585))))))) (q (q (q (q (q (q (w 0x164456087789587 0x1db45618ad98eea 0x229a561c569090e 0x2b0c453c61f0cc6) (w 0x2b6e25e882e9587 0x22e256ec3711175 0x6f4435821d03d2 0x2b743ba861b0b26)) (q (w 0x1dc42418769097a 0x2b243be8191090a 0x23c44ee4adf873a 0xbf40cb819505c6) (w 0x2b0c3c1896f0ebe 0x2b7c3ab8ac711e3 0x2b0c3c1839d1592 0xea42878770958f))) (q (q (w 0x132c22a84d9090a 0x3fc3b4871f0902 0x277406680f501da 0xbf42c788f105c6) (w 0x2b0c3c18197032a 0x1da256fc96f0ebe 0x2b8626c848311da 0x12f43ba8593143d)) (q (w 0x120c37087690a56 0x2b842408121022e 0x18ac5638adf0eae 0x21aa295c4850ee2) (w 0x16242954a1f9592 0x1d5a295cac30f06 0x33416a88f1037a 0x132c56e87751236)))) (q (q (q (w 0x1da42c4831b0e3e 0x17e43078431087e 0x14ae56187830a56 0x271a563cac315a5) (w 0x2b0c3c187750afe 0x1da4485871e95a7 0x2b7e06680f501da 0x14ac3b68ac711e2)) (q (w 0x21ac1f1824a958f 0x6f456f85370a76 0x148456387570b26 0x14ac3b68ad30c36) (w 0x1dc426c88fc8497 0x2b043b684850cc2 0x1de456187830ae6 0x180c304871f0496))) (q (q (w 0x9ec56482d50636 0x14ae0de861b03ce 0x21ae30d806f143d 0x21ac10c82770a55) (w 0x6441898855037a 0xe8c28742778efa 0x64413b88b88a57 0x15ec47842778efa)) (q (w 0x2b0c3c1824b0ef2 0x132c1d2845490d7 0x3d407687690e3e 0x27742a7886b019a) (w 0x1d7c17e8199032a 0x9dc3ab857b12de 0x2b0c3c1824b0ef2 0x1dd42b689c6832b))))) (q (q (q (q (w 0x1e0c1258779032a 0x33416641959586 0x6543ad8193032e 0x157c202839e8333) (w 0x9de2bc8ac08497 0x29ea435c5931589 0x1e0c30f86150ad2 0x64c16348f18b12)) (q (w 0x25be0ca875b032e 0x8f403981b70441 0x7ac0f288550dc2 0x217c17682bd0576) (w 0x1b8619c877d0322 0x1cc11081bf1589 0xe24e3c6e11332 0xe040df85391472))) (q (q (w 0x1cc4e3829d158a 0x1d7c0cc86e11332 0x25bc17f82fb0eae 0x1e0c47881950eb6) (w 0x1de20ccc7690916 0xbfc3ab886b04ee 0x23c40ca875b12de 0x6643b4848b0f06)) (q (w 0x184c40f87748333 0x6640c986630c6a 0x207c56c42778c3e 0x6640c982770ad2) (w 0x1e0c17d82c684ef 0x1d6c0c9819704ee 0x28a439d4277832a 0x1b8239dc0ff0236)))) (q (q (q (w 0x1cec1768139042a 0x1dc425e8451019a 0xce44c8871f156a 0x664219877d0322) (w 0x6543ad82ff0eae 0x8564b782770ebe 0x64c0cb80d90599 0x20c20c9c1950eb6)) (q (w 0x2ae438f86370cc6 0x6643be81910326 0x1d7c10a87830c46 0x1194247419784ee) (w 0x85630384628333 0x2b4213bc62d1269 0x79449346e1832e 0x1df40c8833905da))) (q (q (w 0x1d7c09182ff0eae 0x1da40c9871f05f6 0x25bc0cb876d0906 0x6543ad86e10f06) (w 0x64e19c885e8323 0x1b5a0cac3610db9 0xd8436c419786c2 0x147e1b0851e8daf)) (q (w 0x2a4a1f5c3eb14d9 0x15b44be46d981ea 0x1b862b689e08dbb 0xf6a38fc61f1495) (w 0x1ddc50943db8b46 0x1d5e31689948e77 0x10b23adc24113c9 0x1592216c42f0776)))))) (q (q (q (q (q (w 0x2a22217c5610bfe 0xd243ab45618572 0x1d5e26389f48acb 0x15b638a856d0e2d) (w 0xee23afc1a91091 0x28d23b4c4af0976 0x6bc165476d8b1e 0x1dc621988a4835f)) (q (w 0xd9a3bac6230c69 0x183c01687a300de 0xe442a5402d8336 0x10c44d347798a3a) (w 0x27ba3bec46f0756 0x17ac22847839012 0x20c601f81de903f 0x207c26c852b0a9d))) (q (q (w 0x1154318848f0902 0x23c637184e890d7 0x17ac29349358d7a 0x41415882e292df) (w 0x2666133843c932b 0x644333867f01b9 0x22741f983b0934f 0x9040d9489d8716)) (q (w 0x120c46587ee938f 0x8640e681e90ffa 0x20043fd88b910aa 0x6ec15b8073001a) (w 0x62c28a49dd81f6 0x27962628a3a93c3 0x2bc39b88fb0e31 0x13e40bc842b001e)))) (q (q (q (w 0xd5433084d90a02 0x27be098831b0cb2 0x21544fac27b0431 0x27ba509c5ad1172) (w 0x1824301803906fa 0x4c419f82b71426 0x340dd80fb056a 0x22e413c818093df)) (q (w 0x13541e584a10946 0x27bc019846307d2 0x187432c83550432 0x284c30786090c06) (w 0xad4098833f056e 0x340dd831b01f6 0xade1f5803881f7 0x4e24f7c3810a7a))) (q (q (w 0x120c4f789dd01f6 0x187403981bb05d6 0x135423140fb81ea 0xef41e4836313bb) (w 0x159c2cc821c943f 0x284c50f805900b6 0x180c0cf860f0572 0xc4c30e82d505d6)) (q (w 0xe142314a298636 0x159c2e7831e946b 0x18742cc86250c22 0x23a218fc2d10336) (w 0x1d4c0c28a3989c2 0x215438c87370fee 0x66c18d83130546 0x154c1998282830b))))) (q (q (q (q (w 0xc7c2d785231172 0x14c02d818514c6 0xc64241811900b2 0x122c09a8a290336) (w 0x19320c2c0f501f6 0x148e2da831f898a 0x292e39c85539016 0x144427088dd0fe1)) (q (w 0x11c2531c187098a 0x13842da85290bd6 0x298e53187310e5a 0x1d3438e84c51595) (w 0x61c51c4a6394c6 0x292c2c48a6294db 0x61450f811314c7 0x3fc18d84830c3a))) (q (q (w 0x4d451481a30336 0x61607a80fb0916 0x110c1b3811914c5 0x28a40cd81a3030a) (w 0x122c24180fb01ea 0x61609a80ff0636 0x8641aa834f0cb1 0x183c5098a1f00b2)) (q (w 0xb543018609033e 0x4d40c28561037a 0xc4c07d80f50c3a 0x299c50f41858636) (w 0xb540cf860f1427 0x3d430e8561037a 0x28a60c2831b01f6 0x67c30782b91425)))) (q (q (q (w 0x3ec07a861d05aa 0xb409c4a138636 0xe1426a84630886 0x3d430e83c10796) (w 0x128c51a4a638636 0x110c074814b077e 0x29960c28a64946b 0x287a51ac61d1469)) (q (w 0x66c07a861d005a 0xe161c289dc805b 0x1842217c5cf085d 0x202a327c6530c9e) (w 0x16d42b5465391ba 0x277618d87310e66 0x62c38a856d1595 0x62c38d456d93ba))) (q (q (w 0x10bc44f856d0e72 0x13144ee456d8636 0xeec1cf856d085e 0x3a451a8149070a) (w 0x1d4037802d0886 0x22e453282170422 0x284c0cd81a314c6 0xc4c18d81851452)) (q (w 0x120c07d80f50c3a 0x173c330402d8916 0x15b608a86fa830b 0x22262da88891279) (w 0x68c0de85690ff6 0x28d24eec219043e 0x4d403786fb0ac2 0x25f43fd4a1381ea))))))))) (q (q (q (q (q (q (q (q (w 0x1ff42b085790722 0x7340f381e90df6 0x1fbc07d8a1313ba 0x215445c831b0906) (w 0x200c3b988010626 0x4e24bec48b005a 0xae40898a830422 0x84607a81e70df6)) (q (w 0x27763f78391122d 0xe7c4ee842f0ff9 0x85c2c283850776 0x3a454187fb0292) (w 0x1bec15c84430ac2 0x4d403a806f0e26 0x120c07a861d00c2 0x84424588030636))) (q (q (w 0x20043b988b912fa 0x1bea108c0fb005a 0x4e410bc1190226 0x3d4016897d0422) (w 0x62c38e402d81f6 0x62438040fb8e06 0x247a07dc0fb030e 0x84631285670b5a)) (q (w 0x5400780190dfd 0x4344d343858e32 0x1264287442f820a 0x99c2f04495892a) (w 0xcfc495449984b6 0x24ae0f68954923f 0x2a9248cc34d1231 0x5f40ae827d04a6)))) (q (q (q (w 0x114088417d82fe 0x118a129c2e105be 0x144213ec5f70c16 0x26ba305c51307a6) (w 0x644333497d8322 0x1e0c880068ccf 0x942335c1910cd5 0x64433b42518322)) (q (w 0x19b60c8866c8cef 0x1ada339c1910ce5 0x64435c46b78322 0x1ace0c886b28d73) (w 0x1aba338c1910ce1 0x64411446af8322 0x25460c889508453 0x1e32345c1910d15))) (q (q (w 0x644553478d8322 0x27760c88aa0935f 0x1a2a0c8c191155d 0x120c3fc4a138822) (w 0x3ac4364a1f8916 0x1aac0f04a2981c2 0x153a531c673146b 0x287c4814a65872a)) (q (w 0x14fc17949038c62 0x2a2603a821894cf 0xee2549c1cd0431 0x19cc3514aa193ba) (w 0x1aa40ef4aa58362 0x107c2f041df8d66 0x3c00a86fa954f 0xee2557c8010032))))) (q (q (q (q (w 0xe2c1d54ab98cee 0x6a41654ac18822 0x18e42dd868a9587 0x2b16324864d0c76) (w 0x532455c19d1155 0xbc2064c0c9094e 0x53630786010246 0xb1c16480251549)) (q (w 0x26c403e80aa894f 0xe2c2374aa580e2 0xe4c4ee86d6958f 0x19ac4274ac98722) (w 0x2b2e05b89a6909f 0x2b4626f84db0db5 0xbb445481e5112d 0x132c06c88d0912f))) (q (q (w 0x2b661a1866095a7 0x2ae256fc6271411 0x35c0688ae186da 0xe2c219890b089e) (w 0x18b45404ae38726 0x24fe0e6893e9503 0xe7a572c4d911d5 0x3b439b4ae780a2)) (q (w 0x159a574c0cd1216 0xbf41034aeb873e 0x3d457487ea95db 0x2bbe519875295d3) (w 0x140a578c1d705bd 0xf2c1e38a09067e 0x2bc61548af09413 0x1f0c415c2fb1055)))) (q (q (q (w 0x45408f86c695e7 0x121c30f8a0895eb 0x189c2474a09891a 0x14142d685b10cb2) (w 0x1fdc57787c295ef 0x189c31484d909e6 0x16b42d886590cba 0xd3c3f58af71002)) (q (w 0x167429b4aef86aa 0x2bde30c85af0b56 0x1f0c4b181d7040d 0x16b42d886590c52) (w 0x48c4f94af98aee 0x2bdc0d18af895f7 0x15041a7828515de 0x2bbe1aa879b1012))) (q (q (w 0x196257bc5b90d15 0xd545778af98c3e 0x2bbe1a785ad0b62 0xb5257cc66315f1) (w 0x68c0d487b115d2 0x1f0c0eb828515da 0x180c31386290fee 0x1e6c2b886590be6)) (q (w 0x16b41a78af9102a 0x2912574caef0b62 0x199455785b50ae2 0x2ba41e583c1078e) (w 0x15c6142879b15de 0x2ba617e81d70419 0x290e1778a4305e1 0x2572576c12305d9)))))) (q (q (q (q (q (w 0xa8c1c282850b6a 0x15c41e083cb078e 0xd3c57c88150ae6 0x208a4aec5b10b5a) (w 0x3d41c14aef8216 0x6f416a853d006a 0x2bf62d785ab0782 0x129c21285b90bc5)) (q (w 0x4343a984f3155e 0xbec411810b020a 0x1f0c57e87b10552 0x189c31484d90fee) (w 0x196432e85f30c06 0x1f5c1e583c70782 0x2be440a880903fa 0x4e257ec5b10b5a))) (q (q (w 0xd5457e4aff81de 0xf1c1518385050a 0x15cc2b883c10796 0x16b41a78af9102a) (w 0xeaa1c2c95d0b62 0x189432c45718722 0x14dc54e853492bb 0x16bc2d58231153b)) (q (w 0x2c062c4881495fb 0x22c2581c4830fd5 0x3343ed4b058712 0x4e2584c139160f) (w 0x2bd44344b0b81d6 0x33416448698d8e 0x2212586c13915eb 0x4142384b0f85f6)))) (q (q (q (w 0x38c07886c69623 0x2c5602f82c09627 0x257258bc3711011 0x16b41a785b106aa) (w 0x19821c2c385101e 0xad41774b1989fe 0x2c7608e81389637 0x16b42d8862709dd)) (q (w 0x2c7e28385e289df 0xf1c08d81230a05 0xe4426b4b218796 0xe64086895289af) (w 0x2c9634f86b29647 0xe82593c6b90df1 0x1724345405d80ba 0x15ae0d4856a9653))) (q (q (w 0x28241ab4b2b8b6a 0x1dc2504c663070a 0x15c1d04b2d897a 0x16c431488c2965f) (w 0x12c428748c38b5a 0x2cce25e8adc9663 0x39a59ac2ab058d 0x39e22182bd024a)) (q (w 0x49635981d50cd9 0x124c3224b3785c6 0x18ec3234b398c72 0xe7a59ec68b1677) (w 0x19944614b3f80b6 0x212c30d853c9187 0x4fc1814b419012 0x2d0e1558302827f))))) (q (q (q (q (w 0x1a9a5a0c36b1681 0xf4c2ee4b458d5e 0x7825a3c5b70c8a 0x18a44e74b45968a) (w 0x203a4e7c5ad0b62 0x12625a4c3b10722 0x2b8c2394b4b8846 0x1f5c2d0881b09ca)) (q (w 0x206a5a6c4cb0866 0x2d343f54b4f89b2 0x21743a9810b0912 0xc6c39b88c30f86) (w 0x2d3640083850cca 0xc8c19f882d0ea5 0x2d46504881505f6 0x230c33287c306ae))) (q (q (w 0x20041c28b4d0f62 0x1fdc33284ee9187 0x2c02277c8011186 0xdc43b348019412) (w 0x230e0eb84d68ecf 0x4e4027802f10d1 0x202406681a30a7a 0xbfc4d282c9058e)) (q (w 0x205417685af0b56 0x1cc5854b019412 0x1e6c0958869169b 0xa9c2fd83211602) (w 0x2c8444388470f62 0x18a44e783390a06 0xf2c1e3823b0462 0xf2e27784650a0a)))) (q (q (q (w 0x73416e8abb0421 0x16bc11d87810462 0x1076260841c939f 0x1ec418d88fd0e6d) (w 0x9ac2f04abb89de 0x126414482df1603 0x2aec26f850b0d16 0x274c3e187d70b42)) (q (w 0x17a432685b90b6e 0x1cdc26286490c72 0x28244b184ef0636 0x203a55dc7b10796) (w 0x1a2c31281cf0a9a 0x136426f85d70cc2 0x18e455d85110a2a 0x19242db85b90bca))) (q (q (w 0x1cdc262864d13a6 0x16b42d8833f0636 0x1ec43e187d70b42 0x203a2ebc3cb09de) (w 0x209c17081d7139e 0x13bc270810b151e 0x273c2eb8752939f 0x28241e587c312c6)) (q (w 0x273e31c8ae28baf 0x13bc282802d0331 0x1ec42eb879b1412 0x2aee086866c8baf) (w 0x13bc26284bd01bd 0x143c4e686489643 0x199c33b867f1642 0x16844ca8a8f021a))))))) (q (q (q (q (q (q (w 0x159a4e6c4ef0fae 0x203c3128b05960a 0x27340e681d70402 0x16b43ed82c7034e) (w 0x1f0c15482fb0b5e 0x282440a85d70796 0x17944d74b2189de 0x2654171846d0a9e)) (q (w 0x189440781d71646 0x2c8426c84df0cc2 0x16842d685b116a2 0xbec3cd82a90fae) (w 0x282440a84ef0bae 0x2d22590c3cb0f86 0x2b9c38c8211084a 0x73410c806100ea))) (q (q (w 0x8ec3c08231139a 0x11941c285af078e 0xb1c01281a31642 0xaa427782fb0592) (w 0x20542eb83cb0f86 0x77459147819412 0x1a7c56281b0939b 0x168434586b30982)) (q (w 0xf6a562c4ef0fae 0x191c32481b10d4a 0x1532352c7d7127a 0x2b14573c26304d6) (w 0x7f435285e50c76 0x189440784db09be 0x16b42d884d90cc2 0x1e0416482c7004a)))) (q (q (q (w 0x13bc17d8b2116a2 0x175c1e587c30552 0x2ac25a4ca09102a 0x9061228241163e) (w 0x18ec16f81db1589 0x9412086a51692 0x189440782c9058e 0x137c26d8b510cc2)) (q (w 0x2c840fe878109b2 0x1f0c2eb82fb0552 0x20542d685b10796 0x2c62120c4ef1412) (w 0x1a221e5c5ad0b62 0xe0a2ebc253000e 0xf0409c8483005e 0x68c0d488090a7a))) (q (q (w 0x16ac16482c7019a 0x17ec12087f70b5e 0x27cc17887b1054e 0x9043fb81230c5e) (w 0x61c3a946a58f36 0x2304313866109fe 0x120c18d87eb0e6e 0x1fdc27785ad0b62)) (q (w 0x236c39b47818482 0xc8c1e548db8ea6 0xc9c0b38b368797 0x34c1e58753064a) (w 0x2c0c15487d70b42 0x2bf21e5c2410fee 0xf2c2f9862b0b3a 0x1fdc3d88a090f36))))) (q (q (q (q (w 0x1e0427788e90482 0x6a40d288090646 0xaa43ed82c7034e 0x1a943e187810f62) (w 0x1e6c1918a09102a 0x258c57d87b08797 0x20543cd83cb05fe 0xc8c12087f71412)) (q (w 0x2ccc5a08aa28797 0x8ec11b802d0fd6 0x13bc28285af0b56 0x1cc5864ac58796) (w 0xbc40f582a710d2 0xc8c091862f05da 0x1ec41e582410fee 0x290446d4afb958a))) (q (q (w 0x1c6404f86c701b2 0x1cc03a806f0fd6 0xf1c11b81390906 0x1c6246dc0cd09de) (w 0x1cc10c4afd94ba 0x45c17186c7039a 0x236c1c280ff0242 0xaa43ed82c70346)) (q (w 0x1fdc1918afb0f86 0x2b143d883cb0482 0x21aa57dca09102a 0x17424187eb097a) (w 0x13bc28283c711b6 0x203c31781cd029a 0x1fdc09182ed03da 0xbec3e183230482)))) (q (q (q (w 0xf2c56287b115f6 0x1e0202eca09102a 0x18ac58243c78672 0x16b40e681d7101e) (w 0x9043fb84ef0b5e 0x21ae25e86488797 0x2b1627782df0bd2 0x159c1ce8b130271)) (q (w 0xf2c40780610c56 0x16b456281cd03ae 0x258c3e1805d0b5e 0x9043fb8a09078e) (w 0x9043fb84830fd6 0x20242de86b68797 0x744ad86730c8e 0xabc15881cf03aa))) (q (q (w 0xb9458986c7054e 0x48408b82e1104a 0x1f5c2d083cb01fe 0x1f0c02e82410fee) (w 0x1e6c50483c712c6 0x12fc459884a878f 0x3b409b87370432 0xe1411d8237019a)) (q (w 0x2c5c1d9423789de 0x1c6436384210ac2 0x184039807500de 0x62c38c423b89de) (w 0x1cdc04488c1130a 0x3c40768b13046e 0xf04118823b0272 0x141401687eb070a)))))) (q (q (q (q (q (w 0xd4432b408989de 0xf1c044862708f2 0x1fdc2d685b10f02 0xe2447040898482) (w 0x203c100862b0ace 0x223457882c7039a 0x13bc2d785ad0552 0x205417f82410fee)) (q (w 0xce435242319412 0xbfc02e82310f86 0x205404487b10f36 0xce417842319412) (w 0x2bf211dc2a7046f 0xf0619b87531482 0xf1e27780cd11b6 0x1fac40484bf1165))) (q (q (w 0x3ac079853d0e6e 0x7ac2fd8869006a 0x16bc2d582ed05e2 0xd619c862f09de) (w 0x7ac43480730271 0xd41e0862f05da 0x13bc1e382cd0346 0x1c6201ac62f0476)) (q (w 0x1a1c03a82531482 0x68c012866b0432 0xb1c0e68045016e 0xaa43ed888d05c2) (w 0x1f5c01a87c305f6 0x9043fb84ef070a 0x205404487b100ba 0x2bca01ac2311412)))) (q (q (q (w 0x1fdc01a80ff0246 0x2243d8805d0482 0x86201aca09102a 0x6a4442405d8346) (w 0x16b42d889d48113 0xd426c82410fee 0x8c41a88ade8463 0xd426c82410fee)) (q (w 0x8c606d866c806b 0xd2120c2fb118d 0xfe42f040359002 0xfec1f985e084a7) (w 0x11bc0238aca859b 0xe164eb84331036 0x19da1e0c3f708e5 0x16dc2f143c7821a))) (q (q (w 0x1ac42f843cb8eae 0x17c2277c5a9044e 0x169c2774561892e 0x168625a89f689df) (w 0x78a2d5c9570e4d 0x16b6105820f04b6 0xcaa2d7c0490415 0x88c0f145b18d82)) (q (w 0x16b44e381b3041a 0x19cc35386a30447 0x271c10646578cd6 0x19cc15946878416) (w 0x1a9618d872e8567 0x10cc358c37108a5 0x150e2a185f08d8f 0x1b6c34d86a90445))))) (q (q (q (q (w 0xb6c34347198d6a 0x1ab411147378be2 0x147e28f86d70d36 0x147c2f884970e31) (w 0x1cda05fc657017e 0x125e36b86a3092e 0x1c661b9838b1571 0x10cc1b9838b017d)) (q (w 0x21e41d2804707ae 0x2fe40d843308de 0x1c6433b8673092d 0xe441d2843306e6) (w 0x2fc1eb8047020a 0x275c40d843308de 0x125e18d85aa817f 0xce442f819f1249))) (q (q (w 0x125c3d4879f0e4a 0x2fc2294497806a 0x2fe363843308a2 0x1ebc18d891b0e69) (w 0x1aca05fc433017e 0xfe42ee45ab9516 0x7d42b146c787e2 0x112431881988e6f)) (q (w 0x2fe05f805f0ea7 0xcbc19a819d0479 0xcd601a82f105e6 0x35c25b84c91571) (w 0x132600f89ec896f 0x1e0600f8025041d 0x1e6e2d485a70be1 0xee23d8c5210421)))) (q (q (q (w 0xa1c35947c386da 0x1fae1c885ac8faf 0x195a121c243041d 0xb2232bc02706e2) (w 0x69c16747f7855a 0x1fae1d287ea9003 0x1124404c631091d 0x205614786b8901f)) (q (w 0x8ea425c505091d 0x8ee3e0879b0c52 0xf5c4eb84b50e31 0x11bc023845108a6) (w 0x652434c81b0866 0xe2c1c888798d7e 0xbfc3fb88689167 0x2fc40d80ff0476))) (q (q (w 0xa24359423b8866 0x12d436d4869851e 0xa343eb48c1898e 0x1f0455a8734851b) (w 0x1f5e01a877f0ffe 0x1fec3bb8ab50e61 0x195a46dc0350f7a 0x192a32bc391074a)) (q (w 0x9940b948e18c76 0xe2c460426584c6 0x36c336843308de 0x249606c87d713ae) (w 0x97c12e818f02e5 0x5940534173851a 0x2492053c265031e 0x10cc2378047016e)))))))) (q (q (q (q (q (q (q (w 0x29c10641659036 0x127431e86b302e6 0x69416280790be2 0x2b241b687eb0e32) (w 0x36421983a50746 0x19b434b867d109e 0x11c06d866b0d4e 0x59422789d7016e)) (q (w 0x10cc23787d705fe 0xbfc3b380d91036 0x12dc22740798476 0x13bc219838b0cae) (w 0x2dc4eb8385000e 0x206c219846f008e 0xee435681e2814f 0x125a0b2c38b0722))) (q (q (w 0x3fc11d80a701ae 0x1ea2053c0791036 0x29c02f87bb12ae 0x1e640d80ff00f2) (w 0xf5c38c81950ac1 0x212422884530352 0xe4421982a90f36 0x36c0d38848814f)) (q (w 0x5cc33980a682e7 0x18e43e1844e814f 0x1e6c56485f11182 0x1d9c1c584330552) (w 0x29c0b9866d0cee 0x29e17e8105021a 0x29a0cac3d90c99 0x168457140a793ae)))) (q (q (q (w 0x2fc1c284cb13a2 0x275c219846f014e 0x19120f1c0791036 0x1994534423b8bd2) (w 0x17c431d881484bf 0x230425a81970772 0x275c1c583b307a6 0x73c013844f0f02)) (q (w 0x82c16d879b03ae 0x2fc0f18025003e 0xbf440d846f014e 0x14b2132c43300f2) (w 0x2fc0f182650b6a 0x1e440d846f014e 0x14ac22740798866 0x78e3fb8718814f))) (q (q (w 0xaa431282370f81 0x9963cd880d054e 0x1da44ee81e308a5 0xe2c21984af0976) (w 0x3fc4eb8265014e 0x205c40d846f008e 0x29e03c843305fe 0x11341c2801f1355)) (q (w 0x1e425f80a7017e 0x113c295846e814f 0x1e605380790866 0x29e1b683930e31) (w 0x2fe0c1840d0cc1 0xee4239810913b9 0x34c219836d014e 0x99627384e503c7))))) (q (q (q (q (w 0x11cc146c0410b5d 0x13941dc89dd0212 0x82a1c2c43309ce 0xa342398045007a) (w 0x8de3048236851b 0x1276314811b123e 0x12be0cf819d05dd 0x19da11bc2370cc1)) (q (w 0xb2c1bb83db055a 0x6a422884530e1a 0x139c427847287b7 0xddc15683f7096f) (w 0x10cc22982cb07b6 0x3021bbc1a913ae 0xbfc3ec40c1820a 0x12ee082847287b7))) (q (q (w 0x1f5c38c84b70771 0x275c21982ad0cee 0x131c25e89910592 0xbfc2298a4f08a2) (w 0xa2410644b78866 0x746345806503a2 0x11cc277c03d0761 0x744295c3f707e6)) (q (w 0x6944eb82ab1396 0x12dc16482ff051a 0xbfc5278451098e 0x74617f88010866) (w 0xe1442787eb08e5 0x113432585a307b2 0xa3433586a70bd2 0x34c06d8433058a)))) (q (q (q (w 0x213c1e044b793ae 0xa3433683851182 0x275c06980db0866 0x12f43eb8385898e) (w 0x264416284b7089e 0xb160e8843305fe 0x29c564849b0be1 0x275c132884f08e6)) (q (w 0x10cc3cd80d301b6 0x18a419c865a896f 0x74416284b68a5b 0x1af413288f0896f) (w 0x10cc3cd89d70a56 0x113425b85a1032a 0x99603c81d1058a 0xe4c2b0c0651161))) (q (q (w 0x99603c84b704ca 0x139c25bc10f08e5 0x1c1dc868907ee 0x36c4eb843313ba) (w 0x1941d745af81a6 0x63c0b8463d8726 0x1a2c0a0828704ba 0x8340cb85f10c76)) (q (w 0x10402483990086 0x1a64348810908e6 0x13a43cd89d70772 0x275c46086bd0dc6) (w 0x124c25e84330f36 0x89409f4043898e 0x65c361868f0d66 0x177414486430be2)))))) (q (q (q (q (q (w 0xf4022820d0aa2 0xfcc1fd84e708e6 0x6942d7804307ee 0x113c24984c7070a) (w 0x34c162879b04ca 0xbfc4c8807903a2 0xe1445240438866 0x6a44ec828d06ee)) (q (w 0xbfc03c84330086 0xfdc1f983aa8087 0x1e6c22688c1027f 0x2adc1ed80d30cda) (w 0x5cc4eb84330552 0x6541dc414185fe 0x814166417193ae 0xec415482ff058e))) (q (q (w 0x16840b883f707e6 0xf6c4ee8141089e 0x2adc3cd807913ae 0x10c17f84330552) (w 0x257c1d282228087 0x47c37d414188e6 0x1a1c022847282e3 0x1a8c1c9818f80ca)) (q (w 0x746000852b0d7e 0x2ae2112c0551479 0x99627284e703a2 0x2dc35186ab0281) (w 0x9944bf81d10283 0x11ca143c4e5004e 0x275c219884f0cae 0x1afc0a082c5804e)))) (q (q (q (w 0x10cc013836d03a2 0x68c146414193ae 0x201c05c82b3150e 0x3344eb82270f36) (w 0x89e08289b883a3 0x75423980410d0d 0xace34e866b021a 0x8f2199c0350665)) (q (w 0xd4198423d806a 0xdde01a88828663 0xd021c2c0350e09 0xd418b4341806a) (w 0xf6e01a8880862f 0x249a2d7c0351171 0xd449c4657806a 0xd0e01a83428cfb))) (q (q (w 0x2452347c03512f5 0xd44544699806a 0x3e01a800e8d47 0x52356c0351361) (w 0xd400c4015806a 0x1b0e01a894e8033 0x291a382c0351299 0xd4451470d806a)) (q (w 0x1d9e01a8ab48e33 0x5f23b4c03510a9 0xd456c417d806a 0x1fae01a8aa48f87) (w 0x225a400c0351155 0xc0c35c4035806a 0xabc2f840bd817a 0x265426480dc902b))))) (q (q (q (q (w 0x220608d813890ab 0x123a441c2450365 0x14143a948978892 0x5c608a81709147) (w 0x18b455e8975066a 0x1ea43fe82b50c36 0x22a602f87bb0ff6 0x11344e885a10281)) (q (w 0x10cc03c80430a56 0x17c41d2851e9157 0xb1405b80b908e6 0x126c01380430866) (w 0x22ac02180790282 0x275c05b884e8283 0x1ebc0e887c0858b 0x50416283c083a3))) (q (q (w 0x9c0e880791156 0x1a1a0a0c4330086 0xdb4143451f807a 0x10cc01381d10282) (w 0x228c454807913ae 0x63a0a0c043019a 0x1a0c35a86a107ee 0x406e81d10cfe)) (q (w 0x24d20c7c9d7000a 0x275c162847307ee 0x19d41fb84b683a3 0x16b435386ab0d7a) (w 0x744001801f004a 0xd02001c18f13ae 0x203430d811b0c5a 0x1ebc40387c10ea2)))) (q (q (q (w 0x33445480030efe 0x10f414485e28007 0x190c1d381d18bba 0x88c05c84730be2) (w 0x33445489a71596 0x275c3eb86bf0dee 0x7c01285ac8447 0x1a7c35481970446)) (q (w 0xc27387d71182 0x132c24984c7031e 0x10cc4548141089e 0x33403c89d70086) (w 0xe4c23940039146 0x63e2198141821a 0x21a40e88883040d 0x10c16d86870752))) (q (q (w 0x90a111c2af05fa 0x73c35b864b048a 0x88c23983a50d0e 0x1a6c24d85f1055e) (w 0x199c33986d70772 0x1e40c786770cda 0x10c17e82b30de6 0x22720c7c43313ae)) (q (w 0xfdc23980ff11de 0x1e421980d1031e 0x9c2268003019a 0x24d424d8648831f) (w 0x63c217847307ee 0x275c02180790866 0x9c22680031146 0x63e1b6844d13a2))))))) (q (q (q (q (q (q (w 0x16ba111c28f0bc1 0x90e332835704ea 0x88c35b43418cba 0xe8c4cc81cf064a) (w 0x99437b8995044e 0x139c01389d712fe 0x42c23980790086 0x10cc00182fd031e)) (q (w 0x63e22689d1032a 0x124c4eb84c71269 0x63c22788a300f2 0x1a4405e42238866) (w 0x177432185f10dae 0x73c16d82dd051e 0x132c21787810992 0x113c24989d70086))) (q (q (w 0x11cc1f9818f07f6 0xbf403c822307ee 0x177a05ec4330006 0xc9432186b7051e) (w 0x2e605c82270be2 0x1e02111c63b1029 0xbf405c42db851e 0x88c35b82db01ba)) (q (w 0x1bdc42a8999039e 0x23044bf8681032e 0x2f427384cb098e 0x63c22789d70086) (w 0x1e4219800305fa 0x132c18d87348007 0x113c00187af0173 0xe0218433031e)))) (q (q (q (w 0xee433b83910ac1 0x137c4eb80d1032a 0x9c25e807909b6 0x37205ec43314ea) (w 0xee4342895f016e 0x2f40ca802713ae 0x10cc25e8a7513a2 0x136c26f80030086)) (q (w 0x5c44ab40bd80f2 0x1ea43dd82b5157a 0x10c02f82fd0ff6 0x168449a40dd817a) (w 0x11ca0b8c9d700f2 0x19ac1cc81d90a3e 0xedc0b8418f8d3a 0x63c371807909d2))) (q (q (w 0x10c4eb80d101ae 0xb1423941718866 0xa0c7c3f70a56 0x35c0c780bd02e2) (w 0x5c6219807901ba 0x290a0c7cab30305 0xad431483391296 0x19b40d9828c832b)) (q (w 0xf2c4f888690d3e 0x23844eb80430866 0x10c0b8828707b2 0x35c068807913ae) (w 0x10cc06e84cb089e 0x1994361834082e3 0x76650786a50367 0x14b41ab86091275))))) (q (q (q (q (w 0x1e7c33286290672 0x10c0b881d90f52 0x15040fe807909b2 0xcaa05ec0bd0006) (w 0x17b44e982df0b92 0xe440eb89370a9e 0x269c26582b30d82 0x2c8c02189d70992)) (q (w 0x2f400181d7132a 0x257a06ec43301ba 0x3740b8c4330216 0x2742001c003017a) (w 0x10c00187af0172 0x1ea448586a48007 0x2e60018adb0086 0x125c3b3800d1339))) (q (q (w 0x242c0ec879f0e4a 0x1e426c80430172 0xec205cc00315b6 0x37609c80bd80c2) (w 0x1c1404b83190549 0x6c332886710ba 0x3c4071872f0e3a 0x11cc07f80dd01da)) (q (w 0x275c49a83f707e6 0x2b6c2638079149e 0x7f42198451141e 0x1c620ecc0031216) (w 0x1ffc39a87510cca 0x2b6c03c84d903b2 0x766001890b141e 0xac4060816d044d)))) (q (q (q (w 0x5b64eb80a68183 0x3040b681b30ffd 0x283c0ec810b08e6 0x293c2298adb09b2) (w 0x2e417e890b00f2 0x1bf20b6c0030866 0x51c0a181d9801e 0x219c0bf84290116)) (q (w 0x11cc03480ff0e12 0xfbc1fb889d067e 0x275c21989350e82 0x1ebc3d4807909b2) (w 0x30413242878086 0x199428c8373050e 0x5b43d487af0e4a 0x293c48584ad098e))) (q (q (w 0x2e417e845108a6 0x275c021843315b6 0xe001807909b2 0xbb417882250305) (w 0x10e15a811b066e 0x60c0ce82790cad 0x1bc203cc33705da 0x229400140b992aa)) (q (w 0x1a943d440c18866 0x1134515800282db 0xf410640c18182 0x10cc06086b0844b) (w 0xc9449a40038006 0x132c45240c18d16 0x1d640d9879284cb 0xaa417d8ab6850f)))))) (q (q (q (q (w 0xa1e0018286851b 0x16ba159c6c306ad 0xcca159c2b3052e 0x16ba16dc357063a) (w 0xf6457b434183ca 0x192432682590c76 0x540ec43a38cae 0x16841d141d98032)) (q (w 0x11244258286874b 0xede26c863108ca 0xe92031c0630761 0x113c3ac89d709be) (w 0x10cc22880d90e46 0x2ac425343a58006 0x1d9c3c482a9051a 0x34c39183a50f26))) (q (q (w 0x11441db878701b2 0xc21982c10eb2 0x1dda1d2c9d70ee2 0xede0cf819b150a) (w 0xbac227836b0ec5 0x228c3fd81bd0c36 0x3341db81b30866 0xa2c0c641b389b2)) (q (w 0x119428288968797 0x217414282cc885f 0x19944eb8741126a 0x2b8c39244978f52) (w 0x125c27388350746 0x18dc24d852d0f3e 0x199445d864906da 0x275c26c875d0f52)))) (q (q (w 0x11cc07f80dc8747 0xf6449a83f707e6 0x113c324864d0936 0x113a06ec43313ae) (w 0x37427384e503c6 0x228c1d189d70866 0xe9406687710366 0x4c0ce80b881bb)) (q (w 0x2e600b819f001a 0x1aca06ec0dd105d 0x1ba20d9c6970796 0xd5a0f1c00f0032) (w 0x60a1d1c3330ed2 0x26608c8099061a 0xb1a186c07b0071 0x3a58bd2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544992735355641897),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(22,123159597981865),(26,7010587001310781128854),(33,999899734738272415),(46,792726454290939941),(47,15099961385),(49,468418346409402375),(60,999899733261787286),(67,108313439240333),(68,454894352381419561),(76,67103426701360601070977159),(78,927845989125062799),(83,262470492369558261266127536146),(92,1335350),(94,75323526479942),(95,75566940523911518000242838),(96,144295676237479092629783422816950273032236),(97,981886983952621719),(99,100067639189659),(100,116010960257179),(110,36573917221512753183383637),(115,959367336615452819),(116,959366236768223379),(124,959366236432547868),(125,711654512695975969),(146,17613609726801645310645872814238875652),(149,100616656642183),(152,963870386419851397),(159,57180980633668),(160,47834259185671),(162,8191210155471250104470),(166,118211661512887),(178,17614096576439003012277370320161398790),(182,123151745187868),(184,463918596079673375),(185,4464494902046164852741),(187,67405731727066671241920652),(190,549711874340248885204465402004),(194,9224480049371601682607),(199,8818579617206003556502),(200,9683563503006389360226722564636575695824484450308),(201,12282380438),(202,1153047960726446248),(203,218259904036963),(204,136354475966551),(215,3726494533608875917317),(216,10773348923201055662084),(217,980480549788283978516755890204),(218,8560104498502420471974),(227,810742502202318980),(228,73752887527039391577047172),(229,1026919682631049348),(232,110620697459888932457660457),(236,981897982156111924),(239,262460819745340580137078677510),(240,10847144907794660253702),(241,8043708269822064246824),(251,609136625549358428175966994566),(252,1035923583082487942),(253,1035927981531652230),(260,614092617205154558101236809894),(264,69823804902881143901438114),(266,9261364524271848161428),(267,1008893737839919200),(273,53881573171255),(274,31434137561511938664620039),(275,391847256200241171),(276,1806001728584532012),(280,119989023840511190087385094),(283,9076870063034956439702),(285,7248511027),(286,102266259734690),(288,544965795038674966),(289,1076484018751840418),(293,609136625549358436973200851078),(296,262468981064678267941168398340),(297,468418347013824560),(303,123709823778975),(306,55531042127901),(308,252231819058339855),(315,8781695141208258961583),(318,1022438075987951764),(323,549700087534697405527735590997),(326,4464503924088960884743),(345,140749636444322),(347,8744639486635178786949),(352,11274756136),(354,1992383480595245744132),(358,57180980633648),(365,140749300842653),(373,124806717800596),(374,104465886920854),(378,1107989974220185750),(388,66498963570875804693971084),(390,59243416400319521383055493),(391,1751951388109856789),(392,9076897086833086128283),(395,99517480583325),(399,7248551965),(404,12818235422),(406,436899197338517535),(408,105014904504479),(409,12819202210),(410,1107986125593870486),(416,824258248953880738),(417,105015642783906),(419,999899734335545494),(428,80273342496835),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(443,8560320698775009591429),(444,11953940565911115702276),(449,116561924366468),(450,1040435979809554582),(451,125358554259588),(461,12027736550504854511622),(463,117661570228358),(464,126457663250566),(465,1153023770732339362),(466,67623723638820),(475,99516742271076),(476,15053020595190753755202),(478,923326993851793540),(480,427889798859579414),(481,932334193106534532),(483,123615875086332472095555588),(484,986377388634980484),(486,119860593524899),(493,9003056068993060798660),(498,887303695062114436),(501,1941645),(506,468430992672694351),(525,15053020599039849799746),(526,53331481591825),(534,15034097808),(535,136345952116821),(542,1648378493358686254),(547,981902380739747986),(557,136900472651816),(575,14966907031),(586,53332421533776),(588,57179973738535),(590,140752589349023),(595,2028404385377269767271806780194822),(599,135252682399907),(601,436899193781739549),(605,391858252256043027),(612,3837174991453258162181),(617,123160135106716),(619,468430992404308006),(629,262472003637517751443241058334),(631,468418346409451527),(657,6778789917),(659,57181383442509),(662,140754267390135),(668,1062977070777794724),(671,1071984270166614182),(673,4501505510174121058354),(681,1117018059967307805),(682,131407277514886),(688,53331011903495),(690,140752992002223),(693,486445391383273513),(694,8264965586775809491040),(696,468430991934488644),(720,745557),(725,262474118076966323544475885574),(726,5963285945831437142463892603076614),(727,12148129954),(728,1765445692438200350),(736,15906668716),(737,15906472108),(741,1121500773102272671),(746,131407076245678),(747,14290539747243178506192709895837499396),(773,53332622811168),(798,468422194566078471),(807,9482725463602595774642),(809,136354743648348),(811,11678269597),(814,140753462083774),(815,113260906135695),(819,1751936540138848260),(820,8191210140077953040531),(821,1769950938648330244),(822,1787965337157812228),(823,1121526065091354820),(824,1751958533056086060),(825,1823994134176776196),(827,1842008532686258180),(828,3468379733113595944982),(830,1153022121733275805),(832,3252501),(835,5922721126019670882801484392628228),(837,262470492037476332793191841836),(838,3350807),(839,824258249155166358),(844,1153025970359517329),(846,3219749),(847,3252517),(848,3285285),(849,824256599887724694),(852,3252519),(854,102266460979345),(855,1769972931565568044),(857,1783483730447679532),(858,14352044320389790793794),(859,1819512527466643500),(860,1842030525603495980),(862,14499618272979467206722),(863,14942340130748496445506),(865,12819275938),(867,59380607868999),(869,3219781),(870,3252549),(871,3285317),(872,3318085),(874,3252551),(875,224307217989731),(876,99515802632276),(877,14610298737421724516418),(878,544992186539229222),(879,3187055),(880,544992186538844167),(882,80273342496875),(884,756685010740740136),(885,1026900988382969956),(886,954843394345042004),(887,963850593599782998),(888,819735405523927094),(890,1035908187637710950),(893,1008886589873487968),(894,810728206269186100),(895,657604719426961424),(902,1153010575720292497),(908,1153043561270468765),(911,137455665397950),(916,9003042556542897651821),(923,74357498236005667501957255),(925,9445759885970804342800),(930,711649014467035166),(937,123153423196245),(939,5704917069),(941,57181383041069),(943,4464566959640202780692),(947,123707340374173),(948,102266461036706),(950,126455112474729),(952,55531511930965),(954,1153058410180968631),(956,495453140528439383),(958,4949452701289053749914950640992326),(960,3837174995301750185989),(961,1026940575633997924),(966,2150098842999179771801090436153348),(973,7181320242),(977,73752887527039391577047177),(984,69823915583345586158747810),(986,1117012568181407864),(993,75566940595977357905723554),(996,887309742778802308),(998,1116993323036344440),(1000,8560329705973257527462),(1001,8560329705973257527465),(1002,4464503913093844607007),(1004,30790016999444),(1005,66524144902164),(1007,11990861078954968186946),(1013,6862968007225662095493),(1019,30789882511379),(1024,1040433780048076967),(1028,123159665344633),(1031,123159664599125),(1035,56631157776466),(1036,1035927977974374454),(1037,51682885672982),(1038,59379802611780),(1039,54432000286740),(1040,31435871654542306642804758),(1041,56631157776406),(1042,553976842785579030),(1043,51682885394454),(1044,1153056756819361936),(1045,544969643463712790),(1046,3210012722792375951391),(1047,50583374045204),(1048,10846928735012546469897),(1049,83021986971678),(1051,981885336094474395),(1052,495453140528439366),(1053,936835043887792261),(1054,87421510402190),(1055,117109263433768),(1056,9003074085041173471396),(1057,544996034964226096),(1058,100616455315606),(1059,100617260621974),(1060,544965795038658580),(1061,136353804877921),(1062,8412724170455587283040),(1063,19949268407121976427069444),(1064,753747),(1065,81919253839900),(1067,116561051746388),(1068,1153058410180968679),(1069,1116974629257904180),(1070,17181311135),(1071,104465887019158),(1072,855784545856962695),(1073,8560320698775009263749),(1074,86321730314376),(1077,8188076117),(1078,1116972980930379896),(1079,127554691555464),(1080,100617260679318),(1081,968374537145335958),(1082,14429905059),(1083,136354542321748),(1084,262474119626695511910847709250),(1085,125358553538644),(1086,1108016365116571827),(1087,1026913082138239016),(1088,100615985463432),(1089,10773389486384832880644),(1090,30790016999460),(1091,12282405023),(1092,6980149284),(1093,1121496924677243028),(1094,279253966913970214),(1095,9076897086833690296498),(1096,3984965149814021595204),(1097,75566866777478066511241399),(1098,31435797804513967284232230),(1100,436895898602479645),(1101,125356540272694),(1103,6510313504),(1104,138000387637410),(1105,66526963753045),(1106,55531511914578),(1107,16712007861),(1110,125355600748584),(1111,468418346275381265),(1112,53331011903496),(1113,262473515126851682402793218114),(1114,57181114777668),(1115,554002134774620228),(1117,6174711876),(1118,990912328638914717),(1119,436895898602283028),(1120,14610298739071461736514),(1121,3837386689776091324457),(1122,9224480053219691053215),(1123,252231819259592726),(1124,3210048751589394792470),(1125,56631627538470),(1126,1126030763625996447),(1127,753715),(1128,50581293408276),(1129,75566940623001156706558099),(1130,67707446749697457930748040),(1131,936828446616682629),(1132,8265069183311872639112),(1133,1026875697064755228),(1134,827484),(1135,382836758209249309),(1137,436899747228540957),(1138,8188108892),(1139,999469),(1140,6510329888),(1141,6510329948),(1142,6510329941),(1143,10067542025),(1145,53332488675359),(1146,113260906021007),(1147,136901277941812),(1148,436900847075696657),(1149,53332622417937),(1150,6510329885),(1151,1121527164670107874),(1152,55531041890345),(1153,16710811732),(1154,9003056068993060806820),(1155,131404995559591),(1156,1035926876180766772),(1157,47834460299284),(1158,47834460495901),(1159,1121500773102297238),(1160,495453140528291910),(1161,4058752127208035762198),(1163,57179302404104),(1164,999912928475078810),(1165,46734747344916),(1166,1121523316177813670),(1167,1153058960070942879),(1168,140749770711190),(1169,1153052908998426768),(1172,1116992775226073129),(1173,127005875388585),(1174,9003074083391569952837),(1175,468430992873758767),(1176,1107994922022486151),(1177,82473305383045),(1178,262472306053458110236139733022),(1179,4058752127206894788649),(1182,999525),(1183,9076870067985173766183),(1184,9076838540034976899143),(1185,9445858993754741334194),(1186,57181383196708),(1187,1107986125592780823),(1188,57179168186376),(1189,1153056756819443887),(1192,14647138180723541983236),(1193,3837386685926659637270),(1194,12282380454),(1195,12282405014),(1196,495453140528324646),(1197,1031423832416747653),(1198,1153058959534121150),(1199,56630687973398),(1200,83020040822866),(1202,9150400294014161690706),(1203,9076843046387410083975),(1204,954842291477291049),(1205,17181368496),(1206,1108016912255041711),(1207,57181383319629),(1208,8191210148874180280465),(1209,1040435979809628310),(1210,1098977826827509908),(1211,1126035161672564847),(1212,53332622876752),(1214,2150190453584585897409895756611588),(1215,122407650373614628820762655),(1216,1116992766971650089),(1217,77380329325381708877758626),(1218,792725353370058887),(1219,1026899886588960809),(1220,1121500773102297223),(1221,83019436843093),(1222,9261364533069014925476),(1223,138004749754530),(1224,46734747541533),(1225,12081029276),(1226,391843957598109715),(1227,486445940870610961),(1229,824251100920053800),(1230,824257697989820468),(1231,66527701630993),(1232,9445863491304303239330),(1233,86321730297989),(1234,55529095733289),(1236,486445941139406884),(1237,57181114761224),(1238,9076766473646993752159),(1239,20272877106370138091775182026859233286),(1241,122602056810576),(1242,1153058960070008927),(1243,1116994974048518160),(1245,136354743525417),(1246,53332421550148),(1247,5030587284512900145911517152313464),(1248,3837386691973973729321),(1249,2066283061725517496327),(1250,7181500496),(1252,57181383442500),(1253,107),(1254,468430991934283783),(1255,304565289593016104762462453789),(1256,876636),(1257,753723),(1258,1126030763626258622),(1259,67),(1261,252231818991230998),(1262,15089819494550180372486),(1263,468430992672219143),(1264,436899746758762513),(1265,9003002018100078477460),(1266,6509797393),(1267,59380608049220),(1268,468427692862652424),(1269,108312969494662),(1271,604183958513326189878258499717),(1272,6174416941),(1273,968378385771700374),(1274,8818336396986193051784),(1275,753755),(1276,981902380337037398),(1277,1108016365452378302),(1278,279255616248537110),(1279,9076798001593164415123),(1280,1004420928631373854),(1281,110620697459888932323196974),(1282,57181383295024),(1283,9224480044422792798398),(1285,1130537659036631188),(1286,6913015887),(1287,12148039708),(1288,9445687828371732676624),(1289,2150175605558518084890695901233196),(1290,7248511067),(1291,77682560807326758433603762),(1292,3800281511003225767943),(1293,436893149621911583),(1294,1107986125593895081),(1295,14295171158),(1296,74357129116409532003352614),(1297,436899747228942367),(1298,756692158707171368),(1299,55314960938444228576444456),(1300,1116979029250982008),(1302,6980149333),(1303,123706333118504),(1304,1044961020786016365),(1305,423386199433338911),(1306,14905428604010761609222),(1307,1049447026616762533),(1308,53332152680479),(1309,53332488200209),(1311,436900847075713041),(1312,53332622434321),(1314,59380608016432),(1316,1153058410180960485),(1317,1117018062383415393),(1318,1153043563149664431),(1319,52232909922324),(1320,75566940623003906559590578),(1321,1153043562142883990),(1322,549493036112338997),(1323,1153052361591742654),(1324,1031423831812767891),(1325,1153052361591603359),(1326,92918800089233),(1327,1076417492459208774),(1328,604184865318429938479590047876),(1329,252559716987521837668862312452),(1330,468430992672342023),(1331,74357719601440899416244374),(1333,118209647952019),(1334,53332152672285),(1335,9003056070092773687460),(1336,1941708),(1337,6308945987),(1339,8560329682331811217544),(1340,130299107868720),(1341,136905708437736),(1342,752158319288533062),(1343,12282282134),(1344,1040432131183288470),(1345,117110136520868),(1348,792726454291169425),(1350,1031424932129874068),(1351,3468379729814993813526),(1352,981901280825409620),(1353,792726454156722215),(1354,954849442665644116),(1355,1040435979809603750),(1356,47834460635158),(1357,1071984270166999238),(1358,604186074354943536044875022504),(1359,1040457421293019305),(1360,2150158272886700134584118252052486),(1361,6510256196),(1363,60480119644208),(1364,436900846270406673),(1365,73752924623204367514050724),(1366,73752924623204365970473093),(1367,1008926177124515936),(1368,414361955600842797),(1369,16040902799),(1371,3210102794784923336711),(1372,262470492037476332790507159556),(1373,119989097627488584571437060),(1374,125906229543045),(1375,75566940595959759276490774),(1376,468427693399597124),(1377,3726494533608876089364),(1379,51682885648463),(1380,247617931981227830882779701269),(1382,127005875388591),(1383,1098994319703179412),(1384,119687567288493311217205314),(1385,46733002711069),(1386,130306356584580),(1387,74357719556396108056346774),(1389,53332153114644),(1390,6778749013),(1392,2150158272886700103058918511525892),(1394,14966071388),(1395,468430992672546863),(1396,36573843430010865532084232),(1397,609138438938087858917432672390),(1398,118210252169382),(1399,463922444504588319),(1402,81917374799922),(1403,269902968419197943425664499758),(1404,137455665529022),(1407,117108525678728),(1408,468418345939894319),(1411,81921736892469),(1412,675614719016886325),(1413,86321730224261),(1415,66524144902180),(1416,423386199232012307),(1418,15100870713),(1421,1107989974220185766),(1422,118208171507848),(1426,1319612968828518444),(1427,1652879341253935148),(1428,2251609940426824538008949281472556),(1429,56631627259945),(1430,55531847475285),(1431,126457663250575),(1432,53332622925904),(1433,6778789973),(1434,32439351549988),(1436,7248535643),(1437,884795),(1438,267427088340627182875866153004),(1439,117661570228375),(1441,549473243359518746),(1442,262474118076930293647676858374),(1443,67077592121421),(1445,57177759080465),(1446,92919269867653),(1447,122601385664534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19221e5c59314dd 0xd340c24497874a 0x171432e41858c4a 0x12de33282b28937) (w 0x147e33287210565 0xf2a143c4d9050d 0x147a1e5c61b037a 0x37426582870636)) (q (w 0xe8a143c7531146 0x19941d1c315063a 0x1d7400187870a3f 0x12f43d484cb0e4a) (w 0x2aa143c28701ba 0x47c430452b8122 0x38407586fa8c97 0x1b9c4ee84528ceb))) (q (q (w 0x124c49a84e907ae 0x18a4257851e88a7 0x147c39344af8672 0x1c8a342c7610f12) (w 0x12bc348c7590ece 0x228234dc0030d0a 0x14b41ab8993053a 0x1a6c39086650672)) (q (w 0x1a4426c82870586 0x1a6e3a980030d0a 0xecc1d5804108a5 0x132c34d4453827e) (w 0x1134164469b81ba 0xc9c51a445388a6 0x20b44bf82e312be 0x146420784530216)))) (q (q (q (w 0x141425680030cca 0xaa4219828d05f6 0xa1c34d89d7098e 0x3763a984d901ba) (w 0xa1e40d80ff12ad 0x114e00187870f12 0x6a01ac3430069 0x14660078019002a)) (q (w 0x1eec3b084b70f3d 0xa744c580348d37 0x1ea4332833906ae 0xa1c229869b0eba) (w 0x16ba143c4530d36 0x42c39f84f314a6 0x1e1c40d866501fe 0x114e00187590f26))) (q (q (w 0x113c25b8371076d 0x112441780cd091e 0x1a6e318843308ca 0xc6c25b84cb0e41) (w 0x18c42328449091e 0x1a9e0a1817c8d4b 0xa1c22986a50d35 0x11ba34dc0dd1146)) (q (w 0x275c2198649139e 0x1ea428f87250996 0xa1c229869b0eba 0x1d82143c8a301ba) (w 0x114e0cf819d10e2 0x1bf234dc639093d 0x5f4039806f0286 0x1d9a0bec75d0272))))) (q (q (q (q (w 0x236c54f87330ef6 0xe4c33688c1114a 0x10cc1c483910716 0x1a14348846f13ae) (w 0x228c06e80030866 0xa1c06c80db01a6 0x294c32b46a58ea6 0x18e42f846ab89e6)) (q (w 0x113c45280a71592 0x19b4237838b1182 0x10cc35282a9051a 0x36c06989d701ba) (w 0xaf454040a7850e 0xce414e83568d4b 0x114c01a86b18cca 0xc34286911316))) (q (q (w 0x29c3a980dd1216 0xe05382870fb6 0x20040c286050421 0x540f14035847a) (w 0x89c13181e0814f 0x7b454b40dd932a 0x1bc08c813883c7 0xa1e08986a6844f)) (q (w 0x79e0f3806f0431 0xa1a229c37315c1 0xf41d74287802e 0xb1a342c39308e6) (w 0xd1c32b4691848a 0x1b0635486da8d4f 0xa1e9c3d30755 0xa5c32b40039396)))) (q (q (q (w 0x222c3c246e78cfa 0x158a382c19b0eba 0x26aa125c5950496 0x1a3a3a9c01f004e) (w 0x61c3aa468f8f9a 0x1d8e50e85ae8ec3 0x1d8a3ebc4d912ed 0x12f42284763856a)) (q (w 0x206e2ca8858902b 0x20d6089811910d9 0x12da42ac4f90f69 0x1194224848f0f0a) (w 0x218624688598006 0x1cba433c4bd1149 0xc6c2198b2d04ca 0xf8c2e1426590c2))) (q (q (w 0xbac29d853704aa 0xf8e0de85970c2e 0x61c3a686630e75 0x1fec20f85150316) (w 0xf8c39884cb091a 0x1cee56a853687c7 0x2186219891b0e5d 0xf8c066848d102a)) (q (w 0x2164132831b0866 0xf8e3368ad084cb 0x2bda1ccc39908e5 0x12343d948598b6e) (w 0x1bf2438c00310d3 0x21c43d4488b8226 0x9943d5843310ce 0x92c00481ca90cf)))))) (q (q (q (q (q (w 0x17cc10e821f048e 0x187c53d42478bee 0x225e309859710e3 0xc13287b310ce) (w 0x219e19f871e84cb 0x1264531489d8e82 0x22a62e986609147 0x227242ac50110a9)) (q (w 0x28c244ec4d909c2 0x2acc43e48ab86d6 0x60c559866090fb 0x21f643e81829173) (w 0x14fa125c1ed0495 0x7b454082ed0caa 0x236e49883648a7f 0x7ea470c5950a7d))) (q (q (w 0x12d434541fb84de 0xd140a2426f898e 0x24ac27885d4828b 0xd3c450865a868b) (w 0x264439c44b5853a 0x12d415d834491e3 0x92a1a2c8a10cb2 0x454179424b8c46)) (q (w 0x92c4b38246896b 0x91e2fb862303da 0x18d22e5c34b0b95 0x272248ac5970c26) (w 0x2b42492c51d06e2 0x226439849278d52 0x24c659281b09257 0x1dca49cc48d0f75)))) (q (q (q (w 0x4341cc493b891a 0x2536142820e8733 0x22ba4a7c057073d 0x6a429449638842) (w 0x75c17c888c92cf 0x25ee03488b092ef 0xbb21adc35b08a5 0x9ec2ea445384f6)) (q (w 0x266612681c69317 0x1ce24d3ca410e35 0x10cc22749b191be 0x26e620a850e889f) (w 0xb024e3c5811015 0x162c43f49cf85fe 0x276615d8a9690ff 0x21be4378769043d))) (q (q (w 0x157a4f6c57f0ff5 0x162c3c34a098b9e 0x28ae2c48002943b 0x2482518c5730005) (w 0x1a410649218236 0x28f62b98804946b 0x189411e88011411 0x290e3168a669413)) (q (w 0x29a523c24d0a6d 0x11c1624a5389f2 0x299e2e38b28808f 0xd2c08d818f1199) (w 0x29a60d282c6831f 0x8320a7c4a5029d 0xa045754a6f80ca 0xf9253ac09b012e))))) (q (q (q (q (w 0x3bc54a40338066 0x2a1615a8abc87cb 0x25ba48cc5011231 0x199448f496f8b02) (w 0x9461af8250923f 0x1f0a543c57b15d1 0x275c42747c38c52 0x1fae00687ea909f)) (q (w 0x2621b0c3611165 0x168c42c40998022 0x22ce2d28a6690b3 0x372533c27914e9) (w 0x16541234005800a 0x5961c9816481bb 0xd82123c56f0ef1 0xf1404c43618b4e))) (q (q (w 0x38607082868133 0x22206ec61301b9 0xd740b2428785f2 0x10640338ab882cb) (w 0x17f430482f686bb 0xeac1ae83ae8bfb 0x2c9c21e435d8b1a 0x29d60a3817e8ef3)) (q (w 0x22a2545c15702f5 0x1a3a454c501069a 0x1e1415a8a8512ea 0x16442e688fe8d1f) (w 0xd6c1ae4a958a42 0x1e4c2bd87fc953f 0x2ad62c58792954b 0x2af62ff860d05e1)))) (q (q (q (w 0x28f2426c84d0ff9 0x15fc3984a3d8afe 0x183415d8a088aff 0x28260f68343152e) (w 0x222a54bc5730f59 0x674179488b8232 0x1ab40574ac5833e 0x2b2e0f9823c9593)) (q (w 0x60a2d6c1a70b59 0xff405840938126 0x92c02d87d295ab 0x9c411e424b8b2a) (w 0x14840df886284e3 0x29de0db8a7695b3 0x254421c896f0db5 0xaac164496f88e2))) (q (q (w 0x109e2138a9095bf 0x434171804908e9 0x5400c83629523 0x2b861c0837b079a) (w 0x642571c6c906f1 0x1dd20c8c1a9034a 0x2afa470c59511c2 0xaa40c84ae98b9e)) (q (w 0xefc281419193ae 0x108c0314aeb8776 0x2bc621c847080c7 0x37a023c04708dd) (w 0x275c3338af38cfe 0x19b4084895095ef 0x2bdc01282c68213 0x2bf621d8b1095f7))))))) (q (q (q (q (q (q (w 0x2bdc162843b08e1 0x2c0e0e7888c858b 0x1bea352c1150d49 0x1ea2582c0e501e6) (w 0x4344e14b0d8912 0x2c461a183849387 0x24b2589c069041d 0x3540d7492d8b66)) (q (w 0x126e24d8912835f 0x251e26b894708e9 0x2c5e300860f05dd 0x11d258cc4210e2d) (w 0x11043084b1f8216 0x2c860cf81a1079a 0xd9a591c2f90581 0x130c28a4b27879a))) (q (q (w 0x107c2ee44c3882e 0x2cb619f873e9653 0x2bda59bc3910ef9 0xaa44e181d7132a) (w 0x2d060eb87db0992 0x21125a4cafd15ed 0x3d42314b518236 0x2d562e6879696a7)) (q (w 0x40e4a881030211 0x4265398afd078d 0x16721e3c43b08e5 0x2d5e29e85390a42) (w 0x83c1b585b30346 0xa4c03488af0bc6 0x80c2a781d096b3 0xf6433585e30de6)))) (q (q (q (w 0x22c41d5806700ca 0x137c2f5843b08ce 0x2d7633386c896b7 0x1bf20aac1550fb5) (w 0x9457b4b5f81e6 0x2bee57d87da96c3 0x2bda4b7c38b12dd 0x2a2437f47538ea6)) (q (w 0x34009819b033a 0x41455d4a89802e 0xeac01183789577 0x1b345684b638762) (w 0x2aec1e34b6596c6 0xdd41b78ad10cda 0xdbe1c889cd0756 0x19ec335843b0975))) (q (q (w 0xeac1d8802300d6 0x1ae4eb8391139a 0x2bea1e3c0cf0fb5 0x174c14144bb8552) (w 0x2bee21884708cf7 0x10ac1ef83dd0a69 0x21bc19789d887bb 0x22f622088bc87bf)) (q (w 0x152432e84d9163d 0xb742a849d98b8a 0x25bc23a42dd9226 0x7b43168b1a92df) (w 0x2c7e05b8af69637 0x201a202c4050ba9 0x107c4e2480792ce 0x27162fd819292cf))))) (q (q (q (q (w 0x191a5b3c4070305 0x73c0924b6990b2 0x18ec5b5c88d024b 0x230425c8af696db) (w 0x23064eb866d0db6 0x11ba5b7c58d154d 0xfce1fa83f30bd6 0xfd62da85830bbd)) (q (w 0x14b25b8c4f30e31 0x12343fc452d89da 0xe242e2820896e7 0x159c0ce8aca8413) (w 0x133c45e4acb8a42 0x15c62ba8570917b 0x2dd62dc85b5094d 0x2d62162cb490589))) (q (q (w 0x15d44a34b498846 0x4cc4ba49478722 0xad417782f30686 0x25d41a1898285e7) (w 0x7d40f985570db2 0xad44a34983856a 0x1dd44c187e709c2 0x172c3a382f30cc6)) (q (w 0x185c15a86230ed6 0xbce481848d0fc6 0x1bb22e5c48d0fc5 0x282408f813514ee) (w 0x165406e88e10d4a 0x37624382f30ed6 0x1772179c62314f5 0x1f94352c5c50b6a)))) (q (q (q (w 0xbcc2fb861311fe 0x163424687e3083e 0x250a06ec0dd0f1e 0x92411e88a1060e) (w 0xbce19c856506ae 0x37606e86330ed6 0x19242b2c63910b1 0x1592319c4c513a6)) (q (w 0x10244c545658c76 0xbb4304871f15f2 0x3744a1c3390326 0x260e15d86ac928f) (w 0x1d1c27080ff1045 0x1f9c09187e10236 0x12343f1894701ba 0x244c4da847481bb))) (q (q (w 0x262e293868a928f 0x26d60ce81a10ac5 0x282627d84f503b1 0x197453bc4d909ad) (w 0x29ee1c885510b8a 0x17741d588ab0eed 0x22ae0cd841f1666 0x2d8a1e9c3d707a5)) (q (w 0x2c8257cc5b50bb6 0x2b841bd8b218c7e 0x2a0a5bbc5b30a7a 0x175a5bcc19b033e) (w 0x175e15480d301b6 0x6c40ee86e105c5 0x1d94359869f0cda 0x103456b46e18efe)))))) (q (q (q (q (q (w 0x2b5e0c18627080e 0x1142118c0d30461 0x2df60698b7b886e 0xc8c27ec4fd15ad) (w 0x6c06c87da95af 0xf3427b817f028e 0x4c006801715ae 0x2b9c34541478646)) (q (w 0x1dfc3b285eb086a 0x10844d98182879b 0x3400b86ff013e 0x1cf204fc2330026) (w 0x10d434d423389fe 0x14440c686950d7a 0xb8a27bc77f0eca 0x19ac0ee839509de))) (q (q (w 0x227c0c6850b0d2a 0x8cc0bf813b09ee 0x1d9425e809f0146 0x34c1dd83230552) (w 0x15e43ed80d901b6 0x1bbc4198147079e 0x1cf40098017001a 0x4ee2438784813f)) (q (w 0x1bbc2428773013e 0x27e0068013002e 0x21b20a3c5790761 0x5c37784870fb6) (w 0x7742eb8013001a 0x27e3b2809f111a 0x1bbc04f82fb0275 0x27e0068013002e)))) (q (q (q (w 0x27c09dc4830dd9 0x4c00680170dde 0x274c06786e0813f 0x13143ed88851562) (w 0x51a0d7c2a9035e 0x4e437f80610842 0x1c841f2823394ba 0xe4446581db035e)) (q (w 0x2243ac84890ee6 0x1124009800d002e 0x3400b8232835f 0x2b9c5b642338026) (w 0x192425386b70bca 0x1dfc2628ab113a6 0x33c06a86730552 0x1dca277c7650fb6))) (q (q (w 0x6c27784f78912 0x15e4009800d002e 0x8ce1c8823289df 0x1dcc1198b410dd1) (w 0x2bd427781510912 0x5c2bc89cd035e 0x11241548013001a 0x8ce2458784835f)) (q (w 0xbec11941af835e 0x26ba0d7c1af09df 0x257c23a85e70876 0x1dfc3b289cd0722) (w 0x6bc07f84ef0552 0x1bfa34dc569013e 0xe441518061122e 0x75c3ac821b10de))))) (q (q (q (q (w 0x3400b857905c6 0x8e40ce819b0026 0x3fc277869b0466 0x8ce04f82a9035e) (w 0x1dc43bb861310e1 0x8e62468773097a 0x198c0eb833f14f5 0x3437482390ad2)) (q (w 0x8cc3b580170026 0x1dda11cc73d013e 0x187c3318771122a 0x13be2468773097a) (w 0x8e234dc9250dd5 0x8cc3b5809f09de 0x8cc3b58a310f0a 0x252437f409f813e))) (q (q (w 0x3400b806100ea 0x121c37742338026 0x4c006801702e2 0x122c3764171813e) (w 0x3400b81710473 0xe4448941718026 0xb8c19189d909df 0xaa43b7810b0faa)) (q (w 0x1bb424182fb0af2 0x1b860098017001a 0x4c00b800d0275 0x21c6270882290df) (w 0x1dbc08586650ee6 0x21b404f86e110de 0x4c00b800d02e2 0x143c0b5851490df)))) (q (q (q (w 0xcb40b0849e922f 0x106c1e6863909ba 0x2ac435c89170eae 0xaa43bf8765097a) (w 0xc9c19282fb0ae6 0x94431c8a5482c3 0xdcc1b6835b0a8e 0x108c0308233028e)) (q (w 0x6740cd8a890432 0x404446886f0efe 0x27c15482e1020e 0xbec2bc89770eb2) (w 0x5c006817110da 0x2dd44cf42338026 0x8cc14282a30dfe 0xb843ac8101020e))) (q (q (w 0x27c154876512ee 0x340b8886d05f6 0x1dca119c013002e 0x28c43778161090a) (w 0x8cc0b8886d10de 0x340098017013e 0x2144228409f8172 0xedc0b8c0cd02c3)) (q (w 0x12143b984bd1666 0x66c3ae8a830ed6 0x1dac51886ef033e 0x66c04f875d1506) (w 0x4c00b800d033e 0x121c417876e8467 0x2a0c3b58a0f0996 0x1e1430b82d5019a)))))))) (q (q (q (q (q (q (q (w 0x27c3ae819f0466 0x171c49b409f8336 0x15f404f838d0467 0xdc41d542518172) (w 0x1d6448a86eb0ade 0x198c245876b04a2 0x4c00680170c3e 0x94604f838d0822)) (q (w 0x86414285c71085 0x1ba2196c19d0336 0x51c030832d0466 0x5c128886d0af2) (w 0xe342088013001a 0x24ec0a3c0b9013e 0xcfc279849a8467 0x1b840d7873d01fe))) (q (q (w 0x28c43768a830dfa 0x2e433284850ede 0x51c3b9819b033e 0x8cc4368579071a) (w 0x4c04f8017001a 0x51e24286ee813f 0x67e0d0819b1209 0x25ba0d7c5370b86)) (q (w 0x1bd2119c77f0eca 0xdd44e44251813e 0x160423882330bd6 0x247454a839e8467) (w 0x944196c19d0026 0x4c0068017076f 0xf36119877708ca 0x6840cd822d035d)))) (q (q (q (w 0xecc49681d0835f 0x6bc2c986e900ce 0x1b6c35f89510dee 0x11d4287838b0982) (w 0x208c238877b0872 0x1dfc3b281a10336 0xc3768619083e 0x341e6886d0b12)) (q (w 0x8cc3bb8013002e 0x8ce599876a845b 0x5c19686eb0916 0x1dec2328013001a) (w 0x1f6c37e432d813e 0x131439087530636 0x21b42c480030a1e 0x8b40868105065a))) (q (q (w 0x107c009800d002e 0x4ec377422d8172 0x4c00b800d045a 0x239209dc41f12f2) (w 0x198435e86370982 0x10f419f86250de6 0x13841b7873d0ef6 0x136405c877f0eca)) (q (w 0x4ec1fd85c51672 0x16042f185dd04c2 0x1bba116c5b5083e 0x5c116832d8906) (w 0x5c3758013001a 0xcb2116c013001a 0xcb60098017001a 0x13640098b67073d))))) (q (q (q (q (w 0xdbe270873d08ca 0x17342d98ae10a79 0x2ddc2ee43cd8bba 0x60c2b3840d0b8a) (w 0x6840ce819b06de 0x1cf430c84d9083e 0xefc590436f89c2 0x17141e6441b878a)) (q (w 0xf3630c81a10336 0x19421d8b5b07c5 0xe241d8847300ce 0x3fc20d83cd0ace) (w 0x1dec2c986e906de 0x4c0068017013e 0x1dfc3b281a1033a 0x18640d78569083e))) (q (q (w 0x138439e833f045a 0x9420d7c32d0276 0x3400b81af0c4a 0x5c12841af8026) (w 0x8ca116c013001a 0x3400b86eb035e 0x12f43b542338026 0x20ac37e4251835e)) (q (w 0x61c0b487210636 0x4c0068017122e 0x16dc40e432d8a2a 0x1d94275436d86da) (w 0x16241b680030efe 0x1554419848086df 0xf362fa85f90cc2 0xdac2d9833f0a7a)))) (q (q (q (w 0xfdc09f85dd1156 0x107c0d0819b07f6 0x1bbc119813b09b2 0x6bc3b585890006) (w 0x4c00b800d10da 0xf3429c43e38e7a 0x16cc1b5833f0a7a 0xf8c1b78b39137a)) (q (w 0x1bbc313832d0e7a 0x5c43685890006 0x6840cd8013001a 0x4ec26c80b9083e) (w 0x94411981af0ed6 0x2e424383b68173 0x8cc009800d002e 0x4ee4e789a48173))) (q (q (w 0x19120d0c4b11429 0x2e449d41af8e52 0x94605c84f68467 0x21b41288a2b0ed5) (w 0x5c00680130466 0x4c00b800d028e 0x191a05cc0b90ee6 0x13fc24041478b66)) (q (w 0x9462db86448467 0x1bb2196c4c706d9 0x12142418aaf11da 0x2e41de83c90786) (w 0xc6c28c436d89b2 0xede2428aae86df 0x12f428a818706dd 0x1bc420f82fb0dfa)))))) (q (q (q (q (q (w 0x20cc4368aaf0dda 0x121c24284830246 0xd9c1b2836d0902 0xef41e483c308ca) (w 0x245a1e6c6270172 0x8442ce43e3897a 0xf6c30881bd0c82 0x1bf430d897505aa)) (q (w 0xb9415382a9039a 0x1bb437883e305c2 0x120c09188330266 0x11941b18369083e) (w 0x3fc24383cd077a 0xd9c1b2836d0902 0xf0c1db86270172 0xdb605c83bd0792))) (q (q (w 0x120c5578b330dd9 0xf0c1b686eb090a 0xdb605c83bd0792 0xede32e898f06ad) (w 0x130425884df0d15 0x178c28a851304c2 0x6b41d243cd8bba 0x3e423143a591ce)) (q (w 0x3e630e84ad098a 0x1bd43c183cb0dd1 0xf242ba85810b1a 0x2e41de83c306c6) (w 0xb0c132823887c7 0xf0c1b689f907c6 0x106e05c83c9077a 0x205c27088870e89)))) (q (q (q (w 0xf0c1b689f90866 0x126e05c83c9077a 0x126c24fc48d155d 0xf2424586ed0dea) (w 0x126e05c83c3077a 0x16cc2da866f0f05 0x127c25e8644898f 0x184431b849b098e)) (q (w 0xd8c1b48623056a 0x122c376861706ce 0x2e41e183bd0792 0x1914265836e8937) (w 0x122c3768363098e 0x2e41e483bd0786 0x16443758371116e 0xda431084c703ee))) (q (q (w 0x106c1f1836506c6 0x2e41e183bd0792 0xdbe24d848b0dda 0xf8e0868105153d) (w 0x205c26f84db12be 0xe4421983590dca 0x106c374849b0de2 0x122c376836f0dea)) (q (w 0xf0c1de836d13f2 0xf0c24f80b90792 0xdbe05c83c9077a 0xf241de83c3093d) (w 0x170c29e441b8172 0x17f4466449b838e 0x1bc42ea81f90696 0x1ba424d83e30456))))) (q (q (q (q (w 0xda430983db0b2e 0xdbc1b183590dca 0x13641c8854101fe 0x13843a284db09be) (w 0xdb44fc8433102e 0x2e41e483bd0786 0xd2e2ba869b0836 0x131c2c0837113cd)) (q (w 0xf0c1de834b0dea 0xdbe05c83c906c6 0x1e0c309859107b5 0xda41a586f506de) (w 0xf241de83c306c6 0x257c37a434b8172 0xda430983db0b22 0xdb44fc843306c6))) (q (q (w 0x2e41e483bd0786 0x1604516434b8696 0x8e41a586eb06df 0xe2c36081e08473) (w 0x15740f6859e83c3 0x1224557434b8ace 0x143a20dc4b107c7 0x2abc24dc41f09b6)) (q (w 0xc376841b0912 0xf0c1b689f90b12 0x21b405c83c9077a 0x2aec378441b8472) (w 0x2b041a5847506ea 0x1a2c37a85090716 0x98445983cd0d66 0x17742f18b3b0b8a)))) (q (q (q (w 0x17cc30c86eb0b6a 0x146447383e508c6 0x192425684c1098a 0xd643728369083e) (w 0x1bb41b3836506c6 0xdb44fc85890006 0x2e41e483bd0786 0xf8c20d823910da)) (q (w 0x27e42c480030dda 0xf241de83c306da 0xd2e11c886d0172 0xe444e785930de9) (w 0x1b340d18b63058e 0x2b4430c83db0a7a 0x16cc2da85b70f06 0xd6437283690c9a))) (q (q (w 0x162400186ed06c6 0x107c287834b0bd2 0xdb44fc823910da 0x2e41e483bd0786) (w 0x162400186ed07c6 0xdb44fc823910da 0x2e41e483bd0786 0x159412c831686d3)) (q (w 0x107c28784df0c9a 0x118c2448aaf09aa 0xda437e861d01ea 0x1bb41b3836306b2) (w 0x21b41a585890006 0xf0c1b689f90472 0xc5e05c83c9077a 0x2b1a1b4c61d16a5))))))) (q (q (q (q (q (q (w 0x9841e6868b0a12 0x14a42ee85e3035a 0x2abc375841f0982 0x1b9423184890c32) (w 0x179c2f2841b06b2 0x1bf41a586430c76 0x1bb418b84ad06d2 0x8e443685890006)) (q (w 0xef41e1836d13f2 0x2e41b183670792 0x6c26283e28697 0x1bb418b834b01de) (w 0x8e443685890006 0xf0c1de836d13f2 0x11ca11cc0b90792 0x1644aa43178bce))) (q (q (w 0x1bba1a5c2b512ae 0x2b721acc115023e 0x1b437743758996 0x1cc37743bd80e2) (w 0x249c57e43c980de 0x130428a43cd800a 0x75c46343e3882e 0x2cc20080aa87cb)) (q (w 0x127e14d86568837 0x195a263c1d705c5 0xaec11e44f78122 0x106c0074547866a) (w 0x3a2aac4d1099e 0x19322b7c4d1099e 0x93c01945978b72 0x1b6c46089f68067)))) (q (q (q (w 0xf461e883788bab 0x1352337c3810619 0x28226ac3bb078a 0x248c32c469b8502) (w 0x48408b86fc8d83 0x4bc09486fc8dc3 0x1b960348a868253 0x1eac375cb330f49)) (q (w 0x1442378c6130c2a 0x28fc38446f589b2 0x1e941ab84bd0d5a 0x1ecc33184e10916) (w 0x1d7432b833d062a 0x23da37fc8690f52 0x1c2426c842512f2 0x1bfc3a0870d0e32))) (q (q (w 0x198c3ae88690f52 0x49237fc7a70f66 0x121c37f42af855e 0x121c3d946ff8f66) (w 0x1d0419f83b68e1b 0x205c26c889d09c2 0x22943d58a490f5a 0x1d7424687a90de2)) (q (w 0x1c943d984cb0cc6 0x1e9c3d284330dfe 0x1bc63d9848b0e1a 0x1bfe2c6828f0bc5) (w 0x19f2386c6131491 0x18bc240467d893e 0x103434d4721825a 0x1e9c00187a4881b))))) (q (q (q (q (w 0xb8a34dc4850912 0x1ca62f78437024a 0x18ec14582911315 0x23942f185e50c72) (w 0xe341ad42918b6a 0x1cf64ef8a18871b 0x12023a2c60d0195 0xe6a174c60f05d2)) (q (w 0xe6e1d583b30082 0x1bc43d48a970d35 0x103c035475383de 0x279438482a30162) (w 0x3f424187a7152e 0x2400881fd02a2 0x1e7c0f787ad00aa 0x4e43a986f103d6))) (q (q (w 0xe323abc05900de 0x11542a78437086a 0x2a5c25e881f08a2 0x1ebc09c80cd10a6) (w 0x1640e6806f0076 0x1d4c37881ef0f5a 0x19ec46a40598eae 0x120c3d2408d811a)) (q (w 0x145427084bd0f4e 0x23438481891482 0x1c9420f8505067a 0xcec04b8a8a811b) (w 0x2343a0888b044e 0x1640378009052e 0x1c943ae86570e4a 0x89e0c48a38811b)))) (q (q (q (w 0x1ea419dc5890d35 0x1bc2046c6f1011a 0x2794384438d8b12 0x164037821f0546) (w 0x1744d4467b811a 0x1c242da84c50546 0x19ec2c987ab13ca 0xe34046805900de)) (q (w 0x1bc4318859880bb 0xccc325879e8cf7 0x19ec0dc841f00d6 0x1c24151821f0432) (w 0x1bc0fe875d13ca 0x1eb41c6808d00b2 0x3f202cc7a700ba 0x4409081390906))) (q (q (w 0x1a6c3d4405d8012 0x1bc41c6805d00b2 0x166046815100de 0xe8202ec4dd0d15) (w 0xcdc09581ed16ce 0xe044f1408d908a 0x104450d412b8c32 0x11dc23d86608823)) (q (w 0x198430482ee88ef 0x1cf45ba447b8c52 0x33c324864d0bca 0xbec15485730fb6) (w 0xfce1f883f28c97 0x19ee08f81150dd9 0x9c6182824904e1 0x1d4e21c843b06b9)))))) (q (q (q (q (q (w 0x1d5e1cf8403140d 0x7060e082550a6d 0x7cc13b827f05ed 0x3144b942778c5a) (w 0xc2c30840c5860a 0xad4290862d018a 0x70411e40c58c36 0x5c30d852103e6)) (q (w 0x186c0e0427f818a 0x7044b6823c8383 0x5c062827f0abe 0x5e15a85210c5a) (w 0x14dc1bf81c10b85 0x7d41b281c50a76 0x18b42af855d033a 0x31600b861b0a42))) (q (q (w 0xf6c29b81c50705 0x184422383bf0b86 0xad4290862d1142 0x7020cec0170c36) (w 0x6760ce827f8a42 0x174413b8b3f0fa1 0xad4290819d03e6 0xd8a062c0b9018a)) (q (w 0x8e20cec53b10c6 0x67630d819d038a 0x16c17b81c10685 0x14840ce81f50fa2) (w 0x31405c8017056a 0x70624180c58c5a 0x9de316839d0e6d 0xc161bf85c30a6d)))) (q (q (q (w 0x186c290836313d6 0x14ec0e2836c8617 0x18b44da827f0616 0x31413b80170c36) (w 0xc1429d430b8a42 0x186c13f8365038a 0xc2c2908277002e 0x67c5304017818a)) (q (w 0x70400b800d0336 0x236a00bc61b0a42 0x156415a8a85096a 0x5e31680170172) (w 0x16bc18c896d1595 0x2e415a862d0626 0x2b8429a4017802e 0x66e46f872c818b))) (q (q (w 0x29fa0cfc7e10f4e 0x1e7202dc1f500b6 0x1eca0e0c5890b1a 0x1eca13bc7ed1362) (w 0xc3d3427f8d36 0x312182c7a50f66 0x7d453f40c58c32 0xd8e1b888908617)) (q (w 0xd9607280f30785 0x106020803f1191 0x29421b6c0b90665 0x12c450943838c32) (w 0xf0e30585110a26 0x18dc2f28a5f0cc1 0x12d62c98ad8888f 0x1faa1acc12306b1))))) (q (q (q (q (w 0x18fc296422f845e 0x9fe246827e8a27 0x19ba296c62d1595 0x186c34745d181ee) (w 0x19be2bd89368c17 0x40a09dc1fd0275 0xbe40c8410394e6 0x17662ec8af88323)) (q (w 0x175a347ca7312dd 0xd7c39445d793ae 0x1a6e0fe8b4886bf 0x282394c58d16b1) (w 0x2b605980ad04e6 0xcbc1a187690369 0x6d605c81ed1636 0x17c2139c00f0471))) (q (q (w 0x1cea197c79b10f2 0x148430d83cb037a 0x1e2400b87868797 0x124c32440178b1e) (w 0x273c56947378c72 0x45c09086fa8e77 0x19742e785ae8ecb 0x9461eb82508eef)) (q (w 0xf461d883d1075d 0x25521ebc4f914e9 0x47c179894b03f2 0xc4c3b4821a85e7) (w 0x1d5c10841bd837a 0x13e615e81928437 0xc745884757822a 0x1dfe0d386768ef7)))) (q (q (q (w 0x282a01ec03d0081 0x17e456740418bea 0x10d421b835a8bf3 0x21ca21ac45508a2) (w 0x260c1794455856a 0x18d44a183571052 0x18a430989150e1a 0xbca3c1c6630672)) (q (w 0x18a431a83570426 0x64c4aa86630672 0xbce0f683de8427 0x26e21efc90708ed) (w 0x19342b2847789c6 0x62428a46358c92 0x1f5c2f04425884a 0x1314429479b8a1e))) (q (q (w 0x107c3e8c50f0efa 0x1bc23ebc3910f4a 0x291458647eb8c62 0x16d42c18465060a) (w 0x1ea240ec6f10c62 0x160c25e881f84fe 0x20743d384830f4a 0x1e942da858306c6)) (q (w 0x207640e87a70906 0x9fa375c4830dd5 0x1bac3d448458b06 0x160c2248305108a) (w 0x22c2375c6f10c62 0x14a434582050d8e 0x1e843d785e50c76 0x207414782890b06))))))))) (q (q (q (q (q (q (q (q (w 0x237426085b50342 0x1bac3d28b0d127a 0x17240e9854c8343 0x160e1c589e88a9b) (w 0x29fa363c1f50df9 0xa7410c46eb83da 0x1cc4ce46f183da 0x2672378c6eb0de2)) (q (w 0x1bc637586f1036e 0x8442e7847f0cc1 0x182430682bb047a 0x1d74378834303c6) (w 0x78e37581ed0c5a 0x1e1a23fc5cf0505 0x144a375c1e30342 0x2aac0ec45138cca))) (q (q (w 0x224a378c61915c2 0x213a40ec23d1142 0x11cc237806709ca 0x18f43a983af06ba) (w 0xf6c37e836b016a 0xe7c1dd83ef06ee 0x2a6c2af838903ea 0x1e1c31687a10f5e)) (q (w 0x5c18286190a42 0x1ecc3d381e305ae 0x100c23d43778fd6 0x1bac3d583770ab2) (w 0xddc02d839e86ef 0x267427c86fc80b7 0x16c2b381f506ef 0x1bac3d585210c5a)))) (q (q (q (w 0xebe0e186f0873f 0xf6e3ae863f1142 0x10c455f80ff0325 0xebc296881d0576) (w 0xf6c3ae86190f4e 0x16c2b381f3073e 0x1ecc00b83050c5a 0x14843f581e305ae)) (q (w 0x118a1d7c6eb0f56 0x19841d784410942 0xe7c079838107b6 0x1ecc00b83050c32) (w 0x7cc3f581e305ae 0x1484316805b0ace 0x1c921cfc6eb0f56 0x23a438481871076))) (q (q (w 0x13c43a087a91482 0x136428083fd0816 0x70c25681ae875f 0x181c31b88a108c6) (w 0x1d741c083af0cc2 0xe7c1b283770c32 0x16c2b381f303ea 0xc14290862d0eba)) (q (w 0x78c16b87b3002e 0x16e37587ab0fd6 0x18fc0ec85bf0189 0x7d42ab86fd11a6) (w 0x173430c85210c5a 0x14843ae881d14fe 0xb5c00b83050c32 0x173c37587ab03c6))))) (q (q (q (q (w 0x26743f587b300b6 0x110c36382f6818b 0x18b44ce80c50c1e 0x1bac3d58017060a) (w 0x1fac0f182d70f66 0x177420f881e818b 0xe0430c85350b66 0x6bc2ab8954835f)) (q (w 0xc142e285210c1e 0x1ecc37587ab002e 0x3143f581e305ae 0x16cc59441af80b6) (w 0x70c13f853d0f52 0x3141c081af103a 0x186402d85c50b9e 0x1eac2908017060a))) (q (q (w 0x1fac3d9875d0dd6 0x198200bc1e305ae 0x282202dc4810ab6 0x17ec0e1805b155a) (w 0x53453f8b110c12 0x1484316875d0326 0x78c3c381a10f56 0x1b1a062c0170246)) (q (w 0x4a40c98a7f057a 0x5e19c8017018a 0x1a34022843b021d 0x142c1dc84d7102e) (w 0x9842a840c5882e 0xf54322410f84b6 0x2712094c4c10a1e 0x2a5c41187d701fe)))) (q (q (q (w 0x5c3d684ad097a 0x1bf20d7c7eb0f66 0x6bc47541d990ca 0x10920f9c4e103c7) (w 0x96c553427f897a 0x2a5c51086350b92 0x18bc00b87ad0f42 0x1e9425e87eb0f66)) (q (w 0x13640f987a70906 0x18241ef42f78672 0x5340c98a7f0902 0xd9619c862f0246) (w 0x120c1bbc8ed0f49 0x7ce17b81f30f4e 0xbde24184bd0f49 0x91c46582671061))) (q (q (w 0x1aa43668b630342 0x1ebc2838ad10762 0xf4c00182d70f42 0x5c3d685791212) (w 0x1e9c0d787eb0f66 0x7e20d7c89f05ee 0xd1c2408055011a 0x60c317814d05da)) (q (w 0x23600b812d066e 0x91e0f9874115ca 0x208c1f984390189 0x1e843d7850f102e) (w 0x1eb42bc81f305ae 0x91c3d381af002e 0x2d92062c7eb0f66 0x18a422388e504a2)))))) (q (q (q (q (q (w 0x31426c850b0756 0x91c3d380031212 0x1d0419b87a10f5e 0x1fac3d9857903e6) (w 0x3160d780170f5a 0x6bc062850903c5 0x1e9c27f808c818b 0x207c0f98741018a)) (q (w 0x1fac3d98017152e 0x23633e8828802f 0x14d429e81bf0b39 0x7540328686818b) (w 0x1e7c3d0869f0cda 0x6be00b87eb1252 0x107c25e87370a1d 0x5a4412864883c7))) (q (q (w 0x1e843d784eb122e 0x143c28a80170f3e 0x1a5431d86ae83e7 0x14543d7818d10d6) (w 0x1142123c41f097a 0x1adc339843701a2 0xec4032824713a6 0x138c1b982930512)) (q (w 0x7cc09f82cd07ee 0xc3d087af03c6 0x24a420f84bd0a1e 0x4fe3f587b3002e) (w 0x4fc0f1c5b90dfd 0x1e9450e832d083e 0x1fac3c387b30f52 0x2d8c1c8843c827f)))) (q (q (q (w 0x2b4435f86cd0dee 0x1f420f9c4df09b6 0x12b42588b3d0716 0x177413081f30a1e) (w 0x11243d087af0bc6 0x107c0f187ab0c32 0x19c57e8b5c848f 0x160c26f8b63007a)) (q (w 0x266429e42f78716 0x24244d5852106d6 0x6bc5b1801d00ce 0x143c25886db0d9a) (w 0xbdc3d587af15fa 0x1fac3c38929083e 0x6be3d080170f3e 0x73c553826b05c9))) (q (q (w 0x11b411188590512 0x1b345b1846706c2 0xbdc0d784db15a2 0x1e843d782470b66) (w 0x1e1c494879f0892 0x1eac30c80170fd6 0x16dc32641af883e 0x120c3d381af0982)) (q (w 0x1e1c3d4813f0342 0x4fe3f587b3143a 0x68620a84df0a1d 0x1842c141af8f52) (w 0xe2c23a80ff0272 0x13144298589048f 0x1fac3d981af097a 0xf320d7c7a909be))))) (q (q (q (q (w 0x2aec33b843b12be 0xdce2c2837885ef 0xe7e1c9803d0761 0x24f45b143af85ee) (w 0xd448443cd862e 0xc5407f83cd0712 0x13843a0817d063a 0x162420f88e909b2)) (q (w 0x1c94256813f0eba 0x1b2425e84c510a6 0x1ebc3d084c10d6a 0x1fac3d987a90962) (w 0xafc4004035835e 0x158c32786fd0372 0x1641d185370aba 0x1eac2c986190a42))) (q (q (w 0x179c2188147127a 0x1e9409f875d08e2 0x189425e84c50e4a 0x1e7c57e8677003a) (w 0xee401a8509002e 0x1ebc3d484b10982 0x86a0a3c7a1035e 0x110c0a181e90e8a)) (q (w 0xc7432b83150ca2 0xe8c19f817d0dfa 0x12b409f875d00b2 0x131442987250f4a) (w 0x189423287a9097a 0x1e7c085874101fe 0x19dc00e8147002e 0xee41c489090726)))) (q (q (q (w 0x6bc3d084b10982 0x5c3cf8afd0f5e 0x51e3d480350a12 0xeac1d880230211) (w 0x1e7c2c4814708ea 0x12c426083b9002e 0x1e843d787eb0f66 0xd42868509035e)) (q (w 0x3945af40358f52 0x11b41d880610272 0x162420f83050a1e 0x3fc3f587b308ca) (w 0x4fc02c80350f52 0x222c33486fc8213 0x172412881f2828f 0x24244898571062e))) (q (q (w 0x1c940a384b50f5a 0x1ebc148818b0f56 0x4fc02c81af0f42 0x145400183050212) (w 0x1d0419f84d90b12 0xd4232850f09c2 0x1ea43f587b3083e 0x126412e82e6828f)) (q (w 0x17a431b85650f36 0x1eb431286490c9a 0x1d0419f814700d6 0x1624084850f09c2) (w 0x5c3cf87a1083e 0x6bc3d487eb0f66 0x5e09f81fd006a 0x1e9c24183770f51))))))) (q (q (q (q (q (q (w 0x12f444f4035802e 0x1e9c24187a50f52 0xcfc27e4109802e 0x1b840ec4147823a) (w 0x1c94151841b00f6 0x1d0421281870e12 0xd40848509028e 0x16400b87a70f52)) (q (w 0x96431a417d827e 0x1c9415188d50142 0x1d0421281870e12 0x1ea401a85090f42) (w 0x5f409f810900b2 0x4740b8813882fb 0x1e9c24187a502fa 0xd43d48509002e))) (q (q (w 0xe244ff417d8212 0x1cc1d886e10dfa 0xe3402c817d00c2 0x1e9c26c8627027e) (w 0xd4084850b002e 0xcec3d940178f52 0x2cba00bc0170fd6 0xff404c4035880e)) (q (w 0x2c405583e10856 0x5a02cc08b00da 0xc4c00b40998b5e 0x189431f865a8213) (w 0x195c24f852a827f 0xeac4a085e082fb 0x76615882ae835f 0x8e20f9c2b51505)))) (q (q (q (w 0x38c11c42518226 0xd040de42918392 0x21fc0da8a3c855f 0x45411c41b58ad2) (w 0x1cb4515872a8563 0x13c02682ec857f 0x1fcc51587e685cf 0x95612a8a46860b)) (q (w 0x1caa189c31b002d 0x82a19dc4bd098a 0x198c386420b834a 0xdde24587b68683) (w 0x92c470438d897a 0xf6e1ff842a879b 0x217a09fc4ed027d 0x2e43e48239057a))) (q (q (w 0x2a0423e824a87bf 0x16542fb85fb0fa6 0x1f4c23e83cc8497 0x14fc32a82ef0c1a) (w 0x16543ba81ed0c42 0xbce09a82f285df 0xbca125c24b05dd 0x7b41258a430b2a)) (q (w 0x198c40d424b8b2a 0x1ef456e837685df 0x92c3dd838d0682 0xf841ed424b891a) (w 0xd0459987bc85e7 0x8e21bbc3771272 0x2b342d7438d80e2 0x198c04643cd856a))))) (q (q (q (q (w 0x2ccc24580dc811b 0x19f449543db86ee 0x122c06e88290866 0x18841ed87f10cc6) (w 0xddc12580b90682 0x2e41e643db890e 0xddc1ed8017079b 0x1fec480879287b7)) (q (w 0x1f8a1e6c3cd002e 0xddc1e683e18916 0xf6c24683410496 0xdde520870e8497) (w 0x2ca21e6c4db15e1 0x1f941edc5b50b02 0xffe56e873087e7 0x16544538899002d))) (q (q (w 0x2e41d183ff0866 0x12f433182ef0c26 0x1714309861507e6 0x165417785f711fe) (w 0x4341c9847487e7 0x100e4738b3c87ff 0x12343f183f30fc1 0x1fc2203c48b090e)) (q (w 0x17141ed44179666 0x17dc30988ff0fe2 0xbbe2ca83f305de 0x1cba1edc48d0fdd) (w 0x198c05c848d0746 0x10cc45380171322 0x101c2ca82ef07b6 0xb7c02285d685df)))) (q (q (q (w 0xbba1edc2a905c2 0x132c0b642ef890e 0xbbc3c9890115ba 0x5b41a087fa82db) (w 0x12341f0416d891a 0x764172416d82da 0x295a0ecc9d705c2 0xae414842e58b9a)) (q (w 0xc6c19d42918df6 0x1fc42c888a687c3 0x122c24387e11666 0x24043f843f382da) (w 0x1f841f980170682 0x122c24382ef0f22 0x101e361869887e7 0x1cc43bb818b0de9))) (q (q (w 0x1c542d7831b067a 0x2ccc0b68663080e 0x25a44cb443182da 0x111e2da848b0e1e) (w 0x16342238663080d 0xf84218878f0fca 0x5b405c848b05de 0x2c8c4d2878e87c3)) (q (w 0x5b4599824b05de 0x10c61f080170916 0x1d3438c84d912f1 0x2b4c39886631446) (w 0x2c8c21887e5097a 0x2e420f83e1002e 0x122c0b682ef0496 0x6020b6c34107e6)))))) (q (q (q (q (q (w 0x2c9a125c091069a 0x54139400f801e 0x5400740198032 0x7642dc823a801f) (w 0x1ad4571401585c2 0x9ce34886468477 0x2d8a177c11b1345 0x19721a0c5b50b6e)) (q (w 0xf8626c84e1165a 0x21721f9c48b0f1d 0x1cfc4338663131e 0x1d6426c84e107c2) (w 0x205c331848d0f26 0xfcc0b687970866 0x16ec36d43e188b6 0x35455b866d094e))) (q (q (w 0x19342f38639019e 0xaa455886490fb6 0x2b92218c1a107e7 0xf842474447897e) (w 0x16ba22dc4490a0a 0x60c4f287070122 0xcfc39d8017023a 0x111c1f0879d0eb2)) (q (w 0x12fc44f444788b6 0x111c39f845b830e 0x192431b8184888f 0x107c03587970b5e) (w 0xfcc00b858913ca 0x1cfc47e84d909be 0x1e2c3c884c514da 0x1e743ac87990582)))) (q (q (q (w 0x111c3c7848307c2 0x111e550843487e7 0xcfc27f81270cd1 0x1e543528660824f) (w 0xdf44f1812b0bea 0x12b425e878f01ee 0x3e400b412b8c4e 0x1984140865681f3)) (q (w 0x4740c186270eb2 0x1c8c39f84ff067e 0x18dc435428187e6 0xa06241878f0502) (w 0x145448b81691055 0xdf620f81698a1e 0x120c3c784bf897a 0xa0418983e10f3a))) (q (q (w 0x782140c3f30e46 0x4a43cc878b15de 0x2a3c17085e7064e 0x2a4423883cd08ea) (w 0xb04270810b104e 0x1e74415831283c3 0x2c0226bc72307c2 0x3bc47744e393b6)) (q (w 0x1c8c07f846d0762 0xf843ce80030f1e 0x19242b2864c89cb 0x107c27284d709c6) (w 0x1e74160878b0b12 0x1e4426f83f307c2 0x5a26bc8eb0502 0x2bf41ff831b0976))))) (q (q (q (q (w 0x1e441f0879d0582 0x1c8c26b84bd0502 0xdcc1d6431b87e6 0x401e8393075e) (w 0x25c32b403d8d9a 0x743748a250306 0xee4070803d05ee 0x136426f850715a2)) (q (w 0x12c425e84c10636 0x1cfc19f84d7095a 0x1c8c140879103c2 0x1e64160878b07e6) (w 0xf61f0879d0eb2 0x138439f811b0d4d 0x136426287230eb2 0x4ac37440978f12))) (q (q (w 0x60c2c480a700ae 0x49c45e872109fa 0xf843ce8339025a 0x1e3c21f84c50e46) (w 0xd943c84057897a 0x25e3c484d9012e 0x29fc0c98a270271 0x1b6c081801d1336)) (q (w 0x3bc2418791048e 0x12c425e84c10f1e 0x1e643c581870e46 0x25c1f087890382) (w 0x1e5a053c09711d2 0xe140ab85fb166e 0x24418e817b066a 0xce431487590cae)))) (q (q (q (w 0x1c8c256841f0f12 0x46c25e878f098a 0x25c0e080a70e7e 0x118a04bc78907c2) (w 0x17ec3078077005e 0x29fc0c98139009e 0x12b408d809701de 0x1c8c25e878f0f12)) (q (w 0x25e053873f098a 0x1e4427f841f00ad 0x1e24053873f012e 0x15c572836480af) (w 0x140452940978f12 0x136428881870e7e 0x193443188ac814f 0xaf412686e90f1e))) (q (q (w 0x151c0fa855715a6 0x5c0c98a7f157a 0x10c08d83471172 0x1d6416081870e7e) (w 0x227c31483390cc2 0x38631b86488087 0x11c23840438086 0x192416485e701aa)) (q (w 0x46c00b8193054e 0x14445758187110e 0xb0402184d9014e 0x1e4402b87890a0a) (w 0x7040014043812e 0x25c1f0879d0f22 0x4a408186da808f 0x11c423a85e707e2)))))))) (q (q (q (q (q (q (w 0x7439f84e10a1e 0x3fc4cd811b079a 0x1982053c7990f16 0xec426c839116aa) (w 0x118c210856f0a1e 0x1ba44d1802f0e0e 0xaf4030804f0382 0x4e430485fb0c1e)) (q (w 0x3bc053819314fe 0x15c3c483390c52 0x10c39183e10f22 0x10e023878f012e) (w 0x24a023c501017d 0xf402140578a02 0x10e5158a2e807b 0x1e4a049c03d107d))) (q (q (w 0xf843ce803d0086 0x5a01ec0930f1e 0x17d410a4043880e 0x25e07680168127) (w 0x5a053c90f002d 0x17d44c640bf8572 0x4a6214842681db 0x5a095c26904d9)) (q (w 0xbd400b412d85aa 0x85618c801683c3 0x3f207ac0f5002d 0x38c00b40fd8586) (w 0x3c6078801681c7 0x5a134c617002d 0x186c00b426d8c3a 0x6ee0dd80168503)))) (q (q (q (w 0xc8215ac2b5002d 0xb4400b42b98586 0x7160e280168583 0x72a0e3c2c3038d) (w 0xb4c00b41cb8586 0x31e16180c685a3 0x5a169c957002d 0x256c00b42d592ca)) (q (w 0xbde34c801685eb 0x264a175c2eb002d 0x296400b43198586 0xc863d180168637) (w 0x5a1a3c9f3002d 0x262400b43659422 0xe16535801686e7 0x5a1d6c6d9002d))) (q (q (w 0x3a400b43af9506 0xf86546801681d3 0x5a016c02d002d 0x2a1400b43f1914e) (w 0x90e121801687e7 0x5a0cac195002d 0x12dc00b44078ec6 0xace1598016884f)) (q (w 0x5a214c2c31539 0x2de400b443f8c16 0xda61b48016896f 0x5a0e4c1c9002d) (w 0xb0c13b434b8696 0x6760ce801684ef 0x67a1e5c3cb002d 0x115400b419f8586))))) (q (q (q (q (w 0x6f60de80168587 0x5a020c041002d 0x7cc00b44558bf2 0xabe157801683e7) (w 0x5a0dac1b5002d 0x2ec57940178522 0x5b43f340bb861e 0xa4c10742918fda)) (q (w 0xc4c15f430f8b16 0x1dbc21344d78996 0x582272cb1509c7 0xd1415c44ed8996) (w 0xce431483570632 0x139433287670d62 0x109a1a2cb150ede 0x2c541a287b905f6))) (q (q (w 0x147c0cf43458ede 0xd143dc84e30552 0x135c3f044e58ede 0x9d44ae87f289af) (w 0x18dc16f835703ae 0xcf426586490bd2 0x1dbc1898099057e 0x1e441a287e10f72)) (q (w 0x1922278c66509ca 0x1b5c31d82230896 0x2240ea8677024a 0x1f6c06d80d314d2) (w 0x141e154888d12ee 0x1ee43e587f509e2 0x13943c883450fc2 0x1fcc121895c89e3)))) (q (q (q (w 0x17a431b82e303ae 0x1ee43b784d70c92 0x19942728791068a 0x17c2121c4f10646) (w 0x277432486d70896 0x4940ea81d70c76 0x34c534808905c6 0x90c15487db01b6)) (q (w 0x1f843dc87cb0fea 0x2262728791068a 0x180c2c5869b0641 0x1c4436081390be6) (w 0x179c48d82f7019a 0xafc26586490c6e 0x1f843b786310626 0x19942728791068a))) (q (q (w 0x22407f84f10646 0xec41c786728487 0x18ec2b285db0d6e 0x1ada190c6490c9a) (w 0x1a240888325064e 0x1d22003c0070ce6 0x19943b781070d56 0x34c3ed411181fe)) (q (w 0x135e3f087b90486 0x44426b8173000d 0xb64121819f14d2 0x13943c884f10112) (w 0x1f843e587f50f72 0xbdc4144089868a 0xafa088c6290672 0x19940888ad30ece)))))) (q (q (q (q (q (w 0x2241a287e10ede 0x73410485388223 0x16cc2f083b10bee 0x1a6c106836b0346) (w 0x2524187899f0846 0x1624318829300d2 0x24fc1d8420983fa 0x3ac1864243841a)) (q (w 0x4460fe811085b3 0x135e08884e30f21 0x135c56984af057d 0xd143f081110f22) (w 0x134400c40898112 0x12240444111899e 0x1fbc5b987ef068b 0x10c2267c505095f))) (q (q (w 0x275c26286490b52 0xf9c29e443185f6 0xdec30782c108c6 0x16e4592888287cf) (w 0xcec47c44d18b6a 0x17cc301812c89af 0xafe15f873889c7 0x10bc40187850ecd)) (q (w 0x64a217c43311e2 0x10bc15a83f30f9a 0x10bc1b7880a885f 0x21b2217ca2b0f8a) (w 0x29fa272c12309f2 0x54407e8139009e 0x195a008c0110892 0x1ce43c28a7f03e2)))) (q (q (q (w 0x4609184e50022 0xdc42d980c51015 0x15f425e83b30c9a 0xcd455e88110bf6) (w 0x108418e83431622 0x4e438d8061005e 0x2d3451489a30f3a 0x1ce207ec0090f0a)) (q (w 0x121440180fd08b6 0x1fe400881230c5e 0xb8a008c42f0f8a 0x30a07ec1d5020e) (w 0x30e1888481023a 0x163c0eac6310d35 0x12f404487ee83e3 0xd6416943358892))) (q (q (w 0x1fcc0c2874886e3 0x143c506818709b2 0x193420f85650a2a 0x131432486370bca) (w 0x964244872d0fde 0x1f2c3b780990626 0x1a417e830e8843 0x1fc45998902861f)) (q (w 0x10ac056442f922a 0x1ec18483c5077e 0x2c00480eb05de 0x1fbc331842e815b) (w 0x1fe430f87f916e6 0x1fbc25e890281d7 0x1fe2177c7f916e6 0x28ec38843099206))))) (q (q (q (q (w 0x2dcc3f7833d05ee 0x198c3b7809905de 0x5440cd42ef8ff2 0x3ac1778b230552) (w 0x1e0c20b419b8612 0x1fbc3b7819b0f72 0x66e18487f916e6 0x66c396876f05b5)) (q (w 0x75c2bb8a3485df 0x2c8c0b687f30f22 0x1fe407582ef050a 0xbdc24f871085ef) (w 0x66c396876f05de 0x232177c7f90cc6 0x66c396808d8c46 0x3ae3fc876f01d6))) (q (q (w 0x3ac3dc82ef0625 0xc0a075c19b0e5a 0xaa40cf419b8c76 0x66a177c0eb05f6) (w 0x2c3c0d38125027a 0x1e44446882b0202 0x8fc19187cb0fea 0xaa419f874906da)) (q (w 0x227a09ec0eb05f6 0x1cb20cdc187098a 0xcf404c831d027a 0x1fba09ec36d0ede) (w 0x1d4244871113ca 0x4f444681cd0432 0x93417d872d05de 0xcf404c831d069e)))) (q (q (q (w 0x3ac3b7832306da 0x1fc425a8832827b 0x1c443f985b514ba 0x27940cd864b0c9a) (w 0x1f841a287ef098a 0x1f6c39680cd01b2 0x1f2c3b780990cae 0x22320cdc0eb03fa)) (q (w 0x8fe17d826704d6 0x1de42b284950a85 0x1adc2db83f90d7e 0x2024075424d8b72) (w 0x18ec2da893085df 0xbde3248ab10c9a 0x2dc1e48a930481 0x6c205bc0eb016a))) (q (q (w 0xc26338863b127a 0xe3c18481ad16c5 0x1a0c35a86a10d9e 0x2dc25d80df0cfe) (w 0x112417b84b10982 0x5440d1802505de 0xbec15c87db058e 0x7f43e587f50552)) (q (w 0x2de07587ef083e 0x2dc15cc02d091d 0x96414b83570cca 0x18c40cd822b046a) (w 0x3ac2c4813d01d6 0x16f 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,88859811269310238687559699),(3,17614015394803177156301048845757890564),(7,981900731069595794),(8,9150125539248090554399),(10,262471095910000251708071133188),(11,604183656207881631449146458164),(12,14631420108),(13,702641815212294172),(22,123159597883444),(25,108312969576589),(26,15436669071),(30,1376296),(32,137999716352052),(33,140748361179188),(35,9224480036175314411670),(43,932349587141869713),(44,8264934065977940910215),(45,5071211537235903418585006428446870),(46,17614238573113873849913672600012554271),(47,15099961385),(49,57179302404103),(53,31435871731116694447652880),(60,999899733261787286),(67,108313439240333),(68,1013427578130604118),(70,1121496923804811421),(73,1130524467044843668),(75,10537312308),(76,11678269492),(78,927845989125062799),(79,1335399),(83,1121500773102043188),(86,67707963290056719189737605),(91,117659086274615),(92,163),(93,28110698524368806665691140),(94,75323526479942),(95,12013690932),(96,144295676237479092629783422816950273032236),(97,4990076945549982334363380362035355),(98,614092012668444265344075858053),(99,100067571884085),(100,116010960257179),(110,136903426236500),(112,2056284),(113,10000425012),(115,959367336615452819),(116,959351393092788276),(117,14362280022),(118,1130533264211607716),(120,10000310324),(122,14295408692),(124,64383048409769162318782516),(125,711654512695975969),(126,2066283061725517570055),(129,1787980734951317508),(132,1531956),(135,468430990793383983),(136,121510330744989),(146,2150098843603716459575852614696964),(147,118208171581587),(148,8302016734450324480084),(149,272365549059270748956002738214),(150,1098976176620339252),(152,963870386419851397),(157,66527231909929),(158,117660562669623),(159,1153048513301143742),(160,47834259185671),(162,999901932285042838),(163,14430101663),(166,118211661512887),(167,1004404982089474194),(170,4464530930843183751197),(176,6174711828),(178,262470492369517728868474404903),(180,36573585126067982062493727),(182,2040039),(184,9999974485),(185,4464494902046164852741),(187,67405731727066671241920652),(190,5977461238544041345160),(194,1126026915335233695),(199,1126026365579485343),(200,17614035657403322253988199937570127876),(201,12282380438),(202,1153047960726339636),(203,218259904036963),(204,136354475966551),(206,574473397570477062181033656372),(207,64685353471478738324987954),(208,53332488675407),(215,609136323133165816120043143216),(216,10773348923201055662084),(217,980480549788283978516755890204),(218,1026921328475447348),(221,92919806599220),(222,8560320667435773739060),(224,16644374633),(226,125905155432500),(227,774711505958502453),(228,73752887513523093794488372),(229,1026915284114505781),(232,110620697459888932457660457),(234,73752924150270871906623505),(236,262462028744987703457804894212),(239,262460819745340580137078677510),(240,1107989974219931700),(241,5369077801),(243,792729753027379335),(248,9003042498809140944913),(249,117110270623796),(251,609136625549358428175966994566),(252,1035923583082487942),(253,1035927981732978822),(260,9076829475103979151377),(261,31434137584032136026177544),(264,69823804902881143901438114),(265,1121530459916222626),(266,1417268),(267,1008893737839919200),(269,340323245367605081652301209209711591964806),(273,53881573171255),(274,31434137561511938664620039),(275,53332152672273),(276,1806001728584532012),(278,1884323),(279,95117487751301),(280,14647097636781151133702),(281,9076766473646993825942),(283,9076870063034956439702),(284,9798992004),(285,2150183033198864486649485104529412),(286,102266259734690),(287,544996581498593327),(288,544965795038674966),(289,40878588655868438485289966192516472840),(291,5460704673511896703055),(293,999895335215251601),(294,18445249486635113500041649902728921134),(296,87421308944516),(297,468418347013824560),(298,1099005867797004461),(303,123709823778975),(306,761165517469425716),(308,16712114228),(310,16443416628),(311,262471398990104467996261335084),(312,12819243170),(313,549469944421957677),(315,74961222938221778007662642),(318,1022438075987951764),(319,53332018454545),(320,16443547700),(323,55529028624425),(326,4464503924088960884743),(328,116556286443604),(343,8560320675132556460084),(344,100615448477828),(345,140748831080500),(346,12282388532),(347,8744639486635178786949),(348,1117015867252875316),(351,1117010369560412188),(352,12013838388),(353,968374536339898420),(354,232759024621416237632183123972),(358,57180980633648),(360,11074183220),(361,12282150964),(362,9150256162880818397236),(364,7231862353554427674757),(365,140749300842653),(366,33249297426088228964261943),(370,1153048513301045438),(371,104465886683271),(372,74357129229051205103542439),(373,124805576818740),(374,104465886920854),(377,131406673617037),(378,1031422181135917108),(379,2150163215881222629590884554153988),(386,1035945576267456614),(389,127005875159175),(390,59243416400319521383055493),(391,544965794233352209),(392,9076897086833086128283),(393,1286196),(395,67625804152854),(396,11745329205),(397,1031417233333706804),(399,7248551965),(400,17614380542549831402221255022528757764),(404,12818235422),(406,696397),(407,2474706541639984282934696663859250),(408,105014904504479),(409,12819202210),(410,963836846952595541),(413,116558702321757),(416,11953981109303415275590),(417,105015642783906),(418,123709420413014),(419,968378385771446324),(421,12282028084),(428,100615448461398),(429,32039855016569794759639046),(430,2150158270770784766324540019195910),(431,17613995154482023720002075248344350724),(432,3689794720588882346055),(433,486445941139406933),(434,9445687775043271245840),(435,950348591616016516),(436,990909030104334388),(439,827477),(440,100614173016116),(441,1121500773101920308),(442,6778691613),(443,7822068058931814105119),(444,11953940565911115702276),(446,4464548965582792728607),(449,75566940564456010818404530),(450,118207835955252),(451,125358554259588),(454,80274080735366),(460,463918595878346759),(461,98531291680774055686422596),(463,3837314624483391627271),(464,126457663250566),(465,140748831080605),(466,55529095733293),(470,81922609545268),(471,117109935079476),(475,1153059508215857314),(476,15053020595190753755202),(478,963850594338021462),(480,427889798859579414),(481,262472608247911428357827690528),(483,544965795038601235),(485,70126220964851420188672052),(486,53332421566486),(488,97926828761958441661038596),(489,57180846399558),(491,986392782670373014),(493,212951378718400715111855800341),(494,73753035317191155404906702),(495,887313592478646404),(496,1031424931324395572),(497,6510190624),(498,3800281511003427250198),(499,604183958513326212420327342132),(501,1941645),(504,16712007732),(505,125906363392052),(506,60479917916201),(511,51682885427207),(513,302090014493877492542045962286),(514,131407076188334),(515,1107986124989808692),(518,131402243891334),(520,53331615809567),(525,932341889620869256),(526,53331481591825),(528,117662039064628),(530,53332488216593),(531,123706400849972),(532,604186074354943536044338118709),(534,15034097808),(536,36573585103536239895969821),(538,3911124121526621863942),(542,1648378493358686254),(543,9150616485489852481588),(547,2150163226158272814053233936211974),(551,50583374045252),(553,1076464776828543126),(554,116009483796532),(571,53332488609823),(573,1071978769857044646),(575,8523251542751781896334),(587,50581293408292),(588,57179973738535),(589,53332488708183),(590,140752589349023),(595,2028404385377269767271806780194822),(599,14362083414),(601,436899193781739549),(603,14295523380),(605,299606879015556997112169381894),(607,4464548961734502031391),(609,53331481591837),(611,3800281511003225923606),(612,3837174991453258162181),(615,15101247574),(616,32947139555479640212807684),(617,123160135106716),(618,123160135065756),(619,7822122102127342100497),(625,135800693096500),(629,262472003637517751443241058334),(630,5704491028),(631,495453140528324630),(635,729670561345708175),(638,968387732090118294),(643,2454434031022289538198462557233193),(649,15101288631),(652,981897982155915292),(657,6778789917),(659,57181383442509),(675,9076622338665963864214),(678,468430992672415785),(681,1117018059967307805),(682,547233879157993619320214716549),(688,53331011903495),(690,554002682785316910),(693,486445391383273513),(694,8264965586775809491040),(695,995412629462950021),(696,56630687957060),(703,1026906485068472348),(715,753709),(720,745557),(725,262474118076966323544475885574),(726,48851238468251133071118254148711137285),(728,1765445692438200350),(736,15906668716),(737,15906472108),(741,136903425523796),(744,69218862224589580804358277),(746,8032096669911247673334984368766980),(747,1744497694461138658196322716393478),(748,11953981098307762044977),(766,1130507972356915350),(793,4021827100117920235549),(798,468422194566078471),(805,299612622741415280604927557661),(807,9482725463602595774642),(809,136354743648348),(811,11678269597),(814,140753462083774),(815,113260906135695),(819,1751936540138848260),(821,1769950938648330244),(822,1787965337157812228),(823,4464607518426269147177),(825,1823994134176776196),(826,1008892638194090080),(827,1842008532686258180),(828,3468379733113595944982),(829,954863736451006548),(832,3252501),(834,468422195505823751),(837,262470492037476332793191841836),(839,3911164658871674519556),(845,74962403858596472123891729),(846,3219749),(849,824256599887724694),(850,131398619668560),(852,3252519),(854,102266460979345),(855,1769972931565568044),(857,1783483730447679532),(859,1819512527466643500),(860,1842030525603495980),(862,14499618272979467206722),(863,14942340130748496445506),(864,9445859000898815328400),(869,3219781),(870,3252549),(872,3318085),(874,3252551),(875,224307217989731),(877,14610298737421724516418),(878,544992186539229222),(879,3187055),(882,4464575966839121977361),(883,1153022121263513757),(886,954843394345042004),(887,963850593599782998),(893,1008886589873487968),(898,824248351939559476),(908,1153043561270468765),(911,137455665397950),(916,614092012409910543210219118609),(923,778331),(926,31435871780643096209276935),(939,1499283),(941,57181383041069),(943,4464566959640202780692),(944,9150296695278269636637),(946,1008924524165496928),(947,123707340374173),(948,102266461036706),(950,126455112474729),(952,55531511930965),(956,33551602663459632861003820),(957,1040432130109448342),(958,4949452701289053749914950640992326),(959,123615100264526885496700934),(960,3837174995301750185989),(966,2150098842999179771801090436153348),(973,619044375590827612847171305520),(984,69823915583345586158747810),(986,1117012568181407864),(993,9224444015624163000482),(996,887309742778802308),(998,1116993323036344440),(1002,4464503913093844607007),(1004,30790016999444),(1005,66524144902164),(1007,11990861078954968186946),(1019,30789882511379),(1024,1040433780048076967),(1027,68912756696696125531791401),(1028,123159665344633),(1031,123159664599125),(1034,53332018872340),(1035,56631157776466),(1036,1035927977974374454),(1038,604184562976222496841069330594),(1040,31435871654542306642804758),(1041,56631157776406),(1043,51682885394454),(1045,544969643463712790),(1046,3210012722792375951391),(1047,50583374045204),(1049,83021986971678),(1050,1116980128896811128),(1051,981885336094474395),(1052,495453140528439366),(1054,87421510402190),(1056,9003074085041173471396),(1057,544996034964226096),(1059,100617260621974),(1060,544965795038658580),(1061,136353804877921),(1062,8486529217774857560160),(1064,753747),(1065,81919253839900),(1066,1117015316825890936),(1067,116561051746388),(1068,4021795574920528740398),(1069,1116974629257904180),(1070,17181311135),(1071,104465887019158),(1072,8264843959346146222100),(1073,8560320698775009263749),(1077,8188076117),(1078,1116972980930379896),(1080,463924093771833366),(1082,14429905059),(1083,136354542321748),(1085,125358553538644),(1086,74357424408477183532851350),(1088,100615985463432),(1090,30790016999460),(1092,6980149284),(1094,279253966913970214),(1095,9076897086833690296498),(1098,31435797804513967284232230),(1099,16711983273),(1101,125356540272694),(1103,6510313504),(1104,138000387637410),(1105,2109623162728739484342333489594372),(1108,1126035160665809055),(1111,468418346275381265),(1112,53331011903496),(1114,57181114777668),(1116,75566940559948561356415126),(1117,6174711876),(1118,120410818732189),(1119,436895898602283028),(1120,262471398731841019023376564228),(1121,3837386689776091324457),(1122,9224480053219691053215),(1127,753715),(1128,50581293408276),(1130,67707446749697457930748040),(1131,936828446616682629),(1132,8265069183311872639112),(1134,827484),(1137,436899747228540957),(1139,999469),(1140,6510329888),(1141,6510329948),(1142,6510329941),(1145,53332488675359),(1146,113260906021007),(1149,53332622417937),(1150,6510329885),(1157,47834460299284),(1158,47834460495901),(1160,495453140528291910),(1161,4058752127208035762198),(1163,436899746759041055),(1164,113811198828698),(1167,137455464095903),(1168,140749770711199),(1175,468430992873758767),(1177,82473305383045),(1178,262472306053458110236139733022),(1182,999525),(1186,57181383196708),(1187,633900867054107130328804540438),(1188,57179168186376),(1190,6530615807243505139720),(1191,117661570228367),(1193,3837386685926659637270),(1194,12282380454),(1196,495453140528324646),(1199,56630687973398),(1200,83020040822866),(1201,468427692124217361),(1203,7181500513),(1204,954842291477291049),(1205,17181368496),(1206,1108016912255041711),(1208,8191210148874180280465),(1211,463904850171043881),(1213,53331011903505),(1214,2150190453584585897409895756611588),(1215,122407650373614628820762655),(1216,1116992766971650089),(1218,792725353370058887),(1219,1026899886588960809),(1226,391843957598109715),(1227,486445940870610961),(1231,66527701630993),(1232,9445863491304303239330),(1233,86321730297989),(1234,55529095733289),(1235,9150233644883486949407),(1237,57181114761224),(1238,9076766473646993752159),(1243,1116994974048518160),(1245,136354743525417),(1247,5030587284512900145911517152313464),(1248,3837386691973973729321),(1249,3209985700644520271879),(1251,136354743648361),(1253,107),(1254,468430991934283783),(1256,876636),(1257,753723),(1258,1126030763626258622),(1259,67),(1262,15089819494550180372486),(1263,468430992672219143),(1264,436899746758762513),(1266,6509797393),(1270,1026943868463816800),(1271,604183958513326189878258499717),(1272,6174416941),(1274,8818336396986193051784),(1275,753755),(1277,1108016365452378302),(1278,279255616248537110),(1280,1004420928631373854),(1281,110620697459888932323196974),(1282,57181383295024),(1291,77682560807326758433603762),(1295,14295171158),(1296,74357129116409532003352614),(1300,1116979029250982008),(1301,8120885333),(1304,66527366406229),(1305,423386199433338911),(1307,1049447026616762533),(1309,53332488200209),(1312,53332622434321),(1317,1117018062383415393),(1318,1153043563149664431),(1319,52232909922324),(1325,1153052361591603359),(1329,252559716987521837668862312452),(1330,468430992672342023),(1331,74357461319992923332534415),(1332,252230719546695721),(1334,53332152672285),(1335,3837174995301750325255),(1336,1941708),(1338,8191340761509711290518),(1339,1004359898421190694),(1340,130299107868720),(1342,752158319288533062),(1343,12282282134),(1347,4464575966839121977352),(1351,3468379729814993813526),(1356,47834460635158),(1357,1071984270166999238),(1361,6510256196),(1362,8486511172590022500448),(1363,60480119644208),(1364,436900846270406673),(1368,414361955600842797),(1369,16040902799),(1370,1008898683628757088),(1372,262470492037476332790507159556),(1374,124807321936022),(1375,75566940595959759276490774),(1377,3726494533608876089364),(1378,135252212474006),(1380,7674683293264038183052),(1382,127005875388591),(1384,119687567288493311217205314),(1385,46733002711069),(1386,8228180198764080906376),(1389,53332153114644),(1390,6778749013),(1391,32439351549972),(1392,1031444175731146949),(1394,14966071388),(1396,619044377103847979339926355990),(1397,1008928926440464542),(1398,118210252169382),(1403,3099179116718851145732),(1405,116004785676310),(1406,51682885427219),(1407,117108525678728),(1409,2287648496959244066857),(1410,1008923424519667808),(1411,81921736892469),(1412,675614719016886325),(1413,86321730224261),(1415,66524144902180),(1416,1040432130780577942),(1417,3837174995301750308881),(1418,15100870713),(1419,116011228913830),(1420,1035907085978312785),(1422,118208171507848),(1423,3099179117818564100100),(1425,92362802389045),(1429,56631627259945),(1432,53332622925904),(1433,6778789973),(1434,32439351549988),(1436,7248535643),(1437,884795),(1441,549473243359518746),(1442,262474118076930293647676858374),(1443,67077592121421),(1445,57177759080465),(1447,122601385664534),(1448,12282282143),(1451,74962403890190398388502692),(1456,3099219652963989602310),(1457,97926828761958442332684358),(1458,144297005566904261862805316873531551170626),(1460,4501410920836977082414),(1461,144290690963096147462373815523823667265540),(1463,60479649480745),(1464,1153045210537910429),(1466,269890877906510595835587346438),(1469,50583239294995),(1470,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105436289170655 0x96431d85650452 0x195c435864d0a0e 0xcd4044819f0fde) (w 0x1f2c3b787f50892 0x1e4417e82a914d2 0x22c20cdc0eb016e 0x67e16683f7040a)) (q (w 0x162c144823f0bc1 0x146c2ce84288453 0xc7419785f10a82 0x192439684b10176) (w 0x18c43e585650c66 0x69c3f887e10c32 0x16cc3c880eb058e 0x81412942ef8b6e))) (q (q (w 0x14f41b589ab0756 0x2ec32185f10a36 0x67c474850f02aa 0x1f8430c85b305de) (w 0x68c2c587db0fe2 0x8a415482c7034e 0x3ac3c882fd083e 0x5561bc89aa8177)) (q (w 0x1adc10284c10da2 0x2ec59d85e30c9a 0xb1c0d3841f0452 0x1fd41ab86650fde) (w 0xaa4534858b027a 0x2ee075879105fa 0x1adc12686d10681 0x7c438886ad0602)))) (q (q (q (w 0x18643e5876f0fea 0xa142f185e10fc2 0x2c1c075419f8b16 0x29a4114819e849b) (w 0x1fbc20f82fd0552 0x66c3f080bb0912 0x3ac05b87910fe2 0x3ac05b87910276)) (q (w 0x10427186c08177 0x66c0d18b128337 0xd5c02182850e22 0x1e442c582fd027a) (w 0x1f8209ec76f01d6 0x4f43328421101e 0x33407580b70176 0x22fc21087e0833f))) (q (q (w 0x1fbc26286490bce 0xc4c09e872d0cca 0x1f84044880e827b 0x67c09e80f504a7) (w 0x2de05b80eb0176 0x2ee075842104a5 0x70c29e82570071 0x17b42a6878c827b)) (q (w 0xb3c16481a5034e 0x94e26288d0833f 0x3a12bc7ef0e5a 0x27ea007c4430882) (w 0xd0c32c42ef8bfe 0xe5c488846e8603 0x2102184c4df0b8e 0x9bc4fb432b8c32))))) (q (q (q (q (w 0x104c2ee426f8d16 0xd3e01d8434866b 0x11644680451055 0x29ba1b6c2310869) (w 0x208c3fc43978b1e 0xf1621d895e877f 0x8221e4c3251059 0x7f431887290be6)) (q (w 0x10563668b6287f3 0x1761e1841100b9 0x69c0cf897d14c9 0xb3c2f682ab055a) (w 0x6f20cfc57d0592 0x6f62c981091002 0x1ada156c4bd0f6d 0x120c05d42cf9676))) (q (q (w 0x886110803c882f 0xbf41ba82090ff5 0x1c40f087130f76 0xccc189872f026a) (w 0x2d5a0f0c00d042a 0xdac14081c5056e 0x3c41ba88bb0ff6 0x784189872f0996)) (q (w 0x189c2438803007a 0x198423c813883c3 0xa5c10c804104f6 0xccc0f081bb00e6) (w 0x3c400682150132 0x105c05d87e30c4e 0x1fea0f0c0bb090a 0x163c2c2803d0636)))) (q (q (q (w 0xbf4190820e84f7 0x4b401e85970346 0x1fec06b82810636 0xdc43dd88dd09da) (w 0x26439782590996 0x4e4030827b0626 0x1ffc3b9876513ae 0x1bec07180bf016a)) (q (w 0x2ec0f084850fc6 0x121c40141e1882e 0x78605d848503c2 0x1ada13dc1a31299) (w 0x34433989d30b2e 0x96426584ed01ae 0x275c18980990e5e 0x1f8c01d80130ffe))) (q (q (w 0x2ec24281e1082e 0xee189833a8027 0xe2408b84451359 0x107c45882390a1e) (w 0x97446782de81a3 0x1c406840d784b6 0x786313806100da 0x274c387832d04dd)) (q (w 0xa4c28783f70906 0x35c0f0841f1162 0x1844eb89d113e2 0x120c19d40d785fa) (w 0x2ec01e831301ae 0x5843f240d78026 0x91409287810356 0xcec324864d0c76)))))) (q (q (q (q (q (w 0x4b418982811396 0x2d407180bf0906 0x4b60d182fd13ae 0x1924326863b09a1) (w 0xc4c24189cb0676 0x4b411c4161803a 0x8340e78161025b 0xf403082fd041e)) (q (w 0x120409b845482c3 0x144458c84d90c56 0x14403681210a2a 0x120c036833b01f6) (w 0x68c1898a8702c2 0x18401e82fd041e 0x13fc0c288b882c3 0x10410a80990662))) (q (q (w 0x47400680f109c6 0x138c22a8232801b 0x1dc0288137023a 0x1b40964051801a) (w 0x68c0b0800d00a2 0x2ec06b820f041a 0xf417e80610026 0x1c9a006c03d0b16)) (q (w 0x146189870b13ca 0x189c068407780e2 0x18403b8483055a 0x8541a14077807a) (w 0x34643a8123068e 0xb0c028407780ee 0x1dc090806d009e 0x3600980bb001a)))) (q (q (q (w 0x23aa028c4d911d9 0x4c04b80f50676 0xcec0b8407789b2 0x35e009809701ea) (w 0x22c02c83530305 0x14540c3874706ca 0x27943878505083e 0xeb442980970676)) (q (w 0x35c1d6812101ea 0x1de00980bb00ee 0x34624180d10f6d 0x7420f89170029) (w 0x45c09087470dda 0x1fa409c80ff023a 0x344241803b05fa 0x61c44f4015807a))) (q (q (w 0x2d5a01dc7310e9a 0x22ec326836b0b66 0xc4c01d8281038a 0x8e459984bd0c62) (w 0x4e408e81170242 0x2ec0068077002a 0xc3c393400d8026 0x27d433040158e02)) (q (w 0x10423c809906aa 0x8540dd80730666 0x189c08b81210472 0xe8201dc0b90566) (w 0x198424085cf0ba6 0x3ec28840778c4e 0x62068c4d909fe 0x1dc254814b028e))))) (q (q (q (q (w 0x2142e083ed01a2 0x854084809906a2 0x1114282842d0172 0xc6c1c38239070a) (w 0x1bc03980750472 0xcec269803b0272 0xb405c82b30626 0xd540f3403b8a0a)) (q (w 0x38c11c809905a2 0x2e4159803b01e2 0x36009800d0176 0x1c6a01dc9e10e35) (w 0x2c7403880779476 0x48443640d1898a 0x3443b040d7822e 0x3c420f84c50a2a))) (q (q (w 0x1c6a068c4870e72 0x61c0c5875512e2 0x107c06880d70a2a 0x1e1410a83330132) (w 0x121c1898739098a 0x4c24187ed00a2 0x3600680bb090e 0x4e00684650571)) (q (w 0x1f9405dc33b11b9 0x23743a640d18fc6 0x27b42bf833b11c6 0x1d32068c0d10006) (w 0x38e3fd873114da 0x131419d848b0e71 0x215c332819a81f7 0x162c4b4820f0346)))) (q (q (q (w 0x45e58a803d1456 0x3451587850085 0x4843b580428243 0x45a090c48d0912) (w 0x85438787ed00d2 0x45e006848d007a 0x1a41ab81c104f5 0x1c6c04c833d0336)) (q (w 0xf408b8a2b0f0a 0x1224006848d162a 0x109a08bc6650242 0x123c08bc1170172) (w 0x1124090c00d08ca 0x1d2c51987ba825b 0xfb400c850111da 0x18fc29884d9010a))) (q (q (w 0x166c32e81c5146e 0x9d40cd86c1085a 0x112426981090d5a 0xfc430f816d0626) (w 0xd5c10a83330132 0x8b41998117001a 0x99410a812d02da 0x3409683f10ad2)) (q (w 0x4b625b876a810b 0x4de26f84e70e95 0x4b410a833306ad 0xc3c389414b810a) (w 0x68431941618f76 0x540b8c4c50c9a 0xc4c00689d702c2 0x4b404c8259022e))))))) (q (q (q (q (q (q (w 0x1ce447d871a82c3 0xc4c24581611006 0x66c0d1803d022e 0x136408487690d5a) (w 0x2640a582750cba 0x854042812d0666 0x1cac26b870e82c3 0x197426c81610fc6)) (q (w 0xccc0a586ad04ea 0xc4c042812d0132 0x21608b8109042a 0x11c20a5c58b0005) (w 0x1934428856509ce 0x27f442c41618c92 0x42c3ff81370182 0x1ec20cdc5b90e96))) (q (q (w 0x2a3c3fe8389039a 0x38c0cd882308ea 0x1d2c08587730b6a 0x2ba2071c7bb05fa) (w 0x179c26387fd0c4a 0x38c32385e90c6e 0xbf40b084b9099a 0x8544eb802d007a)) (q (w 0xc4c39783510212 0x343dd874b0216 0x200c3b9809904b2 0x38e08b80850cc6) (w 0x15cc55a81bd0ff9 0x38c3f180d10006 0x343b986631006 0x21408b82150626)))) (q (q (q (w 0x198c08b801281a3 0x179c5b44013810a 0x91c23883cd064a 0xbf4270810b0cf2) (w 0x162c0b887270e3a 0xc4c009803d13ae 0x26412c800d01a2 0x29b439c40e38172)) (q (w 0x3433180e30eaa 0x34606880850626 0x38e04c825902e1 0x38a0b0c12d0e56) (w 0x275c0068121096e 0x19340d0856481c7 0x1640fb419b8c92 0x15c438083890e66))) (q (q (w 0xda41b588af0756 0x6ae01e84e308aa 0x60c1b484a515c1 0x44c22180e900ae) (w 0x1cc40488059033a 0x6ac0d18889002a 0x6a00ac03d0b16 0x14cc0e280f90886)) (q (w 0x23141f385188037 0x6c02083af1152 0x18942e7870100b2 0x542cf859d07f2) (w 0xbf40cd84ad083e 0x275c12c803d0e4e 0x14bc0e4401584da 0x183413e82eb006e))))) (q (q (q (q (w 0x38c0cd84ad002a 0xd5408b831313ae 0x4c068808506a2 0x26412c826d001a) (w 0x270200ac121096e 0x194c29088110722 0xf4006851b0382 0x1ce426287c50026)) (q (w 0x285a00dc0150626 0x299c0bd81830192 0xe4445840378c4a 0x4e403080371022) (w 0x9b423282f5106a 0x26ec444880a8193 0xf40d182c10192 0x541898a4a8193))) (q (q (w 0x14dc0c2859c81c7 0x38c1f38a7110aa 0x6c0648041075e 0xd440848313001a) (w 0x12dc04c826d0026 0x5404280d10242 0x212009c0850cc6 0x133449a40158cc6)) (q (w 0x17ac324846f0972 0x19bc2a785c70bca 0x275c00dc1d70722 0x1cbc3ff815f001a) (w 0x2a943fe803d0626 0x1eec0688803005a 0x10608b8013002a 0x8244cf85b50ff5)))) (q (q (q (w 0xa9c1d740c98526 0x2ac07f803105c6 0xda071c0710272 0x1bec29080bf0226) (w 0x7340718059002e 0x32438980910506 0xbf402086250b9e 0x1194136802d007a)) (q (w 0x2141a883550212 0x343dd831301a2 0x5440187730132 0x5424781170026) (w 0x4e0068465022e 0x15a455282af1099 0x84a00ac7730006 0x54401801784d2))) (q (q (w 0x1dcc3f18099159a 0x5600982b5001a 0x5e00982b5002d 0x3400b87711015) (w 0x1c1418980150676 0x10fc00940178026 0x29c1b982b0806f 0xd0c00b83f3006e)) (q (w 0x5e00982150e0a 0x4c00b80dd0fd9 0x4b43148406802f 0x341f081b50006) (w 0x275c0b040378026 0xf40a58313001a 0x3400a8017006e 0x3fc4b68abe802b)))))) (q (q (q (q (q (w 0x192431b82d30c52 0x1b6a00bc2b510a2 0xc2420f8391082a 0x130425887331112) (w 0x275c4e58017098a 0x8541a184490626 0x1db400681f30346 0x12dc04c8acd005a)) (q (w 0x5e00982b5002a 0xfcc1a5856d05a5 0x7cc0d188890ff6 0x264566802d0eda) (w 0x4c15a8015096e 0x25841694017802e 0x1924009800d0bce 0xb6189801701f6))) (q (q (w 0x204201bc48b0029 0x2645668037005a 0x4c15a8015096e 0x5c01b8803002e) (w 0x19941598194802b 0xb604c8acd002f 0x4c00a82b50e0a 0x28ac096802c806f)) (q (w 0x4c15a8015006e 0x150400b4013801a 0x25a43724015813e 0xacc021803d0e1e) (w 0x28ac00a87b70cca 0x3404f801301ea 0x5e246885a802b 0x10cc00a848d05a9)))) (q (q (q (w 0x5400b8013001a 0x340cc80158026 0x227a00bc01301ea 0x10c387818b0676) (w 0x214c3f180170cc6 0x27c00980f5012e 0x2b6c4304017802a 0x3400b8097019a)) (q (w 0xf200ac013002a 0xf2c0e0401780de 0x16244088569138e 0x5400980f501e2) (w 0x1ce4066890a805b 0xb40018013012e 0x1994021402d801a 0x3d40168199025a))) (q (q (w 0x267a01bc00d0026 0x2c544b4820910f6 0x1c3c3128427007a 0xa440968199006e) (w 0xb400a87e7001a 0x1cca016c01301ea 0xb40b687e71216 0x33404b80f5002a)) (q (w 0x2434006c00d0026 0x138438c874e8027 0x12343fe88ed09b2 0x8b433180130e66) (w 0xedc38f401582da 0x1d441ad402d8cc6 0xb419f83290732 0x136c26f882f01a6))))) (q (q (q (q (w 0x205c22784d909c2 0x10cc006816d045a 0x131a01bc4bd002a 0x106154803d1646) (w 0x1d2c397810b0746 0xb419f848d001a 0x10e331816d045a 0x10cc02184d9102d)) (q (w 0x5601b8013002a 0x1eec39786e70119 0x1234331816d045a 0x4e01b8013002a) (w 0x8bc05984010141 0x56038822b0542 0x18c4009848701d5 0xb426c88c28027))) (q (q (w 0x1040858747067e 0x15dc006816d045a 0x1edc1488897007a 0x121c075801301ba) (w 0x4c2e5402d8c62 0xdc1d180ba806f 0x15ac01e816d045a 0xb43f2800d0b6a)) (q (w 0x198c00986310522 0x87401e40138916 0x88c00d86d6805b 0x6e2c782fb0792) (w 0xaa44e1843b0975 0x1594501403785f6 0x65c37c81ff0be2 0x64435986b9132a)))) (q (q (q (w 0x1060d481a70552 0xb142db849306c1 0x2cec11187db0c92 0xaa44e1863b0792) (w 0xe9c106404385f6 0x10411481cf0512 0x163c4eb83910086 0xdc17d82a914d2)) (q (w 0x2a3a020c1a9034e 0x9458f40438216 0x15d42c4881080df 0x13d427d8018810b) (w 0x189c08e8232811b 0x26630182e8812f 0x2dc204fc07105b1 0x2b142a340a18cca))) (q (q (w 0x2ee2d28778814f 0x5205fc6290601 0x16141b140098012 0x34603d8554802b) (w 0x64202dc62500b5 0x16dc2ec40dd834e 0x1e4eb800681c7 0xf2074c29d0079)) (q (w 0x6dc01e40eb853e 0x3d614b803c81e3 0xf207cc2a30079 0xa6401e40fb8b26) (w 0x1d603a803c8213 0xf2039c0730079 0x7a401e411783ca 0x4b60f7803c8243)))))))) (q (q (q (q (q (q (q (w 0xf20b0c1ed0079 0x6fc01e416d8372 0x62e0f5803c82f7 0xf20c8c2190079) (w 0x7f40fc403d843e 0x65e0fe81c6832b 0x16720ccc1fd0549 0xc9c1e1419b83fa)) (q (w 0x29a40b3832502de 0xbf415489770482 0x584176416783ae 0x67630c853c82df) (w 0x29fc0c9860900b5 0xd4061405b829a 0x5fc2fa86050c0e 0x13fc1eb88b90306))) (q (q (w 0x2552061c11d0c4e 0x171c19a41ab82c2 0x6de2098b62836b 0x12e059804b015d) (w 0xfb41278031032d 0xbec00640318a7a 0x65e1c88952815f 0x16b20dcc27d0339)) (q (w 0x1aa4081800100ce 0xb2401281b080cf 0x1a7435782ab166a 0x6c607881908207) (w 0x4be0c5812f05d9 0x29fa0ddc11904a1 0x218a0c5c11f0316 0x6f607d852102f6)))) (q (q (q (w 0x6fe11081fb0059 0xaec17681170479 0x1b6a08bc6a30686 0x5ec01641c1836a) (w 0x7161c0819c805b 0xf7a0e3c5871129 0x7263e482ed03ea 0x3fc02b849115c1)) (q (w 0x2654120874b06ba 0xe040e487bb064e 0xe9c38981a30a7a 0x1a420982070752) (w 0x148417f820d072e 0x16d43fd861901f6 0x1f3c2ef85e10b66 0xc8c00687ff0ee6))) (q (q (w 0x1f8c135826304ba 0x4c40185690006 0x7244ac87fc8393 0x72613582630ad2) (w 0x4c401857912b1 0x78613582630ffa 0x7960098a2b1005 0x14dc29a86570065)) (q (w 0x186407c80750166 0x108c3fd87130a42 0x17842d985b5081e 0xce3b985890bbe) (w 0x1fec0d185b30655 0x162c0e382070bbe 0x7943f1803305fe 0x98c13581c903c2))))) (q (q (q (q (w 0x964009880304ba 0x99c44a40b3801a 0x1d2a0e3c28907ea 0xce419f87bb105a) (w 0x20740e182388393 0x29fc58b811f022a 0x81c0e681cf0f76 0xa2412c87730346)) (q (w 0x71411c41e18a42 0x177c08f81150b66 0x7160e6826714fe 0x8e4004c07d0011) (w 0x47c08a811b103a 0x8e20f2ca7f162e 0x2c1409c811513de 0x83403081e503ea))) (q (q (w 0xa2412c8773038a 0x189406487130a42 0x71c3fd861903c2 0x45600682ff0b16) (w 0x72408a8b030f75 0xbfc059814b0fc6 0x45600680131006 0x74c2bd85c912b1)) (q (w 0x4c40181150ffa 0x29fc07f84ee822b 0x7162e48959039a 0x1ff400988030ae6) (w 0x340ed888c838f 0x71c3dd41c98ffa 0x1ff20e3c0b30392 0xbec3dd81c50ae6)))) (q (q (q (w 0x4c40187fd038e 0x1cc0d841c5801a 0xaf440e823901d2 0x5842fd860d0c1e) (w 0x123a0d8c1ab0316 0x2c2440141c781de 0x1c4c2c48b4a8393 0x20ac07f81c900ea)) (q (w 0x6c43dd80af111a 0x340598115038a 0x4c401877304b2 0xa401388488167) (w 0x10f45ba85dc804f 0xe4c013866b0de6 0x252405a83b10716 0x1bec38985890846))) (q (q (w 0x18400b807300ea 0x2bc2a080b30f9e 0x4c401800d0552 0x3407f81c88053) (w 0x16c208ac0290026 0xe9459d81c58d5e 0x3ec01641d38b6a 0x72410b81d30ff6)) (q (w 0x3405787ff0e96 0x2a643f1402d9006 0x3d42e283890066 0xf42af8563050a) (w 0x200c31280fb0a42 0x179c49e40338026 0x1fec1d28b45051a 0xb8401683c90066)))))) (q (q (q (q (q (w 0x2cc3ff81150482 0x3415480af0a82 0xb601480131006 0x73412080ff1611) (w 0x200c0068029005a 0x11ac0db40298026 0x6c36485b71182 0x199c33b8b3b13a6)) (q (w 0x1f640d380dd00de 0x1ffc3e781d3110a 0x2bc4e1858b0166 0xa40a5800d0552) (w 0x41408580131006 0xc0c0a989d2805b 0xaa458780dd0c76 0xcc0378b0e8067))) (q (q (w 0x270c0a580b30ffe 0xaa40098803015e 0x2bc01687d9020a 0x4c4018029001a) (w 0x4c5878802805b 0x23041c583d08067 0x2cec4e986c90b6e 0x69c06e82010cce)) (q (w 0x1ffc3e780330352 0x2bc4e1858b0166 0x200c120814b0552 0x1ffc02040338026) (w 0x2c3c00988030296 0x2bf421d847307ee 0x4c4018033019e 0x2bc014802d0fb2)))) (q (q (q (w 0xa60098803001a 0x4c40182ff0fed 0x1cdc2f48b68805b 0x3417f87cf0592) (w 0xbfc56f80b308e2 0xce0098803001a 0x1a2c08ac0bb168d 0x17bc2f3843914d2)) (q (w 0x2cc3ff87cf0066 0xbfc56f858b0a82 0xce0098803001a 0x1b4c33983790c79) (w 0xb2c35c86b7034e 0x1ffc3e78a691586 0x200c17f8adf0166 0xf0441341538026))) (q (q (w 0xcc1da81530bde 0x342c5814b005a 0x11c2016c0131006 0xe32019c47307ee) (w 0x4e415e8713009e 0x46c423829314fe 0xa43dd8137059a 0x13e00988030b16)) (q (w 0x334027838b08e9 0x1dfc1dc402d805a 0x13e42c85b7166a 0x13c59d81150805) (w 0x10ec21c8a690726 0x11c441384750bce 0x78c05d85dc822b 0x1a2c0b2820a8177))))) (q (q (q (q (w 0x2ce405d8419074e 0x1cdc42c40bb9676 0x1cdc19741378f9e 0x16d42db81370556) (w 0x1f3c23380bb0aca 0xa42a080b30ffe 0x200c00682ff0b16 0x1b341bc40bb8026)) (q (w 0x13c36d80010c7a 0x100a000c5b50b6e 0x10e4000864507a6 0x2ec23983170876) (w 0x52c2c5802d022a 0x2cc3ff87cf05fe 0x4c4018541001a 0x1824306821a8003))) (q (q (w 0x62c0b0822b046a 0xce431281b10356 0x1bec5828932805b 0x29fc38982bd03ea) (w 0x1f8c07f80c90326 0xb417f814b0002 0x1dcc31280290f76 0x3423280131006)) (q (w 0x171453b86608003 0x29fc30481cd12b2 0x15ec31483390326 0x4c40180010ffa) (w 0x27042f5801a8053 0x37403783910cee 0x41444287d9034e 0x1eec15489c3050e)))) (q (q (q (w 0x1ffc3e780ff0052 0xbfc2bd80030166 0x200c00087fd001a 0x15ec0cb401b8026) (w 0x4c40180010ffa 0x171423d40298036 0xe4423a891309b2 0xce401481cd009f)) (q (w 0x15ec00d83e50f76 0x34009880305fe 0x13a00dc0010ffa 0x1ff419c8a7f01fe) (w 0xf4c32240298002 0x9cc060804f8b6e 0x11d418b843907f6 0x1f3c170895f05ba))) (q (q (w 0xaa405780b30ffe 0xe4400680131006 0x40a05dc0010ffa 0xf4c29386e31562) (w 0x17c431c893509d2 0x2cc3ff87cf08d2 0x1ff41c8801b001a 0x2dd420140c18002)) (q (w 0x205c2f38439009e 0x1ffc3e785c70182 0xe4400d800d0166 0x2bc2a280010ffa) (w 0x343fe81dd0552 0x405d810b020a 0xa43dd80131006 0x9cc25340b3839a))))))) (q (q (q (q (q (q (w 0x2cc41c854b0bca 0x7741c880bb020a 0xa43dd80af0552 0x3400988030f9e) (w 0x73400d80010ffa 0x1ff400988030ae6 0x50425340298002 0x6c3e780af132a)) (q (w 0x179447385ed0dba 0xe442a785eb001a 0x4c40180290af2 0x8da00dc0010ffa) (w 0x6c3dd86290672 0x205c4af84d901fe 0x25642a785c50bd6 0x4c40185790052))) (q (q (w 0x600087fd0722 0x6e2de81ad0a51 0x2122014c0010fdd 0x2be00381a70992) (w 0xaa40eb897714d2 0x2ce080810705f6 0x6205dc339025d 0x251a060c2e5027e)) (q (w 0xbcc05540dd81fe 0x2acc42182850162 0x1cc11c41038b8a 0x197c0554017802e) (w 0xf5c00c40738836 0xdac55140ab89fa 0x4be2f2873c822b 0x2c4040808f0031)))) (q (q (q (w 0x181c04b404b8096 0xd60c188b9006a 0xfc2a785e50c91 0x1b6c1b683950762) (w 0x23b4196847709ba 0xfe3dd84bd083e 0x48c11c80171615 0x1c02047c0bb0eae)) (q (w 0x13b2058c72f04fe 0x24058413781b2 0x48c0478239022e 0x57c01f80bb0eae) (w 0x3409b89d70172 0x23c3a1403f9396 0x25a058c3290186 0x2ec0a681470742))) (q (q (w 0xca405887270e3a 0x1efc0478732812f 0x3409b8097007e 0x774410403f8b12) (w 0x70204bc395020e 0x1f6c069823116ea 0x2c617d82a90b42 0x275c19684bf0ffe)) (q (w 0x2ee00682fb012e 0xaa4058812f10d5 0xcb44eb896705f6 0x4be19f80c28163) (w 0xd2058c0b10e95 0x2c419f811d09fe 0x162400686270176 0x4bc3a74035807e))))) (q (q (q (q (w 0xd43fe8733097e 0x12140068137007e 0x7345728a20806b 0xce40478aed0676) (w 0x15e43f186270f6e 0x7c424403f8fce 0x7e01389ab0042 0x2d40e680170321)) (q (w 0x68c0378af70482 0x861aa8b0f0fb6 0x5440978747012e 0x1f8c01f801f05f6) (w 0x9e01a87e70af2 0x1f1c395833b0c95 0xb6c07a8656811f 0xfc0478027012f))) (q (q (w 0xd43f387e30ed6 0x2024013c485001a 0x29c45080dc806b 0xce41ab80e901ea) (w 0x199404b403f8c52 0x23045ba81b4811f 0x192c06a80cf099a 0xaa404782bf0fb6)) (q (w 0xfc3db89cd05f6 0x1fa433280b90c62 0x28ac2bc83910f8e 0x9c01a83050112) (w 0x15c00c4027801a 0x214440a403587ae 0x1214044403f897a 0x68c58740979456)))) (q (q (q (w 0x228404a80188163 0x1fba04ac0b90c7e 0x22205ac7fd1462 0xf1c33640899456) (w 0x104426184b30db6 0xddc50040bb830e 0xce40b08aec81bb 0x226c00a87bc827f)) (q (w 0x173c32b4015897a 0x9c0a6c0b90283 0x157c090865682a7 0x3ec0a981978c4a) (w 0x4dc39380150a42 0x9c09f80270172 0x4dc09f87ba826f 0x107c4514137804e))) (q (q (w 0x1e6a09fc9d7003e 0x18dc1ed82f704ba 0x1194435803f161e 0x12fc4e882a905f6) (w 0x12f42c4841f003e 0x175c5bd813e82a7 0x162417d888d008a 0x4fc1918152827f)) (q (w 0x9c3128541097e 0x4fe09b84bd08ca 0x3ec2908141032d 0x2b4c397836f0ff6) (w 0x2e409b82fb027e 0x3404b8809004e 0x584576802c812f 0xa2c34541378672)))))) (q (q (q (q (q (w 0x16d450283a51676 0x1b3436a839b06f2 0x10441f184b10db6 0x107c17d818902d2) (w 0x4e209fc589003e 0x49c0bf801702ae 0x280419f811d0283 0x98414a41538e8e)) (q (w 0x16d450283a50bba 0x1b5435d839b06f2 0x107c36d86bf0d9a 0x197c058819082af) (w 0x1d40ab83ef11aa 0x12c4260870f01f2 0x54c0af8169027e 0xbec3e387e90a82))) (q (q (w 0x1f8c00f841f08ca 0x9c09b87b70b12 0x2c72058c0970172 0x1d1c38780cd00ea) (w 0x1cac0b48a3b04a6 0x1f8c20f80b10676 0x9c09b87b705f6 0x298a058c0970172)) (q (w 0x10c19383ff15fa 0x18a021c82d09c2 0x2b44474413f8726 0xb143ed415387c6) (w 0x8438c41578862 0x10c218815709b2 0xe7c17d8589003e 0x162400f80430e8e)))) (q (q (q (w 0xbec3e38541083e 0x4dc3db84310e56 0x8604b80b9004e 0x1aa400280df0fb5) (w 0x1f82002c2fb0d02 0x25c3f180b10042 0x2c605c81368043 0x121401040df804e)) (q (w 0x18c07c870e826f 0xc9c53183570092 0x42c41682410646 0x18e2c482fb0f8e) (w 0xcfc48f89a110b9 0x65e332862509e6 0x3540cb80630e8d 0x23c15f87db019e))) (q (q (w 0x18c409b87e10cca 0x8401385410172 0x3404b80df0f6e 0x24408482828043) (w 0x18e2e78121069a 0x8ac1a484530f85 0x27542028098811f 0x25e04782ed10be)) (q (w 0x111a04cc3950ac1 0xcb404c847709ba 0x272c25e89d711da 0x30c39340df8042) (w 0x25a061c74315a6 0x30c09181930c12 0xbfc05c80510652 0x30e40480df0042))))) (q (q (q (q (w 0x64c3048051012d 0x1efc3f983390246 0x840a580b90186 0x288206fc4bf0187) (w 0x75c3138051097a 0x842c589770646 0x4bc39941098186 0x37c084874f15a6)) (q (w 0x1a06fc02105fe 0xf944bb8099003e 0x29a40a582ff0b16 0xbfc25e8b7d0552) (w 0x30c06f87f30fea 0x2b2204cc0210296 0xf7406487130102 0x2cac39787fb0336))) (q (q (w 0x13d400c865f15a6 0xaec04b84fb09fe 0x64c55e86090bf6 0x2e4318812315da) (w 0xbfc3fe80b50c4e 0x30e04c83390042 0x1ffc059812f0e95 0x2b4c39787fd0af6)) (q (w 0x2d406187bb07ca 0xbfc04c87fd1462 0x2ce24280998042 0x22205ac2790329) (w 0x2d0a04cc0990166 0x83414488590aca 0x74403288b10092 0x1afc36d86f706da)))) (q (q (q (w 0x11dc48b84dd02c6 0x1454476832d13ae 0x2ce2c582ff083e 0x8f411c81c3013d) (w 0x5140c180910116 0xca43a18127023a 0x454104870b0166 0x272c2a080b9002a)) (q (w 0x26431287bb055a 0x8417f8ad30e4e 0x16a00ac7bb00a2 0x1e32028c1230672) (w 0xe3c1d8405b8462 0x1cba032c41300ca 0x14426c88ed0ef6 0x2e400a812315a6))) (q (q (w 0x5601082ff0132 0x89204fc63b10d5 0x9040e280070512 0x12fc04f8125111a) (w 0x29a425e89d116fa 0xbfc2c589d708ca 0x8400a81730552 0x1acc36b8222800f)) (q (w 0x1f6c02d89dd0896 0xa24193812a80b7 0xaa417f81cf047e 0x19b44e986b2813f) (w 0x2512059c9d716fa 0x16c3af81a9089a 0x275c07e809f0166 0xbfc2c58a6902e6))))))))) (q (q (q (q (q (q (q (q (w 0x70c186405b8552 0x19d411c837f00e2 0x1c4c048808b047a 0x2ac1b780c90ff6) (w 0x4740a28183024e 0x1cbc02d874b067e 0x2e400387ff15a6 0xbfc04c86250a82)) (q (w 0x1d2a055c0150042 0x13fc00387ff00b6 0x2642a080150156 0x13fc02840078042) (w 0x1e2428006802b 0x3400380891012 0xc9419386b2800f 0x14404b405b83b2))) (q (q (w 0x48c0c986090672 0x1ab44c2823880a3 0xcec06e80811346 0x14426c808d0a1e) (w 0x48c0c982bb083e 0xce405c875715da 0x1edc00387e3000e 0x902028c485000e)) (q (w 0x1f6c442806f0402 0x162c5b785c50486 0x552040c41f05fa 0x90402d82030d9a) (w 0x2043ed8af70202 0x7c05d85250a42 0x13041548a6901fa 0xbf42c5841f02d2)))) (q (q (q (w 0x22614387e48103 0x1fa40b387e70102 0x843f186270f8e 0x206003800d00a2) (w 0xf940eb8101015d 0xaa417e80fd12ee 0x1443ed800c811b 0xcfc27b8182812f)) (q (w 0x7145b54099823a 0x1cac19d89d3019e 0x82438780970132 0x189c3e387e90172) (w 0x7c3a382a914d2 0x204500841f0452 0x14417e87e3001a 0x22401080070b16))) (q (q (w 0x1440108007001a 0x23c32b4051890a 0x2022040c1930c12 0x136c598408980a2) (w 0x107c24c8165011f 0x270c57b87d8812f 0x2ae2055c2ff0552 0x15405a40af8c72)) (q (w 0x46c0c1818f0bfa 0x6403f88d680ab 0x47c33d8409081a 0x29c05f865b0252) (w 0xc6412488a10332 0x1d9c19c8357093a 0x1edc31486650a26 0x1c04480210172))))) (q (q (q (q (w 0x19cc3c087d88033 0x3041e7897f15fa 0xc8c35b83e50fce 0x1f5404f83c90216) (w 0x29a433289c30b16 0x1443f0805f0552 0x1c01087e90f8e 0x2bc324409f8112)) (q (w 0x28439587db019e 0xf5412f84ad0826 0x17142f085df081e 0x2c3c19f8a5b034e) (w 0x270c332809f0e8e 0x1fa405c80190552 0x22402f858b0f8e 0x8400380510fc2))) (q (q (w 0x9040ff8b0e8033 0xde41d9409f8216 0x2cec36485b70bb6 0x22344ca81c50cce) (w 0x221401281ff040a 0x270c04f89a50fb6 0x1fa44b587b70552 0x1f8402f858b0f8e)) (q (w 0xa3c144828500a2 0x1c01080190cca 0x29a2003c00d0112 0x13446c40198552) (w 0x5ec2e8402180a6 0x1362418006804b 0x33c35b80650ce5 0x94c18f89d30c66)))) (q (q (q (w 0x3cc11c4051898a 0x107c0f1819e80a7 0xc540a7815c80bf 0x2e07b800b00f6) (w 0x1fb2032c40b15a9 0x200c23284bd143e 0x8f2044c013090a 0x2e4450409f8172)) (q (w 0x2be05c8656814f 0x842059c0b906cd 0x2e43e140b58172 0x2fe05c8b108177) (w 0xb6a050c0b90141 0x2e413840c18172 0x32605c881c8187 0xb206ec0b902f9))) (q (q (w 0x2e408b402d8172 0x26605c809881bf 0x287a040c0b90101 0x36401f40b988ca) (w 0x200c39c80b90fda 0xd3c514403f890a 0x4e423b8813019a 0x224212871b00ea)) (q (w 0x120c3f6803f1006 0x1ec03981908173 0x5ec212871b01f2 0x202c05c813501ae) (w 0x22424187ed15ba 0x1ce401803f0eaa 0x23b428a816b12ed 0x120c3f68011083e)))))) (q (q (q (q (q (w 0x1d5403988110112 0x1ce401803f025e 0x1ee08381010cd9 0x502039c48500e5) (w 0x2e601f84ff067e 0x202c29080fb0ac5 0x18ac1ce812d1666 0x1d4212871a81af)) (q (w 0x1d5406b8a290272 0x1fb403980890172 0x2e6401803f0906 0x148407d814d1535) (w 0x35c56e880a81af 0x120c3f680b908fa 0x2e6039803f0112 0x23b452782cd09d5))) (q (q (w 0x71206bc58d07b6 0x73c0d280d713a6 0x1a4149820d041e 0x26041e780990e36) (w 0x5453a87b50f8a 0x47427f8147067e 0x1f74044846502be 0x163440180731026)) (q (w 0x2e424187ed007e 0x10dc09282de802b 0x2ac41658451034e 0xfe4e982a905f2) (w 0xfc06d80d316d5 0xbe41548ab113a6 0x1fb440987dd0112 0x1ec1af403f8172)))) (q (q (q (w 0xaa422882cb034e 0x8c2039c6b305f2 0x2ac4359807301fa 0xc9419382f90552) (w 0x204c3ee8089007e 0x1d5400887ed0172 0x121424187ed002a 0x183453340158026)) (q (w 0xaa417c84c6807f 0x1ed4251818080e7 0xbbc26a83e91566 0xe41f580c504fa) (w 0x3cc2a9817b0702 0x1da03dc7390a0a 0x60c07282390116 0x131403d88350272))) (q (q (w 0x56c13e40778e72 0xe0401c83eb018a 0x68c444407b82f6 0x1ec4058599037e) (w 0x3bc09c88350232 0x13843aa84d900ee 0x1ee00a87f9010a 0x1fe41c8841f0179)) (q (w 0x1a944054089802a 0x17cc2fa86190cc2 0x2044042808900f6 0x27a03dc4d9083e) (w 0xc44533853b02da 0x5fc0c1845908be 0x6f429088350272 0x48423f408581f6))))) (q (q (q (q (w 0xcfc0ba80af01ea 0x6143028a668113 0x27e05780998c4a 0x3bc09c80890302) (w 0x136404285530e72 0x1fe42708755067e 0x2782042c625002a 0x5fc0a18739098a)) (q (w 0x5c03a81130e36 0x154c05787388173 0x2142fa8619030a 0x136420f807b0172) (w 0x1fe42708755067e 0x54425407b802a 0xbc4304818e817b 0x1ec314802d0236))) (q (q (w 0x13843aa833f017a 0x1ee00a87f909b2 0x17841a085c70fbd 0x174c01040bd8bc6) (w 0x180422180b30cc2 0x3c1fe804a8043 0x12e22084430166 0x543fc88231021)) (q (w 0x20c48c87b4818b 0x22441a815d015e 0x20f401f80ca8113 0x5c2218143015e) (w 0x5445e80890272 0x72a01fc0ef0c4a 0x4840c8803d01f6 0xf607c80af063a)))) (q (q (q (w 0x23ac2628739134e 0x34e19e80ae8113 0x3bc09c81310111 0x2c447584c50e72) (w 0x269a044c755002a 0xfc3aa808900ea 0x23ac25684c50e72 0x23b43f6403f818a)) (q (w 0x21a01fc07b007e 0x110c231815d063a 0x384330407b8286 0xc1c05a40878c4a) (w 0x197c4a78383063a 0x19428188d90c7e 0x2bac31285210096 0x2484057404b8016))) (q (q (w 0x15403987c480cb 0x4cc4df40739022 0x125a044c0e501e6 0x1fc01c80b58346) (w 0x170c05a819c80ff 0x20d41c0813d00fe 0x28ec38d80890272 0x269440585210c32)) (q (w 0x1cc15482f904ee 0x131401f833f09b2 0x11c04e407f8e72 0x123c3048089013b) (w 0x46c0c981390306 0x1cc312807f0f8a 0x141400a833f09b2 0x193c42e407f807e))))))) (q (q (q (q (q (q (w 0x5fc22180a9018e 0x1c441a886d0306 0x21c51d871b00da 0x269440585210c32) (w 0xb5c15482f904ee 0x22639c84c5067e 0x123c41b84a308c5 0xac01785fb0c1e)) (q (w 0xb9c11c819302fe 0x2243e287570236 0xcfc26c807300fe 0xae01f8505002a) (w 0x1fe0498185015d 0x12b408885cd010d 0x4e441a838100fe 0xbe44d2880b01de))) (q (q (w 0x54247833f00e6 0x71c09c407f8a0a 0x5403f87c50236 0x27c0c1407f8a0a) (w 0x1fc043c33f026a 0x5426c80730056 0x20d2015c03f067e 0x4e442a81770106)) (q (w 0x21c039407f80fe 0x118a039c33f002a 0x202c30c837b15f6 0x543fc82f9134a) (w 0x46c18e80be8107 0xefc40880830f8a 0x3bc03f807310aa 0x12f426287ed0e72)))) (q (q (q (w 0x5401588eb095a 0x21c43fc402b807e 0x7345474073802a 0xc7405780950506) (w 0x17343308641136e 0x23ac26287390776 0x18942708a410e36 0x543fc82f90eaa)) (q (w 0x12ac063861080ff 0x20e3da800f0c7e 0x118c049829b0041 0x1fc041837b015e) (w 0x1c6c30c82d70262 0x269440585211482 0x4e403988110c4a 0x1ce425e87ed01de))) (q (q (w 0x138447584ad098a 0x1fe428282f90eaa 0x131439c80d3002a 0x543fc84e111d6) (w 0x2aa438d40218eaa 0x843e287cd015a 0x1fb40778139083e 0x12b42628739097a)) (q (w 0x1fe428284e111d6 0x2ba010c755002a 0x290438d804b0536 0x138417c89a51016) (w 0x141400a87f90eaa 0x1f3400589a68097 0x2044010804b0f8a 0x3bc256813900e6))))) (q (q (q (q (w 0x131439c84bd0fda 0x1fe43aa84e111d6 0xdac4d5400b802a 0x1c411c844308c6) (w 0x1864520871b00da 0x163417c89a51016 0x18400a87f909c2 0xc7409a80be8043)) (q (w 0xefc40880210f8a 0x1fb439c80ef0016 0x23ac25684bd098a 0xfc015875509c2) (w 0x4e2005c0150ff2 0xd6c2274021802e 0xee03a803a8057 0xec09c846100ed))) (q (q (w 0x1ce4262802b0fda 0x136419f841f1026 0x543fc84df09b6 0xee00b8afe8057) (w 0x5fc0158143091e 0x141400a833f09b2 0x32c2fd807a8057 0x5c03a84430286)) (q (w 0x1fb439c80ef0272 0xfe25684bd098a 0xae01f802b11d5 0x4e424784610109) (w 0x2c07f84d90172 0x141400a833f083e 0xfc20f802b0a1e 0x2c086810501fe)))) (q (q (q (w 0x21f2015c0150ff2 0x23ac314819309b2 0x1f1419b816f007e 0xae00580ff0056) (w 0x131439c87570075 0x1f1400887ed11d6 0xac3aa84e10216 0x2c07f80150ff2)) (q (w 0x1b403880b28057 0xfe236897a8077 0x14ec11c814915c1 0xbbc44281a310c6) (w 0x202c30c819b1566 0xe441d8404b934a 0xa4c53c803080db 0x110c01d871b085a))) (q (q (w 0x21c42a837b08c6 0x18403688110a42 0x1ce430c80ef0272 0x12b425e84c50fda) (w 0x163420f850501fe 0x2694405810b0eaa 0xc600a87f905f2 0x1c6c04580570095)) (q (w 0x136401f817f0306 0x1d5417c80ff11d6 0xee00a87f90216 0x1ed201fc46d16c9) (w 0xfc1e7800f111e 0x1c6c0bf8057018e 0x1f7447e8a3b09b2 0x163420f80ff1026)))))) (q (q (q (q (q (w 0x1124085875505ae 0x202c29086250c32 0x543fc82f9134a 0x4e45728086801f) (w 0xec007873901de 0x42c3aa833f01fe 0x123c01880150ff2 0x54282802b0016)) (q (w 0xb9c01783de801f 0x1ce4077813908c6 0x12b425e84c50fda 0x64c30785fb0672) (w 0xc6572818e8057 0x60c250856f106d 0xbc47a8463107a 0x8e4079813900e2))) (q (q (w 0x1d5c023803103ea 0x182419c862914fe 0xac0c9860f0bf6 0xac4798755091e) (w 0x543fc800f0f8a 0x2e00580ff0a0a 0x82007c0e500a5 0xae077811b01ce)) (q (w 0xe40b083810b31 0x3c403e81910442 0xbe075807501e6 0xc600584891005) (w 0x200a01dc3eb0339 0x2ba01fc00b10ee 0x2d3c0618665149a 0x28406087550216)))) (q (q (q (w 0x1f1448687390cca 0x543fc80310fda 0x1e2018c00b1006 0xc408d80650a2e) (w 0x1fe401f890d0e72 0x2e0058803002a 0x4601882d70021 0xfc008800b0ea9)) (q (w 0x2d84442400b8026 0x178a008c2a90592 0x274c55885b70366 0x4fc0ab850915a2) (w 0x10c0028697031a 0x275c154801f0862 0x2212009c00b083e 0x41401984730082))) (q (q (w 0x8a402880ab006e 0x78c17f89d7003e 0x126a00ac00b083e 0x16dc35e40318962) (w 0x1a4c36f869503a2 0xed41c58b628067 0xce34a86cb0066 0x24bc071875b059d)) (q (w 0x1afc05e823b0d9a 0x8e1d880230db6 0x1fca01bc06b03bd 0x1343dc403f809a) (w 0x168c2d388068083 0x11e02687ee8087 0x1cb2025c04d0fe1 0x16cc0dc4053809a))))) (q (q (q (q (w 0x2cd459d84ad0346 0x17a4473405793a6 0xd14005406194d2 0x2c02384850052) (w 0x42448006808f 0xb22000c00b008e 0x2da023c2c700de 0x140a940658906)) (q (w 0xbec21885890026 0x16005800113ae 0x2c17d810d008d 0x162400f40138552) (w 0x160058001000a 0x1962a0844900ca 0x4032858912cd 0xb439340658016))) (q (q (w 0x5e403d802080d7 0x26c04c85f70222 0x18940778a6700c6 0x3d4090833d0506) (w 0x4c409c40218b9e 0x29043858075007a 0xb4010874309c2 0x2bc077800108ca)) (q (w 0x6ec09c402180ca 0x16444d800f037a 0x1d407c8743063e 0x279428a870b030e) (w 0x42628505083e 0x194010806b005a 0x2c4020402188ca 0x8600580650042)))) (q (q (q (w 0x8400085051011 0x6005804d0016 0x16000880d0009 0xbec00983c50021) (w 0x140058579139a 0x1600584310892 0x14008c4890051 0x277c01b4005816e)) (q (w 0xc5c052810f0a9e 0x2cec2f189f10bca 0xf6426083e3009e 0xc2445a80230762) (w 0x1f044eb8031083e 0x4400087bf0722 0x1422480011032 0x9439940138016))) (q (q (w 0x1a3c38b8187100a 0x1d3c270822711d2 0x7400080ff0236 0x5c00789670272) (w 0x760c587570472 0x17ac2e28a7d08f5 0x208c4af891309b2 0x34405640218722)) (q (w 0xce407f80208047 0xe0409e401d803a 0x3a407882210b32 0x64c06f8abd0bf6) (w 0x3c00b8239003a 0x18c40c587570672 0x122401480010016 0x4e00585890026)))))))) (q (q (q (q (q (w 0x8a00eca6d0051 0x9f401d402581f2 0xb60bd83810072 0x24bc59d801b00b9) (w 0x12c28e8a050b6a 0x109420e84ad005a 0x1d2401287110312 0x12243fa89d70056)) (q (w 0x5c0c586ef001e 0x1ee4257841f0eae 0x4c01f8573000a 0x2ea00dc00b0002) (w 0x5ec1c080ed09b2 0x16cc475802f0206 0xc7c26287110096 0x6c39689e50a46))) (q (q (w 0x62c37784890c62 0x12bc20f8757002e 0x4c01f80050f72 0x4013800b0002) (w 0x6005804d0016 0x1340054005850e 0x1b341bc81ae8027 0x90402d81cd03fe)) (q (w 0x5a42608885008e 0x1fc4290841f003e 0x189415480fd0892 0x1fd400c808d007e) (w 0x4c005800105fe 0x5c262837c802f 0x11a002c00b000a 0x417f882b008a)))) (q (q (q (w 0xd200bc2a90016 0x15c1c0837b1066 0x1a6c3888017038a 0x6422486310c32) (w 0xbfc3a4824d0fea 0x2c02980130002 0x5c14387f0802f 0x107c00f822900a2)) (q (w 0x1fd40028749067e 0xbfc00c801313ae 0x5c2002c00b0002 0x54000401793ae) (w 0x164b38449000a 0x564eb866d0ba9 0x1600980050021 0xe441c580670db5))) (q (q (w 0x23ac25684c10efa 0x186420f80310023 0x417f89d70f7a 0xa4270800b0f82) (w 0x1ee400e872701de 0xbfc4d280050026 0x1af200cc00b0002 0x63434a80330612)) (q (w 0x23ac47484c1098a 0xc420f800113ae 0x5411d86848037 0x33c06a88510b6e) (w 0x1c9c12984c5063e 0x6c26f803113ae 0x643de86190d36 0xbfc31884490f82))))) (w 0x1ee4014800b0002 0xec013000a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,434216),(1,66527433515093),(2,117104968130613),(3,1736825),(4,95118360191109),(5,983093),(6,52),(7,14295408774),(8,12254208384432050266819394529616328450101132219975011121045535),(9,1761333),(10,32039412254148289580023812),(11,53332152795165),(12,8265100711805046923295),(13,17614380562366242866280989008182099984),(14,67707705031135535121072181),(16,7010586963922955984918),(17,554661519652045892991868534917),(20,15034138720),(33,1026879545892315177),(42,8486502177489556856873),(43,69218862368699815305871413),(47,262474421747321313644805169172),(48,30789882716201),(64,122058072891542),(71,53332421566544),(75,262474723978870803890597969959),(78,619044375591183431306486874255),(83,16845750444),(86,67707963290056719189737605),(87,1425565),(100,73752998410183410258919596),(110,716158662146621576),(157,66527231909929),(194,1126026915335233695),(201,12282380438),(208,53332488675407),(234,73752924150270871906623505),(248,9003042498809140944913),(284,9798992004),(293,999895335215251601),(297,436879953737523220),(298,1099005867797004461),(299,67707741807491606099959828),(389,127005875159175),(399,7248551965),(404,12818235422),(428,100615448461398),(459,4464364293807875080199),(478,963850594338021462),(588,57179973738535),(599,14362083414),(615,15101247574),(725,262474118076966323544475885574),(845,74962403858596472123891729),(939,1499283),(973,619044375590827612847171305520),(1059,100617260621974),(1088,100615985463432),(1201,468427692124217361),(1203,7181500513),(1213,53331011903505),(1219,1026899886588960809),(1227,486445940870610961),(1234,55529095733289),(1253,107),(1259,67),(1282,57181383295024),(1363,60480119644208),(1374,124807321936022),(1385,46733002711069),(1448,12282282143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x60c0ac813501b9 0x7405780910496 0x1c2c194801b09b2 0x18c43de86190d36) (w 0x1f04224800105fe 0x4c00580290f72 0x269400280190e86 0x1224005800105fe)) (q (w 0x752002c00b000e 0x66005800105fe 0xa6c25680a70f35 0x2401180ad050a) (w 0xef409c811b06b2 0x3bc31487570672 0x4c0148005083e 0x12402b85aa803b))) (q (q (w 0xdac2a487f104ce 0x25ec5028aa7041a 0x1c44149806912c6 0x3bc20f8061003a) (w 0xb5c005800105fe 0xa439687f5000a 0x133c00580070026 0x22043a4401d8026)) (q (w 0x1d5c0c380cd077a 0x7c428a82570e22 0x26943f88619083e 0xbfc2578505098a) (w 0x14009800b0002 0x1f8200fc01d02a2 0xbfc00e801f15a6 0x76009800b0002)))) (q (q (q (w 0xb5c4eb84e10021 0x417f808f000a 0x60a008c00b003a 0x13643148609013a) (w 0xcdc08d801b0326 0x107c34d80110e06 0x3bc00180050c62 0x744b386190a4a)) (q (w 0x7e005800105fe 0x148414d84570191 0x1d3c0048023015a 0x46c09a80210472) (w 0x1d5c04080ff023e 0x4400d84d90652 0x259c00f80a3083e 0x1416b85250c32))) (q (q (w 0x7400980290006 0x832004c0ef0016 0x25ec03485b7012e 0xb5c38a8987132e) (w 0xbfc00e8043000a 0xbfc4d2800b0002 0x4c014800b0002 0x2c09d8000803f)) (q (w 0x4d405682388043 0x17ec22e8193023e 0x136404040238eae 0x443a6801b0236) (w 0x7c05180210046 0x3bc0048043083e 0xa40008003000a 0x26005801d0026))))) (q (q (q (w 0x17c08f830b0e65 0x275c00880cd001e 0x107c00082ff000a 0xa400587350c32) (w 0x952007c0090026 0x19840c280c90aae 0x2af4304860f00aa 0x46c5a8884709b2)) (q (w 0xce4007871d0036 0x149430c80190c52 0x7400287350006 0x4c014800b0002) (w 0x8439840038012 0xe24480090006 0x126414483970029 0x107c00b81a10b6e))) (q (w 0xc7c4e580d5019e 0x4c01484c504a6 0x2c00e800105fe 0x2c00384890006) (w 0x34000800b0b16 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4136,(R u1 Z3 1),(R u1 Z3 1)⟩,Z992,(R u101 Z1988 101),(R u121 Z2937 121)⟩,⟨Z288,(R u85 Z1171 85),Z2222,Z3415⟩,⟨Z524,Z1447,(R u127 Z2428 127),Z3896⟩,⟨(R Z774 u80 80),Z1758,(R u56 (R u36 Z2659 36) 56),Z4008⟩⟩,⟨⟨(R u1 Z38 1),(R Z1041 u92 92),(R u36 Z2029 36),(R u121 Z3027 121)⟩,⟨(R Z352 u69 69),(R u96 Z1222 96),(R u101 Z2304 101),Z3493⟩,⟨(R u76 Z547 76),(R (R u94 Z1551 94) u126 126),(R u121 Z2516 121),Z3942⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1814 u100 100),Z2700,Z4036⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1077 21),(R u121 Z2096 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R Z429 u137 137),Z1282,(R u62 Z2343 62),Z3608⟩,⟨(R Z643 u5 5),Z1591,Z2594,Z3964⟩,⟨Z927,(R u101 Z1892 101),(R (R Z2801 u120 120) u126 126),Z4059⟩⟩,⟨⟨Z141,(R u21 Z1133 21),(R u108 Z2159 108),(R u127 Z3263 127)⟩,⟨(R u76 Z486 76),(R (R Z1364 u59 59) u155 155),Z2389,Z3697⟩,⟨Z727,(R u37 (R u1 Z1678 1) 37),Z2643,Z3986⟩,⟨Z959,(R u101 Z1935 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4143,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1012 u148 148),(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨(R Z298 u69 69),(R u56 Z1189 56),(R u108 (R u76 Z2262 76) 108),Z3427⟩,⟨Z530,(R u94 (R u85 Z1481 85) 94),Z2439,Z3901⟩,⟨Z786,Z1765,(R u56 (R u36 Z2664 36) 56),Z4018⟩⟩,⟨⟨(R u1 Z45 1),(R u21 (R Z1059 u5 5) 21),Z2052,(R u127 (R u121 Z3038 121) 127)⟩,⟨Z385,(R u57 Z1239 57),(R u101 Z2322 101),Z3501⟩,⟨Z554,(R (R Z1576 u32 32) u63 63),(R (R Z2563 u58 58) u178 178),Z3948⟩,⟨Z898,(R u36 Z1831 36),(R u37 (R u21 Z2720 21) 37),Z4041⟩⟩,⟨⟨(R u1 Z104 1),(R u94 (R u85 Z1104 85) 94),Z2117,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R (R (R Z1311 u30 30) u58 58) u154 154),Z2347,Z3632⟩,⟨Z657,(R u127 Z1597 127),Z2613,Z3971⟩,⟨Z932,(R u101 Z1898 101),(R u56 Z2813 56),Z4082⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1143 21),Z2183,Z3318⟩,⟨Z495,Z1381,(R Z2406 u63 63),Z3765⟩,⟨Z731,(R u101 (R u65 Z1704 65) 101),Z2647,Z3995⟩,⟨Z969,(R u101 Z1940 101),(R u57 Z2925 57),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1018,(R u36 Z2016 36),(R u121 Z2945 121)⟩,⟨Z334,(R u56 Z1198 56),Z2276,Z3449⟩,⟨(R Z534 u12 12),(R u85 Z1493 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3908⟩,⟨Z830,(R u36 Z1773 36),Z2675,Z4024⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1064 85),Z2064,Z3052⟩,⟨(R Z404 u80 80),(R u57 Z1251 57),(R u62 Z2332 62),Z3519⟩,⟨Z564,(R u96 Z1582 96),Z2580,Z3953⟩,⟨Z906,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u101 (R u85 Z2746 85) 101),Z4045⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1109 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u127 Z3240 127)⟩,⟨Z466,(R u94 Z1319 94),Z2373,Z3639⟩,⟨Z671,(R u96 (R u94 Z1636 94) 96),(R (R Z2619 u59 59) u179 179),Z3975⟩,⟨Z942,(R u37 Z1906 37),Z2851,Z4086⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1157 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u76 Z499 76),(R Z1390 u92 92),(R u127 Z2416 127),Z3818⟩,⟨(R Z745 u143 143),(R u36 Z1726 36),Z2651,Z3999⟩,⟨Z979,(R u37 Z1959 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4125⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1036 u92 92),(R u56 (R u36 Z2023 36) 56),(R u121 Z2980 121)⟩,⟨Z344,Z1214,(R u37 Z2287 37),Z3475⟩,⟨(R u76 Z543 76),(R u96 (R u94 Z1537 94) 96),(R Z2485 u80 80),Z3913⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,(R (R Z2694 u100 100) u120 120),Z4028⟩⟩,⟨⟨Z87,(R u85 Z1069 85),(R u57 Z2076 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u1 Z414 1),(R u121 Z1271 121),(R u62 Z2339 62),Z3525⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u127 (R u96 Z1586 96) 127),Z2590,Z3958⟩,⟨Z922,(R u37 (R Z1888 u5 5) 37),(R u62 (R u56 Z2768 56) 62),Z4055⟩⟩,⟨⟨(R u65 Z128 65),Z1129,(R u108 Z2147 108),(R u127 Z3259 127)⟩,⟨Z478,Z1353,Z2382,Z3663⟩,⟨(R u94 Z705 94),Z1659,Z2630,Z3982⟩,⟨Z946,(R u37 Z1911 37),(R u56 Z2872 56),Z4093⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1167 85),(R u108 Z2203 108),Z3328⟩,⟨Z504,Z1396,(R u127 Z2424 127),Z3825⟩,⟨Z768,Z1737,(R u36 Z2655 36),Z4003⟩,⟨Z985,(R u37 Z1970 37),(R u121 Z2933 121),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4138,(R u1 Z5 1),(R u1 Z5 1)⟩,Z995,(R u101 Z1995 101),(R u121 Z2938 121)⟩,⟨Z291,Z1180,(R u108 (R u76 Z2253 76) 108),Z3417⟩,⟨Z525,(R (R Z1470 u30 30) u157 157),Z2430,Z3897⟩,⟨(R Z775 u80 80),(R Z1760 u100 100),(R u56 Z2660 56),Z4011⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1044 21),(R u56 (R u36 Z2030 36) 56),(R u121 Z3029 121)⟩,⟨Z353,(R u96 Z1225 96),(R u101 Z2311 101),Z3495⟩,⟨(R u76 Z548 76),Z1553,Z2537,Z3943⟩,⟨Z883,(R u36 Z1819 36),(R u37 (R u21 Z2710 21) 37),Z4037⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1080 21),(R u121 Z2100 121),(R u62 Z3166 62)⟩,⟨(R u65 Z443 65),Z1288,Z2344,Z3609⟩,⟨Z645,(R u127 Z1592 127),Z2606,Z3965⟩,⟨Z928,(R u101 Z1894 101),(R (R Z2803 u120 120) u126 126),Z4060⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1140 21),Z2168,(R u127 (R u96 Z3297 96) 127)⟩,⟨(R u76 Z488 76),(R (R Z1365 u59 59) u155 155),Z2391,Z3752⟩,⟨Z728,(R u101 (R u65 Z1692 65) 101),Z2644,Z3990⟩,⟨Z962,(R u101 Z1937 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4145,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1013 u148 148),(R u101 Z1999 101),(R u121 Z2942 121)⟩,⟨Z331,(R u56 Z1192 56),(R u108 (R u76 Z2265 76) 108),Z3428⟩,⟨Z531,(R u94 (R u85 Z1482 85) 94),Z2444,Z3902⟩,⟨Z792,(R u36 Z1770 36),(R u56 Z2665 56),Z4020⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1060 85),(R (R Z2058 u100 100) u120 120),(R u121 Z3039 121)⟩,⟨(R Z400 u80 80),(R u57 Z1242 57),Z2325,Z3505⟩,⟨Z555,(R (R Z1577 u32 32) u63 63),(R (R Z2565 u58 58) u178 178),Z3950⟩,⟨Z899,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u101 (R u85 Z2736 85) 101),Z4042⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1106 85),Z2124,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z455,(R (R Z1312 u58 58) u154 154),(R u62 Z2348 62),Z3633⟩,⟨(R Z668 u69 69),(R u127 Z1598 127),(R (R Z2615 u59 59) u179 179),Z3972⟩,⟨Z934,(R u101 Z1901 101),(R Z2832 u63 63),Z4083⟩⟩,⟨⟨(R Z162 u12 12),(R u21 Z1144 21),Z2185,Z3319⟩,⟨(R u76 Z496 76),Z1387,(R Z2408 u63 63),Z3769⟩,⟨Z734,Z1712,(R u56 Z2648 56),Z3996⟩,⟨Z970,(R u101 Z1941 101),(R u57 Z2926 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R u56 (R u36 Z2017 36) 56),(R u121 Z2974 121)⟩,⟨Z335,(R u56 Z1201 56),(R u37 Z2278 37),Z3469⟩,⟨(R u76 Z539 76),(R u96 (R u94 Z1527 94) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1774 36),Z2677,Z4025⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1065 85),(R u57 Z2067 57),(R u108 Z3095 108)⟩,⟨(R Z405 u80 80),Z1256,Z2333,Z3521⟩,⟨(R u108 (R u76 Z595 76) 108),(R u127 (R u96 Z1583 96) 127),Z2583,Z3954⟩,⟨Z908,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2753,Z4047⟩⟩,⟨⟨(R u65 Z125 65),(R u94 (R u85 Z1110 85) 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u127 Z3242 127)⟩,⟨Z469,(R u94 Z1331 94),(R Z2378 u126 126),Z3641⟩,⟨Z678,(R u96 Z1641 96),Z2621,Z3976⟩,⟨Z943,(R u37 Z1907 37),(R u127 Z2852 127),Z4088⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1158 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u76 Z500 76),(R Z1391 u92 92),(R u127 Z2418 127),Z3820⟩,⟨(R Z748 u143 143),(R u36 Z1727 36),(R u56 Z2652 56),Z4000⟩,⟨Z980,(R u37 Z1960 37),(R u121 Z2930 121),Z4126⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1037 u92 92),(R u56 Z2025 56),(R u121 Z2981 121)⟩,⟨Z346,(R u96 Z1216 96),(R u37 Z2290 37),Z3488⟩,⟨(R u76 Z544 76),(R u96 (R u94 Z1538 94) 96),Z2488,Z3915⟩,⟨(R u85 (R u65 Z862 65) 85),Z1791,(R (R Z2696 u100 100) u120 120),Z4029⟩⟩,⟨⟨Z88,(R u85 Z1073 85),(R u57 Z2080 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u1 Z415 1),(R u121 Z1274 121),Z2340,Z3550⟩,⟨Z618,(R u96 Z1587 96),Z2591,Z3961⟩,⟨Z923,(R u101 Z1889 101),(R u62 Z2770 62),Z4056⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1130 21),(R u108 Z2154 108),(R u127 Z3260 127)⟩,⟨Z479,Z1355,Z2383,Z3665⟩,⟨(R u94 Z717 94),(R u37 (R u1 Z1666 1) 37),Z2639,Z3983⟩,⟨Z954,(R u37 Z1913 37),(R u56 Z2875 56),Z4094⟩⟩,⟨⟨Z284,(R u85 Z1168 85),(R u108 Z2204 108),Z3352⟩,⟨Z505,Z1398,(R u127 Z2425 127),Z3854⟩,⟨(R Z771 u80 80),Z1755,Z2656,Z4004⟩,⟨Z988,(R u37 Z1972 37),(R u121 Z2934 121),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4141,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨(R Z294 u69 69),Z1182,(R u108 (R u76 Z2256 76) 108),Z3420⟩,⟨Z528,(R u94 (R u85 Z1475 85) 94),Z2435,Z3899⟩,⟨Z779,(R Z1761 u100 100),(R u36 Z2661 36),Z4012⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1050 21),(R u56 Z2031 56),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z370,(R Z1231 u120 120),(R u101 Z2317 101),Z3496⟩,⟨Z550,Z1565,Z2541,Z3944⟩,⟨Z894,(R u36 Z1822 36),(R u37 (R u21 Z2716 21) 37),Z4039⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1083 21),(R u121 Z2106 121),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z447 65),Z1296,(R u62 Z2345 62),Z3610⟩,⟨Z647,(R u127 Z1595 127),Z2607,Z3968⟩,⟨Z929,(R u101 Z1895 101),Z2806,Z4062⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1141 21),Z2170,(R u127 (R u96 Z3300 96) 127)⟩,⟨(R u76 Z489 76),(R (R Z1366 u59 59) u155 155),Z2395,Z3756⟩,⟨Z729,(R u101 (R u65 Z1698 65) 101),Z2645,Z3991⟩,⟨Z967,(R u101 Z1938 101),(R u57 Z2923 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1014 u148 148),(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨Z332,Z1194,(R u108 (R u76 Z2268 76) 108),Z3430⟩,⟨Z532,(R u85 Z1487 85),Z2450,Z3905⟩,⟨(R (R Z798 u12 12) u32 32),(R u36 Z1771 36),(R u56 (R u36 Z2666 36) 56),Z4021⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1061 85),(R (R Z2062 u100 100) u120 120),(R u121 Z3040 121)⟩,⟨(R Z401 u80 80),(R u57 Z1245 57),Z2329,Z3506⟩,⟨Z557,(R (R Z1578 u32 32) u63 63),(R (R Z2567 u58 58) u178 178),Z3951⟩,⟨Z901,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u101 (R u85 Z2742 85) 101),Z4043⟩⟩,⟨⟨(R u65 Z116 65),(R u94 (R u85 Z1107 85) 94),Z2135,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z459,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u62 Z2349 62),Z3635⟩,⟨(R Z669 u69 69),(R u127 Z1599 127),(R (R Z2616 u59 59) u179 179),Z3973⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R u127 Z2849 127),Z4084⟩⟩,⟨⟨(R u76 Z172 76),(R Z1154 u151 151),Z2188,Z3321⟩,⟨(R u76 Z497 76),(R Z1388 u92 92),(R u127 Z2411 127),Z3773⟩,⟨Z740,(R u36 Z1723 36),Z2649,Z3997⟩,⟨Z971,Z1957,(R u57 Z2927 57),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4157,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1025,(R u56 Z2019 56),(R u121 Z2975 121)⟩,⟨Z336,(R Z1203 u32 32),(R u37 Z2281 37),Z3470⟩,⟨(R u76 Z541 76),(R u96 (R u94 Z1529 94) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3910⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1775 36),Z2682,Z4026⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1066 85),(R u57 Z2070 57),(R Z3100 u92 92)⟩,⟨Z406,(R u121 Z1265 121),(R u62 Z2335 62),Z3522⟩,⟨(R u108 (R u76 Z600 76) 108),(R u96 Z1584 96),Z2588,Z3955⟩,⟨Z920,(R u37 Z1873 37),(R u62 (R u56 Z2764 56) 62),Z4052⟩⟩,⟨⟨(R u65 Z126 65),(R u94 (R u85 Z1111 85) 94),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u127 Z3246 127)⟩,⟨Z476,(R Z1338 u92 92),(R Z2379 u126 126),Z3645⟩,⟨Z684,(R u96 (R u94 Z1647 94) 96),Z2626,Z3978⟩,⟨Z944,(R u37 Z1908 37),(R Z2855 u120 120),Z4090⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1159 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3326⟩,⟨(R u76 Z501 76),(R Z1392 u92 92),(R u127 Z2420 127),Z3823⟩,⟨Z761,(R u36 Z1728 36),(R u56 (R u36 Z2653 36) 56),Z4001⟩,⟨Z982,(R u37 Z1961 37),(R u121 Z2931 121),Z4127⟩⟩⟩,⟨⟨⟨Z35,(R Z1039 u92 92),Z2026,(R u121 Z2982 121)⟩,⟨(R Z348 u69 69),(R u96 Z1219 96),(R u37 Z2296 37),Z3489⟩,⟨(R u76 Z545 76),(R u96 (R u94 Z1540 94) 96),(R u57 Z2490 57),Z3940⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R (R Z2698 u100 100) u120 120),Z4031⟩⟩,⟨⟨(R u1 Z90 1),(R u85 (R Z1075 u69 69) 85),Z2086,(R u57 Z3124 57)⟩,⟨(R u1 Z417 1),(R u121 Z1277 121),(R u62 Z2341 62),Z3559⟩,⟨Z621,(R u127 (R u96 Z1588 96) 127),Z2592,Z3962⟩,⟨Z924,(R u101 Z1890 101),(R u62 Z2771 62),Z4057⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1131 21),(R u108 Z2155 108),(R u127 Z3261 127)⟩,⟨(R Z480 u12 12),Z1358,Z2386,Z3668⟩,⟨(R Z719 u80 80),(R u37 (R u1 Z1672 1) 37),Z2641,Z3984⟩,⟨Z956,(R u101 Z1932 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4097⟩⟩,⟨⟨Z285,(R u85 Z1169 85),(R u108 Z2205 108),Z3375⟩,⟨Z510,Z1403,Z2426,Z3866⟩,⟨(R Z772 u80 80),Z1756,(R u36 Z2657 36),Z4006⟩,⟨Z989,(R u101 Z1986 101),(R u121 Z2935 121),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4142,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1011 u148 148),(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨(R Z296 u69 69),Z1188,(R u108 (R u76 Z2259 76) 108),Z3424⟩,⟨Z529,(R u94 (R u85 Z1478 85) 94),Z2437,Z3900⟩,⟨Z781,(R Z1762 u100 100),Z2662,Z4017⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1057 21),Z2046,(R u127 (R u121 Z3037 121) 127)⟩,⟨(R Z376 u136 136),Z1235,(R u101 Z2320 101),Z3500⟩,⟨Z551,Z1570,(R (R Z2562 u58 58) u178 178),Z3945⟩,⟨Z897,(R u36 Z1825 36),(R u37 (R u21 Z2719 21) 37),Z4040⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1103 85),Z2112,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R (R (R Z1310 u30 30) u58 58) u154 154),(R u62 Z2346 62),Z3613⟩,⟨Z648,Z1596,Z2610,Z3970⟩,⟨Z930,(R u101 Z1896 101),(R u56 Z2812 56),Z4081⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1142 21),Z2181,Z3317⟩,⟨Z492,(R (R Z1367 u59 59) u155 155),Z2400,Z3757⟩,⟨Z730,(R u101 (R u65 Z1703 65) 101),Z2646,Z3992⟩,⟨Z968,(R u101 Z1939 101),(R u57 Z2924 57),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4149,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1015 u148 148),Z2011,(R u121 Z2944 121)⟩,⟨Z333,(R u56 Z1195 56),(R u108 (R Z2270 u100 100) 108),Z3445⟩,⟨(R Z533 u12 12),(R u85 Z1490 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3907⟩,⟨(R (R Z803 u12 12) u32 32),(R u36 Z1772 36),(R u36 Z2667 36),Z4023⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1062 85),(R (R Z2063 u100 100) u120 120),(R u121 Z3041 121)⟩,⟨(R Z403 u80 80),(R u57 Z1248 57),Z2330,Z3517⟩,⟨Z558,(R u96 Z1580 96),Z2577,Z3952⟩,⟨Z903,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u101 (R u85 Z2745 85) 101),Z4044⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1108 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u127 Z3239 127)⟩,⟨Z465,(R (R (R Z1314 u30 30) u58 58) u154 154),Z2362,Z3637⟩,⟨(R Z670 u69 69),(R u96 (R u94 Z1634 94) 96),(R (R Z2618 u59 59) u179 179),Z3974⟩,⟨Z941,Z1905,(R u127 Z2850 127),Z4085⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1156 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨(R u76 Z498 76),(R Z1389 u92 92),(R u127 Z2414 127),Z3774⟩,⟨Z743,(R u36 Z1724 36),(R u36 Z2650 36),Z3998⟩,⟨Z972,Z1958,(R u57 Z2928 57),Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1031,(R u36 Z2022 36),(R u121 Z2976 121)⟩,⟨Z343,(R u96 Z1213 96),(R u37 Z2284 37),Z3471⟩,⟨(R u76 Z542 76),(R u94 Z1532 94),(R u108 Z2467 108),Z3911⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,Z2688,Z4027⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1068 85),(R u57 Z2074 57),Z3105⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),Z2336,Z3524⟩,⟨(R u108 (R u76 Z606 76) 108),(R u96 Z1585 96),Z2589,Z3956⟩,⟨Z921,(R u37 Z1875 37),(R u62 (R u56 Z2767 56) 62),Z4054⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),(R u108 Z2144 108),(R u127 Z3258 127)⟩,⟨Z477,Z1341,(R Z2381 u126 126),Z3661⟩,⟨(R u94 Z703 94),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2627,Z3981⟩,⟨Z945,(R u37 Z1910 37),(R u56 Z2862 56),Z4092⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1166 85),(R u108 Z2201 108),Z3327⟩,⟨Z503,Z1393,Z2421,Z3824⟩,⟨Z763,Z1732,(R u56 Z2654 56),Z4002⟩,⟨Z983,(R u37 Z1969 37),(R u121 Z2932 121),Z4128⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1040 u92 92),(R u56 (R u36 Z2028 36) 56),(R u127 (R u121 Z3026 121) 127)⟩,⟨(R Z349 u69 69),Z1220,(R Z2299 u173 173),Z3491⟩,⟨(R u76 Z546 76),(R u94 Z1543 94),Z2511,Z3941⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1813 u100 100),(R (R Z2699 u100 100) u120 120),Z4034⟩⟩,⟨⟨(R u1 Z91 1),Z1076,(R u121 Z2093 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u1 Z420 1),(R u121 Z1280 121),Z2342,Z3560⟩,⟨(R Z640 u5 5),(R u127 (R u96 Z1589 96) 127),Z2593,Z3963⟩,⟨Z925,(R u101 Z1891 101),Z2798,Z4058⟩⟩,⟨⟨Z139,(R u21 Z1132 21),(R u108 Z2158 108),(R u127 Z3262 127)⟩,⟨(R Z481 u12 12),(R (R Z1363 u59 59) u155 155),Z2387,Z3670⟩,⟨Z724,(R u37 (R u1 Z1677 1) 37),Z2642,Z3985⟩,⟨Z957,(R u101 Z1934 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4098⟩⟩,⟨⟨Z286,(R u85 Z1170 85),Z2214,Z3412⟩,⟨Z512,Z1409,(R u127 Z2427 127),Z3868⟩,⟨(R Z773 u80 80),Z1757,(R u56 Z2658 56),Z4007⟩,⟨Z990,(R u101 Z1987 101),(R u121 Z2936 121),Z4135⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
