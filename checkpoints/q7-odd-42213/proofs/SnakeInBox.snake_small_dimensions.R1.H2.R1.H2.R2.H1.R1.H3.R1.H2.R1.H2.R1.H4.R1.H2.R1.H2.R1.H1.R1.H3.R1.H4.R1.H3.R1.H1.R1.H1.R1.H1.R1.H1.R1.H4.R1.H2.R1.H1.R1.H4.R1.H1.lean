import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s2745328 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550840499) (lf 7315693613) (lf 57349)) (node (lf 13892722831) (lf 139100905971885) (lf 1711436586065690684) (lf 13892722831)) (node (lf 8117414157133615890572) (lf 7315497029) (lf 3162411) (lf 8117414157133615890572)) (node (lf 101716705222823) (lf 139103053652125) (lf 3359079) (lf 101716705222823))) (node (node (lf 10000375941) (lf 846777897163456660) (lf 8523735087) (lf 10000375941)) (node (lf 1946329107) (lf 140200551833775) (lf 141304358887615) (lf 1946329107)) (node (lf 1351717) (lf 5302181903) (lf 3506487) (lf 1351717)) (node (lf 7315234853) (lf 193520355475488) (lf 3506545) (lf 7315234853))) (node (node (lf 11208417415) (lf 12416639157) (lf 1007715) (lf 11208417415)) (node (lf 1252030384766599174) (lf 5167947781) (lf 3293443) (lf 1252030384766599174)) (node (lf 125906229502117) (lf 14027432081) (lf 3293515) (lf 125906229502117)) (node (lf 4228259887) (lf 1062977070778040516) (lf 3416479) (lf 4228259887))) (node (node (lf 11342585993) (lf 8389107771) (lf 16577781943) (lf 11342585993)) (node (lf 14698373275) (lf 1712325) (lf 3162395) (lf 14698373275)) (node (lf 96218610196615) (lf 12765696389844770185242) (lf 3359067) (lf 96218610196615)) (node (lf 26941055115281) (lf 8781695141208057757862) (lf 1490998) (lf 26941055115281)))) (node (node (node (lf 1204359) (lf 837769598330101906) (lf 68726792429645) (lf 1204359)) (node (lf 927837190414786694) (lf 1564735) (lf 141304224653501) (lf 927837190414786694)) (node (lf 999887088542466190) (lf 14832771277) (lf 3309867) (lf 999887088542466190)) (node (lf 8560118009301034123400) (lf 8523604059) (lf 3342697) (lf 8560118009301034123400))) (node (node (lf 1105927) (lf 1396149973036711958) (lf 140203773452495) (lf 1105927)) (node (lf 3556941829) (lf 4228358193) (lf 9445881521099733975230) (lf 3556941829)) (node (lf 55528894308389) (lf 14027448463) (lf 3375425) (lf 55528894308389)) (node (lf 12685025453) (lf 6913040483) (lf 3424627) (lf 12685025453))) (node (node (lf 1188972292462395396) (lf 1531963) (lf 2056439) (lf 1188972292462395396)) (node (lf 1499287) (lf 15369543813) (lf 3449251) (lf 1499287)) (node (lf 1026919682631049348) (lf 22817767444) (lf 3375445) (lf 1026919682631049348)) (node (lf 11879702671) (lf 1062977070777794724) (lf 3359103) (lf 11879702671))) (node (node (lf 9887652997286160605188) (lf 4094074909) (lf 8389615675) (lf 9887652997286160605188)) (node (lf 85837127663781805736280084) (lf 1044949476048404616) (lf 3522845) (lf 85837127663781805736280084)) (node (lf 127004935774343) (lf 1810525) (lf 3408225) (lf 127004935774343)) (node (lf 401425) (lf 7047274597) (lf 2080894) (lf 401425)))) (node (node (node (lf 2483101701) (lf 1387141674136125460) (lf 139104127590573) (lf 2483101701)) (node (lf 7674566190327676371080) (lf 8523341879) (lf 1139548160517701820) (lf 7674566190327676371080)) (node (lf 999903581216882830) (lf 14832738445) (lf 3391797) (lf 999903581216882830)) (node (lf 163831125229612) (lf 8523604047) (lf 3244399) (lf 163831125229612))) (node (node (lf 2617368583) (lf 101717107957927) (lf 131407076245678) (lf 2617368583)) (node (lf 99516339626131) (lf 1441185969645944864) (lf 2105598) (lf 99516339626131)) (node (lf 10773348923201055662084) (lf 16040714383) (lf 3547567) (lf 10773348923201055662084)) (node (lf 11611185293) (lf 59930162520133) (lf 3449251) (lf 11611185293))) (node (node (lf 11342520455) (lf 8254873627) (lf 2056419) (lf 11342520455)) (node (lf 1515669) (lf 56630151012359) (lf 3178761) (lf 1515669)) (node (lf 30239321546759) (lf 6375923735) (lf 3490133) (lf 30239321546759)) (node (lf 16040452263) (lf 56631493189671) (lf 3473791) (lf 16040452263))) (node (node (lf 95118293082253) (lf 8389107741) (lf 13946306041455445753914) (lf 95118293082253)) (node (lf 121506572230805) (lf 181425459019852) (lf 3211559) (lf 121506572230805)) (node (lf 1035923583082487942) (lf 761933) (lf 3539297) (lf 1035923583082487942)) (node (lf 97318457409680) (lf 1621353597059760168) (lf 97318457409680) (lf 97318457409680)))) (node (node (node (lf 4630683653) (lf 846777897163571364) (lf 8523735143) (lf 4630683653)) (node (lf 10109040946669330530323) (lf 12819325111) (lf 1720444884831944766) (lf 10109040946669330530323)) (node (lf 1319069) (lf 5436465223) (lf 3359031) (lf 1319069)) (node (lf 1417261) (lf 6376103969) (lf 3408241) (lf 1417261))) (node (node (lf 10134560903) (lf 9076626847213796245654) (lf 1657385143260479536) (lf 10134560903)) (node (lf 99516339626117) (lf 175926021586976) (lf 3195139) (lf 99516339626117)) (node (lf 99517145063557) (lf 663629) (lf 3227975) (lf 99517145063557)) (node (lf 15906218125) (lf 59930162274341) (lf 3309947) (lf 15906218125))) (node (node (lf 11342520453) (lf 9224227824150620029082) (lf 1728691) (lf 11342520453)) (node (lf 1270064576834265106) (lf 15503777927) (lf 3391763) (lf 1270064576834265106)) (node (lf 56628540137479) (lf 188022797156374) (lf 3424599) (lf 56628540137479)) (node (lf 3288719401) (lf 13208337187768711561254) (lf 1179664) (lf 3288719401))) (node (node (lf 918828892453707908) (lf 103916399665309) (lf 17114816731) (lf 918828892453707908)) (node (lf 6936696433977169445004) (lf 5436448837) (lf 3408169) (lf 6936696433977169445004)) (node (lf 10920940892388331929636) (lf 8389369885) (lf 3391845) (lf 10920940892388331929636)) (node (lf 3557187603) (lf 15638241449) (lf 3557187603) (lf 3557187603))))) (node (node (node (node (lf 155653) (lf 12148170899) (lf 8389501005) (lf 155653)) (node (lf 11745222791) (lf 139100905971869) (lf 1711436586065559612) (lf 11745222791)) (node (lf 10403111055) (lf 7315628109) (lf 3195179) (lf 10403111055)) (node (lf 6789194545579406164104) (lf 138553297944780) (lf 3424615) (lf 6789194545579406164104))) (node (node (lf 11074117765) (lf 1499191) (lf 69826438291535) (lf 11074117765)) (node (lf 3556941843) (lf 17114325175) (lf 141304358756543) (lf 3556941843)) (node (lf 29140078370853) (lf 7449862223) (lf 3522871) (lf 29140078370853)) (node (lf 7315234829) (lf 193520355377184) (lf 3539313) (lf 7315234829))) (node (node (lf 13356032135) (lf 12416639145) (lf 1007667) (lf 13356032135)) (node (lf 1237139) (lf 6778560517) (lf 3326211) (lf 1237139)) (node (lf 125906229436549) (lf 14631461010) (lf 3342667) (lf 125906229436549)) (node (lf 7449468967) (lf 1062977070778040484) (lf 3441021) (lf 7449468967))) (node (node (lf 1384585) (lf 68723570860085) (lf 2056315) (lf 1384585)) (node (lf 981886983818403986) (lf 1908933) (lf 3244315) (lf 981886983818403986)) (node (lf 127005338443943) (lf 14832853147) (lf 3391835) (lf 127005338443943)) (node (lf 401453) (lf 9076843046387410583718) (lf 1867876) (lf 401453)))) (node (node (node (lf 9798992004) (lf 1482805) (lf 68726792429613) (lf 9798992004)) (node (lf 82209907429028706310520840) (lf 4228341815) (lf 1153060609606910172) (lf 82209907429028706310520840)) (node (lf 999903581619568790) (lf 14832738501) (lf 3326251) (lf 999903581619568790)) (node (lf 8560118009301034107016) (lf 778319) (lf 3178861) (lf 8560118009301034107016))) (node (node (lf 1543577607) (lf 1396146124410372118) (lf 140203773452463) (lf 1543577607)) (node (lf 10182836931262867980292) (lf 4228358177) (lf 9445881521099197104318) (lf 10182836931262867980292)) (node (lf 55528088969221) (lf 14966972615) (lf 3408193) (lf 55528088969221)) (node (lf 11879686285) (lf 194620404039779) (lf 3473779) (lf 11879686285))) (node (node (lf 9731907719) (lf 4228358203) (lf 2023651) (lf 9731907719)) (node (lf 12282159239) (lf 125358017388676) (lf 3514795) (lf 12282159239)) (node (lf 1368103) (lf 22817570836) (lf 3391829) (lf 1368103)) (node (lf 16040468655) (lf 1892455) (lf 3383707) (lf 16040468655))) (node (node (lf 9887797112474236461060) (lf 8389107765) (lf 8523833435) (lf 9887797112474236461060)) (node (lf 85837127663781805736230924) (lf 647245) (lf 3178789) (lf 85837127663781805736230924)) (node (lf 127005875364007) (lf 761947) (lf 3473761) (lf 127005875364007)) (node (lf 97318524493969) (lf 57731273498665) (lf 97318524493969) (lf 97318524493969)))) (node (node (node (lf 4630585349) (lf 1387137825643986964) (lf 130307430383788) (lf 4630585349)) (node (lf 7674638256168252850312) (lf 8523341871) (lf 1153060608667254972) (lf 7674638256168252850312)) (node (lf 1318945) (lf 15906480269) (lf 3473717) (lf 1318945)) (node (lf 1433773) (lf 17114587355) (lf 3285391) (lf 1433773))) (node (node (lf 2617434119) (lf 105015777091751) (lf 139654017433774) (lf 2617434119)) (node (lf 10537312389) (lf 175926021685296) (lf 2105596) (lf 10537312389)) (node (lf 10773348927599370608644) (lf 8781650092566125265038) (lf 3178821) (lf 10773348927599370608644)) (node (lf 15906218149) (lf 59930162520101) (lf 3187075) (lf 15906218149))) (node (node (lf 9731907717) (lf 12819341499) (lf 2056403) (lf 9731907717)) (node (lf 828750302433935496) (lf 6912794631) (lf 3178765) (lf 828750302433935496)) (node (lf 56628540153895) (lf 22952001606) (lf 3539285) (lf 56628540153895)) (node (lf 12819226767) (lf 61029808136231) (lf 3506559) (lf 12819226767))) (node (node (lf 112710479126669) (lf 68723570810925) (lf 17114833147) (lf 112710479126669)) (node (lf 103914386186381) (lf 1695949) (lf 3309863) (lf 103914386186381)) (node (lf 1035927981531652230) (lf 1024093) (lf 3309923) (lf 1035927981531652230)) (node (lf 1466419) (lf 15638257893) (lf 1466419) (lf 1466419)))) (node (node (node (lf 4630814725) (lf 846777897163571348) (lf 7449927759) (lf 4630814725)) (node (lf 12013756563) (lf 140200551866551) (lf 1720444884026638398) (lf 12013756563)) (node (lf 10805813393) (lf 7449747535) (lf 3408183) (lf 10805813393)) (node (lf 3288703013) (lf 6376005665) (lf 3441009) (lf 3288703013))) (node (node (lf 11208302727) (lf 9076653869361651826838) (lf 1657385143260282928) (lf 11208302727)) (node (lf 1237015) (lf 175925887369248) (lf 3227907) (lf 1237015)) (node (lf 125906229469349) (lf 5436448785) (lf 3342663) (lf 125906229469349)) (node (lf 8707709976289488437388) (lf 13134568226422340206660) (lf 3342715) (lf 8707709976289488437388))) (node (node (lf 1122437) (lf 1548349) (lf 1126035161941164210) (lf 1122437)) (node (lf 10537361555) (lf 126457663250566) (lf 3522835) (lf 10537361555)) (node (lf 10846928735012546469894) (lf 1794139) (lf 3473751) (lf 10846928735012546469894)) (node (lf 26941189333009) (lf 131407143297191) (lf 1277980) (lf 26941189333009))) (node (node (lf 1171471) (lf 139100906021045) (lf 17114816699) (lf 1171471)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 3457321) (lf 8117288054694580748428)) (node (lf 10920940888539839889416) (lf 8389369933) (lf 3424613) (lf 10920940888539839889416)) (node (lf 3959873587) (lf 1941613) (lf 3959873587) (lf 3959873587))))) (node (node (node (node (lf 141838207991812) (lf 12550856883) (lf 8389500973) (lf 141838207991812)) (node (lf 13892706439) (lf 139100905906333) (lf 1711436585126035516) (lf 13892706439)) (node (lf 12819062935) (lf 7315496973) (lf 3244331) (lf 12819062935)) (node (lf 8560081976655523119240) (lf 1826911) (lf 3457383) (lf 8560081976655523119240))) (node (node (lf 13221798021) (lf 34638307581975) (lf 69826438291503) (lf 13221798021)) (node (lf 1946329093) (lf 17114325167) (lf 9445881521099734106334) (lf 1946329093)) (node (lf 55528357437477) (lf 100949364644900102929432590) (lf 3309887) (lf 55528357437477)) (node (lf 90673421238059478307602444) (lf 193520221159456) (lf 3359091) (lf 90673421238059478307602444))) (node (node (lf 7305658333200028598407) (lf 12416622761) (lf 811059) (lf 7305658333200028598407)) (node (lf 12282159251) (lf 1459221259950268420) (lf 3350935) (lf 12282159251)) (node (lf 810742502202318980) (lf 6241689621) (lf 3457357) (lf 810742502202318980)) (node (lf 11879702695) (lf 1044961022799544484) (lf 3506557) (lf 11879702695))) (node (node (lf 15944059559941) (lf 68723570860061) (lf 8523849851) (lf 15944059559941)) (node (lf 1286173) (lf 1613961) (lf 3277083) (lf 1286173)) (node (lf 100616656707719) (lf 14967070875) (lf 3318163) (lf 100616656707719)) (node (lf 3288670225) (lf 9076870068535266164902) (lf 1884262) (lf 3288670225)))) (node (node (node (lf 1089541) (lf 33538661720085) (lf 13429788191944442740780) (lf 1089541)) (node (lf 82209907429036952849072136) (lf 8523341883) (lf 1153060609606910140) (lf 82209907429036952849072136)) (node (lf 999903581619568782) (lf 15906480325) (lf 3457325) (lf 999903581619568782)) (node (lf 385069) (lf 1040479) (lf 3309933) (lf 385069))) (node (node (lf 2617319431) (lf 1396149973036613654) (lf 131407143362735) (lf 2617319431)) (node (lf 10537312403) (lf 4228259873) (lf 9445881518900173848766) (lf 10537312403)) (node (lf 55528894341157) (lf 13893165199) (lf 3506497) (lf 55528894341157)) (node (lf 15906250925) (lf 15504023779) (lf 3539315) (lf 15906250925))) (node (node (lf 11342520455) (lf 8254890043) (lf 2023635) (lf 11342520455)) (node (lf 12282159251) (lf 1630279) (lf 3547567) (lf 12282159251)) (node (lf 30239724216359) (lf 186923151294484) (lf 3424597) (lf 30239724216359)) (node (lf 12819226791) (lf 57731273252903) (lf 3408255) (lf 12819226791))) (node (node (lf 86321394720901) (lf 4094009373) (lf 8523833403) (lf 86321394720901)) (node (lf 86322065875085) (lf 745549) (lf 3227941) (lf 86322065875085)) (node (lf 127005338427527) (lf 8389369947) (lf 3490145) (lf 127005338427527)) (node (lf 97318390276241) (lf 7047274537) (lf 97318390276241) (lf 97318390276241)))) (node (node (node (lf 4630618117) (lf 1387141674136010772) (lf 138554371571884) (lf 4630618117)) (node (lf 7674638256168252833928) (lf 69823216672815) (lf 2089087) (lf 7674638256168252833928)) (node (lf 270365) (lf 8707854109071898083468) (lf 3506485) (lf 270365)) (node (lf 1532079) (lf 17114587343) (lf 3342703) (lf 1532079))) (node (node (lf 4764917767) (lf 7010591510958326464662) (lf 7449976881) (lf 4764917767)) (node (lf 12147990677) (lf 175926021685280) (lf 3162371) (lf 12147990677)) (node (lf 99517413531813) (lf 1712209) (lf 3227973) (lf 99517413531813)) (node (lf 12684992653) (lf 55531981545509) (lf 3219847) (lf 12684992653))) (node (node (lf 92918464454789) (lf 12819325083) (lf 2056371) (lf 92918464454789)) (node (lf 1270046982634954770) (lf 1468229558850871302) (lf 3408145) (lf 1270046982634954770)) (node (lf 56627600613383) (lf 22952001558) (lf 3359063) (lf 56627600613383)) (node (lf 16040452239) (lf 13208364209916567371846) (lf 3539327) (lf 16040452239))) (node (node (lf 112710479093893) (lf 68723570810909) (lf 16980599003) (lf 112710479093893)) (node (lf 121506572230797) (lf 14631420108) (lf 3326247) (lf 121506572230797)) (node (lf 1384489) (lf 761885) (lf 3342691) (lf 1384489)) (node (lf 3691421747) (lf 128108608659625) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 9463472261) (lf 828761849185206420) (lf 7449927727) (lf 9463472261)) (node (lf 7748434236364146507923) (lf 17114325179) (lf 14093884496544365527102) (lf 7748434236364146507923)) (node (lf 1319057) (lf 6375989319) (lf 3424567) (lf 1319057)) (node (lf 4094042157) (lf 6241787937) (lf 3457393) (lf 4094042157))) (node (node (lf 11208351879) (lf 9076653868811560468630) (lf 1657385142991847472) (lf 11208351879)) (node (lf 3691175955) (lf 1613893) (lf 3252619) (lf 3691175955)) (node (lf 125905424130181) (lf 663569) (lf 3244363) (lf 125905424130181)) (node (lf 1433647) (lf 13134568226422340206628) (lf 3375485) (lf 1433647))) (node (node (lf 11342585993) (lf 4094124085) (lf 17114783975) (lf 11342585993)) (node (lf 12550643867) (lf 1712327) (lf 3178773) (lf 12550643867)) (node (lf 10847144907794660253702) (lf 8255152219) (lf 3490135) (lf 10847144907794660253702)) (node (lf 401455) (lf 9076870068535266394310) (lf 1376296) (lf 401455))) (node (node (lf 9731956871) (lf 139100906021021) (lf 2072701) (lf 9731956871)) (node (lf 8117414157133615939732) (lf 7315529805) (lf 3506473) (lf 8117414157133615939732)) (node (lf 10920940892388331929608) (lf 8389369885) (lf 3457381) (lf 10920940892388331929608)) (node (lf 3691405331) (lf 8389501029) (lf 3691405331) (lf 3691405331))))) (node (node (node (node (lf 1106053) (lf 12282388627) (lf 7315497005) (lf 1106053)) (node (lf 13892968591) (lf 1135011022429847708) (lf 141304224653533) (lf 13892968591)) (node (lf 855771900466610318) (lf 100344827939109294114897932) (lf 3260715) (lf 855771900466610318)) (node (lf 8560118005452542083208) (lf 778331) (lf 3506535) (lf 8560118005452542083208))) (node (node (lf 7231862348606289805445) (lf 1396149973036711974) (lf 13503584176538181550126) (lf 7231862348606289805445)) (node (lf 3557007381) (lf 1144019321196298414) (lf 9445881521099734106302) (lf 3557007381)) (node (lf 29139809902597) (lf 16040730831) (lf 3350935) (lf 29139809902597)) (node (lf 11879686309) (lf 1859683) (lf 3391859) (lf 11879686309))) (node (node (lf 1188959098322862084) (lf 101717040857256) (lf 203417839222834) (lf 1188959098322862084)) (node (lf 1237127) (lf 15369609413) (lf 3416479) (lf 1237127)) (node (lf 1026915284316102788) (lf 22817767492) (lf 3457359) (lf 1026915284316102788)) (node (lf 12819243183) (lf 1062975421309026468) (lf 3539325) (lf 12819243183))) (node (node (lf 24740957921293) (lf 4094074925) (lf 8389615707) (lf 24740957921293)) (node (lf 33537319477269) (lf 1908945) (lf 3440925) (lf 33537319477269)) (node (lf 127005875314855) (lf 9224371956933029675162) (lf 3375457) (lf 127005875314855)) (node (lf 401449) (lf 1908841) (lf 2064508) (lf 401449)))) (node (node (node (lf 1409359877) (lf 1387141674136125476) (lf 139104127590605) (lf 1409359877)) (node (lf 6493974569610265067656) (lf 4228309039) (lf 1153060609606779068) (lf 6493974569610265067656)) (node (lf 999903581619536014) (lf 13758931085) (lf 3375413) (lf 999903581619536014)) (node (lf 483375) (lf 8523604059) (lf 3211631) (lf 483375))) (node (node (lf 4764803079) (lf 11437260579116744491030) (lf 140203773255855) (lf 4764803079)) (node (lf 12147925139) (lf 4094042145) (lf 9408965512754617893054) (lf 12147925139)) (node (lf 55528894275589) (lf 16040845519) (lf 3522881) (lf 55528894275589)) (node (lf 12684992677) (lf 1876069) (lf 3252619) (lf 12684992677))) (node (node (lf 1122439) (lf 8254906427) (lf 2023603) (lf 1122439)) (node (lf 1515671) (lf 6912860231) (lf 3383707) (lf 1515671)) (node (lf 56628003282983) (lf 186923151294484) (lf 3473749) (lf 56628003282983)) (node (lf 11745419407) (lf 61029808365639) (lf 3441023) (lf 11745419407))) (node (node (lf 95117487743109) (lf 8389107757) (lf 8255135803) (lf 95117487743109)) (node (lf 103914386186389) (lf 745551) (lf 3309861) (lf 103914386186389)) (node (lf 127005875298439) (lf 8389369947) (lf 3514795) (lf 127005875298439)) (node (lf 97318457409704) (lf 7047258153) (lf 97318457409704) (lf 97318457409704)))) (node (node (node (lf 2483200005) (lf 103915996881045) (lf 1957999) (lf 2483200005)) (node (lf 1543675923) (lf 11732696719070832541742) (lf 1720444884832075870) (lf 1543675923)) (node (lf 270353) (lf 1695823) (lf 3522869) (lf 270353)) (node (lf 12483674284) (lf 139652943790286) (lf 3375473) (lf 12483674284))) (node (node (lf 4765048839) (lf 9076653869361651925142) (lf 1657385143260479568) (lf 4765048839)) (node (lf 12147925125) (lf 1441185969645944864) (lf 3187075) (lf 12147925125)) (node (lf 125905692598437) (lf 663631) (lf 3211591) (lf 125905692598437)) (node (lf 15906349229) (lf 57731139018789) (lf 3277179) (lf 15906349229))) (node (node (lf 9731907717) (lf 12550824091) (lf 1859763) (lf 9731907717)) (node (lf 1270064576834273307) (lf 15503843527) (lf 3522833) (lf 1270064576834273307)) (node (lf 56628540203047) (lf 22951804950) (lf 3408215) (lf 56628540203047)) (node (lf 1450033) (lf 13208364209916567371814) (lf 85771570872336) (lf 1450033))) (node (node (lf 112711552966797) (lf 68723570745373) (lf 16980598971) (lf 112711552966797)) (node (lf 121506572181645) (lf 1679437) (lf 3375401) (lf 121506572181645)) (node (lf 57727112241189) (lf 8389369933) (lf 3375461) (lf 57727112241189)) (node (lf 3959857203) (lf 15638257833) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 11074084997) (lf 846776247694688404) (lf 8523735119) (lf 11074084997)) (node (lf 1220629) (lf 12819292335) (lf 141304358887647) (lf 1220629)) (node (lf 10805813393) (lf 7449731143) (lf 3473719) (lf 10805813393)) (node (lf 7315267629) (lf 193520355475536) (lf 3482023) (lf 7315267629))) (node (node (lf 13355835527) (lf 101717107974313) (lf 1657384043480219696) (lf 13355835527)) (node (lf 3691175943) (lf 6778626117) (lf 3260675) (lf 3691175943)) (node (lf 99517413499013) (lf 14027448465) (lf 3260747) (lf 99517413499013)) (node (lf 3288719399) (lf 13134550210374361710628) (lf 3391869) (lf 3288719399))) (node (node (lf 1187977) (lf 4094124061) (lf 17114783927) (lf 1187977)) (node (lf 14698127515) (lf 1908935) (lf 3211543) (lf 14698127515)) (node (lf 100617059377319) (lf 8255135771) (lf 3539287) (lf 100617059377319)) (node (lf 3288703017) (lf 9076870068535266394278) (lf 1474612) (lf 3288703017))) (node (node (lf 11745239183) (lf 103915996946589) (lf 1711436586065690716) (lf 11745239183)) (node (lf 8117414157133615939724) (lf 6241755205) (lf 3522857) (lf 8117414157133615939724)) (node (lf 10920940892388331913224) (lf 139103053766813) (lf 3539301) (lf 10920940892388331913224)) (node (lf 12282405043) (lf 7315693645) (lf 12282405043) (lf 12282405043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ae167838b06a5 0x8d611a844f0475 0x2e409f827f0441 0x8ee0ff8236827f) (w 0x17b605c81390441 0x3e22f7c4650931 0xba22f8c1af0362 0x17042bc45f387ee)) (q (w 0x15522fac5990af3 0x172c28c45f78b96 0x17ee2e085be8bf3 0xe8423f85fd8ad2) (w 0xa540a682268bff 0x13ac28281310322 0x12d425d84b7097a 0x115c1ef4295800a))) (q (q (w 0x110c1144601889e 0x132c2e785210932 0x180e2ac855d0992 0x1722302c4730915) (w 0x18262de86078b96 0x182e06d80b101f1 0x10dc23f85fb0b31 0x15542e585488c1b)) (q (w 0x18462e0852a8c1f 0x1724309c5cb0acd 0x133c2d284468c2b 0x185e12285dc8b4b) (w 0x18662c2859f0ab5 0xbc427285930a7d 0x187615182348c37 0x187e22f82a3046d)))) (q (q (q (w 0x15a4310c5c10a95 0x184e30985548c47 0x15bc2b6462586a6 0xe8c314c52d0c4f) (w 0x1442316c2b70c57 0x94406c462f8c22 0x16c42a640d986be 0x3ac1a684e70c63)) (q (w 0x139e2e28482869b 0x1232319c6170bbd 0xa4424c463588e6 0x18e62e585288c6f) (w 0x14a2060c4df0181 0x46408344df8bf2 0x18f6227821a8c77 0x89a31fc1190211))) (q (q (w 0x125c14b46418a32 0x165a14bc44303ee 0x19162c086438b96 0x1502323c4df0571) (w 0x64417885090aca 0x192e101821a8c93 0x142e0c884c50a15 0x8d2326c45f046d)) (q (w 0x11141df464f82ca 0x194e141848e8ca3 0x144232ac1a7032d 0x90c2f046578b82) (w 0x15442b785148cb3 0xd2c32ec2130cb7 0x167c2a7465f83ea 0xefc1a586618afa))))) (q (q (q (q (w 0x199631183a48cc7 0x8d2333c2830435 0xa6c0cb466982be 0x18e631c85c88537) (w 0xd3a335c62f0575 0x15bc2a8434f8cca 0x19be1fd84928cdb 0x1262338c5cb0b01)) (q (w 0x14240c8467388d6 0x172632185c88a13 0x190e1fb81690311 0x61c15081a703e1) (w 0x19d60b382350312 0x19de267858107a9 0x199a33cc37901d5 0x19ac10a466783fe))) (q (q (w 0x842335c12903ce 0x182431b462f8c5e 0xa44113467b88ca 0x19fe29482b48cfb) (w 0xad4308c6110b7d 0x14442e084f88d03 0x79c1f7820f02f2 0xd941cb46838252)) (q (w 0xd9608781070656 0x15621cbc62f0575 0xd4c2e7862f8b62 0x1a1e23984a48d0b) (w 0x14762e785b10a39 0x12ea344c499044e 0x1a2e00285050b5e 0xa0613d8281032d)))) (q (q (q (w 0x1a3626385bf0905 0x83a347c5fd0905 0x16bc29e469183ea 0x1a560ff821c8d27) (w 0x190234bc38d06a5 0x103c1e04641899e 0x1a6e0fa82268d33 0x1a7613e8285032d)) (q (w 0x43c0848255054d 0x95626284c28213 0xa9e263854b068d 0x86c14c81af032d) (w 0x130e0ff823b043a 0x16f2262c627073d 0x15bc2ae469f8bee 0x192a351c5210d43))) (q (q (w 0x4a40bc464b8162 0x65a353c3ef0d4b 0xaac2f746a9840a 0x16f42e783a10906) (w 0x156426784c90ace 0xdcc23283530aaa 0x1aae148869a8ab3 0x1ab61ba80a70691)) (q (w 0xad22fec5fd0749 0xe82357c3a10c52 0x188c1d046258c4a 0x1a0634084828d63) (w 0x133e26785190d35 0xe82347c68f0741 0x11ec0cb46b38c26 0x1ade351822a8d6b)))))) (q (q (q (q (q (w 0x170a35cc3fd08fd 0x15441a446bb8c62 0x12265c5150996 0xd2225dc4bd0976) (w 0x170c25ec4c90a9a 0x183c34b44c98906 0x374085454d8692 0x15661c685588d7b)) (q (w 0x8da35fc30108fd 0x862360c16b0d52 0x133427f46c383fe 0x148e266852289ff) (w 0x145a362c163032d 0x1a2c0c84517899a 0x1b1e26582108d17 0x14140c846c98886))) (q (q (w 0x1b2e2a483488a0b 0x65a29ec53d05e1 0x121213cc27f04f2 0x167c2ce46cd8c22) (w 0x10fc367c56b0b3b 0x37c1b346d1874a 0x1a9a1b3c4790726 0x13342d146d383ce)) (q (w 0x86a266c52f087e 0x26c10446d5835e 0x8260f9821e8137 0xf0a36bc0dd04b1) (w 0x110c24c46d98822 0x1b761b883468db7 0x12d625b84b50009 0x12de263854b0691)))) (q (q (q (w 0x152c263852b0575 0x13ee2cf84fa8a97 0xd5a36fc3750741 0xa8c25746e18d6e) (w 0xe3435986968dc7 0x1b9623984a68d67 0x120a373c1f50455 0x16fc374c2110886)) (q (w 0x1382263c4c70a22 0x133c29444e18b66 0xd6430983a2899f 0x27606d809c8a23) (w 0x1ba22dfc29d095d 0xe92374c5c50a2a 0x32406946eb8c52 0x1bbe02980908ddb))) (q (q (w 0x1464378c5cb09ed 0xdd433286ac8a33 0x9d405386c68ccb 0x15442b786e88d8f) (w 0x1ba603686ee8aa3 0xaea2dfc47b0b7d 0xe942b6856f0a5a 0x1bbe0f282ba8adb)) (q (w 0x8be11786a306ad 0x18da379c5c50d71 0x1bde1c686f588ca 0x137e15c84df0459) (w 0x5e237cc4f90da5 0xdf436346fb89fe 0x1bf622283bc8d8f 0x110424e46ff8426))))) (q (q (q (q (w 0xdf41a4449d87aa 0x1c0e03f80928e03 0x10f2382c419092d 0x16c42e745c98b92) (w 0x1c2603881008e0f 0xd222aac6f10aa9 0xd5a307c3550c1e 0x19141ea470b8c32)) (q (w 0x1c361d683de8c8b 0x160c21c85b10b35 0x17d421c459b87ae 0x15bc2c383d88beb) (w 0xd5c117855d088a 0x15be2d8857a8abb 0x160a2bdc6610775 0x167c2c245838e0e))) (q (q (w 0x160637885808b0b 0x8822bec59f0af9 0x71c32a4587816a 0x2d438085da8cab) (w 0x115c10c4661813e 0x1c1e22e83e28de3 0x872387c6f10785 0x954002471188ae)) (q (w 0x1c4e03f810e84ab 0xa1a14dc2a10535 0x50c10e4195832a 0xa2420b84a68543) (w 0x8ec0e682388e2b 0x18e424d41cd83fe 0x1c5e1d483d68c73 0x8d236ac6d50439)))) (q (q (q (w 0x14ba38cc14b0512 0xa6c11d452f8a62 0x130e0e684c28477 0x120a11dc45f0475) (w 0x204199471b88ca 0x160e2c1849a8667 0x14d238ec0a70e01 0x14d616282f10d26)) (q (w 0x187a349c3fd0806 0x12a238fc1ff0192 0x1c8635a8197053a 0x12ae25584490959) (w 0x51e01181b1028d 0x1c7a04dc2570135 0x14432141b18482 0x12b608f86e884af))) (q (q (w 0xa5a321c4610d81 0x1304002429783ea 0x12e625c80048983 0x262002c4bf0009) (w 0x136c04c44bf89b2 0x136628081908133 0x64226dc5030321 0x14340d241918a0e)) (q (w 0x140629f82f0834b 0xbc2281c54105e1 0x151418342f18a86 0xc962a38324860f) (w 0xd82283c56106c1 0x15d41d543618ac6 0xeae2b983aa8a1b 0x111a29fc5a7088d))))))) (q (q (q (q (q (q (w 0x16b422345418b52 0x111e2d584468a87 0x11c22a2c5b708e1 0x16e423845478b76) (w 0x141e2e5850688e3 0xd8225fc5c1097d 0x170429f43618b82 0x6962cf81a48a7f)) (q (w 0xc92183c59f060d 0x16c42a043258b3e 0x13a629884e88a83 0x26226bc53109ad) (w 0x16cc26c40998a62 0x12e62da84b889b3 0x13b226dc5b509b5 0x16bc29c44ed8b5e))) (q (q (w 0x162c980048a63 0x14020c8c5930321 0x159426045018b26 0x140e2b285028983) (w 0x8d227ac52709e9 0x4a437f45278c86 0x4a4328820e8a73 0xdf42a8871c8ac3)) (q (w 0x7dc3454551814e 0x854108812703f2 0x195c2bc85608ac7 0x32c062800a8ac3) (w 0x15bc37e820e818b 0x12042e385c30a2e 0x159609483ef07fa 0x5222b9c5230451)))) (q (q (q (w 0xfdc12b8187034e 0x80c10e414982d2 0xa6c32645758276 0x7fc09c821c8537) (w 0xb0c032834c8b27 0xd36301835480cb 0x1104289857d0779 0x4a41f78565041e)) (q (w 0x15962b2844307fa 0x17ec1de844108fd 0x18841a5447f8af2 0x132636484c88b3f) (w 0x169e0a781550d15 0x10e22d4c4730951 0xe2433945ab882e 0xcdc19c82f08b5b))) (q (q (w 0x104c22a84908b5f 0x51c0388073043e 0x54c38b41478202 0x16ce10086d68b63) (w 0x1636281858d0819 0xe242d686150741 0xec429f438986d6 0x16d61f785e28763)) (q (w 0x19ba2dbc36b068d 0xed429f45b986d2 0x17060a8822a8b77 0x172e03680570129) (w 0x15c17a833f0129 0xce41d2405780da 0xff41b9847e8c87 0x1936234848288ff))))) (q (q (q (q (w 0xa8c2d4426584ca 0x82609082088ca3 0xa9a337c19d0909 0x9843264673857e) (w 0xcc01a83d88c9b 0x1b2618183ba8d83 0x19ba374c16b0479 0xbe4153466f833e)) (q (w 0x1bfe137868a8dfb 0x7660ec81df0a11 0xbd20efc6390571 0x124231cc38106fe) (w 0xbdc17a471f88ee 0x1c9622883de8e47 0x1a061bc82710d01 0x126a393c5a50a91))) (q (q (w 0x18a41d047298baa 0x1cae1b983a08c53 0x872396c3790741 0x17e4114472f88aa) (w 0x1b3415d47318a52 0xd22202c26f080a 0x1b361d086238c46 0x125a399c6210db9)) (q (w 0x24230ac3a10c2a 0xc9c21940f581ea 0x1cd604082f4864f 0x89a39bc28f0451) (w 0xf5239cc28f02ae 0x1b7a18dc31b0632 0x10c425346df822a 0xc4407b80788e77)))) (q (q (q (w 0x24404981ab0042 0x1e61a1845a8043 0x10f207bc5d30935 0x184c1aa41ab8b3a) (w 0x1732309c3a10623 0x9d42f784650d1a 0x188438e45ef86f2 0x1a361b983a10ad2)) (q (w 0x1b4238ec33d087d 0x126a39ec1e9067a 0x1b3c1d2473f8832 0xda430946cf887a) (w 0x1d0e38883c48e83 0x1d1625a85330589 0x19222fec5fd0909 0x126418f842108da))) (q (q (w 0x17dc30383530936 0x226044810e8e8f 0x3da332c1150cc9 0x18641ea40f78d42) (w 0xd2a1acc3590c33 0x17dc1ab47498af6 0xea41f483bc8e97 0xdb41c386128e9b)) (q (w 0x9bc33782ba8e9f 0x1d4613585648cdf 0x180e1c682910c05 0x84236fc38d0dbd) (w 0x75408747538cb6 0x17dc34b47558956 0x10a416b83dc8eaf 0x4ec110475988ba)))))) (q (q (q (q (q (w 0x29c108475b848a 0x15ce2b9855e8ebb 0x84237dc6fb0afd 0x34a3afc5a50a1e) (w 0xad23b0c11d00ba 0x79415c47638e62 0x1a842e986f483cb 0x1d9628b82128deb)) (q (w 0x1d9e0fa82910451 0x1c1a3b4c2910935 0x1c1e16c83ad02d2 0x10523b5c1f50a7d) (w 0x1d4c1a5476d8372 0x1dc60db84148edf 0x12123b9c1e70879 0x167421d477584d6))) (q (q (w 0x1ca629187288877 0x8f23bbc1210791 0x117c37147798546 0x1dee0b382388dc7) (w 0x872172c2e501a5 0x1de23bec13b015e 0x4ec34a477988be 0xa742d94695847e)) (q (w 0xa2c04b868a8b67 0x1dfe11387390456 0x8623c0c1cb0865 0x1a5a3c1c13b0402) (w 0x11741ee4785859e 0xdcc23285fe8f0f 0x9601281448f13 0x1852199c33f0665)))) (q (q (q (w 0x1c7a30ac37308ca 0x95238fc1970d3a 0xa9a3c5c0a30152 0x94c0cb478d86e6) (w 0x123c24581b704a7 0x8c00e81828f1f 0x1e4602f80d2803b 0x13b405f85c10261)) (q (w 0x1e4e28485050982 0x10c23cac1a10909 0x83a218c1d50662 0x17ec32b82730f2a) (w 0x1e5e18c82d48f2b 0x60a3ccc50308e1 0x1c2c1ec479b8352 0x1e7623385a48e17))) (q (q (w 0x112386c16b0e19 0x50436c479f859a 0x4ec1fc870e8f43 0x160e2c183d68e1f) (w 0x1d823d1c3730691 0x6e420947a5848a 0x18c37647a78626 0x1ea603180d28ddb)) (q (w 0x1c0a3d5c3710c85 0x11ac29f470383d6 0x1c36230870c8f5b 0x83a36bc2050dad) (w 0x1db23d7c4fb0a26 0x8fc2c9476d8626 0x1df6122877c8f63 0x522339c37b0ce5))))) (q (q (q (q (w 0x4543404007800e 0x19605280648293 0x101213ac2750aa1 0x112c1f2440583c6) (w 0x80c3be43e187c2 0x15461f585b087cb 0x1bf2003c051000d 0x14400542fb85f6)) (q (w 0x3fa340c5dd0b63 0xbc207fc30b061e 0x402187c36b06e2 0x1df624986fd8f4e) (w 0x92c04b86c10d15 0x5e4109820f0382 0x13fc28b869b0456 0x92e0a981f50a46))) (q (q (w 0x92c0bc819d041d 0x54c0fa84ff0a2e 0x6740078212833b 0xef20cec1f50a2e) (w 0x15440ce857f086a 0x54c1f5817b02f2 0x4bc109419d8752 0xd2432d82148497)) (q (w 0x122c246836904b6 0x11d41bf8652886b 0x15462fb8354891b 0x1c022bfc45f0ca1) (w 0x194622184830d76 0x194e0268165030d 0x38a1ddc3ff0775 0x44608781110232)))) (q (q (q (w 0x1d14178836f068d 0x7f411546bb84aa 0x1afc1a346c1817a 0xdee2fd862106f6) (w 0xd1c24180190dfd 0x1afe2fd86210692 0x2aa37fc1c3084d 0x1ea2055c4b509ba)) (q (w 0x10ac25744dd848a 0x1ece0b081828f4f 0xc461b98311073d 0x1ed605e80bf0155) (w 0x1ede0df81c30879 0x10dc21e819f0b19 0x9be1378482833f 0x94a2c6c7310565))) (q (q (w 0x3ec07e81d3036a 0x126a0dac10b0c7e 0x100432442538b92 0x17261df83bd0602) (w 0x2a398c53b05a9 0x5940c447b9815a 0x2cc00547bb809a 0x13cc0ae47bd815a)) (q (w 0xfa42c147bf8982 0x13422c1c3a90832 0x130427747c1896a 0xe4424d47c38262) (w 0xd241ae87988f8b 0x1b323ccc6210a7e 0xbc23e3c38706d6 0xd418c87c984aa)))))))) (q (q (q (q (q (q (q (w 0xe7c00c82bf012e 0xd241a3835306aa 0x174c310862f0c4e 0xc661c685cd0b9e) (w 0xf7a396c1150e59 0x1f2e22b844f07ee 0x1f360dc81b70201 0x1f0a0e6c2410399)) (q (w 0x1f0e1078211002e 0x1b0a060c4b90181 0x25c05546c3847e 0xe2c1c3853c8f9f) (w 0xa6c0af86a88fa3 0x904150415f846a 0x9a43ae429b816e 0x1aa6230877a8543))) (q (q (w 0x1d7629e853105a9 0x16823bdc1530d35 0x1bec1de44c5898a 0x14d400d82148b43) (w 0x1f4e22e84a68df7 0xf02398c2550e61 0x34a012c3c3004a 0x2f41aa47d58166)) (q (w 0x10401e81108faf 0x643da40098012 0xa3c324403d868e 0x1f6616683528083) (w 0x1c041be86510e4d 0x1f04023465184e2 0xb4c05f83568e4f 0x1f6e0ba81ee8f83)))) (q (q (q (w 0x3b408384a30c7d 0x1f4063809101a6 0x13b6276850481db 0x8623eec1f3041d) (w 0x28c0604219889e 0x1f8620e86488fbf 0x160635285810e2d 0xaea352c3ff0da1)) (q (w 0xffc32446298c52 0x1a1438247178802 0x4ac16183be8d0b 0xffc17d843e8257) (w 0x14140a884ba85f7 0x1f962d783a28fc7 0x1f9e12e81dd0c91 0x1fa60ae84db09e1))) (q (q (w 0x1fae2d78403086d 0x1fb6149828d0a11 0x1fbe10a81230ac5 0xf5a3f8c0b509b9) (w 0x1c1620c87050882 0x12ea3f9c0590fa9 0x1d142db47f5817e 0x19223fbc3390b5e)) (q (w 0x1fe614782ab0f56 0x79204ec2070139 0x2a425d41e5822e 0x1ff609285088ff7) (w 0xb54017803702f9 0x39e07382b28fff 0xd1a400c0bf04a9 0xb6a364c2bf0d92))))) (q (q (q (q (w 0xba4049832d00fa 0xcb63cb835285b7 0x1d12401c03702f5 0xdec17842ff85fe) (w 0x20161c7839108ca 0x85236ec2bf0db9 0x1b6a403c267025a 0xa9437248098556)) (q (w 0x12ba372c45d0856 0x199a405c10f0862 0x1922406c0b50482 0x1cfa407c2cf029e) (w 0x5fa38cc7050e32 0x1c4a007c00f002e 0x76c2824713854a 0x1f7e05487de83b7))) (q (q (w 0x126418f846b05e1 0xd406048118936 0x7d409182949027 0xd43ef42958252) (w 0x205e03e8044902b 0x76a181c3030819 0x1c9c0bd41db83c2 0x12ec28281db037e)) (q (w 0x3020dfc5a702f2 0x16920edc035012e 0x10da0f0c50508de 0xbfc1a5440d87a6) (w 0x9342a342ff8692 0x93c2d2424d86ba 0x894159424f844e 0xbe017880286bb)))) (q (q (q (w 0xd5c019802b02f5 0xc0421f402b805e 0x6fa017c5af05e2 0x6429a403383ee) (w 0x6fe22883c082f7 0x16920a2c4110289 0x7ec127446f83f6 0xbc417c83a483f7)) (q (w 0x640558255022a 0x5e40d081328157 0x93e234846e8267 0x104a17cc28f0a11) (w 0x40424883130f9a 0x169e239828308df 0x1ff2401c47308dd 0x4642d347fd8982))) (q (q (w 0x1e543e145a7816a 0x57e151815e9033 0x1154254481b8192 0x117c06482a30c3e) (w 0x207e1528196903b 0x1d0a410c06d004d 0x83a3a1c13b07f2 0x66c15948238886)) (q (w 0x14220cdc20f0f86 0x120a412c25d04ce 0xa942d448239046 0x1d6c10e8281089e) (w 0x10c4087475b8276 0x117414e84ab104f 0x1d52414c721032e 0xa942554755854a)))))) (q (q (q (q (q (w 0xcfc16b85f29057 0x117415287a6905b 0x12bc2df881e8f4f 0xf242258137105f) (w 0x1d5441448318782 0x46408e85d69053 0x20d613386489067 0x32441bc1190f51)) (q (w 0x1a740f5808e9073 0x1b407d81010206 0x32e065864e811f 0x7e4108825d0f31) (w 0xd2c16183a90976 0x13ac09840fb8c42 0xa7c14c81968207 0xac60eb82b08c9f))) (q (q (w 0x17aa41dc1130f51 0x37c0da483d8bee 0x1b0e09a86c2907f 0x18ea3f8c1190fe1) (w 0x6d434e84a300fe 0x112251c11901fa 0x1cea420c1610106 0x207422a8167072a)) (q (w 0x117c151861f0c3a 0x4040f5869c8e77 0x210e1a08073012a 0x6d20d7c1af0925) (w 0x4b4107484581b6 0x974284484784ce 0xa3c34d48498f86 0x242425c4270dfe)))) (q (q (q (w 0xc5c219484d80fe 0x1aa60ff86a8909f 0x43a03ac07505e9 0x193c33448518512) (w 0x31c06946698502 0x30c4224853809a 0x5760e1815c908b 0x70e0b483f5030d)) (q (w 0x15e431083a90d91 0x193c35e819687eb 0x215e210843890ab 0x194c3dd82990ca9) (w 0x57424d42998196 0xaf4174415d8d36 0x19563b680268ca7 0x6c42f4476d8792))) (q (q (w 0xe3442cc5df0f77 0x25c13086be90b7 0x184c34784250ad2 0xdcc23286150e56) (w 0x179441d855905a6 0x179c2c980c50d52 0x98642d809f0cce 0xdd430981db0c49)) (q (w 0x29406484dd0226 0x216c11182610bb6 0x8ea0edc5df013e 0x76c42c423b818a) (w 0x193c13c86c283b7 0x5940628235053e 0x20e405880b90016 0x1b7c1ba862284c3))))) (q (q (q (q (w 0x164e2328650853f 0x179c10d86d50cd1 0x1aa42f283a90b26 0x1a542f181ff018a) (w 0x8622c9c5db0f62 0x8e432781350f36 0x2c02680cb02ca 0x7fc06480b7015e)) (q (w 0x1eec0ed82610b26 0x866218810c83b7 0x1a842c285d30e09 0x76c2ef42398ab6) (w 0x9860cc864883b7 0x177a2c9c1370db1 0x2a0edc1db047e 0xd5230ac0c3018e))) (q (q (w 0x2ec311c38d0dea 0x20da328c1db0bc2 0x1b7a328c651016a 0xdf424185c50c4e) (w 0x119432885db04e2 0x65c35a85b28ca3 0x1e9c21587248b67 0x199e0b1845d07ee)) (q (w 0x9c0e881cb0039 0xd1c1c282bd0956 0x170c2fb863106aa 0x12cc1fe84850b7a) (w 0x17b412d8279054a 0x2d403186150272 0x1fc405d837308fa 0x179200ec6510bd2)))) (q (q (q (w 0xaf405585f305a6 0x1c041a382cd0142 0x17dc318862706ae 0x16f42e185c5066a) (w 0x1d3c13884850bfa 0x4541be86130716 0x742ed806307fa 0x2ae05583468ca3)) (q (w 0x1764330811d0f21 0x17f42e1833d0c62 0x194405d83fd090a 0x176c138811506fa) (w 0x4e430a401d803a 0x19a63b086518442 0x2dc10b87b30015 0x185210bc0d3015e))) (q (q (w 0x1a5614187f10bda 0x14bc324828b056d 0x1b442b8840107fe 0xade19e81e9074a) (w 0x185409c82e70315 0x1fc0f5810f0126 0x6f415282b70bb2 0x1afe031825b0502)) (q (w 0x65c361c1ed0125 0xa9414e83350deb 0x1f42b4810f074a 0xd2400586150c42) (w 0x19a404f80af016e 0x12441fd873d0bb2 0x19a603184730d7e 0x96c14081bd056d))))))) (q (q (q (q (q (q (w 0x176439e83fb0922 0x19a62398669023a 0x6f408e82b70bb1 0xade12d82810d7e) (w 0x8226ec65109b9 0xcd419e85d900fa 0x2c3108569074a 0x27c05780b70692)) (q (w 0x4d4417402189ba 0x27c20b82210c7a 0x18842ce8349087a 0x7a41d285690ad6) (w 0x8408e85d9067a 0x11cc0318669056e 0xe341c3838b0bd2 0x4541ba8613070a))) (q (q (w 0xbd215bc6950bb6 0x1b24408463d8726 0x110412a86210af2 0x1acc24c80a50ad2) (w 0x1b7c1c4838d0632 0x4541ba8291053e 0x41c1c980e28713 0x85c05781c9021e)) (q (w 0x18b2071c2a50f52 0x12ec28487d10516 0x19420083ff0982 0x176419e81e90e7a) (w 0x9ec0de80e3023a 0x454031825b0502 0x38e34a85db06ea 0xe841c2838b0cd1)))) (q (q (q (w 0xd243e386210ad2 0x18c26e8021013e 0x1a542ed8375022a 0x2c16688408043) (w 0x8041018625032e 0x86c3e881350272 0xb0c04f84bb0442 0x15a431082a70692)) (q (w 0xcf439e83a507fe 0x38c010811d0bb2 0x2fc1c485e900c6 0x45415b80bb017a) (w 0x8634a85db06ea 0x38e1c6860306a9 0x862f380210bc1 0x8210bc1e90bb1))) (q (q (w 0x60a00ec1db003a 0x12bc02c81d10396 0x8642982a50016 0x6dc0c1c3f90785) (w 0x8743888201050e 0x1d0a13dc47d0276 0xe541c982f5058e 0x9e41f281190042)) (q (w 0x87422a844f0442 0x882010c13b016a 0xac213dc13b04f6 0xfe4324818b051e) (w 0x99424283050346 0x14bc27485c50cf2 0x2c2a9866d009a 0x9ec04f80b70cc2))))) (q (q (q (q (w 0x4543a786130716 0xf9401085db04e2 0x188c2f483730276 0x15a415e82a68043) (w 0x6dc1d281a3878e 0x8042ec8287067a 0x88410e87110ec2 0x9961b9847d0276)) (q (w 0xc1406c838b0c35 0x3a43968483090a 0x13a42b485c50cf2 0x1f1c2a986210cda) (w 0x454132809f0cc2 0x2f43f885db04e2 0x17841b980210176 0x8600e85e303b6))) (q (q (w 0x60a06cc2830b0d 0x884388875b0912 0x10440cb41838276 0xa04387878303b7) (w 0x17dc1ab82cd1082 0x2c30a8549009a 0xf9404f80b70692 0xe340c185e884cb)) (q (w 0x99408a8613070a 0x4ec06c85db06ea 0x68a0c1c5e70bc6 0xcf439e83a507f6) (w 0xdd438887610bb2 0x4ec06c85db022a 0x99636c81968347 0xf6414083a70f06)))) (q (q (q (w 0xfe40c3814b02c2 0x70c1d085e506a2 0x188402686710ad2 0x2dc1a4800b0a92) (w 0xf9408a81a3013e 0x3642ed80bb06ea 0x842f381830276 0x99200ec01d0bc6)) (q (w 0x71414087830de2 0xfe4010c1870316 0x16ca06cc13b00c6 0x1f0412a416184f2) (w 0x10520c1c5eb05e2 0x9e411041a3861a 0x4ec01041c3816a 0x99601b87308043))) (q (q (w 0x157213dc51b0451 0x184a143c2d302b2 0x28408a8389017e 0x17ca158c38d06ea) (w 0x1e0419382f30596 0x95c16c83e10396 0x65a028c05102d2 0x86c1108201026a)) (q (w 0x142215bc27904af 0x17dc0c142cb83c6 0x10740ab83d685e7 0xc9e2bd8346860b) (w 0xc9c33684410de5 0xf1e1fe8389868e 0xbd200ec01d0bbd 0xafc1c443d981be)))))) (q (q (q (q (q (w 0xd9c17a43898812 0x10761f085e487cb 0xe5424cc42f095d 0x113c22c836705ea) (w 0x5d4319801c86cf 0x16142e9849c803b 0x108c1a9855b0d42 0x18f2211c2cf0722)) (q (w 0x4bc32f4459872a 0x13760ee8856893b 0xd622bdc41707c1 0xf222c3c391059e) (w 0x16ce1fc813d0592 0xba2301c0db0015 0xfc04282f5058e 0x206201fc00b0d02))) (q (q (w 0xa3c3c9461b8cae 0x1e54114820f0c9a 0x155c29185170bf6 0x188e0fa826b0abe) (w 0x66e29785170335 0x157c2ab85171031 0xeac3e0878a8c5b 0xdec35085030422)) (q (w 0xe3c32b88050a7e 0xd3428d85210722 0x9ac23282910452 0x19542d9438f83ea) (w 0xf121c8c13d0592 0xeae09e82c90896 0x1e3410783b90ee9 0xdcc13586570bf6)))) (q (q (q (w 0xc7413245b383ea 0x9961ab83550456 0xe3438d869f06a9 0x992328c373063b) (w 0x1f7c25e465583ea 0x156438d80350b86 0x120225ec37304d6 0x17ec29f820f0766)) (q (w 0x19ec25e43b38cae 0x12061c686510e36 0xa7a25ec1170e79 0x196c1504651814e) (w 0x1fca150c1f50d5a 0x7140b9465b8232 0x19a60c5818702e7 0xbc411584030819))) (q (q (w 0x1e2c28d85990b5e 0xdcc0ba82d30c36 0x103600e80a303ea 0x17ec3c686930ee9) (w 0x2a405186550a36 0xe2c1b9826b0992 0x103233cc355070e 0x188c1ab8355070e)) (q (w 0x9ac26480a90146 0x139a206c01d06e6 0x1aec2d7866d08ce 0xcdc20680bf0f16) (w 0x132405480a30672 0x139e00e837304d6 0xc46188838b0819 0x10fc2e382ad0335))))) (q (q (q (q (w 0xe7c3e884030eea 0x12ec2b48599074a 0x5d418880bf0c36 0x132405480a303ea) (w 0x139c00e837304d6 0x103620f86488623 0x1e1c19a84170c19 0xb342f283f70be6)) (q (w 0x16941ab83a70752 0xff435c85bd0bee 0x148c2fb826489cf 0x28c0fa85c70b7a) (w 0x146c2ab82648be7 0x17cc242820d08fe 0x28c1fe81f506e6 0x121410683bc84cb))) (q (q (w 0x99417985bd0aee 0xdcc1c483fd0146 0x4b439b864884cb 0xe2c2fc857d077a) (w 0xd2430786cb0a9e 0x1104233846904ca 0xf1c1c482bd09ce 0x740fa837307fa)) (q (w 0x9961b983c70586 0x1a842c285d30e31 0xecc28d447f8ab6 0x1194135838f0452) (w 0x1af21c7c29103ea 0x64c39d43b3853a 0x178a273c24302be 0x17a404f839104ca)))) (q (q (q (w 0x18542f0838f0992 0x7413580bb0192 0xe3e03185e706e6 0xe4638d86090ded) (w 0xdcc13584810bd1 0x16bc1da879c8903 0x1f4428b839f041e 0x1e2c25d85c70b7a)) (q (w 0xf1c2b480bf0eea 0x16cc132838907fa 0x132405480a303ea 0x99600e826b06e6) (w 0x2a405186230cf1 0xe2613583730992 0x1faa196c32d073d 0xe2c1c387d11096))) (q (q (w 0x166429d8595065a 0x1e2c25d851b0ad2 0xe2405f862d0c36 0x28c05482650622) (w 0x139c2f081f50992 0x18c1c78481092a 0x9ac259817506e6 0x1f22132c01d0bce)) (q (w 0x2a188c2d3059e 0x1ea43f980ad0532 0x12c214cc0c90232 0x4b42e44389892a) (w 0x140c23683050a12 0xdac2bc853f0b0a 0x161c2ab855b06e2 0x7d41c683550c1e))))))))) (q (q (q (q (q (q (q (q (w 0x60a1c7c4190752 0x14fc317824b08d6 0x17342e7851707ea 0x7d41c6873f0baa) (w 0xe3e1c780bd0752 0xd2a1e3c3f90531 0x188410982ff0036 0xf4c20e401b8cae)) (q (w 0x126c0a582cd082e 0xa1c3c5821085ff 0x14042a2828b04ba 0x195c1fa853f05e2) (w 0x740fa826508fa 0x172c2ec42878752 0x10e220ec1d703d2 0xd5c14583d30e2e))) (q (q (w 0x166411487390456 0xe1c143851b0aae 0x120600e81f50716 0x12ec1af80a30131) (w 0x5640c885050a8a 0x1ce411588470516 0x148c28b853f0452 0x12041aa855f0aae)) (q (w 0x46400682e7083a 0x7d405d847d0c2a 0x3242f082a10bb6 0x17941d4801d04ca) (w 0x11c41d8435f87ee 0x974281843f068e 0xacc17d839b0732 0x15a17dc6210572)))) (q (q (q (w 0x17641a0808f06fe 0x23e0eb81e9083a 0x17e42ce852905f5 0xbee0fa82290a3e) (w 0xa2c14786dd0c91 0x195c310884705f6 0x1c5c2d542fb83ea 0xa24145828f095e)) (q (w 0xbec28d85990452 0xe1c24085e508ba 0x11cc23e83850716 0x740fa82650bd2) (w 0xaac3a081008763 0x484011820f04b6 0x8a4115814b030e 0xd542af85230a2e))) (q (q (w 0x2cc047835f0762 0x2ec0fa86150232 0x3242f082a10bb6 0xd7e1328063003a) (w 0x10761e283ad0cd1 0x178c1fc82c9027a 0x32430a80c706be 0x944238435f80c6)) (q (w 0x13a42d2850301d2 0x154c2a48339066e 0x19941ba81150f8e 0x176c05382690d5a) (w 0x179400583a90cb6 0x32c0b381f3040e 0x17a4151861d0c3e 0x99423e835f003a))))) (q (q (q (q (w 0xa1c13d40e98712 0x1f42128c01d03ea 0x7432b83f501f6 0x3ee1c5826508fa) (w 0x9ee08b81e90571 0x3b403e82dd0089 0x1a6c0a5827b0bb2 0xafc13042878232)) (q (w 0x1c5c0418749032e 0xa1c144828b021e 0x3ec295851b0e72 0xa400385e50752) (w 0xecc04f80ad0016 0xe1c08c865b0f52 0x18c10583850716 0x176c0fa83af06be))) (q (q (w 0x17a407485e10542 0x8ba07dc01d0712 0xb3c05e828f02ae 0x9343cc82550a16) (w 0x844125834904ba 0x188429f83f5108e 0x7d4132847d0cae 0xc42117c3a9003a)) (q (w 0x1c5c3a482bf0586 0xaac3a942618752 0x9841b587c70692 0x17ac05e82870516) (w 0x155c39c835506a6 0x1794117852b0a36 0x2b40058029000e 0x82c3d487f3013e)))) (q (q (q (w 0x7d41d7835f00c6 0x3a42f082a10bb6 0x3ec00e83890bd2 0x178415085db0232) (w 0x187a074c01d01d2 0x104409b83c308ae 0xfe438340fb82be 0x12061b8853484c3)) (q (w 0x6c1a583490006 0x103c17a45778c42 0x3c407780850922 0xa24085810f01be) (w 0x15dc295851b050e 0x11cc1c2838b070e 0xa842ed81f50bc6 0x13aa042c029013e))) (q (q (w 0x4c41b580d709c2 0x2f425f826704ba 0x84410983490006 0x7d432b86210036) (w 0xf3c3af40ef8542 0x99c0f184710872 0x1244324850307f6 0x3c623e836906e2)) (q (w 0xcd419e80ed0bb1 0xe7c1b580f0879f 0xb34420869d079e 0x1ce41a985eb0516) (w 0x155c2b48599050e 0x214077852b0a36 0x27c0fa847302ea 0x2c13085e50052)))))) (q (q (q (q (q (w 0x176c3f987a9015a 0xfe407d85e10542 0x9941af801d00c6 0xe242f480e90bc6) (w 0x178415085db0232 0x3a42f183f901f6 0x9941c485e906be 0x13341594085803a)) (q (w 0x3c62bd85e481d3 0x1efc2e8859d0f6d 0x13c414886ab02ba 0xaa411442618972) (w 0x740fa83510762 0xbc43d685cc86a3 0xd7e1d484230e7e 0x173435582ff06a5))) (q (q (w 0x6c1fc851b0aae 0x65c1b4870885ff 0x188433383470d3a 0x8a4128851b0bca) (w 0x17a400e81f504ca 0x37c04087228713 0xa2c085810f0c92 0x121c0dd43cf8512)) (q (w 0x1c410781010242 0x192434e819704ba 0x179415f86570cce 0x8a412883890a36) (w 0x7d408c83b3079e 0xe1400e82a10bb6 0x78c0eb83870716 0xec40f485d903ba)))) (q (q (q (w 0xe342f480850cb2 0x23c30a41bb84ca 0x176c08c80630376 0x19641d8801d0542) (w 0x3441c6808504ca 0x212c21b408f810a 0xa9c1d4851b0b32 0xbc41ff82bf064e)) (q (w 0x6ee2ca830f0b5e 0x9541c4c2c30939 0x2fc05e81bb0f16 0x196400e808f093b) (w 0xe341c3838b010a 0x75c02b800a811f 0x210c15c802901be 0x1cc42ec8845036a))) (q (q (w 0xda41b883990622 0x14a41a3835704f6 0x14842fc86210d42 0x46403182290a36) (w 0x15e1c3838b070a 0x78c2a7859d087d 0xbc42828347080e 0x1e2c25d830f0b5e)) (q (w 0x10c20dac0a90146 0xeac22d84af075a 0xd0c0da80290016 0x43c04d80df01b6) (w 0xa24145828f0216 0x7d408c820b00ae 0xe2c1c282a10bb6 0xe342f48473070e))))) (q (q (q (q (w 0x28c04f83f904ca 0xbd202bc01d0152 0x20c41998487107e 0x10dc1ab8417059a) (w 0x147c290859d0d42 0xd0e1fc84730232 0x42c08780df0e69 0x17641a182290512)) (q (w 0xbdc19c8301097a 0x15c15e83450a6a 0x46404f80a9019e 0xa842ed824303ea) (w 0xe1400e80850cb2 0xe342f483870716 0x15e04785e304ca 0x148c2b487f90451))) (q (q (w 0x154c310826704ba 0xd0e0fa834b0ede 0xd24203c0010901 0x20c222dc62101de) (w 0xbdc207819f082e 0x37c19a832905ea 0xb34085810f05d2 0x8a41ab80cf0512)) (q (w 0x116c28d85570b32 0x11f402b8343057a 0x176c0fa811900c6 0x5d404286590542) (w 0xe1c1c58385003a 0x9941c685e908e6 0x15e04785e307f2 0x66c3db825d0369)))) (q (q (q (w 0x148c2d781f5044e 0xd1c2a7859d0aa6 0x6d217bc78b061e 0xbde17b828b051e) (w 0x14340c785470a7d 0x78c074418f8f7e 0x55c42440e984ce 0x13040fa8657031e)) (q (w 0xb74420800a831f 0x121c16d8197108a 0x20c41e58137027a 0x75c20b884b030a) (w 0x63c2cc802f086e 0x11f40ba82270296 0x178c1fc847303ea 0x165408c80630766))) (q (q (w 0xbc418080e9057a 0xe920c7c5e90b5e 0x189c3e1802f055e 0x147c29086570b3a) (w 0x5d4074818f0a36 0x12f42ec85af03ea 0x65a074c2f10602 0xf3c087819900fe)) (q (w 0x17640748289051e 0xbc417b8301097a 0x27c054878b061e 0x23c13283870716) (w 0x2ec1d980bd017e 0xe342f4838500ae 0x7415085db0232 0x3a60ba80850cb2))))))) (q (q (q (q (q (q (w 0x6140f681eb032d 0x9ec11385d90296 0x97409087f9030b 0x7d43b7865f04ce) (w 0x4dc3898196831f 0x75e13d81850bb2 0x1f40f1808b0bb1 0xfc0058649066a)) (q (w 0x341608013002a 0x78c282401380f6 0x4c12a84bb005e 0x42c08780df01b6) (w 0x75c144828b051e 0x13542b48599031e 0x3a4077852b0a36 0x2ec05f80bd0766))) (q (q (w 0x23c2f183f900ae 0xe341c583870bd2 0x7d408c8063070a 0x21432c82a10bb6) (w 0x1d5a009c01d02ea 0x126c0ae854907a6 0x204200ac319068e 0x17541a3869706e2)) (q (w 0x148429186210d42 0x1a8c34b403f8a36 0xc64211881102ba 0x15e00e817505e2) (w 0x9ea03dc57306a9 0xf62045c1170c56 0x46403184a31086 0x55c0f0408f8c72)))) (q (q (q (w 0x89c423832d0752 0x148c28b85f70ad2 0x7d42a985490c42 0x22e19e808a81d3) (w 0x2041d987030de9 0x17640478395067e 0x18c03d80bb0116 0xe9c1ef41578232)) (q (w 0x1514192853f082e 0x63e0fa85af0376 0xab410783b90871 0x16dc21386130556) (w 0xfdc0c782ef06d6 0xdc01885e508ba 0x14142c784bb02b2 0x52c26d81910a16))) (q (q (w 0x18842ce822b108e 0x155c2ad85230a2e 0x99423e83550abe 0x7405480a303ea) (w 0xc6147828b092a 0xd4c3a68797087d 0x144c2fb857d0b3a 0x4b420081e30a1e)) (q (w 0x12ec29d8505108e 0xa3c01880bf0f16 0x99425881570516 0x196415085db03ea) (w 0x28c04f8013010a 0x572018c01d0152 0x181c34b849b07a6 0x55c258415d8bee))))) (q (q (q (q (w 0x27c15085db03ea 0x6843fb843e831f 0x141413381e3041e 0x2a4051878b0976) (w 0x155c310855f0a2e 0x2220c8c55b0b3a 0xb5c24f842b011e 0x11741d683e307be)) (q (w 0x64401481590bca 0x157c291822b0296 0xa241fc811906aa 0x17a4067828f0516) (w 0x27c009818f0522 0x176c0fa80310bc6 0x21400e86590542 0x1674223408984ca))) (q (q (w 0x17ac18f850d087a 0x11f42d78545036a 0x78c002878b04ca 0x2a405184bb0a0a) (w 0xe541994005803a 0xf5c2ec8417011e 0x141c15d8441022e 0x154c2a4852f0ce2)) (q (w 0xbbc1b585b70e62 0x176c04f80cf000a 0xa8427180d5044a 0x12ec28281e304ce) (w 0xd4c16680a90146 0x17a404480bf0322 0x63c145828f0522 0x740fa803104ca)))) (q (q (q (w 0x1604286590026 0xbb419c84c5005d 0x141a2874505d6 0x1e2c25d850503c6) (w 0xa2c1478089017e 0x28c0548031031e 0x21432c8265003a 0x13c40ae40058026)) (q (w 0x4bc29184b90d56 0xd2c32f85530a92 0x38c05e80bf0522 0xc60748348805f) (w 0x89c1a9814b0f3d 0x99406881568113 0x740fa82a10bb6 0x21425880130cb2))) (q (q (w 0x8ac42387e882bb 0x155c2918517045e 0x7d40ba83550abe 0x4bc3454191803a) (w 0x7d43b7865f04ce 0x1ac08b82ba825f 0x144c32b81a50a56 0x201c096840103c6)) (q (w 0x12ec269850504ce 0x4bc15f82c3096a 0x741508191017a 0xaac2d7851080d7) (w 0x211c10880370a16 0x157c29185170456 0x2fc307835506d6 0x574145828f00d6)))))) (q (q (q (q (q (w 0x4c00e865903ea 0x2142588495000a 0x155c03e8088825f 0x2cc077800b0a36) (w 0x2ec05f85d9015a 0x5d403d808b02ae 0x7d415085db00c6 0x142c3e387e48113)) (q (w 0x23a0aec2670556 0xe8c08b85d9067e 0xaf417480d1066a 0x2ec166815d0ede) (w 0x155c2b4835506a6 0x7d415085db00c6 0x23e32c828f0516 0x413384ed0261))) (q (q (w 0x195c07782110426 0x224145828f011e 0x12c409785e307f2 0x19640fa8013000a) (w 0x99400e8175010a 0x56416986e08003 0x199c34e877c800b 0xc3c3c580050bca)) (q (w 0x15fc2f081f506d2 0xa3c3454013813e 0x211c32a87c10516 0x148c28b85f70452) (w 0x4c1a385530a92 0xa842ed81f5075e 0x4132857f0bc2 0x4e00e80a90146)))) (q (q (q (w 0x1a1c3be84290c71 0x1794333845d0d3a 0xafc3e884bb000a 0x27c05180a90026) (w 0x176c0fa838b075e 0x17a42bf85e10542 0xe140008265071a 0xd441ab4013803a)) (q (w 0x154c2a485230bee 0x17840fa834b0ede 0x17a413283850afe 0x21600e8001071a) (w 0x11c406b80990a85 0x944002828b0976 0x7d4132847d0752 0x1f9c1d84089803a))) (q (q (w 0x8a428d86570422 0x16a439082890332 0x2242f2866708ba 0x1f44281850109ca) (w 0x4c04282bf0586 0xe2c15085db0232 0x15fc2f081f5070e 0x4132838d0bd2)) (q (w 0x178424e801d070a 0xe2c1c385e90afe 0x99400e8385071a 0x1e3c11a40138002) (w 0x22608c85da810b 0x179204cc5e90ca2 0x314005800708fe 0x26437680ad0166))))) (q (q (q (q (w 0x148c3b385e10cb2 0xd54328855f0bb6 0xebc00e820b0bd2 0x27c12186ec818b) (w 0x740538088825f 0x594042412f825e 0x57c056800b0326 0xda406487a90fe6)) (q (w 0x21612184730c1e 0x18141fd81e90e39 0x183c2ad83690b3a 0x21408f85d906aa) (w 0x4bc13280c50002 0xdd408a86b0810b 0x7404285db0d5a 0x1a741c0877c810b))) (q (q (w 0x1f4c2d4842b08b2 0x130400285e508ba 0x11cc04f80a30152 0x9342dd412f83ea) (w 0x183c10882130696 0x211c284850b025e 0xa3c28b86210232 0x157c2ab82890516)) (q (w 0xa841aa807b0bb6 0x125404285e103ea 0x99423e801d018a 0x21600983af0002) (w 0x1cfc1af83f50b99 0x16bc01f8260818b 0x28c0ba836b068a 0x743c582910152)))) (q (q (q (w 0x4c61c08842825f 0x20b402b835b05e9 0x1aaa0acc2bd057e 0xd1c01f80e9002a) (w 0x1794097813102b2 0x22c2ec805d018a 0x130425d853b09e6 0x7d414880bf0f16)) (q (w 0x2a404c87a90cb2 0x9940ba809f0146 0x17a432885db0176 0x13740ad4015803a) (w 0xc3c24984f507f6 0x18842ce834906d2 0x74c2e685d10d3a 0x17ac022873f0b06))) (q (q (w 0x59423f82df0512 0x5d411182990196 0x1794014800104ca 0x2b4005804d000e) (w 0x19442ed87f30f52 0xebc00e820b0bd2 0x1784148838e807f 0x2c00385e5007e)) (q (w 0x82c3d487f3015a 0x17a432885db075e 0x1474130403f803a 0xc3c2d7841f0f8a) (w 0xa4400e817506d6 0x3a402b404d84aa 0x14dc1c7804d0692 0x12ec25c825509e6)))))))) (q (q (q (q (q (q (q (w 0x2f415f82c30982 0x19640178291017e 0x542f4801d02ea 0x13408c803e809b) (w 0x17a432885db002a 0xc6a00ac0bb003a 0x159c2ad839f0b0a 0xfe17882f30bd6)) (q (w 0xc4420d86190bd5 0x1361b8836b061e 0xbcc3bf822501d1 0x152420083ff0a46) (w 0x7d41a383270aa6 0xea4026853b0976 0x28c05480bf0f16 0x20419f86c280af))) (q (q (w 0x4c422c82f51052 0x32e14582f8818b 0x176425e808b0802 0xafc01f835b018a) (w 0x9941d4804d00ae 0x176c04f80bb0002 0x2a405184c1014e 0xfe00e80bf0f16)) (q (w 0x116417a84290d0d 0x15e3be838106fe 0x31622e86e50d3a 0x994031803f0bca) (w 0x176c00a83af0002 0x2ec3d48659014e 0x176c08c801d013e 0x176a01fc01d014e)))) (q (q (q (w 0x139c2f0415986fe 0xa2c074415b8002 0xe7c39c85af00d6 0x13428d85690692) (w 0x12ec0fa83a9045e 0xe2425c853704aa 0x1c3dc404d803a 0x15a003c7a90cb6)) (q (w 0x1b9434e800701a2 0x176c02685e508ba 0x56c15080bf017a 0x4132801d0416) (w 0x5424a80bb075e 0xa84044403f807e 0x5401f84e70bc2 0x21405d8001003a))) (q (q (w 0x10bc1f240138026 0xa9425484ab089a 0x122c247840f0d3a 0xb2420e401588e6) (w 0xfe09e805907f2 0x178c30a80c7019e 0xe342f4857f0026 0x1361c2800104ca)) (q (w 0x1a740cb84110c69 0x13402bc7550766 0x178415085db0232 0xe141c685e90afe) (w 0x178c0008265003a 0xf1c2f0404d8026 0x2643d4406b8cb2 0x194403585da810b))))) (q (q (q (q (w 0x1ae00985e3003a 0x1ac2f480c909cd 0xbfa035c0010bc2 0x7d42f187a9013e) (w 0xe7a044c2910232 0x175419a873f025e 0x1a740cd87030ae2 0x4c132817504b6)) (q (w 0x7d415085db0232 0x17407180bd017e 0x74026808b0bb2 0x1c0a04cc06b0522) (w 0x104417a8197067e 0x123c249847708ea 0x46404f81310132 0x176402e82a10bb6))) (q (q (w 0x400985e30116 0xa4400e804d04ca 0x4c2f182ff00d6 0x2fc14881f5009a) (w 0x1ac00e80e3017a 0x173423583608133 0xaf406a873f05ee 0xf8417482490bca)) (q (w 0x604197832b032e 0x244049810900e2 0x138c1fc833f0e06 0x88c0ba80a90976) (w 0x2f404484950232 0xda407180bb017e 0x1764040805d062e 0x13400985e30116)))) (q (q (q (w 0xe041bf82f50522 0xa842ed82650132 0x1d1a02ec06b003a 0x99c2d6839f0672) (w 0x18840cd86070ad2 0x1741a485530a92 0x2fc05e809906d2 0x4c0ba80e30522)) (q (w 0x7403581f5009a 0x122c207845880bb 0xeaa00ac473002a 0xa24254808987f2) (w 0x15c05d861500f6 0x11cc00a838108b2 0x176c08c805d0bd2 0x13403581f50542))) (q (q (w 0x178c0008265003a 0x6fc24540018026 0xbc2009c40f058e 0xafc29b830f0062) (w 0xbc25c82550976 0x2fc148838d0712 0x1e200ec0e3017a 0xa52018c09b01b6)) (q (w 0x1adc1aa404d824e 0x1605f800480bb 0xc42035c65d0691 0x155c1fa853f08d6) (w 0x1e61d4835506b2 0x110c0fc83110d09 0x26e2fc81fa8133 0x35a06ac4450cc5)))))) (q (q (q (q (q (w 0x215206bc53309c2 0xd2a074c433065e 0x132c1254109876e 0x20c0cb412f8152) (w 0x8c24381008107 0xd92011c3c50782 0x54402e415b83aa 0x16c3ea415f817e)) (q (w 0x5bc103800b0303 0x5be2308235046e 0x2a416180d5025d 0xb24059802281ab) (w 0x4be02780d28047 0x192c09f800b0c2a 0x5dc3b2413f816a 0x7d41aa805d0abe))) (q (q (w 0xf040a283c482ef 0x6463c885d8828b 0xf12027c04f0015 0x2a0d0c2c90286) (w 0x10ac1ef405180a2 0x13ec2c2819c834b 0x14e20cec1290a3e 0x18842bc83490b72)) (q (w 0x56c1f141b58cae 0x8141188601032e 0x167c1db821482b7 0x6fe2af85570a2e) (w 0x11740cb86c50349 0x74e1638698834b 0xbd20eac8110d2d 0x3f408080df00ee)))) (q (q (q (w 0x181c0ea40778c72 0x84c12a850f0bee 0xd3405e81f50712 0x13a0f0c38d0522) (w 0x1b5c0cb404f80b6 0x7ae22c857e80b7 0xafc287836b05e5 0xe2432f821300d6)) (q (w 0xa2c3c941fb83ea 0x148c3bd87390d82 0x1ac2a98123024e 0x8160a981f50692) (w 0xf82103c29d103d 0xb3433e84170296 0x181c34b86db0936 0x154c2a485230bee))) (q (q (w 0x1b32113c291071a 0x1524303838d1012 0xb439342298692 0x45c27f86d302fe) (w 0x4a41a986b30abe 0xb61f781e7071a 0xd4353855506a9 0x79c0168731006e)) (q (w 0x8a40354037871a 0xd242a98517042a 0x6e60dc80f88453 0x1a72117c33f0121) (w 0x193c37442318dca 0x9262cc8438846f 0x48c01a85170ac5 0x8a42a6860f0aa6))))) (q (q (q (q (w 0x10f2125c38d0692 0xdc19b841f098a 0xde1c683ef03ce 0x124c0da83fb0491) (w 0x17d43a641b587de 0x54c36081fa8493 0x149a0cec129033a 0x115c0ad41fb8c9e)) (q (w 0x1d720adc1fb0c9e 0x1a5c015843d083e 0x144c2fb84fb0b3a 0x19ac10a839d0a1e) (w 0x7ee1f7812903ce 0x15f43c2828d0b91 0x143c28985f70e8e 0x53c20080990426))) (q (q (w 0x198c2c082490586 0xfbc0f383a90832 0x8a41b58371071a 0x7e401940998252) (w 0xce27b850f0426 0x53436985190d35 0xd741aa424d851e 0x143c32b85f70a56)) (q (w 0x1304412820f0d06 0x7d409481e702be 0xbec37c424d849a 0x6ec3c580bf02a2) (w 0x11f4126838b070e 0xfbc0f380a30152 0x107c0d5855a8377 0x1f7c18785af06aa)))) (q (q (q (w 0x6ae1b5838d0f16 0x94627c85570055 0x173c27f862f0055 0x1084206402b8baa) (w 0x1104015849704c3 0x15841df826704ba 0xdac0d582510af2 0x9340f3834506e2)) (q (w 0x28c1c683ef0252 0x7dc284402b8152 0x1f7c0a7840100f2 0xb4c2c082490982) (w 0xac01b802d0832 0x28c054838d049a 0xae1f781e70252 0x103c18587770869))) (q (q (w 0x11dc0ed40138026 0x1044327805a805b 0xa3c0ae40378922 0x97429585690572) (w 0x12fc06b82c480b7 0x6c1a58003017a 0xa8412e805b0c42 0x1b341b887c703ea)) (q (w 0x102001c1f5072e 0x14ac2b482b90f56 0xd24203834a8083 0x20d202dc6210aee) (w 0xaec3d5828f0516 0x13406040798572 0x154c09380350a46 0xd24114854d0c1e))))))) (q (q (q (q (w 0x96c12e848f06d2 0xacc31b8463071a 0x2f400d852b0b9a 0x7d414880e3017e) (w 0x8e41a9404d871a 0x35e1f6815505a6 0x13041aa87ed01ed 0xe3405180a90fbe)) (q (w 0xacc14b820e81ef 0x1a8429785170ba6 0x14940c681230abe 0x1f7c26080f706aa) (w 0x49e1c680a30152 0x16bc2b583030875 0x5743e386cd0b16 0xa4c15584d90a16))) (q (q (w 0x974133838d08fa 0x17341ce84b6829f 0x106439f825303be 0x1b320c6c1e707da) (w 0xaac285841f061e 0xa341c68267029e 0x108407b414f8526 0x28c05484c1104a)) (q (w 0x1ff40bc40f784ce 0x6ae3e083050256 0x124a0edc2310ef9 0xb634e848f005a) (w 0x6be20881af0db1 0x1c320efc4ff001d 0x5643c741f78856 0x11642f085a90542)))) (q (q (q (w 0x4c0f586e505ea 0xeb43ac845d08e6 0x1a7431c80368027 0xeb43ac847303ee) (w 0x3b4170814482b3 0x1e4402f87bd0166 0x2ec00181170bb2 0xfbc0f3817702be)) (q (w 0x7d41238119075a 0x179400981590bc2 0xf9c2ee85b507da 0xecc0cb40ed8bbe) (w 0x124430a8411028b 0xe143d3869d0046 0x11cc08c863901da 0x179400983ad0eb2))) (q (w 0xf9c2ee85b507da 0x4542a540ed8bbe 0x176a0acc6ad04d2 0x17740f3815901da) (w 0xed8bbe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1384552),(1,247616419643217564044158468102),(2,56628540227591),(3,571997213710776280843866579094),(4,8191336257911895941255),(7,10920940892388331790341),(9,633902378470212596777783566356),(10,9445881522747860549789),(13,126034206282358102757097478),(14,38387121366378376688107540),(16,76473118411300978417803400),(17,5213205735924504865724674262409349),(18,71335183677961894102401192),(21,572012681570361365),(22,9445872502353861918877),(23,314467298823726020083222642708),(24,619044376919506643246929649819),(25,68457351408553615211666530448070197252),(27,626473226191728014465747501213),(30,102762089115879611094458389),(31,8449437548157311434885),(32,1029993316394331032389371133984),(38,5192923294581790400255933278396436),(39,1196169),(40,628943666177933512076153733252),(43,633902378470199081026469470358),(45,126034206449006684347449364),(46,423368604898344982),(50,30528771416412520993398789),(53,414360306131959828),(58,981897979001675909),(59,76472158995955512075591828),(60,871606505043242128141741064224),(61,423372453524684822),(65,102266125279367),(66,9371774744694688481333),(68,135805055344773),(69,6308741137),(71,566272565178447110341050336209704812191764),(76,4685936921012739579924),(77,1860040526133649446),(78,7748456756011550802067),(85,7140250007520716664195462241337350),(96,243207025469734916),(98,633902378470208091524259094676),(101,222105577119788),(106,3837377681475043098629),(107,572013783833452551),(108,1139536612155629737),(113,8523276310),(115,11806195456741503901717),(116,628945780026987205623540850838),(118,9408978987264917708820),(119,126034206291366952621473798),(120,1044943976342085734),(122,547232367410423296172934414472),(123,4685747743989866602502),(125,631425893153955241177105375382),(127,7564052382712339865754),(129,14315123785353289572356),(132,1531281604444725268),(136,67103426624814250410000526),(147,2576138384608284708798348254158854),(149,13134550210374361489413),(151,828750302433935495),(152,626459623562377828019964354696),(153,49187358577548517910310562427864137732),(159,6936804533563641036957),(162,77077212138522240829595798),(163,42041460300838040539006814173208412305),(164,68727664525341),(167,626436046962807758632350253076),(171,42706622005488096380218269113029943346),(172,3557163037),(173,5152341175953073452445547785093270),(174,871538199738233162068656504852),(175,423368604898369543),(176,1148517422460141725),(183,69822476674255791957713046),(185,1035927981732978822),(189,3689754181594427990037),(192,828750302903713925),(193,103366958011695730201346052),(194,53175407952834166448750395892599021618),(198,4685936917165052862484),(199,636377650986198955960803172373),(200,828750302433935376),(202,1135011021691650204),(205,8782530965129594421658007711662086),(206,3800484172986658922516),(207,7464233776522854902899843476865100),(208,1044961022799421573),(209,138554371514540),(210,77077581330138582339649705),(213,267919926341466134438216878915031437926679402755964946),(215,77380587552798587014054061),(216,17114259637),(218,42540427859497472663366882029117710356),(220,71635791567149200395419796),(221,76469207125025672598462485),(223,12654939368054990479380),(225,828761848916770973),(230,1107986125795221654),(233,1139538264443338957),(234,123324528453465387775393854),(235,239480747698179253265343535665772945701788631976828978),(236,222105241526313),(237,5192928284427944685799716053819540),(239,15975348768584748933125),(240,314467298159584685533870325766),(242,175926021529617),(253,21103563488957110734440275187822043156),(258,31133529618252849003962388),(259,17114325164),(260,846776245680496677),(267,1179697),(268,8818579617206003564698),(275,1535855031785349175),(276,572007733767995412),(279,7637672702180257267848),(282,855785096552431766),(283,74357461126318348146409622),(285,9408668240540769550468),(293,38386789243919156642127892),(294,30528845180882363372158980),(295,1860055372157902903),(296,1873554622342529031),(298,224851335888900),(299,6936804533563708219540),(304,4685972943763988234284),(311,1711436586065559597),(314,8389042205),(316,103915996954781),(317,21475344401),(320,139100905971886),(323,3568541224606503500989153431205462835491954741),(332,1044936280902017181),(333,1031424932129947781),(335,8523063316),(336,3691421725),(339,27985150020),(344,4685941424612501069845),(347,6789217066326523355284),(357,222105241526318),(370,887310292400390292),(376,224306412503116),(377,124825391309855398052380676),(386,13208337187768711438383),(387,128452353245149422426816524),(391,27381178446),(392,3800434644936837709828),(398,572025878327296022),(406,106398091167263344632233990),(409,1071978770998018193),(417,27203708939679669908848660),(422,572008833883758614),(423,414375150746861588),(434,9371842310234642235534),(435,631424986016756085743777341597),(445,229256563998797),(452,454893802491117573),(456,572025878327296055),(473,9408839379524223475862),(477,13134550210374361784388),(496,1071984270166769830),(514,68725651120160),(536,16040902799),(556,17114587340),(567,626473226154834526316784754836),(582,1153060607526084765),(588,77078245480477032680243375),(593,5213210694031190208062183596785809),(597,1153061708313116862),(598,936835043887792261),(602,213856219611140),(604,216055242866692),(605,218254266122244),(606,59380607975441),(608,222652312633348),(609,9076626847213997441172),(611,15385147558008749203476),(612,563000534983155732),(615,1445689568937812006),(619,3547409),(620,213858904293420),(623,2287643989510319243286),(628,3547421),(637,3481897),(639,3547433),(641,222657145061452),(642,217707194990636),(644,222105241501740),(646,224307217989731),(651,3547445),(652,2548009),(657,3547447),(663,3547457),(664,3252551),(666,3689754181594427990020),(670,217709342736460),(672,231455385731122),(678,69825162952724),(680,27716730902),(684,8523849798),(686,31435871654545605177688086),(688,126034354072493372836585513),(690,563005482785480745),(694,414375150210121760),(695,3449189),(698,8449437547607555735699),(702,3481957),(704,272378244514577812723161440294),(706,3481959),(710,2287666511357552230422),(713,9335097462319832473769),(717,33249445004553216239992870),(718,3481969),(719,27984953364),(720,267426484283635801780595769380),(723,9408979013656687059101),(727,27381153873),(728,92918531563652),(730,15301681193),(735,1148553160883421371),(736,11437229051169969717255),(757,22952075343),(758,6936804533563372576901),(759,4686035996356855111709),(760,6383316631413488566420),(763,3383639),(764,3383607),(765,3416445),(766,4612172457770047995936),(767,4612235516961863991328),(769,86322065752196),(771,3383679),(773,6936791011218812985484),(775,51683220701204),(776,3121473),(777,51683220783126),(778,1237124),(779,12416622632),(782,1148519072331514006),(783,1148519072331612310),(784,3416405),(786,51683221094432),(787,3514721),(788,423388946534629408),(789,176477925146656),(791,3449175),(792,3449173),(793,12415565864),(794,1153061709319864508),(795,1720444884831944759),(796,139103053660317),(797,855770251199168654),(798,140202699505868),(799,999885439275024526),(800,1860020734655873062),(801,193520221134880),(802,13614192579538177507398),(803,170978219261984),(804,3320765255823988736044),(805,846777897163399315),(806,208915598639163),(807,12819292332),(808,8523259933),(809,1044949476047913029),(811,3416373),(812,12416524342),(816,186929124647037),(817,3837377684774584614932),(819,1148544913472086185),(821,3726512548006781517844),(822,3514709),(823,14020966716625668907040),(824,3383655),(825,229256563826765),(826,5172588922931659683369712834707592),(827,15237506058024618049606),(830,1396185707164614694),(831,226503556562976),(836,38387896201690914952200230),(838,563001634024849437),(839,4612235509265148117024),(840,1387141674270367780),(841,4612176960270029594628),(842,1139511872942579869),(843,22952271942),(845,1396149973036736550),(846,139100905914525),(850,31435797966658399222759456),(852,8523224525002711048342),(853,1396185707164639270),(855,423388946668945440),(857,69825162952736),(858,140204578291884),(864,170427993604115),(867,68723033915421),(870,51683220783124),(871,4058752121160251867168),(872,3984965144865413660704),(873,1333121018595975206),(874,828761849185280148),(876,9335097462319832473764),(879,23623360541),(880,315282213841453078),(881,1148555359906676919),(883,1396146124611698710),(885,176477790928928),(887,1441184868859117585),(888,1022420481855627428),(891,210015244754999),(893,6247229773136280542346897200160788),(894,71637267518359673010102420),(895,13503584176538181550119),(900,66497856833787026402869393),(901,3837386691973973590038),(906,9445881521099733065791),(907,4021845121114304888878),(911,9335115471767049961629),(912,9445881518899099713708),(915,81073589989720068),(916,1400689310483333182),(919,1130504673687797908),(920,3763487110841554223108),(921,27985027140),(924,1396172513025081391),(927,1720444883556876350),(929,8449491592453157101716),(930,3689691126247949647876),(933,27716534294),(936,68726255165481),(940,1148545463832297679),(942,3763541157889266212870),(945,2287666511357552099350),(947,1396185707164639254),(948,1720444884026638391),(949,1878068121399910453),(950,623991905946860888497117528197),(952,138554371571901),(953,1657385142991847465),(954,1711436585126035509),(955,1062977070777794597),(956,1148518522240155798),(958,633901773084911518938060529812),(959,6287802009404685512048074960191492),(962,188025012019279),(964,572025879401316384),(965,224853684822022),(966,27985420356),(968,828750302433935505),(969,51509613221243524374070328495995764740),(971,1468229559052197894),(976,9335097462319832539309),(977,22818037780),(978,815244451354149009),(979,1148555359436914863),(980,828755250907365524),(981,23622950944),(983,1337602078235050020),(986,2029376050683380408324),(987,1657381842846081063),(990,10537312390),(991,30829305680793252013326340),(992,188023401013255),(995,6107168788),(997,1071983716921057446),(998,8744747577974843482260),(999,1918587497101152796676),(1000,26575888460),(1003,188022797033491),(1004,22952861790),(1005,97318457409577),(1006,1387207095547764772),(1008,33551491928951996283306028),(1009,143617668984422448746939432964),(1010,1837662168322621472),(1015,93089501958331363368271878),(1018,1787959290179502084),(1021,1787958190533656582),(1022,250081419057316350360830394372),(1023,807226369962101599172454383657),(1024,1842002485707948036),(1025,631425893006340758388262281364),(1027,1387164214124453908),(1029,631424986976103888759909777558),(1030,139100503318685),(1031,255042851727954552451835961383),(1033,319785261900906500),(1034,319785263914213397),(1035,7305658333200229924999),(1037,1148519072331563177),(1038,1153061707239063735),(1040,59243416400319521383055493),(1041,114859316620739711664037924),(1042,222105442885678),(1043,8818579617206003564694),(1044,9445881505701604622486),(1045,1153061708313116847),(1049,10804756496),(1054,27716804687),(1058,8191345248616529952915),(1059,1387164214124494893),(1062,7674633752568625463432),(1063,139654017171535),(1064,999887088273965119),(1065,828755250907349127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2745328,get4 s2745328 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2745328 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xbd422c84290dc5 0x5de239837f0702 0x7e412880c10c1d 0xd2406a806b0c42) (w 0x34437e40c18252 0x3240b784910232 0x1cc42640d58232 0x5be2ec805f0682)) (q (w 0x19ac3d3811708b2 0x464239825b0d3a 0xa8c0bb80d483d7 0x1f5c12640d588e6) (w 0xe641c5807883ef 0x17dc313852b03ee 0xdac28785150cae 0x7d41c4806b0426))) (q (q (w 0x4a40f580d50bc2 0x79c0ac85db0bc6 0x51206ac5df0bba 0x103c30a84590f4e) (w 0x11cc24880230822 0xfcc1d687590c72 0xa1401240238232 0x4c012c0230912)) (q (w 0x176c06a83ad07e6 0x177c2ee81e702b2 0x35620d87e08027 0x55440786770065) (w 0x99c12e80d50b02 0xb0c0f387c70cd6 0x4a41d48663057e 0x1dcc40786448067)))) (q (q (q (w 0x99c12e80d50b02 0x1dca0a2c3a903ce 0x16741a986d307a6 0x143c28985f709f6) (w 0xdac1ce8145042a 0x198c15f819d0182 0x1b8a060c1290752 0x3041c28145904e)) (q (w 0xa8c08c80c90066 0x17840f381590bb6 0x177c2ee85e5033a 0x192441e85968067) (w 0x3541fd81bd0872 0x99c12e8491006e 0x17ac37d403784b6 0x14ac2fb86570b3e))) (q (q (w 0x3063e382bb0a52 0x17840fa80050005 0xda41b880c1006e 0x178c0ac85db0d9a) (w 0x3240a240038f8e 0x15a403c40378546 0x17840fa805b0a56 0xc1c2838b006e)) (q (w 0x5642ed87c70232 0x17942ef85dd03ce 0x11cc07680130066 0xd0403983148007) (w 0x16e20782c70702 0x146c03e8851050d 0x34c00d87bd0a56 0x5402e80bb017a))))) (q (q (q (q (w 0x81400283690732 0x178412381f502a6 0x17c02d8459006e 0xc08981170bb2) (w 0x17740f381590bb6 0xcc2f185e50bbe 0x17a423980ed0026 0x4e0bb88028007)) (q (w 0x14ac3bc86570fb9 0x96c34e82bb02d6 0x79c08c80c90026 0xebc05385db013e) (w 0x242019c5e10252 0x1fc07984590682 0x76c34e84a30f4e 0x17c06481770026))) (q (q (w 0xcc08981170bb2 0x11cc1d781bb0bc2 0x29c2ed809f0bd2 0x18e401280148027) (w 0x178c1d683f30eb2 0x176c2f485dd0026 0x200a009c5df014e 0xd141d040158c72)) (q (w 0x14ac29685610c4e 0x45c0b740258576 0x5412d869d004a 0xdc1c2839508b2) (w 0x27c23981e70232 0x17941f680a70bb6 0x17a40dd85e1075e 0x45c31582ba802b)))) (q (q (q (w 0x176412d833d004b 0x18e4207805b0922 0x11cc1c2839508b2 0x5e428c877e8067) (w 0x54c0fa820d04ce 0x1dfc091820e81db 0x14a429585f90cae 0x1eba079c15303ea)) (q (w 0x11c282817d0246 0xacc08b828b051e 0x134407680f30576 0x54c00284bb096a) (w 0xcc01b404783ea 0x11c2f084730232 0x17941f680150bc6 0x17a42ee81e70026))) (q (q (w 0x29c2ed80a30152 0x6d2001c5df0006 0x96c133825d04c2 0xda41b8836b03f6) (w 0x4e0f381290452 0x5616b833f0ca5 0x6bc016815b046d 0x3a2016c461075a)) (q (w 0x4841ee86d9085a 0xda431c822905ae 0x12c408c80c9005a 0xeb432885db092a) (w 0x1342f0846107e6 0x79c1e580130bc6 0x67a009c4950962 0x17dc2ce839d0f0a)))))) (q (q (q (q (q (w 0xdac28785130182 0x53c12587ef06e2 0x26406b818d0526 0x4c2f283ed0832) (w 0x17740f3847d071a 0xf02009c0030bbe 0x43c208823305ca 0x5ac197833101d2)) (q (w 0x18e416b83e307ba 0xeb423080c9005a 0x642016c11907e6 0xa44071808b0176) (w 0x46401685e1048e 0xe3405385db013e 0xac2f184950962 0x177c00185dd0026))) (q (q (w 0x35c07b81268057 0x17941f68419008e 0x17740f3838d0056 0x4c05180a90006) (w 0x7fc14d40038bbe 0xae11f86a88027 0x362016c2431035 0x1840984037848a)) (q (w 0x13622a8366808f 0x132030c0ad1089 0x9b4020404d854a 0x1eac00882f28083) (w 0x15a4360817902fa 0x1524310852309fe 0x54c1a487c70aa6 0x1b040d5409987da)))) (q (q (q (w 0x17dc338809b0afa 0x15242a7852309fe 0x26e1d481530aa6 0x4ac331814d0ff9) (w 0x110c220846d0cfa 0x181c12a81d48183 0x14a405f80bd0bee 0x35e14882b3069a)) (q (w 0xbc1db82eb03c1 0x38c05f838d003a 0x6c0848212803b 0x157c2ab85170c42) (w 0xbe06f80308037 0xc622484550479 0x164c2f283e90bc5 0x187c30e845702ce))) (q (q (w 0x176c32885e9005a 0x41f385df0532 0xb606480030486 0xa3c32b88070a11) (w 0x76c0ab828b011e 0xd4c16a83170c72 0x742f483cb0232 0xf9c1d780d102ea)) (q (w 0x400d82a10bb6 0x14dc26081f50006 0xe2405f80bd0972 0x23e2ef802d0bc2) (w 0x153c08b8069060d 0x65c1a4834f0332 0xc3c2d782bf07fe 0xe1c3e886670766))))) (q (q (q (q (w 0x134c04783850716 0x2f425a82550976 0xa842ed8119017e 0x5d400e85e90712) (w 0x401685e10bbe 0x159c0ae40698006 0xa2c14785f7037e 0x1ee0fa807b06aa)) (q (w 0xedc035836908dd 0xe1c33383430d3a 0x1ec047c3850716 0x7d400380d100d2) (w 0xebc15085db0232 0x5d400e85e908e6 0x401685e10bbe 0x2cc04740078006))) (q (q (w 0x1c05d861500f6 0xa842ed811903ea 0x742f48473075e 0xb42f085df02ea) (w 0x1792003c0030002 0xc000800707d2 0x52c1e680f0800f 0x1a5c355849b059a)) (q (w 0x3bc00d851b0b9a 0xe3414881f507ce 0x5d407180bd017e 0x3fc1e0401b8002) (w 0x18e407e401d881e 0x16fc30a84290166 0x9f400e84590766 0x11742c9802f034a)))) (q (q (q (w 0x762398119075a 0xaa415587c700f1 0xecc28b81850422 0x1ac22c85530242) (w 0xf9c1b483810692 0xa842ed81f50002 0xcc02d8216805f 0x20c005403388b2)) (q (w 0x112c044859300d3 0x43c21884af00d7 0x1841d981d70512 0x18c2398119005e) (w 0x17ac2b4851b0a56 0x7d400280ef0aae 0xf9c00e85e502ea 0x6c2f480330002))) (q (q (w 0x176c00385e30006 0x177c01685e10542 0x8ac1e68356805f 0x146c2ab802f0176) (w 0x1794002817501de 0x178c00d85e9003a 0xf9c15085db000e 0x177c0fa80030002)) (q (w 0x3ea003c02d0bc2 0x6e00083e70192 0x2034016c29f0bb5 0xbe2f085e9000e) (w 0x1e620f84190e61 0x181c2be80c10c6d 0x15242a782c30a46 0xd2418b87310aa6))))))) (q (q (q (q (q (q (w 0x1df41b486390a9a 0x176c41980b50506 0xa7c04580bd017e 0x12c41c680e3031a) (w 0xfbc1d78291000e 0x1ee2ee802f0bd2 0xa0c2f6864b00a1 0xfa42f2802d00a3)) (q (w 0x1ec000824507ce 0xb62f48007075e 0x89c17a80150695 0x1794246805b07e6) (w 0x12c414f818d0bb6 0xe3404585d900be 0xb42f180370bba 0x17a40178291000e))) (q (q (w 0x17840d88006802b 0x10a4199402d802a 0x18e4166802f872a 0x176c2ec83530b4e) (w 0x45408b85f70bca 0xd2436685490136 0xebc0f38015000e 0x169c2ed407b87de)) (q (w 0x1ec041c36906ea 0x1ee1d78015000e 0x5f40bc80110e4d 0x17940a983ed0023) (w 0xa0c01980570046 0x45408b84ff0bb6 0xd2436685530226 0xa94088402383ce)))) (q (q (q (w 0x104417a8161010e 0xecc030831301be 0xcc08080fd0922 0x176c05a82830232) (w 0x186239836906ea 0xa7410080e104b1 0x1e9c1408197010f 0x1e840e9845905ea)) (q (w 0xfb42f283ad0eb2 0xbd2044c47307ce 0x74c1408197010e 0xeb43d387590f42) (w 0x18fa043c47307e6 0x18e4040833f01ea 0x8a047c05f0232 0x1c03d85e300c2))) (q (q (w 0x2fc05e80bb0bba 0x792011c015005a 0x10a42ec84af0512 0x11cc2d38639011e) (w 0xa2c02040c188ba 0x454020c2b90576 0x14bc2f280c10bb6 0x79c2a986210136)) (q (w 0xd22060c3ef075e 0x1c1d780c10106 0x13fc0084083802a 0xd2404c8553022e) (w 0x1794008c15303ce 0x178c0308089010e 0xe141c583870106 0xb405e80bf0046))))) (q (q (q (q (w 0x177400a80070176 0x103c02681608047 0x50c24887cd043e 0x18541418119016a) (w 0xda41ba80610bb6 0x178c307804d88e6 0x18600a800700f6 0x176203dc3ed02f1)) (q (w 0x12bc199828904f6 0x179422e842905ae 0xd242a9809b0a5e 0x1c2d383690c72) (w 0xebc0f3801508e6 0x14bc020408387de 0xdd41a485530c42 0x79c04185db022a))) (q (q (w 0x1b043e080108083 0x154c2a485230bee 0x21c2f281530692 0x1042f18089009a) (w 0x1841c2838b070e 0x8c2ee8015000e 0xb6440b4011805a 0xcf400585d902d2)) (q (w 0x95c1d280af016e 0x188433385690502 0x17943668349070a 0x176c1f4811506ea) (w 0x18c01b86950bc6 0x40ba80bb0c2e 0x176a011c007002a 0x185c30783750d2a)))) (q (q (q (w 0x44011800702ea 0x2c014875c805b 0x2bc05b83570f56 0xa0412b85f70ad2) (w 0xd243d385490c42 0xfa408a83750bca 0xdc34a85e30bb6 0x40ba84730c2e)) (q (w 0x440118007002a 0xb41c3838b070a 0x4606f810a800f 0xc3c2d786a505e1) (w 0x1b4427f8132802b 0x1f92011c4ef0ae2 0x184c2fb836b0ace 0xe1c00a402986aa))) (q (q (w 0x1c2a00ac0290716 0x26c1a382bf0622 0xa61f681530752 0xae2016c283028d) (w 0x204c309403781ce 0x28408a83750d66 0x88c40685db014a 0x13e2020c38d000e)) (q (w 0x3c1b48061854e 0x176c3e7802d0586 0x16d42ec82b1023a 0x27c2f181e70116) (w 0xd3405f820b000e 0x1042f0838d0522 0xb62ee85e90006 0x14bc12f81d9006d)))))) (q (q (q (q (q (w 0xdd426085710d5e 0xe3405286df022a 0x41c02286028107 0x7bc0e381c506ca) (w 0xcfc048809300e2 0x17c02d82f50102 0x22c24685d90232 0x176c3e7800d0962)) (q (w 0x25c05f802d0106 0x1784148834d0176 0xe34001820b0082 0x3600385dd0bd2) (w 0x20aa016c1b10005 0x9ea020c16108b2 0x11608b833d0dd6 0x1c407c8105011d))) (q (q (w 0x12bc14480450bb2 0x11743d3842902c2 0xda408c828308e6 0x126202dc639072a) (w 0x166a041c395054a 0x18d425283fb082e 0x33c087408988e6 0x22e1ca84af0662)) (q (w 0x15742ec82cd0665 0x22c14484a1008a 0x20c0b0813f0112 0xe5408c828308e6) (w 0xe1c0c140898bca 0x17e42fb85510d82 0x87c090817909ee 0xafc3da8089089e)))) (q (q (q (w 0xea404d83470032 0x18e402d85e502a6 0x178c10585a706d2 0xc14180e50bc2) (w 0x16d40f38007013e 0x16e2ee800d005a 0x189c19687ab0fa1 0x22627b84fd0bee)) (q (w 0x5fc11280450e4d 0x1892045c1e702f2 0x95429d87970fa2 0xa3c38b408f8976) (w 0x168c11684390516 0x25e27b84ff0bf2 0x1ffc0bc82090dc1 0xe1c3e88531012e))) (q (q (w 0x23c05f81510c26 0x79c3678339066e 0x1bfc191832c811f 0x14b40be85f70c4e) (w 0x11415c87270a52 0x22404581250196 0x130412a85910a76 0x2260f380bf0976)) (q (w 0x544257828909bd 0x543098255070a 0x117404784170112 0x560f384950796) (w 0x9b429780cb006d 0x1f441d086290ae2 0xde08a84bb0982 0x2fc30983870051))))) (q (q (q (q (w 0x26c1a382bf006e 0xdd408a80a1014a 0xe143d3402983ce 0x5412d82810c52) (w 0x79c2da80290bca 0x294050811506ea 0xb42f0805b0bb6 0x11cc003809f0bc6)) (q (w 0x562ee800d0006 0x7fc00986d50475 0xcc04340138482 0xa600a800d0006) (w 0xe843da81df0ae1 0x184007402d8c26 0x7ba007c7b50032 0x24404980710396))) (q (q (w 0xcd419e85d900be 0xfb420b84310d9e 0x191a00cc5dd0bca 0x7cc257822b0512) (w 0x1f04055405b889e 0x17e42fb86270d82 0x13e427b84fd0c42 0x16c10f812102f2)) (q (w 0xe2c1c3800f0032 0x394105809f005a 0xfb40a981e70232 0x8ba007c5dd0bca) (w 0x1dc00cc0710102 0xb240a18820805b 0xa9403f810f0c2a 0x176402f802d02c2)))) (q (q (q (w 0x11cc019800f022e 0x4c2f081190506 0x134003809f0006 0x3400180150052) (w 0xfcc0e98458801f 0x8a014c3ad010e 0xdc26087ab0672 0x45405080a503ce)) (q (w 0x1114385402386ea 0x8c05f800505a6 0xa42f2815307da 0x4c2f0800f0bb6) (w 0x82c2ee8015075e 0x34003809f0006 0x3616b802e8007 0x35c29582bf0e65))) (q (q (w 0x3e148838d0566 0xa4421287290e71 0x1cc442783e08027 0x1a6c34b814b059a) (w 0x17542e785230c5e 0x12540de84210936 0x20940cd4015871a 0x4e39f80130baa)) (q (w 0x15d401082c90b61 0x96c23740218e86 0xe8c2b8852f0576 0x176408b833d03d2) (w 0x1c7a011c381008e 0x10a403b86390826 0x11643d384af0d3a 0xc0ab82890046)))))))) (q (q (q (q (q (q (q (w 0x464062845d08e6 0x27c05385db03ea 0x1bf438f4023800e 0xa634e863900ee) (w 0xa240a584cf04f5 0xccc25783e10bb2 0x1e9c014842905ae 0xf9c04f8023070a)) (q (w 0x176c08c80030002 0x11742398007014e 0xc00083e7003a 0x1c2ef80a70bb6) (w 0x4640678056803b 0xc3c02285d88047 0x1a740cb838b005a 0x27c14482a5031e))) (q (q (w 0x176c08c800300c6 0x1aa014c007014e 0x42c087880b01b6 0x8c06783b30052) (w 0xfa43c585e30066 0x11cc00e85e5000a 0x464121800107ce 0x176c001865903ea)) (q (w 0x8e00385df014e 0x1a24007846d0595 0x543df83f1104a 0xe340fa83e70796) (w 0x38c05f84c10522 0x17941f48012801f 0x1e2c2608589001e 0xe340718291017e)))) (q (q (q (w 0x19640fa80230bd2 0x28c001800102ea 0x3e00385df0152 0x4e04f80bb0109) (w 0xa6429187670bc1 0xe3400983550abe 0x19d42f240138bd2 0x178c3d483e9023e)) (q (w 0xf9c04f801b0192 0x18c05385db0002 0x185200ac003000e 0x178c3d48853007e) (w 0x742f283e90232 0x404f80150bc2 0x177c05385db0006 0x176c0078013000e))) (q (q (w 0xf9c00385df014e 0x185a007c0030002 0x86a009c00302ea 0x1440b1842b0f96) (w 0x5601082b70506 0xac03c87690bc1 0x159c05d80350c0e 0xe3436f86b30c26)) (q (w 0x6e1ba81150bd2 0xc840f480490119 0x135c2ec84d1066e 0x15c43d284b50e62) (w 0xe8431280bb006a 0x95a00ec1750c26 0x741c287a70502 0x4541ba801b08e6))))) (q (q (q (q (w 0x542ed80a50142 0x842f183e90bca 0x1c04f800f0026 0x6001800107ce) (w 0x1e4a001c081021d 0x1e0fa81290246 0x1702007c07d0121 0x78c0654013817e)) (q (w 0x200200ac2bb056a 0xd43ae401b8fae 0x130a00ec35306aa 0x2f43fa40218482) (w 0x140c41280148047 0x45408b85d6802b 0xc241b183828053 0xae04a810101f2))) (q (q (w 0x83a016c14d0fc5 0x7d42918517000e 0xbe065858c800f 0x120a019c0a30ff5) (w 0xd04174403586de 0x3e025800e806f 0x1bba01fc5fb1045 0x195c01f4047822e)) (q (w 0x54c1d485a0807f 0x12e0a986e68093 0xb2026c1e700f5 0xdcc366402d84c6) (w 0x15e3b883c880a3 0x3a02dc219095d 0x2e4013400f8682 0x2c405c800a804f)))) (q (q (q (w 0x179c36385da80c3 0x70417e864880d7 0x193415d82b5090a 0xfac02440778cde) (w 0xfc1fd87768093 0x17ec15e83450eea 0x5ec1a4407984d6 0xf7a03dc37b068e)) (q (w 0x117422886b5038a 0x2060c9819480fb 0x2161f982c90789 0x42007c073001d) (w 0xda008c3930232 0x37c02d4037858e 0xe4c254405b88f2 0xde42b6408788f2))) (q (q (w 0x12ca044c11504e2 0x1dc1d2408b88e6 0x136203bc37904e2 0x45403b408d851e) (w 0x86226802080ef 0x142007c11b001d 0xe411a4051871a 0x6dc0dc40398076)) (q (w 0x17fa01dc5f10786 0x179a047c467070e 0x92049c0010f46 0x5c260402583d2) (w 0x84442380cb017e 0x1a6c11586c1041e 0x25e0fa85230a2e 0x1884071803d0f45)))))) (q (q (q (q (q (w 0x1bdc1c885cd04d6 0x9cc016409986e6 0xa94086402d841e 0x1c40b0409b80fe) (w 0x8aa052c09b01f2 0x7d42918517005a 0x1360a9804c805b 0xe7a046c28b0119)) (q (w 0xa053c3370716 0x2d42ef4003872a 0x2c613584c88157 0x2d619c84030bf9) (w 0x1a3a05cc2030bbd 0x17f205ec46706da 0x21a060c4090676 0x154c1a440878546))) (q (q (w 0x31427480ea818b 0x9fc2ef40cf86fa 0x35e09a85de81a3 0x177a06cc21d0bbd) (w 0x87c2ef40e18436 0x39e11085de81c7 0x177a074c60b0bbd 0x2dc2ef40af815e)) (q (w 0x3ae09c85de816f 0x177a076c2410bbd 0x4ec2ef40ef83fe 0x3ce0a085de81e3) (w 0x91a07ac1430bbd 0x9e42ef40f78416 0x3f60d885de81f7 0x177a07fc6d50bbd)))) (q (q (q (w 0x1bc42ef41018cc2 0x41e0e685de820b 0x177a084c1610bbd 0x1042ef410d8386) (w 0x4460d085de8083 0x177a013c0270bbd 0x1cbc2ef406180c2 0x8601085de823f)) (q (w 0x212052c0a50bbd 0x2cc4104085875a 0x12bc04584aa8167 0x1c24084408b88ba) (w 0x26c07d412381f6 0xddc05a409b814a 0x2d600085e6814b 0x40a092c44f01b1))) (q (q (w 0x1e43c6408d811a 0xbd203cc3730162 0x3cc0714103867e 0x26604c80b4824f) (w 0x1ee05a862100f5 0x1dd43c683b9007d 0x4a62fd837304d6 0x177201ac4670069)) (q (w 0x3c42ee412b8316 0x2bc05c80d881e3 0x366063812e815f 0x193a097c1870bb9) (w 0xe6077803901fe 0x494083810d0051 0x2dc0698053003e 0x7e06480ed0226))))) (q (q (q (q (w 0x3fe08a80ab0bb5 0x44c069805f0051 0xa607680c901fe 0xa401c809d0015) (w 0x44c07f80d30042 0x7e00f80c901da 0x2d2010c45f010d 0x33404e40298ab2)) (q (w 0x14602880b48073 0x16a029c0530165 0xdb4047405b8726 0x9619e8024810f) (w 0x48a047c11b0135 0x7d4017409b8236 0x2760f685dc805f 0x1772059c0d70bb9))) (q (q (w 0xfdc2ee40cd87f2 0x18e03185dc81af 0x177202cc0590bb9 0x3ac2ee405580aa) (w 0x3fe12185dc81d7 0x1772083c1630bb9 0x4dc2ee411382d2 0x4c609e85dc8247)) (q (w 0x1772099c1650bb9 0x5d40b841358312 0x3de0ba80f6826f 0x4e604c82710721) (w 0x1bc04e80550129 0x1be099800a80ab 0x22e152842b0115 0x1db2099c3730ee9)))) (q (q (q (w 0xba09dc1310592 0x100c29e85030046 0x9ac241848508ce 0x2dc07580e6805f) (w 0x4ac0b9812e816f 0x36c06e806881cf 0xef2034c10b021e 0x4aa06dc40b025a)) (q (w 0x23206ec1ad0366 0x2cc0864017802e 0x2ce16883d4811b 0x236319808d0211) (w 0x8d40c080ad00dd 0x3fc15180c901a6 0xbd2037c11900c6 0x4608e80110006))) (q (q (w 0xeea056c0cd0275 0x18843d1410b857e 0x4bc02180e6821b 0x1d1420d80b28087) (w 0x120c20186930882 0xdcc3c68035090a 0x4c404240b38bf6 0x1c404e8094810b)) (q (w 0x44c005410f8236 0x2e406881268227 0xb6408480610016 0x11741ef83e30856) (w 0x1861d683f30222 0x180a05cc3770c85 0x6a40d380f91042 0x25404881c90fb6))))))) (q (q (q (q (q (q (w 0xc31e882881a3 0xc2c029800a8007 0x72407d809b01d2 0x1cc00780950122) (w 0x14e02f81190156 0x23e1c980df011d 0x3a60e481a70fb5 0x1a2008c0c90021)) (q (w 0x1b60368071040e 0x1aa038c0590159 0x1e42f1406b83ea 0x5c15a40ad8252) (w 0x15a429784c7007e 0x9ac20283a50ae2 0x19240cc8720802f 0x11741c2838b0116))) (q (q (w 0x42c06d8648807f 0xfa41d4824f060a 0xc742f4408b8ce2 0x161405940db86e6) (w 0xfb4025851b0a3e 0x132405480a30aca 0x146c009404b86e6 0x1f4429a80330f1a)) (q (w 0x7d41b984c90152 0xb2009c38b070e 0x171c164876d0242 0x100c06984850c2a) (w 0x27c05180a907e6 0x13242f285e30026 0xdcc23e804b0aca 0x1c234876a8027)))) (q (q (q (w 0x2a42af85570a1a 0x15943c5814d0146 0x174307804b06aa 0x1e1b981f502be) (w 0xa4405a85ef0131 0x2c2016c5e9071a 0x9ac1b980db102a 0xb42f480b50052)) (q (w 0x4541bc86248053 0xce05c8014805b 0x192406584690291 0x1844017404b8a06) (w 0x52017c26b0576 0x33419c80790a56 0x7741c385e3002e 0x2a4202838b005e))) (q (q (w 0x178405a83730162 0x14ac2b48032802b 0xbc0ee80150252 0x2c405483870716) (w 0x2d41b985e1080a 0x7740118504802b 0x1a3c314861308d2 0x79c0174017880a)) (q (w 0x101400b838b002a 0x178405880a904d6 0x15a00ac0b506e6 0x48c015834105c2) (w 0x20a4036809d021e 0x46406680710c2a 0x1edc01f401780be 0xed41db85e5049e))))) (q (q (q (q (w 0x1a441a3808b057e 0x145c04b86310ade 0x4cc2e385bd0b86 0xa409483fd0b32) (w 0x178405a837304d6 0xe2c1c380010966 0x1e42015c0150736 0x3dc009802f8176)) (q (w 0xe1401585e3002e 0x2c404f826b0052 0x1ac05a83730232 0x45c2ec805f0bc2) (w 0x4e00084b3002a 0x2b401b85570fb1 0xa400b80cd08b2 0xdcc058809f00d6))) (q (q (w 0x176402f85e1016a 0x42598015022e 0x119c2a040178026 0x25c39885af07a2) (w 0x171c2e180bf0036 0xd541a980a7073e 0xff42ab85690266 0x28c13581f50252)) (q (w 0x2d41b980b10152 0x3dc01780068037 0x4c00d85e3002e 0x464058809f04d6) (w 0x403580b506e6 0x5408b85d90bc2 0x176401b82f4800f 0x10a41f983db009e)))) (q (q (q (w 0x14ac09b8039008e 0x74404f85db0bc6 0x9d43a8807b0012 0x118c23d80310162) (w 0x12ac25480ff08a6 0x12cc1358021103a 0x32400080b506e6 0xe141c3838b0546)) (q (w 0x26014800708be 0x342009c1150d19 0x1cc1a0800f058e 0x27c2ec805f0022) (w 0x1d4405880250bc6 0x176c151806f0232 0x2d41b9826b0026 0x1e00380290012))) (q (q (w 0x40a004c3870179 0x4141e1400f8682 0x4e3a5867e8023 0x2e005805901cd) (w 0x190200ac0070c65 0x52415a85290886 0x4e200bc11504e2 0x1da00dc0b506e6)) (q (w 0xcdc02540218b8a 0x5c0448405051e 0x2140894017822a 0x6a406e8010804b) (w 0x4600380f10256 0x7c408e80370005 0x10c0638011040e 0x4bc0e280250016)))))) (q (q (q (q (q (w 0x2bc06680630256 0x17a4319800701e2 0x425985e10036 0xf40494003800e) (w 0x13dc1c286210aa2 0x81c30a806909f2 0x48407980f5009a 0x2d41b9811901ca)) (q (w 0x1c543674011800e 0x113c08b833d008a 0x14c1c1402588aa 0x1764047809b001e) (w 0x2ac07d80e3004a 0x17ec01a4029800e 0x38c2b480d504b6 0x101436784030516))) (q (q (w 0x12f40228025074a 0x1c1b98117067a 0x185422c8068804b 0x1fc00784ad00a6) (w 0xa9401285d9011e 0x400880290326 0xdcc08c80ab03ce 0x68a008c007016a)) (q (w 0xa41e183c50326 0x1f641ee40258966 0x13dc21583850bee 0x3cc0bc81091052) (w 0x52c30a80250242 0x11741f980610222 0x46400885e5075a 0x425980b506e6)))) (q (q (q (w 0x12a008c00703ce 0x2419b8017029a 0x9c40448405014a 0xea00bc1e7022a) (w 0xc3417a841501be 0x18ea012c3c3078a 0x81c0e7816d0c06 0x185401280f30212)) (q (w 0xeb403087590222 0x441f383ed0bca 0x1c08c80ab0002 0x17a400180170bb6) (w 0x178405a83730036 0x4600380e08007 0x3f2012c00701dd 0x1c0804029800e))) (q (q (w 0xbe00380408057 0x47a013c007004d 0x1c0764031800e 0xd600380aa8067) (w 0x3aa01bc0070249 0x1c00f4039800e 0xee00380b6803f 0x14a01ec0070119)) (q (w 0x1c047403f800e 0x27c12d8010800f 0xe3402883730d1e 0x2d42328003004a) (w 0x460018033003e 0x44012c0290bd1 0x19c06740038006 0x7c3c4401184ee))))) (q (q (q (q (w 0xc2f1401f8bc2 0xcc1fe801e8067 0x6e1c680b50036 0x20c02d8075004d) (w 0x2c018803705c6 0xa9430a80c30072 0x46401e80d901a6 0x18c00a85e9006a)) (q (w 0xe4073400b8036 0x7e00a80c70c2a 0x14bc1c585690041 0x314366810d0cda) (w 0x241b9809f0056 0xb2010c271022a 0x32a013c38b059e 0x7f405087630022))) (q (q (w 0x17ec137401184e2 0x142ab80cb0886 0xc4425d83570026 0x140c29e80230022) (w 0x241b980650182 0x160138271022a 0x12cc004c0550e41 0xb9c1c28081006e)) (q (w 0x7c309803b0072 0x4743c880bb0c2a 0x45401080050bb2 0x11f41b9800b0bb6) (w 0x17a41e58033016a 0x6c03180150bc2 0x1400d8024800b 0x1eac3398568800b)))) (q (q (q (w 0x4d403e84a68017 0x64c2158107054a 0x2430a401188ba 0xac08e8791070a) (w 0x17dc31885d9003a 0x170c19a8337067a 0x21c24285fd0b7a 0x176c08a82710016)) (q (w 0x12cc1fe8011007a 0x41b980d700c6 0x11742f18015016a 0x6c2f480050bca) (w 0xc2da80058006 0x2e00d85e88013 0xfc017801905e9 0x1242cd8121082e))) (q (q (w 0x17c2f183a902a6 0x1401a8007001e 0x3a404840118006 0xbd401f8073012a) (w 0x3c00885e5001a 0x20cc01a805f000e 0x5c25e85db0bb2 0x178c25981e707fa)) (w 0x178405a83730002 0x2400180050016 0xb0052 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h32 h41 h44 h56 h58 h59 h64 h76 h79 h100 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u42 := (R (R (R Z4121 u60 60) u106 106) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u48 := (R (R (R Z4138 u60 60) u112 112) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2745328 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1268 121),(R u56 Z2766 56),(R u1 Z3 1)⟩,⟨(R u79 Z335 79),Z1544,(R (R Z3180 u58 58) u64 64),(R u79 Z335 79)⟩,⟨Z723,(R u37 Z1911 37),Z3517,Z723⟩,⟨Z1020,Z2375,Z3784,Z1020⟩⟩,⟨⟨(R u65 Z66 65),(R Z1340 u122 122),(R u56 Z2815 56),(R u65 Z66 65)⟩,⟨(R u42 Z466 42),Z1597,Z3246,(R u42 Z466 42)⟩,⟨Z883,(R u37 Z1971 37),Z3578,Z883⟩,⟨(R u21 Z1083 21),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3831,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u76 Z1423 76),(R u57 Z2923 57),(R u65 Z128 65)⟩,⟨(R (R Z533 u12 12) u15 15),(R u42 Z1730 42),Z3325,(R (R Z533 u12 12) u15 15)⟩,⟨Z927,(R u100 Z2050 100),Z3668,Z927⟩,⟨(R u21 Z1131 21),(R Z2588 u122 122),Z3875,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z186 100),(R u32 Z1504 32),(R u121 Z3040 121),(R u100 Z186 100)⟩,⟨(R u79 Z660 79),(R u108 (R u100 Z1855 100) 108),Z3441,(R u79 Z660 79)⟩,⟨Z968,(R Z2299 u41 41),Z3733,Z968⟩,⟨Z1194,Z2643,(R (R Z4062 u60 60) u124 124),Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1282 u81 81),Z2770,(R u65 Z25 65)⟩,⟨(R Z349 u69 69),Z1553,Z3199,(R Z349 u69 69)⟩,⟨(R u79 Z772 79),(R u101 Z1933 101),Z3524,(R u79 Z772 79)⟩,⟨Z1040,(R u48 Z2385 48),Z3800,Z1040⟩⟩,⟨⟨Z88,(R (R Z1364 u28 28) u59 59),Z2849,Z88⟩,⟨(R u42 Z479 42),(R u32 Z1608 32),Z3260,(R u42 Z479 42)⟩,⟨Z898,(R u101 Z1988 101),Z3614,Z898⟩,⟨(R u85 Z1104 85),(R u57 Z2490 57),Z3837,(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z1447,(R u121 Z2935 121),(R (R Z165 u12 12) u36 36)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u100 Z1754 100),Z3333,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z934 u81 81),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3707,(R Z934 u81 81)⟩,⟨(R u85 Z1158 85),(R Z2593 u122 122),Z3880,(R u85 Z1158 85)⟩⟩,⟨⟨(R Z268 u5 5),(R u32 Z1512 32),(R u57 Z3112 57),(R Z268 u5 5)⟩,⟨Z694,(R u100 Z1867 100),Z3458,Z694⟩,⟨Z972,Z2329,Z3759,Z972⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u56 Z2648 56),(R (R Z4166 u60 60) u124 124),(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1311 u28 28) u58 58),Z2797,(R u1 Z38 1)⟩,⟨Z401,(R u32 Z1560 32),(R Z3209 u122 122),Z401⟩,⟨(R u79 Z776 79),(R u101 Z1940 101),Z3564,(R u79 Z776 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u43 Z2399 43),Z3821,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z100 1),Z1369,(R (R Z2855 u117 117) u120 120),(R u1 Z100 1)⟩,⟨Z491,(R u32 (R Z1627 u28 28) 32),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z491⟩,⟨(R Z906 u17 17),(R u101 Z2000 101),Z3620,(R Z906 u17 17)⟩,⟨(R u85 Z1108 85),Z2547,Z3861,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1467 21),(R u121 Z2939 121),(R u100 Z177 100)⟩,⟨(R u108 (R u76 Z607 76) 108),Z1784,Z3351,(R u108 (R u76 Z607 76) 108)⟩,⟨Z944,(R u43 Z2188 43),Z3713,Z944⟩,⟨(R u85 Z1168 85),Z2610,Z3884,(R u85 Z1168 85)⟩⟩,⟨⟨Z287,(R u32 Z1516 32),(R Z3129 u53 53),Z287⟩,⟨Z704,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3500,Z704⟩,⟨(R Z985 u81 81),(R u48 (R u42 Z2340 42) 48),Z3764,(R Z985 u81 81)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z2671 u36 36) u60 60),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1336 u122 122),(R u56 Z2811 56),(R u1 Z44 1)⟩,⟨(R Z429 u41 41),(R u79 Z1591 79),(R (R Z3234 u59 59) u64 64),(R Z429 u41 41)⟩,⟨(R u79 (R u76 Z804 76) 79),(R u37 Z1959 37),Z3572,(R u79 (R u76 Z804 76) 79)⟩,⟨Z1076,(R u48 Z2439 48),Z3827,Z1076⟩⟩,⟨⟨(R u65 Z116 65),Z1391,(R (R u56 Z2881 56) u64 64),(R u65 Z116 65)⟩,⟨Z502,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3319,Z502⟩,⟨Z923,(R u56 (R u48 Z2025 48) 56),Z3645,Z923⟩,⟨(R u85 Z1112 85),Z2560,Z3871,(R u85 Z1112 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1496,(R u121 Z2944 121),(R u76 Z181 76)⟩,⟨(R (R Z644 u5 5) u15 15),(R u100 Z1801 100),Z3403,(R (R Z644 u5 5) u15 15)⟩,⟨Z956,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3719,Z956⟩,⟨(R u32 Z1187 32),(R Z2618 u59 59),(R (R Z3915 u60 60) u124 124),(R u32 Z1187 32)⟩⟩,⟨⟨(R Z298 u69 69),Z1532,(R u121 Z3143 121),(R Z298 u69 69)⟩,⟨Z718,(R u37 Z1906 37),Z3509,Z718⟩,⟨(R Z1011 u28 28),(R u48 Z2345 48),Z3776,(R Z1011 u28 28)⟩,⟨(R u57 Z1245 57),(R u100 Z2689 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1271 121),(R u56 Z2767 56),(R u1 Z5 1)⟩,⟨(R u79 Z343 79),Z1545,(R (R Z3181 u58 58) u64 64),(R u79 Z343 79)⟩,⟨(R u79 Z761 79),(R u37 Z1913 37),Z3519,(R u79 Z761 79)⟩,⟨Z1036,(R (R Z2376 u106 106) u112 112),Z3787,Z1036⟩⟩,⟨⟨(R u65 Z67 65),Z1341,Z2823,(R u65 Z67 65)⟩,⟨(R u42 Z469 42),(R u79 Z1598 79),Z3247,(R u42 Z469 42)⟩,⟨Z894,(R u37 Z1972 37),Z3579,Z894⟩,⟨(R u21 Z1086 21),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3832,(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u76 Z1428 76),(R u57 Z2925 57),(R u65 Z130 65)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u42 Z1732 42),Z3327,(R u79 (R u76 Z539 76) 79)⟩,⟨Z929,(R (R (R Z2112 u97 97) u106 106) u107 107),Z3670,Z929⟩,⟨(R u21 Z1142 21),(R Z2589 u122 122),Z3876,(R u21 Z1142 21)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1507,Z3105,(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z669 u69 69),(R u108 (R u100 Z1858 100) 108),Z3445,(R Z669 u69 69)⟩,⟨Z969,(R u101 Z2311 101),Z3735,Z969⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2644,(R (R Z4145 u60 60) u124 124),(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1288,Z2771,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z376,(R u32 Z1554 32),(R Z3205 u122 122),Z376⟩,⟨(R u79 Z773 79),(R u101 Z1936 101),Z3525,(R u79 Z773 79)⟩,⟨Z1041,(R u48 (R u43 Z2387 43) 48),Z3810,Z1041⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1365 u28 28) u59 59),Z2850,(R u1 Z90 1)⟩,⟨(R Z480 u12 12),(R u32 Z1609 32),Z3261,(R Z480 u12 12)⟩,⟨Z899,(R u101 Z1995 101),Z3615,Z899⟩,⟨(R u85 Z1105 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3839,(R u85 Z1105 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1449 21),(R u121 Z2936 121),(R u100 Z174 100)⟩,⟨(R u76 Z546 76),(R (R Z1763 u97 97) u106 106),Z3337,(R u76 Z546 76)⟩,⟨Z936,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3708,Z936⟩,⟨(R u85 Z1159 85),Z2594,Z3881,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z269 u5 5),(R u32 Z1513 32),(R u57 Z3117 57),(R Z269 u5 5)⟩,⟨Z697,(R u37 Z1873 37),Z3488,Z697⟩,⟨Z980,(R u48 (R u42 Z2330 42) 48),Z3761,Z980⟩,⟨Z1214,Z2651,Z1214,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1312 u28 28) u58 58),(R (R Z2802 u117 117) u120 120),(R u1 Z39 1)⟩,⟨Z404,(R u32 Z1562 32),(R Z3210 u122 122),Z404⟩,⟨Z777,(R u101 Z1941 101),Z3568,Z777⟩,⟨(R u85 Z1060 85),(R u79 Z2424 79),Z3823,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1372,(R (R Z2856 u117 117) u120 120),(R u1 Z102 1)⟩,⟨(R u76 Z496 76),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R u76 Z496 76)⟩,⟨(R Z908 u17 17),Z2009,Z3632,(R Z908 u17 17)⟩,⟨(R u85 Z1109 85),Z2548,Z3866,(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1475 85),(R u121 Z2940 121),(R u76 Z178 76)⟩,⟨(R u76 Z612 76),(R u43 Z1785 43),Z3372,(R u76 Z612 76)⟩,⟨Z945,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3715,Z945⟩,⟨(R u85 Z1169 85),Z2613,Z3885,(R u85 Z1169 85)⟩⟩,⟨⟨Z288,Z1518,(R u121 Z3132 121),Z288⟩,⟨Z705,(R u101 Z1889 101),Z3505,Z705⟩,⟨(R Z988 u81 81),(R u48 (R u42 Z2341 42) 48),Z3773,(R Z988 u81 81)⟩,⟨Z1235,(R u100 Z2676 100),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1337 u122 122),(R u56 Z2812 56),(R u1 Z45 1)⟩,⟨(R u65 Z449 65),Z1592,(R (R Z3236 u59 59) u64 64),(R u65 Z449 65)⟩,⟨(R u79 Z805 79),(R u37 Z1961 37),Z3574,(R u79 Z805 79)⟩,⟨(R u21 Z1077 21),(R u48 Z2444 48),Z3828,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1392,(R (R u56 Z2883 56) u64 64),(R u65 Z117 65)⟩,⟨Z512,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3321,Z512⟩,⟨Z924,(R u48 Z2026 48),Z3651,Z924⟩,⟨Z1128,(R Z2562 u58 58),Z3872,Z1128⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1500,(R (R u121 Z2945 121) u122 122),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u79 Z645 79),(R (R Z1817 u97 97) u107 107),Z3410,(R u79 Z645 79)⟩,⟨(R Z957 u17 17),Z2276,Z3721,(R Z957 u17 17)⟩,⟨Z1188,Z2639,(R (R Z3958 u60 60) u124 124),Z1188⟩⟩,⟨⟨Z300,Z1533,(R u121 Z3144 121),Z300⟩,⟨Z719,(R u37 Z1907 37),Z3512,Z719⟩,⟨(R Z1013 u28 28),(R u42 Z2346 42),Z3778,(R Z1013 u28 28)⟩,⟨(R u57 Z1248 57),Z2753,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1274 121),(R u56 Z2768 56),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u79 Z344 79),Z1546,(R (R Z3184 u58 58) u64 64),(R u79 Z344 79)⟩,⟨(R u79 Z762 79),(R u37 Z1915 37),Z3521,(R u79 Z762 79)⟩,⟨Z1038,Z2382,Z3789,Z1038⟩⟩,⟨⟨(R u65 Z71 65),Z1358,Z2824,(R u65 Z71 65)⟩,⟨(R u42 Z477 42),(R u79 Z1599 79),Z3258,(R u42 Z477 42)⟩,⟨Z896,Z1983,Z3611,Z896⟩,⟨Z1102,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3833,Z1102⟩⟩,⟨⟨Z139,(R u76 Z1434 76),(R u57 Z2927 57),Z139⟩,⟨(R u76 Z541 76),(R (R Z1735 u33 33) u36 36),Z3328,(R u76 Z541 76)⟩,⟨(R Z930 u81 81),(R u42 Z2135 42),Z3675,(R Z930 u81 81)⟩,⟨(R u85 Z1156 85),(R Z2591 u122 122),Z3878,(R u85 Z1156 85)⟩⟩,⟨⟨Z258,Z1510,(R u57 Z3106 57),Z258⟩,⟨Z671,(R u108 (R u100 Z1859 100) 108),Z3446,Z671⟩,⟨Z970,(R u101 Z2317 101),Z3756,Z970⟩,⟨(R u32 Z1199 32),Z2645,(R (R Z4151 u60 60) u124 124),(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨Z35,Z1305,(R Z2778 u53 53),Z35⟩,⟨Z378,(R u32 Z1557 32),(R Z3206 u122 122),Z378⟩,⟨(R u79 Z774 79),(R u101 Z1937 101),Z3531,(R u79 Z774 79)⟩,⟨(R u21 Z1044 21),(R u48 (R u43 Z2388 43) 48),Z3816,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1366 u28 28) u59 59),Z2851,(R u1 Z91 1)⟩,⟨(R u76 Z486 76),(R u32 Z1614 32),Z3262,(R u76 Z486 76)⟩,⟨Z901,(R u101 Z1997 101),Z3618,Z901⟩,⟨(R u85 Z1106 85),(R u121 Z2516 121),Z3841,(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1456 21),(R u121 Z2937 121),(R u76 Z175 76)⟩,⟨(R u79 Z550 79),Z1765,Z3339,(R u79 Z550 79)⟩,⟨Z941,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3710,Z941⟩,⟨(R u85 Z1166 85),Z2604,Z3882,(R u85 Z1166 85)⟩⟩,⟨⟨Z284,(R u32 Z1514 32),(R u57 Z3118 57),Z284⟩,⟨Z702,(R u37 Z1875 37),Z3491,Z702⟩,⟨Z981,(R u48 Z2332 48),Z3762,Z981⟩,⟨Z1220,(R u56 Z2654 56),Z1220,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1314 u28 28) u58 58),(R (R Z2803 u117 117) u120 120),(R u1 Z42 1)⟩,⟨Z405,Z1571,Z3211,Z405⟩,⟨(R u48 (R u32 Z793 32) 48),Z1957,Z3569,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u85 Z1066 85),(R u79 Z2428 79),Z3825,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1388,(R u56 Z2863 56),(R u1 Z103 1)⟩,⟨(R u76 Z497 76),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3317,(R u76 Z497 76)⟩,⟨Z920,Z2011,Z3635,Z920⟩,⟨(R u85 Z1110 85),Z2551,Z3868,(R u85 Z1110 85)⟩⟩,⟨⟨Z179,(R u85 Z1487 85),(R u121 Z2941 121),Z179⟩,⟨(R (R Z639 u5 5) u15 15),(R (R Z1788 u33 33) u36 36),Z3393,(R (R Z639 u5 5) u15 15)⟩,⟨Z946,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3716,Z946⟩,⟨(R u85 Z1171 85),(R Z2615 u59 59),Z3886,(R u85 Z1171 85)⟩⟩,⟨⟨Z291,Z1519,(R u121 Z3137 121),Z291⟩,⟨Z706,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3506,Z706⟩,⟨Z989,(R u48 (R u42 Z2342 42) 48),Z3774,Z989⟩,⟨(R u57 Z1239 57),Z2677,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1338 u122 122),(R u56 Z2813 56),(R u65 Z62 65)⟩,⟨Z455,(R u79 Z1595 79),(R Z3237 u59 59),Z455⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1969 37),Z3575,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1078 21),(R u48 Z2450 48),Z3829,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1393,(R (R u56 Z2884 56) u64 64),(R u65 Z126 65)⟩,⟨(R u43 Z528 43),Z1712,Z3322,(R u43 Z528 43)⟩,⟨Z925,(R u56 (R u48 Z2031 48) 56),Z3665,Z925⟩,⟨Z1129,(R Z2563 u58 58),Z3873,Z1129⟩⟩,⟨⟨(R u76 Z184 76),(R u32 Z1501 32),(R u121 Z3036 121),(R u76 Z184 76)⟩,⟨(R u79 Z647 79),(R u108 (R u100 Z1849 100) 108),Z3412,(R u79 Z647 79)⟩,⟨(R Z959 u17 17),(R u37 Z2284 37),Z3722,(R Z959 u17 17)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2641,(R (R Z4031 u60 60) u124 124),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u79 Z331 79),Z1536,Z3158,(R u79 Z331 79)⟩,⟨Z720,(R u37 Z1908 37),Z3514,Z720⟩,⟨(R Z1014 u28 28),(R u42 Z2348 42),Z3780,(R Z1014 u28 28)⟩,⟨(R u57 Z1251 57),(R u56 Z2764 56),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1277 121),(R u56 Z2769 56),(R u65 Z19 65)⟩,⟨(R u79 Z346 79),(R Z1550 u96 96),Z3198,(R u79 Z346 79)⟩,⟨(R u79 Z771 79),Z1931,Z3522,(R u79 Z771 79)⟩,⟨Z1039,(R u48 (R u43 Z2383 43) 48),Z3791,Z1039⟩⟩,⟨⟨Z87,(R (R Z1363 u28 28) u59 59),(R Z2832 u53 53),Z87⟩,⟨(R u42 Z478 42),(R Z1601 u96 96),Z3259,(R u42 Z478 42)⟩,⟨Z897,(R u101 Z1987 101),Z3613,Z897⟩,⟨(R u85 Z1103 85),Z2488,Z3835,(R u85 Z1103 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z1442 u96 96) u124 124),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R (R Z163 u12 12) u36 36)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u100 Z1750 100),Z3331,(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z932 u81 81),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3684,(R Z932 u81 81)⟩,⟨(R u85 Z1157 85),(R Z2592 u122 122),Z3879,(R u85 Z1157 85)⟩⟩,⟨⟨Z261,(R u32 Z1511 32),(R u57 Z3111 57),Z261⟩,⟨Z683,(R u108 (R u100 Z1861 100) 108),Z3454,Z683⟩,⟨Z971,Z2325,Z3758,Z971⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2647,(R (R Z4165 u60 60) u124 124),(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1310 u28 28) u58 58),Z2796,(R u1 Z37 1)⟩,⟨Z400,(R u32 Z1558 32),(R Z3207 u122 122),Z400⟩,⟨(R u79 Z775 79),(R u101 Z1938 101),Z3563,(R u79 Z775 79)⟩,⟨(R u21 Z1050 21),(R u43 Z2394 43),Z3820,(R u21 Z1050 21)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1367 u59 59),Z2852,(R u1 Z92 1)⟩,⟨(R u76 Z488 76),(R u32 Z1620 32),Z3263,(R u76 Z488 76)⟩,⟨Z903,(R u101 Z1998 101),Z3619,Z903⟩,⟨(R u85 Z1107 85),Z2541,Z3854,(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u21 Z1462 21),(R u121 Z2938 121),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u108 (R u76 Z601 76) 108),(R u43 Z1782 43),Z3341,(R u108 (R u76 Z601 76) 108)⟩,⟨Z943,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3712,Z943⟩,⟨(R u85 Z1167 85),Z2606,Z3883,(R u85 Z1167 85)⟩⟩,⟨⟨Z285,(R u32 Z1515 32),(R u57 Z3124 57),Z285⟩,⟨Z703,(R u37 Z1879 37),Z3495,Z703⟩,⟨Z982,(R u42 Z2335 42),Z3763,Z982⟩,⟨(R (R Z1230 u96 96) u120 120),(R u56 Z2660 56),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1331,Z2806,(R u1 Z43 1)⟩,⟨(R u1 Z408 1),(R Z1579 u15 15),(R (R Z3232 u59 59) u64 64),(R u1 Z408 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z1958,Z3570,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2429 u107 107) u112 112),Z3826,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z104 1),Z1390,(R (R u56 Z2880 56) u64 64),(R u1 Z104 1)⟩,⟨(R u76 Z499 76),(R (R u32 Z1630 32) u64 64),Z3318,(R u76 Z499 76)⟩,⟨Z922,(R u56 (R u48 Z2019 48) 56),Z3644,Z922⟩,⟨(R u85 Z1111 85),Z2557,Z3870,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1490 85),(R u121 Z2943 121),(R u100 Z180 100)⟩,⟨(R (R Z642 u5 5) u15 15),(R u100 Z1797 100),Z3399,(R (R Z642 u5 5) u15 15)⟩,⟨Z954,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3718,Z954⟩,⟨Z1182,(R Z2616 u59 59),Z3896,Z1182⟩⟩,⟨⟨Z293,Z1520,(R u121 Z3138 121),Z293⟩,⟨Z715,Z1905,Z3508,Z715⟩,⟨Z993,(R u48 Z2343 48),Z3775,Z993⟩,⟨(R u57 Z1242 57),(R u100 Z2683 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1339 u122 122),(R u56 Z2814 56),(R u65 Z64 65)⟩,⟨Z459,(R u79 Z1596 79),Z3245,Z459⟩,⟨(R u76 Z814 76),(R u37 Z1970 37),Z3577,(R u76 Z814 76)⟩,⟨(R u21 Z1080 21),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3830,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1422,(R (R u56 Z2885 56) u64 64),(R u65 Z127 65)⟩,⟨(R u43 Z532 43),(R u42 Z1729 42),Z3323,(R u43 Z532 43)⟩,⟨Z926,(R u100 Z2044 100),Z3666,Z926⟩,⟨(R u21 Z1130 21),(R Z2565 u58 58),Z3874,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u32 Z1503 32),(R u121 Z3038 121),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u79 Z648 79),(R u108 (R u100 Z1852 100) 108),Z3424,(R u79 Z648 79)⟩,⟨Z967,(R u37 Z2296 37),Z3724,Z967⟩,⟨(R u32 Z1193 32),Z2642,(R (R Z4047 u60 60) u124 124),(R u32 Z1193 32)⟩⟩,⟨⟨(R u79 Z334 79),Z1543,(R (R Z3179 u58 58) u64 64),(R u79 Z334 79)⟩,⟨Z721,(R u37 Z1910 37),Z3515,Z721⟩,⟨(R Z1015 u28 28),Z2365,Z3783,(R Z1015 u28 28)⟩,⟨(R u121 Z1265 121),(R u56 Z2765 56),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
