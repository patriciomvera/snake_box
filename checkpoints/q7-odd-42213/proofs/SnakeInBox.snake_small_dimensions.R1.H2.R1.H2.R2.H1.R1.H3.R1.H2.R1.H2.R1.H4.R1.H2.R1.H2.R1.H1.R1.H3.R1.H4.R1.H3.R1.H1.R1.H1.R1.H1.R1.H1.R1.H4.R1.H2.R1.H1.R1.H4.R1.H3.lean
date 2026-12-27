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
private def s2700501 : Store4 := (node (node (node (node (node (lf 155653) (lf 103915996946589) (lf 3260715) (lf 155653)) (node (lf 10182981046450943836164) (lf 8781650092566125265038) (lf 688163) (lf 10182981046450943836164)) (node (lf 125906229469349) (lf 9076870068535266394278) (lf 125906229469349) (lf 125906229469349)) (node (lf 1450033) (lf 25233924200) (lf 1450033) (lf 1450033))) (node (node (lf 4630683653) (lf 12819292335) (lf 3178821) (lf 4630683653)) (node (lf 12282159239) (lf 14967070875) (lf 876628) (lf 12282159239)) (node (lf 100616656707719) (lf 128108608659625) (lf 100616656707719) (lf 100616656707719)) (node (lf 12282388627) (lf 1139548160517701820) (lf 12282388627) (lf 12282388627))) (node (node (lf 92918464454791) (lf 15369543813) (lf 3309933) (lf 92918464454791)) (node (lf 14966546583) (lf 1826911) (lf 14966546583) (lf 14966546583)) (node (lf 8560118009301034107016) (lf 139104127590605) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 101717107859607) (lf 3162371) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 13892722831) (lf 7315497029) (lf 3219847) (lf 13892722831)) (node (lf 1351843) (lf 1585320401323032608) (lf 1351843) (lf 1351843)) (node (lf 15906349229) (lf 1076488969238724782) (lf 15906349229) (lf 15906349229)) (node (lf 16845856923) (lf 3211543) (lf 16845856923) (lf 16845856923)))) (node (node (node (lf 1335429) (lf 1564735) (lf 3391797) (lf 1335429)) (node (lf 10537312389) (lf 53331750395921) (lf 11274977320) (lf 10537312389)) (node (lf 1368103) (lf 9076870067985174806694) (lf 1368103) (lf 1368103)) (node (lf 3288703017) (lf 25233924200) (lf 3288703017) (lf 3288703017))) (node (node (lf 7231862348606289805445) (lf 1144019321196298414) (lf 3293515) (lf 7231862348606289805445)) (node (lf 828750302433935496) (lf 68725987057755) (lf 17046683732) (lf 828750302433935496)) (node (lf 127005875298439) (lf 909419) (lf 127005875298439) (lf 127005875298439)) (node (lf 169328817643540) (lf 210015244632158) (lf 169328817643540) (lf 169328817643540))) (node (node (lf 9731907717) (lf 15503843527) (lf 3457393) (lf 9731907717)) (node (lf 999903581619568782) (lf 69825498701911) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1532079) (lf 1135037413930401964) (lf 1532079) (lf 1532079)) (node (lf 9076626847213796245654) (lf 3252619) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 7674638256168252850312) (lf 15906480269) (lf 3539325) (lf 7674638256168252850312)) (node (lf 1351717) (lf 1603340847951945764) (lf 1351717) (lf 1351717)) (node (lf 4228259887) (lf 1657385143260282928) (lf 4228259887) (lf 4228259887)) (node (lf 4094124061) (lf 3178789) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 1335443) (lf 8523341879) (lf 3473719) (lf 1335443)) (node (lf 1237015) (lf 712789) (lf 12214501430) (lf 1237015)) (node (lf 56628540153895) (lf 8121032807) (lf 56628540153895) (lf 56628540153895)) (node (lf 401425) (lf 17114816731) (lf 401425) (lf 401425))) (node (node (lf 4764917767) (lf 175926021685296) (lf 3318163) (lf 4764917767)) (node (lf 14698373275) (lf 68725987057749) (lf 876630) (lf 14698373275)) (node (lf 10920940892388331929636) (lf 1941613) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 846777897163571348) (lf 141304358887647) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 1187977) (lf 1908945) (lf 3375481) (lf 1187977)) (node (lf 6509830173) (lf 17114587355) (lf 6509830173) (lf 6509830173)) (node (lf 7315267629) (lf 7449927727) (lf 7315267629) (lf 7315267629)) (node (lf 12416639157) (lf 3350935) (lf 12416639157) (lf 12416639157))) (node (node (lf 10134659219) (lf 7449747535) (lf 10939924496) (lf 10134659219)) (node (lf 55528894308389) (lf 1062977070778040484) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449600047) (lf 2023651) (lf 7449600047) (lf 7449600047)) (node (lf 8389107765) (lf 3227943) (lf 8389107765) (lf 8389107765)))) (node (node (node (lf 1409359877) (lf 11732696719070832541742) (lf 3408193) (lf 1409359877)) (node (lf 1237139) (lf 1531274456545656852) (lf 704596) (lf 1237139)) (node (lf 88859811120685952352403462) (lf 7047258153) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12282405043) (lf 208915598639164) (lf 12282405043) (lf 12282405043))) (node (node (lf 7305658333200028598407) (lf 1859779) (lf 3514795) (lf 7305658333200028598407)) (node (lf 8117414157133615939732) (lf 68725987057693) (lf 17046683734) (lf 8117414157133615939732)) (node (lf 8560118009301034123428) (lf 8389501005) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1499191) (lf 9445881518900173848766) (lf 1499191) (lf 1499191))) (node (node (lf 112710479126669) (lf 1053962173398220994) (lf 3473785) (lf 112710479126669)) (node (lf 1319057) (lf 53332689952801) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 140203773452495) (lf 11879686309) (lf 11879686309)) (node (lf 16845873339) (lf 3178761) (lf 16845873339) (lf 16845873339))) (node (node (lf 46732801122323) (lf 14966972615) (lf 9664462864) (lf 46732801122323)) (node (lf 88255274414894044026257412) (lf 1612349146718330918) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226791) (lf 137455464104114) (lf 12819226791) (lf 12819226791)) (node (lf 68723570810925) (lf 3522857) (lf 68723570810925) (lf 68723570810925))))) (node (node (node (node (lf 155655) (lf 139100905971885) (lf 3309867) (lf 155655)) (node (lf 10537312403) (lf 6510223439) (lf 1335380) (lf 10537312403)) (node (lf 125905424130181) (lf 8781695141208057757862) (lf 125905424130181) (lf 125905424130181)) (node (lf 3288719401) (lf 25233924200) (lf 3288719401) (lf 3288719401))) (node (node (lf 4630814725) (lf 140200551833775) (lf 3293509) (lf 4630814725)) (node (lf 12282159251) (lf 1126021967399051418) (lf 1925204) (lf 12282159251)) (node (lf 127005875314855) (lf 15638257833) (lf 127005875314855) (lf 127005875314855)) (node (lf 1482805) (lf 1153060608667254972) (lf 1482805) (lf 1482805))) (node (node (lf 9731907719) (lf 1630279) (lf 3342701) (lf 9731907719)) (node (lf 855771900466610318) (lf 53332690034775) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 10994736881380318609442) (lf 139104127590573) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 7010591510958326464662) (lf 3187075) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 6493974569610265067656) (lf 7315628109) (lf 3391869) (lf 6493974569610265067656)) (node (lf 1368227) (lf 15504023779) (lf 1368227) (lf 1368227)) (node (lf 15906218125) (lf 1144045712696787118) (lf 15906218125) (lf 15906218125)) (node (lf 9224227824150620029082) (lf 3277079) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 1597573) (lf 4228341815) (lf 3473717) (lf 1597573)) (node (lf 12147990677) (lf 6510223377) (lf 11274993704) (lf 12147990677)) (node (lf 30239724216359) (lf 1908841) (lf 30239724216359) (lf 30239724216359)) (node (lf 401453) (lf 17114833147) (lf 401453) (lf 401453))) (node (node (lf 1543577607) (lf 4228358193) (lf 3342667) (lf 1543577607)) (node (lf 10537361555) (lf 53332555816989) (lf 786518) (lf 10537361555)) (node (lf 8486322024707295297670) (lf 1941739) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 169328347742228) (lf 210015244632126) (lf 169328347742228) (lf 169328347742228))) (node (node (lf 11342520453) (lf 15503777927) (lf 3482023) (lf 11342520453)) (node (lf 999903581619536014) (lf 69825498701903) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1053944579064430754) (lf 1957999) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 9076653869361651826838) (lf 3260675) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 7674638256168252833928) (lf 8707854109071898083468) (lf 3359103) (lf 7674638256168252833928)) (node (lf 29140078370853) (lf 1603338648727093284) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449485359) (lf 1657385142991847472) (lf 7449485359) (lf 7449485359)) (node (lf 8389107771) (lf 3227941) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 1597587) (lf 8523341871) (lf 3522871) (lf 1597587)) (node (lf 47832446984211) (lf 745557) (lf 12214517814) (lf 47832446984211)) (node (lf 56628540203047) (lf 7047274537) (lf 56628540203047) (lf 56628540203047)) (node (lf 97318524493969) (lf 17114816699) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 4765048839) (lf 175926021685280) (lf 3440993) (lf 4765048839)) (node (lf 1286173) (lf 53332555767837) (lf 1925206) (lf 1286173)) (node (lf 10920940892388331929608) (lf 8389501029) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 828761849185206420) (lf 140204578824383) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 1384585) (lf 745549) (lf 3408249) (lf 1384585)) (node (lf 6509830161) (lf 17114587343) (lf 6509830161) (lf 6509830161)) (node (lf 4094009381) (lf 8523735119) (lf 4094009381) (lf 4094009381)) (node (lf 12416639145) (lf 3416479) (lf 12416639145) (lf 12416639145))) (node (node (lf 801725406134829203) (lf 6375989319) (lf 13087408144) (lf 801725406134829203)) (node (lf 55528894341157) (lf 1044961022799544484) (lf 55528894341157) (lf 55528894341157)) (node (lf 11879702695) (lf 2023603) (lf 11879702695) (lf 11879702695)) (node (lf 4094009373) (lf 3375401) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 2483101701) (lf 12819325111) (lf 3440961) (lf 2483101701)) (node (lf 12282159251) (lf 1540282755446259734) (lf 786516) (lf 12282159251)) (node (lf 100617059377319) (lf 66527500738601) (lf 100617059377319) (lf 100617059377319)) (node (lf 12550840499) (lf 1711436585126035516) (lf 12550840499) (lf 12550840499))) (node (node (lf 1122313) (lf 55531042086981) (lf 3391845) (lf 1122313)) (node (lf 8117414157133615890572) (lf 68725718556749) (lf 15435874400) (lf 8117414157133615890572)) (node (lf 8560081976655523119240) (lf 8389500973) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 170428463505446) (lf 9408965512754617893054) (lf 170428463505446) (lf 170428463505446))) (node (node (lf 112711552966797) (lf 5436448837) (lf 3506553) (lf 112711552966797)) (node (lf 10805813393) (lf 1585320401457348688) (lf 10805813393) (lf 10805813393)) (node (lf 12685025453) (lf 140203773452463) (lf 12685025453) (lf 12685025453)) (node (lf 12819325083) (lf 3293449) (lf 12819325083) (lf 12819325083))) (node (node (lf 29139004465157) (lf 16040714439) (lf 10469670940) (lf 29139004465157)) (node (lf 99517413531813) (lf 1612345848116068390) (lf 99517413531813) (lf 99517413531813)) (node (lf 16040583343) (lf 17114783975) (lf 16040583343) (lf 16040583343)) (node (lf 103916399665309) (lf 3162411) (lf 103916399665309) (lf 103916399665309))))) (node (node (node (node (lf 1161947396767268868) (lf 139100905971869) (lf 3326251) (lf 1161947396767268868)) (node (lf 12147925139) (lf 53331750412305) (lf 704547) (lf 12147925139)) (node (lf 125906229502117) (lf 9076843046387410583718) (lf 125906229502117) (lf 125906229502117)) (node (lf 3288719401) (lf 3080313) (lf 3288719401) (lf 3288719401))) (node (node (lf 11074084997) (lf 17114325175) (lf 3162443) (lf 11074084997)) (node (lf 12282159239) (lf 1810525) (lf 983124) (lf 12282159239)) (node (lf 127004935774343) (lf 15638241449) (lf 127004935774343) (lf 127004935774343)) (node (lf 33538661720085) (lf 2089087) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 11342520455) (lf 56630687948871) (lf 3285391) (lf 11342520455)) (node (lf 999887088542466190) (lf 69825498701915) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1433773) (lf 139104127393965) (lf 1433773) (lf 1433773)) (node (lf 9076653869361651925158) (lf 3195139) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 7674566190327676371080) (lf 14832738501) (lf 3416479) (lf 7674566190327676371080)) (node (lf 1466531) (lf 1876069) (lf 1466531) (lf 1466531)) (node (lf 8707709976289488437388) (lf 1657385143260479568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1548349) (lf 3293463) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1335431) (lf 8523341883) (lf 3522869) (lf 1335431)) (node (lf 12147925125) (lf 14027448465) (lf 12080283700) (lf 12147925125)) (node (lf 56628003282983) (lf 7047274597) (lf 56628003282983) (lf 56628003282983)) (node (lf 3288670225) (lf 16980599003) (lf 3288670225) (lf 3288670225))) (node (node (lf 2617319431) (lf 4228358177) (lf 3391829) (lf 2617319431)) (node (lf 12550643867) (lf 68725718605909) (lf 15301640278) (lf 12550643867)) (node (lf 1384489) (lf 1958123) (lf 1384489) (lf 1384489)) (node (lf 101716973625493) (lf 210015244501054) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 1122437) (lf 1630405) (lf 3539313) (lf 1122437)) (node (lf 1318945) (lf 69825364451415) (lf 1318945) (lf 1318945)) (node (lf 3288703013) (lf 8523735143) (lf 3288703013) (lf 3288703013)) (node (lf 9076653868811560468630) (lf 3293443) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 1543675923) (lf 5436465223) (lf 3383707) (lf 1543675923)) (node (lf 55528357437477) (lf 13134568226422339960868) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228243495) (lf 1657384043480219696) (lf 4228243495) (lf 4228243495)) (node (lf 4094074925) (lf 3309861) (lf 4094074925) (lf 4094074925)))) (node (node (node (lf 873787397950718084) (lf 69823216705591) (lf 3277119) (lf 873787397950718084)) (node (lf 47832446984199) (lf 696339) (lf 1597524) (lf 47832446984199)) (node (lf 56628540137479) (lf 66527500754985) (lf 56628540137479) (lf 56628540137479)) (node (lf 97318390276241) (lf 208915598770268) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 10134560903) (lf 175926021586976) (lf 3473761) (lf 10134560903)) (node (lf 6936696433977169445004) (lf 68725987057741) (lf 983126) (lf 6936696433977169445004)) (node (lf 10920940892388331913224) (lf 7315693645) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 846776247694688404) (lf 9445881521099733975230) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 86321394720901) (lf 1486246157188972620) (lf 3424633) (lf 86321394720901)) (node (lf 1319069) (lf 139652943790286) (lf 1319069) (lf 1319069)) (node (lf 7315234853) (lf 8523735087) (lf 7315234853) (lf 7315234853)) (node (lf 12416622761) (lf 3514795) (lf 12416622761) (lf 12416622761))) (node (node (lf 1220629) (lf 7449862223) (lf 9664364560) (lf 1220629)) (node (lf 55528894275589) (lf 1892455) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819243183) (lf 2056419) (lf 12819243183) (lf 12819243183)) (node (lf 8389107757) (lf 3424553) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 4630585349) (lf 140200551866551) (lf 3522881) (lf 4630585349)) (node (lf 1237127) (lf 6376104027) (lf 15301640276) (lf 1237127)) (node (lf 96218610196615) (lf 8121032745) (lf 96218610196615) (lf 96218610196615)) (node (lf 12148170899) (lf 141304224653501) (lf 12148170899) (lf 12148170899))) (node (node (lf 1188959098322862084) (lf 1459212463857246212) (lf 3457381) (lf 1188959098322862084)) (node (lf 14966595735) (lf 139103053766813) (lf 16912449632) (lf 14966595735)) (node (lf 8560118005452542083208) (lf 68726792429645) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 170428463505430) (lf 2105598) (lf 170428463505430) (lf 170428463505430))) (node (node (lf 9731956871) (lf 6241787981) (lf 3539321) (lf 9731956871)) (node (lf 303139) (lf 1585320401457348640) (lf 303139) (lf 303139)) (node (lf 11879686285) (lf 131407143362735) (lf 11879686285) (lf 11879686285)) (node (lf 16845889723) (lf 3178773) (lf 16845889723) (lf 16845889723))) (node (node (lf 46732801187861) (lf 16040845519) (lf 10469687324) (lf 46732801187861)) (node (lf 125905692598437) (lf 13208364209916567142438) (lf 125905692598437) (lf 125905692598437)) (node (lf 16040452239) (lf 17114783927) (lf 16040452239) (lf 16040452239)) (node (lf 139100906021045) (lf 3195179) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 1106053) (lf 139100905906333) (lf 3375413) (lf 1106053)) (node (lf 99516339626131) (lf 6510223437) (lf 1335382) (lf 99516339626131)) (node (lf 125906229436549) (lf 9076870068535266164902) (lf 125906229436549) (lf 125906229436549)) (node (lf 401455) (lf 25233924200) (lf 401455) (lf 401455))) (node (node (lf 11074117765) (lf 17114325167) (lf 3244363) (lf 11074117765)) (node (lf 1237141) (lf 53332555817045) (lf 16912449620) (lf 1237141)) (node (lf 127005875364007) (lf 893035) (lf 127005875364007) (lf 127005875364007)) (node (lf 169328817643556) (lf 69826438225983) (lf 169328817643556) (lf 169328817643556))) (node (node (lf 1122439) (lf 56630687883271) (lf 3342703) (lf 1122439)) (node (lf 999903581619568790) (lf 53332690001999) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1532077) (lf 1067481769849749676) (lf 1532077) (lf 1532077)) (node (lf 9076653869361651925142) (lf 3227907) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 7674638247921714299016) (lf 15906480325) (lf 3441021) (lf 7674638247921714299016)) (node (lf 1859747) (lf 1603340847951945796) (lf 1859747) (lf 1859747)) (node (lf 3288719399) (lf 1657385143260479536) (lf 3288719399) (lf 3288719399)) (node (lf 4094124085) (lf 3326231) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 1597575) (lf 4228309039) (lf 3359031) (lf 1597575)) (node (lf 99516339626117) (lf 14027432081) (lf 12080300084) (lf 99516339626117)) (node (lf 30239321546759) (lf 66527500755045) (lf 30239321546759) (lf 30239321546759)) (node (lf 401449) (lf 16980598971) (lf 401449) (lf 401449))) (node (node (lf 2617434119) (lf 4228259873) (lf 3359063) (lf 2617434119)) (node (lf 14698127515) (lf 53332555767885) (lf 15435874390) (lf 14698127515)) (node (lf 26940786663461) (lf 2056427) (lf 26940786663461) (lf 26940786663461)) (node (lf 846777897163571364) (lf 1720444884026638398) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 11342585993) (lf 1908935) (lf 3252619) (lf 11342585993)) (node (lf 2214830097) (lf 69825364418639) (lf 2214830097) (lf 2214830097)) (node (lf 4094042157) (lf 7449927759) (lf 4094042157) (lf 4094042157)) (node (lf 101717107974313) (lf 3318163) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 172051) (lf 6376005711) (lf 85771570872336) (lf 172051)) (node (lf 29139809902597) (lf 1062977070778040516) (lf 29139809902597) (lf 29139809902597)) (node (lf 7449468967) (lf 2056439) (lf 7449468967) (lf 7449468967)) (node (lf 4094074909) (lf 3211559) (lf 4094074909) (lf 4094074909)))) (node (node (node (lf 1089541) (lf 69823216672815) (lf 3375425) (lf 1089541)) (node (lf 1252047976952643590) (lf 712723) (lf 1597526) (lf 1252047976952643590)) (node (lf 88859811084653856798556166) (lf 8121032805) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97318457409704) (lf 208915598770236) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 11208302727) (lf 175925887369248) (lf 3490145) (lf 11208302727)) (node (lf 8117288054694580748428) (lf 53332555702301) (lf 16912449622) (lf 8117288054694580748428)) (node (lf 6789194545579406164104) (lf 7315693613) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 846777897163456660) (lf 9445881521099197104318) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 95118293082253) (lf 1679555) (lf 3449251) (lf 95118293082253)) (node (lf 10805813393) (lf 53332690051105) (lf 10805813393) (lf 10805813393)) (node (lf 7315365933) (lf 110621361574202983892762670) (lf 7315365933) (lf 7315365933)) (node (lf 101717040857256) (lf 3547567) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 29139004465171) (lf 14966989007) (lf 9664380944) (lf 29139004465171)) (node (lf 88255274378863047984037892) (lf 1612349146718330950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11879702671) (lf 1859763) (lf 11879702671) (lf 11879702671)) (node (lf 8389107741) (lf 3457321) (lf 8389107741) (lf 8389107741)))) (node (node (node (lf 2483200005) (lf 17114325179) (lf 3547567) (lf 2483200005)) (node (lf 1499287) (lf 778331) (lf 15435874388) (lf 1499287)) (node (lf 127005338443943) (lf 15638257893) (lf 127005338443943) (lf 127005338443943)) (node (lf 12550856883) (lf 1153060609606779068) (lf 12550856883) (lf 12550856883))) (node (node (lf 9731907719) (lf 15369609413) (lf 3359079) (lf 9731907719)) (node (lf 14966595727) (lf 139103053652125) (lf 14966595727) (lf 14966595727)) (node (lf 8560118009301034123400) (lf 110016824868412175078228012) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 170427993604118) (lf 2105596) (lf 170427993604118) (lf 170427993604118))) (node (node (lf 11745239183) (lf 7315529805) (lf 3187075) (lf 11745239183)) (node (lf 319523) (lf 1585320401457250336) (lf 319523) (lf 319523)) (node (lf 12684992677) (lf 140203773255855) (lf 12684992677) (lf 12684992677)) (node (lf 12550824091) (lf 3293461) (lf 12550824091) (lf 12550824091))) (node (node (lf 46732801122309) (lf 16040714383) (lf 10469769244) (lf 46732801122309)) (node (lf 99517145063557) (lf 9076870068535266394310) (lf 99517145063557) (lf 99517145063557)) (node (lf 8781505959783715618958) (lf 16577781943) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139100906021021) (lf 3244331) (lf 139100906021021) (lf 139100906021021))))))
set_option maxRecDepth 65536 in
private def p2700501 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70e0e183730395 0x10ea0e5c199038d 0x11b421744bf88ca 0x1306236840e885f) (w 0x6ea261c46508c5 0xddc18044c58216 0xd341d544c786e6 0x132e236846a8993)) (q (w 0x133605580870169 0x26604c809d0029 0x133e235846d08a1 0x119420c44d1870a) (w 0x1356188836a89a7 0x70a203c4c1080d 0x8940e344d7844a 0x119421644d986fa))) (q (q (w 0x10e621c8436885b 0xeb2269c4d30811 0x11b420b44db8422 0x137e1b981b089bb) (w 0x116a1e7c3cf07c9 0xf5621b838507aa 0x95420184310851 0x6740d843e58286)) (q (w 0x50c1e88404886f 0x10242328452880b 0x6ac271c38509c3 0x71e1be81c689cb) (w 0x1232273c205073d 0xf9a274c47b0116 0x5640a543d187a2 0x1196232840887cf)))) (q (q (q (w 0x52a275c2050361 0x1374235421d843a 0x384071813c88d7 0x13b619883a289bb) (w 0x106c277c45708a9 0x8d4279c38309e3 0x10fe236843e89eb 0x50a27bc37d0391)) (q (w 0x125c04c44038806 0x120c04c44f9890e 0x6642754099892a 0x119e22b846689d7) (w 0x6ea27dc18f046d 0xa8416a44fd8422 0x32c06182790543 0xb5622783c684f3))) (q (q (w 0xfd227fc2030295 0x7f427f43f588ae 0x1416a842683fb 0x118c1cc42d584aa) (w 0x6640d9445787a6 0x14061a082ee89ff 0x7fe0ff82070295 0x32c06281db0451)) (q (w 0x76e0ce8072818b 0x81e1e9843b05cd 0x6c410d815f0295 0x8a60cc81cb0366) (w 0x4c2043c087086d 0x6a221bc31901e2 0xe4c0a5443b83e2 0x140e19d83968727))))) (q (q (q (q (w 0x12282c28b05bd 0x31a1e3c3c9078e 0x6640d743c9815a 0xfe61eb83f88a0f) (w 0x1032209c3d70825 0xffc0a143d787ae 0x1036213825487ff 0x7ee10081fb0295)) (q (w 0x10d4100c44b0891 0xb4405782a2884f 0x63c21b42a38722 0x57e0af81b0886b) (w 0x78a21bc0550175 0xd0c1784449815a 0xf0c1e080048a13 0xf0e22583f68783))) (q (q (w 0xe4a1fbc2b305b9 0x118c1ca432f865e 0x7c41cb439387a6 0x142e05580b888c7) (w 0xf4e1e984090351 0x192039c0ab00e5 0x11b41f944098092 0x2bc05c43f3881e)) (q (w 0x7840ef8378881f 0x78602a840883bf 0x136a204c18d046d 0xd341d4446d8592) (w 0x143e02b80ba8a1b 0x6da288c35b0295 0x9ec1b1451381d2 0x145e17183008a2b)))) (q (q (q (w 0x6da21ec44b0879 0x119c22a444b8116 0xe04233c39908ab 0x133e26783808a33) (w 0x2b405c451b875a 0x147e1a6849e8a3b 0x6ba0bac17507cd 0x17c06543e786ee)) (q (w 0x876111821c8a43 0x6640e581790391 0x88e23583ae82f3 0x6ca0e5c37f0395) (w 0xd341b3415f82be 0x144e0f2851288d7 0x2ea20ec41f0839 0x5e41144027804e))) (q (q (w 0x107e03082808453 0xe14291c4f10469 0x66404f84d88a4b 0xedc1b783b889b3) (w 0xd86196836086df 0xd8a071c0e30255 0xcac1a3412b865a 0xcae1958348868f)) (q (w 0x5d21a4c1d109b1 0xcb428a417581c2 0xcfe193833e86c7 0x45a08cc0df0231) (w 0xca41ab40df81be 0x3de06e80f6822f 0x78206ec0dd01f1 0xf3400240f981b6)))))) (q (q (q (q (q (w 0xd5e1e2800483c3 0x50a002c3cb0009 0xff40a143b787f6 0x50e20081428773) (w 0x9521e2c42504a9 0x10ac12a43cb8852 0xede22f83b684ab 0xd5a1e2c45f0789)) (q (w 0x11841dc435788c2 0xf3622783ea8773 0x121f5c44f07e1 0x11140a14005888a) (w 0xf6e21883da8287 0x108a1efc43107bd 0x10c40f043f18862 0xf2e21883ca83c3))) (q (q (w 0x5211cc2390029 0x125400a425784ae 0xff624b801487f7 0x96200ac4730029) (w 0x2c12c40138026 0x3e00782588017 0xfea11cc0e70471 0x121c1fe42598906)) (q (w 0x56238801487f7 0x8da1fec0f10355 0x3c4176440189e6 0x10961eb81a68847) (w 0x3c4199839708d2 0x10ae1bf83048853 0x10c61c184e10351 0x10020e3c21d038d)))) (q (q (q (w 0xc5c24e444583de 0x117e2788384889f 0xba2210c4210479 0xa4c16a4461897e) (w 0xb141d642d5852a 0xa0c143825488d3 0x11ce08882f888e3 0xd9a224c19b0891)) (q (w 0xcfa24ac3270652 0x1162220c3cb0882 0xb7224bc3890786 0x138615384d9858a) (w 0xbda26cc2ab09b1 0x43c0df44f1869a 0x145614382e089e7 0xe52293c4cb0759))) (q (q (w 0x53c1cd4529864e 0x14b60f583988a57 0xbea19ec33d0729 0x59c17c452f8062) (w 0x10f422c416782d6 0xe1c298c2e902d7 0xa6411d82d4870f 0x9cc13a82f68a67)) (q (w 0x14be017852e84e7 0xea229ac20d0759 0x14de16582df04e2 0x8ca29cc32705d1) (w 0x544295453b841a 0x14f624b81348a57 0x81e12d825f040d 0x14ea29fc25f0729))))) (q (q (q (q (w 0x3c1fd453b83d6 0x150625980130016 0x8d210cc4150431 0xb141e542238446) (w 0xccc1b642c58596 0x150e14482e0882b 0x18a2a2c2b905b9 0xf54170406380ba)) (q (w 0x59e0b3823487ab 0x6ea139c27305bd 0x6fa089c20f0226 0x9b417b4547822a) (w 0xe12136c27304e2 0x13bc1c0427388a6 0x116a219c2dd0866 0x3441fb44ef8872))) (q (q (w 0x1526145836c87ef 0x2de05e80c1016d 0x2f60fa852b046d 0xe14060c4c108a1) (w 0x10a22a5c1bd0a57 0x11441c2442983e2 0xe0c0b582e68a9b 0xd6412482fe82d7)) (q (w 0x4040db454f86f6 0x11741c2455183aa 0x155603e81a88aa7 0x13e06c804f0151) (w 0xeaa0c6c18d0469 0x8440de45578422 0x156e03a81a88ab3 0x136a2aec1ef0351)))) (q (q (q (w 0xc3c1c044d189a2 0x157e22f823689b7 0x140a2b0c2110461 0x63c1b5450383ea) (w 0x111606884448ac7 0xbfa2b2c0d10465 0x63c11842ff8496 0x40404281b28acf)) (q (w 0x4661f581188ad3 0x9621f5c3170711 0x128c007800b0026 0x112610f84488ad7) (w 0x15b6041808904b1 0x15be080819b035d 0x9520e2c37f0389 0xf92131c263053a))) (q (q (w 0x5aa10ac215042e 0xa3420f416b8666 0x107e1588456842f 0x3da22bc0510151) (w 0x7841e6809509e6 0xe6a2b8c40307fe 0x9fc1b0457382aa 0x15cc0d3417d82fa)) (q (w 0xd86261846503f2 0x6fa28bc1270a2d 0x41428440c18182 0x14ae29581be8ae7) (w 0x120624282910901 0xa9419881e50741 0x34c170836d0802 0xea2242c1910516))))))) (q (q (q (q (q (q (w 0x75402745758592 0x15de18e8382809f 0x9a61348163068d 0x69a1a3c2af0a29) (w 0xdfc28b44e389c6 0x145e187852e8a2b 0x15a2131c32704c5 0xc34278456983aa)) (q (w 0xc3e1878386861b 0x5aa1c3c3270881 0xdc4183416b862e 0x6742b443038606) (w 0xcf612e833c860f 0x139215dc2bb0a7d 0xabc12a444181e2 0x9a405d42a7854e))) (q (q (w 0x6aa278c3a304d3 0x4440df453f81ea 0xe3415e84e68ad3 0xe0427782e0871b) (w 0xb9e19a82e689cf 0xeea277c093037d 0xcb4288457986b6 0x119e2338384865b)) (q (w 0x6f40dd802f012d 0x98419b83e48a23 0x98624082eb05d2 0xf92174c2cd0751) (w 0xb3624082cd059e 0xb3e16f825d05b9 0x121e0c4810781 0x12041ab40058902)))) (q (q (q (w 0xb5624082d486af 0x7821e3c481078d 0x120420141e18902 0x101624084048807) (w 0xeda1ffc48107fd 0x12041dc43b78902 0x50e24081428773 0xf92299c4810a65)) (q (w 0x120410a43e58902 0x12062408570842b 0xf622b8c1e10805 0x3442a243d98782) (w 0x58c0b080ba8a8b 0x5e60e8817882c7 0x141a0a1c1430431 0xb0c2064219839e))) (q (q (w 0x7bc2aa440d858e 0x15ee08881ba8aab 0x4ca2bec33b07c9 0xa4425141338222) (w 0x15fe04480a88947 0x160622e84130375 0x1012251c4a30965 0x8c2259c1e703da)) (q (w 0x7d41f244d389a6 0xf6401e458383d6 0x91e12382fa87b3 0xffa0cbc12d032d) (w 0xab41ca42fb879a 0x111e2028446855b 0xf922c2c35107c9 0x69a19bc337066a))))) (q (q (q (q (w 0x145c0f0458781e2 0x162610683aa8a2f 0x162e1ff810f078d 0x8c22c6c18f06d9) (w 0xfba2c7c1f50316 0x9741b245918772 0x114c2618339072a 0x37a1b2c4590402)) (q (w 0x83420145918b22 0x20c28545938426 0x1144265850c8a17 0x8241d645958712) (w 0x150e15a85428b2f 0x6ea2ccc20b07fd 0x782097c231025e 0x454123459b852e))) (q (q (w 0x5b40b882f8848f 0x144400283e285f3 0xf8e08781e0800b 0x632039c1a100e5) (w 0xac428c418d81a6 0x167603f83c68343 0x9d613a826f06d5 0x72a103c20709cd)) (q (w 0x5f41dd44e783a2 0x744275459f8196 0x74427b44eb8116 0x12560c7849489ef) (w 0x436122810d07c9 0xc1208cc11907fd 0x7c09a45a18252 0x66427b40198032)))) (q (q (q (w 0x168e1aa83ae89ef 0xeea01cc05d0071 0x2ea2d2c0cb04fe 0x24c0de405b80b6) (w 0x52e251814a8127 0x7fa114c4a30451 0x128c0fd41ff8946 0x5d6251817483f7)) (q (w 0x7f210ec4a30439 0x128c0e341fd8946 0x2e251800a838f 0x4a007c4a3001d) (w 0x55406e40138946 0x128e107840281bb 0x130c23085130735 0x1186199838108a6))) (q (q (w 0x38607280e10365 0xa2072c2270295 0x7b4201402980aa 0x89c2bc451383ce) (w 0x35423f457986f6 0x35406c846e8b4f 0x15c056814a8b53 0x2e60ff80bb0172)) (q (w 0x86205dc3e901ed 0x86c0a542198202 0x58c1d045ab8442 0x1416069850482c7) (w 0x69a1a2c3450741 0x1922d6c1ed01e6 0x61c29245af80be 0x14740a545b1841e)))))) (q (q (q (q (q (w 0x5b406f451d83fe 0x1f42d380a881bf 0xf240a5407d80ea 0xd541b343c98b56) (w 0x16ac0ff81628b4f 0xdd41bb81cd0442 0x86e10d817482c7 0x6ac0d4815301ed)) (q (w 0xd8e1b1830082a7 0x3221bac42706d5 0xcbc224417d82fa 0x81422544278296) (w 0x112e1a1814a8893 0x15bc1f385090295 0x4f40a0817303fa 0x109e0fd84268a13))) (q (q (w 0xbcc17882670655 0x22c0fd81b684cf 0x113620e844c8657 0x137608084dd0a11) (w 0xd9a284c3390af9 0x8d22b7c36d04e2 0xd7c1dd4187830e 0xee01d807c86bf)) (q (w 0x15c203ec17301c5 0xddc18440e3822a 0xdae145836a8ae3 0x7140cf832d098d) (w 0x34c0c88234865b 0x15f60308068898f 0x16ce0ca81930295 0x128a2a4c1910a91)))) (q (q (q (w 0xdd428244a38416 0x3121bac28b0322 0x3161ae827d04fe 0xc0a026c04d0afd) (w 0x41c179427d82e6 0x8fc280427f8482 0xd76069803c8607 0x192072c21f01c9)) (q (w 0x34411b421f851a 0xa0e14182de8a03 0x6ea142c28505bd 0x83c085843507e6) (w 0xe8c1c7844a87e7 0x16121cfc1ff073e 0x164135444b869e 0xd0411f82bf051e))) (q (q (w 0x15fe07581a684d7 0x125221bc089086d 0xc540994495863a 0x38607082288267) (w 0x1422062c3590189 0xc9c19b4229864e 0x112e194844a866f 0x9820b1c37102c5)) (q (w 0x81404342618a72 0xdc618b8460810f 0xb82073c0e702c5 0x22c26f41638566) (w 0x10e40b14461840a 0x436086830c82c7 0xf22186c15706cd 0x85a26fc5ab0a42))))) (q (q (q (q (w 0xf6210bc2d306b2 0x2c40f143598036 0x78e18981308163 0x31a08bc447022d) (w 0xa2c0b14447815e 0x10d41f1851282c7 0x89c1af43e387e6 0x18410f435f85a6)) (q (w 0x14261aa8222843f 0x8e210bc249042d 0x3e00780130016 0x4e2c985090805) (w 0x32a11cc46507f9 0x9dc03443fd80c2 0x164a034c0610196 0x7cc20144658316))) (q (q (w 0x119411b440383d2 0xddc0e244658466 0x90c1a582090612 0x132c14d83a9075a) (w 0x1142121c37f085e 0xa6a1d6c2c90a4e 0xce04a81bf0066 0xa6e07880eb0901)) (q (w 0x63c0f981e90025 0xa34140401388ca 0x2020f4c0610492 0x2e2140c3c107ba) (w 0xa5c14040b981ae 0xf0615b83e4852f 0x192232c07703c1 0x254279448180ba)))) (q (q (q (w 0x1dc03d81e0812b 0x134e269858680ef 0x135a03dc07b0a7d 0xa8406544d7813e) (w 0x1a602f80690186 0x8d2150c2b705c1 0xf2a15bc2130306 0x4e167801309b2)) (q (w 0x1002167c33105dd 0xd62177c18f063a 0x4cc123813109de 0x5c40a143598222) (w 0x8cc0c584a289b3 0xa1c15044f3846e 0xfe01f80a88543 0x8da284c4cb0a6d))) (q (q (w 0xb720c4c1f30312 0xba20f9c2c30556 0x83c0c342e9869a 0x61e1e584f30806) (w 0xee21e5c40309e5 0xa342be43b98416 0x137619284dc851b 0x7600d801d05d9)) (q (w 0xbb610883ad0709 0x73224bc4970261 0x84c11840a5814a 0x29609480a48463) (w 0x148a290c06d0501 0x148e1c4818f0422 0x11ba293c20d07c9 0xe0a237c0d101a6)))))))) (q (q (q (q (q (q (q (w 0xac4233445588aa 0x14060c785008a73 0xd9a2bec10b0b15 0x123a2c2c3330632) (w 0x962246c48d0522 0xa442b5448f8522 0xd4c1d745418a82 0xe2c1de458b8596)) (q (w 0x15fa1d1c3a30742 0xa4424841f983f2 0x110c19f457f8926 0x27c273433f880a) (w 0x139e148849a8887 0xeaa271c1f109c5 0x123c24343ab899e 0x2600680090022))) (q (q (w 0xc22006c48f07f5 0x682127c301049e 0xd0413441a183e2 0x12134c2bf0742) (w 0x1672002c07900fe 0xaa41ca430980f2 0xe141c984528683 0x21404683fa8727)) (q (w 0x11402583fa8743 0x59e17c81668097 0x1202005c00b0019 0x34c20440438086) (w 0x78e0c781e285f3 0x19e03380bf00d5 0x2fe0ab81510abd 0x9e403481730071)))) (q (q (q (w 0xb5c11a403980ba 0x11541ca4069875e 0x5ce0be83ba82a3 0x6320bec52f0a8d) (w 0x5ec09542798422 0x28404d82588257 0x96626d849c8143 0x6aa021c28f0085)) (q (w 0x102c2ac851100da 0x16821d7c2110822 0x76a204c37f0496 0x7060cc81b10382) (w 0x49c28a817b0399 0xd8c215417b86fe 0xb8c0cc8379065e 0x51c0a4801106fe))) (q (q (w 0x72c0d682668293 0x7740a481c100e2 0xde40ef838f03b2 0x664171837f028e) (w 0x5260fb847a828f 0xbc40b080850369 0xb8c093814b020a 0x49e0a380110332)) (q (w 0x7341bc83b30255 0x10ac13d819900e2 0xdfc17181270602 0xbc40b081b480e3) (w 0x28c0bd4105820a 0x51c03881050296 0x460cc82e30022 0x4400682e30811))))) (q (q (q (q (w 0x4618f82e304fe 0x122a038c37f0149 0x12d2051c4890522 0x5d2052c4a50522) (w 0x97c1f24105833e 0x8dc119839b02d2 0xfa05ec0bd0a5a 0x37c0df403f813a)) (q (w 0x36c21b409d837a 0x49e193833e81bf 0x9a2095c0d709bd 0x14a405e41478716) (w 0x4e0688012817b 0x2a0b0c0090439 0xe62005c0af0156 0xa4424e4169853a))) (q (q (w 0xc7c12082f282eb 0x6b602c804282f7 0xea20e0c291093d 0x111a0e5c27104de) (w 0x11aa0e6c2d101aa 0x107409741d98626 0x2bc0b9412f8826 0xb441da41738722)) (q (w 0x36401f41db8722 0x129c14884b6807f 0x8541e8851083bb 0x77e149829504aa) (w 0x11c210ac3c50841 0xefa119c3330682 0x2f417042558716 0x99e10783b6817b)))) (q (q (q (w 0x12ac23e843907ed 0x9ee2c0838284d3 0x6f400c806d07c5 0x106c260823907ea) (w 0xc640c784170832 0x741ae42398422 0x10f40988135021e 0x8e411a83af0786)) (q (w 0xf3c1ed80f10632 0x8440c784d30a26 0xd7200ec3f30962 0x844269851307b6) (w 0x4c4087813507e6 0x43e0788319031e 0x6428884070a7d 0xebc1e1810f0002))) (q (q (w 0x144c1e780f10632 0x12c4108818f09a6 0x11a419b401987e6 0x88c20b83530996) (w 0xcd41628019046a 0x134c0f38513003a 0x8440c784b107e6 0x761a581e88033)) (q (w 0x204049820f0b31 0x3dc1f683cd07be 0xcc14b410f803e 0xf5c09781a68067) (w 0x6b606b81ac825f 0x6f40df816d01c5 0x5b6041800c81c7 0xe5a0f4c26f05c1)))))) (q (q (q (q (q (w 0xd40e1422388aa 0xae423d4035806e 0x70425740378562 0x8d627384aa8383) (w 0x111a0bac1750959 0x7d4202423985a2 0xbce148847c853b 0xafc2b5431988f6)) (q (w 0x63c2c2432f857a 0xaee15d83e4866f 0x6ac002c02f0009 0x104c1eb855909fa) (w 0x140dd433f8422 0xd762098005837a 0xd8e108820f022d 0xde602f82270191))) (q (q (w 0xde405a8057084d 0xe460fb847c871f 0x1502114c3530451 0xdb215ec2bd057e) (w 0x112a12dc42304b6 0x9761b3836d04ba 0x99a0f1c11103c5 0x5f416a42678416)) (q (w 0xb5616985a4857f 0xb6a169c2d307f9 0x15c20e5c1cb0596 0xdfc12580710252) (w 0x22e045848c8253 0x118a0cec19d0919 0x3ec24642db817e 0x6be0d7848c81f7)))) (q (q (q (w 0x12320d9c1b30919 0x6d424641b18362 0x6de0db848c836b 0x12321a9c4cd0919) (w 0x214246408f811e 0x236046848c810b 0x12320eac1d50919 0x73c24640ff81fe)) (q (w 0x7460e8848c839f 0x12320ccc1990919 0x404246419b8336 0x41e083848c8203) (w 0x12320d1c1a303ad 0x80c24641d7840a 0x816283848c8407 0x1232070c0e10919))) (q (q (w 0xd2424641fb83f6 0x57e0af848c8693 0x12320fec1fd0919 0x1544246439787ce) (w 0xebe27f848c8733 0x1232183c3070919 0xe34246404f809e 0x5e60bc848c871b)) (q (w 0x12321d9c4eb0919 0xdc424643b589ee 0xefe213848c86e3 0x123210cc2190919) (w 0x1124246432b8656 0xf162b9848c8787 0x12321e8c4610919 0x9fc2464087810e))))) (q (q (q (q (w 0xf7e26e848c84ff 0x12321f1c4430919 0xe8424640118022 0xe3e1c7848c8743) (w 0xf4a0bdc2e302f5 0xa21e9c45300fe 0x9541b743e78112 0xf9212ac37b0776)) (q (w 0x16340b88271067a 0xefa0b8c333066e 0x52a138c1fb0a1e 0x7ac14e43378336) (w 0xe3c1bc81fa853b 0xcec17d80dc867b 0x66c05840dd8666 0xbee055800c8163))) (q (q (w 0x6ca175c2eb0939 0x20c12b433b86e6 0x14dc1f240898112 0x69c13380ba84af) (w 0x2ee03f83d706ba 0x149a1b7c1f1083d 0x3442b282b70312 0x6642b4849286e7)) (q (w 0x22c0d843798916 0x149425a438f83ae 0x22c1c884b68777 0xe64183804b07be) (w 0x1214255439983ca 0xb0413443df896a 0x11dc06c805d0196 0x116421c820107be)))) (q (q (q (w 0xe2c18e838308b6 0x23427c84b50932 0x22c1c884b70742 0x42418a849680bb) (w 0x8140e184af01d2 0x12e4108849307c6 0x79425a820900ba 0x12aa02ec08d09f2)) (q (w 0x1741dd80cb81a2 0x116a02ec08b08fa 0x3541c2847d02c6 0x11dc05484ab019a) (w 0x13e41fd803f008e 0x6dc0d88107033a 0x79425a849900ba 0x17608384f8808f))) (q (q (w 0x122a023c18f008d 0x8da023c0470732 0xc940a041078196 0x117420e81070302) (w 0x12d4045847d070a 0xc1c0258101008e 0xe0c04880c0820f 0x11dc084830b009e)) (q (w 0x6040c881370282 0x124c183804b096a 0x13e0808107075e 0x16cc09b81090a55) (w 0x8dc06984aa8183 0x30423b8553083a 0x11c25a84870122 0xebc24983070096))))))) (q (q (q (q (q (q (w 0x40408381b30336 0x3342af40c1809e 0x41c02780c10152 0xc1c0258047096a) (w 0x1e00384f88097 0x13041bc817b095d 0x6cc04883fb0a9a 0x12d402580070742)) (q (w 0x1c1d081b3033a 0x11c27d400780ba 0x11f2027c04b0916 0xfe01f808b0196) (w 0x1e00380cd08ad 0x13c003803f0741 0x11dc17c84aa800f 0x12c2458047000e))) (q (q (w 0xf02003c4b508be 0x150c206403f8556 0xbda023c3c705be 0x12e1a78245087e) (w 0x95a027c2c70505 0x5541b3405d8a76 0x3060f6818b034e 0x168a065c1e70351)) (q (w 0xdbc13941078426 0x5360a681a6826f 0xbe0dd802f0379 0x16420b1c07f0a7d) (w 0x83c1dc417b805e 0x1b404e81bd07de 0x79c2be40038006 0x162410982cc80db)))) (q (q (q (w 0xd34264850d06ca 0x130c28184510996 0x864051409d88a6 0x67615883928317) (w 0x69e25482910971 0x6ce23a829108ed 0x84e00381d10925 0x130c22e841d0179)) (q (w 0x2f622d843908a6 0x86619985310aed 0x6c20a0c1410145 0x404051423786ee) (w 0x104c0e581de8203 0xe1422884cb08ba 0x77e164851a8397 0x28a022c0450145))) (q (q (w 0x97c093413d827a 0xbc00f8520848b 0x57c2d542578a96 0x11fa01ac199006a) (w 0xcac2378479019e 0x124012833b02f2 0x744066808d0152 0x115a012c09f0012)) (q (w 0xa4425540cf83a2 0x22c17984e882bf 0x144237417981a2 0x8d40bc80cd0152) (w 0x5212fc1d1013e 0x97c067803500e6 0x8d406981790152 0x27c00481d1019a))))) (q (q (q (q (w 0xa442504015804a 0xd602483e6804b 0xd8a024c329022d 0xd5411440738652) (w 0x37619380dc819f 0xcf208bc2d102e5 0x35c138417381ae 0x86618b821882f3)) (q (w 0x1652114c0ef0535 0xcd412d425f8622 0x6560ca80a284b7 0x28a07dc0fb0145) (w 0xc9405142718642 0xa0e19180a284e7 0x28a0c9c1930145 0x104051405380a6))) (q (q (w 0x3fe07f80a28083 0x28a0e9c1d30145 0x46c05141cf839e 0x47608e80a28237) (w 0x28a08fc11f0145 0x48c0514125824a 0x3f607e80a28247 0x28a081c1030145)) (q (w 0x75405141218242 0x4e609c80a283ab 0x28a09fc13f0145 0x4b40d140a38276) (w 0x4ee0818098825b 0xa020d1c42508b9 0x1be03785190572 0x114c26181690179)))) (q (q (q (w 0x116c21c82e104de 0x74c029813c817b 0x9be090800c82d3 0x956113835b04a9) (w 0x25c1f4800101ed 0x79c0f683cf076e 0x4540d481ab0a26 0x104c0dd8005037a)) (q (w 0x165c0e1400187ae 0x132c09182430122 0x116022800c812f 0x6da07bc2bd0745) (w 0x4f207fc08d01fe 0x4fa03ec14100fa 0x4160e181c9020a 0x67c0e1811b0295))) (q (q (w 0xeba0cfc1c7043a 0x840d541b78202 0x10403140238046 0x18e082813c8083) (w 0x11ca082c1a30705 0x5920d1c451087e 0x3f40b2c057032a 0x71e07d8204837b)) (q (w 0x21604d808501c1 0x3841da808d04dd 0x2160ea837d010a 0x2360e78203038d) (w 0x21204dc0fb0655 0x2160e981b7014e 0xdc0a480bd05b9 0x38a070c45b0872)))))) (q (q (q (q (q (w 0x75400341b78a2e 0x75404d83be800f 0x71e0c8836a8137 0x5f413682a70a65) (w 0xa5428841c982a6 0x8162ad80a88407 0x78210ec0d5013e 0x10c403c84f302fa)) (q (w 0x128c0db80ba82fb 0x1e4228843f0826 0x2ee22e835d0416 0xd3c1b68287057d) (w 0x8bc05d80c102aa 0x10c4082835d02fa 0x114421f8413083a 0x11741eb84590402))) (q (q (w 0xe141e982910962 0x124c0e9821c8177 0x155423e80530176 0xa441c2845d07ae) (w 0x134041826e8177 0x89404f80a90386 0x30606a805303a6 0x49c149825d0531)) (q (w 0x6ac0e480f50046 0x10fc229842d07ae 0xf3422c820108a2 0x1174209811307fe) (w 0xe1422d8439068e 0xbf4149844a824f 0xc2407181150062 0x2018c07900fe)))) (q (q (q (w 0x72409380f50456 0xf5c1a380310356 0x114421f8453085a 0x7c4148845b0872) (w 0x44c1ff83cd0966 0x7b41c2845d0826 0x8b4101400183ce 0x44c28983cf0002)) (q (w 0x11f420980c10afe 0x12c422e83d70aaa 0x12bc05d8291070a 0x702000c2910956) (w 0x600080318622 0x89408b82d50a81 0xe2c06d826b013e 0x67a03fc37d094e))) (q (q (w 0x50407e81030142 0x3440f784010302 0x240e9807f08f6 0x121423a827300a6) (w 0x1164100845b0872 0x1fe253838b0706 0x414050c01f052d 0x10fc12380bb8862)) (q (w 0x1502060c38308a2 0x36e06c81cd05a6 0x36c072834302c9 0x54c07480170132) (w 0x38e24e80090356 0xa207ac3430379 0x36c04c813b0482 0x38c03a80f501ca))))) (q (q (q (q (w 0x7b40f383ff079a 0x2cc13580c103ca 0x14c1eb84a10012 0x11742098113093a) (w 0x1dc2ae40c18706 0x30423d80d10796 0x1fc2488113048e 0x127c250848508ea)) (q (w 0x11741eb8413083a 0x116c21c8451087e 0xe2c1c184590402 0x15b203bc4a7093a) (w 0x35405481c30242 0x1fe0e9809f044a 0x812060c49100a6 0x64423a809f01b2))) (q (q (w 0x11ec06881ef0802 0xf5c24881d30182 0x14c24d838308ba 0xf5c29f859a8183) (w 0x8411e40e388ba 0x69413082eb04a6 0x79c28983f101c6 0x114c25f84a10176)) (q (w 0x104c089804b05ca 0x1174228843f048e 0x1ec23240218706 0x8406883cb0aba) (w 0x12840608113048e 0x11741eb8413083a 0x126c1c18451087e 0x8624d849f00ee)))) (q (q (q (w 0x1de23d80d101c1 0x130c16d82d706c1 0x7c037407b88a6 0x1244271843b048e) (w 0x840f8807700fe 0xf5c24c849f00a6 0xe0c228843f08ba 0xca010c0010936)) (q (w 0x10bc209810f00f6 0x10ec271801f08a2 0xce1c2845d07ae 0x424f83110041) (w 0xcc41af80f68003 0x3a407d830f077e 0xb9a010c1d70716 0x41a4406f8476))) (q (q (w 0xf0c1e8802080f7 0xa4c0c3402183aa 0x121c136802108fa 0x10fc22e841d0962) (w 0x12b4037857f08a2 0x10e422984bf000e 0xa44255838108b6 0x344010847c80df)) (q (w 0x12b4255848700de 0x672037c291000e 0x1bc0ee807f8666 0xa442558007095a) (w 0xa44257800100f6 0x15bc15d836c80df 0x47403e407b855a 0x14c0ea832b027a))))))))) (q (q (q (q (q (q (q (q (w 0x1be018806e8177 0x9cc08080850175 0xad400b82148177 0xdc40b580990552) (w 0x8406a84a70152 0x75424d84a10906 0x964228804b0116 0x402980bb093a)) (q (w 0x127c18884990906 0xf1419b401780de 0x7dc1cb81af094e 0x60408e840103ca) (w 0x2140a0813d00fa 0xc4424182730202 0x40ea8053093e 0x5c23d849b01a2))) (q (q (w 0x3440f9402180de 0x61c1a4849080fb 0x12c21c82a100fa 0x1174228845b083a) (w 0x126c068802104b2 0xc4424c84a10002 0x1bc00b847b093e 0x5e03b84a68003)) (q (w 0x1502010c1d309ad 0xc0c025c2bd0546 0x153c14881dd08fa 0x414182e3026e) (w 0x8d422e83d70aaa 0x5b405c406f870a 0x71c0ff847701be 0xaf4125834b06b6)))) (q (q (q (w 0xdec2a783050602 0x65428e40858506 0x6b403580890326 0xa8c007828f00b2) (w 0x121423b8217057a 0x3e06a838b00a6 0x1504044805b0a39 0x7fc10480910472)) (q (w 0x49408f827b037e 0x153c04282bd0212 0x11f40ee80d5001e 0x24148857f06de) (w 0x10e420980010506 0x155422c820108b6 0xe1422e83d708a6 0x16e14884ac801f))) (q (q (w 0x8d4037800f062e 0x5640b0832c801f 0x14c0e98169027e 0x400781230506) (w 0xd6c17f400f8012 0x66c07d800d0296 0x21c1e180ff046e 0xdec0eb808b071e)) (q (w 0xcc41c9406f83aa 0xb8c080808585e2 0xfdc0f481868177 0x1aa060c3470566) (w 0x38606b8057032a 0x71205dc2710175 0x73c091808d02c2 0xa7c06040e38332))))) (q (q (q (q (w 0x1bc23e826901a2 0x117420e857f0962 0x38c1c2845b0872 0x2414881dd0506) (w 0x16a07ac00f0002 0x3d415880bb00fe 0x3e11a800f0002 0x1d42b6855d08f5)) (q (w 0x95c13383dc80b7 0xe1422e84130102 0x48c010401f803e 0xcbc06f40218002) (w 0x31c0ff80610132 0x36400482550192 0x24072814b015a 0x2fc039406184aa))) (q (q (w 0x71c16f82750416 0x64414584c70a92 0x10e422e841d01a6 0xe1422c820108b6) (w 0x15c020856c80e7 0x95403080b9032a 0x1472020c0d50012 0x384035805b0326)) (q (w 0x150414780590086 0x354197804105a2 0x14c22e83d70012 0x40078385042e) (w 0xa8402781868083 0xda2021c0d100fa 0x12cc163804904c6 0xb7c170820b03da)))) (q (q (q (w 0xa2c26385b10abe 0x10423a80d30322 0x84248804308f6 0x128400082f5074a) (w 0x116c21c845d083a 0x12641c284590402 0x7a020c00f0936 0x6a401980f30006)) (q (w 0x2cc010849109c6 0x1040ee801703e2 0xe1422e841307ae 0x128400082f50932) (w 0x11ea001c00f0936 0x107421c804300de 0x241c4845d08b6 0xc07184910942))) (q (q (w 0x5e0008283001e 0x15e41ce80b10295 0x150407282d103b6 0xc0c2a782f1078a) (w 0x5c22782e30202 0xe2c1bd80090506 0x126c24c80010006 0x64c0bf4017801e)) (q (w 0xd6c08f822700be 0xc00080090136 0xe1c2800f00ee 0x157c16382c30b05) (w 0xa2c2a185b105be 0xc23a80d30322 0x12841c2845b0872 0x5c25384990936)))))) (q (q (q (q (q (w 0xe00780210922 0x7b40f381670285 0xa4425882ef09ea 0x10fc22e841d031e) (w 0x3e18e838908a2 0x19c03281770171 0x6b414780590112 0x3c069847700a2)) (q (w 0x167c16a8541057a 0xe9404f80d5039a 0xf5c2aa847d0012 0x15fc1be822508ba) (w 0xc1c584af070a 0x3e14884ab0522 0x3c00bc13703b9 0xf6c01e400f82be))) (q (q (w 0x3bc01584a3090a 0x15a40f1813301d6 0x63c18e81c10af6 0x116c21c83f90826) (w 0x1164100849508ba 0xc007838b070a 0xdbc0ee401f846a 0x7c00b402188a6)) (q (w 0x24401d8132802f 0x12f42b4818f0876 0xf5c00f80170976 0x4b422e841307f2) (w 0xc00781b9070a 0x36c04480b8801f 0x7fc2764017857a 0xd2c1ad83b106ce)))) (q (q (q (w 0x16b403c806c803f 0x11042c38163086a 0xe2422e83d707f2 0x7fc1a2402b863a) (w 0xb5415e82550792 0xce1c5837b044a 0xee171831f0605 0x10d408480e7049d)) (q (w 0x4a4044803b095a 0xaf42a08033003e 0x27c11281cd05aa 0xfe4007837b0012) (w 0x63c1c584590402 0xf5c2aa831901aa 0xa4418e838908ba 0xec025401f8006))) (q (q (w 0x80424281b3042e 0xe2422d843908b2 0xe2c2558003063a 0x7c2bf802b095a) (w 0x12c400785550632 0xe2422e83d70522 0x12ac0108003063a 0xc18e83890522)) (q (w 0x7e06e807a801f 0x78c09983510036 0x130c1fc818f0346 0x163c22c820108a6) (w 0xc741c4845d083a 0x7d40f5801e8043 0x107418e84fb0b62 0x80422984c308ba))))) (q (q (q (q (w 0x8200fc18f08b2 0x117420e856703d6 0x6d2010c31d0702 0x124a013c08f004e) (w 0xae00782910692 0x6fc104809101b5 0x51c24284770376 0x354045838b03ae)) (q (w 0x83c06e839a8067 0x7c010852d045a 0x6c22984c30562 0xfe40f1818f0266) (w 0x7e18e838108ba 0x11f406882930181 0x44420980330043 0x804258845d083a))) (q (q (w 0xe0422d843908b2 0x77414884ab063a 0x12ac258800f003e 0x12bc001802b0522) (w 0x103c2a0401f8522 0x11dc10b82bd0067 0xe2c0eb8147090a 0x1164100845b0872)) (q (w 0x354007808b003e 0xa44255831d0702 0xb3c1b3400f8006 0xc04182834b049a) (w 0x21201dc31f05c6 0xec084813101d2 0x11741fc82e3063e 0xc741c084590402)))) (q (q (q (w 0x3b40b884c48077 0x8641a0839b053a 0x12b419984150466 0x774158852d0076) (w 0x130c20984b1001e 0xdec22c820108a6 0xe0422e818f003e 0xa4401584ab063a)) (q (w 0x12c4010400f8006 0x117420e82910956 0xc741c0845b0872 0x3e001802b001e) (w 0x7e23d81490a01 0x63405f81e709b1 0x34c2a481c705f2 0x80422e841d063a))) (q (q (w 0x5a010c38508b2 0x6b402c828f0b5e 0x364169805101b6 0x5c222847a802f) (w 0xe940c7802108ea 0xc18e84a10012 0x124404f82250936 0xbea015c00f094e)) (q (w 0x56c0ac80b50052 0x1ac0328177032e 0x8fc028828f0ada 0xb4c2a08059035a) (w 0x127406a81cd08ea 0xe94214801f0042 0x117420e849b0942 0x27c1128003070a))))))) (q (q (q (q (q (q (w 0x7e015800f0922 0x861c5831d0909 0x139408581e70451 0x1d404981bb025e) (w 0x2400b84570412 0x3540dc812d0826 0x116c21c804308f6 0xe1422e841d0942)) (q (w 0x7c24d80030932 0x2dc2bc4017801e 0x127c10f832f0172 0x264053856900aa) (w 0x11d402880170122 0x10c23d80d50042 0x107424d84a10012 0x116c21c845d0826))) (q (q (w 0xc1c284590402 0x129c1c5801f0932 0x10c0504017801e 0x10e420e843b09c6) (w 0xf5c209809508b6 0x7c00b838508ba 0xc25084990936 0x7e1a48017801e)) (q (w 0xfe4209818f06b1 0xe24228843f08ba 0xcbc0194021863a 0x51c010849f042e) (w 0x16a423d84e903ae 0x11d400f84910086 0x1284253838b090a 0x117420e849b0932)))) (q (q (q (w 0x1164100845b0872 0x3c18e80170712 0xa2c02340298006 0x84277801b01a6) (w 0x44412381e30266 0x11741fc8413031e 0x116c21c8451087e 0x3200dc31d0712)) (q (w 0x5e41a98265006a 0x1ac032817703f6 0x3540458059035a 0x2bc0b9402180a2) (w 0x5640cb402b85a2 0x1ac032802102ee 0xac2a08059051e 0x1cc23a8051042e))) (q (q (w 0x124406a801b093e 0xa403b808b003e 0xc7425080090712 0x3c24d84990006) (w 0x55c1ca4003802e 0xae405e400f88ce 0x116c21c81f70a8a 0x8c1ab401781a2)) (q (w 0x144400283e10532 0x71a00dc295005e 0x7e282818d074e 0x86263844d038d) (w 0x7f2011c00903f5 0x242d540298012 0xbe004839e8057 0x1292004c0090255))))) (q (q (q (q (w 0x6142d340338522 0x53c1864035870e 0xd601a83e48077 0xf60f6814d0ac1) (w 0x106108817b09f9 0xa12021c28907a9 0x11e28983e5058a 0x69a012c0250961)) (q (w 0xd342ab40498006 0x13e00184a88097 0x18a02ac0710019 0x1240524057813e) (w 0x6040b7806880b3 0x3a406580a30082 0x126419f80050036 0xf427e83ad0212))) (q (q (w 0xa0c01281a70422 0xf5c21684cb00a6 0x114c228841d0826 0xbd411a838508ba) (w 0x15a002c0a50006 0x15fc0e9812306fe 0x1600280530506 0x4012c2910951)) (q (w 0x4fa020c0a5000a 0x15e0e1813d0436 0x70402082c904bd 0x10611a80a5000a) (w 0x12bc22884cb0095 0xe1400280010972 0x82025c041014a 0x94407081b3069a)))) (q (q (q (w 0x70c02b82090056 0x2a4041800d0242 0x27c06a8053009a 0x425c85550632) (w 0x74c02084af0932 0x11741eb804b0afe 0x12ac0528005070a 0x29400280310082)) (q (w 0x160f680468003 0x8600081830461 0x88c10682a9019d 0x2940ef857508ce) (w 0xc60f884510996 0x6c0f382af0069 0x6409784690b16 0x104c20e803d0422))) (q (q (w 0x114c216845d07ae 0x116410084510996 0x8d42bf80010706 0xc25c84990962) (w 0xce40e54019814a 0x640fc82b102a2 0xf5c25884990972 0xe0c22d843908ba)) (q (w 0x8d42bf80030002 0x11b42544019814a 0x132c11a80190522 0x15fc001838308a2) (w 0xabc0214019814a 0x138415b81e7000a 0x8d400080d305f2 0x3e40064005814a)))))) (q (q (q (q (q (w 0x30c00580ab04ee 0x88402f80390012 0x65a004c09f028a 0xaf4146821f02ba) (w 0x9ac0288009005e 0xc64004c3bd0002 0x10e400285a90366 0xe0c22e841d08b6)) (q (w 0x12c405280490006 0x2e00c84b70932 0xb41ec80790355 0x3c40b18435026a) (w 0x63c002800b02ea 0xfe420e80490962 0x116c21c845d07ae 0x29424c80010706))) (q (q (w 0xe0c22e83d70aaa 0x1262002c0a50932 0x8d400280a50342 0x142401f82dc800b) (w 0x7bc06880210312 0x116c21c845d083a 0x8d416485350942 0x41c184510996)) (q (w 0x1414880030952 0xba4086400b814a 0xb42c381ed0232 0x3c421a825b0a7a) (w 0x14d40d98009093a 0x7c18c85a9020e 0x6e411a800b0592 0xf5c1fc841d0032)))) (q (q (q (w 0x10fc22984bf08ba 0x116c21c84510996 0x12a41c184590402 0xa4425384a10006) (w 0x40c780a5000a 0xe0c01882348013 0x1414880030952 0x29418e8009014a)) (q (w 0x100c1b940018002 0x1e0008006800b 0x752004c0010425 0x14b4067400b8002) (w 0x3615883950756 0x924062827d032d 0x9ac1e28541051a 0x13e400681dd071a))) (q (q (w 0x12bc171831f04fe 0x11dc23480510af6 0x104c26184cb08fa 0x114406680d101a6) (w 0xe14292845d08a6 0x12e418e818f0422 0xc1de80070932 0x1e25a84930002)) (q (w 0xc01282ed0afd 0xe0038033000e 0x6c2003c31d0a45 0x40cc400d8002) (w 0x6e00081d68033 0xa200fc0010045 0x41d940218002 0x9600080868047))))) (q (q (q (q (w 0xe82008c0010021 0x40e840298002 0xbe000808a805b 0x52018c0010201) (w 0x40c540158002 0xd600080fe8067 0x9a01cc0010119 0x13c25240018002)) (q (w 0xe0018234804f 0x11d413981930271 0xc424d82c906ea 0xc4408d849903a6) (w 0x127c013834d094a 0x84018c0030022 0x10ca01ec0030066 0x129401383110592))) (q (q (w 0x7c01b849b0932 0x54019849b0062 0x129c0018011093e 0xa44004401f807a) (w 0x7e00f80030372 0x13540ec803b0489 0x80427d82b70b12 0x114422c841d0996)) (q (w 0x63c00a82e508ba 0xd3400f80030626 0xc0dc80088063 0xc4c04e80308013) (w 0x9c1898389003e 0x44250849f094a 0xa44004801f0006 0x11405440038012)))) (q (q (q (w 0x4615782068013 0x9401a84f90011 0x26017800b0036 0x14c01a84f90151) (w 0x240ee853903ca 0x26005802f01aa 0x2e23e80d10181 0x117420e84b10012)) (q (w 0x844234845b0872 0x12ac1c284510996 0x9626884b4803f 0x13c42b1801d0579) (w 0xc6c2bd84af077a 0xc00d84ad096a 0x1c16c802f01b2 0x104c0ee80250582))) (q (q (w 0x11dc10884590402 0x117420e801f04f2 0x126425583a5070a 0x12b403f800b096a) (w 0x10e422e841d0962 0x132c108846908b6 0x12d424c838508a2 0x32003c0030956)) (q (w 0x46c09080210052 0x77401c802b0386 0xe14004847d002e 0x2604f802d0032) (w 0x1074158800f00b9 0x132c22984c308ba 0x116c21c84e108a2 0xb14002400b870a)))))))) (q (q (q (w 0x8c23e82690596 0xadc008800b03ba 0x12c425680090636 0x138422e841d08a6) (w 0x116c21c84ab002a 0x1c2498003070a 0x1292002c499096a 0x1414882c909a2)) (q (w 0xe0018174800f 0x74c12f80970381 0x142c00080548013 0xc64104851f01ae) (w 0x4c29281e50752 0xa94004818f05de 0x141428482dd08ea 0x116c20e84cb0872))) (w 0x541f5845d08a2 0x6400184a50942 0xb2414880070afe 0x2c8235000a))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2700501 : (runProg 5 (evenMask 217) (s2700501,get4 s2700501 0) p2700501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  intro h12 h28 h32 h41 h44 h56 h58 h59 h64 h76 h79 h100 h108 h120 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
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
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2700501 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1543,Z3522,(R u1 Z5 1)⟩,⟨(R Z481 u12 12),Z2009,(R Z3995 u106 106),(R Z481 u12 12)⟩,⟨Z924,Z2642,Z924,Z924⟩,⟨Z1182,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z1182,Z1182⟩⟩,⟨⟨(R u1 Z44 1),(R u79 Z1596 79),Z3632,(R u1 Z44 1)⟩,⟨(R u76 Z546 76),(R u101 Z2317 101),(R Z4118 u106 106),(R u76 Z546 76)⟩,⟨Z970,Z2677,Z970,Z970⟩,⟨(R u121 Z1277 121),(R Z3209 u122 122),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z173,(R u100 Z1754 100),Z3816,Z173⟩,⟨(R u79 Z763 79),Z2382,(R u79 Z763 79),(R u79 Z763 79)⟩,⟨Z1041,Z2796,Z1041,Z1041⟩,⟨Z1375,Z3317,Z1375,Z1375⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1911 37),Z3868,(R u79 Z335 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2461 u44 44) u64 64),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1111 85),(R Z2855 u120 120),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u85 Z1493 85),Z3424,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1553,Z3564,(R u65 Z22 65)⟩,⟨(R u76 Z496 76),Z2026,(R Z4023 u106 106),(R u76 Z496 76)⟩,⟨Z936,Z2646,Z936,Z936⟩,⟨(R u32 Z1193 32),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨Z87,(R Z1601 u96 96),Z3668,Z87⟩,⟨(R u76 Z612 76),Z2332,(R Z4123 u106 106),(R u76 Z612 76)⟩,⟨Z982,(R u37 (R u21 Z2716 21) 37),Z982,Z982⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u76 Z178 76),(R u100 Z1797 100),Z3829,(R u76 Z178 76)⟩,⟨(R u79 Z774 79),Z2388,(R u79 Z774 79),(R u79 Z774 79)⟩,⟨(R u85 Z1066 85),(R Z2803 u120 120),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1391,Z3322,Z1391,Z1391⟩⟩,⟨⟨Z404,(R u101 Z1941 101),Z3879,Z404⟩,⟨Z883,(R (R Z2563 u49 49) u58 58),Z883,Z883⟩,⟨(R u21 Z1131 21),(R (R u56 Z2883 56) u64 64),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u32 Z1503 32),Z3488,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1560 32),Z3577,(R u65 Z31 65)⟩,⟨Z512,(R u57 (R u41 Z2067 41) 57),(R Z4054 u106 106),Z512⟩,⟨Z945,(R u56 Z2652 56),Z945,Z945⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u121 Z3143 121),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u1 Z103 1),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3756,(R u1 Z103 1)⟩,⟨(R u79 Z660 79),Z2341,(R Z4127 u107 107),(R u79 Z660 79)⟩,⟨(R Z1011 u28 28),Z2753,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R Z1337 u122 122),Z3245,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u108 (R u100 Z1861 100) 108),Z3858,(R u100 (R u76 Z185 76) 100)⟩,⟨(R u32 Z793 32),(R u79 Z2424 79),(R u32 Z793 32),(R u32 Z793 32)⟩,⟨(R u21 Z1080 21),(R u56 Z2813 56),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u76 Z1423 76),Z3328,(R u76 Z1423 76),(R u76 Z1423 76)⟩⟩,⟨⟨(R u65 Z434 65),(R u37 Z1961 37),Z3899,(R u65 Z434 65)⟩,⟨Z898,(R Z2589 u122 122),Z898,Z898⟩,⟨(R u21 Z1144 21),(R u121 Z2936 121),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u32 Z1513 32),Z3501,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1579 u15 15),Z3615,(R u1 Z37 1)⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z2143 u44 44) u58 58),(R (R Z4114 u106 106) u107 107),(R u79 (R u76 Z539 76) 79)⟩,⟨Z962,(R u56 Z2660 56),Z962,Z962⟩,⟨(R u121 Z1265 121),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z139,(R u101 (R u65 Z1704 65) 101),Z3763,Z139⟩,⟨Z720,Z2345,(R Z4132 u107 107),Z720⟩,⟨Z1037,(R u56 Z2767 56),Z1037,Z1037⟩,⟨Z1341,Z3262,Z1341,Z1341⟩⟩,⟨⟨Z288,(R u101 (R Z1904 u69 69) 101),Z3862,Z288⟩,⟨(R u79 (R u76 Z808 76) 79),Z2444,(R u79 (R u76 Z808 76) 79),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u85 Z1103 85),Z2849,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u85 Z1482 85),Z3351,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨Z469,(R u101 Z1995 101),(R Z3909 u112 112),Z469⟩,⟨Z908,(R (R Z2616 u49 49) u59 59),Z908,Z908⟩,⟨(R u85 Z1166 85),(R (R u121 (R Z2945 u105 105) 121) u122 122),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1518,Z3515,Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1544,Z3524,(R u1 Z9 1)⟩,⟨(R u76 Z486 76),(R u56 Z2019 56),(R Z3996 u106 106),(R u76 Z486 76)⟩,⟨Z925,Z2643,Z925,Z925⟩,⟨(R u32 Z1187 32),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z45 1),Z1597,Z3639,(R u1 Z45 1)⟩,⟨(R u79 Z550 79),(R Z2325 u105 105),(R Z4119 u106 106),(R u79 Z550 79)⟩,⟨Z971,(R u100 Z2683 100),Z971,Z971⟩,⟨Z1288,(R Z3210 u122 122),Z1288,Z1288⟩⟩,⟨⟨(R u100 Z174 100),Z1765,Z3817,(R u100 Z174 100)⟩,⟨(R u79 Z771 79),Z2383,(R u79 Z771 79),(R u79 Z771 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2797,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1388,Z3318,Z1388,Z1388⟩⟩,⟨⟨Z400,(R u37 Z1913 37),Z3874,Z400⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2516 121),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1112 85),(R Z2856 u120 120),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1496,Z3427,Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1554 32),Z3568,(R u65 Z23 65)⟩,⟨(R u76 Z497 76),(R u56 Z2031 56),(R Z4024 u107 107),(R u76 Z497 76)⟩,⟨Z941,Z2647,Z941,Z941⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u121 Z3132 121),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1608 32),Z3670,(R u1 Z90 1)⟩,⟨(R u79 Z645 79),Z2333,(R (R Z4124 u107 107) u112 112),(R u79 Z645 79)⟩,⟨Z988,(R u101 (R u85 Z2736 85) 101),Z988,Z988⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u76 Z181 76),(R u100 Z1801 100),Z3830,(R u76 Z181 76)⟩,⟨(R u79 Z775 79),Z2390,(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2806,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1392,Z3323,Z1392,Z1392⟩⟩,⟨⟨Z405,Z1957,Z3880,Z405⟩,⟨Z894,(R (R Z2565 u49 49) u58 58),Z894,Z894⟩,⟨(R u21 Z1133 21),(R (R u56 Z2884 56) u64 64),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u32 Z1504 32),Z3491,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1562 32),Z3579,(R u65 Z32 65)⟩,⟨Z528,(R u57 (R u41 Z2070 41) 57),(R Z4055 u107 107),Z528⟩,⟨Z954,(R u56 Z2654 56),Z954,Z954⟩,⟨Z1214,(R u121 Z3144 121),Z1214,Z1214⟩⟩,⟨⟨(R u1 Z104 1),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3760,(R u1 Z104 1)⟩,⟨Z671,Z2342,(R Z4128 u107 107),Z671⟩,⟨(R Z1014 u28 28),(R u56 Z2764 56),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1338 u122 122),Z3252,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u37 Z1875 37),Z3859,(R u100 (R u76 Z187 76) 100)⟩,⟨(R u32 Z797 32),(R u79 Z2428 79),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨(R u21 Z1081 21),(R u56 Z2814 56),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u76 Z1428 76),Z3331,(R u76 Z1428 76),(R u76 Z1428 76)⟩⟩,⟨⟨(R Z455 u105 105),(R u37 Z1969 37),Z3905,(R Z455 u105 105)⟩,⟨Z901,(R Z2591 u122 122),Z901,Z901⟩,⟨(R u85 Z1156 85),(R u121 Z2938 121),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u32 Z1514 32),Z3508,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u79 Z1591 79),Z3616,(R u1 Z38 1)⟩,⟨(R u76 Z541 76),(R (R Z2195 u44 44) u59 59),(R (R Z4115 u106 106) u112 112),(R u76 Z541 76)⟩,⟨Z967,Z2662,Z967,Z967⟩,⟨(R u121 Z1268 121),(R (R Z3184 u58 58) u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z141,Z1729,Z3776,Z141⟩,⟨Z723,Z2346,(R Z4134 u112 112),Z723⟩,⟨Z1038,(R u56 Z2768 56),Z1038,Z1038⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z3263,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z293,(R u37 Z1906 37),Z3863,Z293⟩,⟨(R u76 Z814 76),(R (R Z2456 u44 44) u64 64),(R u76 Z814 76),(R u76 Z814 76)⟩,⟨(R u85 Z1104 85),Z2850,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u85 Z1487 85),Z3357,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z476,(R u101 Z1996 101),(R Z3950 u106 106),Z476⟩,⟨Z920,(R (R Z2618 u49 49) u59 59),Z920,Z920⟩,⟨(R u85 Z1170 85),(R u121 Z3036 121),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1532,Z3517,Z1532,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1545,Z3525,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u76 Z488 76),Z2020,(R Z3997 u107 107),(R u76 Z488 76)⟩,⟨Z927,Z2644,Z927,Z927⟩,⟨(R u56 Z1189 56),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z64 65),(R u79 Z1598 79),Z3661,(R u65 Z64 65)⟩,⟨(R u79 Z555 79),Z2329,(R (R Z4121 u106 106) u124 124),(R u79 Z555 79)⟩,⟨Z972,(R u100 Z2689 100),Z972,Z972⟩,⟨Z1305,Z3211,Z1305,Z1305⟩⟩,⟨⟨(R u76 Z175 76),Z1782,Z3823,(R u76 Z175 76)⟩,⟨(R u79 Z772 79),Z2385,(R u79 Z772 79),(R u79 Z772 79)⟩,⟨(R u85 Z1060 85),Z2799,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1389,Z3319,Z1389,Z1389⟩⟩,⟨⟨Z401,(R u101 Z1936 101),Z3875,Z401⟩,⟨(R u85 (R u65 Z873 65) 85),Z2541,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1128,(R (R u56 Z2880 56) u64 64),Z1128,Z1128⟩,⟨Z1500,Z3428,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1557 32),Z3570,(R u65 Z26 65)⟩,⟨(R u76 Z499 76),(R u100 Z2044 100),(R Z4039 u106 106),(R u76 Z499 76)⟩,⟨Z943,(R u56 Z2648 56),Z943,Z943⟩,⟨(R u32 Z1199 32),(R u121 Z3137 121),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1609 32),Z3708,(R u1 Z91 1)⟩,⟨(R u79 Z647 79),Z2335,(R Z4125 u107 107),(R u79 Z647 79)⟩,⟨Z989,(R u101 (R u85 Z2742 85) 101),Z989,Z989⟩,⟨Z1328,(R (R (R Z3234 u59 59) u61 61) u64 64),Z1328,Z1328⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u108 (R u100 Z1846 100) 108),Z3832,(R u100 (R u76 Z182 76) 100)⟩,⟨Z777,Z2394,Z777,Z777⟩,⟨(R u21 Z1077 21),(R u56 Z2811 56),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1393,Z3325,Z1393,Z1393⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z1959 37),Z3881,(R u1 Z408 1)⟩,⟨Z896,(R Z2567 u58 58),Z896,Z896⟩,⟨(R u21 Z1140 21),(R (R u56 Z2885 56) u64 64),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u32 Z1511 32),Z3495,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1566,Z3610,(R (R u65 Z34 65) u69 69)⟩,⟨Z532,(R u57 (R u41 Z2074 41) 57),(R Z4082 u106 106),Z532⟩,⟨Z956,Z2656,Z956,Z956⟩,⟨Z1220,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1220,Z1220⟩⟩,⟨⟨(R u65 Z116 65),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3761,(R u65 Z116 65)⟩,⟨Z718,Z2343,(R (R Z4130 u107 107) u124 124),Z718⟩,⟨(R Z1015 u28 28),(R u56 Z2765 56),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1339 u122 122),Z3260,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z284,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3860,Z284⟩,⟨(R u79 (R u76 Z804 76) 79),(R (R Z2429 u107 107) u112 112),(R u79 (R u76 Z804 76) 79),(R u79 (R u76 Z804 76) 79)⟩,⟨(R u21 Z1083 21),(R u56 Z2815 56),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u76 Z1434 76),Z3337,(R u76 Z1434 76),(R u76 Z1434 76)⟩⟩,⟨⟨Z459,(R u37 Z1972 37),(R Z3907 u106 106),Z459⟩,⟨Z903,Z2594,Z903,Z903⟩,⟨(R u85 Z1157 85),(R u121 Z2939 121),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u32 Z1515 32),Z3510,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1592,Z3619,(R u1 Z39 1)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u37 Z2278 37),(R Z4116 u106 106),(R u79 (R u76 Z543 76) 79)⟩,⟨Z968,(R u56 Z2665 56),Z968,Z968⟩,⟨(R u121 Z1271 121),Z3199,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z1734 u33 33) u36 36),Z3780,(R (R Z163 u12 12) u36 36)⟩,⟨(R u79 Z757 79),Z2365,(R Z4139 u112 112),(R u79 Z757 79)⟩,⟨Z1039,Z2770,Z1039,Z1039⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1907 37),Z3864,(R u79 Z331 79)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2458 u44 44) u64 64),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1105 85),Z2851,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u85 Z1488 85),Z3412,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩,⟨⟨Z478,(R u101 Z1998 101),(R Z3951 u107 107),Z478⟩,⟨Z922,(R Z2619 u59 59),Z922,Z922⟩,⟨(R u85 Z1171 85),(R u121 Z3038 121),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1533,Z3519,Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1546,Z3563,(R u65 Z19 65)⟩,⟨Z491,(R u56 Z2025 56),(R Z3998 u107 107),Z491⟩,⟨Z929,Z2645,Z929,Z929⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u65 Z67 65),(R u79 Z1599 79),Z3665,(R u65 Z67 65)⟩,⟨(R u108 (R u76 Z595 76) 108),Z2330,(R Z4122 u106 106),(R u108 (R u76 Z595 76) 108)⟩,⟨Z980,(R u37 (R u21 Z2710 21) 37),Z980,Z980⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3231,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1785,Z3825,(R u100 (R u76 Z176 76) 100)⟩,⟨(R u79 Z773 79),Z2387,(R u79 Z773 79),(R u79 Z773 79)⟩,⟨(R u85 Z1062 85),(R Z2802 u120 120),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1390,Z3321,Z1390,Z1390⟩⟩,⟨⟨Z402,(R u101 Z1937 101),Z3876,Z402⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2562 u49 49) u58 58),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1130 21),(R (R u56 Z2881 56) u64 64),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u32 Z1501 32),Z3430,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1558 32),Z3572,(R u65 Z27 65)⟩,⟨Z502,(R u100 Z2050 100),(R Z4040 u107 107),Z502⟩,⟨Z944,Z2649,Z944,Z944⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u121 Z3138 121),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1614 32),Z3716,(R u1 Z102 1)⟩,⟨(R u79 Z648 79),Z2340,(R Z4126 u107 107),(R u79 Z648 79)⟩,⟨Z990,(R u101 (R u85 Z2746 85) 101),Z990,Z990⟩,⟨(R Z1336 u122 122),(R (R Z3236 u59 59) u64 64),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u76 Z184 76),(R u108 (R u100 Z1852 100) 108),Z3854,(R u76 Z184 76)⟩,⟨(R u32 Z791 32),Z2399,(R u32 Z791 32),(R u32 Z791 32)⟩,⟨(R u21 Z1078 21),(R u56 Z2812 56),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1422,Z3326,Z1422,Z1422⟩⟩,⟨⟨(R u41 (R u1 Z415 1) 41),(R u37 Z1960 37),Z3896,(R u41 (R u1 Z415 1) 41)⟩,⟨Z897,(R Z2588 u122 122),Z897,Z897⟩,⟨(R u21 Z1142 21),(R u121 Z2935 121),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u32 Z1512 32),Z3500,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨Z35,Z1571,Z3614,Z35⟩,⟨(R (R Z534 u12 12) u15 15),(R u57 (R u41 Z2080 41) 57),(R Z4084 u107 107),(R (R Z534 u12 12) u15 15)⟩,⟨Z959,(R u56 Z2658 56),Z959,Z959⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3762,(R u65 Z117 65)⟩,⟨Z719,Z2344,(R Z4131 u107 107),Z719⟩,⟨Z1036,(R u56 Z2766 56),Z1036,Z1036⟩,⟨(R Z1340 u122 122),Z3261,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z287,(R u101 Z1890 101),Z3861,Z287⟩,⟨(R u79 Z805 79),Z2439,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨(R u21 Z1085 21),Z2832,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R Z1442 u96 96) u124 124),Z3339,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩⟩,⟨⟨Z465,(R u101 Z1986 101),(R Z3908 u107 107),Z465⟩,⟨Z906,(R (R Z2615 u49 49) u59 59),Z906,Z906⟩,⟨(R u85 Z1158 85),(R u121 Z2943 121),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u32 Z1516 32),Z3512,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u79 Z1595 79),Z3620,(R u1 Z43 1)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u41 (R u37 Z2287 37) 41),(R Z4117 u106 106),(R u79 (R u76 Z544 76) 79)⟩,⟨Z969,(R u100 Z2676 100),Z969,Z969⟩,⟨(R u121 Z1274 121),(R Z3207 u122 122),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u76 Z172 76),(R u100 Z1750 100),Z3784,(R u76 Z172 76)⟩,⟨(R u79 Z759 79),Z2375,(R u79 Z759 79),(R u79 Z759 79)⟩,⟨Z1040,Z2778,Z1040,Z1040⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1908 37),Z3866,(R u79 Z334 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2460 u44 44) u64 64),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1107 85),Z2852,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u85 Z1490 85),Z3418,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z479,(R u101 Z2000 101),(R Z3952 u112 112),Z479⟩,⟨Z923,Z2641,Z923,Z923⟩,⟨Z1180,(R u121 Z3040 121),Z1180,Z1180⟩,⟨Z1536,Z3521,Z1536,Z1536⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2700501 ok2700501)
