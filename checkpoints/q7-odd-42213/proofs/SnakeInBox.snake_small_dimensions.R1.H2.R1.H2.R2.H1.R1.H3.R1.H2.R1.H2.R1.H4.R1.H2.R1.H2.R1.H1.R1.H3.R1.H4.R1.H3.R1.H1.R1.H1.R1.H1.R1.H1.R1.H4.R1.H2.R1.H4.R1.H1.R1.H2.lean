import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s2697845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354743648356) (lf 57349) (lf 57349)) (lf 216195324652584968) (lf 6510223439) (lf 69827176546398)) (node (lf 9887797112474236461060) (lf 16040583343) (lf 122060556427418) (lf 3309875)) (node (lf 14429659287) (lf 12819341499) (lf 9445746397716005191888) (lf 10200834072)) (node (lf 53328528744465) (lf 14430036103) (lf 7315497005) (lf 15771959336))) (node (node (node (lf 303109) (lf 17047715966) (lf 303109) (lf 303109)) (lf 8560118009301034123400) (lf 6107603027) (lf 141304291852512)) (node (lf 2951695233922430500872) (lf 97318524493969) (lf 123709890928845) (lf 3195211)) (node (lf 101715094462601) (lf 1564735) (lf 486444291670442020) (lf 10469269532)) (node (lf 417827) (lf 647245) (lf 140203773452463) (lf 13087719478))) (node (node (lf 10134560903) (lf 1925307) (lf 999917878962077846) (lf 3293453)) (node (lf 5704458259) (lf 34638307680295) (lf 69825364418639) (lf 3342691)) (node (lf 1286173) (lf 1144019321196298414) (lf 127558852591782) (lf 11275624488)) (node (lf 95119098552453) (lf 5436448837) (lf 811091) (lf 1597547))) (node (node (lf 9740061028098481635332) (lf 8707709976289488437388) (lf 16711885013) (lf 3260709)) (node (lf 1237015) (lf 136901614297269) (lf 140202699579599) (lf 10939924496)) (node (lf 10403111055) (lf 1459221259950268420) (lf 16712016103) (lf 1925283)) (node (lf 88858040197222780681601030) (lf 1695823) (lf 17249018041) (lf 126458199326806)))) (node (node (node (node (lf 1204357) (lf 15772467302) (lf 1204357) (lf 1204357)) (lf 468400752277356552) (lf 5436448785) (lf 141304358887647)) (node (lf 112710479126669) (lf 3288719401) (lf 51133398294557) (lf 3350935)) (node (lf 12282159251) (lf 4094124085) (lf 9445746397715736690848) (lf 100065759117336)) (node (lf 10805813401) (lf 14027382921) (lf 1067481769849749676) (lf 100067638165556))) (node (node (lf 11074084997) (lf 876589) (lf 1744981) (lf 3195139)) (node (lf 6493974569610265067656) (lf 3691421747) (lf 123709890863261) (lf 3342667)) (node (lf 972878685320454294) (lf 8523341879) (lf 57731273252903) (lf 100066027552796)) (node (lf 1351717) (lf 876635) (lf 1144045712696787118) (lf 125356540198966))) (node (node (lf 13355835527) (lf 4094042157) (lf 122060220711062) (lf 3211543)) (node (lf 1946361861) (lf 34088551858198) (lf 123710025195735) (lf 3285391)) (node (lf 51131384602653) (lf 4094042145) (lf 7047274597) (lf 12215148598)) (node (lf 125905424130181) (lf 7315497029) (lf 2072825) (lf 17047249022))) (node (node (lf 10268778631) (lf 4228243495) (lf 136904298930329) (lf 3227943)) (node (lf 47830433718279) (lf 101716973658265) (lf 9371954918371161194702) (lf 13087408144)) (node (lf 14966841495) (lf 14295801989) (lf 16712016041) (lf 2064547)) (node (lf 127005338443943) (lf 6375989319) (lf 8523833403) (lf 16913186902)))) (node (node (node (node (lf 1335431) (lf 16643981419) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 14027448465) (lf 140754602934462)) (node (lf 918828892453732493) (lf 3288703017) (lf 51132995575837) (lf 3342661)) (node (lf 14429642887) (lf 4094009373) (lf 1876069) (lf 123155503644696)) (node (lf 15100813465) (lf 14027366537) (lf 7449927759) (lf 123157382692916))) (node (node (lf 1105927) (lf 10994736881380318609442) (lf 1761367) (lf 3293443)) (node (lf 7674638256168252833928) (lf 3691405331) (lf 139103053652125) (lf 3277149)) (node (lf 1270046982634954770) (lf 11732696719070832541742) (lf 495453140528414790) (lf 123155772080156)) (node (lf 55528894308389) (lf 1794253) (lf 60480388137040) (lf 136351656640566))) (node (node (lf 7305658333200028598407) (lf 7315365933) (lf 15101272279) (lf 3326231)) (node (lf 5704458245) (lf 105015777091735) (lf 140202833862871) (lf 3187075)) (node (lf 846764701413228684) (lf 4161142816) (lf 7047274537) (lf 14362001443)) (node (lf 1368103) (lf 3984911095072614285324) (lf 2072805) (lf 126458065109076))) (node (node (lf 92919001325701) (lf 7449600047) (lf 6376104027) (lf 3195179)) (node (lf 10256632912558071889926) (lf 1116994424628740248) (lf 53332689952801) (lf 125353990062096)) (node (lf 999903581619568782) (lf 1630279) (lf 909419) (lf 100066832859176)) (node (lf 100617059360903) (lf 14966989007) (lf 17249050813) (lf 15033262176)))) (node (node (node (node (lf 873787397950718084) (lf 17046683755) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521225897) (lf 123709085556881) (lf 141304358969569)) (node (lf 13892968591) (lf 3288670225) (lf 139103322218715) (lf 3260743)) (node (lf 2214797335) (lf 103915996946589) (lf 59930162274341) (lf 15771828248)) (node (lf 123705863938193) (lf 1044949476048404616) (lf 69826438291535) (lf 15772057652))) (node (node (lf 1543626759) (lf 1433763) (lf 51682885648406) (lf 3178761)) (node (lf 10403111059) (lf 32988906012708) (lf 53332690001999) (lf 3318163)) (node (lf 12550643867) (lf 12819292335) (lf 131407143297191) (lf 136349911810076)) (node (lf 55528894275589) (lf 1794243) (lf 59380607877168) (lf 14362894422))) (node (node (lf 22541666164741) (lf 11611185293) (lf 14564384921) (lf 3326241)) (node (lf 5704687645) (lf 101167352037526) (lf 17114603743) (lf 3309947)) (node (lf 10805797015) (lf 1613893) (lf 66527500738601) (lf 15302156388)) (node (lf 56628540153895) (lf 15906480325) (lf 1876149) (lf 16913170516))) (node (node (lf 10268844169) (lf 12819226791) (lf 4501428942933745877018) (lf 3326251)) (node (lf 100615582834835) (lf 8254890043) (lf 53332488618016) (lf 136349106503696)) (node (lf 2214830105) (lf 1468229558850871302) (lf 1958123) (lf 123156577386536)) (node (lf 8486285992611741450374) (lf 16040845519) (lf 69827243663455) (lf 139653010145376))))) (node (node (node (node (node (lf 155655) (lf 16913301604) (lf 155655) (lf 155655)) (lf 468400752277372964) (lf 53331750412305) (lf 69827176546366)) (node (lf 9887797121271134789636) (lf 16040452239) (lf 1810525) (lf 3277117)) (node (lf 100615582834823) (lf 12685107355) (lf 8302034753247350751392) (lf 10939990040)) (node (lf 6509830169) (lf 15503777927) (lf 13429720636300764741676) (lf 136350717116456))) (node (node (lf 565253) (lf 8560118009301034107016) (lf 5704933395) (lf 141304157634784)) (node (lf 2951695242168969052168) (lf 97318390276241) (lf 139103322218709) (lf 3244363)) (node (lf 119309428007063) (lf 4228341815) (lf 486445941139210276) (lf 10940022812)) (node (lf 811043) (lf 745549) (lf 140203773255855) (lf 116560447045686))) (node (node (lf 11208302727) (lf 1053944579064430754) (lf 122060287959190) (lf 3178773)) (node (lf 3557007379) (lf 34638307680279) (lf 12913153249393756520526) (lf 3309933)) (node (lf 4093878299) (lf 4228358193) (lf 1071984270166769830) (lf 12080021539)) (node (lf 125905692598437) (lf 6241787981) (lf 811059) (lf 1925315))) (node (node (lf 92918464454791) (lf 3288719399) (lf 14564368537) (lf 3309861)) (node (lf 30238247673875) (lf 101717107875993) (lf 14967038159) (lf 92368640737296)) (node (lf 14966546583) (lf 14295867589) (lf 15638257833) (lf 16643981347)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 141303956185305) (lf 14362173526)))) (node (node (node (node (lf 1335429) (lf 136354877866086) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 6510223377) (lf 141304358756543)) (node (lf 95118293049477) (lf 26941189333009) (lf 53332555767885) (lf 3178821)) (node (lf 14429642899) (lf 4094124061) (lf 9445746396616225063072) (lf 13087473688)) (node (lf 10805813393) (lf 15638143175) (lf 1135037413930401964) (lf 13087703092))) (node (node (lf 13221568645) (lf 876591) (lf 6241820741) (lf 3227907)) (node (lf 7674566190327676371080) (lf 3959857203) (lf 139103322218653) (lf 3178833)) (node (lf 972878684850667656) (lf 8523341871) (lf 61029808365639) (lf 13087506460)) (node (lf 29140078370853) (lf 1486246157188972620) (lf 7449976913) (lf 126456051843126))) (node (node (lf 11208417415) (lf 7315267629) (lf 123709622509781) (lf 3227927)) (node (lf 3557007385) (lf 30239925518358) (lf 140202833862875) (lf 3309935)) (node (lf 6241624093) (lf 34088887386144) (lf 66527500755045) (lf 1597603)) (node (lf 99517413499013) (lf 5167947789) (lf 2040037) (lf 117661971955796))) (node (node (lf 11342520455) (lf 3154436111) (lf 16711884953) (lf 3309863)) (node (lf 47832447000599) (lf 136901614280857) (lf 1843297) (lf 116557896908816)) (node (lf 855771900466610318) (lf 15369543813) (lf 1117020816129425576) (lf 17046683683)) (node (lf 100616656707719) (lf 7449731143) (lf 8255135803) (lf 139652339056726)))) (node (node (node (node (lf 1597575) (lf 16644923512) (lf 1597575) (lf 1597575)) (lf 101716168335497) (lf 123709085573265) (lf 1153061708313116862)) (node (lf 9731956871) (lf 26941055115281) (lf 12839366271999406604316) (lf 3162439)) (node (lf 14429905047) (lf 11658617006051033448476) (lf 59930162520133) (lf 125354526933016)) (node (lf 15100813457) (lf 15638143185) (lf 7449927727) (lf 125356405981236))) (node (node (lf 1543577607) (lf 1433773) (lf 47834326425623) (lf 3318163)) (node (lf 1204243) (lf 92484965266054652776169490) (lf 1826911) (lf 3342685)) (node (lf 1270064574820999186) (lf 12819325111) (lf 495453140528414758) (lf 125354795368476)) (node (lf 55528088969221) (lf 1695939) (lf 60480388137008) (lf 16912924726))) (node (node (lf 1122313) (lf 3984766962290204639244) (lf 136904298930391) (lf 3244315)) (node (lf 5704687641) (lf 855785096552431766) (lf 15101321431) (lf 3195259)) (node (lf 990879889489084556) (lf 4026925088) (lf 66527500754985) (lf 14362632278)) (node (lf 30239724216359) (lf 14027432133) (lf 2072789) (lf 14227955796))) (node (node (lf 10268778629) (lf 4058562945784431820814) (lf 6241869907) (lf 3244331)) (node (lf 10256777027746147745798) (lf 1116994424494424216) (lf 53332622934096) (lf 126453501706256)) (node (lf 999903581619536014) (lf 56630687948871) (lf 876643) (lf 13087604776)) (node (lf 127005875364007) (lf 16040730831) (lf 141304224522429) (lf 15772418144)))) (node (node (node (node (lf 1089541) (lf 17047576702) (lf 1089541) (lf 1089541)) (lf 128104984289417) (lf 15101206673) (lf 141304224751841)) (node (lf 927837190414786694) (lf 401449) (lf 123709890977949) (lf 3293511)) (node (lf 1677910025) (lf 139100905971869) (lf 486445941139456068) (lf 136349643374616)) (node (lf 123705863905425) (lf 1044953874094915720) (lf 69826438291503) (lf 136351522422836))) (node (node (lf 2617434119) (lf 1532079) (lf 47834259308566) (lf 3211529)) (node (lf 10335994003) (lf 103916265447589) (lf 69825498701911) (lf 3342687)) (node (lf 14698127515) (lf 140200551833775) (lf 130857454854342) (lf 16912711708)) (node (lf 88255274378863047984037892) (lf 1925339) (lf 1007715) (lf 15033983072))) (node (node (lf 22541666230281) (lf 15906218149) (lf 136903762043033) (lf 3178789)) (node (lf 5704687621) (lf 104465886920854) (lf 140202699612375) (lf 3342715)) (node (lf 12819112087) (lf 55531042086981) (lf 8121032745) (lf 15436374118)) (node (lf 56627600613383) (lf 15906611405) (lf 1745077) (lf 139652204838996))) (node (node (lf 11342585993) (lf 11745419407) (lf 14967087323) (lf 3195187)) (node (lf 118207768879251) (lf 4228341811) (lf 141302345474265) (lf 16912613392)) (node (lf 2214830097) (lf 14430101703) (lf 1941613) (lf 125355600674856)) (node (lf 8486322024707295297670) (lf 16040714383) (lf 69827243663423) (lf 126459138850916))))) (node (node (node (node (node (lf 1161947396767268868) (lf 139653278580836) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 468396903785332744) (lf 6510223437) (lf 69827176415294)) (node (lf 86321394720901) (lf 8781505959783715618958) (lf 53332555817045) (lf 3326269)) (node (lf 118207768879239) (lf 104466222637210) (lf 9445746397716005191840) (lf 92369177608216)) (node (lf 6509830161) (lf 127008023044231) (lf 139104127590605) (lf 16912810024))) (node (node (lf 4630814725) (lf 385069) (lf 6107619411) (lf 3162371)) (node (lf 114910844559501) (lf 97318457409704) (lf 123709890928797) (lf 3260747)) (node (lf 828750302635278472) (lf 8523341883) (lf 1062977070777794724) (lf 92369446043676)) (node (lf 1351843) (lf 745551) (lf 1144045712696983758) (lf 117659958689846))) (node (node (lf 13355786375) (lf 1417261) (lf 118761685827734) (lf 3227925)) (node (lf 5704491027) (lf 34638307581975) (lf 12913288357932669026382) (lf 3342701)) (node (lf 4093911069) (lf 4228358177) (lf 130857387475110) (lf 12080930868)) (node (lf 99517145063557) (lf 7315529805) (lf 679987) (lf 16644595832))) (node (node (lf 9731907719) (lf 4228259887) (lf 16711950553) (lf 3326245)) (node (lf 47830433718291) (lf 136901614297257) (lf 17114587351) (lf 98965710602256)) (node (lf 12819062927) (lf 15369609413) (lf 16712016101) (lf 16644333688)) (node (lf 88859811120685952352403462) (lf 6376005711) (lf 1153058409375531192) (lf 15772336214)))) (node (node (node (node (lf 1597573) (lf 16913317990) (lf 1597573) (lf 1597573)) (lf 101716705222823) (lf 12396644407632502292496) (lf 140754603065566)) (node (lf 112710479093893) (lf 3288719401) (lf 53332555767837) (lf 3227973)) (node (lf 118209782145171) (lf 4094074925) (lf 6913040483) (lf 116558433779736)) (node (lf 15100813469) (lf 14564253833) (lf 1957999) (lf 116560312827956))) (node (node (lf 13221798021) (lf 483363) (lf 50583239802948) (lf 3252619)) (node (lf 7674638247921714299016) (lf 3557187603) (lf 121510330736797) (lf 3342673)) (node (lf 7969822190145161576584) (lf 69823216705591) (lf 56631493189671) (lf 116558702215196)) (node (lf 55528357437477) (lf 1695949) (lf 7449976881) (lf 12214689846))) (node (node (lf 13355901063) (lf 4094009381) (lf 14564384981) (lf 3277079)) (node (lf 5704491033) (lf 34088551759894) (lf 15101321435) (lf 3342703)) (node (lf 3394471143134332141580) (lf 4161241136) (lf 57731273498665) (lf 14227767331)) (node (lf 8412526040113757855906) (lf 7315628109) (lf 2040021) (lf 123159530176596))) (node (node (lf 84122371432581) (lf 7449468967) (lf 9150593986187843240088) (lf 3326247)) (node (lf 47832446984211) (lf 136901614182553) (lf 53332690051153) (lf 117657408552976)) (node (lf 999887088542466190) (lf 117111747289221) (lf 1925227) (lf 17046986878)) (node (lf 127005875314855) (lf 7449862223) (lf 13946306040904549089338) (lf 125359358771296)))) (node (node (node (node (lf 1335443) (lf 2064491) (lf 1335443) (lf 1335443)) (lf 128105521160359) (lf 15101206733) (lf 140203706269886)) (node (lf 11745239183) (lf 3288702993) (lf 12839352759550854397980) (lf 3211591)) (node (lf 118209782145159) (lf 103916399665309) (lf 55531981545509) (lf 126454038577176)) (node (lf 88521223381137) (lf 1044953874766020804) (lf 8523735119) (lf 126455917625396))) (node (node (lf 2617319431) (lf 1532077) (lf 52232641372183) (lf 3326211)) (node (lf 188435) (lf 1482805) (lf 53332690034775) (lf 3211615)) (node (lf 1270064576834265106) (lf 140200551866551) (lf 468430992672604198) (lf 126454307012636)) (node (lf 29140078338053) (lf 1794255) (lf 60480387940400) (lf 139650191573046))) (node (node (lf 13745036271623) (lf 11879686309) (lf 123709622509721) (lf 3178785)) (node (lf 3557007365) (lf 104465954168998) (lf 140202833862863) (lf 3219847)) (node (lf 990895282853224602) (lf 1614019) (lf 8121032805) (lf 15033172003)) (node (lf 56628003282983) (lf 14832771277) (lf 2072757) (lf 15772319828))) (node (node (lf 11342520453) (lf 11879702695) (lf 8255152219) (lf 3260715)) (node (lf 10256777044238822162438) (lf 4228358203) (lf 53332622934048) (lf 9664552976)) (node (lf 999903581216882830) (lf 56630687883271) (lf 1007723) (lf 116559507521576)) (node (lf 127005875298439) (lf 16040714439) (lf 1153060608667254972) (lf 136354475212896)))) (node (node (node (node (lf 73733) (lf 16913465464) (lf 73733) (lf 73733)) (lf 8560081976655523119240) (lf 1008921229322190992) (lf 141304291885304)) (node (lf 1187857) (lf 3288670225) (lf 121510733455517) (lf 3342663)) (node (lf 2214797321) (lf 139100905906333) (lf 486445941139456036) (lf 16912678936)) (node (lf 303139) (lf 1044953874766020744) (lf 110621361574202983892762670) (lf 16912908340))) (node (node (lf 4764917767) (lf 1925295) (lf 51682885550102) (lf 3178765)) (node (lf 1946361875) (lf 103366442524836) (lf 69825498701903) (lf 3195235)) (node (lf 120407060603027) (lf 17114325175) (lf 130857454854310) (lf 139648446742556)) (node (lf 88255274414894044026257412) (lf 1053962173398220994) (lf 1007699) (lf 15302418532))) (node (node (lf 9739988966106397196292) (lf 12684992653) (lf 15101272277) (lf 3195173)) (node (lf 10182836931263069306884) (lf 101717107974313) (lf 14967070935) (lf 83572547584016)) (node (lf 14966595735) (lf 55531042021381) (lf 15638257893) (lf 876579)) (node (lf 56628540203047) (lf 15906480269) (lf 1135043460841767092) (lf 123159664394326))) (node (node (lf 11342651529) (lf 16040452263) (lf 14832853147) (lf 3227955)) (node (lf 10268893319) (lf 8254906427) (lf 141302345474257) (lf 139647641436176)) (node (lf 6509830173) (lf 15503843527) (lf 7315693645) (lf 126455112319016)) (node (lf 1384489) (lf 8781650092566125265038) (lf 69827243532351) (lf 15301697636))))) (node (node (node (node (node (lf 1106053) (lf 15435915366) (lf 1106053) (lf 1106053)) (lf 468400752277372936) (lf 53331750395921) (lf 69826371108926)) (node (lf 95118293082253) (lf 1450033) (lf 53332555816989) (lf 3277119)) (node (lf 118209782161559) (lf 1548349) (lf 9445746397716005126304) (lf 98966247473176)) (node (lf 10625756950164750401552) (lf 14564335815) (lf 139104127393965) (lf 139649252048936))) (node (node (lf 9463472261) (lf 483373) (lf 5839151123) (lf 3187075)) (node (lf 114910844690577) (lf 97318457409680) (lf 139103322218701) (lf 3293515)) (node (lf 972865490711134344) (lf 4228309039) (lf 1892455) (lf 98966515908636)) (node (lf 1368227) (lf 876623) (lf 1076488969238724782) (lf 123157516910646))) (node (node (lf 11208351879) (lf 3288703013) (lf 999917878962077846) (lf 3326229)) (node (lf 5704687635) (lf 34088551858214) (lf 12913288357382577635406) (lf 3260783)) (node (lf 6241394717) (lf 4228259873) (lf 1908841) (lf 12214255651)) (node (lf 125906229469349) (lf 6241755205) (lf 67076786634802) (lf 2064579))) (node (node (lf 92919001325703) (lf 7449485359) (lf 15101272217) (lf 3211559)) (node (lf 30238247673863) (lf 136901614297241) (lf 17114587343) (lf 100065222246416)) (node (lf 14966546575) (lf 13758931077) (lf 15638241449) (lf 2064419)) (node (lf 100617059377319) (lf 7449747535) (lf 8523833435) (lf 136353804124246)))) (node (node (node (node (lf 1204359) (lf 139653412798566) (lf 1204359) (lf 1204359)) (lf 97318121824393) (lf 15101206735) (lf 140754603065534)) (node (lf 112711552966797) (lf 401455) (lf 53332555702301) (lf 3293509)) (node (lf 12282159239) (lf 4094074909) (lf 13060772241828668530722) (lf 117657945423896)) (node (lf 10805780625) (lf 14564335813) (lf 8523735143) (lf 117659824472116))) (node (node (lf 882795696314450053) (lf 876603) (lf 120960776315076) (lf 3260675)) (node (lf 7674638256168252850312) (lf 3959873587) (lf 139103053717661) (lf 3178845)) (node (lf 972878685320454280) (lf 69823216672815) (lf 61029808136231) (lf 117658213859356)) (node (lf 29139809902597) (lf 1679555) (lf 7449747505) (lf 15772074038))) (node (node (lf 13356032135) (lf 7315234853) (lf 119311441764505) (lf 3293463)) (node (lf 3556974597) (lf 105015777091751) (lf 123710025162959) (lf 3252619)) (node (lf 121506572230797) (lf 4161241120) (lf 8121032807) (lf 14228414548)) (node (lf 8412526040113556504708) (lf 6241755149) (lf 2039989) (lf 125358553464916))) (node (node (lf 9731907717) (lf 4228243471) (lf 1794139) (lf 3162411)) (node (lf 47832446984199) (lf 1116994424628740264) (lf 53332690051105) (lf 123154966773776)) (node (lf 999903581619568790) (lf 8412670172895966150788) (lf 893035) (lf 98967321215016)) (node (lf 127004935774343) (lf 14027448519) (lf 17249050845) (lf 126458870415456)))) (node (node (node (node (lf 1597587) (lf 2064619) (lf 1597587) (lf 1597587)) (lf 128104984289445) (lf 14027432081) (lf 141304359002337)) (node (lf 13892722831) (lf 401453) (lf 123709890978005) (lf 3227975)) (node (lf 1253401) (lf 139100906021021) (lf 57731139018789) (lf 10201423896)) (node (lf 123705863938201) (lf 972891882010476680) (lf 8523735087) (lf 12080472116))) (node (node (lf 4764803079) (lf 1925293) (lf 51682885648454) (lf 3350935)) (node (lf 417811) (lf 4094074917) (lf 69825498701915) (lf 3277151)) (node (lf 10537361555) (lf 17114325179) (lf 495453140528185382) (lf 15771861020)) (node (lf 55528894341157) (lf 1925327) (lf 60480119504944) (lf 14228676692))) (node (node (lf 22541666164743) (lf 15906250925) (lf 16711885015) (lf 3244321)) (node (lf 5704491013) (lf 104465954168982) (lf 15101321423) (lf 3277179)) (node (lf 990895282853224588) (lf 1630403) (lf 7047258153) (lf 15033720928)) (node (lf 30239321546759) (lf 14832738501) (lf 1876181) (lf 136353669906516))) (node (node (lf 92919001391241) (lf 11879702671) (lf 8255168603) (lf 3309867)) (node (lf 10268893331) (lf 4094124083) (lf 53332622835744) (lf 15771762704)) (node (lf 1318945) (lf 1468220762757849094) (lf 1941739) (lf 117659019165736)) (node (lf 6715398561535624495238) (lf 13893165199) (lf 2089087) (lf 16913268832)))) (node (node (node (node (lf 4630585349) (lf 139654620758136) (lf 4630585349) (lf 4630585349)) (lf 8560118005452542083208) (lf 5839167571) (lf 141304291885280)) (node (lf 1771031555610981269512) (lf 401425) (lf 139103053766813) (lf 3162443)) (node (lf 17593863946248) (lf 1135011022429913260) (lf 468429893160960036) (lf 139648178307096)) (node (lf 319523) (lf 1044953874766004360) (lf 140203773452495) (lf 139650057355316))) (node (node (lf 4765048839) (lf 1532067) (lf 122060287959238) (lf 3244301)) (node (lf 3556974611) (lf 1499191) (lf 69825364451415) (lf 3309923)) (node (lf 981886983818403986) (lf 17114325167) (lf 1071984270166769830) (lf 11274616867)) (node (lf 99517413531813) (lf 1679437) (lf 1007667) (lf 15436636262))) (node (node (lf 9740061023700435124228) (lf 15906218125) (lf 123709622493337) (lf 3227941)) (node (lf 10182981046451145162756) (lf 101717107974297) (lf 17114587355) (lf 85771570872336)) (node (lf 14966595727) (lf 1459212463857246212) (lf 128108608659625) (lf 1335403)) (node (lf 56628540137479) (lf 8707854109071898083468) (lf 2039929) (lf 125358687682646))) (node (node (lf 9887652997286160605188) (lf 12819226767) (lf 14967070875) (lf 3277107)) (node (lf 12282175639) (lf 4501284810151336230938) (lf 141302345375905) (lf 85772107743256)) (node (lf 2214797329) (lf 15503909063) (lf 7315693613) (lf 11275165736)) (node (lf 26940786663461) (lf 1712209) (lf 69826438225983) (lf 15772450916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da2f6c5750bd9 0x1eaa411c3730972 0xc6415e48258a9e 0x71415e48278396) (w 0x20ae20f84389053 0xe62416c5bd0c09 0x138421f482f8ac6 0xcbc0e982c69063)) (q (w 0x196c33981bb0462 0x189431586270c5a 0xa0c04d4833800a 0x20de2c78602906b) (w 0x181441cc5bf0591 0x20f62e284389077 0x110a41fc2a90591 0x4dc0a848418202))) (q (q (w 0x3dc07e80189087 0x133c1bd8440908b 0x9e416781fa908f 0xb3e2e4879c83f7) (w 0x175440e48498f36 0x644096484b8b9e 0x213e2868530909b 0x214623584670fe9)) (q (w 0x214438d84650e21 0x214e36a86a090a3 0x1f3242ac41f086d 0x16da42bc46708c6) (w 0x11643ee48598a9e 0x15a42f2485b88ce 0x217e19e82d690bb 0xdfc430c1ed0a81)))) (q (q (q (w 0x21961bf854090c7 0x110a433c37f0889 0x16f4300486989a6 0x21b623387f890d7) (w 0x1812223c381088d 0x1924078486f8652 0x5ae0c4816a8c93 0x9ae137826b058d)) (q (w 0x5b2137c363085d 0x173c16748718312 0x21ce2728440859f 0x1f5a319c6330c9d) (w 0x1e32327c5c90ba6 0x21de2ea88758ba6 0x1a9a43cc58f10b1 0x8c41d586770d72))) (q (q (w 0x7ae0f582d890f7 0xb5a43ec1bf0579 0x18dc33c487f8642 0x170c28f46798462) (w 0x220e19083509103 0x49a420c4e51081 0x1b3c32548858312 0x1dbc17187888c97)) (q (w 0xba416f8770910f 0xb8c3944887910e 0xf4c1ce48898e4a 0x18dc32843d38736) (w 0x1f1400c465181e2 0xb8c3d647c58eca 0xbb43d8488b8efe 0x11ac3f3488d85c6))))) (q (q (q (q (w 0x1554389488f88b2 0xcd619a82429123 0x224e0d281a7043d 0x181244ac4d30881) (w 0x19dc11848978bce 0x64426c85088cef 0x226e23e85049133 0x120244ec1ed05b1)) (q (w 0x20b421c413d827a 0x1d4c3dc8844913f 0x1d3c42248a18202 0xb643a448458f6e) (w 0x3e400c48a3834e 0x22963e487b50206 0x49a453c4ad04dd 0xa6c1a948a980f2))) (q (q (w 0x22b619482c69157 0x18aa457c1b10571 0x1433988b18d9e 0x1445886a29167) (w 0xaa415c48b18756 0x22de36786a2916b 0xd4245cc4bb086d 0x127c24048bb8652)) (q (w 0x170c16348bd8276 0x230615482c6917f 0xc5e18b831d0485 0x18d2461c1b10a3d) (w 0x170428d46358c6e 0x6c41014637885a 0x2302463c557118b 0x60c27a48c98652)))) (q (q (q (w 0x233619e860e9197 0x10f2467c29b06a1 0x137422148d181d6 0x235620584f691a7) (w 0x1246bc0cd0e4d 0x5ba315c62d0c56 0x107c45c462d8272 0x236e075843a91b3)) (q (w 0x8c246ec1e90485 0x19cc11848b39166 0x1a8e35183aa8ce7 0xc5618c83150485) (w 0x137c18cc13b0901 0x238614d88c691bf 0x98246bc0d311ad 0x2140ab4261810e))) (q (q (w 0xc1609c830491c7 0x1812472c2e105ad 0x23a645688e78b7e 0x12475c48b0859) (w 0x47a312c6270c4a 0x155c40146278306 0x23be24684f491db 0x1852478c0e10879)) (q (w 0x23d625988f3867a 0x47a47bc4df0c29 0xaa416548f981ce 0x23f62d784f691f7) (w 0x23fe21d85c50595 0x23fa480c5c50875 0x4dc0aa48ff81d6 0x241609b80ba9207)))))) (q (q (q (q (q (w 0x2aa483c0ff0249 0x2384401490980da 0x7442e485cb0f0a 0x552485c1ed059e) (w 0xa6437d490d8276 0x244646c8820921f 0xb1a489c37110a9 0x1ecc15481d10642)) (q (w 0x18542598912922b 0x1fa448887e9122a 0x17242e687d906fe 0x14e41b882cf1216) (w 0x24460c481289217 0x214e1d588530d69 0x21448444c7898e 0xc0e181831e9213))) (q (q (w 0xbb418fc07d025d 0xa641a9491388d6 0x245e14f8352922b 0x210248cc0ff10bd) (w 0x102c27c491b88b6 0x247e23585e4923b 0x247a490c0ff05ad 0xaa4457492385ce)) (q (w 0x249e26c860c924b 0x140a494c41f11b5 0x17343ed492b89a6 0x24be20f843a925b) (w 0x2482489c1891225 0x170c28e493185ce 0x24d62e085309267 0x33439449378876)))) (q (q (q (w 0x24ee04a80ae9273 0x55a49ec58f0c01 0x1684121493f810e 0x250e264843e9283) (w 0x18424a2c10d0889 0x1434299494789b2 0x13402782d89293 0x252e1fa85a8809f)) (q (w 0x16662cc859b10f5 0x4fa2e0c5c10a69 0x16ec298447d88fa 0x253e20a850a929b) (w 0x41c4514951894e 0x254e254850a9147 0x15024aac073025d 0x170421d495786e2))) (q (q (w 0x112e22584428b83 0x1f424acc13902a9 0x1142a0495b8b1e 0x18d631a8004808b) (w 0xb624aec04305b1 0x2540b9495f83ea 0xcd619d833492c3 0xb624b1c27d05a9)) (q (w 0xe7213cc2d704f2 0xc8416949658706 0x25a6303896783a2 0x18524b5c58f0b65) (w 0xc8416a496d8b1a 0x25c6286853492df 0xff214ec29d0db9 0xafc4514973812e))))) (q (q (q (q (w 0xb2419086109147 0xeac45b868c92eb 0xcdc30848b786c2 0xfec41a49778486) (w 0x16962bc85a4906b 0xdba2d3c5790b4d 0x1144423436f86aa 0x7de0d381f6908f)) (q (w 0x16a20fcc1a703f1 0x15dc2c445a98af2 0x162e2bb858a8b13 0x7320e7c1a5039d) (w 0x69c0fd41a5834a 0x7ee16f8918839b 0x160a4a5c5791295 0x67c0f045838ade))) (q (q (w 0x7960cf81e483c3 0xaca0f1c19f03c5 0x15c42ce42b38342 0x143e2b9850e8b3b) (w 0x6f20ddc19d0375 0x1db445241bd833a 0x24260ca8908914b 0x20ca2ccc5710b31)) (q (w 0x18c40024833833a 0x18a631480048c63 0x8c2002c62f0009 0x19c4118462f8cde) (w 0x8c633a82308cdf 0xaca338c67d0565 0x19ec15946758cfe 0xace34082b28cf7)))) (q (q (q (w 0xeaa33ec69f0755 0x1a941d5467f8d42 0x1a7e35383aa8d03 0x143a1d5c6a90755) (w 0x1af428746a18d82 0x143e35f850e8d4b 0x17b2353c6d70bd9 0x1b4c2f646a98db6)) (q (w 0x17b636c85ec8d7b 0x18ba349c6d10d25 0x1b4433e462f8da2 0x197636a865c8cfb) (w 0x19ba314c6d50c51 0x1b5433d466f8daa 0x19fe36a867e8cf7 0x1af2352c6d50d49))) (q (q (w 0x1b3c32246bd8daa 0x197e367865e8c8b 0x1a32334c6cf0cd1 0x1b3c34b468d8d9e) (w 0x19c636786708d2f 0x1b1a330c6c90cc1 0x1b2434c46bf8d92 0x1636480048d33)) (q (w 0x1a02118c6c90461 0x1ae432046818d92 0x1a3e35c868e8c83 0x18c234dc6b90d35) (w 0x1ae434f46318d72 0x199634486648d3f 0x191a336c6890cd9 0x1a2434246478d12))))))) (q (q (q (q (q (q (w 0x196634486588d0b 0x62344c7c30031 0xd5400c43b38766 0x1ae63e0801886ab) (w 0x621abc3570031 0xee400c43af875e 0x1b063b980188773 0x62363c7bd0031)) (q (w 0x1f1c00c46c98f6e 0x1b463e480188d9f 0x62369c7b90031 0x1efc00c46d58f42) (w 0x1b6638580188daf 0x6236dc7bb0031 0x1ba400c470b8f16 0x6639580188dd3))) (q (q (w 0xef200bc0170779 0x341de472b8e96 0x4e00983bc801b 0x1a221dec7610e55) (w 0x1d7c35c46898ec2 0x1a860d186a08d73 0x1a92287c1a30a1d 0x1d0436046a58346)) (q (w 0x1b1e3ac86c68d83 0x1b3a364c74f0d91 0x1db436846cf8ed2 0x1b4e3a986d28da3) (w 0x1b5a36ac7490da9 0x1c0c36c46d78eb6 0x1b6e3ab86da8db3 0x1ba2385c7450e15)))) (q (q (q (w 0x1c8c00c46e18dc2 0x1ba60d885228033 0x1cae0d888810571 0x1f123a5c30f0e75) (w 0x204c0068013002e 0x40c07c83548ee7 0x1e2e187835286ab 0x1e862c789691291)) (q (w 0x15bc12583c910f5 0x1e523dbc51d0a3e 0xa7c1a847b98b1e 0xd541ab839a8f77) (w 0x1e4a3dec0f90206 0x155440247bf8aaa 0x1f0e2aa87a88f83 0x1f3a3e3c5551005))) (q (q (w 0x7b429e47c98aaa 0x25a62f4886e9103 0x108e21184211161 0x22ca4bcc40509f1) (w 0x16ca4bdc1d503b6 0x38c315497d8b1a 0x225e25b889692ff 0x260620084050755)) (q (w 0x260e4c085e70c01 0x25224c2c57d0b61 0x193407a498783b2 0xabc45940f5800a) (w 0x15bc2b885b29313 0x67c0ce82029317 0x22f626e88bc931b 0x2ee09b810b0175))))) (q (q (q (q (w 0x344060803b01e9 0x3d64c6811f040e 0x160a4c7c37f0a89 0x10b24c8c69f0d86) (w 0x6cc28c81d70846 0x18d24c9c209040e 0x47c06880c101ce 0x16402b8634932b)) (q (w 0xb224cac0c1132a 0x266607189978562 0x266e2ad85571001 0x13d24cec4850859) (w 0x2686242899f896e 0x18524d1c5c50591 0x269e2c689a589ca 0x1a0e18982310d05))) (q (q (w 0x267a4bcc48b12f1 0xdec418499f890e 0x138c26e87729353 0x26b605e86309357) (w 0x26be286858f0a61 0x21ea4d8c5bf058d 0x13cc2ca85e90916 0x26ce44b86070c0a)) (q (w 0x1b424dac1d70595 0x26de40d800d0026 0x26e6042806f0161 0x1bc00684110161) (w 0x15c42d849bb810a 0x25fa4dfc56f137b 0x163c2d8497f81ce 0x111e08884469383)))) (q (q (q (w 0x171c0e982af0ced 0x18c428c85130406 0x11dc02c8057085a 0x10044c089930842) (w 0x25e44c684f509f2 0xfb427b49938afe 0x262c4c083ab0b6e 0x2140e5802e9387)) (q (w 0x10b4367824306b2 0x108c04980950272 0x16402b817302de 0x2ec089818b00a6) (w 0x102c20086fb01ea 0x263427a84f90966 0x27163d988170ed2 0x80c28e850d03c9))) (q (q (w 0x15c112857f035a 0x19b434280f50626 0xad44e284851386 0x262c066873b12f2) (w 0x184c4c9897c81eb 0x20844e184e5090a 0x3d419480c1132a 0xd444bc832105ea)) (q (w 0x2634401818306a6 0xa6c31187d91316 0x3d64cd85d509d6 0x11024bec2af0b8d) (w 0x176c07a499389c6 0x180a07ac5d50fd2 0x26c44cac26504ce 0x1aaa4d8c26504c6)))))) (q (q (q (q (q (w 0xdfc21f46ab8cfa 0xd7c31a86909387 0x113422149c58046 0x272619e8610938f) (w 0x14d24e5c5730a39 0x98c16649cd8b86 0xd6c31b49cf84ca 0x274e01e853493a3)) (q (w 0x275613382631291 0x14c24ebc50d0a39 0x274a4ecc3e907da 0x139441049d38076) (w 0x2776286851a93b7 0xf1e1e383cd0a45 0x1ac406080bd0929 0x2f635186810c56))) (q (q (w 0x148e2ba85710c01 0x277e19285e90c09 0x1f624f0c3cd0a35 0xdfc29d49e38bb6) (w 0x279e28689d293cb 0x12f427b83e70c01 0x272e2b789ca93d3 0x81247cc05711f1)) (q (w 0x4c36349eb8042 0x10b24f6c00d002e 0x188c30849ef8782 0x6cc02c820893e3) (w 0x27d6226886693e7 0xb6a4f1c5d513c5 0x12cc22049f78226 0xf041e2863693f3)))) (q (q (q (w 0x27e61b889f893f7 0x146a4fec4bd0c09 0x180a4ffc56f0ae6 0xf5c0174a018bd2) (w 0x28160e882da9407 0x19da503c01706ad 0xd42504c2890522 0x4c3694a0b8656)) (q (w 0x28363f28017001a 0x1112198c6870661 0x10b2343c381022a 0x127c3b94a0f8842) (w 0xfac29a4a118962 0x764286854d130e 0x285622689c29427 0xe7250bc3710881))) (q (q (w 0x12dc34f4a1986fe 0x12dc3514a1b897a 0x10844ce4a1d897a 0x206c00b89b6933b) (w 0x287e27287da936f 0x217a510c58d0c0d 0x101c27c4a238226 0x15e4306881a880f)) (q (w 0xdec1c08a06944b 0x289e1bf8440940f 0x28a61bd84e3087d 0x28ae1e9836f0735) (w 0x7da41dc3291075 0x7de2a0853b04fa 0x3d2516c4dd087d 0xac1ca40f58b9e))))) (q (q (q (q (w 0xdbc1ca402b873a 0x28c62588156945f 0x184430682810b4d 0xe0408a84409467) (w 0x27564ea83508703 0x13da51ac1a90439 0xfc1bb49d993b2 0xd8434786c2946f)) (q (w 0xc9c0ee82c68d87 0x28ee0ef82ca9473 0x19dc339863112fe 0xf9c1f18530947b) (w 0xd4a4ecc9d907cf 0x79c16a4a3f852a 0x290e26d843e9483 0xb4a522c17d11dd))) (q (q (w 0x103c2844a4781c2 0x26a525c4d71493 0x29360b7816d04fe 0x21a21dac3b5099a) (w 0x112527c4550202 0x10c09540458086 0x41c2214a5185b2 0x29562aa877a94a7)) (q (w 0x16e252bc1070889 0x163c3034a598816 0x4a4020812e94b7 0x189434583608083) (w 0x165c2f4887a94bb 0x10dc303860507d6 0x14ec485853c94bf 0x258e14089629217)))) (q (q (q (w 0xb4a530c04b03f1 0x16543004a6383a2 0x9d613a81f894cb 0x1472533c29f0b6d) (w 0x54a534c50d0a92 0x26220aec15d02c6 0xb34164899903ba 0x67c0d082c682c7)) (q (w 0x29ae038812e9313 0x2912536c2a90b8d 0xa0c0b94a6f8976 0x10ba539c61314e3) (w 0x106c2814a7586d2 0x29e6233850494ef 0xdf429d4a7b8322 0x71c15e4a7d8b3e))) (q (q (w 0xbe44be41c785d2 0x29fe227884092fb 0x14f2540c4591081 0x1f40954a838416) (w 0x28be0158a2e950b 0x9e0ab8027024d 0x1112543c073024d 0x63c4544a8986f6)) (q (w 0x21a622988689517 0x2a360c780770249 0xd42547c18309f1 0x15841e94a918532) (w 0x16342984a9386fe 0x2a5e1948602952b 0x111254cc1930a11 0x2a6e2a0804b08ae)))))))) (q (q (q (q (q (q (q (w 0x183254ec1970a09 0x1145154a9f8b3e 0x15841c185cd0b96 0x6342824aa1800e) (w 0xaa419482c89547 0x2a9e07582c8954b 0x49a554c18111a9 0x11442234aab80d2)) (q (w 0x11fc44d4aad89a6 0x226e20a850288ff 0x140a2c5c25f0b15 0xca41a64aaf89ae) (w 0x150e1bf85429563 0x2a62559c0eb1549 0xa6c2db4a9989b2 0x7da55bc58d156b))) (q (q (w 0x2a6e2b0837f1536 0x1e2a55cc0e10591 0x5f41a74abb82fa 0x2afe1c1853a957b) (w 0x2b0616d81d1040d 0x2942561c1850f75 0xa6c1a64a518206 0x2b1e19e82da958b)) (q (w 0xb52564c2e31139 0x1f44264acb867a 0x2b3e0c88128959b 0x792568c2fd0699) (w 0xbf41a74ad38cd2 0x2b5e41e82ca95ab 0x4c00680170d91 0xcdc1824ad98faa)))) (q (q (q (w 0xc8c05a88b295b7 0x2b761638a390596 0xeaa56fc37311b1 0x782570c3cd08e2) (w 0x2b8e298853504da 0x25ca572c2e510b9 0x36c31a49738822 0x5c36c4ae7818e)) (q (w 0x2ba638c800d0026 0x2bae20784150025 0x20f6075883d0591 0x2212180c3010485) (w 0x1e4092488581fa 0x2bbe2af886095db 0x197c07789b50375 0x26d633b86730c62))) (q (q (w 0x2b9c578c4770d51 0x107c29685c71056 0xfec2d34af3925e 0xfc21d4af58506) (w 0xde257bc0ef0596 0x12ec44f4af987c6 0x1a7c2f6489f8652 0x263614d898c95f7)) (q (w 0x10f257ec1ed05a9 0x4540f54aff86e2 0x2c0608982d883d7 0x10e2581c5d50ecd) (w 0x2632582c6150966 0x44c224498d8ab6 0x10e2584c4b3160f 0x263439f486b90d6))))) (q (q (q (q (w 0x15a448f4b0b8ec6 0x6840cf88ac923f 0xba45464b0d8e8e 0x2c462288442961f) (w 0x1d0a589c4510881 0xae258acb0301a6 0x6840cb8721061e 0x2c5e5818743033a)) (q (w 0x1d0c25580d90e41 0x3643a14b199606 0x97c2c44b1b9606 0x55c2e8825f87ba) (w 0xae418385898bea 0x2c0c3a1819d0342 0xc7e233831e963b 0x1d1c4c6873f05c6))) (q (q (w 0x2c7430b876b1192 0x2c5c58c8b1b0e42 0x2c0c3a18767033e 0x241a58bcb150e02) (w 0x1f40924b1980fa 0x1d1c16580e11637 0x2c660d0819f1632 0x49402983430401)) (q (w 0x67c4c482cb01c2 0x81258ec19d0342 0x6740cf80530ab6 0xae458e8747120e) (w 0x6740d08b190e7e 0x2c663b18b030e86 0x2bea58ec69506f1 0x13dc23a848b0802)))) (q (q (q (w 0x2bee3ae822d09ea 0x12d435389790d01 0x1d741168afb0972 0x1d1c4c488c9068a) (w 0x2c6415c8b0b05c6 0x6842e3819d033e 0x1d5458a87010346 0x2c0c3a18763162e)) (q (w 0x3643908189083e 0x2c0c3a18b150e02 0x1d320cec7670b92 0x1d9c0ce819f8ba6) (w 0x68626c8504833b 0x49a0d1c2a11275 0xfc4285422d80fa 0x1d562f385c68e8f))) (q (q (w 0x22e23aec4bb1195 0x232e4f483e30b7a 0xe6a49dc18306a5 0x17243b3498986e2) (w 0x1cfc1718b0c93d3 0x1cfe4f48763131a 0x1d4439f88410ed5 0x404488473f833a)) (q (w 0x1c840ce87510e7e 0x1d34581874301b2 0x3ec43347218ba6 0x1d4422c87208e7f) (w 0x34c0cf419d833a 0x6743808b030e86 0x67e22c8866833b 0x8b20cec19d0ecd)))))) (q (q (q (q (q (w 0xf742c547018312 0x162e22c873e87bb 0x2522390c54b12e1 0x152c4f3473f8a96) (w 0x1d3622b8a928e87 0x218a3a8c56f15c1 0x15244d747638abe 0x1dae2a589d68ecf)) (q (w 0x261a431c56f1321 0xf0c4fd49118a9a 0x154c2ac87fa92e3 0x1e0c03d86f8930f) (w 0x121424583aa931b 0x230e28688c29323 0x3260ce80c91359 0x97e2fa825f02ad))) (q (q (w 0xbd405a89d31165 0xb2c10182b904ca 0x6740ec82a91182 0x80c12482b89167) (w 0x740ec82a91166 0x15c42bf86729167 0x67452e49ad833a 0x27a630b860c935f)) (q (w 0xb1a1ecc3d90be9 0x14ca4fdc2f505ee 0x22fe1338265117e 0x20824f6c7ff13d9) (w 0x1e7438e87b303f6 0x2a4e072843894bb 0x10dc07283731161 0x1312458c19d1056)))) (q (q (q (w 0x4fa570c67f0d6a 0x5d60b981750312 0x2bee07682b10595 0x372581c26d0b39) (w 0x2c2e0ce86250c86 0x6f2586c2e91635 0x3ec0944b15848e 0x2c660758ad6962f)) (q (w 0x250258fc5a10c29 0x14124a0c5450af2 0x3bc58547478e8e 0x2992590c0eb01da) (w 0x92c4314a658b7a 0x28fa591c5b10b6e 0x9741804a3f82fe 0x21c40a9815504fe))) (q (q (w 0xec079427f82de 0x110a079c2c9058e 0x21c626983018216 0x14741e4857f10f5) (w 0x250a592c19d0a3e 0x12fc300494386fe 0x20e43014b278bce 0x2ca634e83789073)) (q (w 0x67425f84c110f5 0x2cb630b89c89657 0x2cbe27b83c309e9 0x26ca2ccc19d0b31) (w 0x6744bd49b3833a 0x1ede0ce87b692f7 0x12312c19d0c49 0x6743144005833a))))) (q (q (q (q (w 0x108e0ce84228c53 0x18aa31ac19d0c69 0x674318462b833a 0x19de0ce86768c63) (w 0x19ca33cc19d0cf1 0x6743174673833a 0x19be0ce866e8c5f 0x21ea118c19d0461)) (q (w 0x674504487b833a 0x1a0e0ce86829413 0x271205ec19d0179 0x6744bf49c5833a) (w 0x28f60ce8a3c92ff 0x58a52fc19d14bd 0x6745794163833a 0x2b760ce8adc95e7))) (q (q (w 0x26d2573c19d15cd 0x19ac0f1419d833a 0xb8c3d949b58c62 0x1a043584b318e3a) (w 0x1ac62eb87de8d03 0x19da599c55d13c9 0x157c29e4b358c62 0x189431c4b3783da)) (q (w 0x198a59dc05f1673 0x78259ec1bb0c62 0x181a59fc6730cd2 0x121427a4b418982) (w 0x4c36d4b43896a 0x2d163f98017001a 0x2ba25a3c6350755 0x28225a4c4b1093e)))) (q (q (q (w 0x2d2e1a783530646 0x2d3616585c30a65 0xf625a7c10d0885 0x32c39643d987ae) (w 0x14f25a9c0d316a3 0x69c46e4b558ac6 0x9e616f827891bb 0x2cf615c80211679)) (q (w 0xcc2324c6290c91 0x116445443318462 0x2d5e05a8b0a9153 0x2d6625c84b50d45) (w 0x10ba5adc3350c29 0x2a9a5aec36908c6 0x7b42a24aa78552 0xb24070812496bf))) (q (q (w 0x2a0a5b0c0530552 0x2afa10bc579042e 0x12cc5124a838af2 0x1a8c34b8378944b) (w 0x2d8e0ec88c0957f 0x10325b2c0ef168d 0x12ec26083c50d56 0x25ac43585b7164e)) (q (w 0x14da355c56d0b1e 0x76458c4a17942e 0x2da60ec820696cf 0x2dae3ea80d30f31) (w 0x298616a8a6105ad 0x1f525b6c5ff0599 0x14fa5b7c82b0bae 0x18d45944b7186e2))))))) (q (q (q (q (q (q (w 0xb6c1b888f09653 0x2dce2e9881691e3 0x2dd616585c511b5 0x7b41b888ff0f5d) (w 0x1f9429e853b03a2 0x14f247fc57913ca 0x31c3ea4b7783a2 0x2dee21385c696f3)) (q (w 0x13e25bec0ed0871 0x1240ba4b7f8906 0xa92007c00f009a 0x12611e82370ac6) (w 0x49a026c57911e9 0x8dc15248f5832a 0x22ec3d74b81847a 0x2e04143853d03da))) (q (q (w 0x220c30a4b838af2 0x15e41438b831036 0x1e640708b0e9107 0x7443d788c1059a) (w 0x185429e8321067a 0x27943f24b838af2 0x1c645c1881b0976 0x220c0c281830dee)) (q (w 0x1fcc0248b810af2 0x22062bc88809107 0x2e162bc80490a79 0xca45c281d111d1) (w 0x22043d788831036 0x1e62441c0491702 0xd344608307057a 0x14f419081d1041a)))) (q (q (q (w 0x1ebc4418615042e 0xa1c2bc80491102 0x27a440b42179702 0xaf210bc2170af2) (w 0x85c40d8ab1060e 0x2e04143820d0416 0x3ac4d188da8417 0x15e4105853c842f)) (q (w 0x15e45bb88c08417 0xca430a881a9107 0x1e624d1c5790642 0x1244d1820b1106) (w 0x1ebc02488808417 0x19ba105cb810416 0x78c5928667049a 0x16542cb85bb0bce))) (q (q (w 0x277c303886f0076 0xca4474883b1562 0x7f429382870ada 0x1ffc2a3820b0966) (w 0x2d7a441cb810abe 0x220c40d4b5f8af2 0x15e411b853f1282 0x2d7c3d782410ec2)) (q (w 0x84429d48839702 0x220e5c085791106 0x3843ea84630255 0x23fc38c8ad710aa) (w 0x83c3f283710966 0x82c1bf81d1041a 0x220c02488810f5e 0x15e4024853d1702))))) (q (q (q (q (w 0x82e07f884c8093 0x21ea441c07d08ce 0xf1412883e71472 0x28042df85bb0bce) (w 0x163c41b896b0b6e 0x2024143856d0a9e 0xa1c55883290092 0x14c421a86aa87cf)) (q (w 0x163c41b86070b76 0x12440482870a9e 0xb8c07f82d291ff 0x153c14386aa96ef) (w 0x1a9a355c0491012 0x109c21c85c708ee 0x143416581df0c56 0x1a9e2b682310ce6))) (q (q (w 0x1a9c07782c515b9 0xae419181b70372 0x28e4143856d069a 0x6e602488090552) (w 0x147a353c5d1102d 0x2e16286854b056e 0xe7a5c3c0491012 0x1144153841b00f6)) (q (w 0x55a5c4c23d046e 0x1ec1cf80a7014a 0xd6411e8237054e 0x13cc3b38a24814b) (w 0xe7c1cd83ff06e2 0x120c2f782a700f6 0x202411e8237014a 0x1c62052c3590092)))) (q (q (q (w 0x29422c80a781a6 0x2e1c1ac8b890fe6 0x2dcc39b88170faa 0x1a9c3ff8307061e) (w 0xca44d2881a944b 0x1c645bb87af170f 0x2e2619085790306 0x2e2e2bc84d10c29)) (q (w 0x206c55889f70f5d 0xc845c487f31716 0xa1c512834d06a6 0x2dcc06987d4944b) (w 0xca43d78b770e32 0x136430a4b898642 0x15e41908b891036 0xa9c04e88fe9717))) (q (q (w 0x12ac2fa86171036 0xc1c1878737102e 0x8f411b8b8b069a 0x18aa5c5c2870aee) (w 0x28e43398b8d81b6 0x1d0c07682a9171f 0x15e45bb8b050f5e 0x107c02488090ada)) (q (w 0x19cc0768b8c960b 0xaa451c82c915ee 0x107c582833d0f5e 0x1c6447f87d51036) (w 0x614186830916e6 0x15b41a8834d0306 0x1fcc0248809050e 0x3a45734b919716)))))) (q (q (q (q (q (w 0x2c1441589910e32 0xd143ea89d909ea 0x15b4186830916e6 0x124404850d0a96) (w 0x206c30a84b30fe6 0x15e45c883211712 0x1a9c3ff87e51716 0x2ddc38c4b05944a)) (q (w 0xd4c0dc81830f5e 0x2e441908b89160a 0x28943f28b8b0fe6 0x289614386a70ffe) (w 0x2c1607b81c50d11 0x1ffa5c4c2dd05a9 0x10d41664b8b8bb2 0x205a5c9c7211723))) (q (q (w 0x2e5e3cc8b958baa 0xc845c34a25944a 0x94428e4b878af2 0x172440b4b99849a) (w 0x28945cec8131737 0xc241868678944b 0x2e8607f82d8973f 0x2e8e2a681d91189)) (q (w 0x25ea5d2c0790739 0x11025d3c2ab055a 0x27344564ba98226 0x18d434e48ad83b2) (w 0x2e9622c8ba4939b 0x170202ecb3900b9 0xd4a2e0c37501de 0x28941524b39849a)))) (q (q (q (w 0xd42512c23d046e 0x7f41524bab8306 0x2a325d6c23d046e 0x8642bc860d02d2) (w 0x1c6411e8237054e 0x1e0451283510306 0x183c1438321175a 0x12d43f241698af2)) (q (w 0x2ebe1438350975b 0x4925d8c0f71519 0x17cc3114bb381fa 0x5842f1815302a2) (w 0x1a244848085151a 0x4bc1c98bb11766 0x60c0be87190e6e 0x2a322f1c4eb02ee))) (q (q (w 0x2424042815102c2 0x2ecc1a98689060e 0xa1c0978bb10726 0xa9410d82190bc6) (w 0x28940b482a7032a 0x2eba1c9c237047a 0x86c10c85e312de 0x8dc11e82a7054a)) (q (w 0x1a0a2f9ca2502d2 0x174c3ea8b9901a6 0x188c3ff83530a1a 0xa1c2b685690ace) (w 0x13ac2a380491012 0x50411e8237054a 0x17cc3d78323064e 0x178c5d783930e32))))) (q (q (q (q (w 0xa9c152821b0432 0x28940b48237047a 0x17ce2ea87988727 0x1cdc2b486230f16) (w 0x86c10c85e30726 0x13ac0b482a7054a 0x2894143823d046e 0x1fcc30b881682d3)) (q (w 0x2e4c5b3421b82d2 0x86c493439383b2 0x5a62bc81690fe6 0x86e51285691701) (w 0x204a2f1c1010881 0x206c1f3c21b07ce 0x60c38c492782d2 0x2d9e22884590fe6))) (q (q (w 0x28945c082191601 0x80a493c9270f5e 0x31c3244b0192f6 0x1aac1908a469703) (w 0xa9404e821911fe 0x289411e8237054e 0x5a440d821b1026 0x1eba10dc9270fca)) (q (w 0x5a440d821b07ce 0x22b45c888e882d3 0x7e210dc1d90652 0x1b32107c043041e) (w 0x1a9c3ff43e78cf2 0x1f5423380a68d57 0x106c108839c814f 0x83c11b82a7054a)))) (q (q (q (w 0x20243908371047a 0xa960b481d10092 0x2dcc40b80a70be5 0x1fca153c7f3014f) (w 0xa9635582a7054a 0x20243538b850ffd 0x164c43d46ab8092 0x2eb247fc56d0d9b)) (q (w 0x121427c84f316ce 0x2941cc83ff11fe 0x1cdc355835906b6 0xc1c5cc830f0612) (w 0x14343ea823d041e 0x1c841b8894907d6 0x20243ff82a50a96 0x17740b481d10092))) (q (q (w 0x2dcc35382b50bbe 0x6e449087ae814b 0x4bc22c87e50b1e 0x5dc0c183210e32) (w 0xa1c0528353069a 0xa944a4823d041e 0x12440481d10a96 0x5a410686a70ffe)) (q (w 0xa1c46287810422 0x1ffc2a5816903a2 0x2e5c02488090d4e 0xadc1a94049973a) (w 0x5a61948606814b 0x23220dcc29710f5 0x220429e87af03a2 0x107c216420d8af2))))))))) (q (q (q (q (q (q (q (q (w 0x84603b86f6841f 0xa962bf857d10f5 0x33c2eec0bf1479 0x234625d88d08d57) (w 0x822490c7430c61 0x2b8a493c1ad0522 0x14343a1843501d6 0x291e0848904944b)) (q (w 0x2d9e0d9835d0a3d 0x1c860ed83750e41 0x28025c2c4c10755 0x11444954b91864a) (w 0xf8c53284369257 0x2e4e2ca85b694cb 0x18aa5cec45d14ed 0x16e25d6c67303ae))) (q (q (w 0x188c3074baf8536 0x2ed608c882a9763 0x2ede07280e90c69 0x2d7a5dcc5631101) (w 0x17ca5afc80906e2 0x220440445f3861a 0x2daa5ddc5470a9e 0x1c6638c85d50ba6)) (q (w 0x2dae24183070be9 0xb5a38cc719102d 0x92c2d84bbd85ba 0x15e44664bbf8b6e) (w 0x3ac41548cd9036 0x2f0e22e85029783 0x13625d804d1035 0x3ac01b803516e9)))) (q (q (q (w 0x2f1620d850696eb 0x16e25e3c66f0ccd 0xc841a74bc98786 0x2f3625989a29797) (w 0x112a5e3cbc703c5 0xc9433b444b8226 0x253441b4bcf8656 0x2f4e0bd834e97a3)) (q (w 0x49a5eac743125d 0x6c41048053014e 0x1e0414d85d10ffe 0x2e543cc871905c6) (w 0x4a25ebc8170fe6 0x2f5a053c719014e 0x29a5ebc71901fe 0x1fcc38c8bd701fe))) (q (q (w 0x2f5e0c88718814f 0x240a5ecc5e9106d 0xc1c18787370956 0xa7c108812697b7) (w 0xb2407087191562 0x2212108c2a90652 0x12ac013868900ce 0xc1c1878bdb0e6e)) (q (w 0x205c38c82a70422 0xca416480e117ae 0x1fcc5ca87990552 0x6bc0d888328423) (w 0x2ac410485f30612 0x1e04177829b16c2 0xb2407780ed0422 0x29c3d782a90652))))) (q (q (q (q (w 0x1e6438c856d17ae 0x205c5cd87f3172a 0x6be5278718814f 0x1f92108c98f1011) (w 0x29e3f980a7035e 0x6820d7c1d10599 0x36439b81970956 0x1c6430b85d30faa)) (q (w 0x29c40d87f3102e 0x29e1538b950f32 0x204c0d0c5551715 0x204a153c0a71736) (w 0x17ce0538b9b0ab6 0x29c5cd854f1025 0x20cc10688089067 0x29c2a385f30f02))) (q (q (w 0x2302106c2a70f32 0x1e643f984d91346 0x1e0444087af054e 0x206c29e81d10be6) (w 0x15e44198809041a 0x692053c0a70a8e 0x2a2c1c7802f0ba2 0x24c34480851372)) (q (w 0x1cdc37b813700f2 0x12411b817d030a 0xd4a0d2c0a70e32 0x29c2bb84f516d6) (w 0x5cc0d2816e841b 0x297c20289b2834b 0x165c5b9830d0faa 0x20b43038897069a)))) (q (q (q (w 0xa9e05384bb0ada 0xc8440b81a50419 0x13a414d8621054e 0x10c41dd83b709d6) (w 0x12ec5cd8b950f32 0x6963c080a71036 0x1e2a106c71901fe 0x1cdc37b82a78532)) (q (w 0x1c640bb8189031e 0x20ec07081a4871f 0x1e041c7820d0f5e 0x1e64053881b0976) (w 0x16ec29941a5972a 0x13a62c7893d041b 0x2ddc5dc81d11012 0x15de38c80a70976))) (q (q (w 0x20b452d8b5f1171 0x29c25d85770642 0xc340da82b88aef 0x78c333866f0c52) (w 0x181c45c826d0a5e 0xca407680ef105a 0x15b4154883b1192 0x6d605384bb13be)) (q (w 0x7f40da85770f5d 0x2e543cc881b034a 0x6742eb8b78834b 0x840d881ab0ffe) (w 0x676154856d0572 0x15de47081d1158d 0x74438c80ff158d 0x1e042e887ff11c2)))))) (q (q (q (q (q (w 0x69438c81fb0f32 0x1fce55d80a68be7 0x17dc46685f30c45 0x2e6c05384eb034a) (w 0x17cc171885e8be7 0x17ce0d2871901fe 0x2502419c2e31231 0x8dc0e882c515fe)) (q (w 0x6723b0c2410ec2 0x1ebc1a68323064e 0x2bb20cecb970be6 0xaa438c83451572) (w 0x67405381850dee 0x1ebc1c782b505de 0x2e5c3c0829b0be6 0x10044c8419d9736))) (q (q (w 0x29c2b684f509ee 0x12e425a83aa9103 0x1f5433c89791102 0x2dcc1868309064e) (w 0xa6c0ce835306a2 0x2e5c2f987af0ada 0x18aa0cec0a70f02 0x2bec56b888181de)) (q (w 0x1ffc0db8676910b 0x109c1ba8b6f0c62 0x1d8421c843d1012 0x840d2856d058a) (w 0x17cc3d782a90572 0x26bc4ce41a5972e 0x16e406f84051302 0x93c0db86430fe6)))) (q (q (q (w 0x19cc3128635052e 0x2bec56b888501de 0x15b41918327034a 0xae40108719022e) (w 0x17cc3d782a9014e 0xd6c1e841a5972e 0x1a8c4c889810afa 0x107c2e388230bd6)) (q (w 0x78c03f80df0a1a 0x199c31e86430cee 0x189431a86310c56 0x3bc0768b3d0c52) (w 0xa5c14f828f02fa 0xd341a788c10592 0x1c6408b856d034a 0xae4010819d03fa))) (q (q (w 0x17cc3d782a9014e 0x15b45c7407f972e 0x158c29d41a58552 0xdc407681a51012) (w 0x107c42a882b15ee 0x2dcc18683090faa 0x1ebc154857900fe 0x1fe0ce8b970be6)) (q (w 0x93c1a984f10b71 0x77c2e043d1852e 0x1ebc5e6807e8c7b 0x274406f47618be6) (w 0x2cf45ac86430afa 0x3bc076862b0c4a 0xd3c164817d09de 0x45c2b683d10ec2))))) (q (q (q (q (w 0x1fc0ce81fd0e32 0xaa405382b90042 0xf465cb85f30f5e 0xc9c1a2897910f5) (w 0x20223b0c0a70ada 0x74407681a516aa 0x15e43b088c10592 0x29c25a84b90552)) (q (w 0x2dcc3ea8309061a 0x2dcc3ea841f15ee 0x17cc3d782a907a2 0x1fe03f819d172e) (w 0x67613482710a65 0x10c03680bb0d11 0x61409287370dee 0x29c38c817702fa))) (q (q (w 0x1f9445487188087 0x1f9438c810700fe 0x61437b817700fe 0x29c14d8353034b) (w 0x1e0417182d687a3 0x1f9438c810707a2 0x27c21e8c32100fe 0x6941a745f389ca)) (q (w 0x22a20d2c3d1014e 0x5dc0c286f70202 0x2e1c0538719069e 0x6943d7807f0fca) (w 0x23040ff82b8834b 0x19321e8c2a9069a 0x18c2079c0f3000a 0x1164542476183ae)))) (q (q (q (w 0x7440ec82108fe7 0x22a437b42118af2 0x29c38c8177030a 0x14c44ec88fe910b) (w 0x1ffc1b888090a1a 0x12142e88445033e 0x116444284f5165e 0xc3403f87e50e32)) (q (w 0x2dcc3ea88170612 0x4045cb80a7034a 0x69603f87e50e32 0x1c0638c84590e01) (w 0x81240bc07f0fca 0x22a60d8850d1166 0xb641908043119d 0x1f9438c82df05ae))) (q (q (w 0x2022021c78100fe 0xdc41bf85c30a6a 0x11641088441058e 0x12cc03f87e50e32) (w 0x1f94108cb87034a 0x8443d748b380fe 0x1fc3f287990086 0x2a2c04d40438f02)) (q (w 0xedc11e8459088e 0x12cc03f87e50e32 0xc841c78173034a 0x1bda108c1a50966) (w 0x1cc47a88851522 0x11645a783810d12 0x12cc03f87e50e32 0x6145484381834a))))))) (q (q (q (q (q (q (w 0x1e041088380871f 0x22cc3d742118086 0x10c06c87370422 0x113c22140438f02) (w 0x1c6402182118faa 0x694259807f0fca 0xe0617487f28087 0x10c03f87e50e32)) (q (w 0x1fce22c822c889f 0x1e62021c8170085 0x10c39b844f01b2 0x1fc3f287190422) (w 0x1f9408081a50966 0x1e02021c71900fe 0x2e6c40980430ab6 0x6962a7880880ff))) (q (q (w 0x2e6c4098bbb0085 0x14ec0d2421180fe 0x204c2bc843706e2 0x113e02185471736) (w 0x73410e86a7039d 0x4dc526816f1706 0x1241db82370d12 0x6d440d80430a8e)) (q (w 0x49403f81fd0f32 0x1c6410887af0312 0x151c5c181a4839b 0x1fc5cd88130086) (w 0xc2459a42378e32 0xd3c076829504c6 0xc8441f82c706a2 0x1bdc04d818502ea)))) (q (q (q (w 0x734004801b046e 0xeec1db8241047a 0x107c1548af70ada 0x29c3cc81b51036) (w 0x1f40fe82110f5e 0x113c259807f0e32 0x1c640c48b0d083e 0x2a0a004c07f0fca)) (q (w 0x240d280430a8e 0x265cd88130086 0x10c06c81a10f31 0x2204dcb9b1026) (w 0x1fc04d87370e02 0x88c0258b048013 0x1c6402482e90442 0x1fc00480430a8e))) (q (q (w 0xc8c57988088093 0x20fc29d8af70596 0x13425d87af0552 0x15e449783710872) (w 0x2407080430a8e 0x122025c0a7083e 0x1c64025879900fa 0x4043f2404980fe)) (q (w 0x2600487190092 0x1f542eb85550ffd 0x2e6c40980430012 0x10e1f585b68013) (w 0x1a7c024c1ad0ced 0x13601f82068097 0x16da03fc379006e 0x1eea04dc3ed07ca))))) (q (q (q (q (w 0xc445e740a782fe 0xf45ab41a186a6 0x69620f882b086e 0x16cc4b8857f1655) (w 0xc9419585ff0b6e 0x136459641b59316 0x19f43578492839b 0xd440a2834c8423)) (q (w 0x8de2ea871c828b 0x184211ec5d50f65 0x17543c242418c2e 0xbd41268676852b) (w 0x81c104863104d2 0x46c074835106a6 0x2ce40de43b78232 0xeee1038203023a))) (q (q (w 0x1d44227c9af0859 0x14bc42c85b3078a 0x18c431a86630776 0x20ac21d809b06ea) (w 0x304068841f076e 0x10ea2b6c29b1316 0x15e65db863506ea 0xeac1b08471141d)) (q (w 0xcc497467d8d22 0x1a260ed8375040e 0x5cc023827b03f1 0x9ee0c68ac7067a) (w 0xacc17d82f70699 0x10b43a8851a8d4f 0xfa423b86a306b6 0x107c1db882b0876)))) (q (q (q (w 0x171c2ba80c101a2 0x15e4318862b0d4e 0x1a2406080d1083e 0x175440646898a1a) (w 0xd6c4f0842c8d5f 0x1ca4563873c8def 0x8bc33a85c68e03 0x11d42e3422f8aea)) (q (w 0x136413d46758926 0x1c661ba8bd484f7 0x10da39bc3a50925 0x208c4c8478195f2) (w 0xad414d86888f33 0x10ec02b804c8d13 0x1fa026cbb70c6a 0x107c415843b07d2))) (q (q (w 0x79411583b68f5f 0x3a410386290cce 0x13434e87af0236 0x1ebe06080d1083e) (w 0xeda117c573045d 0xa6c3d743b78536 0x1a8a344c6890f5f 0x2cbc27a83e3090a)) (q (w 0x1f5620f84f7086e 0xa523f2c97109f1 0xd6c21646898d12 0x2d1a3ffc9910756) (w 0x7644888afb0ae2 0x19cc0d6876a9013 0xc8c1938571135a 0x1c841c989110c56)))))) (q (q (q (q (q (w 0x3441f48b288727 0xd1c10348138182 0x23e40eb8057059a 0x34406083931026) (w 0x3ac415841f11b6 0x58e19381628727 0x1a2634483930529 0x79217dc2fb0565)) (q (w 0x204e102820904c6 0x10ec40bc03f0409 0x79240dc0e900ae 0x2c540de8207044a) (w 0x199c331856d1026 0x34408d86290c62 0x3940758689056a 0x796415811b81d2))) (q (q (w 0x13431a8b151035 0x6f440d48858cca 0x8a41178661000a 0x17a429786028453) (w 0x2c545048347040a 0x17f41a6422f8cc6 0x14b40de85c7049a 0x8bc10382090d4e)) (q (w 0xfa43188b290cc6 0xdd414d807e837b 0x10ec1f4811f037a 0x6f611488850d3a) (w 0xd3c29582f70b8d 0x28245e785e91402 0x14b42e3422f8522 0xd441dd86a70bfa)))) (q (q (q (w 0x18c45948663045e 0x8be0de8057023a 0x221411486bb098a 0xad434480d10182) (w 0x107c08d843b07d2 0x8a44c881e508e2 0x22140f2843b07d2 0x1a2406880c10236)) (q (w 0x2ca21ddc41f056a 0xca410d82cd03ae 0x11c426283bb0cc3 0x1aec0f2843b07d2) (w 0x344060811b110a 0xeee20f82b50d12 0xeec4c884ed1379 0x34406088850ea2))) (q (q (w 0x10ec1f482b50d12 0xeee0f2841f0236 0x1314353c3a30cf9 0x10ec1f4822e9037) (w 0x107c06880c10452 0x10ec1f482291036 0x34406088850d76 0xfa43304229883e)) (q (w 0x1a9a117c41f0876 0x8a411784c50752 0x1aec0f2843b07d2 0x344060811b110a) (w 0x46e20f82b50d12 0x7645b48b150409 0x7963188b290cc6 0x60c27c83c106c1))))) (q (q (q (q (w 0x30444286910236 0x10b415a868901a2 0x81a08dc41f0776 0x1dea114c205162a) (w 0x46e08d86890bb2 0x13e21ddc01f135d 0x14bc166466193de 0x1ad426283291072)) (q (w 0x1a261f486291652 0xd42353c85f0f3d 0x7343cf41a18342 0x22ce3c4879d0f22) (w 0x344466c797076d 0x46c41580e501a6 0x2edc5c288b2919f 0x3041db48f98f2e))) (q (q (w 0x22ca1dbc0d30f2e 0xa6c02648ff897e 0x13647f87970756 0x13437b850d0f5d) (w 0x107c1db843b07d2 0x1361c980d30182 0xde2159c6310565 0x22cc0de80570ada)) (q (w 0xfa402688850d3a 0x34c06088cd0876 0x75c1bc41bd883e 0x1a74194821b059a) (w 0x107c46d83e901d6 0x1aec3cb881a8727 0x6f446d83e90726 0x304069804d110a)))) (q (q (q (w 0x34408d88cf083e 0x6f61ad88ea809b 0x18ac3cb81190fa9 0x20ac07280e901a2) (w 0x15c313439381a6 0x2d641d5862b176e 0x30406884b50972 0x107c0de83930f2e)) (q (w 0x10b41e08a8e876f 0xedc44283ab1322 0x107c3cb80d10182 0x46c1c984b50972) (w 0x1dba026c0d3009a 0x46e08d804d01a6 0x1c1a1c9c1ad0405 0x73438443b7846e))) (q (q (w 0x168419f860e8adb 0x1ebe57a86148c1f 0x221619e881b82e6 0x171a466c0690d9d) (w 0x11d459383790a56 0x288429f48cf874a 0x192e32580f091d7 0x2a2a319c63301e1)) (q (w 0xa6c4c548ff88ce 0xdcc0ea887a9283 0x263e56986729317 0x2b421c9c3930ce5) (w 0x20524d1c5ed05f2 0x296a4d6c7970baa 0x2d1a4b3c4e912ce 0x26ce06b84890922)))))))) (q (q (q (q (q (q (q (w 0x8224dec01d13d5 0xa6c4e8c01d0042 0xfac4d989e1834a 0xf405a83290c0e) (w 0x148c415841f086e 0x1c7416f87b293d7 0x27443198a0893df 0x18ce324803d016a)) (q (w 0x46c29189df13d6 0x107c21b803d016a 0x35c3244a0f9056 0x10dc01e80b513c2) (w 0x171a510c82b083e 0x1a82526c5750ae6 0x26cc33981ad06e6 0x17b452682030b8e))) (q (q (w 0xc8c19382c3058a 0x52c0a3841f0696 0x18c431586350912 0x122601e80b501ae) (w 0x283c51089e10536 0x107c21b882b0236 0xf8c1f585b0941f 0x2a0e15a8a0e94bf)) (q (w 0x2a1621b803d0c91 0x277c1948a090289 0x2d43188a850a46 0x2a0c216802316ae) (w 0x20ac20f8437007a 0x19ca541c11b056a 0x36c5c0428b8516 0x28241868ab0950b)))) (q (q (q (w 0x2b4631586310ce6 0x277c05a803d0c65 0x2b4e0118b288c67 0x27ac303842d07d6) (w 0x2d431983290436 0xf4541811b0f2e 0x86e415841f086e 0x18141f585e70755)) (q (w 0x74c56846338c0e 0x10dc01e89df1192 0x36c291882b083e 0x181a4f5c21b018e) (w 0xf45424a838b2e 0x2bfe20f843715a3 0x86c4f58b059056 0x24c028421b8236))) (q (q (w 0x2c561f184f693d7 0x1ea43f681cd1009 0x2ce62338128965b 0x2c02145c2930515) (w 0x812149c30d0612 0x19cc145826300ba 0xe8439b428b8c56 0x25ec14582028e6f)) (q (w 0x10dc08d8ad092f7 0xd3a568c82b083e 0x2d43244b018616 0x2b4408d8a20968f) (w 0x80c0e986729443 0x2d5e0ec8adc95a3 0x113e1d08737089d 0x11d623a82f90d51))))) (q (q (q (q (w 0xc341848a0915a1 0x113a568c2a90572 0x2d5a227c6350d66 0x2ca41548a4d0356) (w 0x2d7e20f80d9089e 0xae412489fb0515 0x2ca40ec8b5f0406 0x107c1548a4d089e)) (q (w 0x6c4568428b81b2 0x107c1548a4d0516 0x46c06d862b0c62 0x10b2145c0ef01da) (w 0x5ec0a64b5f8912 0xe8c0f2813500ba 0x122421689af0742 0x3b43158653083e))) (q (q (w 0x50c1a5413581de 0x5ec2df82c308f2 0x23fc37d414396ae 0x171a0a6c0e10e3a) (w 0xd320f2c2c705fa 0x93409a434b858a 0x80c52686730796 0xb0c1938323135e)) (q (w 0x12240a2842d058a 0x3bc076862b083e 0x20ac0d2841f086e 0x107c21b828b0536) (w 0x46c10d8a211056 0x1740d68142826b 0x2da440482030ae2 0x69459481d91222)))) (q (q (q (w 0x10ac08d80ed01de 0x20ac20f84370516 0x50e09a835b1442 0xb1419383230725) (w 0x50c1d3824d828a 0xa2c0d281350c56 0x3b4077841f086e 0x2d7c08d8a211056)) (q (w 0x10dc10d828b034a 0x46c510882b083e 0x46c4f041358536 0x10dc145813501ae) (w 0x4d620f8a211056 0x2b4410382b70695 0x1f540c2864900ba 0x2d406d86310c56))) (q (q (w 0x20ac20f8437007a 0x293415486488287 0x107c21b803d0286 0xa6c06d882b016a) (w 0x283c0a1c11b026a 0x8c0be81a48437 0x69620f842d09ea 0x4d40a1821b0236)) (q (w 0x50e02381f8826b 0x86e0b983fb0c29 0x55a145c037102d 0xcc10242c3811e) (w 0xa2e145843b0076 0xd341a78299030d 0xb160d582b7179e 0xf041a5c3c90b71)))))) (q (q (q (q (q (w 0xf345e44393916e 0x15b438f44898422 0x205e2e88b2c8adb 0x122604d84710911) (w 0x2ad41ff84670a05 0x1ecc19e86150b1a 0x14c56049118e3a 0x184448884fb024e)) (q (w 0x1fdc19e80ff032e 0x208438e87b30e76 0x36414d84b3102e 0x26041a583aa902f) (w 0x16e41e488628697 0x6ac15b835309e2 0x25041a58ae70516 0x12d420f829b0136))) (q (q (w 0xd4c15b828a9223 0x10b44c884ef15ce 0xa6c04d89411222 0xc341a64911883e) (w 0x16e42ff83c910c6 0x278614d809b156a 0x196457382c50515 0x27841e083ab0d3e)) (q (w 0x122440b842d097e 0x250404d80d91222 0x4d408d841f0536 0x27862558504902f) (w 0x25ea507c1a705a9 0x11dc2e3857f0556 0x2ca41d5850d0ed6 0xd6c324843b07d2)))) (q (q (q (w 0x2b9c06380db1396 0x25ee20f81b10516 0xf1c2388b590925 0x18ac359897b085a) (w 0x36406d80c715ce 0x205c0d889cb0516 0x205e09a811b083e 0x11dc35d844f0989)) (q (w 0x2d5c35085c7058a 0x3645268ad10356 0x1954315863115ce 0xaa457b80c70c4a) (w 0x205c09a80db083e 0xb1609a89110236 0x31c318862b15a1 0x293457b82c50362))) (q (q (w 0x107c40b82a901b6 0xf941f68ab4858b 0xfa4078843a8cab 0x2b9c00283ab0c9a) (w 0x1606380db083e 0x3c614c817b0341 0x8a41b0868f0cc5 0xfa421d80330076)) (q (w 0x445b81a18002 0x198e24884888c9b 0x205e0a5814706a5 0x200a488c1030d9d) (w 0x28863ce897b8bb2 0x514526c321128d 0x22cc2ec8b2c9583 0x27441c94a219442))))) (q (q (q (q (w 0x10b440b84888727 0x2ce240bc29b0726 0x26ca568c0ff0322 0x250440b49b3818a) (w 0x288426084bf083e 0x1fdc4f78ad0902f 0x28863ce871d0f66 0x205e16288170269)) (q (w 0xa6c27683930859 0xcf430a858d156a 0x107c3cf87970f12 0x12d425d84b90966) (w 0x205c25d8a5d0baa 0xe4e16281350236 0x265a0a4c14906a1 0x7c102481781da))) (q (q (w 0x9657d8635004a 0x2054102c65515c1 0x27440a28b0a932f 0xdc1144b2d8536) (w 0x10ea59cc1d70453 0x18a407781d70452 0x75c59642298cba 0x7641bc465d859a)) (q (w 0x2ce4012869316af 0x19f41b086650d16 0x9601183a30752 0x10ec05a80ef135d) (w 0x4d420f83a3004a 0x10ea012c023058a 0xc0768afb16ae 0x1ad435b82290d32)))) (q (q (q (w 0x4d420f8025098a 0x26ba012c023058a 0xfa40d0843b016a 0x107c01180250742) (w 0x9609a82c50726 0x250414d866315c1 0x195420f842d08e2 0x8ba012c135004a)) (q (w 0x2cb20d0c329102e 0xca432e422f81de 0x52c0a3834e8753 0x205c11783a8828f) (w 0xb141c980250652 0x2412140258236 0x8be00483168297 0xcd2121c0090629))) (q (q (w 0x244bb43158012 0x36004800c862f 0x5a009c0090025 0x244dd40178012) (w 0x19760048a06866b 0x9fa331c00915d5 0x245ad427f8012 0x2600488dc8ccb)) (q (w 0x792012c1fd0049 0x26f406e41e5855e 0xf0427c467d95f6 0x2c2c31a817d0756) (w 0xd1c03f468b8046 0x10ec16683c109f2 0x1a2c07781d70c9a 0xb1420f82290d2a))))))) (q (q (q (q (q (q (w 0x12d425c8393009a 0x10ac01281fd026a 0x1af42e342298046 0x10ec1918b1d0d4a) (w 0xc07680b7102e 0x12e41c9841f0452 0x4d401284b50976 0xb042e3422983fa)) (q (w 0x25f450485ed06a2 0x191c2878b4b0cfa 0x13bc24589910d3e 0x107c114842d091a) (w 0x12d425c804d058a 0xe4c01284bb1282 0x26ba114c1fd026a 0x5f421684f90782))) (q (q (w 0x17044de8b0b091a 0x9411481d915f6 0x134162841f0726 0xde421d402583fa) (w 0xb0607b86ce8453 0x10602083938252 0xb4a2e0c00d0e15 0xfa4570464d821e)) (q (w 0x1a6619386768d27 0x845b3850d1025 0x19a406e8001003a 0x202411440018c8a) (w 0x19da114c00301da 0xb340d6807f04ca 0xa2c390843b055e 0x18ac0778af703ae)))) (q (q (q (w 0x2d6434f86970452 0x2022114c4b9096a 0x284c39086f716ce 0x996012841f0a1a) (w 0x2afc28689a30b8d 0x1a2c21d80b70536 0x2b52352c69f168e 0x2c0235ac5ed0616)) (q (w 0x1ad42e3867105f6 0xa2c06e851502fa 0x1a7c32286a50006 0x10b41ae835b16b2) (w 0x9402682c5083e 0x4d425a84bb0972 0x2adc30a42fb83fa 0x17543c4879f067a))) (q (q (w 0x13452e82fb09da 0x4d425d84b3058a 0xd6c11442fb83fa 0x4d420f842d06ba) (w 0x8a617d81fd004a 0x2ad2189c2510625 0x191c365867d1606 0x13b424589910d3e)) (q (w 0xbec1328229091a 0x4d425c84bb096a 0x8a60fe804d058a 0x7f402682c514b9) (w 0x3400b86d484cb 0x22cc2ea826485f7 0x9960fe8229058a 0x2884338c5d50e0d))))) (q (q (q (q (w 0x7f402682c50452 0x1a962ea8a208cfb 0x7f402682c50452 0x1c2c05980008d6b) (w 0x1b94034807301e2 0x6442338a8b024e 0x1ad43c8878901fe 0x1304351869f0cfa)) (q (w 0x10b41ad8265097e 0x1341628135083e 0x611481fd004a 0xa6c0da81490699) (w 0x25c41e68bae81e3 0x3c409a41498422 0x940a481fd004a 0x130400084710452))) (q (q (w 0x613281fd026a 0x10b41ad822915c1 0x4d41f48025083e 0x5c36740f183fa) (w 0x103c331800d0293 0x2cc4e641b5882a 0x81c367807f03ae 0x1cc03c890f16d2)) (q (w 0x6d41cb805300d2 0xdc41f480f108de 0xd741ac8001026a 0x9420f8467085a) (w 0x1fdc0fe804d0e3a 0xa64126407f8452 0x3bc590814d0c56 0xd7403f843b01da)))) (q (q (q (w 0x94162841f085a 0x1fdc0fe804d0002 0x8c435b407f8452 0xb2426283270646) (w 0x6cc0d685c31642 0x107c10883c70dee 0x41148025058a 0x2ce0fe813508e2)) (q (w 0x265a0a6c3a1132d 0x11c40a680b30922 0x8a40fe813500fe 0xb14026867080ff) (w 0x4d20a6c1fd00fe 0x107c216835b040a 0x6b611481fd004a 0x1220d9c5d50f21))) (q (q (w 0x76439082030c62 0x8a416281b28093 0x26da0d9c1fd00fe 0x140c118c415081e) (w 0x21b439e81910956 0x64423389e0849b 0x185c2ea872704cb 0x10ec078846f049a)) (q (w 0x4d425982c51642 0xd7403f80010452 0x9420f81fd085a 0x1b5a078c1b3029a) (w 0x93600680170026 0x2b02338c61714f1 0x81a33ec6170536 0xe5c0298927175a)))))) (q (q (q (q (q (w 0x140c25389b706fa 0xc8c024880f0462 0x64414d8145064e 0x6b4237867d10da) (w 0x411481350966 0x10b41ae835900fe 0x3140d9814d004a 0x1260fe841f01e2)) (q (w 0x2ca03fc4910409 0x7f409a80490caa 0x124238822900fe 0x682024c1fd026a) (w 0x941ae835b16ca 0x205c09a84c1097e 0x40fe80490652 0x2c8401083c680ff))) (q (q (w 0x10b41d481470422 0x1304194881700fe 0x8a40008049097e 0x1341628135083e) (w 0x64a0802503fa 0x96000811b0e09 0x3041ad85790755 0x12620f80d1085a)) (q (w 0xe52026c07b072d 0x34c38f407f8ac6 0xaa457b40b38f3e 0x22da08dcae701e3) (w 0x4c2e0413592f2 0x91c1a54147802e 0x3c415c8ae7167a 0x31c000841f0552)))) (q (q (q (w 0xe841d184c4829b 0x6b61e485b08343 0x1c220d9c33f0295 0x8a63c4820581a6) (w 0x1e52118c7190e29 0x46a162c7070092 0x2dd4315411b883e 0x1c1c060897f023e)) (q (w 0x2d641d582290236 0x12d425c83c109e2 0x2a3c38e43a98046 0x107c21683a9078f) (w 0x17b62f685c689e3 0xc9c19181e30a5a 0xc158881715f6 0x1a7c322866901ba))) (q (q (w 0x8c25a84b916b2 0x21401742b182fa 0x1ecc08d879c8cab 0xf041d589190cfb) (w 0x107c21684b50972 0x2c84158843a8d6b 0xba43c242b182fa 0x13ac2ef86228d7b)) (q (w 0x1c8600087848d97 0x47c31a80370875 0x107c0c180c1176e 0x12e41d5871d1013) (w 0x107c2168023096a 0x2a3c2ec87129027 0x10b4409835b0782 0x31431a48dd883e))))) (q (q (q (w 0x203404287190e76 0xdc40e2882f005e 0x3dc07e843b0d9e 0x1bec03b8b0f01c2) (w 0x13e41ff840b026a 0x107c216802306b2 0x41d587b30562 0x10b401184b50972)) (q (w 0x45c15a8721083e 0xd6c4bd413591ba 0x107c21681350563 0x2bca09ac8dd03f6) (w 0x20fc1658ad30646 0x1bec54680e10876 0x1e7406380f10552 0x1ad427c81850f66))) (w 0x4d43c284b909e2 0x2724000841f085a 0x9ac6cb0966 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(2,17614197995917986568899581996653805574),(4,1040433780048076967),(6,119860593524869),(7,67103426665348848495566983),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(18,6198790622437203173461),(19,544758906216522944908151144581),(21,1044953874766020741),(32,9298131891834934468740),(33,468418347013824560),(34,127558852092039),(36,2150190464163941404825787998781465),(37,2150185509078721687464053985058853),(38,7969930297429825233041),(39,109413756493959),(46,885524789128048197636),(63,8523368653935823323305),(77,57180980633648),(82,29140279664672),(83,4160954385),(89,1144013271600185429),(93,14429692051),(94,262471399174571914228700069892),(100,222653050986502),(120,391858251249393671),(121,212944427136656475319624056836),(122,8412530502476195242009),(141,1842020082055045173),(154,2843688048013310542793630227269419981616111701),(158,999920078253432979),(161,1035923583082487951),(162,4161142813),(163,981897982156111924),(164,9298140911131769749636),(165,102266259734690),(166,11053788213384557398616167248216748980965390868533),(174,1004423673720004748),(177,2150190450259634065091246682062852),(180,69826371108919),(181,7010469897823791005838),(186,549711270910478341008260219022),(206,468430992672546863),(207,127008022667414),(208,1576329145255452749),(209,7674633757517434462344),(210,29319919527919615060901912),(214,495453138984738885),(215,91813382119446),(217,1148522920823586978),(218,138553566380241),(220,32039854985043497118474286),(221,10773348923201055662084),(222,454916894383292493),(227,1031427680908943513),(230,140204712927415),(231,1026919682631049348),(240,10846928735012546469894),(241,10847144907794660253702),(242,441397847418920998),(245,968375087236718727),(251,8560329690579020873862),(252,1035923583082487942),(253,140200014946457),(258,819738700769837109),(261,8302007711856162185352),(262,554003234286264358),(263,50583374045252),(264,32040076413534073967443996),(267,391851654649405465),(269,9408839390521353044118),(276,819754098429173814),(278,972870438983245974),(279,1139514621251829917),(280,569498361716987259596772147207),(283,12147949592),(286,12215296054),(288,1148557008301703358),(289,851279847053607069),(294,1035947774888738918),(303,77380587534779238151618717),(304,71333560125763489279221905),(306,9445872500154972741785),(309,30239925592079),(311,120960776315085),(314,1035925232349929606),(316,824258249356419222),(317,77077507516117049029140630),(319,549711874340253388804092797078),(325,3837314625581896466439),(329,17614380569783001256808060924712861700),(330,12148080680),(334,684626311486185496),(338,32947139749155317058322478),(339,238713322386726929),(344,1135006617604563013),(345,17531416866987303042596868),(352,1134991228871426180),(353,8117490733721517818013),(354,313089688280357280565598931105094014976052),(359,2039860),(381,8043708269823003770934),(384,122060287959187),(385,1135011022027194523),(386,104466222637213),(393,11658833180482817392668),(394,1148522920622260386),(395,9445881505701738938530),(396,122060556427421),(399,1013411082570825881),(408,38085074311363111413989420),(410,65893984233300869403254917),(421,1010191112428449757969515061296),(426,7268841412844082880644),(427,896305396087570564),(439,1026937276964839556),(448,968373437029621910),(455,53330475032593),(457,76170296457911783167934596),(468,30243588114201305465309552467786735685),(469,1837526928123871308),(471,923326993851793540),(473,932334193106534532),(474,68010157747887788702957702),(475,10200973336),(476,986377388634980484),(477,3689691126247949672454),(478,119860593524899),(483,1134990675491389520),(488,279256165937225769),(489,1044953874564694152),(492,1153060606586691772),(494,16913375373),(499,1652879341253935148),(515,436899746557460497),(529,32039670540121858879045636),(547,122060287959175),(549,1013431976379195575),(551,2028478670545409124046229022490628),(570,1837537925454864445),(574,995397782700515474),(575,9445746396066468855963),(580,32040371574952801987854364),(611,38085074455495893823635532),(628,572014334193680422),(647,222108194734179),(657,8523702366),(673,1071984270166909094),(694,9335065894784531349528),(699,9408663718793830637609),(700,123616465476733266517180420),(705,1639370194458083372),(708,9445872497403911995549),(709,127008022667411),(716,38387490413869084560539692),(718,13503584176538181550126),(722,139654017630414),(723,131407076245678),(724,139654017433774),(736,65894058146388948185825332),(750,17614360175956980680733000241349074948),(753,999917878962077849),(758,122106156801986368461291570),(761,9408974521052444680382),(775,140754603008175),(786,213856219611140),(787,53327991848968),(788,216055242866692),(789,218254266122244),(790,8191210155471317213334),(791,1751958533056086060),(792,222652312633348),(793,123315119551120140694773822),(794,224851335888900),(795,3984965149814021595204),(798,468430991934283783),(800,3318029),(802,3252501),(803,3350805),(804,1992356458997280194564),(805,14646958002100945174534),(806,855785096552431751),(807,16979525716),(808,15089679859869974413318),(810,7231862353554427674757),(812,3350817),(814,8043748802220791185540),(815,3252517),(816,3579082728200118837280),(817,123709689569415),(818,9408911456361258516642),(820,3252519),(822,3350823),(823,1769972931565568044),(824,77078356066365883634942105),(825,1783483730447679532),(826,861635889567398971747227549724),(827,1819512527466643500),(828,1842030525603495980),(829,14499402080404399087634),(830,15090571659468149022805),(831,1769972933713313868),(832,1571814550109012044),(833,32038784983802034472189980),(834,3350845),(835,118761685704839),(836,1947346557761475209648865485570052),(837,17614238565689860465460718631850754054),(838,3252549),(839,3318085),(841,38085074460002242498494535),(843,3252551),(844,14905446627756328017964),(845,3318087),(847,1824016129241759820),(848,224307217989731),(849,1783483732595425356),(850,815204312736497688),(851,6789226076823037657140),(852,1837537925454839866),(853,2150190451166623618253540068524057),(855,15436521574),(856,117662039179350),(860,80273342496875),(862,1135008823070892072),(863,3285359),(864,756685010740740136),(865,1643868844672458756),(867,1026900988382969956),(868,954843394345042004),(869,141304156594273),(870,274854729056008854737420501036),(871,138548264091780),(872,1143994578694602878),(873,963850593599782998),(874,819735405523927094),(875,1035908187637710950),(876,684627416702812184),(877,1008886589873487968),(880,657604719426961424),(884,3984965149812410720297),(891,3837377684775725842509),(896,6125021676485269176348),(901,810728206269186100),(908,4464575992130507022343),(917,3837377668281373466665),(923,1567305453124837404),(927,544996034964398118),(929,544992186538844167),(931,9445746396616225054880),(933,138548934582325),(934,1121523315238346888),(936,1837528577726980174),(938,572011034853392434),(942,572010485164728345),(944,14942110420226847948804),(945,1040457422433869993),(947,69825901404230),(949,544994935452770340),(953,1117012568181407864),(960,98531217857769513719308294),(965,29140279623709),(972,1010191112391556271471967510610),(976,455617248347862546894679744606),(983,1148544363716395151),(987,2109620692289712716710386317246500),(988,1035926878865449012),(989,4161011729),(990,574469466974913635768731762820),(991,1026919679208005684),(992,1144039658134380649),(993,1026920778719633462),(994,1116972980930379896),(995,138553766912105),(996,1026937271394050132),(1002,119687567288492761461465120),(1010,31435797989182994966487072),(1017,968366839355875478),(1023,1010191112317769293527727620174),(1028,15089873549292728426500),(1033,5111543585932277018468797414809676),(1035,47832917008403),(1037,9408875427564709216406),(1041,463924093772251215),(1042,1035927977974374454),(1043,828761848849604741),(1044,846777897163497605),(1045,51682885672982),(1046,69825297276990),(1047,8523332619641111781512),(1048,1148536666665377990),(1049,140200014848153),(1050,131401304367238),(1051,69827176489022),(1052,572017629976780822),(1053,69825297047574),(1054,423386197889835033),(1055,34088551882774),(1056,140202229817497),(1057,846764701413171340),(1058,954847243776589908),(1059,123709488226454),(1060,12080578612),(1061,1482872),(1062,8302007711854148894856),(1063,495453140528439366),(1064,119305065463832),(1065,1580821749363753036),(1066,51682885673030),(1067,119307280056404),(1068,544996034964226096),(1069,119307280056406),(1070,1153058408301527209),(1071,140200082071702),(1072,1044962120432017577),(1073,4021840617514677665836),(1074,127558852731046),(1075,127008090284182),(1076,136904298913942),(1077,572017632124526614),(1078,1144033612632408160),(1079,69827176415287),(1080,123709555400851),(1081,1148536666665304214),(1082,139100301197364),(1083,16979230772),(1084,572023680042401840),(1085,32039854985043497118449708),(1086,846777897163530409),(1087,101167351906367),(1088,14647106637931078631428),(1089,1013411083510423705),(1090,9408875427564239454358),(1091,833250047327371304),(1092,6825997952930667626524),(1093,833250050884157480),(1094,833258850064728118),(1095,119307280253014),(1096,1026904286045216792),(1097,1044936279962443912),(1098,1013428677844189334),(1099,69825498669118),(1100,9445881507353825247385),(1101,8302034753247350726816),(1102,1040432681274646678),(1103,572010484828921878),(1104,84122774044758),(1105,968375087236669593),(1106,9371635123209427206198),(1107,118761551667357),(1108,262474724200294771623815618598),(1109,4026867744),(1110,4685941425713019543593),(1111,454896551270432809),(1112,144296839291692997547935750815162031980548),(1113,810717208602132532),(1114,32989040255012),(1115,32040223973969267557703684),(1116,572010484829143110),(1117,69822679744544),(1118,139102919516317),(1119,3837386668333064380454),(1120,34088551882790),(1121,3837386693623106936873),(1122,3837377660034230853670),(1123,454892702644117542),(1124,69822679785510),(1125,4685909891720273322016),(1126,1134991228535906436),(1127,6612379995671306050116424070217734),(1128,4685909891719534927897),(1129,120411020517526),(1130,53332622442513),(1131,98966516178969),(1132,572010484829167686),(1133,391858252256043033),(1135,140202498285725),(1136,55528894308390),(1137,8117414157133615865989),(1138,1121500773102297238),(1139,69825297104947),(1140,572008833883758630),(1141,70126220825214540153864254),(1142,138553766780969),(1143,436900846605959197),(1144,7342659925882056720471),(1145,140203706269879),(1146,7969700589106730508424),(1147,140203706245310),(1148,245019256846076880535025346700424450859012),(1149,30240126844950),(1150,499952891260706848),(1151,123705327009937),(1152,47833453846550),(1153,990895282853224595),(1154,10537320595),(1155,828762947488784520),(1156,7674552683927042113669),(1157,1121527164670107745),(1158,990912327162527901),(1159,138548129177641),(1160,9297983256004196974724),(1161,136900540342425),(1162,32988100558865),(1163,4026794001),(1164,140200082071705),(1165,140204444410009),(1166,53332488224785),(1167,1153058406153920665),(1168,122408203811973330150506500),(1169,1153058409375260825),(1170,454896551404675113),(1171,468429889603969032),(1172,391859901523484697),(1173,1013430876867526816),(1174,139654687866964),(1175,47834460635158),(1176,136901949841561),(1177,486445941139071012),(1178,495453140528291910),(1179,4058752127208035762198),(1180,819740899793092633),(1181,53330340872217),(1182,69827176489054),(1183,8117414164280642871441),(1184,7181500457),(1185,1040455223679320279),(1186,972895730301067411),(1187,140754602959038),(1188,495453140528439334),(1189,139654017376430),(1190,554003234286264390),(1191,9445746396616225038496),(1192,9445872500154570481824),(1193,77379554463061318959366301),(1194,972878685320454277),(1195,127558852329543),(1196,990895284665188509),(1197,1035944471051493460),(1198,828762946817564807),(1199,1040432681274491015),(1200,8191210148874247389329),(1201,131403989049519),(1202,8560329700476370092167),(1203,55617339886213689806479454),(1204,69825297080375),(1205,572016533284118576),(1206,140202632265839),(1207,101167352037439),(1209,1071978770998018193),(1210,9445881505693751984150),(1212,53332018831392),(1213,16912916580),(1215,1787959290313760772),(1216,1837526928593731665),(1217,123315119569141137683497041),(1218,495453140394049613),(1219,1035953266741813289),(1220,1044953873960206407),(1221,17614360255194815450199064448174727207),(1222,1116968032187777040),(1223,262474118076966323544475885574),(1224,15053020599040051159118),(1225,972895730905170070),(1226,69827176046639),(1228,34088551653395),(1229,136354743525417),(1230,53332421550148),(1231,572010485097168925),(1232,572010485097603104),(1234,140203706212542),(1235,140202162503791),(1236,140202229817551),(1237,1117015317564457080),(1238,876596),(1239,3689691126247949647876),(1240,69822679752751),(1241,3911128625126249308166),(1242,30829305680793252013326340),(1243,1144034165945630846),(1244,7674638256169058181253),(1247,7181500496),(1248,572016533284118608),(1249,127008492945623),(1250,378344154771636230),(1251,122060220833942),(1252,140754602934455),(1253,58830852235300),(1255,30239858483222),(1256,57177826205701),(1257,468430992672219143),(1258,3837386693622704234528),(1259,486445941273698340),(1260,3837386691975785865248),(1261,138553432137854),(1262,486445941273698372),(1263,8523595835),(1265,1482836),(1266,130857454854359),(1267,468430992873545735),(1268,1148557009174143198),(1269,7305658333200229924999),(1270,1026940575633997924),(1271,1135008823070081048),(1272,9408974521052444737726),(1273,3837377657284981891077),(1274,127008023158934),(1275,118210252169382),(1276,972895727079120967),(1277,33539064520742),(1278,572024229395554366),(1279,58830852235332),(1280,69826370846779),(1281,8154384208672582598789),(1282,104465886789671),(1284,1819512527466668073),(1285,69822209974304),(1286,981902380337037398),(1287,104465954168995),(1288,9335169515514481582200),(1290,127008492937429),(1291,549710667369743584149977751590),(1292,8560329700476840444040),(1293,14942434715138039472204),(1294,14610393321811267543116),(1295,1004420928631717972),(1297,140202162454711),(1298,48851583274180361919220573648344784919),(1299,1040453574210543766),(1300,14497276111),(1301,70126110225840184721735812),(1302,120411020517574),(1303,70126110225840185393381574),(1304,9334975842585475784844),(1305,1153061707776245966),(1306,8560081976655522889765),(1307,1468220762757849127),(1308,56628540227631),(1309,463901001544548359),(1310,17614360175956980570034520299795529732),(1311,32988368936977),(1312,855785096552505513),(1313,1148538315999994054),(1314,53332622876701),(1315,12282208403),(1316,9445746397715736682656),(1317,1153045214162182304),(1318,140754602958911),(1319,15101255833),(1320,972878686863958151),(1321,999917878961954969),(1322,1026913082138239016),(1323,972895730301067417),(1324,486445940870610961),(1325,69825901346878),(1326,1134976378954219544),(1327,59380607868999),(1328,8486358059002946240680),(1329,855785096552300583),(1330,572008835561693263),(1331,60480119504913),(1332,59380540940324),(1333,7969822195093433688197),(1334,549493036112338997),(1335,572010484829167645),(1336,8818543570815791923350),(1337,77380661294717441678770326),(1338,120960776315013),(1339,8302034753247350358161),(1341,1153045214564941977),(1342,140203303690447),(1343,140202162692249),(1344,17114521753),(1345,69825297104943),(1346,3136189716049170718726),(1347,972865490711134341),(1348,118761685901462),(1349,118757524684945),(1350,828755250437603473),(1351,53332488618009),(1352,34087612186641),(1353,423386199231766547),(1354,1076417492459208774),(1355,69827176546359),(1356,9445881507353825247377),(1357,1121523315238158504),(1358,77379554490089514531528857),(1359,1153061707843354831),(1360,136904701575303),(1361,9445746397716005191837),(1362,69822679785494),(1363,391847256133115929),(1364,53332622385169),(1365,972865490711134343),(1366,15101255815),(1367,8302025743848535875744),(1368,69823015346224),(1369,572004985123282969),(1370,60480119504937),(1372,83017289097266),(1373,53329871110173),(1374,53330475188253),(1375,32040297760945562395926534),(1377,6510067729),(1378,4161241129),(1379,140200014823574),(1380,1040432130579177622),(1381,140200082071718),(1382,8302007711855222661270),(1383,1013428675763445910),(1384,123707407655065),(1387,423386197419933718),(1388,981901280825409620),(1389,140200350539933),(1390,262474420197722747261088219140),(1391,4685936918815998386255),(1392,38085074460002242498510924),(1393,727940178971584252433408524294),(1394,1153058408301519017),(1395,224855832567814),(1396,981897982155882520),(1398,828750302635278481),(1399,1040457421293019305),(1400,1837537925454880826),(1402,16040902799),(1404,1468229559052197894),(1405,47832447107091),(1406,1040435979876753577),(1407,28412966877248269764984855),(1410,3468379745757845430296),(1411,122060220711095),(1412,118210789040223),(1413,1918587497650707283972),(1414,815244452025278614),(1416,123709958054038),(1417,1013431976379072662),(1418,436900846203625504),(1419,7969961814928219381907),(1420,423386197419933721),(1421,828755250907390102),(1423,1148544913472209071),(1424,3209981195394148917252),(1425,33249297412579080020803660),(1426,2150192940044241336510272697122852),(1427,69826371084375),(1428,3763487110841554223108),(1429,314468810017979606455237853228),(1431,53332622811168),(1432,1135008822264774680),(1433,130857387729111),(1434,32038674249289996760563716),(1435,1071983720276615337),(1437,1475820599486753849348),(1438,247606143699950350403966746630),(1439,262460819745340580137078677510),(1440,572017631654699070),(1441,436899197473169440),(1442,1008926177124515936),(1443,243207575561093124),(1444,9335047910074916995096),(1446,4058752127205888016406),(1447,999917878961954963),(1448,954848888547090457),(1449,116558701961241),(1450,130857387237542),(1452,14610298741271156154444),(1454,120960574496901),(1457,463904850171043881),(1460,3837386668332997222408),(1462,4685972946511357853718),(1464,1071984270166507591),(1466,391843405828792327),(1467,855784545857093785),(1469,549493036447842323),(1470,423386199232012307),(1471,121502545084448),(1476,855784546662424742),(1478,1787975784867184646),(1480,8523726907),(1481,572014332650053680),(1484,468429893160902701),(1486,8302034753247149031569),(1487,1842030525804879918),(1488,101167352037529),(1489,3800484172986658979881),(1490,8560257638483614703761),(1491,262474420123940274566078980100),(1492,999917878962077879),(1493,53330475089945),(1494,2150079035656061487387155575750660),(1496,9408974521053384278206),(1497,828750302635163783),(1498,423386199433158681),(1499,1842020078028251140),(1502,855784546662424726),(1503,60480119504941),(1504,423386199433338905),(1505,8302034753247149424800),(1506,9445746397716004733073),(1507,262474118076930293647676858374),(1509,12818284576),(1511,1819524075560099884),(1512,4685968447862754295870),(1513,34088887230481),(1516,69825901084731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2697845,get4 s2697845 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2697845 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af440983c1078d 0xf1e20f842d0002 0x12d425c867d0755 0xd240a644f1878e) (w 0x1e740a6c11b0696 0xd6c1e084f90f66 0x12d425c83c709e2 0xd2609a841f085a)) (q (w 0xf1e16f82dd0049 0x2a3c40483c10755 0x13c620f842d0046 0x20821a4c3491041) (w 0x1b2c3084135826a 0x13c4259871f067a 0x19f61a484b9096a 0x1e1433e82e30269))) (q (q (w 0x1eca09ac0010692 0x2b841f4871d11b6 0x19da1a4c41f026a 0xa7c19383531732) (w 0x17c2e382af014e 0xeec59486390a1a 0x47c5ba86250c62 0x19ca1ddc8db01d6)) (q (w 0x15fc2dc416382c6 0x10341578163052e 0x1c6435685c70c56 0x20bc40685790a1a) (w 0x3ac1ac81b500f6 0x5fc37d88db06e2 0x8c3fb80c10776 0x58e20f8001085a)))) (q (q (q (w 0x11dc38e87b312f6 0x941a483a508de 0x5dc5864349826a 0x19f60c8831e881b) (w 0x1fda356c0010f0a 0x41a487850cfa 0xac42164349826a 0xe621a4c349083e)) (q (w 0x159c0da867d80f6 0x58c0bf88030df6 0x2b8423784770776 0x1fdc216802306b2) (w 0xfa41b880c1026a 0x1e14174871d11b6 0x107c3d983490002 0x58e20f842d0562))) (q (q (w 0x52600680130291 0xd32116c4670459 0xac615c8b3d048e 0x10ec1a4c0e10459) (w 0x107c57083e90777 0x6843fb80010f0a 0x14b40f146b58d76 0xb2416583270d7b)) (q (w 0xc3433b46cb886a 0x1b2c1dd47218612 0x19ac35a84770b8e 0x1c7439d8631032e) (w 0x31c08d80f10552 0x1e743fb80d301b2 0x4d400087850f66 0x107c0b1842d0046))))) (q (q (q (q (w 0xeee0cb831e82c7 0x1ad638880d30f21 0x79c36782431051 0x283c16a810f0212) (w 0x1cec409c33d10be 0x43c280cd11b7 0x23760b183c71042 0x258c1d681ed0b4d)) (q (w 0xc54332809105aa 0x71401782bd04ba 0x65c07c86cf0016 0xc7c528812b0336) (w 0x1e141ac807d08ce 0x1c7421683c70002 0x2084259841f11ba 0x2460b181350fee))) (q (q (w 0x1c7409acb311231 0x2084048879d01a6 0x40b182bf0f0a 0x12e425a84f08123) (w 0x9760bf86de82c7 0x17b2278c5d50121 0x205c21d86cb0646 0x3745908003016e)) (q (w 0x3761e088b68007 0x2b322f6c17d09f2 0x147a332c7f910da 0x2bd40b946cb8a1a) (w 0x25c619f8a7291bb 0x46c1d5835b0299 0xea40b184f90e0e 0x8a421684b9096a)))) (q (q (q (w 0x36438343a9883e 0x141a46bc8d70dfe 0x10541de4977831a 0x97c283822f081e) (w 0x12ac30b818d11be 0x14444f486110502 0x1ad446b86170966 0x1e4c069871292f7)) (q (w 0xea44bd85d112fb 0xea604884f10166 0x38409189890875 0x10441be882e8247) (w 0x265e19f8b1e92f7 0x268e00a800b0da9 0x4dc0a5808b0da9 0x268c0ab81550272))) (q (q (w 0x167c2f7860c9377 0x26ec258849f05f6 0x1eac4cb89a3045e 0xd6c00280310e32) (w 0x62425a81170966 0x1ea217dc0d90e52 0x1e2417d860d8ba2 0xa17dc41f085a)) (q (w 0xeac32286690236 0x12e420f8b590d3e 0x53427c4645896a 0xd6c1e087931347) (w 0x8c00081410c8a 0x12e408b841f085a 0x13c41d482fb096a 0xdc441749bd8122)))))) (q (q (q (q (q (w 0x1c641ff843b0f2a 0x1a2c27c807d01de 0x46c0be80c50ede 0x41ad83ab0c8a) (w 0x13c4216802306b2 0x12e41d48117083e 0x36439940c5896a 0xbec4de80c50f26)) (q (w 0x31604884f10752 0x205c166803f1615 0x2c8421d85b9068e 0xf2427c814d022e) (w 0x40a086450782 0x45c20f842d0046 0xea417d84b50972 0x314288809109e2))) (q (q (w 0x8c2f68726829b 0x1a2e1e089a28bdb 0x5342f680d90c8a 0x12d417d80c50a22) (w 0x8c04880010972 0x45c20f84f1085a 0x99439440c58752 0x1e243d380d90c2e)) (q (w 0x2441d484f10966 0x185c132414d818a 0x79433942658f22 0xa3c14b851303c6) (w 0xfb404d85b1109e 0x16ca0f2c3e907ca 0xc9c14788c104da 0xae4184830d0ce6)))) (q (q (q (w 0x11dc2e385130a2a 0x79615481e515c2 0x1aec0d0862b0002 0x3c4318866b0236) (w 0x107c063842d0046 0x6841b080c5029a 0x99408d86910d76 0x13c421680230966)) (q (w 0x31404883a9083e 0x3f42e04265829a 0x8b44a8849901ee 0x119c0c88a4b0a0a) (w 0x12cc3b787910c2e 0x68433581e485f7 0x1aec318862b0e66 0x46c07880d9018e))) (q (q (w 0x244000826505f6 0x107c278842d0046 0x9960a680c50752 0x3143c881910751) (w 0x48c18f42fb89e2 0x11de03e8567045a 0x14562d8828f0b39 0x11da2e0c971062d)) (q (w 0x43b7879105f6 0x107c278842d06b2 0xbee13280c50752 0x17b60c481910e61) (w 0x31c35d81a1135d 0x144417d811b01e2 0x8c062814d04ca 0x1a2a062c41f085a))))) (q (q (q (q (w 0x12e425a864506b6 0x408b842d0046 0x1e7c06c83a90f6a 0x536062841f09e2) (w 0x18c4335862b03c9 0x26bc063842d0046 0x31c35d814d0342 0x1ed43cf811b01e2)) (q (w 0x107c2168023018a 0x1b72062c4f10002 0x5dc0c584f90816 0x52c0478ae8829b) (w 0x55c0aa81390276 0x265c2cf822f1692 0xffc0d641a18e06 0xdd403a8397000a))) (q (q (w 0x42421d86d906e2 0x2bd40b980e1021e 0x16340a681a10e2a 0x11b4383833d0c2a) (w 0x10c4214802511ae 0x13ac15f84b30bbe 0x107c2168359096a 0xafc4438918829b)) (q (w 0x6240c786de835b 0x7960bb84f90816 0x8bc00680851461 0x2bb417187410d82) (w 0x9961fd8283106a 0xc400983bf0009 0xafc09b813b04ca 0x2462132c3fb01fe)))) (q (q (q (w 0x185413282fb9112 0x3fc19e816f02e6 0x36425a82bf0966 0x6b406c81e504cb) (w 0x5360008163029a 0x29c2c481990dc9 0x12ac3a28707045e 0x1eec36e41638c2e)) (q (w 0x8bc2c481770332 0xcec0b180d30e06 0x12ac30b86110642 0x120b1c8d70d6a) (w 0x20cc3bc41ad86ea 0x5340b181cd0002 0x31427880910966 0x5360c48b1a8123))) (q (q (w 0x58e39e82e301fe 0x1e1c059879f01b2 0x427880c50122 0x47c5ba80bc8123) (w 0x1c7407580b381a2 0x34440440c58f66 0x11c42ea80c483cb 0x24425c848b09de)) (q (w 0x1b3c00d8002818b 0x62458680f701fa 0x45c3c2873b0f66 0x420f80c50baa) (w 0x122c238869f091a 0x2444c886470cda 0x175446d40038972 0xf1c048848d004a))))))) (q (q (q (q (q (q (w 0x45c2ea8a5c818b 0xc15f80c50753 0x15e428a84888007 0x131435b86bb0d7e) (w 0x8441e183cd0e3a 0xfa406880c108e2 0x107c3d9871d1252 0x1a4c49440c58122)) (q (w 0x31424887b30e3a 0xc2ea809108e2 0x198c03986c0818b 0x4ec2338503024e) (w 0x124613f813707f7 0x1ab2278c5d50fed 0x414a82e90baa 0x191e233884c8a2b))) (q (q (w 0x314001851509e1 0xc54121887c8007 0x414a40c58676 0x1a2e2ea88128a2b) (w 0x1a2c06685d50e75 0x145628a83c7076e 0x1452323c07d0c8d 0xe00182bf0752)) (q (w 0x11c4277848b0165 0x2ce49483e901d6 0x2cc3c8818d11ad 0x12221d4c0910e0e) (w 0x1b94059829f019a 0x185c1d485070836 0x1c1c3ce80b30f22 0xc04884830966)))) (q (q (q (w 0x16e419183128167 0xc4e14f87bb06a6 0x58411782a10151 0x586042815302ae) (w 0x1c40b083130dc9 0x120c07b80fd0e16 0x1a1427784ed0e8a 0x123439381891322)) (q (w 0x1e74000876f0972 0x24400187910166 0x145604a80a88753 0x122c08b801b0c89) (w 0x2440598001091a 0x52a322c0030f22 0x5cc19f822f127e 0x1c2c18986e50126))) (q (q (w 0x9fc09c81370c8a 0x1c9c34281890752 0x123427684ef1322 0x120c25987910972) (w 0x1e7405987450122 0x8bc2c443138006 0x185c53d43a98c2e 0x12cc059879d0626)) (q (w 0x2ce00180910906 0x2ddc0b981ed15e9 0x62c0f2870701fe 0x16342db829f0dca) (w 0x2644393833d0c2a 0x12cc25c848d09da 0x1e24000876f0122 0x47a189c0030166))))) (q (q (q (q (w 0xc4c45944ef80aa 0x1e9a001c0030166 0x163453340b39066 0x62c36e86150627) (w 0x13b425980d3067a 0x12e44c8811b040a 0x2c8a2c4c0030122 0x18542c681a10462)) (q (w 0x34c573871d067a 0x46c10284ed0966 0x11c424584b91322 0x235c2c480030122) (w 0xad435a8003056a 0x8bc4dd41a18006 0x1c6430642318e92 0x62411889970f56))) (q (q (w 0x8c601887b30e52 0x99408b81350f09 0x2b9c11880010312 0x45c25c89910236) (w 0x120c00181a1091a 0x8c417d84b30122 0x120c259800115ce 0x68425c89910236)) (q (w 0x4d60488003091a 0x55404381390295 0x682118c22f02ae 0x4d400087790166) (w 0x131457386ba8343 0x46c359426588e2 0x107c07882650e6e 0x68417dc0d904cb)))) (q (q (q (w 0x4d60018091026a 0x1c720d0c65b0375 0x4d400180d30ada 0x13b633887b2898b) (w 0x4d22b6c46714ed 0x1dc22c4c4c50322 0x18360008785039a 0x1624306883309d9)) (q (w 0x24424184b3098a 0x1af42e344c5826a 0x13ac132809089db 0x36400184c5026a) (w 0xccc0a540038006 0x143457141358672 0x1f4452812c84cb 0x2642199c86d14d6))) (q (q (w 0x175441044c583ca 0x1e7a306c0030b13 0xc38f860d01a6 0x1ed424681628c8b) (w 0xc00087870c8a 0x6443fc41638122 0x19c6001864502c6 0x58c3da82e30665)) (q (w 0xc00087870c8a 0x17543cf41638ce2 0x24425c89910236 0xcce0b180031042) (w 0xccc30682fb0f3d 0xe048800302c6 0x8c01e8bb50c91 0x2d4216843709ea)))))) (q (q (q (q (q (w 0x2642048c41f1056 0x60c0f284f707c6 0x107c0488437076e 0x2b9c4c840918006) (w 0x107c21b84f707c6 0xc582809082c7 0xeda048c09101a6 0xc04881e59782)) (q (w 0xffc02686dc85f7 0x13d42798359030a 0x10c4236841f085a 0xdc427584290bbe) (w 0x265c1178154809b 0xf4c57484df0276 0x208c38a856300f6 0x107c08d899107c2))) (q (q (w 0x10a42ef843108da 0x120c1b8870309d6 0x5dc0c286dd0e3a 0x36437f804d02c6) (w 0x20ac077843705f6 0x107c01280911782 0x5dc58d404d8006 0x24641580e109ea)) (q (w 0x15fc0db829704a5 0x171c2f58673061a 0x18fc51c850d0102 0x26bc59483ab0552) (w 0xf041f18b050c56 0x61405a802315ce 0x13cc21681a502fa 0x107c21b803d09ea)))) (q (q (q (w 0x3145de40819056 0x1da43d9873b0f3a 0x1dba062c8870f0a 0x3840a641638baa) (w 0x94e2ea8726834b 0x221c0628163034a 0x62458640c581c2 0x1e1439d879d034b)) (q (w 0x17443c942fb81c2 0x7441a382c68667 0xfac2a084f70b6e 0x1e5455f856307c6) (w 0xdc428f85c30a1a 0x182c04a816a876f 0x6240aa827f045e 0x841db833282d7))) (q (q (w 0x10dc01e842b1616 0x3b42458485083e 0x38417d8163034a 0x45c040848d018a) (w 0x134001882b0002 0x5c0098018818b 0x3141294019801a 0x1234415800105f6)) (q (w 0xc02681170102 0xd1c0f188c0818b 0x23520d2c5b7051e 0xa841174253830a) (w 0x105c04480b102ae 0x45c58280c485f7 0x692199c003009a 0x1f54333882307d6))))) (q (q (q (q (w 0x18ac31489911302 0xccc07680db15ce 0x20ac01e84850002 0x204062841f086e) (w 0x13602681170006 0x1472062c9390e11 0x4dc13f41a58352 0x38442f823c8667)) (q (w 0x1a9a1a3c0031056 0xd1c3c4882b01c2 0x106c33e43478006 0x11b61e3823c876f) (w 0x79402683471166 0xba432341e58006 0x13c441580e1052a 0xc02681e50002))) (q (q (w 0xd1e0c8822c852b 0x1dbc3c8882b01c2 0x1340f28001052a 0x24443d941e58006) (w 0x147e15a86b4852b 0x1de2305c04d03ca 0x13430580010166 0x171c2f586768167)) (q (w 0xdcc2868a390756 0xae417c86768bd7 0x144c28c828f0b8e 0x2be41f58a5f0b6e) (w 0x18c415485eb1652 0x6dc15c45138d3a 0xd6c2898519861a 0x36c57382a9083e)))) (q (q (q (w 0x14bc14b8adc8a27 0xf2459485b10b72 0x144c4d7844f0782 0x36c15480d9083e) (w 0x143437b85ea8a27 0x17ae154841f0a32 0x182e59e83090ced 0x16cc1e1852b0ce9)) (q (w 0xa5c15c824f0b72 0x28e42f5860b061a 0x144c21687371652 0xaa406c8001083e) (w 0x2b9c35980db0c62 0x10dc01e80b301da 0x134001841f1056 0x34c54240b383ca))) (q (q (w 0x107c21b8513807a 0x794001852b9056 0x18362e887128bd7 0xea625589710751) (w 0x1c0c070871d0c2e 0x36437f818d09b2 0x2f040f2882b0166 0x61a2f5c0030bd6)) (q (w 0x13641d440a18142 0x1d043c287250c2e 0x406c85ed045a 0x17ac001882b01c2) (w 0x13602681e50166 0x2ce0c184c509e9 0x1e7a0f2c0950155 0x16da1d4c04d0b12)))))))) (q (q (q (q (q (q (q (w 0x34c1d444c58b26 0x1cf21d4c04d0e3e 0x20424681250312 0x43c3866500fa) (w 0x20ac07083a9022e 0xea4174804d0006 0x162602680010f0e 0xae40f482a11469)) (q (w 0x4ec0aa8307045e 0x1bf42b182fb136e 0xf844118185101e 0x26443ea84831042) (w 0x1f411687f90102 0x45c3b680010f0e 0x36c3158ae701c2 0x31c20f8437007a))) (q (q (w 0xc41581890552 0x1e7c06c873d0752 0xd42040c04d0b12 0x52a1f0c327051e) (w 0x2bfa2c9c22f12b2 0x20ac1d481170102 0xc02685890f3e 0x13614f878a8007)) (q (w 0xeaa040c26903c5 0x26845978bb707c6 0x12ec08c80d109ee 0x1b5c2b188608753) (w 0x17f419784ec8b13 0x2eca276c2c90596 0x3dc19945eb80ce 0x18fe13681e28667)))) (q (q (q (w 0x78c335869b06f1 0x14bc136803f0c8b 0x107c21d8839059a 0x400183290982) (w 0x19c62338aaa8ccb 0xcce0c884ab0665 0x58e00081630f09 0xfac297826d0c89)) (q (w 0x4194860711d2 0x20ac20f8437007a 0x4d452043eb8006 0x191641488270486) (w 0x19d6084810f0db5 0x19f606080d10c69 0x2c2ea86450e75 0x1a1644e86ae8c8b))) (q (q (w 0x15e401885890212 0x1914060841f0cfa 0x17544014589819a 0x2034084889c8d17) (w 0xde42ea80310d9e 0x1a741d586f70a1a 0x191434580d10b12 0x12fc20f8237019a)) (q (w 0xf1c1b880030982 0x10ec11e81630bb2 0xbdc33d4589883e 0x17fc2fc85c7069e) (w 0x2894427850d0cce 0x107c08c868b0d5e 0x8dc07284350002 0x8f41e385d9113a))))) (q (q (q (q (w 0xc0b1858901c2 0x199407582368b13 0x165c30145898b12 0x64418f87a68bf3) (w 0x12ec35246458f4e 0x19ee2c481170006 0x1a4e06b85ed1619 0xd3a352c6470fd9)) (q (w 0x1a940e38307081a 0xeac4d9842d06b6 0x107c34986351642 0x12ec07780e105d2) (w 0x1994194881702c6 0x12fc26085890cf6 0x19444c841c78006 0x3843498648881b))) (q (q (w 0x45c20f8437007a 0x71c0b1882b016a 0x5dc32587d48b13 0x38405a85891636) (w 0x20ac20f8437007a 0x58c1748117038e 0x17ec0f089488b13 0x1e8434545fb8656)) (q (w 0x3842ec889d0d5e 0x143437b46499056 0xf341e189c08c97 0x1cdc2498b290ca3) (w 0xacc34e86b3119e 0x1c2406880cd0cfa 0xf1c3244493883e 0xf44ef81630926)))) (q (q (q (w 0x2d42168589086e 0x71c001882b083e 0xf1c1d48236878f 0x107c0e384371056) (w 0x12211bc5890006 0x1a2c1b9850d0eaa 0x8f420f85d90d0a 0x8f601e80e1168e)) (q (w 0x8f21e3c5fb08f1 0x10dc011842b08da 0xacc001882b083e 0x277c0b180b50046) (w 0x20ac20f8437007a 0x58e0e382370006 0x58a11bc5e71279 0x220a0b1c1c707d6))) (q (q (w 0x9640e741c7910e 0x2cdc10e89b90162 0x7b42b1807b0836 0xa7c2c687b90dca) (w 0xf0c24485b1050e 0x3340c68211079a 0x10b40e3870711ae 0x1e24000876f083e)) (q (w 0x12ec3c884c1097e 0x1dba11ec1630006 0x1e443c48001038e 0x71e0b180030976) (w 0x47c0bf83b70dc9 0xb1455f8563006e 0x1c1c1ac835b0092 0x1ee42d8404986e2)))))) (q (q (q (q (q (w 0x22dc57783c10792 0xdc421a80490f26 0x12fc26084bb0f22 0xc0b180010ede) (w 0x163459b87b88093 0xf041e487930b62 0x12421d88f906b6 0x1dbc20f80230856)) (q (w 0x12ec25f87890002 0x71c383823d0006 0x2b7c206404982c6 0x227432387950f22) (w 0x43b78117110e 0x10dc01e80e10f12 0xc216882b016a 0x71e0b18049083e))) (q (q (w 0x2ca446786511161 0xacc34e86b30e6e 0xea406880cd0cfa 0x10b405a81c70e0e) (w 0x10dc01e89df02c6 0xc024882b083e 0x191c0488790838f 0x384000876f0856)) (q (w 0x58c00088871056 0x2c52048c049038e 0x107c21b80b30306 0x2ca41e383aa8167) (w 0xb6a11ec6290cce 0x8f41b9879503da 0x3841ad86330642 0x18ac32981310cfa)))) (q (q (q (w 0x10ac066803d0046 0x71c3b78789086e 0x1c1c072841f0002 0x277c41581630122) (w 0x2702098c0030092 0xd8459483c10792 0x19f43488131089e 0x3940598023019a)) (q (w 0xf40e380910e0e 0x107c024882b086e 0x1c1a024c1630006 0x1e4407080eb068e) (w 0x1241f584bb0cca 0xc00081630ede 0x3642f681248093 0x12ec024807d01fe))) (q (q (w 0xae2048c2e30006 0x7b45aa40b3849e 0x16c42c6858f0e2a 0x36410883cd0786) (w 0x12fc25d804901a6 0x10b404880030982 0xa7c24440e5883e 0x120c2b686e701b2)) (q (w 0x64421687a70966 0x107c07282290f4e 0xc25d8049056a 0x4c61fd827e81cb) (w 0x36424184910e49 0x1de407f8191085a 0x3943a080250ee2 0x12cc0248001083e))))) (q (q (q (q (w 0x52a072c0030976 0x1320b1c1350c5a 0x6b43d541c782f6 0x3842b1835b0876) (w 0x11dc11681230f52 0x1e9c0c8864500fa 0x12420f81170122 0xd6400184bf0976)) (q (w 0x165c2d9409181ca 0x163c59b8714835b 0xf244be85b10b1a 0xc4a114c35b0782) (w 0xe6429f86dd07fe 0x1b641b8807502c2 0x1c0c07081090876 0x29c211ec56303da))) (q (q (w 0x218429e894b0672 0x1c540f68563047a 0x1401888b70e32 0xd6426084bf0bee) (w 0x12ac0c680db01ca 0x1c4438e82b511ae 0x12ec048841f01a6 0x8a402484b30006)) (q (w 0xc02482b501a6 0x244102809101ca 0xccc09840058092 0x1e1406c87250956) (w 0x1dc43bc819101fe 0x12ec0028741004a 0x12400180010966 0x142958048800b)))) (q (q (q (w 0x960cb822c800b 0x1a6c2e3852d06f1 0xb2c164866b0bfa 0x246260843509da) (w 0x26c413580a106a1 0xc3430540a18652 0x78c32580e58562 0x18e433380610142)) (q (w 0x18c41e183cf0cae 0x84431586250c52 0x36419488c901b6 0x3b426084bf0552) (w 0xaa407880910876 0x107c02480010006 0x18fc3034131800a 0x24a409842119182))) (q (q (w 0xaa400084bb0122 0x124001841f01e2 0x24600283eb000a 0xaa419480a101c9) (w 0x1841ad83cb0782 0x12ec25f84c10756 0x10b406980030002 0x195c318811b01b2)) (q (w 0x36c31286390c56 0x107c04880c701e2 0x141f58049000a 0x7b429988068007) (w 0x162b9857103a2 0x1dfc41580e105b2 0xa024c0010006 0x25bc3014061935a))))))) (q (q (q (q (q (q (w 0x15c42ba81cd1032 0x2463bf87ad000a 0x28625d8acb1031 0x205405080910fe1) (w 0x1eb4000877f000a 0x15cc2ba85c70552 0x124001841f00c2 0x15d42e382a90f5a)) (q (w 0xc0308573083e 0x1260708ac6800b 0x1444580d30e2d 0x15d42e382a90002) (w 0xc0308573083e 0xe07f8ace8003 0x1e42002c13505ad 0x212c424406189e2))) (q (q (w 0x1864232885c8123 0x3961ee802e8143 0x12ec41541318a4a 0x8f657a81708453) (w 0x96607b80fd0f89 0x2ba13fcadb0295 0xb160a582b38546 0x2532189c4df0ee5)) (q (w 0x17ac1c943338b1e 0x90c13f43478322 0xeac31e863484ff 0x19c36743939046) (w 0x90c15e43a980e2 0xf1e52682c8876f 0x2ca21e5c67d0755 0xa5c33b43cf807e)))) (q (q (q (w 0x126c254801687bb 0xfee33e898087d7 0x212a206c13b0ee5 0x168c30a442b8002) (w 0x11b6140822e889f 0x212223bc4ab1545 0x27a2215c42b0002 0x139c18944798b3e)) (q (w 0x126425381468627 0x1246000881c8913 0xd1a0d6c28f0359 0xd1e234819114d6) (w 0x10aa160c0fd0581 0x13b638e849381a6 0x14fa1a3c491068e 0x34c38e44f18b1a))) (q (q (w 0x1ecc559871c8a57 0x20841a382e505da 0xd1e24886190856 0x159c0e4836b0a49) (w 0x3960e4836b01ca 0x14b606c80250e71 0x20ac16583e9079d 0x188a1e7c41f0876)) (q (w 0x61448e4347868e 0x13e02783568b13 0x10ac06c89130e75 0x1b3a1a3c4ed068e) (w 0x10b2276c109021e 0xfdc1cb45a39322 0xfde0c0891c872f 0x13ca2f5c3370c59))))) (q (q (q (q (w 0xce416d44f38f02 0x17ee26587728673 0x54a305c8510a09 0xcf4498462d8276) (w 0x1c74176891e8c67 0xd1e2498491068e 0x13c2248c1df1669 0x2ae4323449386e2)) (q (w 0x220c3d882a90652 0x1882278c42b0002 0x16da278c4f10bee 0x26e437c46398816) (w 0xcd231fc287053e 0x1be420b8161093e 0x1d94143829f0c7e 0xc9c0de887a82c3))) (q (q (w 0xaa428c883f0646 0x107c25c84b5037b 0x38441583358856 0x18fe00080ff0f62) (w 0x18fc322c5d11001 0x207a31fc001068e 0x18fc58d464990be 0x13c440f86170fea)) (q (w 0x1ce40c48001068e 0x13c6000842b01b2 0x18fe40085d1068d 0x13c600084f10e35) (w 0x842057c097015d 0x84631486670652 0x1054183890d0019 0x5842818ab1081e)))) (q (q (q (w 0x14b439c82590956 0x12cc0c8807d01b2 0x1fd4215834702c3 0x7f410842598002) (w 0x20ac070852c8423 0x214430b881f04b2 0x13c444683470fea 0x966000871b0856)) (q (w 0x13c438d83351119 0x1ffa19ac00104b2 0xcd4296c0ef15ce 0x13c4446842b083e) (w 0x96425a84b90e36 0x2b9c2d143358002 0x419a863e8c97 0x5ac17d840c866b))) (q (q (w 0x28440c4807d0eca 0x17ac0d182c482d7 0x5ac2738411012e 0x20ac0708ac30df2) (w 0x5ae0c4807d0eca 0x3bc31585190ce5 0x5ac19183271056 0x13ac15483470c42)) (q (w 0x223412c80d90e72 0xcd400084f10e36 0xb1621580db018e 0x1ce4275816b0c41) (w 0xcd4415416b81b2 0x2604021864a881b 0x19cc14b8ae7083e 0x10ac06d80c70c56)))))) (q (q (q (q (q (w 0x10340778855133a 0xd1c0b58323064e 0x223419a842b04b2 0x10e000871b09e2) (w 0x26bc1d083a30695 0x18ac33982970086 0xc9c20680ef15ce 0x36c162816b0646)) (q (w 0x22341a3842b018e 0x964000871b09e2 0x10e21580d3066a 0x182a0b5c40109ed) (w 0x1ce212cc4ab032e 0x10ac12c82c581b2 0x12cc38d8043068e 0x1dca12cc0010fea))) (q (q (w 0x25d219ac499094e 0x207c4e487b10552 0x425980430976 0x27243d8852d0856) (w 0x12ec25c84b5103e 0x10ac20f84b304b2 0x20ac12cc0010086 0x1fd442889508697)) (q (w 0x292c2668772881b 0x644428840d08ee 0x10ac16287f50e36 0xb160008043068e) (w 0x207c53781890e71 0x14b614f8a5889e3 0x10ac06d80c70421 0xbee25882fa8423)))) (q (q (q (w 0xca40778a5b0421 0x3842788b1b111a 0x1e62108c001103e 0x2b9c10785eb883e) (w 0x1044159420f81de 0xc4c3b985c1012e 0x1a62159c76505f6 0x162437c45c18646)) (q (w 0xd6c1c9846f0566 0xd1c20f85eb041e 0x36439c80e10086 0x3bc57380db018e) (w 0x1dca107c0010856 0x12c424f8313153e 0xace307822f04be 0xd1c03e820f1016))) (q (q (w 0x84428880430eca 0x2c6c44680d90e72 0x624215800101c2 0x421580d90e72) (w 0x1c6c12c82c50696 0x41a386450002 0x83e2788b1a8087 0x10e21580d30085)) (q (w 0x84602185c9068d 0x142212cc2e51139 0x16ac42742c588d2 0xd2e06c873c868f) (w 0x259a1c9c32916c5 0x1472215c43901c2 0x15942f2446f8362 0x100405e44f188d6))))) (q (q (q (q (w 0xc16182814a8b57 0x1f122f5c0ef0871 0x2b9c34e460b83ea 0x2952279c41f09e6) (w 0x15543f6463f8ab6 0x194603e88928c97 0x1c4a32bc5a10a79 0xdf429f46658ab2)) (q (w 0xb6c0f983048cf7 0x1a162a787fa860b 0x260a580090cad 0x55c09d808f0ee5) (w 0x195e508808f82aa 0x298a348c54d13ad 0x1cc2349c203026a 0x744249469982f2))) (q (q (w 0x6ce19b81b28927 0x49a19bc1771795 0xfc46346a581fe 0x1a9e14d88b91652) (w 0x8ba356c4110155 0x10045c946af8c1e 0x1a9e2ab829b0d4e 0x1c82359c40309ed)) (q (w 0x74c47046b58c62 0x18c439082b88d6f 0xaa40d8841f0bd6 0x3bc0de45eb8d6e) (w 0x12e425a87ff15ce 0x31c06d841f0bd6 0x107c5428438837b 0x17ac35388b906ea)))) (q (q (q (w 0x36c20f84bb0a46 0x1caa353c0d3018e 0x18c41d5872106b6 0x1aee06380db15ce) (w 0x1adc35d80ef1549 0x9c42da46bb8aae 0x1afe02b811e8d7b 0x97a36bc30704bd)) (q (w 0x7cc19c46af8d5e 0x1c662ff85b68673 0x1c8235dc4bf0d75 0x167c4794737851e) (w 0x127c25887730626 0x105c04481e48e93 0x1b323aac6f900f2 0x237447946cd8b22))) (q (q (w 0xf7a3c0c33d01fe 0xd9425884170112 0x17ec28243df8b0a 0x2b1c045860a8b0b) (w 0x5540ab8137060a 0xc1619e87490eca 0xc1411781f3158d 0x1c6c3b2818901fe)) (q (w 0x1ec406c873901a6 0x191440f8811037a 0x7ce2e4879b0f06 0x52c1d781f1158d) (w 0x195c09c8137011a 0x28443b2815502ae 0xd4c0c2875483e3 0xc4c0f88307045e))))))))) (q (q (q (q (q (q (q (q (w 0x62407f878109ce 0x34c38d829b0eca 0x6f43d880d90e72 0xa4a0dec81f1022) (w 0x6f432241f1856e 0x17243cd878303e6 0x1d1c20685fa837b 0x185c0cb84ab0a0a)) (q (w 0x1ce40de87f510a2 0x207c06980d90e36 0x19120dec5c90f36 0x1e6c0de87830d4e) (w 0x9c3e241f38b92 0x1ec407f81370ce2 0xa4e0cb830702aa 0xa4c2f584c10d75))) (q (q (w 0x1c6c06380db1022 0x191406c873901a6 0x12ac42881bd0f06 0x1ce406981f30fea) (w 0xa4e2e4879b01b2 0x3fc09380530411 0x1c6c0cb80d30e36 0xc1606c873901a6)) (q (w 0xc12189cab10f61 0x191414d81b10aae 0x1e0c14d82930626 0x7cc3fa8851037a) (w 0x6f62e4879b01a6 0x22720f9c4511285 0x156c4a0429385ba 0xc4e03d897a860b)))) (q (q (q (w 0x15b21ddc2e90775 0x153c4b5456d8336 0x17ee2a98b688bd7 0xa92072c07501c9) (w 0x15c436642a58ade 0x195e0ee88be8c17 0xbea353c54d1189 0xf9453242fb80f6)) (q (w 0x486090812287cb 0x7c2091c9cb1649 0x152410841f193a2 0x1b364c587668d77) (w 0x1d2609a896102c5 0x1d56273859f12e5 0x16723ccc5510405 0x4ec0b743e787ce))) (q (q (w 0x16163a385848b3b 0x161419a84d51491 0xcd63fa8617081a 0x10360be81830dfd) (w 0x1adc47087610e41 0x6f62ea81bc8b0b 0x113e273833f089d 0x21c356c0970d59)) (q (w 0x1c1406687248d6f 0x1d8620985068e8f 0x1d523d0c20d106d 0x12ec541475586fa) (w 0xace3b282b28f77 0x55404781390011 0xacc2f785f114fa 0x10c2a387650ba2))))) (q (q (q (q (w 0x1ce40c48811037a 0x1e6c069871b01b2 0x152432240098b92 0x204402180091016) (w 0xf72004c5c9037a 0x1c843028ab10bd2 0x18c419484bb0f76 0x2440f822901de)) (q (w 0x1fd440881bd111a 0x34c38d80db018e 0x83a021c5c90f36 0x1fd4069871b01c2) (w 0x2440f84bb0872 0x6f420f879b0086 0x262ea85c90fea 0x38440f81611055))) (q (q (w 0x13ac4288025066a 0x2406c8739032e 0x34c38d81bd111a 0x1c6c0cb831f0b92) (w 0x1e6c06c80d30e72 0x175400485c9037a 0x1dec2a5877c8013 0x154c3f74025930e)) (q (w 0x154c38a40438ef2 0x1994382408f8e0a 0x10e428988b882c3 0x181a0dec41f0976) (w 0x12ec45c88e90926 0x8a62ad877e841f 0x83a159c40f155d 0x107c0de83358652)))) (q (q (q (w 0x18fa0dec0010a8e 0xf7600480010ba2 0x1482249c9571171 0x16ec1ad842d0ea2) (w 0x2d0430182b70756 0x9b45588b270c0e 0x36c57389b51362 0xca446480f1102e)) (q (w 0x107c0de87f10f4e 0xcd43c8426d8a4e 0xcd43d445218f12 0x107c290826d0fda) (w 0x1c52136c0010a8e 0x194219ac7130a96 0x155434545218a8e 0x1a122f7c0d30f7e))) (q (q (w 0x17bc44845f18aaa 0x191a2f7c0090002 0xc5416a460581c2 0x119c4c4464583da) (w 0x6f4070864b125e 0xb432287c1113a 0x8842908255039e 0x151c0f682e3043e)) (q (w 0x43df807d0be2 0x73e2aa8758837b 0x148600485550001 0xc4c4bc81850de1) (w 0x10b44f68359135e 0xc4e241849f0962 0x8bc2c9893f0de1 0x12cc4bc8997030a)))))) (q (q (q (q (q (w 0x149c21684f3135e 0xc4c2f78189039e 0x31c06d80d90e66 0x241ee80010be2) (w 0x89c59e41cf883e 0x73c24284750d52 0x46c29086a114da 0x192c13687c101e2)) (q (w 0x17c429381fd083e 0x6f43e182a9018e 0x43df83dd0bde 0x17b41a4411b8012) (w 0xaa408d84eb079e 0x31c06d81bd0f86 0x149c1ee87bf01b2 0x17bc00480010be2))) (q (q (w 0x153c38a40098baa 0x89c1848b3c8237 0x262e88008837b 0x10da0e7c0e11549) (w 0x1a6c34f8af908e6 0x11cc0748438844f 0x89e200869f044e 0x193a136c4130a05)) (q (w 0x1944f543138012 0xd260fa8383021e 0x1c321e7c1a705b1 0x11ce00483dd8ba6) (w 0x2e7223ac2891415 0x1cdc1a844f3831a 0x24fa290cbcf069e 0xf3c002431d863a)))) (q (q (q (w 0x17b604b8172800b 0x14fa2f7c297179d 0x1804190858d11e2 0x12ec24985bd105a) (w 0x128c255872c8927 0x191e01b8b288c8b 0xc2e18583110ced 0xc461a785ef06a5)) (q (w 0x148418882250e41 0x1512290c631044b 0x10f443583710b1a 0x16345b882168bdf) (w 0x3ac0d780eb1072 0x193e21389b4835f 0x193a209c41315b1 0x20f456b8439065e))) (q (q (w 0x20b4107464f81d6 0xfc21e420f8976 0x47402b85208ca3 0xd4a332c0bf019e) (w 0x5fc14f8aef0dae 0x11dc28386eb070e 0x245a1c3c18d178a 0xbec375847782fe)) (q (w 0x2b642e8825f060e 0x1d3c1c384d7099a 0x2f1212fc009031a 0x5fc2f786eb0966) (w 0xadc0e883530232 0x156c3328209040e 0x1f5c0c687d30536 0x97c3ba80cb0e5a))))) (q (q (q (q (w 0x1e8c3e6872d0c8a 0x97e06580090ba6 0x124a113c2270449 0x148c113438783da) (w 0x13dc25d8183165e 0x89e0c184bb0eba 0x97a291c183069d 0x1482113c527044e)) (q (w 0x2fc06780e90232 0xc740d1859284bf 0x1bac18ec41b0347 0x474112863100aa) (w 0x191405f80cf00a6 0x1cb40c6874f0fa6 0x1ec18e411d8196 0x47408f817f0dd6))) (q (q (w 0x1cb40c6874f0c8a 0x243e9825f0196 0x2ad41e285b2823b 0xcac19285ff1656) (w 0x6ac0e8834d0bde 0x19941048207056e 0x4743ba829b0ab6 0x174c3e987d704be)) (q (w 0x89c2fb80090c42 0x89e09b86c8823b 0x47412fc00910e9 0xc7607486be823b) (w 0x97a290c0eb113d 0x193a08ec11d1566 0x97e0758ad70ca2 0x82208ec5c90239)))) (q (q (q (w 0xc9450440a5814a 0x5a192c353069e 0x1744357413d827a 0x1f3430b8645031a) (w 0x174c3a787db0e5a 0x17be065811d0012 0x80c02b82690d69 0xa12310c2b70412)) (q (w 0x7a41508095067e 0xa160c582310b42 0x10e421d84b90c8d 0x12e43a886bc8c8f) (w 0x13dc31886350e42 0xfdc561805506a6 0x193e0c1829f0816 0x25c1be841107f9))) (q (q (w 0x10f456c84b30b3e 0xa1401b82fb093e 0x193c3758b3b0316 0x243a787d3023e) (w 0x7b4024818303fa 0x32c39680bf019e 0x18841a940498012 0x33c0c1829b06a2)) (q (w 0x1dd417dc55b017e 0x243ed87d30092 0x3ac5ba86268093 0xff417d89b487fb) (w 0xaa455382cb04d2 0x1f5c02487a301d6 0x149c00485d30fa6 0x17bc05f80cf023a))))))) (q (q (q (q (q (q (w 0x2443b80498b92 0x26c40ff81e2823b 0x37c18781450572 0x189431486430cce) (w 0x51646483290552 0x37e312864301bd 0x8c20ffc42716f9 0x109c21c42318316)) (q (w 0x230217dc0df168e 0x11ca1fec32f03a6 0x30c318411d823a 0x17be04980aa88e7) (w 0x188600484670f99 0x9c0aa8671044d 0x1cb4183862101fe 0x243e6830f0c8a))) (q (q (w 0x89e50288c6804f 0x89c310c5d10f9d 0x3fc56487750536 0xa6c1a683210012) (w 0x3fc0138ac90eea 0x2408e85d30f1a 0x61e32c8186804f 0x1dd4070822d0f99)) (q (w 0x89e00487db154a 0x156c14d89d10289 0x205c55280ef044e 0x149c08b87db0652) (w 0x47401387a30012 0x242e987d70f1a 0x174c3e6811d0322 0x2712013c5c90012)))) (q (q (q (w 0x76416540ef855a 0x89e07581458552 0x22a223cc4d508f1 0xf241af44d583b2) (w 0x6c44e584d48c4f 0x123e24784f88c87 0x37a327c32116c5 0x25c0b8465183fe)) (q (w 0x24f42de842a8cb3 0x19960ec8b4c8857 0x1702338c2710661 0x1a161a9834f052e) (w 0x1252247c405091d 0x3bc39544958d02 0x232c27b40ef915e 0x10e401e8abe8d03))) (q (q (w 0x121c27a468b886e 0x121c4c046a1896a 0x2c9a243c4f709ea 0xf8418546af8b1e) (w 0x4aa35ec69f0d0a 0x22021aac42f06aa 0xc2c34246bf81da 0x1b5e24786bc8617)) (q (w 0x18d2378c30f069d 0x2ba395c0cf017e 0x1a6c33540af8822 0x1cde194820e8cd7) (w 0x28ea3acc10f05b5 0x170433986310d7e 0xa5c2f546bf8646 0x1bc60bc86f08ebb))))) (q (q (q (q (w 0x1eee05f80cf0c61 0x1f0607483750879 0x24da213c4271525 0x17aa3eac0e906ea) (w 0x199c14b867f0b02 0x10f23f6c1e1167e 0x3ac10b89370bfe 0x6f615581bc842f)) (q (w 0xa5c18680b30bd5 0x1ffe5cc86828167 0x1d620d7c329035d 0x7b45c4475983ea) (w 0x204e05a80de9013 0x208e0be81850dbd 0x20b63c383290ee1 0x10fa419c107033d))) (q (q (w 0x20f6268883588a2 0x8a42aa87630ff9 0x11be23787fc8453 0x21261bf85630a81) (w 0x1dfa426c5c91029 0x1ff411489410ec6 0x1f8c403884d1022 0x114403f42298f5a)) (q (w 0x201c4df83ff06fe 0x20ba03fc9ff06b2 0x102c37a837f00f6 0x1fc3f889bf07fe) (w 0x25043bf89ff06b2 0x1fe40382290fc6 0x8a442685551021 0x1cc095407f80fe)))) (q (q (q (w 0x19b418281e08453 0x14cc01f83770d3a 0x8ac1d3854f0a62 0x213440885730ae2) (w 0x154c298407f80fe 0x19b622c8a568457 0x1bd622c84e514a5 0x181a3b1c1851229)) (q (w 0xb4c22183210966 0x1ff62b0853a8f5b 0x9b20e9c1d31759 0xa6c55d426d89ae) (w 0x204608382da900f 0x21361018ba70571 0x33c0e9897f0595 0x28ca428c2a9017e))) (q (q (w 0x1e2c43b485d8c2e 0x174c39686eb053e 0x1343c7486d8012 0x564221872f0dda) (w 0x64c43685d50902 0x12642828177031a 0x56624c8318809b 0x1e3218cc5d30f95)) (q (w 0x5642e9870d16a2 0x566026846713c6 0x1e3a436c17b054d 0x1f9a3c7c78d0012) (w 0x2436443138626 0xdec21f48758ba6 0x2b6243ec4cf08a2 0x181a440ca0d0012)))))) (q (q (q (q (q (w 0x237a441c4bd0b2a 0x7408f4887893a 0x9062688240803b 0x14d217dc65105f5) (w 0x1d0c08f8035006e 0x19464e78350806f 0x47c15780351669 0x194416482cd003a)) (q (w 0x243d146519332 0x13340ac48898f4a 0x19e4362858282b3 0x223620289849117) (w 0x1f32449c17f1229 0x227e004889d8ba6 0x229627084db028d 0x15123c7c5d30f1d))) (q (q (w 0x17243b448a9834e 0xb8c45147658eca 0x130e42984c29147 0x1b52429c4d113d1) (w 0x22c619083291022 0x22c2459c3291071 0x69c008800b002a 0x21ce45088729163)) (q (w 0x2c36988b10da2 0x1b4a458c011002a 0x4400a800b10e6 0x2c00a887510e7) (w 0x20e436a48b78022 0xfe422080e1020e 0x22c445b876d0b52 0x21d4369845906fe)))) (q (q (q (w 0x5411c858d0ed2 0x20e63ad80110016 0x1da2454c37f1151 0x22a43a9887590ea) (w 0x2c00a875b1072 0x153c00047538022 0x2c00a88748eb7 0x174c3b448398022)) (q (w 0x4400a800b0d92 0x1d142ea876890eb 0x225c28c85989153 0x1d5c47389df0c0e) (w 0x12cc190876d09a6 0x1744363844110e6 0x41c22c87530ed2 0x2c36981a71022))) (q (q (w 0x8aa439c0150022 0xdc419e876d0b1e 0x228c36083bf10e6 0x1da42e886c70a1a) (w 0x1b4c0d388110ea6 0x8ae00880150016 0x2a2411588d30779 0x2c369810708b2)) (q (w 0xef2115c011002a 0x1b521dec4db09c2 0x4400580150c9e 0x13943d7817489b7) (w 0x8fc46486d11142 0x5400586d30a4e 0x1b5426d81d90022 0x54008800b0456))))) (q (q (q (q (w 0x2c36087530762 0x226a0bac0150022 0x36c07943b18952 0x110a26dc2a9018e) (w 0x2a041a0464f88b2 0x8e4454822b047e 0x543b288390da6 0x8fe38180110016)) (q (w 0x169c46489a50da1 0x54390863103be 0x1d7c11c80110016 0xb2a11cc3ad0a4e) (w 0x18ac0dd81df0e86 0xd063af86730cbe 0xd4c0bb88a10fe5 0x4400a800b0da6))) (q (q (w 0x23040ef84da8b4f 0x91c1a083230cbf 0x8e445a817503fa 0xaa451c80c701b6) (w 0x21d43698753047e 0x20e4454822b0daa 0x4400587030eca 0x8e40ba85a7002a)) (q (w 0xaa451c80c701b6 0x8ac36a823f10ea 0x1d4c41c86d31152 0x2c00a87030eca) (w 0xef432741758022 0x2c00a83290da2 0x1fcc17742398022 0x31c5c6423f8252)))) (q (q (q (w 0x1d4c32f86d48683 0x20e443a88a90456 0x2c00a87030eca 0x228411c43bd8022) (w 0x8ac36a8175077a 0x1d9441c86d31152 0x1c0c008800b002a 0x56250894e8023)) (q (w 0x1a720bac32d1401 0x28dc298422b8cfa 0x17543a242398a66 0x174c3a7801101a6) (w 0x125c28243bd8ed2 0x197e20d892a8b4f 0x225233ec1130e91 0x20d234ec4550202))) (q (q (w 0x1b0626983bd06ae 0xef41ab84590889 0x2d140c18ae91142 0xebc1d983b90d82) (w 0x2ba2360c431077a 0x139422446c788b2 0x1c2a3a1c8a10e07 0x113422247498baa)) (q (w 0x1b3a3a9c3bd06ae 0x34c364475f8baa 0x1d7c38586cf0ba6 0x10c41ab87428e17) (w 0x1c2c36c4743877a 0x23f45a246d98e86 0x112425984d30c0e 0xd4414b865101c2)))))))) (q (q (q (q (q (q (w 0xd5c1dc86b90652 0x1b041de83af0766 0x2c22385c6d90da2 0x1c2c36a83bd06ae) (w 0x1a7c11287488e87 0x13dc4d086cf0802 0x2d143a986c912f2 0x1d0c089844909a6)) (q (w 0xecc1ab83b90d72 0x1b4436083bd075e 0x1ae638586d50db2 0xee41d983af0d8e) (w 0x40422246c1877a 0xebc35c8ae906ae 0x1b041de83b90766 0x14ec13e85a88d73))) (q (q (w 0x1a5c11c453b8a82 0x2202363c6a30d83 0xecc35c86cf0ba6 0xee61de83b9075e) (w 0x1072364c5d30d9d 0x133c223441d80f6 0x111e26484468da3 0x1b4a026c6170099)) (q (w 0x18a2081c0f90206 0x2d416446d3817e 0x2d633786290646 0x676286819d13a9) (w 0x5c314c00d0771 0x17ba331c4150cc6 0xdf451745ef80ca 0xa6c3cc46d98ac2)))) (q (q (q (w 0x1d0e2e988208e17 0x1d261fa83f90881 0x1d4e256849d0019 0x16a23a1c7430fb5) (w 0x57c05842838506 0x5f427c40ad815a 0x944125835282bf 0x54c18181568497)) (q (w 0x1d7e26484428607 0x323b2c4a51785 0x1efa32ec65d06f6 0xfcc36c476d8ba2) (w 0x14ee3fe853b075a 0x11ec1f883d5028d 0x1e66083887e87e3 0x1cc20883971211))) (q (q (w 0x1d240ad8508872f 0x19fc50e823682b7 0x1b1a11bc6950d2e 0x19ca34bc97913b2) (w 0x66428546c18d82 0xdec1bf8a328333 0x1b1e30c84d1087e 0x15fc2f5824714d1)) (q (w 0xdfc3b387948e93 0x8dc11c47af86e2 0x11942b085e4846f 0x204609c81508fe7) (w 0x10ba41ac8a50885 0x11642f143918722 0x1b945bf81810e0e 0xffc20784110f22))))) (q (q (q (q (w 0xfc61f7878f07e2 0x1c9c24183ff02bd 0x1e441ea8147093e 0x13e20a3c3f10912) (w 0x8f430a415f830a 0x51e0a3879c847b 0x2f421f7c3ef1061 0x274c51d43f18b1e)) (q (w 0xb3c3b6879a8913 0x1c9e0808a8a8bc7 0x15023b6c1130f1d 0x16a41bf855d04fa) (w 0x2ea43c745a58b4a 0x20c445987889063 0x20c63c7844101c2 0x2eaa41ccb070f1d))) (q (q (w 0xca40ba83e10372 0x60c4bc88390f12 0x1e3438384b7097a 0x114422684590f22) (w 0x12cc3c787971062 0x17443c9878f0f5e 0x1e4c3d7878e8373 0x1e3c33687af8ba2)) (q (w 0x85610a82f28cdb 0x1e3c3d781130889 0x1a7c5cc83108f5f 0x13dc4c084010cf2) (w 0x1ebc22887910306 0x1e5c4fa878d0dee 0x16ec19589df0f26 0x44c30085e70b7a)))) (q (q (q (w 0x6e42e885e30c0e 0xc4633687070f1e 0xb4c59f81fd05e5 0x14c43a481d1007e) (w 0x19b418887950e7e 0xc8419585bb0226 0xafc303860113be 0x1e4c2f1878f0f2e)) (q (w 0x6e4167879b0ba2 0xb4c0b4878885a7 0xd6c02541698372 0x158c3c6851b0ede) (w 0x14fc4fa8123054a 0x74407085bb0bce 0x23a441d89df10de 0x165c2c687930f2e))) (q (q (w 0x5a43dc837f0b2a 0x178c3c483290f1e 0xdfc224404b8ba2 0x12cc3c781690f72) (w 0xa6c5d541b98096 0x11643b787910e0e 0x14fc21f856308a2 0x6e407082cd03a2)) (q (w 0x1e24194804b0966 0x5a43dc837f0b1a 0x11243b6804b8f1e 0x5a43dc837f0966) (w 0x8542a241b98f1e 0xd4419082d713ca 0x1e440c184f70b5e 0xdfc02581b90b1a)))))) (q (q (q (q (q (w 0x1e3c0b487b90e0e 0x114444a41b9859e 0x5a43dc837f0372 0x1ee402588330f1e) (w 0x12c089878f02d2 0xa1446b404b8f1e 0x88c0168399028e 0x285417883b90f1a)) (q (w 0x139408981110216 0x1b943b7856300f6 0x1d14143829f0536 0x1e3c1bf804b0f3e) (w 0x15fc341402d859e 0x60c2d98353019a 0x90430a87910b1a 0x1e5c1908323064e))) (q (q (w 0x12c3cf878f0f26 0x2a620a3c5e30ba2 0x1e4422886170836 0x2eac0dcc6e502d3) (w 0x1e243c68147014e 0x1e3c2728113142a 0xb4383804b0f3e 0x1e3a016c78f0202)) (q (w 0x2d43c441478202 0x17c08980b70c76 0x47c00e80371676 0x1434070878f0f2e) (w 0x1e6c01687950f26 0x51c38385e3059e 0xa7c14782970ba2 0x60c0b4401d8536)))) (q (q (q (w 0x1e3c14f86e5003a 0x51c383804b0f3e 0x60c0bf81b8803b 0x324341405f8f1e) (w 0xdc17a8b990cee 0x17c1a88353033a 0x14340a38707003a 0x178c3cb802d0f2a)) (q (w 0xb3c3cd85d10f26 0x16ca00ec04b0f3e 0xb63cf857f134e 0x1e5c341814111ad) (w 0x741bf8702816b 0x2de3c7804b0f3e 0x121c3c684b3138d 0x67433c8683016a))) (q (q (w 0x1e4401680b70f2a 0xd4c19082f50482 0x1e3c3c9879706a2 0x12c3cf8117003a) (w 0x872016c5e30ba2 0x213c0e885ad034a 0xdfc3ca850d0a6a 0x20d4224838b06e2)) (q (w 0x17443c985e3114a 0x743c7804b0f3e 0xa6c3b7807b050e 0x277205ac29f0dca) (w 0x108c34b835d0b5a 0xbe417b85c70842 0xdc46b81410d06 0x10c43cb850d13b2))))) (w 0x174c3c687930f1e 0x1e6c2f185d1022e 0xb41478297059e 0x16f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,1013428675763691673),(2,101167352086678),(4,16979255381),(6,119860593524869),(7,67103426665348848495566983),(8,1335320),(9,119860593524871),(10,9445746394417000456352),(11,119860593524883),(12,981897982155915292),(14,139100301746228),(18,1035953269896061033),(19,9372085527155850346583),(21,1044953874766020741),(22,9334863177820483616793),(27,299612925378856203508879925255),(32,9298131891834934468740),(33,8486511172590022500448),(34,127558852092039),(36,9335092931772841107481),(37,139100301549620),(38,9408979012007554146520),(39,7342632904284024488068),(46,885524789128048197636),(47,9408978987257132490777),(48,15033172020),(63,7181353014),(64,10847144917140509089798),(71,8486258962214796730392),(72,983092),(77,57180980633648),(80,1148554809278136489),(82,3837161484502868164616),(83,4160954385),(86,8228184702363708260488),(87,932341890627543176),(89,4686017986905543950381),(90,1139522867990790193),(91,5131895319271434219891729436508185),(93,14429692051),(94,262471399174571914228700069892),(98,819740904289640502),(110,32040223973970916959363076),(111,3099179118368118587396),(114,138553834414213),(119,257522056647699677509469937670),(120,391858251249393671),(121,212944427136656475319624056836),(122,8412530502476195242009),(129,7896030706402270937174),(141,1035911485299957784),(142,1139537711398584407),(144,70124929494575440114409554),(145,257522057164271571864060805156),(152,76170886956403917052772485),(154,105015642783906),(158,8191345273908451582099),(161,1035923583082487951),(162,463901001746030614),(164,138553096519884),(165,102266259734690),(166,828755250706063510),(172,1153060607929049172),(173,5192888661883874720889247201091775),(174,1004423673720004748),(175,53332488618001),(176,8412471985919958523928),(177,549700692219197857197966205078),(181,53332622827552),(186,69826370822199),(195,15089869016002461892624),(204,77379554481080115716661393),(206,468430992873742368),(207,127008022667414),(208,14315123785353289572356),(209,5131994386211536533708352204710024),(214,69826236973103),(215,8560329651539981819929),(217,140200551743650),(218,138553566380241),(221,10773348923201055662084),(222,3689614556259667820550),(227,3557007377),(230,140204712927415),(231,83021651173429),(233,262460819782225059435908317188),(240,10846928735012546469894),(241,10847144907794660253702),(242,7674633752568625463432),(245,968375087236718727),(248,262474724200114626538873626642),(249,127008694296791),(251,8560329690579020873862),(252,1035923583082487942),(253,140200014946457),(255,51682885427219),(258,819738700769837109),(261,8302007711856162185352),(262,554003234286264358),(263,70126220505421030774784055),(264,761166618121920597),(267,38387232159450402956697625),(269,9408839390521353044118),(274,1819524075560017952),(275,3800421122591875735577),(276,972878684850667653),(277,179775855599622),(278,1013402835629580438),(279,1139514621251829917),(280,9335043388883439165585),(283,21103725760616665366375855196484517964),(284,98531513050719486512644174),(286,9408875427564709216410),(287,614083549412727512119473545366),(288,1148557008301646014),(289,851279847053607069),(293,7315234848),(294,1035947774888738918),(297,6510329873),(300,1121523313090568342),(302,702640708921819161),(303,314467601055266492132563820548),(304,71333560125763489279221905),(306,727940178971597763232290635782),(309,30239925592079),(310,8302025743848468381841),(311,120960776315085),(314,1035925232349929606),(316,824258249356419222),(317,77077507516117049029140630),(319,9408654724793481052317),(321,139654017433743),(325,3837314625581896466439),(329,1040432131384615062),(330,9297848146915528572982),(334,684626311486185496),(339,238713322386726929),(344,247606748421128088847904817158),(345,1013430876934627488),(352,138548733993092),(353,8117490733721517818013),(354,77380439947316950446899353),(359,2039860),(381,28412966872730374540148740),(384,122060287959187),(385,76170444013856571874582668),(386,8121049129),(389,14905446623357476012061),(393,139104865665144),(394,1148522920622260386),(395,9445881505701738938530),(396,139102582915156),(398,391835709717291015),(399,1013411082570825881),(402,14905541226988136898592),(408,38085074311363111413989420),(409,572024779621326918),(410,8486529178192438960152),(411,12819111996),(412,127005875363990),(416,218258762801158),(419,4021858639061556273222),(420,127005875118215),(421,1144000075715485749),(426,4462664967282427898093082892107908),(427,896305396087570564),(439,1026937276964839556),(448,968373437029621910),(451,70126220757662195010773079),(455,53330475032593),(456,990910679573209225),(457,572013781216305193),(459,65289632094028340084744325),(468,1135000025098764425),(469,1837526928123871308),(471,923326993851793540),(472,8302034751047588905117),(473,932334193106534532),(474,68010157747887788702957702),(475,6789217066326187851933),(476,9798992004),(477,1013409433303359641),(478,163),(483,9445881507343019425814),(485,32039855016569795229458438),(487,101167352012950),(488,279256165937225769),(489,1044953874564694152),(492,1153060606586691772),(494,139098422149144),(495,1139536613564719249),(496,3691372576),(498,69824827498575),(499,311994441502579288907440308268),(501,1013431426018943123),(503,1148536666665394383),(504,572014334193483838),(507,53332488167441),(509,32040113293508673926275078),(510,571987392802971689),(515,436899746557460497),(518,85772108308513),(521,68010121088617062100770900),(526,8265082710607388811401),(531,51682885181459),(533,55617339782618253926056023),(547,1013430327178879111),(549,1013431976379195575),(551,17114456239),(566,9335128966624020021405),(567,68912756696696125531791401),(569,1823986988089393156),(570,69822142816288),(571,4026736657),(572,1148557008704381135),(574,995397782700515474),(575,9445746396066468855963),(580,3837386691972967055367),(583,53331481591837),(584,2150190451166623586725043672072196),(585,70126220757660545743331415),(586,32039965719555534293139484),(609,32040076422541273759072332),(610,468430991464464431),(611,38085074455495893823635532),(618,32040371606481295364235305),(621,25995041347460474903658502),(628,572014334193680422),(630,138550747259012),(631,144128933447737351),(632,1153058409173942425),(633,8302034753247149006993),(647,222108194734179),(649,382845004613591063),(650,6494042131851214160008),(652,55528894382125),(655,1008889885857849397),(656,572010484828921881),(657,53330475188249),(661,138548666343477),(662,59380608016401),(669,628948804149573897388857917638),(673,1071984270166909094),(694,1013431976714248337),(699,9408663718793830637609),(700,123616465476733266517180420),(705,1639370194458083372),(706,262473815956196391777156087812),(708,6510313489),(709,127008022667411),(713,76472675441738631538278557),(716,38387490413869084560539692),(718,8191340761509778399382),(721,123314344747331700847657028),(722,1144045712361316558),(723,77379554490088964776173728),(724,139654017433774),(725,2150175606465544513518488034263044),(736,1819512527802261548),(750,17614360175956980680733000241349074948),(753,139100301369396),(757,572023680378134576),(758,8191286718314249896081),(759,936836693155217543),(760,126459139006569),(761,9408974521052444680382),(764,69827176153135),(765,4464575966839121977352),(770,1013411082570768407),(773,4095641104608263618604),(774,139098422280216),(775,140754603008175),(784,139102448812116),(786,213856219611140),(787,1459226208289464324),(788,981897982155833478),(789,218254266122244),(790,990912325283455116),(791,1751958533056086060),(792,222652312633348),(793,140204444147865),(794,224851335888900),(795,3984965149814021595204),(796,495453140125351953),(798,468430991934283783),(799,125355600846953),(800,3318029),(801,3837386693622234521641),(802,1139534415614607388),(803,252569087675446006927650267140),(804,9150413823506755076216),(805,1026943868463816800),(806,855785096552431751),(807,122060220342422),(808,32038821863774984022990870),(810,7231862353554427674757),(811,468430989786751023),(812,8191286718314249928849),(814,981902929958592674),(815,1013430876867133585),(816,3579082728200118837280),(817,123709689569486),(818,4058752127205888040982),(820,3252519),(821,2679079),(823,1769972931565568044),(824,38085258972461381534007340),(825,1783483730447679532),(826,1008906931979452512),(827,1819512527466643500),(828,1842030525603495980),(829,1071984270166843558),(830,549710363957796167558135783569),(831,1769972933713313868),(832,4685909895568966672416),(833,32038784983802034472189980),(834,1819512527600934944),(835,118761685704839),(836,1947346557761475209648865485570052),(837,262474119405294048980687765580),(838,3252549),(839,3318085),(840,486445391383175204),(841,3732416505116073471292965654962212),(844,1008892084880678937),(845,3318087),(846,123709488152729),(847,1824016129241759820),(848,436899197472735261),(849,1783483732595425356),(850,972878135564640392),(851,3800484171886811750438),(852,1837537925454839866),(853,2150190451166623618253540068524057),(854,932333093527847048),(855,69825901322327),(856,117662039179350),(857,436900846203306001),(858,32038784961280735921094660),(859,7637731257222756966536),(860,118207298977924),(861,6235476935105957257301),(862,32039854985043496917008413),(863,17614360247759920884711261738685841412),(864,18279035134983241956655650267629731884),(865,1643868844672458756),(867,1148554809278398679),(868,117107787350148),(869,468430992873914404),(870,172881056756119169842808993604425834897447),(871,138548264091780),(872,1013428677844263047),(873,1769943792292511748),(874,819735405523927094),(875,32040113293504823890804765),(876,616563963442890313427863593164),(877,1008886589873487968),(880,657604719426961424),(884,3984965149812410720297),(888,34088417468441),(890,140202162446489),(896,6125021676485269176348),(901,56627600605220),(908,4685941421315644186672),(912,1819512527668027438),(915,118761685459089),(917,224853684854790),(923,8560329651540653170743),(929,17046683732),(931,756690509506453544),(932,572023680042573869),(933,138548934582325),(934,1121523315238346888),(936,1837528577726980174),(937,995412629462950021),(938,140203236384913),(940,127006345191559),(941,66527366406229),(942,572023680378134573),(943,1013430327178879126),(944,77379554490089513927573649),(945,53330340814865),(946,8302034749398522790045),(947,69825901404230),(949,544994935452770340),(953,1117012568181407864),(960,9408875427564239454361),(965,29140279623709),(967,139102583685172),(972,968375087236587583),(976,4685968447862754230310),(982,534855083523314634201018392686),(987,2109620692289712716710386317246500),(989,222654661599238),(990,574469466974913635768731762820),(991,1026919679208005684),(992,463922444504342535),(993,1026920778719633462),(994,1116972980930379896),(995,138553766912105),(996,1026937271394050132),(1002,4058752127208035393543),(1010,31435797989182994966487072),(1014,1416262034386644558895929086568745019428364294),(1017,1153058409308496056),(1022,136905171460294),(1023,2150192940044241205894887984447516),(1027,53329871052829),(1028,1040435979809628329),(1032,846779545021554828),(1033,3099179118368454131716),(1035,47832917008403),(1037,9408875427564709216406),(1041,85771571437601),(1042,1035927977974374454),(1043,828761848849604741),(1044,846777897163497605),(1045,51682885672982),(1046,1144014372185038888),(1047,8523332619641111781512),(1049,127008022913177),(1051,69827176489022),(1053,69825297047574),(1054,140202833797318),(1055,34088551882774),(1056,140202229817497),(1057,846764701413171340),(1058,954847243776589908),(1059,123709488226454),(1060,127008022798502),(1061,1482872),(1062,17614380569782699025353158917022318596),(1063,495453140528439366),(1064,982956429866881765612858974233),(1065,1148557009174143191),(1066,51682885673030),(1067,119307280056404),(1068,544996034964226096),(1069,119307280056406),(1070,9408979014756534567118),(1071,140200082071702),(1072,1044962120432017577),(1073,4021840617514677665836),(1074,127558852731046),(1075,127008090284182),(1076,136904298913942),(1077,572017632124526614),(1078,29139809837073),(1080,123709555400851),(1083,16979230772),(1084,572023680042401840),(1085,32039854985043497118449708),(1086,15101255887),(1088,9335034403677772824780),(1089,69825498570814),(1090,9408875427564239454358),(1091,140202431127709),(1092,1139528367697477686),(1093,32947139744644019507281964),(1094,495453140394188877),(1095,119307280253014),(1096,1026904286045216792),(1097,32988100501521),(1099,69825498669118),(1100,9445881507353825247385),(1102,139103254085716),(1103,139103254085719),(1107,118761551667357),(1109,4026867744),(1110,4685941425713019543593),(1111,454896551270432809),(1113,69826370789398),(1114,32989040255012),(1117,69822679744544),(1118,139102919516317),(1120,34088551882790),(1121,3837386693623106936873),(1122,3837377660034230853670),(1124,69822679785510),(1126,1134991228535906436),(1128,4685909891719534927897),(1129,120411020517526),(1130,53332622442513),(1131,98966516727893),(1132,572010484829167686),(1136,55528894308390),(1137,8117414157133615865989),(1138,1121500773102297238),(1140,572008833883758630),(1141,70126220825214540153864254),(1142,138553766780969),(1143,436900846605959197),(1145,140203706269879),(1146,7969700589106730508424),(1147,140203706245310),(1149,30240126844950),(1151,123705327009937),(1152,47833453846550),(1153,990895282853224595),(1154,10537320595),(1155,828762947488784520),(1157,1121527164670107745),(1159,138548129177641),(1164,140200082071705),(1165,140204444410009),(1166,53332488224785),(1168,122408203811973330150506500),(1169,1153058409375260825),(1170,454896551404675113),(1171,468429889603969032),(1173,1013430876867526816),(1174,139654687866964),(1175,47834460635158),(1177,486445941139071012),(1178,495453140528291910),(1181,53330340872217),(1182,69827176489054),(1183,8117414164280642871441),(1186,972895730301067411),(1187,140754602959038),(1188,495453140528439334),(1193,77379554463061318959366301),(1194,972878685320454277),(1197,1035944471051493460),(1198,828762946817564807),(1199,1040432681274491015),(1201,131403989049519),(1202,8560329700476370092167),(1203,55617339886213689806479454),(1204,69825297080375),(1205,572016533284118576),(1206,140202632265839),(1211,9445746397716005126301),(1212,53332018831392),(1215,1787959290313760772),(1216,1837526928593731665),(1217,123315119569141137683497041),(1221,17614360255194815450199064448174727207),(1222,1116968032187777040),(1223,262474118076966323544475885574),(1224,15053020599040051159118),(1225,972895730905170070),(1226,69827176046639),(1227,140203236507823),(1228,34088551653395),(1229,136354743525417),(1230,53332421550148),(1231,572010485097168925),(1232,572010485097603104),(1236,140202229817551),(1237,1117015317564457080),(1240,69822679752751),(1242,30829305680793252013326340),(1249,127008492945623),(1252,140754602934455),(1256,57177826205701),(1260,3837386691975785865248),(1261,138553432137854),(1263,8523595835),(1265,1482836),(1266,130857454854359),(1267,468430992873545735),(1269,7305658333200229924999),(1271,1135008823070081048),(1272,9408974521052444737726),(1273,3837377657284981891077),(1274,127008023158934),(1275,118210252169382),(1276,972895727079120967),(1277,33539064520742),(1278,572024229395554366),(1280,69826370846779),(1281,8154384208672582598789),(1286,981902380337037398),(1287,104465954168995),(1290,127008492937429),(1291,549710667369743584149977751590),(1292,8560329700476840444040),(1293,14942434715138039472204),(1294,14610393321811267543116),(1295,1004420928631717972),(1297,140202162454711),(1299,1040453574210543766),(1300,14497276111),(1301,70126110225840184721735812),(1302,120411020517574),(1303,70126110225840185393381574),(1305,1153061707776245966),(1308,56628540227631),(1310,17614360175956980570034520299795529732),(1311,32988368936977),(1313,1148538315999994054),(1314,53332622876701),(1315,12282208403),(1317,1153045214162182304),(1319,15101255833),(1321,999917878961954969),(1323,972895730301067417),(1324,486445940870610961),(1325,69825901346878),(1328,8486358059002946240680),(1332,59380540940324),(1334,549493036112338997),(1335,572010484829167645),(1338,120960776315013),(1339,8302034753247350358161),(1342,140203303690447),(1343,140202162692249),(1344,17114521753),(1345,69825297104943),(1347,972865490711134341),(1349,118757524684945),(1350,828755250437603473),(1352,34087612186641),(1354,1076417492459208774),(1355,69827176546359),(1357,1121523315238158504),(1358,77379554490089514531528857),(1360,136904701575303),(1362,69822679785494),(1363,391847256133115929),(1364,53332622385169),(1366,15101255815),(1368,69823015346224),(1369,572004985123282969),(1370,60480119504937),(1373,53329871110173),(1374,53330475188253),(1377,6510067729),(1378,4161241129),(1379,140200014823574),(1384,123707407655065),(1388,981901280825409620),(1394,1153058408301519017),(1395,224855832567814),(1396,981897982155882520),(1398,828750302635278481),(1400,1837537925454880826),(1405,47832447107091),(1406,1040435979876753577),(1411,122060220711095),(1416,123709958054038),(1417,1013431976379072662),(1419,7969961814928219381907),(1420,423386197419933721),(1421,828755250907390102),(1427,69826371084375),(1429,314468810017979606455237853228),(1431,53332622811168),(1432,1135008822264774680),(1433,130857387729111),(1437,1475820599486753849348),(1438,247606143699950350403966746630),(1439,262460819745340580137078677510),(1441,436899197473169440),(1442,1008926177124515936),(1444,9335047910074916995096),(1447,999917878961954963),(1449,116558701961241),(1454,120960574496901),(1457,463904850171043881),(1462,4685972946511357853718),(1466,391843405828792327),(1469,549493036447842323),(1480,8523726907),(1487,1842030525804879918),(1488,101167352037529),(1489,3800484172986658979881),(1490,8560257638483614703761),(1493,53330475089945),(1496,9408974521053384278206),(1499,1842020078028251140),(1502,855784546662424726),(1503,60480119504941),(1507,262474118076930293647676858374),(1511,1819524075560099884),(1513,34088887230481),(1516,69825901084731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2697845 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11241ec860913c9 0x3261bf8563105e 0x1e440a3c4d110b9 0x105c0648795016e) (w 0x1e3c05a83ad077e 0x1ec025879f003a 0xa7c372829b0ede 0x1e52016c307005a)) (q (w 0xdc41bf858d109e 0xc8427284490c2a 0x1e4c2f1802d069e 0x1e7c00e878f0ba2) (w 0x193c3c7402d8096 0x760168707003a 0x7402584e50f3d 0x2a04383401d8f1e))) (q (q (w 0x12c3cf801d00be 0x62c33e401d8f1e 0x12e1c28444805b 0x1e7202fc10d05b1) (w 0x444025401d803a 0x2d619485228097 0xd4205bc49d0c59 0x194405a80c98492)) (q (w 0x16a20b4c1830652 0x102404141a58502 0x1c72041c0a3013e 0x1b4a04fc78505da) (w 0x12ec34040a3819e 0x85620b85ee8373 0x14f200fc01f06bd 0x44c4fa41a5834a)))) (q (q (q (w 0x45608a895e843b 0xa0638680090e1d 0xa163eb80090fcd 0x8a2152c5d71001) (w 0x19ac040422988c6 0x2a5430a408186f2 0xbc62e4831285a7 0x112a081c1070205)) (q (w 0x132c02642f589a6 0xbde0c9865e809b 0x86a188c45710cd 0x15bc445421b89ce) (w 0x20601f80808627 0x190a1bcc3ad0db1 0x153426a438b8a9a 0x8fe22c823e87b3))) (q (q (w 0x1b5a01bc54b006d 0x119c1ce440982fa 0x156c3c2439d80fa 0x108e2a7880c8843) (w 0x111638e80d30f39 0x112e00484210001 0x4f609e80fd0771 0x31c06d80f10d11)) (q (w 0x4f6072813c890f 0x4f43df84870f85 0xf4c2418471081e 0xdc4259842d073a) (w 0x484497882b06b2 0xc7c11682e301c2 0x42a3841f09d6 0xeec03e84670012))))) (q (q (q (q (w 0xd64090413d8896 0x242ec879c8243 0xc7e06c873a845b 0x1f1c09e8009045a) (w 0x4f60c880090002 0x400485d90f8d 0x4f609e8009088a 0x8b624d84cd12ed)) (q (w 0xc521ccc36b0731 0x15643c24315877a 0x4dc314439d9006 0x295c36a43bb8276) (w 0x243e7435786ae 0x1942241c7df0897 0xc6c0ab4487852e 0x1574432431b8956))) (q (q (w 0x85604482148997 0x1f4226ac49b1539 0x1f84004851b8ba6 0x1516207824c8a6b) (w 0x140a2a6c4d30a69 0x12ac0c688bd0a8a 0x132412645458a6a 0x93629a8545099e)) (q (w 0x9342a6818d0761 0x9342288534849b 0x22240e687da849b 0x1672267c4310ba6) (w 0x153626f85458312 0x1fa410884630fb1 0x49c40a84590423 0x205411f82108ab3)))) (q (q (q (w 0xbc1b582118f8e 0x1da40a5808b0382 0xb8c17481270272 0xea409282ed103a) (w 0x8420e0c16f026e 0xc0c1eb802f0392 0x8cc04c8149011a 0xba42a281730382)) (q (w 0xbb440e812705c6 0x5bc09b83a9024a 0x4dc1d485588133 0x150421141c182de) (w 0x3c02381c10a8e 0xbb440e80990d9e 0x4e42a28173024a 0x3e0b781370752))) (q (q (w 0x208430c80e1078d 0x11e15480e1154a 0x6d420d847f0769 0x70626685a68133) (w 0x110a1d4c3931019 0xed622984d3039e 0x114c1da86c71041 0xf1e2548148876b)) (q (w 0xc7a229c3ef0a11 0x44c3d9447f832e 0x1aea1dac2cf076a 0x172c4018545902a) (w 0xed43f485cd0fb2 0x18640d243b58f0a 0x2b9417281ed15fa 0x11c16741a588ca)))))) (q (q (q (q (q (w 0x21841be81a4808f 0x20342b480470f66 0x21a4023c785076a 0x200c2a28784834b) (w 0x1fa42e687d90b96 0x2a9441041a5834a 0x9643d982cf0142 0x142c11683c68143)) (q (w 0x1cec0c68a4b0132 0x2842f080d91542 0x11c0d2880d08ca 0x17343ec82cf0f0a) (w 0x3ac43487e8808f 0x1e1404f82e50f66 0x21a204cc04701c2 0x1aec40640a181c2))) (q (q (w 0x1c7407587b304b2 0x26405087e90c0a 0x200c3ec804701c2 0x1e1440a85cb0b9a) (w 0x26617a87b2808f 0x2860bf829f1175 0xc7a0d2c5cd0fb1 0x6d40a4850b0952)) (q (w 0x966175879d08d2 0x96426684d5063d 0x11a452582eb0f3a 0x128428542598322) (w 0x1f640e081b50292 0x6442348a4b04b2 0x20345d182ce836b 0x13c43f9890f1006)))) (q (q (q (w 0x6d602381b50836 0x6d43d982e70005 0x3643ce400388d2 0x12a439d84a10fb2) (w 0xb1426684d70292 0x11a40c880030a16 0x552001c5df1096 0x1d2c20784150776)) (q (w 0x3f43d98ab1060e 0xa6c30c882101fe 0xc27f84fd008e 0x11a42f0812882ab) (w 0x5560aa800309fe 0xb3a0dac1010fd1 0x2a943d9415582aa 0x186441082cf01fe))) (q (q (w 0x240a12cc00301c2 0x49c03486cf07d6 0x22bc183874b150e 0x11c234880306f2) (w 0xaa412c81550852 0x11c1d485cb08fe 0xe00186191042 0x23820aac2e705b1)) (q (w 0x200c023815503a2 0x96400187b30b96 0x74a001c1a5059e 0xa6c2ab89f3124e) (w 0xe541eb8a2e808f 0x9662a8896a82ab 0x29d2162c5df1095 0x11140d242e5894a))))) (q (q (q (q (w 0x1972001c003058a 0x126c24041a58762 0x60437d42c58276 0xc7e297886a8303) (w 0x289a1bcc2fd15e1 0x1394080837d88b2 0xed622c87268753 0x52c0a481cb1405)) (q (w 0x55c36781390276 0x1da4121884302a2 0x5940b3800e8273 0x864292821082cb) (w 0xf541ed83d70162 0xafc2ef82ef024e 0x8460c78153024a 0x2cf426d854b0001))) (q (q (w 0x98c123803b136a 0xc841a6883f1182 0x11ec3ec800f018e 0x6a41088149016e) (w 0x54c18388b50042 0xaa40fe816502a2 0x49409c879d05de 0x25c04a818f022e)) (q (w 0x1e415f85df0126 0xc09e881c816f 0xf8c24280bc8273 0x13dc41584f5007a) (w 0x107c40a8437165e 0x2f606881390fee 0x2edc2bc8647023d 0x19841d54165883e)))) (q (q (q (w 0x12e425a81651322 0x205406880c1017a 0x60c09c87f7083e 0xe1a05ec1390fee) (w 0x1fdc40e80010a8e 0x144c41540c18272 0xe742ec879d11b2 0x208425d80010182)) (q (w 0xafc09c87f7103a 0x3840a6873a8183 0x12ec4158a6f029b 0x1e1417181390fee) (w 0x1c7440e80010aa6 0x2084060880d017a 0x203429488548183 0x1ecc194873711d2))) (q (q (w 0x12ec00085470182 0x4e43fb881d1042 0xc0c1ea80aa8183 0x1bec0448077016e) (w 0xd4c27381850292 0x914123854d001e 0x7f415881bb0642 0x196c0c4879d0552)) (q (w 0x3e3ce82b70c4a 0x230440681d10a81 0xc3439085c11472 0x18c42aa800f116a) (w 0x7fc1b880e101b6 0x151c40a84371056 0x107c07880c10002 0x1fdc40e80d90e76))))))) (q (q (q (q (q (q (w 0xba43ce82a90272 0x2de05e8b310e3a 0xd6c5368a390a1d 0xeac3548673085a) (w 0xc3431586311322 0x31c06d8ae70612 0x5261548815116a 0x26442168121001d)) (q (w 0x42a388150c6a 0x12d40a480d90e76 0x1e7407880b70972 0x2f4598871d05d2) (w 0x1fdc40e80c10bee 0x202007c41f0272 0x2bec40b892f0a52 0x168a040c00101da))) (q (q (w 0x20400786350a2e 0x12e425a814901b6 0xba43ce80f1016e 0x1fdc20f88151662) (w 0x1c7440e80010272 0x7f406085f7017a 0x20743e38000801f 0x20ac522814c8103)) (q (w 0x1fdc00780bd0e3a 0x35c06e40b78272 0x1cec246842d02be 0x2c6c54681890df6) (w 0x2f438e841f102a 0x20428884b5001e 0x4e43fb80b70972 0x3c07282c0801f)))) (q (q (q (w 0x108405e871d0102 0x172c007c81d0002 0x2de3c288ed0103 0x1a2c09c81b90fed) (w 0x60c27a8b430916 0x1fdc25d841f102a 0x20542c240c18272 0xaa445780db018e)) (q (w 0x1e743c280811006 0x37651c86be81af 0x3c2ef884b01ad 0x39609d823c81af) (w 0x2132076c0731199 0x1a442bf80c703e2 0xa6c461835d0362 0x200c2b0880d01e3))) (q (q (w 0x1e1405b800f102a 0x3c167800f0aca 0x20407888028243 0x1e743c280b7102a) (w 0x1c72040c00f0b9e 0x3c49180810182 0x187c09080d70f66 0x1c72040c1390bee)) (q (w 0x20441080bd0c66 0x20600780d70f66 0x1f42358189025d 0x27c38e80d90e76) (w 0x34c007808103fa 0x1fa2007c00f059e 0x176c3ec800f1502 0x1f6400781b48103))))) (q (q (q (q (w 0x4041c0409f8bb6 0x176c3ec800f0fd2 0x2f6456880c816f 0x23a40ec88671019) (w 0xdc41bf80bc8183 0x27c06084b30882 0x108400787e908b2 0x176c3ec80b70f0a)) (q (w 0x4a204fc8210652 0x27bc05bc10708b2 0x1fa408b809f0f66 0x2042ed87d9001e) (w 0x2c5c076812c8103 0x20440e845b05d6 0x176c3ec800f0fd2 0x1f6400787e90202))) (q (q (w 0x63c37d40818bb6 0x1bec246891c813f 0x6240c787f70e76 0x1f6404081770322) (w 0x220c20440818bb6 0x1ad205ec329112e 0xa6c4da40c1819e 0xe1422440d781ce)) (q (w 0x12cc06b801b0d9e 0x1a0c05d89fb12d2 0x92419489990e76 0x2f4070880d102a) (w 0x1fa40b480e70182 0xca44cc80b5102a 0x14840c188bb1362 0x19fc4bc887681af)))) (q (q (q (w 0x27ec4fe81e30cce 0x225c06b868305f2 0x5a407380c10492 0xca44cc88bb1362) (w 0x30605e8183016a 0x270a06bcb910d81 0xb22076c4d108a2 0xdb421740f19202)) (q (w 0x4e64b18a608243 0x23d209dc18d12a5 0xca455e414980f2 0x112429c8614829b) (w 0x52622c814882bf 0x18ba0b2cb3f1291 0x10cc2e341a9864e 0x13640c68764836b))) (q (q (w 0x69622881a48377 0x7c60758b6d1631 0x1f7a108c3e90a61 0x63c37642198aaa) (w 0xac60718a3c847b 0xb0622386d10025 0xbf42fe867906f1 0xbae2e9844a85d3)) (q (w 0xee217cc3331279 0x3c3ec40f781ee 0xadc10043038fd2 0xb1626682c48403) (w 0xee453a8a290ea5 0x77432b82728667 0xd6e197826b0b36 0x166c0ee89b104e5)))))) (q (q (q (q (q (w 0x12420eec32f04d6 0xaa441f82cb04d2 0x9be250826e84d7 0x2dea139c06f0ca9) (w 0x34c3ec42cb855a 0x1c3a1aec71d065f 0x1f6a1b6c70d027a 0x1cb21c0c7eb027a)) (q (w 0x9ba1c3c72f027a 0x4f43e8426f88ba 0x20438e439d8fc2 0xf6e5978494878f) (w 0x1f7a1f1c89f0fb9 0xf2400f42eb85d6 0xc9200fc76b0d96 0xc0a192c4750e42))) (q (q (w 0x2fc59e43c988ae 0x108626f859c883f 0xee2216c0030fed 0x892219c8e31206) (w 0x17243d944459436 0x112e2e987b2888f 0x116e39680090e5d 0xee2234c5c90005)) (q (w 0x1734181446b948e 0x115c1bf853a88f7 0x44c188447f8ac2 0x3d400e4311888e) (w 0xaac18488ae81eb 0x12462e48302888f 0xc4618884958b9a 0x1fda25ac5c90f09)))) (q (q (q (w 0x32234c4690b92 0x55a26ac4a90936 0x12c456c44f18486 0x2400744ff893e) (w 0x662285c7eb001f 0x10a423f41998956 0x11fe49685cb0a16 0x48600687530241)) (q (w 0x136a07bc0fd01ed 0x2a9446480fd8076 0x3f416344db8652 0x112207ec2a90592) (w 0xf9a163caa501c2 0x2202285c329064e 0x3400980170d72 0x264a251c4a70946))) (q (q (w 0x1144b2450f8202 0x25419f81708a27 0x4e0098628867f 0x1161c180450735) (w 0x4a28bc57f1265 0xfae25483eb0936 0x130a009c0170025 0x175400e449b8bce)) (q (w 0xf2623083c88953 0x118624f84b10025 0x1e003836f0089 0x1ff451783f30839) (w 0x172c2e6800703ee 0x1e2b08311057e 0x28ac0068a2d0921 0x1ff451783f3000e))))) (q (q (q (q (w 0x1e2b085cb0b9a 0x1734003837f0921 0xca4304847e800f 0x38410982cd0bca) (w 0xdfc21f874d03a2 0x242c248884910ce 0x1c2b083110b9a 0x11ea003c5c9085a)) (q (w 0xc4415f80071536 0xe2e480030b92 0xe00185c90791 0x1e37483c10b71) (w 0x51c42983ef02b5 0xf0c305404589a2 0x9720adc5b30b72 0x5dc53b81f782f2))) (q (q (w 0x9762e4880c8427 0xc462bf81b714d1 0x6a21b7c1d90e15 0x12bc53a41a98646) (w 0xf0e27385ec8783 0x1e0a1e4c37b0a1d 0x721f7c77d0006 0x176c00e441d8bb2)) (q (w 0x11ee472801c887f 0x1f4a23fc71906a1 0x7c2248c8150ba6 0x3ac10b88b30a5e) (w 0x1f442a780090fa2 0x16402341f18012 0xfc34487cf0eea 0x15742b184bf055e)))) (q (q (q (w 0x3c416482cd102e 0xca40b481af1076 0x240f880eb0fa6 0x740518666808f) (w 0x10ac19582dd03c2 0x1f042a784e914b6 0x175408e405983fa 0x222402c853501e3)) (q (w 0x10c42e98281008e 0x5963a4816480b3 0x68a0b4c00913c5 0x191420d807b0326) (w 0x29c37886eb08b6 0xf8c2e980090e9e 0x5920d1c4310976 0x17aa0b2c54f0b1e))) (q (q (w 0xd1423f81af878a 0x2cc20f8b2b0686 0x5943f685330b86 0x2e4400e81a30656) (w 0x1f5426084bf02d2 0x12442c7854f00b2 0x11c07887d103fa 0x2ce2e98009022e)) (q (w 0x2f3c2a787d50f75 0x160435140f18fa6 0xdd4267862b164e 0x10e421d835d07d2) (w 0x171415680cf0232 0x60c15c88b50f9a 0x1f4c08b824b049e 0xeaa08cc75d061a)))))))) (q (q (q (q (q (q (q (w 0x4642c083e5030e 0x256c3ae8859164e 0x1f4c01383530fa2 0xa5c18682b50bee) (w 0x50404e84eb0f96 0x2760a0864505ee 0xa6c55a81af1315 0xdb429980b30eea)) (q (w 0x20dc5c888570b76 0x1f444ad854f07e2 0x1f4c15a809d004e 0x2ce3ed87cb09d6) (w 0x2ca08cc4190825 0x1f444ad8b2701e2 0x119c1b687cb004e 0x1f6c3eb809d08a2))) (q (q (w 0x13ac28386170c36 0xad40a086450326 0x10aa059c41b10ee 0x11c3d1805905e6) (w 0xf7c38687d70be2 0x9c3e8885708ca 0x134c3ed80130f96 0x12cc26c84d7099a)) (q (w 0x13ac43b82b50166 0x256c0788a5a808f 0xad4386811d0fa2 0x2ce0ae88fe80b3) (w 0x7202cc09d00b1 0x12cc05980590636 0x191413680130112 0x134c3e581930282)))) (q (q (q (w 0x186c3eb84d90fb6 0x11c26681190332 0x64c322804714ee 0x4144fa40478282) (w 0x2760e5801c80b3 0x72059c1bf0039 0xb8400e40f1904e 0x50615e801c8233)) (q (w 0x720b2c8290039 0xb7400e4169838a 0x66616f801c830f 0xbba0d1c2b505e5) (w 0xaec00e41af856a 0x716121801c837f 0x720e5c1fb0039 0x9e400e41e193c6))) (q (q (w 0x7ee5de801c83e3 0x7210bc2b511ad 0x9fc00e42438526 0x9e61db801c84db) (w 0x9a024c2b50091 0x202400e4027856a 0x47615a811c84ff 0x7211fc2b5047d)) (q (w 0xf1c00e40818102 0x76278801c8527 0xab6286858f0471 0xabe24e84ad0025) (w 0x90430b84510089 0x11440768044856b 0x103c33140458482 0x71449f826c8577))))) (q (q (q (q (w 0xb2603780aa857b 0x26a216ec4511431 0x66416b42df889a 0xbbe178881c85c3) (w 0xb0421783690d91 0x1202160c45104de 0x5c26484430172 0x1144137887d0582)) (q (w 0x125c43e8012802f 0x197200bc0170942 0x1f3a05cc499094e 0x2643f442c18d96) (w 0x2cca04cc7d90fee 0x134422942f18b4a 0xc6e1c3873885e7 0x1a422c8105024d))) (q (q (w 0x22d40d481a0820b 0x13120d0c0db01fa 0x60438e41a9851a 0x234418f825e8303) (w 0x33c25d80eb1632 0xa3618e872a84bf 0x16441b98935086d 0x1044009431f8972)) (q (w 0xdb603783b88687 0x5aa1b9c2bb0a05 0x174c3c243758972 0xede15d85008757) (w 0x74419089f71059 0x17dc2a784e90c0e 0x93c2d943c78b1e 0x93e18682970572)))) (q (q (q (w 0x2cfa1f2c5d10f09 0xcac541440f807e 0x104e12388b48823 0xeac3ba800f0eed) (w 0x107e22a8a528833 0xd3a217c0d301f9 0x1a5411c40c98192 0x2804301866f0b76)) (q (w 0x2654131820c8873 0x4360868448841b 0x98e460803b107d 0x267c3bf84090ee1) (w 0xeac3ba88ef097a 0x12ac3c2440982fa 0x1a741c4892a8877 0x11641c4c101024e))) (q (q (w 0x67a21dc43b032e 0x12f41e3419f8202 0x1dfc2c7888d046e 0x1df43bd850d0862) (w 0x1de41f2819f004a 0x1e1a11bc7830876 0x8de25a82371502 0xeac4e1856b145d)) (q (w 0xdee1bd83ad07ca 0x12a41d580d30ee9 0x8de3c282370e0a 0x1dec31f854907dd) (w 0xaec49543ad87ca 0x90423685f487df 0x10ee255861710a6 0x11261d5800f0ee9)))))) (q (q (q (q (q (w 0x18da11bc2370831 0x2e941ac8371068e 0x1dd43be856b073e 0xffc1f2877b0756) (w 0x116403c83ad096a 0x10221a3c4490eee 0xea42208787020e 0x1164259834706fe)) (q (w 0x102c3718747148a 0x1dd4246817d09f2 0x1ddc11b87250756 0xfa406b43478892) (w 0x1d240ce87670b1e 0x1dec3bf850d078e 0xeb4224877707ca 0x1a7206bc4b50f06))) (q (q (w 0x1de406b877d06fe 0x35e2248777068e 0x1b8c34e80b905ed 0x1ddc3a080d702f6) (w 0x1e141a387790892 0x1dd43a382370e4a 0xdea06bc2370756 0x12d4224877707e6)) (q (w 0xaec2518500846f 0x214c30b804d046e 0x35c3c384d10f0a 0x1ddc1a3877908a2) (w 0x1341db40d78892 0x8de22884d10c2e 0x1d821a3c4990945 0x85c386435989ae)))) (q (q (q (w 0x98c5e3437b96a6 0xeae13189b48753 0x2fc29a832304d5 0x124402480eb154e) (w 0xc240e940498012 0x33c3188324875b 0xf1e20e8890876f 0xf96000843f0e19)) (q (w 0x163c3d043c7878e 0x1b7414e86388813 0x1f6c00487ea853b 0x1bac00486ec8833) (w 0xdde1bb87668893 0x23dc30a84e71419 0x88e11180d688a7 0x35a232c55b0001))) (q (q (w 0x87c06b406780ce 0x11b62c583b8843f 0x204a1e2c3c50935 0x20fc13184818042) (w 0xb540f381c4891b 0x1c520f3c187141e 0xcd41f2449b8396 0x1c6c511870f083a)) (q (w 0xdc41694335859e 0x143438784e5160e 0x107438687130002 0x7e2169c33d087e) (w 0xb40b982330126 0x2ec2049c33d09ca 0x76256801d04fa 0xb4a054c06f0151))))) (q (q (q (q (w 0x1c6c19a8187011e 0x23e24d81cb059e 0x50a119c45d05c9 0xcf40b981fb012a) (w 0xafc0fb870109b2 0x23c0bc85f702ee 0x61c42f414384f6 0x743e641438286)) (q (w 0xf8c02180890002 0x24c3fa8b450fba 0x108423d83c303f6 0x1d5c377833d158e) (w 0x5fc0bb81430e62 0x7604781790306 0x9d40fc80950151 0x24e33a8085021e))) (q (q (w 0x404ac43f0f99 0xb5408c87f50086 0x44c3ee833d0126 0x61c0f381648087) (w 0x1bbc33a833d0086 0x5941dc40438e62 0x24e19e818703ce 0x13ec20e856b02a9)) (q (w 0xfd40458157094a 0x185413681c507e6 0x13644a3800b089e 0x1d6c375400b82ee) (w 0x1bc37986ed0df2 0xaec3b28367005e 0x13540468157037e 0x24c08c800b001a)))) (q (q (q (w 0x43c08483b901ca 0x7402184d90226 0x23c0bf818302f2 0x23ca005c33d02ee) (w 0x424049800b0272 0x10c26c833d021e 0x5fc0c18179003a 0xc6a005c177011e)) (q (w 0x1c8c18b8619087e 0x4fc32c400d89b2 0xc6c25084970032 0xcfa017c235059e) (w 0x32046c23b08fa 0xcf426c808d005e 0xbe167831a801b 0x34017845d0425))) (q (q (w 0x7dc26c81130212 0x5e400e80430016 0x5dc047817f0306 0x7340bc873a8017) (w 0x1c32006c1cd0526 0x1c6c387813d0466 0x12944cb82bc803b 0xef426c83030df6)) (q (w 0x3400e817f039a 0x1d6408981090772 0xc0bb80ff067a 0xf8c3fb401d8016) (w 0x740898183005f 0x1c3c0b083e4803b 0xcf413f801d0e36 0x44c005841d0006))))))) (q (q (q (q (q (q (w 0x1a64388401d8396 0x360068043881a 0x22c0ab821b09a9 0x58c0e281370772) (w 0x2b1c26c81a702de 0x5dc19e87590672 0x22e006800b003a 0x1c3400085f30e1d)) (q (w 0xaf45748b49095a 0x5840c286dd0786 0x1084001871b0e22 0xf5c139408d82ee) (w 0x210c36d88e3013a 0x1bbc1e18087168a 0x714046817f0306 0x2b1c21081a704da))) (q (q (w 0x22c19e87590672 0x90c20e8177001a 0x2e0e5800b003a 0x1cc2006c19915a1) (w 0x9e441186ef02f6 0x494036802903e2 0x45c008819902ee 0x1b6a008c0ff001a)) (q (w 0x664092895d120a 0xa60cc8aec803b 0x74398817b0dde 0x340bb80ff0022) (w 0x49403c8822801b 0x66407f800d02ee 0x257448286e0803b 0x614092801d0052)))) (q (q (q (w 0x3fc0cc8177001a 0xf1c387400d8022 0x7625483028023 0x13c5894029887e) (w 0xf3c16b813501e2 0xa408984d30176 0x13e25482928053 0x7ac01284090fdd)) (q (w 0x60c3fc86db022a 0x4d4078841d009e 0xb6416b81d10642 0x2c08980bb079e) (w 0x192c00040258052 0x60c3ee841d012a 0x3401480250022 0x5e438d40258122))) (q (q (w 0x174c1c340298e72 0x5e4254873a80db 0xbda012c04f004a 0xbdc036408b894e) (w 0x12644238018811b 0x1b4089808b011a 0x10c0bc81f70e76 0x3401281190052)) (q (w 0x12644238ae88033 0x1b7408982f7094e 0x10c00886ff02f6 0x9408c80290032) (w 0x3600c8293001a 0x460b882d102d9 0x2ac2f7806f0765 0xd640088137029e))))) (q (q (q (q (w 0x4620d84d7012e 0x4dc0b382c9075d 0x141c044821502a6 0x8b400883eb0026) (w 0xef400681770836 0x12a401281190c3a 0x5fc25486fb0016 0x13c0c18061009e)) (q (w 0x362e988888017 0x4600681010291 0x13e200cc4af09fd 0x3c2484025879a) (w 0x1b62fe83788087 0xba2045c4590791 0x117400a408d8aea 0x23e25284f2802b))) (q (q (w 0xf9a049c4e11385 0x15440d440958ae2 0x27600189f0812f 0x142a054c18b0865) (w 0x99c10640e58ae2 0x4262a7842a81e3 0xab2003c57d000d 0x143401b410f8a92)) (q (w 0x45617680d6806f 0x35a08cc2a301ad 0x15a406b40b38166 0x4e62af80d6826f) (w 0x35a09fc56701ad 0xa8406b41438ac6 0x1de03b80d68293 0x35a03dc07b01ad)))) (q (q (q (w 0x1c406b407d80fa 0x18e03180d680e3 0x35a035c06b01ad 0xb8c06b414f82d2) (w 0x5560c380d682a7 0x35a0abc1e901ad 0x7b406b416183de 0x5960e180d682c7)) (q (w 0x35a0b3c1c901ad 0x88406b407580ea 0x5a60fe81f881af 0x68a0b6c1fd0ad5) (w 0x7f40d7416f83fa 0x5ce243835082e3 0xe6a0bdc1630a81 0xa2a0c3c45900fa))) (q (q (w 0x3be15c80ef0b8a 0xc0a0d1c31d076d 0x69e21184cb0bae 0x6a60a980ff0451) (w 0x6be0a9807d043d 0xc0a0d3c1a70f8d 0xdfc58341bf90ca 0x40444784408387)) (q (w 0x1164083812a8393 0x1f20e5c15300fa 0x79e094812702e2 0x4c60b3836b0261) (w 0x1c720b3c4d30f95 0x47429a41e987ba 0x1dc09641eb8862 0x144c01583b880ef)))))) (q (q (q (q (q (w 0x2ccc2ae85a507e6 0x1d4c53a402b86fe 0xb5c19d8168825b 0x1a41dc858b00be) (w 0x41c095807300fa 0x5dc272878080bf 0xe0c0b0853e82d3 0x12cc0e88a1683db)) (q (w 0x7be2c789670f5a 0x7c652d89f907e1 0x9140d582910d25 0x7e60a98ba083ef) (w 0x54c48c41fb82c6 0x2a615780a883fb 0x8360b181390a81 0x17ea109c431005d))) (q (q (w 0x135c00942158532 0x125c15d41c18382 0x87e22e85090a0a 0x19e03380710771) (w 0x1c612b825b0445 0x1e92110c4e51109 0x2722111c7a30002 0x554511422989ca)) (q (w 0x21ec1f4884e846b 0x16c45df83cd0626 0xc8c19386150b1a 0x8ee23884b30642) (w 0x4639480110dcd 0x22d41a982470341 0x108400942438002 0x8d43d942578436)))) (q (q (q (w 0x96e490826a846b 0x99e268841f0f65 0x1c74136c0cb0e75 0x2034126873484e7) (w 0x90419b82f284eb 0x1e8a0a3c617028e 0x54c02f4279839a 0x4040f3405f88b2)) (q (w 0xa7c31c427b88b2 0x9f406986dc84fb 0x81408982210316 0x139419086150b1a) (w 0x44c0c5822084ff 0x2b0c06987090dba 0x8a43d9427f84fe 0x9fc10b42298c46))) (q (q (w 0x85e540851f1502 0x85c2f885d10845 0x3840c5881a842f 0x93c13e826b0dba) (w 0xc8419186150b1a 0x10c406380db085e 0x1bfc38a87170552 0x46c06984e501b2)) (q (w 0x2a0410b851f01a6 0x11630b8044842f 0x65c13d426784ce 0x11415f85df0e76) (w 0x99e10b826701b2 0xcf408983b104ad 0x114426887b3031a 0x1c7212bc2b504e6))))) (q (q (q (q (w 0x85c13380d3056a 0x99e0c4823e842f 0x62422c85df03cd 0xa7c54586ea84ff) (w 0x1cb2145c17d0f16 0x17c080828b04fe 0x206a02fc7cd08b2 0x287c19e827f8226)) (q (w 0x9f2145c7a30bee 0x62c47986eb0b1a 0xa2c148c5f7143e 0x1f44065872d0a9e) (w 0x1f3402f870d0f46 0xa5c2ee428b842e 0xaa4291893b0646 0xa860c180cf07c2))) (q (q (w 0xa8418683090bb9 0xa2c15483e1019e 0x1f4c02f870d0306 0x17e10b87cd0fa2) (w 0x17c22881470fb1 0x191411b4147842e 0x85c0a3830f0fb2 0x1224318405f80be)) (q (w 0xaa412186850a1a 0x96c0d04147818e 0x3f419180c70b82 0x1f7c1ef84528343) (w 0x68412785190b1a 0xc840a381850892 0x1cbc15480fd0606 0x36c00087e301b2)))) (q (q (q (w 0x3f40fe87a481fb 0x1c3a07ec001022e 0x407e814781a6 0x1f40a9890681fb) (w 0x267430541a18312 0x77c01e83610a6e 0x36c1a0826b13ce 0x1c843478979018e)) (q (w 0xc341548a390ce6 0xd14217403d8612 0x1cbc0d08223007a 0x3f400087e301b2) (w 0x43ee87e1028e 0x3f629a880c807b 0xf602f803d0a9e 0x1f7c0fec5d10605))) (q (q (w 0x13415d8898842f 0x8de30b8467009b 0xf409e8303028e 0xf0c009403d80be) (w 0x1f62121c18f0a9a 0x6843d1425b8c42 0x3fc0c7812484d7 0xc3c1a9829f0dd6)) (q (w 0x54c135872d02fa 0x9ae03e87cd0f46 0xbec06f808d0595 0x23645a8021091a) (w 0xb041d1802306bd 0x1c8434782b70246 0x14443e9808d0612 0x18f451c831f0a1a))))))))) (q (q (q (q (q (q (q (q (w 0x11ca011c2a90a32 0x8c0be830b01aa 0x9ac1548a390c7a 0x96c08b87cd0fa6) (w 0xf402f87cb0fa2 0x47c0da82648047 0x199c046c2ab05fa 0x2fc05183311676)) (q (w 0x148c49d8477052e 0x14340678037033a 0x2fc31840df8306 0xdc0ce80df0e42) (w 0x17dc3108183019e 0x2cea06fc7d30fa2 0x12405f830d147e 0x3ac31e80cf023e))) (q (q (w 0x60c3e587d101be 0x1f34011870d0fb2 0x1f62011c05f007a 0x126011803d046e) (w 0x63402fc2bb0a0d 0x1cb432284d902b2 0x1c343ec86170196 0x8e011803d0092)) (q (w 0x8a024c13f0261 0x8e01e87d10a9e 0x8c11a803d8952 0x48e254880c81bf) (w 0x8aa098c5870025 0x1c5c299823903be 0x41d385710ae6 0x9442428862827f)))) (q (q (q (w 0x14b41fb84770b22 0x1adc0d9415984fa 0x62c1de86111466 0x5640d9c6fb00f6) (w 0xc8c3ff41598526 0x14340d98477014e 0x25e44ed873b02b2 0x188c0c180cd07c2)) (q (w 0x177c09f803d0526 0x2a0406f80230bee 0x8c091802300c2 0x184011801c80c3) (w 0x37e190896c80c3 0x8c03082b50525 0x4fe066873a8247 0xb140c681a51079))) (q (q (w 0x48c1de84d1027e 0x8c00e8061056a 0x18420e85f080c3 0xf43ec40238046) (w 0x5f435040238046 0x1864128222807b 0x290c04983d30025 0xdfc0a1807d08b2)) (q (w 0xc84070815e8127 0x15040e888c111f6 0x50c384812389ca 0x5ec069809306fe) (w 0x24e011837f0286 0x8c4376415983fa 0x11842c685a104fa 0x6960a18a7d0a7a))))) (q (q (q (q (w 0x108400982c30b25 0x23ec117832101c2 0x11840e881571182 0xc0c0c48a7d034a) (w 0xef400082230e5e 0x69606c80230286 0x6ce2aa800f0fbd 0x34c00081a50e1d)) (q (w 0x24c01781590366 0x95418a82d4834b 0x1f40a981af01ae 0x22420d7c1630286) (w 0x24c387800102b2 0x34c01181a5035e 0x634162805e8127 0xd1c06c838709b2))) (q (q (w 0x3b4181861708f2 0x12a402fc0930046 0x1ac03a83b88127 0x21c08c80b080d7) (w 0x15ec13040878316 0xa1c14f85b10df6 0x1214263809b07da 0x25e440a84f909ee)) (q (w 0x102c04386fa8233 0x10743e3811907fe 0x71418b806b0166 0x60c4ed89970176) (w 0x188c14987f7027e 0xef42fb85df0126 0x24e218805f0046 0x24c00ec05f0039)))) (q (q (q (w 0x18c08889ea80bf 0x8a031c38502c2 0x7600e805f01da 0x5ea02fc5d10fb1) (w 0x8c049c37f0286 0x44409187a28223 0x74011814306fe 0x4660d780228223)) (q (w 0x26c191824b01c9 0x2b0c296827d09ee 0x3960c2829f0816 0x48e1de89970461) (w 0x21c05881490b25 0x137c00984170112 0xef40c480190246 0x149c0f5875500fa))) (q (q (w 0x8c00e81110f96 0x123c1ba86bc8163 0x16d2091c17d007a 0x2e7c25c80950ea2) (w 0x13dc27c8323061a 0x102c56183e106a6 0x2c43758185053e 0x4643d181230e5a)) (q (w 0x8c29385f703d6 0x1f3408887cb0fa6 0x2560888303003a 0x185c27588570099) (w 0x2c600e8095009b 0x22f43078131062d 0x1f2c39681670876 0x2c438681eb0196)))))) (q (q (q (q (q (w 0x149c1de861708f2 0x1f6400e80950046 0x743ec84a9003a 0x2560c4827a803b) (w 0x67443140b18e52 0x1214200833102b6 0x13d427b830d0612 0x2403f88ab06a2)) (q (w 0x2c2088c55b0536 0x2c62ef80d90dea 0x2c40b78a230409 0x8c2058c01d0bbe) (w 0x22405680ab04ee 0x6143768079082e 0x4c23083bf0222 0x153440d821b0966))) (q (q (w 0xef42fb80ff0312 0x18419e80d90e5e 0x2ae004801d0fc2 0x1f7405580d30501) (w 0x8a2004c0090162 0x2600483030bbe 0xcc055c3410ce5 0xdbc2fd83230356)) (q (w 0xaa451c8b63028a 0x25438a40338536 0xafc2ef80330e6a 0x2418280d301b2) (w 0x17442414033803a 0xc14019853507b2 0xc0a004c01d0012 0xe7a004c0090066)))) (q (q (q (w 0xe345a7403382da 0x1bc03283b9021a 0x2b6089822080df 0x2402287b30322) (w 0x11412b8008808b 0x5140708b10808b 0x7400484d1008a 0x11406c8274808b)) (q (w 0x73418140458012 0x186022800900c2 0xe74030838b042d 0x74004813d008a) (w 0x1160af82da8013 0x112030c4610461 0xdf40044111867a 0x31c1d640098202))) (q (q (w 0x249406d88e10a32 0x139400441198552 0x34c08c860c8013 0x2c4004801d060a) (w 0x1f7a004c0090a56 0x119407f85d10aee 0x1f7a058c009003a 0x2c400681190ba2)) (q (w 0x7423280090fc6 0x240a380090606 0x202004c01d08ca 0x1992040c0090952) (w 0x2c60ec82cd01be 0x267206fc0090951 0x94443185830d86 0x46642c85b30802))))) (q (q (q (q (w 0x4642c689db0c25 0x34428889790642 0x3d40c1893b1756 0x1fdc38e880d0c46) (w 0x17dc2ef829b01be 0x742ad84310012 0x276c04e40d18102 0x17dc14d8bab0642)) (q (w 0x37c38e87f701a2 0x2c2040c01d0102 0x134422180e109a2 0xad405687b2813b) (w 0x2b604080ed0102 0x114415a809d1019 0x74040855b015a 0x13a056c08101da))) (q (q (w 0x90409f40098012 0x5dc14d83510642 0x2040568009031a 0x37c1814009803a) (w 0x11440d40098012 0x2b140bb8321143e 0x7400485f71156 0x287c148881a808b)) (q (w 0x742ad85f70642 0x24187872d020e 0x13c0b48350809f 0x442027c01d0536) (w 0x41c022804f143e 0x11600487cd0bee 0x17dc50f829104fd 0xc3c3968bab0642)))) (q (q (q (w 0x742ad829b1276 0x287c0e1404f8012 0x17dc022870d009e 0x78400487cd0f46) (w 0x7343ec40458012 0x11600487a3008a 0x1e2c027c0950e59 0x7414d82bf0bbe)) (q (w 0x13a040c009008a 0xafc2ef808102fa 0x1f340f08009008a 0x214407a404f8012) (w 0x101418986730a22 0x16342d98ab504a2 0xc8419183270c2a 0x60c49d8351143e))) (q (q (w 0x1f4c2fb804f0e1a 0x1f3402284310ab6 0x13e00e80090536 0x114404e80ed0fa1) (w 0x74022855b009e 0xc2433840458012 0x9f43b1838f0496 0x13e2ad81850a5a)) (q (w 0x22420b81e500c1 0x63c1e180790486 0x18455d872c80c3 0x17dc14d804f0dd6) (w 0x1f3400e87d3077a 0x1f643d180ff067a 0x10142c1404f8012 0x9c40ce80970b66))))))) (q (q (q (q (q (q (w 0x1f64362833103d6 0x24ec146830d0612 0x1f4c14d8bab0306 0x17dc027870d0ab6) (w 0x243e5801d0f9a 0x8ec27b404f808a 0x102c072838f0b12 0x2bb2030c55b030a)) (q (w 0x6242ef82bf02e2 0x1f2c3e981230e5a 0x13c3e6801d008a 0x5744cb40818012) (w 0x1f4435680190462 0x3844228145010a 0x18437580790102 0xef4091872d0312))) (q (q (w 0x1f2c00e87cd0fa6 0x243ec804f008a 0x89c0f587d88033 0x7402780190e1a) (w 0x78402280090f96 0x2402680198012 0x7ac1138278809b 0x7400c80450f96)) (q (w 0x784004804d0e1a 0xb82004c0090fb2 0xcf43d94019820e 0x1160d880ee803b) (w 0x174c31184e51465 0x5c00482df0bbe 0x1360048a150012 0x132027c5d30011)))) (q (q (q (w 0x174c38e404d89ca 0xe541ea839080c3 0xd8c226837f0736 0x15c454b807e8103) (w 0x17fc13e40978aea 0x1ad204ec253071e 0xff419483d104c6 0x202c2a482a4815b)) (q (w 0x3462e9881c8163 0x34606880d30fad 0x37e068819f0e35 0x2ad2001c00304b9) (w 0x1a9c0ea86791302 0x163c2a884470622 0x9343f740e58536 0xca40e781f081db))) (q (q (w 0x63445e837281df 0x224009411189a6 0x1de0cd80768113 0x179208cc1490a29) (w 0xfba098c457026e 0x34438d41378ebe 0x291c343833281a3 0x234c009413f889a)) (q (w 0x51e27e839e828b 0x1144423875f0025 0x12603a80488293 0x8ba03ac3bd0295) (w 0xef40e2414b877a 0x56e1de87bc82b3 0x8c209ac3bd0269 0xef41aa415d877a))))) (q (q (q (q (w 0xb61de802c82bf 0x2e20b0c3bd06ad 0xef40fb40b9877a 0x5a6162801282cf) (w 0x44622884ab0221 0x207a0b6c10101a1 0x116405880ef14fe 0x1f5a058c80b01a2)) (q (w 0x2c6058818f81b2 0x1403881650a49 0x151c2a4880106ca 0x22c469877303de) (w 0x54c03e810708b2 0x202c0a9864901a2 0x1ce405887b1020e 0xc3c0be88ab01a2))) (q (q (w 0x722002c7f50e72 0x1f40a183d31356 0xdfc06884590862 0x1ce43fa8005100e) (w 0x1400b818e800b 0x35407940058e72 0x49a038c2a90186 0x2c622c81890202)) (q (w 0x3ce00280d100fa 0x2c40348a470f89 0x5b43d88189150e 0x1440f80f30726) (w 0x202c54080d108b2 0x204403a400581a2 0x1203ac1190296 0x12dc431400581be)))) (q (q (q (w 0x346187814c8163 0xd7206fc5c90009 0x37e00280df0b9a 0x1cea079c38b1009) (w 0xe941bb414b827e 0x76c337869501ca 0x111c18886a703aa 0x53606987da81cb)) (q (w 0x17240988a4f0c3d 0x45622b8841022a 0x3ca098c5cb0009 0x3943d440f38726) (w 0x10c403f829b0f6a 0x7bc39e40e581e6 0x5dc3c581890202 0x115c07282e7016e))) (q (q (w 0x45400185510536 0x1406f813108d2 0xe00280df1236 0xd24054400585de) (w 0xaec0dd40a98eaa 0x4e429e40b7910e 0x8cc23540df82c6 0xd3c51f8bce81cb)) (q (w 0x291c033812481e7 0x57208ac0ff0312 0xf040af4125895e 0x167c33d4131895e) (w 0x19e07c80668273 0x576233807d0415 0x120afc5d71005 0x2af2001c003092a)))))) (q (q (q (q (q (w 0x13d2002c0c301ba 0x292c009416587b6 0x22ec4d883a882db 0x2acc19488c9012e) (w 0x25fc329418f8306 0xbfc25b883f0266 0x842f48969065a 0xaa405f80cb116a)) (q (w 0x1ccc06f87288043 0x174c39d41338e6a 0x1cb402386ea833f 0x1fc54b8818808f) (w 0x2b20d2c5750ae2 0x1ca2071caa501c6 0x103c29941ab85ea 0x174c3ed41af8a62))) (q (q (w 0x19320dac0d30367 0x1343f041bb83ea 0x1343da41c3901e 0x1343f441c58f4a) (w 0x58c24941c99042 0x3f412f87b3039b 0x15cc23741cf8862 0x33c07141d98ade)) (q (w 0x1f7402687f881c7 0x77e15486aa83b7 0xdea0f2c0470131 0x28e415841ab8356) (w 0x13440c41ef8552 0x343d941f78fc6 0xc342098ab0801b 0x1e9459987a883fb)))) (q (q (q (w 0x3b439a42058f56 0xeac46040ed901a 0x85e0a185428417 0xa7c46a840b08fd) (w 0x1fec2eb895a8437 0x1f7c09f87ce8443 0x814099822101be 0x179c4c040df8b1a)) (q (w 0x11144c185b08267 0x8165c886790626 0x81420280250b61 0x4fc4ad402581be) (w 0x37e07e87ab0e6a 0x1ca437381250f45 0x4960b181570f66 0x1f2c0abc5d30fd1))) (q (q (w 0x37c09282170443 0x4cc27b40df8b1a 0x223433c84450c02 0x34c01280df1722) (w 0x32c0c180c10436 0x37e15d82dc804b 0x50c1bf81250a7d 0x1bb41a480e48267)) (q (w 0x1f2c3d2872f0fba 0x7943e641338266 0x82e194820a83cb 0x15408f80390105) (w 0x18c40998039853e 0x9407682250c82 0x2fc10580d30196 0x5fc0994055819e))))) (q (q (q (q (w 0x32c01280ed00aa 0x33c05f820b01a6 0x2642e981e480ab 0x20a01cc0390107) (w 0x1904318803902fe 0x1542c68b910cee 0x34c06780bf0416 0x6ca012c0cb004a)) (q (w 0x72401cc0d3009e 0x960018025009f 0x26c2fc8bab0789 0x165c208832b0b6e) (w 0x94027828f035a 0x286c35940258006 0x1aa027c72110f6 0x7cc15d82dd10e2))) (q (q (w 0x7da02ac14308a2 0x15d42b8807f152e 0x5aa012c003004a 0x26844bc869f088a) (w 0x17c42eb87d10107 0x3b40c18003044a 0x1e8a04cc0250196 0x204009409b841a)) (q (w 0x20650a84e309ba 0x860c783090041 0x20c04dc09b0f9d 0x2040018555044a) (w 0x151c0c1802106fe 0xaa010c099004a 0x11343d3864b128a 0x4ce1bf804d002e)))) (q (q (q (w 0xb1c0e884b311d5 0x26a0b5c3291192 0x5ac2aa813301a6 0x842a3800306fe) (w 0x1340d280250132 0x2040a640218006 0x151c001804d0386 0x862010c021004a)) (q (w 0x1fa401280030ba2 0xa0c02840218042 0x13b4035838303da 0x291c072818d0566) (w 0x67c0b184a50466 0x117455980cb001a 0xc0c2fb81cf0426 0x9621880fd0286))) (q (q (w 0x12cc37d808f0425 0x47c21e817f0306 0xc9c4da8b75007e 0x2a9c06780bf11f6) (w 0xc0c065819f01d6 0x3a42d5403f8862 0x10f427a84f7084a 0x18441b884b3086e)) (q (w 0x29f400983bf02f6 0xc0c021801d110e 0x33c218800d0286 0x32c0cf85df0c46) (w 0x13ac21883030006 0x2dc109401d8306 0x67c01f801d00a3 0xc0c01288210196)))))))) (q (q (q (q (q (q (q (w 0x8421881eb01fa 0x86069851a803b 0x5ac0d94025901a 0x50c001804d01a6) (w 0x5fc023406b86fe 0x1ae0358024811f 0x27da04cc1430101 0x34c3d18125026a)) (q (w 0x26418680cb147e 0x1ac00e8025048a 0x34c04087d880d7 0x96012806b0286) (w 0x34c3e585190d61 0x9407e811d003a 0x21403a406b8552 0x2060c58a470772))) (q (q (w 0x20204cc0d30f95 0x1cbc376807b0692 0xc3412280cb147e 0x74035811d0f4a) (w 0x1fa2035c02501fa 0x145c28c403f807e 0x69c2eb8803036e 0xc0c01f800d02c6)) (q (w 0x7401280fd00d6 0x15740ec401d8006 0xdfc0b580e30a8e 0x1340da801d0042) (w 0x138c2f640218006 0xee01d8200804b 0x29201fc4170685 0x15c001855b0536)))) (q (q (q (w 0x1fc0c180bf076e 0x15e010801d0862 0x522035c43103c9 0xec1db40818226) (w 0x5fc14c8893023e 0x34c05f806b00b6 0x742e980cb00ae 0xee010843100fe)) (q (w 0x70c0e2821d0299 0x10c4001804d0076 0x48413640218042 0x28a408584dd0772) (w 0x27d450a844d0096 0x86010880d065e 0x3f408e85d30131 0x109c0d1403b8042))) (q (q (w 0x2a42025c4bb0306 0x6ec37d832102fe 0x12c10980e50692 0x32c0b7800d033e) (w 0x3f400e85df1566 0xec3f48303102a 0x57a02bc0030042 0x12e43a8405b924a)) (q (w 0x2aa41fb8a59051a 0x1fa437d8181121e 0xc2ad80210076 0xc340e9406b803a) (w 0x16c47d8323017e 0x33c40a80eb154e 0x22ac18380a88137 0x67c02b882100d6))))) (q (q (q (q (w 0x26c00681830196 0x3f401d87e90606 0x67c0288021003a 0xc0c02b88210196) (w 0x76010803b0fd2 0x7ba010c04300fd 0x2a940fe834f0612 0x6d401dc0970652)) (q (w 0x1342188183019e 0x9404440518006 0xfc043813500ea 0x44c45e807b0316) (w 0x86c3d1872d0dd6 0x60c112854f0106 0x9600180cb00a2 0x9202bc72101e5))) (q (q (w 0x7402880210ba6 0x96001804d036a 0x60c29080cf0075 0x6e435781648077) (w 0x26400784bb00a3 0x742e980cb0306 0x7401d8021004a 0xc3418481de8077)) (q (w 0x77a035c2a91472 0xd3c45a82470646 0x28e40c1806b06a6 0x10c3f1406b8552) (w 0x1d600484188087 0x9401d80838ba6 0x43c10240258006 0x216418684050802)))) (q (q (q (w 0x154c14d858f1156 0x12c00183250d36 0xe4c010818308ea 0xa010c025003a) (w 0x842010c0210072 0x2a5c21c86070b76 0x163c012c329012e 0xee0fe835b0073)) (q (w 0x4da025c4310552 0x2262288113031a 0x1a3c36586270a39 0x2662868721056e) (w 0x174c0d580890f45 0x32c025889d0c8a 0x12e069801d0042 0x13ba01cc1fd0071))) (q (q (w 0x33c05f863101d2 0x32c023808f00ae 0xf8c02183190ba6 0x174c187808e808f) (w 0x3c4195834d06a2 0x12c06983e3008e 0xc2a7801d0042 0x5c3ed4047803a)) (q (w 0xc041804d0ff2 0x86010804701a6 0x1ac065814b0f65 0x843ec801d102a) (w 0x60c0658050808f 0x11c3f484bb102a 0x11e069801d0042 0x117410f80150381)))))) (q (q (q (q (q (w 0x634025c61d002b 0x17dc2ef80cb0e76 0x11c3ec80030fee 0x57a023c0d30042) (w 0x6f433b4051833a 0x1241dc80310c62 0x232018c8151006 0x11dc33386771676)) (q (w 0x26405186310a46 0x3c018850d006e 0x205403581830006 0x24ea018c0bf019e) (w 0xc2024c30d052e 0x149c211804900a2 0x1cec52381830006 0x205403580cb0f66))) (q (q (w 0x11c0e488210012 0xc6001801d0042 0x1fdc06580b70e75 0x11c41080090062) (w 0x22aa018c0030042 0x80a024c8150e42 0x754144893b056e 0x33c05f86310092)) (q (w 0x149c2118183063a 0x11c0e4801d0062 0x9ca00ec0210006 0x2400e87f7016e) (w 0xc01080471042 0x1cf4026872e803b 0xc600487da8043 0x4e53e88870025)))) (q (q (q (w 0x5a2015c8710055 0x129422e826f0566 0x1e9400b87a2808f 0x11e0c680468093) (w 0x13408d802b1121 0x1841bd402b88a2 0xac0774051803a 0x6341d880810e12)) (q (w 0x1c54269845100a2 0x1c3c026871f00aa 0x103a015c01d0006 0x24f420885bf049e) (w 0xb425984e905f2 0x1b7403d803f010e 0x46c2c7827d1722 0x1c7445e80930e2a))) (q (q (w 0x13438f8717057e 0x1c4402880030e1e 0x5aa015c01d0056 0x1c24016c14306fe) (w 0x1c3c026871f0056 0x9201fc01d0006 0x46c01d402583fa 0x1c24154803f0e2a)) (q (w 0x1c3c026871f0056 0x7a2015c003003a 0x74015803b801e 0xdec25580888057) (w 0x1c4400e80170e3a 0x36c056403f803a 0x74028c717018e 0x1c3401f87090056))))) (q (q (q (q (w 0xc02680170e3e 0x1c3a01fc01d0e22 0xfe00e803f0076 0x43403783990771) (w 0xfcc0fa83f9053a 0x2ccc26582f10b1a 0x13401f837f0aba 0xac001855b003a)) (q (w 0xd4063805c80af 0x238404e805d8412 0x1c3406d81b10536 0x74026871f007e) (w 0x174c01580030ab6 0x74389801d0e3a 0x259c0b380b080d7 0x5bc12c84050802))) (q (q (w 0xfc2ef829b156a 0x163c288802b0ab6 0x1c7c03580570e2a 0x740898003009a) (w 0x18201fc01d0e1e 0x1443844057803a 0x1c3c026871f007e 0x1c3400e802b0006)) (q (w 0xea015c01d00ae 0x40a00ec02b003a 0x58c0a982d90352 0x2a9407081e68057) (w 0xee00e80030bbe 0x1c201fc5d10fd1 0xca4131801d022e 0x1f40a180de80a3)))) (q (q (q (w 0x3b41878bd280af 0x41c03b86f30f32 0x18600e845502a6 0x1843d5805101d9) (w 0x72030c0030386 0xea035c16303f2 0x14442d872f032e 0x74017806b0f4a)) (q (w 0x1fac0ab80088077 0xee3f080030076 0x7403081f300ad 0x20cc00e40578076) (w 0x18401687a680c3 0x15c0ed87ef0076 0x40400e403b8006 0x17dc2ef804a80af))) (q (q (w 0x174c00e81910006 0xc0a025c03b0426 0xec2fb8431004e 0xda40a340278096) (w 0x32025c45f16ba 0x3dc09340618862 0x1f40a180150096 0xc400e819108be)) (q (w 0xec109813d004e 0x4a400e40158006 0xec21880fc804f 0xac3d24015802a) (w 0xda4236402b803a 0x50c1bf8059030e 0xae00e802b0063 0x1d4c3a5404b80c2))))))) (q (q (w 0xa1c5ae813906a6 0x35c0bb815b0e86 0x54c0b1812f05b2 0x118c2e984290096) (w 0x12e0a1801d00fa 0x50c02581cd0019 0x149c00a802b0862 0x45c24082b88057)) (w 0xc40ab404b803a 0x20540914031803a 0x174c0158527002a 0x598062)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,983093),(2,144296839352532790557298832143503319080964),(3,3837377673228705988649),(4,17114497145),(5,12281348129),(6,14362787894),(7,712789),(8,9334872240545478180880),(9,9408884439713310146717),(10,56081535901736),(11,15101255893),(12,968378385771470900),(14,1245237),(15,802221719300356454291347898377),(16,702630819223224348),(17,1148544363044741160),(18,314470019275912677502579286062),(19,972878685320429621),(20,1116978479696379937),(21,1040448615535255592),(22,8523364105796377288744),(23,15034138720),(24,1040448617682739240),(25,614087781132864647020942524457),(27,4464575992126815543303),(28,38387232159449852194234414),(29,459419944321720360),(30,53332421566493),(31,15369683030),(32,9298131891834934468740),(33,1753195),(34,257522056758416179545309093929),(35,15101239453),(36,1013409977488539702),(37,25389656059914327735590918),(38,17114521721),(39,1416241615948984101337784420631491385726599185),(40,572004435367469085),(42,127008694263848),(43,14429642805),(44,1040448615468040221),(45,9298118312859284185129),(46,17281688081256369526629886211878158340),(47,15369666644),(49,1040449721154461736),(51,824242854582886440),(54,224308627234879),(58,1139528367697019001),(62,10268778536),(63,7181353014),(64,123709488201911),(69,14430101657),(72,983092),(74,9150553434545917730869),(75,8523702358),(79,138549270880272),(80,69822679556113),(83,4160954385),(85,32039670427518122286481414),(86,38387305730235222036987908),(87,932341890627543176),(89,95118829191208),(90,572010483016982553),(91,140202833780893),(92,1139534415615680711),(93,14429692051),(94,572015433302335517),(96,38387305941928594718916633),(98,819740904289640502),(100,4161118240),(104,572010482681421853),(110,2150190459931630967371980058279940),(118,126450683084828),(119,65289926931156004734689333),(122,8412152194057900466201),(123,10268893316),(126,15436791910),(130,118208238657671),(132,55617339782627599774892119),(136,139103322169501),(138,828762947287457832),(140,6457081081462711713832),(150,972894631326097541),(152,626462949731803347421947437192),(154,12819292332),(157,9445746394416664912029),(158,123703179010133),(159,118211795673245),(160,103366442385460),(161,15638257704),(162,972895730838110358),(167,90718635196456),(169,101717107744808),(170,101717106917416),(171,14363041878),(172,103915527053364),(174,1013411083510292520),(175,16913178724),(176,65289927048272686871511094),(177,127005875298344),(182,9445746395516713402528),(184,1116994424627699753),(185,3910988997042039365654),(186,69826370822199),(204,101717107744820),(206,468430992873742368),(207,14295466012),(208,100615851286568),(215,18279035134983241956529536283118501928),(223,1135034664950071462),(226,819724409534857270),(227,3557007377),(228,138546921807958),(229,118209782161448),(237,1008875593884500054),(238,572013781216280623),(240,688180),(241,10847144907794660253702),(243,74961370629289954738618421),(248,65289927034751440615432254),(253,127005875183656),(254,69822679785517),(255,51682885427219),(263,70126220505421030774784055),(266,4464575966838652018696),(269,572014333790519313),(272,14362001492),(273,7896161326732369788982),(278,1153045214363517085),(286,963858841211682832),(287,74961333735801807319515189),(305,34088551882759),(307,74961333735800158052073525),(322,1139547059529613432),(329,16911859736),(330,9297848146915528572982),(339,238713322386726929),(357,549493036447866899),(359,2039860),(373,139103523487844),(379,123709823836305),(384,122060287959187),(385,16913187028),(402,14905541226987667136544),(419,139103322218702),(421,1144000075715485749),(438,80274080735366),(448,9371959417022582866041),(452,8302025743849005252761),(455,53330475032593),(457,572013781216305193),(459,65289632094028340084744325),(474,14429659281),(476,9798992004),(477,927853683961716870),(485,32039855016569795229458438),(488,279256165937225769),(489,1044953874564694152),(496,3691372576),(497,139103255052384),(504,572014334193483838),(509,32040113293508673926275078),(510,571987392802971689),(515,436899746557460497),(516,572014334193418278),(520,8523595823),(524,1144053407936053374),(526,1876020),(534,16913473632),(535,387356301359243317),(543,1744948),(549,14295679030),(557,1139528367697264668),(562,66526292647977),(570,69822142816288),(596,2072628),(621,4685860351023115575320),(652,55528894382125),(694,1013431976714248337),(709,127008022667411),(716,38387490413869084560539692),(810,7231862353554427674757),(820,3252519),(825,1783483730447679532),(828,1842030525603495980),(833,32038784983802034472189980),(838,3252549),(846,123709488152729),(847,1824016129241759820),(850,972878135564640392),(854,932333093527847048),(855,69825901322327),(870,172881056756119169842808993604425834897447),(932,572023680042573869),(933,138548934582325),(941,66527366406229),(945,53330340814865),(965,29140279623709),(987,2109620692289712716710386317246500),(993,1026920778719633462),(995,138553766912105),(996,1026937271394050132),(1010,31435797989182994966487072),(1041,85771571437601),(1042,1035927977974374454),(1049,127008022913177),(1055,34088551882774),(1067,119307280056404),(1069,119307280056406),(1078,29139809837073),(1084,572023680042401840),(1092,1139528367697477686),(1099,69825498669118),(1107,118761551667357),(1111,454896551270432809),(1113,69826370789398),(1117,69822679744544),(1118,139102919516317),(1122,3837377660034230853670),(1124,69822679785510),(1136,55528894308390),(1194,972878685320454277),(1204,69825297080375),(1222,1116968032187777040),(1223,262474118076966323544475885574),(1229,136354743525417),(1232,572010485097603104),(1240,69822679752751),(1256,57177826205701),(1260,3837386691975785865248),(1263,8523595835),(1274,127008023158934),(1275,118210252169382),(1277,33539064520742),(1293,14942434715138039472204),(1294,14610393321811267543116),(1308,56628540227631),(1315,12282208403),(1319,15101255833),(1325,69825901346878),(1347,972865490711134341),(1349,118757524684945),(1362,69822679785494),(1366,15101255815),(1377,6510067729),(1388,981901280825409620),(1480,8523726907),(1516,69825901084731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2697845 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x16439d88a70025 0x7423185d31042 0x83c01840138286 0xac0a180130652) (w 0x1f2a009c527002a 0x1064194820f09b6 0x7408b81430606 0x4c0048527002a)) (q (w 0x2541a540158006 0xafc00485df0fb6 0xc0098015003a 0xac01680148057) (w 0xae0098302802b 0x7401581fb1111 0x512009c013002a 0x5622c81010116))) (q (q (w 0x1f40a1837f07a6 0x4e00e801308b2 0x1b4165402b901a 0xc8c06e867903fe) (w 0x38407b883f0036 0x6e1548a39003a 0x1cec3a580d50009 0x177c00d81e70312)) (q (w 0x146428682bf003a 0x20fa002c0030552 0x38406a80c301ba 0x64405b81e70e76) (w 0x57c28c8005005e 0x177c01580431042 0x7423182a9057e 0x6e0ab80030ba6)))) (q (q (q (w 0x740978067004d 0xae0d0801c804f 0x1cec3c5829f013d 0x174c0bb801d0056) (w 0x340a9802b804e 0x6e00d801d08c6 0x8f2016c4630261 0xb4397878b053e)) (q (w 0x1f401381770fd2 0x9e3d2815308c6 0x384017819103cd 0x118c2ef8aa5000a) (w 0x3400e815f0086 0x4c07e80030ba6 0x118c01540058036 0x1600e800502a6))) (q (q (w 0xaa40ee854b0071 0x175c3ef87e10036 0x9c0098003000a 0x203a002c005003a) (w 0x1401187db0eb6 0xfc200dc0030026 0xca45528a5b086a 0x4c07e800d0a9e)) (q (w 0x422013c01b0006 0x7401381530976 0xc00980fd0036 0x6c0ae83e28037) (w 0x9c0a980050606 0x10bc3e5401b803a 0x8c00d87eb0652 0x8e0018013000a))))) (q (q (q (q (w 0x1f2c06c811508b5 0x54c00283030036 0x1600e8023001a 0x6e21885d30391) (w 0x1cea011c003000a 0x14400e85df04ce 0x1455280e10862 0x112c2e980230006)) (q (w 0x10c421787d88047 0x1662013c0050652 0xc240458ad9077e 0x74396804b117a) (w 0xaa40ee8025085e 0x2a940fe843100a2 0x14194889704c6 0x9421787d0804b))) (q (q (w 0x4c0118329004e 0x86a012c0050862 0x1ecc06c8011030a 0x7401180250f46) (w 0x36404a80208023 0x10c42ef80110fb6 0xc0118005009a 0x11640774011803a)) (q (w 0x1421880110076 0xa7c43c4025803a 0x15b428186e707fe 0x1a740c884d30172) (w 0x1154218803b0006 0x1ecc00e80050f4e 0xe22012c011004a 0x115401084ab032e)))) (q (q (q (w 0x1f6c0e481db01b2 0xc026801d004a 0x1421880110046 0x8e2a780028023) (w 0x34401180950e69 0x1400985df003a 0x72011c0110006 0x9600185df03ce)) (q (w 0xc008854f0075 0x209401180050862 0x8e00880130006 0xc2ef823f0039) (w 0x8c2a7880e804f 0x1402680130022 0x1400e81cb0006 0x1ca41c98734800b))) (q (q (w 0x5c40954011800a 0x7400280030bbe 0x9a009c01d0202 0x8e00e80fb0312) (w 0x34418787630dcd 0x162c0118011000a 0x1a41dc8079003a 0x4600e801300e6)) (q (w 0x203c0e282150df9 0x1a41dc858b0022 0x4c029807900e6 0x140268431003a) (w 0x2ac3e640118006 0x1fbc1e889f50612 0xe4c194805703ae 0x1fc40fe88c907fa)))))) (q (q (q (q (q (w 0x10c400887a703b6 0x7422c8003000a 0x1d2c3b186fa8023 0x142e9813f076a) (w 0x13a009c011003a 0x291c0b04023861a 0xafc0c48a87020a 0xa9c3964027820e)) (q (w 0x1b7a015c0050dd6 0x268427b869f0806 0xc9450d802b01b2 0x41c54580271046) (w 0x1421882bf00fe 0x4400e8015077e 0x21b439840138026 0x1454580270dde))) (q (q (w 0x4c008801d020e 0x5606c87da8027 0x4600880270039 0x8400a801b0005) (w 0xc218804d0022 0x293c00e84590026 0x4e0ab8011803a 0x1d2c0c489550081)) (q (w 0x7423185d300b6 0x142ef8171000a 0x360018011001a 0x1f2c1118329085d) (w 0xc00680090fd6 0x274405640158022 0x1f4c25d81ff0536 0xbc00a84650fb6)))) (q (q (q (w 0x341118009000a 0x9200dc0030022 0x13ac552885701c2 0x4400483810322) (w 0x54232801d0006 0x1400682230036 0x1f2a006c0110006 0x101a009c0110026)) (q (w 0x11d418480230916 0x140c287631342 0xfa00ac011005e 0x174470401b8022) (w 0x6c17581b101b6 0x7408b829b002a 0x143f480750fc6 0x4400180130852))) (q (q (w 0x65c42d8126802b 0x6c4104805308b6 0xbac07f80050536 0x10a400a84eb0036) (w 0x3400887e90026 0x4e00980d9003a 0x561b483970259 0x19cc4c7868d003d)) (q (w 0xc341848269006a 0x1d8c1c788c50412 0x400682bf0532 0x6c40018013102a) (w 0x5414a401b800a 0x118c03c812701f2 0x6c37d8195057e 0x3401785d71006))))) (q (q (q (q (w 0x74008819f0ba6 0x1eda00ac19f008e 0x22bc1d085c30556 0x57c14481b1008a) (w 0xf4187817d0f16 0x542e980050002 0x4401780030026 0x66c03c86a48037)) (q (w 0x542e981c70df6 0x6c006801d08be 0x263c35786cc802b 0x82401a8045061a) (w 0x1f3c0d888e1000e 0x12ec20889df0ba2 0x3415f8011005e 0x1f643e980090fb6))) (q (q (w 0xc0098001002a 0x17a003c0050536 0xc0098001002a 0x34352801c8023) (w 0x82402984eb10ae 0x443e7829b0362 0x400a8191000a 0x7400380030026)) (q (w 0x600280030ab6 0x2d40608bd90d05 0xe0008329017a 0x10fa002c0010839) (w 0x3840f840078002 0x362c783291166 0xb3a008c0010951 0x163c0f140138002)))) (q (q (q (w 0x5d44fd8a1d0cd2 0x924245868312d2 0xfec27c40158002 0x3344d880e7002a) (w 0x22ec4d08173069e 0x560c18329012e 0x50200dc06506d9 0x4048401d8002)) (q (w 0x860008158803f 0x3d2011c00103c1 0x414940258002 0xae0008198804f) (w 0x2a016c001029d 0x40aa400b8002 0xc600080b2805f 0x5b2000c0010031))) (q (q (w 0x3200cc18d045a 0x3343e8400d8a9e 0x36228800d01da 0xbdc0c980af068d) (w 0x22ec4c686f9050e 0x45c08880290142 0xe6216881c806b 0x62010c02102a1)) (q (w 0xed437540198276 0xee3d183291586 0x60c06483e10005 0xca401d870d004a) (w 0x1400387d30f46 0x1c3e640038442 0x20cc3e840038006 0x419087c90812))))))) (q (q (q (q (w 0xac08382d903a2 0x10243e84001800a 0xb6419081d102c6 0x94017811305ae) (w 0x1f343e480010e1a 0x1400180070fae 0x4401340018442 0x9e24587e48007)) (q (w 0x143401b89d90795 0x82013c0271342 0x1ab408c83670776 0xee401680850caa) (w 0x2ec00d818b00c6 0x9c39486e70f56 0x1ea43e180cd0436 0x25c0128183002a))) (q (q (w 0x443fb4015800a 0x400180150037 0x54008881c802b 0xc4183801c802b) (w 0xb5c1908135069e 0xc012802f0226 0x6c00280150016 0x540088302802b)) (q (w 0x600980010852 0x6000800f0045 0x13ac00b80550019 0x312006c0030002) (w 0x402481170222 0x34007c7b30006 0x114420d8018801b 0x1bec1a881790e76)))) (q (q (q (w 0x42fb861d014e 0xca4006829b0006 0xa006c00f0022 0x42758039006a) (w 0xa2007c00d0f62 0x45c00088bb0222 0xe400787b10536 0xc00084eb001a)) (q (w 0x58c0a181be8007 0x1d245c881ae801b 0x3e2c7850d033a 0x1f1c007800d1019) (w 0x2c00380111006 0x3600282bf00fe 0xee41bf83670065 0x2ab41808441082a))) (q (q (w 0x426984510102 0x81c02980050226 0xd4419089f703a2 0x2c006899b0536) (w 0x4c00f80050006 0xc00887e88007 0x409e80228007 0xa1401c40058006)) (q (w 0xc218800109d6 0x60098007000a 0x1c00480111041 0x1f0002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h28 h32 h33 h44 h56 h58 h59 h62 h64 h79 h100 h120 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2697845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4145,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1010 u28 28) u148 148),(R u56 Z2019 56),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z269 u5 5),(R u85 Z1170 85),(R (R Z2325 u105 105) u125 125),Z3560⟩,⟨(R u79 Z545 79),(R u85 Z1475 85),Z2482,Z3920⟩,⟨Z795,(R u100 Z1800 100),(R u56 Z2769 56),Z4029⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4167 u62 62),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1040,(R u57 Z2070 57),(R (R Z3315 u96 96) u120 120)⟩,⟨(R Z376 u136 136),Z1214,Z2366,Z3663⟩,⟨Z599,Z1553,(R (R Z2566 u58 58) u178 178),Z3941⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1873 37),Z2850,Z4052⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1073 85),(R Z2218 u105 105),Z3378⟩,⟨(R u10 Z463 10),Z1352,Z2399,Z3774⟩,⟨Z671,(R Z1601 u96 96),(R (R Z2644 u113 113) u123 123),Z3982⟩,⟨Z921,(R u37 Z1906 37),(R u57 Z2926 57),Z4093⟩⟩,⟨⟨(R Z165 u36 36),Z1128,(R u100 Z2263 100),Z3493⟩,⟨Z512,Z1424,Z2425,Z3899⟩,⟨(R u79 Z761 79),(R (R Z1735 u33 33) u36 36),(R u100 Z2681 100),Z4008⟩,⟨Z957,Z1958,(R u122 Z3091 122),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4149,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1015 u28 28) u148 148),(R u56 Z2027 56),Z3245⟩,⟨Z288,(R u32 Z1187 32),Z2336,Z3613⟩,⟨(R u79 Z550 79),(R u32 Z1501 32),Z2486,Z3924⟩,⟨(R u79 Z804 79),(R u100 Z1851 100),(R Z2802 u120 120),Z4034⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1048 21),Z2117,Z3319⟩,⟨Z400,(R u57 Z1239 57),Z2370,Z3670⟩,⟨(R Z614 u74 74),(R u32 Z1560 32),Z2604,Z3945⟩,⟨Z883,(R u37 Z1885 37),(R Z2856 u120 120),Z4057⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1078 21),(R (R Z2222 u105 105) u123 123),Z3424⟩,⟨(R u10 Z470 10),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2409,Z3823⟩,⟨Z687,(R u32 Z1620 32),(R u56 Z2648 56),Z3986⟩,⟨Z925,(R u37 Z1911 37),(R u122 (R u121 Z2973 121) 122),Z4102⟩⟩,⟨⟨(R u100 Z176 100),(R u21 Z1140 21),Z2268,Z3501⟩,⟨Z521,Z1434,Z2429,Z3905⟩,⟨(R u79 Z769 79),(R u100 Z1753 100),(R u100 Z2693 100),(R Z4014 u62 62)⟩,⟨Z969,(R u37 Z1969 37),(R u57 Z3118 57),(R Z4131 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R u100 Z2044 100),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z297 u69 69),(R u32 Z1193 32),Z2347,Z3641⟩,⟨(R u79 Z556 79),(R u32 Z1514 32),Z2541,Z3931⟩,⟨(R u79 Z810 79),(R u100 Z1857 100),(R u56 Z2812 56),Z4041⟩⟩,⟨⟨Z88,(R u21 (R Z1059 u5 5) 21),Z2170,Z3325⟩,⟨Z405,(R u57 Z1251 57),Z2375,Z3746⟩,⟨(R (R Z639 u5 5) u15 15),(R Z1579 u15 15),(R (R Z2615 u59 59) u179 179),Z3952⟩,⟨Z898,(R u101 Z1891 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4062⟩⟩,⟨⟨Z139,(R u21 Z1085 21),(R u100 Z2254 100),Z3430⟩,⟨(R u10 Z474 10),Z1373,Z2414,Z3866⟩,⟨(R Z718 u74 74),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u56 Z2654 56),Z3997⟩,⟨Z936,(R Z1931 u166 166),(R u122 (R u121 Z2977 121) 122),Z4117⟩⟩,⟨⟨Z181,(R u21 Z1144 21),(R u37 Z2278 37),Z3519⟩,⟨(R Z533 u15 15),(R Z1443 u96 96),Z2444,Z3910⟩,⟨(R u79 Z774 79),Z1765,(R u37 (R u21 Z2716 21) 37),Z4018⟩,⟨Z979,(R u101 Z1986 101),(R u122 Z3197 122),Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4160,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1033,Z2052,Z3296⟩,⟨(R u79 Z346 79),(R u32 Z1199 32),Z2358,Z3647⟩,⟨(R u10 Z566 10),Z1543,Z2560,Z3935⟩,⟨Z818,(R u100 Z1867 100),Z2823,Z4045⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1065 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3351⟩,⟨(R u65 Z443 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2387,Z3756⟩,⟨(R u79 Z647 79),(R u79 Z1596 79),Z2639,Z3958⟩,⟨Z903,(R u101 Z1898 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4084⟩⟩,⟨⟨Z155,(R u85 Z1108 85),(R u100 Z2258 100),Z3475⟩,⟨(R u10 Z478 10),(R (R Z1391 u89 89) u123 123),(R u79 Z2418 79),Z3871⟩,⟨(R u79 Z751 79),Z1712,Z2662,Z4002⟩,⟨Z945,(R u101 Z1937 101),(R u122 (R u121 Z2981 121) 122),(R Z4122 u62 62)⟩⟩,⟨⟨(R u100 Z185 100),(R u85 Z1166 85),(R Z2299 u173 173),Z3525⟩,⟨Z541,(R u21 Z1456 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3915⟩,⟨(R u32 Z789 32),(R (R Z1788 u33 33) u36 36),(R u101 (R u85 Z2742 85) 101),Z4025⟩,⟨Z985,(R u101 Z1998 101),Z3225,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4146 u62 62),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1011 u28 28) u148 148),Z2020,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z272 u5 5),(R u85 Z1171 85),Z2329,Z3602⟩,⟨Z546,(R u85 Z1481 85),Z2483,Z3921⟩,⟨(R u32 Z796 32),(R u100 Z1801 100),(R Z2778 u62 62),Z4031⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),Z1041,(R u57 Z2074 57),(R (R Z3316 u96 96) u120 120)⟩,⟨(R Z378 u136 136),Z1220,Z2367,Z3665⟩,⟨Z601,(R u32 Z1554 32),(R (R Z2567 u58 58) u178 178),Z3942⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),Z2852,Z4054⟩⟩,⟨⟨(R u65 Z117 65),(R u85 (R Z1075 u69 69) 85),(R (R Z2219 u105 105) u123 123),Z3412⟩,⟨(R u10 Z465 10),Z1353,(R Z2404 u15 15),Z3816⟩,⟨(R u10 Z677 10),(R u32 Z1608 32),(R Z2645 u123 123),Z3983⟩,⟨Z922,(R u37 Z1907 37),(R u57 Z2927 57),Z4094⟩⟩,⟨⟨Z173,(R u21 Z1130 21),(R u100 Z2264 100),Z3495⟩,⟨Z515,Z1428,(R u79 Z2426 79),Z3900⟩,⟨(R u79 Z763 79),(R u100 Z1749 100),(R u100 Z2683 100),Z4011⟩,⟨Z959,(R u37 Z1959 37),Z3095,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4151,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1016,(R u56 Z2031 56),Z3247⟩,⟨Z290,Z1188,Z2340,Z3632⟩,⟨(R u79 Z551 79),(R u32 Z1503 32),Z2487,Z3927⟩,⟨(R u79 Z805 79),(R u100 Z1852 100),(R Z2803 u120 120),Z4037⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1052 21),(R u10 Z2135 10),Z3321⟩,⟨Z401,(R u57 Z1242 57),Z2371,Z3689⟩,⟨(R Z615 u74 74),(R u32 Z1562 32),Z2606,Z3948⟩,⟨Z894,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2862 56),Z4058⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1080 21),Z2250,Z3425⟩,⟨(R u10 Z471 10),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2411,Z3824⟩,⟨(R u10 Z690 10),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2649,Z3992⟩,⟨Z926,(R u37 Z1912 37),(R u122 (R u121 Z2974 121) 122),Z4114⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1141 21),(R u100 Z2269 100),Z3505⟩,⟨Z522,Z1436,Z2435,Z3907⟩,⟨(R u79 Z771 79),(R u100 Z1754 100),(R Z2695 u120 120),Z4015⟩,⟨Z970,(R u37 Z1970 37),(R u57 Z3124 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4157,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1023,Z2046,(R Z3261 u125 125)⟩,⟨(R u79 Z331 79),Z1194,(R Z2353 u62 62),Z3642⟩,⟨(R u79 Z557 79),(R Z1525 u62 62),Z2547,Z3932⟩,⟨(R u79 Z812 79),(R u100 Z1861 100),(R u56 Z2813 56),Z4042⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1060 85),Z2185,Z3326⟩,⟨Z406,Z1256,Z2382,Z3749⟩,⟨(R (R Z640 u5 5) u15 15),(R u79 Z1591 79),(R (R Z2616 u59 59) u179 179),Z3953⟩,⟨Z899,(R u101 Z1894 101),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4063 u62 62)⟩⟩,⟨⟨Z141,(R Z1102 u150 150),Z2255,Z3445⟩,⟨(R u10 Z475 10),(R Z1388 u89 89),(R u79 Z2415 79),Z3867⟩,⟨(R Z719 u74 74),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2656,Z3998⟩,⟨Z941,(R u101 Z1932 101),(R u122 (R u121 Z2978 121) 122),Z4118⟩⟩,⟨⟨(R u100 Z182 100),(R Z1154 u151 151),(R u37 Z2281 37),Z3521⟩,⟨(R Z534 u15 15),(R Z1446 u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u79 Z775 79),Z1782,(R u37 (R u21 Z2719 21) 37),Z4021⟩,⟨Z980,(R u101 Z1987 101),Z3200,Z4136⟩⟩⟩,⟨⟨⟨⟨Z35,Z4161,Z35,Z35⟩,Z1034,(R u100 Z2055 100),Z3302⟩,⟨(R Z349 u69 69),(R u56 (R u32 Z1200 32) 56),Z2359,Z3649⟩,⟨(R u10 Z567 10),Z1545,(R (R Z2562 u58 58) u178 178),Z3937⟩,⟨Z821,(R u100 Z1868 100),Z2824,Z4047⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1066 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3352⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z1325,Z2388,Z3757⟩,⟨(R u79 Z648 79),Z1597,(R (R Z2641 u113 113) u123 123),(R Z3959 u62 62)⟩,⟨Z906,(R u101 Z1901 101),(R u57 Z2923 57),Z4086⟩⟩,⟨⟨Z158,(R u85 Z1109 85),Z2259,Z3488⟩,⟨(R u10 Z479 10),(R (R Z1393 u89 89) u123 123),Z2420,Z3872⟩,⟨(R u79 Z756 79),Z1729,(R u56 Z2665 56),Z4004⟩,⟨Z946,(R u101 Z1939 101),(R u122 (R u121 Z2982 121) 122),Z4123⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1167 85),(R u101 Z2304 101),Z3555⟩,⟨Z542,(R u21 Z1458 21),Z2473,(R Z3916 u62 62)⟩,⟨(R u32 Z791 32),(R u100 Z1796 100),Z2753,Z4026⟩,⟨Z988,(R u101 Z2000 101),Z3226,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4147,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R (R Z1013 u28 28) u148 148),(R u56 Z2025 56),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z284,Z1180,Z2330,Z3604⟩,⟨Z547,(R (R Z1496 u89 89) u125 125),Z2484,Z3922⟩,⟨(R u32 Z797 32),Z1811,Z2796,(R Z4032 u62 62)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1044 21),(R u57 Z2076 57),Z3317⟩,⟨Z395,(R (R Z1230 u96 96) u120 120),Z2368,Z3666⟩,⟨(R Z612 u74 74),(R u32 Z1557 32),(R Z2590 u113 113),Z3943⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1879 37),(R Z2853 u120 120),Z4055⟩⟩,⟨⟨(R u65 Z118 65),Z1076,(R (R Z2220 u105 105) u123 123),Z3415⟩,⟨(R u10 Z466 10),Z1358,(R Z2406 u15 15),Z3817⟩,⟨(R u10 Z683 10),(R u32 Z1609 32),(R (R Z2646 u113 113) u123 123),Z3984⟩,⟨Z923,(R u37 Z1908 37),(R u57 Z2928 57),Z4098⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1131 21),(R u100 Z2266 100),Z3496⟩,⟨Z516,Z1429,(R u79 Z2427 79),Z3901⟩,⟨(R u79 Z764 79),(R u100 Z1750 100),(R u100 Z2687 100),Z4012⟩,⟨Z962,(R u37 Z1960 37),(R Z3103 u123 123),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4152 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1020,(R Z2033 u36 36),(R (R Z3258 u123 123) u125 125)⟩,⟨Z291,(R u56 Z1189 56),Z2342,Z3635⟩,⟨Z554,(R u32 Z1511 32),(R u57 Z2490 57),Z3929⟩,⟨(R u79 Z807 79),(R u100 Z1853 100),Z2806,Z4039⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1053 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3322⟩,⟨Z402,(R u57 Z1245 57),Z2373,Z3696⟩,⟨Z616,Z1566,Z2610,Z3950⟩,⟨Z896,(R u101 Z1889 101),(R u56 Z2863 56),Z4059⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1081 21),(R u100 Z2251 100),Z3427⟩,⟨(R u10 Z472 10),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3825⟩,⟨(R Z695 u142 142),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2651,Z3995⟩,⟨Z931,(R u37 Z1913 37),(R u122 (R u121 Z2975 121) 122),Z4115⟩⟩,⟨⟨Z178,(R u21 Z1142 21),Z2272,Z3506⟩,⟨Z528,Z1440,Z2437,Z3908⟩,⟨(R u79 Z772 79),Z1756,Z2700,Z4016⟩,⟨Z971,(R u37 Z1972 37),(R Z3129 u62 62),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4158 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1024,(R u100 Z2048 100),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u79 Z334 79),(R u32 Z1196 32),(R Z2354 u62 62),Z3644⟩,⟨Z558,Z1532,Z2551,Z3933⟩,⟨Z814,(R u100 Z1865 100),(R u56 Z2814 56),Z4043⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1062 85),Z2188,Z3327⟩,⟨(R u10 (R u1 Z408 1) 10),Z1288,Z2383,Z3752⟩,⟨(R (R Z644 u5 5) u15 15),Z1592,(R (R Z2618 u59 59) u179 179),Z3954⟩,⟨Z900,(R u101 Z1895 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4064⟩⟩,⟨⟨Z146,(R u85 Z1103 85),Z2256,Z3469⟩,⟨(R u10 Z476 10),(R (R Z1389 u89 89) u123 123),Z2416,Z3868⟩,⟨(R Z720 u74 74),(R u101 (R u65 Z1692 65) 101),(R u56 Z2658 56),Z3999⟩,⟨Z943,(R u101 Z1933 101),(R u122 (R u121 Z2979 121) 122),Z4119⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1156 85),(R u37 Z2284 37),Z3522⟩,⟨(R Z538 u15 15),(R u21 Z1449 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3912⟩,⟨(R u79 Z776 79),Z1785,(R u37 (R u21 Z2720 21) 37),Z4023⟩,⟨Z982,(R u101 Z1996 101),(R Z3208 u125 125),Z4138⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4165 u62 62),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1038,(R Z2061 u120 120),(R (R Z3312 u96 96) u120 120)⟩,⟨Z353,(R u56 Z1201 56),Z2362,Z3651⟩,⟨(R u10 Z576 10),Z1546,(R (R Z2563 u58 58) u178 178),(R Z3938 u62 62)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1869 100),Z2832,(R Z4048 u62 62)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1068 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3372⟩,⟨(R u10 Z460 10),(R (R Z1335 u74 74) u89 89),Z2390,Z3767⟩,⟨Z651,(R u79 Z1598 79),(R (R Z2642 u113 113) u123 123),Z3960⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z4088⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1110 85),(R u100 Z2260 100),Z3489⟩,⟨(R u10 Z480 10),Z1422,(R u79 Z2421 79),Z3895⟩,⟨(R u79 Z757 79),Z1732,(R u100 Z2676 100),Z4005⟩,⟨Z954,(R u101 Z1941 101),(R u122 Z2998 122),Z4124⟩⟩,⟨⟨(R u100 Z187 100),(R u85 Z1168 85),(R u101 Z2311 101),Z3557⟩,⟨(R u79 Z543 79),(R u21 Z1462 21),Z2475,Z3917⟩,⟨(R u32 Z793 32),(R u100 Z1797 100),(R u56 Z2765 56),Z4027⟩,⟨Z989,Z2009,Z3227,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4148,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1014 u28 28) u148 148),Z2026,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z287,Z1182,Z2333,Z3610⟩,⟨Z548,Z1500,Z2485,Z3923⟩,⟨(R Z799 u15 15),(R u100 Z1849 100),Z2799,Z4033⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1046 21),(R u57 Z2080 57),Z3318⟩,⟨Z399,(R (R Z1232 u96 96) u120 120),Z2369,Z3668⟩,⟨(R Z613 u74 74),(R u32 Z1558 32),Z2594,Z3944⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1880 37),(R Z2855 u120 120),Z4056⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1077 21),(R Z2221 u123 123),Z3420⟩,⟨(R u10 Z469 10),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2408 u15 15),Z3822⟩,⟨(R u10 Z684 10),(R u32 Z1614 32),Z2647,Z3985⟩,⟨Z924,(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4100 u62 62)⟩⟩,⟨⟨Z175,(R u21 Z1133 21),(R u100 Z2267 100),Z3500⟩,⟨Z520,Z1430,(R u79 Z2428 79),Z3902⟩,⟨(R u79 Z765 79),(R u100 Z1751 100),(R u100 Z2689 100),(R Z4013 u62 62)⟩,⟨Z967,(R u37 Z1961 37),(R u57 Z3117 57),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,(R u100 Z2042 100),(R (R Z3259 u123 123) u125 125)⟩,⟨Z293,(R u56 (R u32 Z1191 32) 56),Z2344,Z3639⟩,⟨(R u79 Z555 79),(R u32 Z1512 32),(R Z2511 u33 33),Z3930⟩,⟨(R u79 Z808 79),(R u100 Z1855 100),(R u56 Z2811 56),Z4040⟩⟩,⟨⟨(R Z87 u74 74),(R u21 Z1057 21),(R (R Z2165 u74 74) u105 105),Z3323⟩,⟨Z404,(R u57 Z1248 57),Z2374,Z3742⟩,⟨(R Z617 u74 74),Z1571,Z2613,Z3951⟩,⟨Z897,(R u101 Z1890 101),(R u56 Z2869 56),Z4060⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1083 21),Z2253,Z3428⟩,⟨(R u10 Z473 10),Z1372,Z2413,Z3854⟩,⟨Z706,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u56 Z2652 56),Z3996⟩,⟨Z934,(R u37 Z1914 37),(R u122 (R u121 Z2976 121) 122),Z4116⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1143 21),Z2276,Z3517⟩,⟨Z532,(R Z1442 u96 96),Z2439,Z3909⟩,⟨(R u79 Z773 79),Z1763,(R u37 (R u21 Z2710 21) 37),Z4017⟩,⟨Z972,(R u101 Z1985 101),(R u122 Z3196 122),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4159 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,(R u100 Z2050 100),Z3293⟩,⟨(R u79 Z335 79),(R u56 (R u32 Z1197 32) 56),Z2356,Z3645⟩,⟨Z565,Z1536,Z2557,Z3934⟩,⟨Z816,(R u100 Z1866 100),(R u56 Z2815 56),Z4044⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1064 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u10 (R u1 Z414 1) 10),(R u10 Z1305 10),Z2385,Z3754⟩,⟨(R u79 Z645 79),(R u79 Z1595 79),(R (R Z2619 u59 59) u179 179),Z3956⟩,⟨Z901,(R u101 Z1896 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4082⟩⟩,⟨⟨Z149,(R u85 Z1106 85),(R u100 Z2257 100),Z3471⟩,⟨(R u10 Z477 10),(R (R Z1390 u89 89) u123 123),(R u79 Z2417 79),Z3870⟩,⟨(R Z723 u74 74),(R u101 (R u65 Z1698 65) 101),(R u56 Z2660 56),Z4000⟩,⟨Z944,(R u101 Z1936 101),(R u122 (R u121 Z2980 121) 122),Z4121⟩⟩,⟨⟨Z184,(R u85 Z1158 85),(R u37 Z2290 37),Z3524⟩,⟨(R u79 Z539 79),(R u21 Z1452 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3913⟩,⟨Z777,(R (R Z1787 u33 33) u36 36),(R u101 (R u85 Z2736 85) 101),Z4024⟩,⟨Z983,(R u101 Z1997 101),Z3211,(R Z4139 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4166,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1039,(R u57 Z2067 57),(R (R Z3314 u96 96) u120 120)⟩,⟨(R Z374 u136 136),(R u56 (R u32 Z1202 32) 56),Z2365,Z3661⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1548 u96 96),(R (R Z2565 u58 58) u178 178),Z3939⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1870 100),Z2849,Z4049⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1069 85),(R (R Z2217 u105 105) u123 123),Z3375⟩,⟨(R u10 Z462 10),Z1341,Z2394,Z3773⟩,⟨(R Z669 u69 69),(R u79 Z1599 79),(R Z2643 u113 113),Z3981⟩,⟨Z920,Z1905,(R u57 Z2925 57),Z4090⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1112 85),Z2262,Z3491⟩,⟨(R u10 Z481 10),Z1423,(R u79 Z2424 79),Z3896⟩,⟨(R u79 Z759 79),(R (R Z1734 u33 33) u36 36),Z2677,Z4007⟩,⟨Z956,Z1957,Z3052,Z4125⟩⟩,⟨⟨(R Z268 u5 5),(R u85 Z1169 85),(R u101 Z2317 101),Z3559⟩,⟨(R u79 Z544 79),(R Z1470 u157 157),Z2481,Z3918⟩,⟨(R u32 Z794 32),(R u100 Z1799 100),(R u56 Z2766 56),Z4028⟩,⟨Z990,Z2011,Z3231,Z4143⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
