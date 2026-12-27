import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047715966) (lf 57349) (lf 57349)) (lf 792726454291169416) (lf 1712333) (lf 3227907)) (node (lf 95118293082253) (lf 11879653521) (lf 12839366271999003951132) (lf 3293511)) (node (lf 12282159251) (lf 4228341815) (lf 59930162274341) (lf 123155772080156)) (node (lf 123705863938193) (lf 118761216049288) (lf 17248936145) (lf 139650191573046))) (node (node (lf 873787397950718084) (lf 1925307) (lf 46734814781461) (lf 3293455)) (node (lf 2951623176328392572936) (lf 12685090997) (lf 1826911) (lf 3277149)) (node (lf 2147647496) (lf 4228358177) (lf 495453140528414758) (lf 14362632278)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 2072825) (lf 16644595832))) (node (node (lf 13221798021) (lf 15906218149) (lf 122060287959190) (lf 3227943)) (node (lf 10403111059) (lf 136901614297257) (lf 15101321431) (lf 3244399)) (node (lf 103914386186381) (lf 55531042086981) (lf 876643) (lf 117659019165736)) (node (lf 56628540203047) (lf 15906480325) (lf 13946306040904549089338) (lf 126458199326806))) (node (node (lf 7305658333200028598407) (lf 11745419407) (lf 8255152219) (lf 3277107)) (node (lf 99516339626131) (lf 4094124085) (lf 53332622934048) (lf 123154966773776)) (node (lf 999903581619536014) (lf 12027736550504384708614) (lf 139104127393965) (lf 126455917625396)) (node (lf 22542605918217) (lf 13893165199) (lf 140754603065534) (lf 136354743648356)))) (node (node (node (lf 548871) (lf 385069) (lf 14027432081) (lf 3318163)) (node (lf 112711552966797) (lf 3557187603) (lf 139103053766869) (lf 3244363)) (node (lf 14429642887) (lf 8523341871) (lf 486444291670442020) (lf 136349911810076)) (node (lf 811043) (lf 876621) (lf 140753462198448) (lf 14362894422))) (node (node (lf 1409392645) (lf 4094042157) (lf 46734747664404) (lf 3162391)) (node (lf 7674566190327676371080) (lf 34088551858214) (lf 69825498701911) (lf 3244383)) (node (lf 1270064576834265106) (lf 4161241136) (lf 15973802182) (lf 15436374118)) (node (lf 125905692598437) (lf 1679437) (lf 2072805) (lf 17047249022))) (node (node (lf 4764803079) (lf 4228259887) (lf 123709622509781) (lf 3162411)) (node (lf 3556941843) (lf 4228358203) (lf 140202699612375) (lf 3252619)) (node (lf 8117414157133615939724) (lf 14295867589) (lf 1941613) (lf 11275165736)) (node (lf 88859811120682653817520134) (lf 5436465223) (lf 1153060608667254972) (lf 16913186902))) (node (node (lf 1140924421) (lf 1450033) (lf 122060556427418) (lf 3277117)) (node (lf 117110136348821) (lf 4094074909) (lf 123710025113761) (lf 15771762704)) (node (lf 270365) (lf 14430036103) (lf 69826438291503) (lf 16912908340)) (node (lf 468400752277372964) (lf 53331750412305) (lf 140203706269886) (lf 15772467302)))) (node (node (node (lf 1204357) (lf 876603) (lf 15101206673) (lf 3211529)) (node (lf 9731956871) (lf 1482805) (lf 139103322218709) (lf 3178833)) (node (lf 2214780949) (lf 12819325111) (lf 1892455) (lf 12080021539)) (node (lf 29140078370853) (lf 745539) (lf 140753327751344) (lf 15302418532))) (node (node (lf 4630683653) (lf 7315234853) (lf 52232641372183) (lf 3326235)) (node (lf 1204243) (lf 101717107859607) (lf 12913153249393756520526) (lf 3342691)) (node (lf 120407060603027) (lf 1597507) (lf 130857387475110) (lf 2064419)) (node (lf 6641602578041397330052) (lf 6241755205) (lf 1876149) (lf 126458065109076))) (node (node (lf 4765048839) (lf 7449468967) (lf 16711885015) (lf 3309867)) (node (lf 3557007381) (lf 4228341787) (lf 14967038159) (lf 85771570872336)) (node (lf 14966595727) (lf 15369543813) (lf 13429720636300764741676) (lf 139649252048936)) (node (lf 100616656707719) (lf 7449731143) (lf 69827243532351) (lf 15033262176))) (node (node (lf 9731907719) (lf 3288702993) (lf 51133398294557) (lf 3350935)) (node (lf 3691175955) (lf 103916399665309) (lf 9445746397716005126304) (lf 10940022812)) (node (lf 6509830173) (lf 8486466157489704943750) (lf 17114718439) (lf 117659958689846)) (node (lf 97318121824421) (lf 1513262256791060496) (lf 17249067233) (lf 16643981419)))) (node (node (node (lf 1335431) (lf 1925293) (lf 6107619411) (lf 3178765)) (node (lf 927837190414786694) (lf 32988906012708) (lf 139103322218653) (lf 3342673)) (node (lf 17593662603272) (lf 140200551833775) (lf 61029808365607) (lf 1335363)) (node (lf 55528088969221) (lf 1679555) (lf 811091) (lf 1925187))) (node (node (lf 11074084997) (lf 12685025453) (lf 51682885550102) (lf 3309861)) (node (lf 3422740499) (lf 101167352037526) (lf 140202833862875) (lf 3309933)) (node (lf 51131384569883) (lf 811075) (lf 66527500738601) (lf 100066832859176)) (node (lf 56628003282983) (lf 3984911095072614285324) (lf 16711884985) (lf 16913170516))) (node (node (lf 11208351879) (lf 11879702695) (lf 1117015867454570708) (lf 3309873)) (node (lf 5704687637) (lf 12685107355) (lf 1843297) (lf 100065222246416)) (node (lf 855771900466610318) (lf 56630687948871) (lf 16980484301) (lf 116560312827956)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 69827176415294) (lf 139653010145376))) (node (node (lf 11342585993) (lf 11879702697) (lf 51132995575837) (lf 3293509)) (node (lf 5838921751) (lf 139100905906333) (lf 106993846205060452603936802) (lf 10469531676)) (node (lf 6509830161) (lf 972891882010476680) (lf 17114718383) (lf 12214689846)) (node (lf 101716705222821) (lf 15101206735) (lf 1157564759124410592) (lf 17046683755))))) (node (node (node (node (lf 155653) (lf 828755251310133384) (lf 14027432081) (lf 3252619)) (node (lf 112710479126669) (lf 797232803100295312) (lf 123709890978005) (lf 3342663)) (node (lf 14429642899) (lf 8523341883) (lf 486445941139456068) (lf 125354795368476)) (node (lf 303139) (lf 647245) (lf 17248936113) (lf 14227767363))) (node (node (lf 1409359877) (lf 1053944579064430754) (lf 51132995510293) (lf 3326223)) (node (lf 2951695242168969052168) (lf 846777897163456660) (lf 53332690034775) (lf 3293533)) (node (lf 1270046982634954770) (lf 4228259873) (lf 468430992672604198) (lf 15033720928)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 2040037) (lf 2064451))) (node (node (lf 1105927) (lf 15906349229) (lf 118761685827734) (lf 3260711)) (node (lf 84672462880915) (lf 136351858475188) (lf 140202833862863) (lf 3285391)) (node (lf 6936696433977169445004) (lf 55531042021381) (lf 1007723) (lf 123156577386536)) (node (lf 56628540137479) (lf 13758931085) (lf 17249050845) (lf 14362173526))) (node (node (lf 1122313) (lf 16040452263) (lf 6376087635) (lf 3309875)) (node (lf 117108525670547) (lf 4094124061) (lf 53332622835744) (lf 125353990062096)) (node (lf 999903581216882830) (lf 14430101703) (lf 9298226494919463764140) (lf 12080472116)) (node (lf 26940786663433) (lf 16040714383) (lf 140754602934462) (lf 16913301604)))) (node (node (node (lf 548883) (lf 483373) (lf 1843409) (lf 3326211)) (node (lf 918828891648401540) (lf 3959873587) (lf 121510733455517) (lf 3260747)) (node (lf 14429905047) (lf 69823216705591) (lf 486445941139210276) (lf 16912711708)) (node (lf 1351843) (lf 647235) (lf 130857723101360) (lf 15033172035))) (node (node (lf 2483134469) (lf 7315267629) (lf 50583239688212) (lf 3277079)) (node (lf 7674638256168252850316) (lf 34088551858198) (lf 69825498701903) (lf 3293535)) (node (lf 10537361555) (lf 4161241120) (lf 15973802150) (lf 1335403)) (node (lf 99517145063557) (lf 5436448837) (lf 2072789) (lf 117661971955796))) (node (node (lf 2617368583) (lf 7449485359) (lf 14564384981) (lf 3195179)) (node (lf 5704425491) (lf 4094124083) (lf 14967070935) (lf 3187075)) (node (lf 8117414155484147122316) (lf 15369609413) (lf 1639370194860933196) (lf 15771959336)) (node (lf 88859811120685952352403462) (lf 6376005711) (lf 2089087) (lf 139652339056726))) (node (node (lf 2751537157) (lf 3288719401) (lf 1810525) (lf 3309885)) (node (lf 810733704834072708) (lf 4094009373) (lf 9445746397716005191888) (lf 136349106503696)) (node (lf 6509830173) (lf 15503777927) (lf 69826438094895) (lf 139650057355316)) (node (lf 468396903785332744) (lf 53331750395921) (lf 17249067261) (lf 136354877866086)))) (node (node (node (lf 1335429) (lf 10994736881380318609442) (lf 5839167571) (lf 3227913)) (node (lf 11745239183) (lf 33538661834789) (lf 123709890928797) (lf 3211601)) (node (lf 1543675913) (lf 140200551866551) (lf 61029942616135) (lf 12080930868)) (node (lf 55528357437477) (lf 876635) (lf 1007715) (lf 15435874371))) (node (node (lf 4630814725) (lf 7315365933) (lf 51682885648454) (lf 3178789)) (node (lf 1543675923) (lf 855785096552431766) (lf 12913288357932669026382) (lf 3178861)) (node (lf 120409073885339) (lf 565315) (lf 66527500755045) (lf 2064547)) (node (lf 8412526040113556504708) (lf 7315497029) (lf 1745077) (lf 14227955796))) (node (node (lf 10134560903) (lf 4228243471) (lf 15101272277) (lf 3326251)) (node (lf 5704491029) (lf 8254906427) (lf 17114587351) (lf 10939924496)) (node (lf 10403111055) (lf 117111747289221) (lf 16980484325) (lf 100067638165556)) (node (lf 127005875314855) (lf 7449862223) (lf 69826438225983) (lf 15772418144))) (node (node (lf 11342520455) (lf 3288670225) (lf 53332555767885) (lf 3178821)) (node (lf 5838659603) (lf 139100906021021) (lf 9445746397715736690848) (lf 92369446043676)) (node (lf 270353) (lf 14564253893) (lf 16040911055) (lf 123157516910646)) (node (lf 101716705222823) (lf 15101206735) (lf 17249050873) (lf 16644923512)))) (node (node (node (lf 1597575) (lf 1433763) (lf 5839151123) (lf 3244301)) (node (lf 1187857) (lf 32988906012692) (lf 139103053717709) (lf 3178845)) (node (lf 2147663892) (lf 17114325175) (lf 56631493189671) (lf 1597603)) (node (lf 29140078338053) (lf 1925325) (lf 811059) (lf 1597547))) (node (node (lf 13221568645) (lf 11879686285) (lf 122610110881991) (lf 3326245)) (node (lf 5570224147) (lf 104465886920854) (lf 15101321435) (lf 3342701)) (node (lf 2213753419977885646860) (lf 1614019) (lf 1925227) (lf 11274838056)) (node (lf 30239321546759) (lf 14027432133) (lf 140754200232120) (lf 139652204838996))) (node (node (lf 11208417415) (lf 12819243183) (lf 1794139) (lf 3162419)) (node (lf 46732801187861) (lf 12819325083) (lf 53332690051153) (lf 13087408144)) (node (lf 999887088542466190) (lf 56630687883271) (lf 16980484269) (lf 117659824472116)) (node (lf 8486285992611741450374) (lf 14966989007) (lf 69826371108926) (lf 126459138850916))) (node (node (lf 42333143965709) (lf 11879702673) (lf 12839366271999406669852) (lf 3342661)) (node (lf 47832446984211) (lf 851282596235411612) (lf 1876069) (lf 13087506460)) (node (lf 10805813393) (lf 114362498449544) (lf 140203773452495) (lf 15772074038)) (node (lf 101716168319113) (lf 123709085573265) (lf 3162371) (lf 17047576702))))) (node (node (node (node (lf 548869) (lf 828759099802173576) (lf 15101206733) (lf 3260675)) (node (lf 95118293049477) (lf 3691421747) (lf 139103322218715) (lf 3162443)) (node (lf 118209782145171) (lf 4228309039) (lf 486445941139456036) (lf 126454307012636)) (node (lf 319523) (lf 630851) (lf 17248690353) (lf 14228676692))) (node (node (lf 2483101701) (lf 1417261) (lf 50583239802948) (lf 3195157)) (node (lf 2951695242168969035784) (lf 1499191) (lf 69825498701915) (lf 3342685)) (node (lf 1270064574820999186) (lf 4094042145) (lf 495452590436827174) (lf 15301640227)) (node (lf 88255274414894044026257412) (lf 1925339) (lf 2040021) (lf 2064579))) (node (node (lf 1543577607) (lf 8707709976289488437388) (lf 999917878962077846) (lf 3309863)) (node (lf 1220629) (lf 136351858475176) (lf 15101321423) (lf 3309935)) (node (lf 8117288054694580748428) (lf 11953868503918561476612) (lf 1941739) (lf 125355600674856)) (node (lf 88858040197222780681601030) (lf 8707854109071898083468) (lf 141304224653533) (lf 15772336214))) (node (node (lf 1140924423) (lf 12819226767) (lf 8255168603) (lf 3178813)) (node (lf 99516339626117) (lf 33539064504349) (lf 53332488618016) (lf 126453501706256)) (node (lf 1318945) (lf 15503843527) (lf 1957999) (lf 15772057652)) (node (lf 26940786647049) (lf 8781650092566125265038) (lf 1153061708313116862) (lf 139653278580836)))) (node (node (node (lf 9518817198302440767492) (lf 876589) (lf 15101206673) (lf 3350935)) (node (lf 1215997189231337478) (lf 3691405331) (lf 139103053766813) (lf 3293515)) (node (lf 118209782145159) (lf 69823216672815) (lf 130307497435301) (lf 139648446742556)) (node (lf 1368227) (lf 745551) (lf 1153052362329948336) (lf 15033983072))) (node (node (lf 4630618117) (lf 4094009381) (lf 990910679573102740) (lf 3293463)) (node (lf 7674638256168252850312) (lf 30239925518358) (lf 69825364451415) (lf 3318163)) (node (lf 12550643867) (lf 4161142816) (lf 130857387475110) (lf 1925283)) (node (lf 125906229469349) (lf 6241787981) (lf 2072757) (lf 123159530176596))) (node (node (lf 2617434119) (lf 4228243495) (lf 15101272279) (lf 3244331)) (node (lf 46732801122323) (lf 8254890043) (lf 17114587355) (lf 3219847)) (node (lf 8117414157133615890572) (lf 13758931077) (lf 1639370194860933164) (lf 136350717116456)) (node (lf 100617059377319) (lf 7449747535) (lf 69827243663455) (lf 125359358771296))) (node (node (lf 2751602697) (lf 3288719377) (lf 53332555817045) (lf 3211583)) (node (lf 954862087049461892) (lf 33538661785629) (lf 8302034753247350751392) (lf 16912613392)) (node (lf 2214830097) (lf 127008023109831) (lf 13503516619794991923246) (lf 13087719478)) (node (lf 468400752277372936) (lf 1513254010252525584) (lf 141304359002337) (lf 16913317990)))) (node (node (node (lf 1597573) (lf 1433773) (lf 6107603027) (lf 3293449)) (node (lf 13892722831) (lf 33538661834773) (lf 139103322218701) (lf 3244369)) (node (lf 2214780937) (lf 17114325179) (lf 57731273252903) (lf 12215148598)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 1007699) (lf 15436636262))) (node (node (lf 9463472261) (lf 3984766962290204639244) (lf 51682885648406) (lf 3227941)) (node (lf 5570207763) (lf 104465954168998) (lf 12913288357382577635406) (lf 3195245)) (node (lf 981886983818403986) (lf 581699) (lf 57731273498665) (lf 17046986878)) (node (lf 1368103) (lf 7315628109) (lf 2039929) (lf 15772319828))) (node (node (lf 11208302727) (lf 7449600047) (lf 16711885013) (lf 3178801)) (node (lf 3556941829) (lf 4501284810151336230938) (lf 17114587343) (lf 92368640737296)) (node (lf 12819062927) (lf 8412670172895966150788) (lf 15906676941) (lf 12080144436)) (node (lf 127005875364007) (lf 6375989263) (lf 69827176546398) (lf 136354475212896))) (node (node (lf 9731907717) (lf 11215841098488869093392) (lf 53332555767837) (lf 3195205)) (node (lf 3691175943) (lf 103915996946589) (lf 9445746396616225063072) (lf 98966515908636)) (node (lf 6509830161) (lf 14027366537) (lf 16040911023) (lf 125356540198966)) (node (lf 97318121824393) (lf 1712335) (lf 17249050849) (lf 2064491)))) (node (node (node (lf 1335443) (lf 1532079) (lf 1744981) (lf 3293453)) (node (lf 26939175837705) (lf 29140413874196) (lf 121510330736797) (lf 3195229)) (node (lf 1476558856) (lf 17114325167) (lf 61029808136231) (lf 14227767331)) (node (lf 55528894341157) (lf 1695939) (lf 679987) (lf 1925315))) (node (node (lf 11074117765) (lf 15906250925) (lf 122060287959238) (lf 3162407)) (node (lf 3025491222364862709779) (lf 101717107974313) (lf 123710025162959) (lf 3162479)) (node (lf 3394471143134332092428) (lf 1630403) (lf 893035) (lf 13087604776)) (node (lf 56628540153895) (lf 14832771277) (lf 8523833435) (lf 123159664394326))) (node (node (lf 13355901063) (lf 16040468655) (lf 6376104027) (lf 3195187)) (node (lf 46732801122309) (lf 104466222637210) (lf 53332690051105) (lf 116557896908816)) (node (lf 999903581619568790) (lf 12027664488512300269574) (lf 15906480301) (lf 123157382692916)) (node (lf 1384489) (lf 16040730831) (lf 141304358887647) (lf 15301697636))) (node (node (lf 9887797121270329483268) (lf 11879686313) (lf 12839366271999406604316) (lf 3211591)) (node (lf 47832446984199) (lf 1135011022429913260) (lf 55531981545509) (lf 116558702215196)) (node (lf 15100813469) (lf 118760544960648) (lf 140203773452463) (lf 136351656640566)) (node (lf 101716705222793) (lf 14027448465) (lf 3187075) (lf 16913465464))))) (node (node (node (node (lf 155655) (lf 828759099802157192) (lf 123709085556881) (lf 3293443)) (node (lf 112710479093893) (lf 3959857203) (lf 123709890977949) (lf 3195211)) (node (lf 12282159239) (lf 8523341879) (lf 468429893160960036) (lf 15771861020)) (node (lf 417827) (lf 745549) (lf 140753462198480) (lf 14362001475))) (node (node (lf 4630585349) (lf 3288703013) (lf 50583239802900) (lf 3277077)) (node (lf 6493974569610265067656) (lf 34638307581975) (lf 53332690001999) (lf 3211615)) (node (lf 1270064576834273307) (lf 34088887386144) (lf 131407143297191) (lf 15302156388)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 2039989) (lf 17046683715))) (node (node (lf 2617319431) (lf 3288719399) (lf 122060220711062) (lf 3326247)) (node (lf 1946329107) (lf 136351858458792) (lf 17114603743) (lf 3342703)) (node (lf 8117414157133615939732) (lf 11953940561512599404548) (lf 1958123) (lf 126455112319016)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 16980484317) (lf 136353804124246))) (node (node (lf 2751537159) (lf 16040583343) (lf 4501428942933745877018) (lf 3244349)) (node (lf 117108525670533) (lf 4094074925) (lf 123710025212065) (lf 9664552976)) (node (lf 2214830097) (lf 15503909063) (lf 69826438291535) (lf 136351522422836)) (node (lf 216195324652584968) (lf 1712209) (lf 1153061708313116862) (lf 15435915366)))) (node (node (node (lf 1106053) (lf 876591) (lf 1712273) (lf 3178761)) (node (lf 1216014783430647814) (lf 92484965266054652776169490) (lf 123709890928845) (lf 3342667)) (node (lf 963870385950048390) (lf 11732696719070832541742) (lf 129757741613220) (lf 11275624488)) (node (lf 1351717) (lf 876623) (lf 140753461969072) (lf 15301640259))) (node (node (lf 2483200005) (lf 3020201997) (lf 1761367) (lf 3244315)) (node (lf 7674638256168252833928) (lf 34088551759894) (lf 69825364418639) (lf 3342687)) (node (lf 14698127515) (lf 4026925088) (lf 15503769766) (lf 16644333688)) (node (lf 99517413499013) (lf 7315529805) (lf 1876181) (lf 125358553464916))) (node (node (lf 4764917767) (lf 3154436111) (lf 136904298930391) (lf 3260715)) (node (lf 1946329093) (lf 4228341811) (lf 140202699579599) (lf 3342715)) (node (lf 10805797015) (lf 14295801989) (lf 1639370194860736556) (lf 16912810024)) (node (lf 127005338443943) (lf 6375989319) (lf 69827243663423) (lf 126458870415456))) (node (node (lf 9740061023700435124228) (lf 3288703017) (lf 53332555816989) (lf 3277119)) (node (lf 1237015) (lf 11658617006051033448476) (lf 9445746397716005191840) (lf 139647641436176)) (node (lf 53328528777233) (lf 127008023044231) (lf 13503584176538449985582) (lf 116560447045686)) (node (lf 468400752277356552) (lf 1513262256791076880) (lf 17249067257) (lf 139653412798566)))) (node (node (node (lf 1204359) (lf 1417379) (lf 5704933395) (lf 3326217)) (node (lf 13892968591) (lf 33538661720085) (lf 123709890863261) (lf 3293521)) (node (lf 2214764553) (lf 12819292335) (lf 61029808365639) (lf 548899)) (node (lf 55528894308389) (lf 1695949) (lf 1007667) (lf 876611))) (node (node (lf 10000343173) (lf 11879686309) (lf 47834259308566) (lf 3260709)) (node (lf 1812127763) (lf 104465954168982) (lf 123710025195735) (lf 3244397)) (node (lf 1286173) (lf 680003) (lf 66527500754985) (lf 98967321215016)) (node (lf 30239724216359) (lf 6241755149) (lf 17249018073) (lf 136353669906516))) (node (node (lf 13355786375) (lf 4058562945784431820814) (lf 16711950553) (lf 3211569)) (node (lf 5704425477) (lf 12819341499) (lf 9371954918371161194702) (lf 98965710602256)) (node (lf 14966513807) (lf 1630279) (lf 15906676909) (lf 13087703092)) (node (lf 127005875298439) (lf 4058707078566841466894) (lf 69827176546366) (lf 16913268832))) (node (node (lf 11342520453) (lf 97318524493969) (lf 53332555702301) (lf 3227973)) (node (lf 5838659591) (lf 139100905971869) (lf 6913040483) (lf 100066027552796)) (node (lf 794657) (lf 118761216065732) (lf 17114718415) (lf 126456051843126)) (node (lf 101716168335497) (lf 14027448465) (lf 17249018081) (lf 2064619)))) (node (node (node (lf 1597587) (lf 1925295) (lf 51132995625029) (lf 3326221)) (node (lf 44533509398537) (lf 32988905898004) (lf 139103053652125) (lf 3244381)) (node (lf 2147663880) (lf 4228358193) (lf 495453140528414790) (lf 14228414548)) (node (lf 55528894275589) (lf 1794255) (lf 67076786634802) (lf 16643981379))) (node (node (lf 13221601413) (lf 11611185293) (lf 999917878962077846) (lf 3211559)) (node (lf 10134659219) (lf 136901614297269) (lf 140202833862871) (lf 3211631)) (node (lf 86322065875085) (lf 1613893) (lf 909419) (lf 116559507521576)) (node (lf 56627600613383) (lf 14832738501) (lf 8523833403) (lf 125358687682646))) (node (node (lf 13356032135) (lf 12819226791) (lf 6241869907) (lf 3227955)) (node (lf 83418980840616371454885892) (lf 1548349) (lf 53332622934096) (lf 117657408552976)) (node (lf 999903581619568782) (lf 12027736546106338197510) (lf 139104127590605) (lf 125356405981236)) (node (lf 26940786663461) (lf 16040714439) (lf 140754603065566) (lf 15772450916))) (node (node (lf 86321394720901) (lf 11879686289) (lf 12839352759550854397980) (lf 3227975)) (node (lf 10256777044238822162438) (lf 1564735) (lf 57731139018789) (lf 117658213859356)) (node (lf 15100813457) (lf 118761216065672) (lf 9372022478413690945710) (lf 16912924726)) (node (lf 828759099802173604) (lf 15101206733) (lf 3195139) (lf 139654620758136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8a2e0c5430b81 0x6be07281af05ea 0x200e07281ab0545 0x1762402c4130869) (w 0x16cc1aa48078b2a 0x36414d48098b62 0x10f2406c2851017 0x36408d480f899e)) (q (w 0xf0c1df814a9023 0x178413182ba8297 0xbcc17c82230632 0x6dc15448138b92) (w 0x19340d18213061a 0x18042fe86030c66 0x46a40ac00d0bf6 0x165c155481781f2))) (q (q (w 0x131425d83a69033 0x20762ce84349037 0x109a40fc2850555 0x3840a148218826) (w 0xd8c21f48238256 0x34414d4825897a 0x1b0c321482785d2 0x169c2d687fc8c87)) (q (w 0x20ae27b851e9053 0x182416c6cd0d0d 0xc6c159482f86d2 0x20ce18d82b69063) (w 0x110a41ac3670a5d 0x1304220483786ce 0x20ee2ca85d49073 0x1762222c3690889)))) (q (q (q (w 0x14cc3e6483d860e 0x94c12782a8907f 0x94e1a4842c849f 0x1da2420c2850539) (w 0x1722421c5a70b42 0x182431648458aa6 0x16842d587b68c13 0x211e2d587588c5b)) (q (w 0x1ab434648498b5a 0x212e10983950ca2 0x21362d685a10ecd 0xada427c3690041) (w 0x1834329485185fe 0x166c28346538426 0xdf41dd837e90a7 0x1cbc3d0802090ab))) (q (q (w 0x215e2ac85c88f43 0x38c2164859893e 0x138a42dc349093a 0xc4c111485d8952) (w 0x213e19e884e8627 0x10a242fc5490b91 0x16f42ec48618826 0x219624a84ea90c7)) (q (w 0x84a433c59d0851 0xf7c2bf46518ca2 0x21ae1e0858690d3 0x1642098c13108d1) (w 0x10d2436c55b04fa 0xa1414d486f900e 0x21ce0cb829e90e3 0xe0243ac3070551))))) (q (q (q (q (w 0xa6a43bc3490802 0x165c41e48798b3a 0x1b24300487b90ea 0x21fe006864d10fb) (w 0xe54006887d0d11 0x2206142829890fb 0x10ca441c6c90d11 0x5e427248858952)) (q (w 0x2226183832c910f 0x222e097848d08d1 0xaa2446c59b0551 0xbe4111488f850a) (w 0x65c28342f385e6 0x182e306860a9123 0x183621285990a05 0x223a449c19703d1))) (q (q (w 0x16642144895860e 0x11d406d8426912f 0x226e1ab88849133 0x109a44ec17709c1) (w 0x15741d3489f81b2 0xcf42c7858907b2 0x163c11e858687b3 0x158e2c38563047b)) (q (w 0x228625480f90871 0x1bd2451c4cb0881 0x180400648a581a6 0x167421346018c06) (w 0x5dc0904603853a 0x22a6096815c914f 0x1b1a455c4131109 0x3bc08d48ad8ca6)))) (q (q (q (w 0x22c60e78222915f 0x84a459c0d91081 0x165c14d487f90fe 0x19363268212916b) (w 0x88a344c6890729 0x2002178c2f505e2 0x11a245bc5ef0be6 0x22ee26688b9825e)) (q (w 0x2ba45ec4750855 0x36414e48bf82f6 0x229606c88a49183 0xada461c12d05b9) (w 0x165c2ec48c5857e 0x1092464c875118f 0x17ec00648cb88e6 0x65c3f145fb8bfa))) (q (q (w 0x47a2fec5a31086 0x3e421b48cd82ee 0x234623a8426919f 0x179a469c4751041) (w 0x22142508801116e 0xc6c29383570866 0x1dfc20988851002 0xd5c06c8177102e)) (q (w 0x235623a84e08bcf 0xd9c3e485e71085 0x235e07784388bcf 0x2366250831b0bd1) (w 0x109a46dc413119d 0x61c46048dd81a6 0x13342f448df8306 0x238e07a811e91c3)))))) (q (q (q (q (q (w 0x10da2f3c5a10bcd 0xc0c45648e58826 0x17542ec82550ada 0x239e14282ac915b) (w 0x23a621b859d0559 0x179c475c5a10f71 0x23b606a81208bcf 0x2aa477c0f911d1)) (q (w 0x16942f348f184fe 0x23ce09580c28bcf 0x36c46948f581c6 0xe5441686a691a7) (w 0xbf225ac4b5105b 0x9cc19742d985b2 0x23de26385de85fb 0xa7a47cc4d30bbd))) (q (q (w 0x200247dc19701b2 0x130427648fd8b42 0x240619f842c91ff 0x240e14e859b0a09) (w 0x10f2482c0d30ded 0x12dc21e4907897a 0x242e08284429213 0x19d2486c4c70bc5)) (q (w 0x17c15c46758d9a 0x63c151490f80ba 0x159c2b4884a9223 0x24562cc85229227) (w 0x125448bc3ff09e9 0x1d5c3b2881a9233 0x246e1fc84f29037 0x13ca48ec4c109e5)))) (q (q (q (w 0xad248fc3f9097a 0x245421b492183aa 0x248e19f83c4922b 0xa8a492c4490881) (w 0x2442493c0370072 0x15c2974911818a 0x182e305800c80af 0x582494c0550571)) (q (w 0x244056492b8126 0xc4e18c8312925b 0x1482497c40b0b21 0x12fc220493189ee) (w 0x24d62b285e89267 0x148a49bc411015d 0x2541f2493989ee 0x24f6205837e9277))) (q (q (w 0x24fe02a8059014d 0x24f24a0c4570b75 0x220c33b494386d6 0x178a441c347072a) (w 0x15fa4a2c223062a 0xcf41b8457f8a8e 0xd5619d835486e3 0x2092404c33b1011)) (q (w 0x6340ec4825889a 0x76e0c681da83b3 0x6ca0d8c18b0361 0x151c43441b38316) (w 0x17f62d085fc90d3 0x152a4a0c5f71281 0x14f42a8454b8a7a 0x153e29e854e8aa3))))) (q (q (q (q (w 0x7222a6c53d0a99 0x6140e241c9830a 0x72e0c281ca838b 0xa3a0e3c185038d) (w 0xccc1a34187830e 0xd1e19a835c851f 0xd7a1aec33506c1 0x60c0d0435f866a)) (q (w 0xd8629f856e8343 0x15b21a2c3330689 0x150427c456d8a7e 0x68e0c181a289f3) (w 0xf620d2c1830349 0x14fc48943d98432 0x20560c188148adf 0x32303c6070019))) (q (q (w 0x181400645ff8bfe 0x18163248212801b 0x84a324c64b0425 0x197c0c342138c9e) (w 0x193e33081868c97 0x61a32ec65d030d 0x196c0c3465f8cc6 0x196e3428394830f)) (q (w 0xe52330c6870729 0x1a341ca46638d16 0xe5634783948d0b 0x170227cc6b109f1) (w 0x1b2c31445c18d9e 0x18f6365863c8c53 0x1812343c6cb0d79 0x1b2c0c346058d96)))) (q (q (q (w 0x196e365865a830f 0x1a72312c6cd0c49 0x1b3435a468b8d9a 0x17fe36685fe8d1b) (w 0x1972324c6cd0c91 0x1b34330465d8d9a 0x184e36486128cc3 0x190231ac6c90c69)) (q (w 0x1b2433b46418d92 0x19fe364867e8cef 0x18da325c6c90c95 0x1b0c00646378d86) (w 0x84e3618212801b 0x1852331c6c30cc5 0x1ab430e46158d5a 0x188635686208c3b))) (q (q (w 0x1a0233cc6ad0cf1 0x1ab434b46818d5a 0x1a5e35686a28d1f 0x181a34ec6ad0d55) (w 0x1ab434246078d5a 0x188e33886228d0b 0x18c231dc6710c75 0x19c432346318ce2)) (q (w 0x185e33886168c8f 0x8230fc6710c3d 0xe7401046718f3a 0xcee19d8020873b) (w 0x82351c79b0041 0xcf401043318662 0xe661cc8020867b 0x821d1c3a30041))))))) (q (q (q (q (q (q (w 0x1e4401046ab8e7a 0x1ac63c280208d5b 0x8235ac7a50041 0x1e2401046bd8f52) (w 0x1b263b680208d87 0x82365c7950041 0x1d5c01046cd8f1a 0x1b6e36d80208d9f)) (q (w 0xe9a010c6fb0041 0x1c6c1d3401f803e 0x5600a83a68df7 0x1bea00dc01b074d) (w 0x1cb433843a78e5a 0x1a8e39586a28ce3 0x13e2198c7190661 0x1c3c35544f98312))) (q (q (w 0x1ab639386ac8d57 0x1ad2358c71f0d61 0x1cd435e46b58e66 0x1b0e39086c28d7b) (w 0x1b2a364c7150d91 0x1c8c36646cb8e52 0x1b3e38986ce8d9b 0x82369c6d30db5)) (q (w 0x166c14e40218de2 0x1bc60cb89028db7 0x1bee0cb88530531 0x21fa38cc2e90e15) (w 0x65438dc289050e 0x1e82396c29f0536 0x1fcc00a801b003e 0x1d5e0e9852e8e7b)))) (q (q (q (w 0x212a3b6c2e9065d 0x141c29e822b0766 0xfe427547858a0a 0x15c40e9852a8f13) (w 0x43449f82b88f1b 0x1e562df883c8f23 0x1e6e20b841510f9 0x1e6a3cec18f0a0d)) (q (w 0x219c14d47a580ce 0x6e40df887e8f53 0x240e0da81e890a7 0x218a489c0f10c01) (w 0x3843584863894a 0x251e0678120927f 0x3fa4a4c1bd1261 0x7a2315c00d0c56))) (q (q (w 0x222a4a5c1850306 0x40c061494d8996 0x18aa061c0e10256 0x7b406b80cb009a) (w 0x253e4a58121023e 0x484213806b0f49 0x182a3d2c47501a6 0x47c06b80cb01ea)) (q (w 0x32c08d49518242 0x19c305495381e2 0x25464a9895100d6 0x3c44aac28d0555) (w 0x25660b288ae92af 0x13824adc46d0849 0x257e236895d894a 0x217a4b0c4d30bc5))))) (q (q (q (q (w 0x13f42cf496388d6 0x259e2ce82aa92cb 0x1e3c21489110a0d 0x244619b83330672) (w 0x25a617782130cd1 0x2572313c00d0c4d 0x6641a2495d88de 0x203a4b5c5030a0a)) (q (w 0x132c39e496d86c6 0x31c303496f89a2 0x25ce2cb82a892e3 0x1fec00a801b0d79) (w 0x1fc03a80ae92eb 0x24b6038892c92ef 0x1c924bcc46b084d 0x60e0c181890a0a))) (q (q (w 0x11120c4c0f51225 0x20ac3f644458212 0x167a392c35706ce 0x4243d049138516) (w 0x92c2eb497b8206 0xccc212497d8492 0x1342fd497f866e 0x140408f81eb030a)) (q (w 0x109403680d70196 0x1a3c20a83ed084e 0x153c35986b90cb6 0x139427083af0796) (w 0x1ad20c2c53d12fe 0x30c2078977125a 0x8ac0bb81848a03 0x150c29f85d6830b)))) (q (q (q (w 0x47c02681ea925b 0xc6c2f1498180ce 0x1bb24c2c5eb1307 0x5ac0ba870b0a02) (w 0x42c223450182ca 0xd843bf8725130f 0x1984343895112be 0xfb434986910d32)) (q (w 0x12841e5827304d6 0x1fd428084e509c2 0x60c30683410b5a 0x6164bf8269030a) (w 0x140632d86b30a9d 0x1402343c06b03d5 0x1a6611585018a7a 0x924123897312f9))) (q (q (w 0x13dc2b685d492a3 0x196c34849738b26 0xc2c154469187da 0x198419c896a9313) (w 0x262e1f686930cea 0x153a4c6c3670879 0xa2c4c4498f8456 0x1acc283860503be)) (q (w 0x153c38b83330672 0x19ea38bc53d0a02 0xc44c4c3450c16 0x15044b549918666) (w 0x19d4346898f1316 0x11024c5c3ed0d26 0x17ac2ef49938896 0x1ddc3c08571132b)))))) (q (q (q (q (q (w 0x47c0f182ac932f 0x266e01881209333 0x17fc0cc806b0a16 0x166c4cc80f101ea) (w 0x1a344c7818312d6 0x262c34983910cea 0x1504282418387da 0x26662f585e29317)) (q (w 0x192e167864b0c99 0x148a4cec56d0bad 0x41435a499f8b36 0x16cc3dc49a1821a) (w 0x6144d2c5ad1347 0x92412382ae830b 0x189e31380de934f 0x148a4cbc9970efd))) (q (q (w 0x19c07f49a9809e 0x92c12389309357 0x1ac06b8120935b 0x26c627b8504935f) (w 0x109c21583410f35 0xf4c28f49b392fe 0xd124dbc3cf136b 0x1ac4cd49b98cf6)) (q (w 0x47c059860a9337 0x26ee0f281990242 0x25824d4c04d1351 0xeac1a249bd8636) (w 0x27062698800937f 0x140a4e1c5710b1d 0x26ec34349c589ee 0x1a1e35986bb0bf6)))) (q (q (q (w 0x141410583b50a01 0xed428547858f0a 0x31c23f49bb8762 0x180435089c78196) (w 0x140a4e4c6890cc6 0x1a624b5c96b0846 0x1afc4ce49cb876a 0x150442586610606)) (q (w 0x26ec28289b10b26 0x263c32986ba933b 0x14fc2ea49cd8a7a 0x11bc06f49cf8a86) (w 0x164c2ea40df88da 0x272c181886288df 0x164c45649d1939a 0x273c4e885051362))) (q (q (w 0x164c4e68504915b 0xf342ed85d50606 0x25aa456c3ad115a 0x16fc2eb856d09ee) (w 0x212c35f86770606 0x268a4e8c6610d12 0x79409089d108e6 0x117425589cb133a)) (q (w 0x1fd4137826b02ee 0x16fc2ec499d8e62 0xf3423749a38606 0x268c4e6884b0a06) (w 0x16cc3dc895f0846 0xeb445681e50242 0x1fd4398899d09c6 0x9ac0bb81850b5a))))) (q (q (q (q (w 0x18a407f446f84de 0x263c38b811f0d66 0xe44283850303ca 0x2c1998339070a) (w 0x9bc237838b0012 0x12d2004c17704d6 0x108c4c8400b88ba 0xd761ae83d6870b)) (q (w 0x17921c5c3b50a05 0x20043f689c10ae2 0x19dc34f847e8723 0x108c1c28345018e) (w 0xf5e1b38528870b 0x12d63f6846f8ae2 0x1c5e2d686299002 0xe42456c4f71351))) (q (q (w 0x25aa1c8c8010636 0x37c4c786610a82 0x1a4c31286750d1a 0x134c4cb40df87da) (w 0x16b41c846258f02 0x18ac45687168723 0x4840cc80090166 0x1c5e0bb81e5023e)) (q (w 0x117400585410f09 0x263c285400b9376 0x1a4c33a868d068a 0x138c06f83ed0196) (w 0x1ac08d89bb0016 0x1a5c4e340df823e 0x142c4c786b90d0e 0x78c06f838d070a)))) (q (q (q (w 0x260408f811b00d6 0x11b433040df9376 0x142c28289bf0a82 0x1a4c33a868d131e) (w 0x72a1a2c9bb07da 0x18fc4c783859362 0x2cc30585ff0d76 0x138a33ac1eb0242)) (q (w 0xdea005c00b068a 0x1a1e1b38345881e 0x17ac346c7ef0dde 0x1e162148693867e) (w 0x1e1423f82e30275 0x1ae430f869700fa 0x187e4c789cd0d76 0x26ec30f86930a15))) (q (q (w 0x265c1c8c3910c52 0x18ac05d80b71272 0x187e1c684a1079e 0x2ec05b83910c49) (w 0x138c1e489390c56 0x44c005838d0c3e 0x9bc33a806303c6 0x9ac06f89bb1302)) (q (w 0x2e148817704e6 0x13dc359863d0395 0x7ac2858507131e 0x26ec005806b1336) (w 0x240c287171302 0x2582005c26b02ee 0x1fd43fc83918bd6 0xcac17f83010c9a)))))))) (q (q (q (q (q (q (q (w 0x31430082a305be 0x47c09080f101ea 0x9ac0c781e50332 0x108c090461f84de) (w 0xc0415481e31312 0x14142cd85410ca2 0x181c35d898f0a16 0x26ec137826b0c16)) (q (w 0x11740c184e283c7 0x1ae434b847f071a 0x48428580cf131e 0x78c03589af1336) (w 0x26044dd80df01e2 0x2c15282c50c3e 0x240c281dd0522 0x26135827302ee))) (q (q (w 0x1e8a005c5ad0e61 0x2c00480df8b5a 0x138c1e685d48013 0x14f44c541838956) (w 0x106020833a830b 0x238a0f1c5ad0fc5 0x240f1461f80ce 0x32c05d84268013)) (q (w 0x18a61d584248c4b 0x17a233ac183061d 0x26041c246938ae2 0x190c0c9823303d2) (w 0x252c336866f0c92 0x66403581ee870b 0x1c5e2d687f48c87 0x19823c2c44b106d)))) (q (q (q (w 0x26040e5863f0cea 0x7a44d885050b26 0xe144b481930466 0x11d423982c91296) (w 0xe16148871708da 0x16b437687250689 0x32c20b8429067e 0x18c033806d0bf6)) (q (w 0x954177894f0cca 0xa4406f83850412 0xcbc19682c91296 0x244d284750c86) (w 0xa9c211811a868b 0x64c11981e90a16 0x2444006866905de 0xa944a9861f058a))) (q (q (w 0x190c4d28475068a 0xcb44a582df0592 0x240ee8291065e 0xb162b88530854f) (w 0x102153c177054d 0x42c15d40418316 0x32c3008694868b 0x19c03689b307da)) (q (w 0xebc306438592fe 0x64c4b443af8756 0x7bc0f682c9049a 0xe143d2832f065a) (w 0x13841d783cb0fea 0x252c4d7897f09ca 0x142e25585d8870b 0x177a306c5bf0bad))))) (q (q (q (q (w 0x16b41c246698aee 0x269415380090522 0x2541fe80aa8013 0x15cc1b683e4854f) (w 0xe16268809507fa 0xcf2004c1770011 0x240f14675803e 0x2042ad82448013)) (q (w 0x1a562b88528848b 0x26004853903c5 0x1c9608584a1088d 0x1f223d2c5710a55) (w 0x9bc32848e38b5a 0xc24196491184d6 0x15d40ea852a9297 0x2600488e2929f))) (q (q (w 0x7c00a801b0d85 0x19bc18748e38f8a 0x254e1b384468cdf 0x25ae1b4810d0885) (w 0x212a4c0c2e30655 0x105421249899346 0x2600488289317 0x148a4cbc4f70a0d)) (q (w 0x13dc29a894907a2 0x112c4c6499b837a 0x3bc1ab843e931b 0x26ee1b3837e933b) (w 0x26fe1fa84010e79 0x14c24e3c3cb09c1 0x6c02049d18aea 0x27562b885de93a7)))) (q (q (q (w 0xc742f149d78bde 0x12ac252868493b3 0x12ac252868893b7 0x15cc1b2853093bb) (w 0x256e20a895a93bf 0x25d63fd801f12e9 0x176a4f0c4d30f75 0x42c41949e38aca)) (q (w 0xd8c1b4867493cb 0x279e13d80aa8ceb 0x10f24f4c34d0701 0xdf24f5c36309a2) (w 0x7624f6c85506aa 0x27be297852904c6 0xdda4f8c4cb0879 0xdda01dc37f0076))) (q (q (w 0x169c00449f386aa 0x27d62bb85628013 0x27de13d80930155 0x15e418ec31d0bc1) (w 0x248618b892093f3 0x27ee3a282bd0ee9 0x167a4fec9ad0659 0x26dc27149ff88c6)) (q (w 0x28060288346936f 0xaa24e3c9c709c9 0xab2501c3050382 0x193430381890386) (w 0xf2428f4a058ca2 0x26de4db8a07879a 0x2aa504c6bf06c1 0xcba01ac0ad006a)))))) (q (q (q (q (q (w 0x73415a4a0b84e2 0x283e264843c941b 0x10aa0d0c2310341 0x2352508c34301ae) (w 0x131448d4a1382e2 0x56c13280989237 0x15402b409982ba 0x56e2aa859080af)) (q (w 0x99627b85490a05 0x17c131852703b5 0x17ec339828e84c7 0x14a42f3852a8a4f) (w 0x40408386aa942b 0x286602d81da942f 0x172250dc25903b5 0x102c2794a1d8922))) (q (q (w 0x109a50fc44d09e7 0x233a231c45d08c6 0x10da510c337066a 0xcdc19a88610226) (w 0x3642144a238666 0x289e1998337144b 0xab2514c1690235 0x34408d4a2b837a)) (q (w 0x5dc08d4a2d82d6 0x22f606988bc945f 0x13aa518c4a91425 0x10b2519c40b089a) (w 0x13b251ac0e7069e 0x10442784a37881a 0x1d5251dc5f51473 0x16ac2d68783144e)))) (q (q (q (w 0xd942944a3d8f46 0x244e1668912947f 0x10da520c2850b3d 0xa6a521c337066a) (w 0x291e06d8a4585d2 0x131c2f24a49850a 0x15dc26a85e49497 0x27ce01d89f2949b)) (q (w 0x24bc205844d0ab2 0x294620584ec949f 0x1e0a413c285104d 0xc1c1944a53944e) (w 0x295e1b1844294ab 0x20e252cc0d9102d 0x5dc272444f889e 0x296e139832c9073))) (q (q (w 0x175a42ac36710a9 0x11442214a5d860e 0xaaa52fc52f00b6 0x298e1428a61860e) (w 0x163a532c0f90555 0xc1c2ed4a678502 0x1e0c2d587a294d3 0x1304226844494d7)) (q (w 0x29be20284ec94db 0x482538c40b09e1 0x12fc2754a7380da 0x29de26284ec94eb) (w 0x14c253cc4b708d1 0x5f4276453186ce 0x3e45314a7b892e 0x29fe0bb8a5894fb))))) (q (q (q (q (w 0x297e1b38a5f13dd 0x2a062048083015d 0x27e2422c2f71089 0xdac2944a838bd6) (w 0xccc2998502950b 0x102c1c04a878672 0x2a2e18d82ba9513 0xad2546c25106c1)) (q (w 0x74c15c4a8f8636 0x19a626186689523 0x27d211fc23f0361 0x27d62f8839707f2) (w 0x1ac2549c81d0559 0x1ed400d8015003e 0x2a5e1ac88aa952b 0xbcc2ba82790b11))) (q (q (w 0x11741ca4a998b92 0xc344254a9b876a 0x9440e24a9d8616 0x24ea54fc51f0a46) (w 0x45427143f787ee 0x33406e860a822b 0x29e62428a789277 0x2a861f983ff0035)) (q (w 0xaaa551c3130bc1 0xa6a40ec0f9103a 0x11942e0471b8e36 0xab40288436954b) (w 0xf241af4aa781fa 0xc1c254886e9553 0x2aae207838090df 0x10d2556c5490a09)))) (q (q (q (w 0x1a3c362483b9076 0x17540c1856d07da 0x5dc27184e1075a 0x11341c043ed8952) (w 0x2ac607c8804955f 0x10fa559c5710bc1 0x73c4e84ab5889a 0x27460b38120839f)) (q (w 0x2e00588df0e21 0xd52388c2df10bd 0x53401f83c30b52 0x107419f842508d6) (w 0xf0e0628900807f 0x11fa42fc5bd0b3d 0x12a444e48df875a 0xf242ca88849203))) (q (q (w 0xf9c2714ab78306 0x16ac38e4ab98942 0xcba005c7310016 0x156c2e4471d82ee) (w 0x156420285908e63 0xce619c84f89577 0x24e227cc5eb1565 0x14cc4984abd8a66)) (q (w 0x2b0629988ac957f 0x2a6a42ac45110a9 0x14cc4d84a9b8a7a 0x27d61d089f49587) (w 0x2522562c17314b5 0x17d452749498a6a 0xebe1d683ae949f 0x2b1e29b85390fb5))))))) (q (q (q (q (q (q (w 0x2b263a680790dd5 0x2b2e37185330dc9 0xe52566c1971081 0x2242567c46d08e6) (w 0x33c4b8489189ee 0x126442240cf8016 0x25c600f89d2908b 0xb2405989a910fd)) (q (w 0x7a414e82990492 0x6f4142888f055a 0x8a414c487f8016 0x6f4142887f03d2) (w 0x21fc011829c90ff 0xd8243fca3d050a 0x67c14e49d38d82 0x6fc03381ea95a3))) (q (q (w 0x149e005852695a7 0x164256ac5ed0bbd 0x172256bc55b04fe 0x103427a4ad98782) (w 0xb2416582a895b7 0x2236446852095bb 0x47256fc24b0492 0x114c2754ae181f2)) (q (w 0x3cc21a4ae38816 0x2b9e29c875095cb 0x10cc079835910f9 0x12ca43ec00b100a) (w 0xab2574c6610d4e 0x692575c0fb051a 0x18cc0d24aed844e 0x2bc607c8a9295df)))) (q (q (q (w 0x141c28182310a9d 0x3643784af38b32 0x282e0b98a0a95eb 0x1752484c3671211) (w 0x175a57bc5bd095a 0x1a0c1af48199032 0x12b4257884a95f3 0xa1c4054afb8016)) (q (w 0x101c1fd801495fb 0x101e2f6898287f7 0xeb627183ad09c1 0x1cb22b7c00b0add) (w 0x2c429472d8016 0x17ee00585fa90a7 0x17fa006c00b0019 0x2c3cd45ff8016))) (q (q (w 0x182e005860a8f37 0x181a300c00b0c01 0x2c32846078016 0x194e00586528ca3) (w 0x1812326c00b0c99 0x2c32446058016 0x84e00582128c93 0x18aa4d9c00b1365)) (q (w 0x2c4c4462b8016 0x212e005884a9313 0x2442325c00b0c95 0x2c4b449118016) (w 0x272600589c892d3 0x2642313c00b0c4d 0x2c4e649918016 0x6260058188939b))))) (q (q (q (q (w 0x2a72502c00b1409 0x2c38d4a9d8016 0x2e005893a8e37 0x24ee3038645038d) (w 0x2bfe3ba85330eed 0x1efa580c6630d41 0x181c3284b038b5e 0x1a44138884a960b)) (q (w 0x14141d9854e84e3 0x2c1e0cb84f71122 0x90612082370b15 0x183e03785fb0c1d) (w 0x2c260d186070c71 0x2c2e32686410389 0x1382586c4af0bb5 0x1b32587c4a308da))) (q (q (w 0x1f4c00f80150036 0x156420085869623 0x2c5630583949627 0xcac19783011221) (w 0xab42cd8520962f 0x2c6e2a985909633 0xa7256cc3bf15b1 0x34437e4b1d832e)) (q (w 0x6344584b1f81b2 0x85410e82fa9163 0x84e109866e843b 0xbee25384a30d11) (w 0xada337c24b0ad9 0xdc1bc4b218582 0x2992591c34f085a 0x102c2c34a65850a)))) (q (q (q (w 0x1fda592c5450a8e 0x2c9e2a2846b0b92 0xd7a542c5471509 0x223a594c6890cfe) (w 0x65c3014b2b837a 0x2cb606c811c8c07 0x7b2597c1bd15e1 0x286415b4b31837a)) (q (w 0xd5c2964a19856a 0x2be63058af89667 0x235e15d835711ad 0x1dea59ac5ab0fed) (w 0x6d40e9835711de 0xf5c3e2852b0a52 0x11ac2724b378a8e 0x17dc20885869673))) (q (q (w 0x15142a38a150fa6 0x104c2d987b49677 0x2cfe1b387c4967b 0x10442c385f50fed) (w 0xa0c2a285471683 0xfb25a1c21f0432 0x22142ca88070612 0xd9c1ab87c50952)) (q (w 0x1f4c04d85110ff6 0x87c10c82831686 0x23662a388d89687 0x4d259ecb3d0ec9) (w 0x4d60b0816302f6 0x2d0c0b1c5470a51 0x7a40cb8b3c9687 0x1ed42d787df0a72)))))) (q (q (q (q (q (w 0x1fcc46c84330826 0x14ac0da83571676 0x2a140ec8b3f0a8e 0x151c0b18b430a56) (w 0x864141874b04d2 0xf2c58a4163843e 0x2a160bb832c91b3 0x259e07c8967119d)) (q (w 0x1ba20b1cb3702c5 0x1ba259bc1790502 0x2cee197828102e6 0x1fda59ec46b0849) (w 0x2b043cd4b3f8b52 0x1f4c0bb811b136e 0x14cc3cc853b089a 0x2d0e0b187e909ee))) (q (q (w 0x58c3f48177136d 0x10543cc8500968b 0x2d142fa87d2968f 0x11ac1da85c9168e) (w 0x140c14b84290856 0x13dc29985450a0e 0xb9c16f81630fd2 0x2d1659a87b50fee)) (q (w 0x2d1e24c85f50b91 0x15bc28f4b498a8a 0xddc0bc895f06ae 0x17ac2c286e90ff6) (w 0x1e642a285c90502 0x58c3f484f70a66 0x221a5a5c341067e 0xa042c386e907ce)))) (q (q (q (w 0x170c443c5450a8e 0x212a2e1cb4b08d6 0xaec236877b060a 0x26dc077842705fe) (w 0x5dc08d8b43065a 0x2d243e985c301b2 0x1ed45a283430682 0xb8459a87070fee)) (q (w 0x14ec16f82e905ce 0x13dc29982690f32 0x58c3f48b3f0fbe 0x151c25f85e88b87) (w 0x2d261a2877a9687 0x1f4c5a187fb14aa 0xca419782ff02ee 0xaea2e1c2690b86))) (q (q (w 0xc843da80d9115e 0xc1c3bd82ff166a 0x17a259dc2691676 0xbfc59d87fb098e) (w 0x2d1c3fb4b438a8e 0xb7c1748b478e0e 0x9a42a28b430652 0x9a459b832c9687)) (q (w 0x10a25a6cb430fa6 0x116407b800b1696 0x104c402846b159e 0x1fdc3da89b709c2) (w 0xb9c1708b350642 0x16d43cc853b05be 0x58c3f484f70a66 0x1fec2f484a10fa6))))) (q (q (q (q (w 0x151c5a682ff1676 0x2cfc3ef87c51686 0x2d0c3e9871d0b86 0x16c43ef45c384d2) (w 0x2cee21882ae8bd3 0x16b43fb4b43957a 0x170e2e18b4b8eca 0x2d3611682330a09)) (q (w 0x2d3e29985af0fbd 0x1fcc5a8c5a10fed 0x194a2e1c5c316a7 0x1fda5aac2e105ce) (w 0xa244294b578be6 0x2d5c2c34b59850e 0xa0c2a28547081e 0x2d5e2e1821f0432))) (q (q (w 0x267e0de899f10e9 0x218406c88090ec9 0x202619f839b0f6a 0x15142a38b410fa5) (w 0x170c10f82190506 0x2af420d88529683 0x2d6e3cc853b110a 0x3bc083886f0ef5)) (q (w 0x2d76038809100c2 0x180449885690c99 0xd6c33880b110a6 0x6645ad835716ba) (w 0x1f7c27b85070326 0x1e6429d85af069e 0x268c10f82190506 0x1fa43a585370952)))) (q (q (q (w 0x2d5c3f985c302c6 0x1d92338c33f1682 0x5ec005803f05ee 0xd6c38380c5159e) (w 0x2a5c5188861084a 0x19c43da84131156 0x17e43cc853b067e 0x864141840f0b0e)) (q (w 0x13642a38545043e 0x170c0b187e90b96 0x116201fcb4116ae 0x161c2fc83770b56) (w 0x87c10c8283081e 0x13642e585470a8a 0xfc5a08b570b86 0xbfc09a403f8f8a))) (q (q (w 0x221400b8091100e 0xfc1ab837100ba 0x8843e284d70952 0x86414183a50742) (w 0x58c2e185cb043e 0x2d2201fcb4109b2 0x5dc19682ff060e 0xfe5a08269007e)) (q (w 0xbfc02ec0ef0575 0x8862f88586826b 0x3f61ad80fd1229 0x1fda1d0c22d065d) (w 0x151c20785870bd6 0xa0c01f87fb0a8a 0xfe10f82190b86 0xe960de8b43165d))))))))) (q (q (q (q (q (q (q (q (w 0x232226bc4a11191 0x6f4183899f1676 0x1540fa81da8b87 0x2af41ab893c83eb) (w 0xfc0fa81b50fd2 0x1d92338c21f02c6 0x16642f4842901b2 0xdfc19f83570a46)) (q (w 0x6d420586711512 0x1fa410f803f03ea 0x19c659a87b502c6 0x1f7a383c1f10a1d) (w 0x1fa43388533167e 0x20243e2467182c6 0x1f7c383844d06a2 0x151429b85330e96))) (q (q (w 0x2cd401f81630fd2 0xb7c5a347078ce2 0x9a42a2832f0eda 0x22be45782b69157) (w 0x1d94151877b018a 0x22ac16f82ff060e 0x7cc134832f065a 0xa04374817303e2)) (q (w 0xd541bd41f3807e 0x104402f8b3509f6 0x8641cd828303ea 0x87c0f981db001e) (w 0x143a10cc163007e 0x1f1410c87df1012 0x19c459a8545089a 0x58c10f81db001e)))) (q (q (q (w 0x6d43a581e9031e 0x1c1c0f98269007e 0x1fec2f88b2483e7 0x1f7a0f9c7d303e6) (w 0x221a10ccb3f168a 0xdec0f98585164e 0x7d416f8219067e 0x1f7c55e8357043e)) (q (w 0xfc0da81630fd2 0x2cdc19741f5967e 0x1d2c0f9826903ea 0xfc0da82691126) (w 0x1fa459f87df0a66 0xfe5a98b4b02c6 0x58e2a285470b12 0x28120f9c1970531))) (q (q (w 0x19320fac0d50192 0x6d455f42198312 0x141c0d08502843f 0xa0e14582a88343) (w 0x124c260844909d9 0x161630389108737 0x19c60c9826f03dd 0x2b0421880f9153d)) (q (w 0x40447a470789ee 0x3cc065811c8ef7 0x6641a185069013 0x6fc1ad8abc8333) (w 0x22ae2578394910f 0xfc2a285470b15 0xa41db89c8922b 0x2940f681210096))))) (q (q (q (q (w 0x12ac139806d0146 0x139427186e908ba 0x14ec48a83e7081e 0x17ac3fd874b0f32) (w 0x1fdc2fa87d302ee 0xf5c42e87c48097 0x14dc2c587e907ce 0xfc2a285470096)) (q (w 0x5dc2f587fb0e96 0x1fcc3fb85f50fa6 0x17a2025c16316a2 0x35c3b289c91582) (w 0x1fcc3cc853b01b2 0x16ac3da847316a2 0x1fa43fb811f0242 0x1ed2051c54707ae))) (q (q (w 0x13dc14789930852 0x2ec07880ef153e 0x19fc300811b068e 0x27744e486410cee) (w 0x128422e87990a76 0x29625487c50956 0x1ed42d789c50fbd 0x29423983b1076a)) (q (w 0x1fa4051806900ca 0x12ac25487c507ae 0x139427186e908ba 0x151c2c583e7081e) (w 0x1fec0ee803f0a8a 0x17d43e981770bd6 0x220c21440a58fee 0x11cc567879b0016)))) (q (q (q (w 0x2d3c2f487b50eca 0x1a403287e90a66 0x103c05183d70dd2 0x2d443f987990a76) (w 0x15142a3803f0b16 0x117425584a90f8a 0x162c1f384e509c6 0x1fec3e98177014a)) (q (w 0x15142a385eb0bea 0x12c2c487f7007e 0xfe01f85450a8e 0x194a025c3030c19) (w 0x113447f40a384a2 0x58e2298a36814b 0xede32681bb0c01 0x14ee40281111041))) (q (q (w 0x151607980f70c15 0xada2a3c2df0b91 0x9c3054589857a 0x17a609080f301ee) (w 0x23a2374c45309d9 0x1d2e07c8049008e 0x18fa093c2d1024d 0x282c03747658c92)) (q (w 0x1d963b281c68f33 0x19423dac10b1249 0xe523e2c3090606 0x6d415747d387a2) (w 0x1fa62c985208fbf 0x148207ec1c301f9 0xa623f9c24d04aa 0xa14194888f03be)))))) (q (q (q (q (q (w 0xde61f383788fef 0x65c27b887f03d5 0x21760bc8a5a8ff7 0x21fe523859d1131) (w 0x23fe17f81b5111d 0x245603380f70239 0x296e024805103d9 0xbac3e24a9786be)) (q (w 0xc4416e4b25865e 0x101e263840685bb 0x1942593c5ed0bc5 0x181c12682c9045a) (w 0xcb419781ed03de 0x2cbe088811301ee 0x7a408b83a10349 0xd6c21b43a183da))) (q (q (w 0x262a59ac5450c16 0x19ec1ca828f08ba 0x7b402288e49317 0x76a0dfc1bf06b6) (w 0xc6c0b0805904c2 0xca2130c17d1516 0xb3e32f82cf0596 0xd042128a9b0a05)) (q (w 0x10dc1e784650d12 0x35c2098b2f100a 0xb3c2cf85430196 0x104c59a86070c02) (w 0x13dc0df80cb01ae 0xcbc1648968837f 0x44433881b9065a 0x1e5c5218a23157a)))) (q (q (q (w 0x6fe06981bf066a 0xb245a6866b05dd 0x2b04196832f0c0e 0x1fb2232c4f70222) (w 0xe2c2124a238b5a 0x2a2c386438b8682 0x16b43eb4b378dee 0x844327859e9677)) (q (w 0xf441b042118a86 0x2b0c0ef8931157a 0x26b435d86c7131e 0x152417b85c88c9f) (w 0x2a1c37c87a308d6 0x12b44d146f992fe 0x14fc2b38651072a 0x263c56181df1262))) (q (q (w 0x2cd430386bb0c9e 0x193e443826b04de 0x1e2c3d185f50df1 0x32c06b80d30c9e) (w 0x1be620984f70716 0xc1c2cd83610a41 0x6f436382af055a 0x167a4c7c0f9166a)) (q (w 0xb3c23e8a8788c2 0x2cfe59a86070d4a 0x14fc0c281e11261 0x11f434d865b1683) (w 0x201421b8463079e 0xa4459f80f31012 0xd0c21383b10666 0x221c27b84130852))))) (q (q (q (q (w 0x21f41ac89b4967f 0x341088395136b 0x11c408d80f30a8a 0x13dc4438b3f02d2) (w 0x109c1d883330522 0x2cfe20984290686 0x1ba130c4c704c1 0x16b43a74b4382e6)) (q (w 0xf3c34c8ac2968b 0x201421b81e508c6 0xccc32780f31012 0x10a41a184270762) (w 0x26d434446998826 0x104c00686010422 0x198c350847c9013 0x1a8659f8a228cc7))) (q (q (w 0x3cc07b89a30b09 0x128426388050fde 0x2441b845858fce 0xf861bd80ad07c2) (w 0x5fc2c28a3b0fd9 0x9cc34c86e50f9e 0x109c199846b0d42 0x161620984290686)) (q (w 0x151423186a508f9 0xec419984370866 0x1a8620984270852 0xdf41bd840b08b1) (w 0x1fd43e28800936b 0x1bba59fc5f50be2 0x5fc37387c513aa 0xcbc1758b3f14e2)))) (q (q (q (w 0x2aac3704b3f865a 0x4840368b3f08b2 0x3dc25081690c0e 0x10dc21986a101e6) (w 0x10742da89b506ae 0xcfc213846b085e 0x2aae20984290666 0x2a5c59fc38d08f9)) (q (w 0x5a434186a50d42 0x18c08e81210a8a 0x10a41d883331556 0xd0c2888413084e) (w 0xd7a555c4130852 0x1a945a3c47d071a 0x3dc2a281690d06 0x26d4031811d0242))) (q (q (w 0x4ea4dac42f06ae 0x1944171832b05a2 0x18640f2807d030a 0x5a430385fb0242) (w 0x10dc35080f301ee 0xcfc20e85b5136a 0xd0c21383b10666 0x9cc28884130852)) (q (w 0x1a82168c26b04de 0x5a434186a5168e 0x47409080f70a8a 0x109c21483b10666) (w 0xb4455546198826 0x13dc1f642d18b0a 0x8245a6830f0b26 0x2a1419782c905de))))))) (q (q (q (q (q (q (w 0x2aa421943ed82ee 0x61417d84e30b0b 0xec41f6869903ca 0x484036842708ea) (w 0x19b42a286830c02 0x3cc303866b0bfe 0x5dc08d80f70666 0xfb620984290686)) (q (w 0x2022168c29105a2 0x11c408d80f301ee 0x10a41d8833302d2 0x2d12335c413084e) (w 0xa440df82d185a2 0x10da34cc2d10df2 0x1be62a2860b14b6 0x201421b83cf152d))) (q (q (w 0x83c59748098826 0x7b42ff863f0396 0x1a0c404811301ee 0x32c06b84130df2) (w 0x179252dca3d1013 0x15c4263831b0be2 0x13e2555c77f1002 0x16b45554b478636)) (q (w 0x2d1c3e74aab9446 0x2aac3b987d70fb2 0xe3c32689a31557 0x2d26209843306be) (w 0x12bc5a5c66f0c19 0x2d463268b4f8f8a 0x2aaa108c5410421 0x1b1c5a4821116a2)))) (q (q (q (w 0x1804303800d0d06 0x35c14884130c16 0x2d26135826f0196 0x2d2e3608b4b0c99) (w 0x19bc1c585930bad 0x19825a8c6c7072a 0xb5435f859b0716 0x49430685bf0ada)) (q (w 0x24b45a886310ca6 0xc8c1928aab095a 0x201421b811f079e 0x104c5a480f700ce) (w 0x9ac13780cb01a6 0xb4434c8a3d14b6 0x6fc1c5864e824b 0x35c2098a3d09ee))) (q (q (w 0x11b434441bf8196 0x10cc1d684e10792 0x139216ac41309c6 0xbec567856d875e) (w 0x3410882d5094e 0x104c07b85450c02 0x19c57c464f82ee 0x201421b811f094e)) (q (w 0x37c0bb84130c9e 0x35c1488125037e 0x37e5a282d10196 0x2524575853f1629) (w 0x6143304125837a 0xd7c575867d03c2 0xd0c3a5812515f2 0x10a457084630762))))) (q (q (q (q (w 0x233c1e78a21084e 0x49607c88050826 0x1804182830713a5 0x61644383a51292) (w 0x32c06b83cf15f1 0xabc19181ec837f 0x6fc30f81bb00ce 0x49406b80cb030a)) (q (w 0x104c46783cf1442 0x2d140c2c0f9100a 0x91c0e540df81be 0x196a168c1eb03de) (w 0x11f4350869b079e 0x109c21483b108c6 0x151456743a58826 0x1374253811b0d13))) (q (q (w 0x47234cc413084e 0x151430586a180ce 0x10dc003835e93a7 0x19842a289d30cfa) (w 0x1440f54007872a 0x296e07b8067086e 0xa340b381270179 0x185c305806f12ae)) (q (w 0xd0c3a583950c62 0x205c57084630762 0x233c1e784270852 0x59e07c88050826) (w 0x3dc555c0f30a4d 0xec42198aeb866a 0x1f642fa8844962b 0x211659b8a8b0fca)))) (q (q (q (w 0x21145a2c5a90ee9 0x147419185db108b 0x7bc0bb8169036a 0x9c01989af03d6) (w 0x19325a4c3350a4e 0x7bc123864104de 0x9c01981eb05a2 0x3e44e789a3162a)) (q (w 0x5a423e4b5181ee 0x1a041af838d16a7 0x5dc31f86450d16 0x9c01989af05a2) (w 0x10cc5a4868b962a 0x3cc07c80ef0826 0x20025a4c3b101ee 0x176c5abc77f1516))) (q (q (w 0x7bc0da851d0646 0x9c01989af03d6 0x1a2c1d883350a4e 0x109c21483b11692) (w 0x3e407784130866 0x1a2e40280f701e6 0x6940f682090395 0x2cba5a4c2d115da)) (q (w 0x3dc30389a31222 0xc3c1934b5b81e6 0x6941058209045a 0x21145ab420b95da) (w 0x2d6c10581eb036a 0x19b431c821105aa 0x17fc303800d0c02 0x34c06b81110226)))))) (q (q (q (q (q (w 0x3bc06f82910d16 0x201407b80f301f2 0x82e2098433066a 0x3cc345c3330a4d) (w 0x12bc496865a96bb 0x11f434d8323108a 0x14642cf484589ba 0x2d5a496c2cb0c1a)) (q (w 0x21143fa8663095e 0x5a40da84dd01de 0x7bc0f580f90666 0x2d744d780270066) (w 0x10a423189150762 0x82c209842701be 0x1b9c206837a908b 0x1b426e88830fa2))) (q (q (w 0xd5c1e7806300d6 0x211421b811d0236 0x118c19f83330762 0x37c20984270852) (w 0xbec23e46e78416 0x17ec34d860101a6 0x32c209800d0422 0xa4407c80f701ae)) (q (w 0x24b4195484588ba 0x24440f583030b7e 0x24b62598b2f15da 0x1174422838308e6) (w 0x84435381110416 0x18e45a48413001a 0x32c2ff863f0c0e 0x3dc37380d70226)))) (q (q (q (w 0x211614880df01f2 0x24b25abc0f716b9 0x3410886a70222 0x18fc30386391692) (w 0x3e407b81130bfe 0xe1c1d584e50522 0x21142128b570706 0x35c10580df0826)) (q (w 0x28f437381110196 0x182c5768a5a8d4f 0x296a31dc63b0df2 0x84431b800d034a) (w 0x14742eb400d841a 0x244419181eb0b7e 0xca2108c63915da 0x6942cf822d0ba2))) (q (q (w 0x7b40f782cf0a36 0x181c57c86390422 0x18d45a54211879e 0x89c1358aed0646) (w 0x8441ad8a5b152e 0x1a0c21b83cf023e 0x167a108c00d0c76 0x183419585170596)) (q (w 0x9bc48887c50b7e 0x174428d859e8b7f 0x16fc19683a1059e 0x45c3038af90c72) (w 0x12cc08bc21100ce 0x290c31d800d0d5e 0xa4406f80d70196 0x104c3538437079e))))) (q (q (q (q (w 0x2b3c373820b08ba 0x82c21b83cf001a 0x32c3538a430c76 0xa4406f86e701ae) (w 0x6ec57c42cf8826 0xe8618385c3055e 0xf3c22e84b3059e 0x18ec357820b086e)) (q (w 0x35c06586a71486 0x104c14880df0dce 0x83c4c78af88a37 0x146c26e8acf0c3e) (w 0x35c065863b059e 0x290c14880df0dce 0x104c3538437079e 0xe1c4c542cf8416))) (q (q (w 0x45a2dfc4b30a37 0x290c0068437079e 0x16fc20980d70196 0x1abc21b83cf001a) (w 0x35c0658a430c76 0x290c1d0400d8826 0x45e2098437079e 0x45c25983930a35)) (q (w 0x82c21b83cf001a 0x1a9c521863b0d5e 0x37c37380d70196 0xa3a006c4130522) (w 0x340bb84e50756 0x1a9c521863b0cf6 0x37c37380d70196 0x104c16784250522)))) (q (q (q (w 0x13c455086c8801b 0x45e01f81470256 0x1d12105c3b10a4d 0x3600680df0b62) (w 0x220a06fc0270a4d 0x10dc08e83cf004e 0xe860138120859f 0x10a4213869909ba)) (q (w 0x118c167451b8826 0x109c21483b1100a 0x101c3a746378826 0x1392353c7510d33) (w 0x1392314cacf0c52 0x18a41ca46e78756 0x2bdc28e88928c53 0xe4c4d189110cbe))) (q (q (w 0xa7c1738b06908b 0x20cc3b5492d832e 0x211449687531317 0x118457c84f70b3e) (w 0xcd4303847d071a 0x2be45a08394908b 0x2c94196492d866a 0x290e4d1898f9222)) (q (w 0x1da43ae84070ed5 0xba414f4a5b8ea6 0x296c576c197152f 0x484496838f1486) (w 0x3bc422847102d2 0x181c21383b101f2 0x274c35d86a501ee 0x20140798433066a)))))))) (q (q (q (q (q (q (q (w 0x201458a84130852 0x211620984270852 0x296c5a8851d0bb5 0x10cc1918325053e) (w 0x10a4213880501f2 0x26bc0f581ef0826 0x21141a180270066 0x262a422c4130852)) (q (w 0x35c3b1875316b6 0x3bc163884501b2 0x10cc19a880501f2 0x21162da800d0826) (w 0x19aa1c9c39308f9 0xe94257800709ee 0xccc231876314b6 0x104c21484270762))) (q (q (w 0xba41d24007824a 0x2bd40cb829f0a7a 0x1c20984290666 0x1d8c5ae82ce800f) (w 0x2aaa092c333122a 0x10a41d88333122a 0x167a335c413084e 0x37c2a185410512)) (q (w 0x494335811d0c6e 0xccc2318915000e 0x104c21384290762 0x296a003c00d108a) (w 0x4963b185451156 0xe2c13584f71695 0x12bc3e28125165e 0x180452d8671095a)))) (q (q (q (w 0x104c07b81130c0e 0x3643b187550196 0x12b452d466b830a 0x24445a78a5a925b) (w 0x2cd437c86bf04de 0x1d541ca86610d0a 0x28ea37cc92d0ec6 0x9cc08f86d702ca)) (q (w 0x13dc0df880900ce 0x10dc1e786f90716 0x104c3b484990cd6 0x1d5406588a50942) (w 0x6160c280d90eba 0x1b5a0dfc6070cbd 0x2cbc139865f9476 0x12643b1875502fa))) (q (q (w 0x197a335c75d0ed2 0x296c0be821100da 0x1da424c8755030a 0x1284452866b0eba) (w 0x84620980d90196 0x170c15781bb06bd 0xf3c07c8683060e 0x16fa0ddc413119e)) (q (w 0x6ec35787630eaa 0x18ec10888cf079e 0x32c06c8755030a 0x1c00688450826) (w 0x1dac2578662800f 0x1d8c163883102d2 0x2b8423180050ea6 0x109c1d88845135e))))) (q (q (q (q (w 0x7ac0da811d01de 0x104c06b84290066 0x1c03585b5001a 0x14192829e800b) (w 0x26bc214803303de 0x104c00380d700d6 0x3e41f68b14800b 0x104c2138429100a)) (q (w 0x1c0bb89ae800f 0x6161a088ca800f 0x18043b1811105a9 0x3cc07b800701ae) (w 0x104c2198335100a 0xf2408a82d0800f 0x14f4567863f10fa 0x2bd40cb85450bfe))) (q (q (w 0x3dc07980f90686 0x10a42198335100a 0x364213847308da 0x37c45341158826) (w 0x10a423981150377 0xcd400380d9084e 0x201421980f301ee 0x19c46640078826)) (q (w 0xbec1ca86010a8a 0x32c06b84a3094e 0x1d5400387630a36 0x20e208ac413030a) (w 0x2b3c21281858756 0x32c08a863b072a 0x1d543b1851b01ae 0x1c25184a70826)))) (q (q (q (w 0x20ca08ac005001a 0x46c3bc80ef058e 0x146c26e87f914b2 0x45451380d9084e) (w 0x104c00280070952 0xa7a002c5b5001a 0x1f4a003c2e7033a 0x1f142ec85db08c2)) (q (w 0x1c2a281158c0e 0x3cc1d880d90686 0xec4575421181ee 0xa7c19088c685a3) (w 0x48416880331182 0x1a643a8821101be 0x10a41d887490e76 0x10cc39b80d9084e))) (q (q (w 0x1ce407b80f30826 0x14006880501f2 0x2d0a168c0050e86 0x10dc08e811b0092) (w 0x1a9a1f6c6170a8a 0x1ce41f68395095e 0x1d2439d834302ce 0x104c21384290762)) (q (w 0x36416884630e86 0x16fe002800d0e6e 0x1a6c0138b5311d9 0x12bc1ca865b0a8a) (w 0x3e439c86990ea2 0x1d2439d85bf0c6e 0x104c21384290762 0x36416884630e86)))))) (q (q (q (q (q (w 0xb4600680050e6e 0xd0c300817705a9 0x3dc07984130852 0x364168851b100a) (w 0x3439d87490e6e 0x3cc07b81bb000a 0xec4168851b100a 0x1d2406c84270852)) (q (w 0x3400287370e76 0x15f418e400d8826 0xb462f88a708377 0x23da16ac40b06ed) (w 0x145c2cf431d8ae2 0xe342308af706be 0x16fe4f1852c871b 0x167a08ac60b0229))) (q (q (w 0xa7a2e1c5430a82 0xe5230bc19105ce 0x176c2ec83d10b7a 0x16f41e886628c77) (w 0x205232fc5d90bb6 0x19ae0cb82850322 0x138a030c09100c1 0x101c3f246998792)) (q (w 0xe4a353c7750f9a 0x126438143938712 0x154c28746f98f9a 0xe0e1c18b3e8fa7) (w 0x82e213820b0851 0x118623082cd0b81 0xaa4404c2d30b3d 0x205614389108553)))) (q (q (q (w 0x1dca02cc05903b5 0x5f453848319306 0x1ade30086b6908b 0x8fa418c8310fb1) (w 0x63415a403d807a 0x644176829e847f 0x2f607d80bc9197 0x1f62455c4ad1155)) (q (w 0x1d72466c5eb0bea 0x19e431c48f78bea 0x17d43b9492d851e 0x3ee07d89549317) (w 0x204a111c03f0445 0xfc1794813807e 0xbc601f82f085e7 0xc4a2b1c03f0ac5))) (q (q (w 0xfc4a24313807e 0x5601f8014928b 0x7a00dc03f0035 0xfc33a401f807e) (w 0x255601f8aa28ceb 0x2a824e9c03f1531 0xfc1fd4a3b807e 0x25c601f897087f7)) (q (w 0xaa201fc03f1161 0x5436742a98516 0x290e08382b29163 0x194252cc3cf15d1) (w 0x1e943f64a99860a 0x13aa550c1b5037a 0x7c3644aa38816 0x7c35a4aab802a))))) (q (q (q (q (w 0xfcc51d801515d7 0xfcc4ba4a3b87fe 0x6c3654af587fe 0x12583c015003e) (w 0x2cd41ca400583ba 0x10944bf80cb0682 0x2c562098a11084e 0x2a9a592c89f0ed5)) (q (w 0x2cbe0058aa7850a 0x22c600f801b1161 0x2cfe0d485570a1d 0x2d0600a801f0d55) (w 0x2cba4a2c9f91289 0x12421b49f98826 0x32c2a2811f0c16 0xe54597c41302ee))) (q (q (w 0xc44bf84a3094e 0x10940c28413084a 0x320c2c8210826 0x28f4574497f857a) (w 0x18c51d837a9687 0xd5c07c833f023e 0x1e41bd4b49919e 0xd5c19f8a3b1697)) (q (w 0x2d240b986ed119e 0x116c20984250fae 0x233c1e781851686 0x104c3bf80050e9e) (w 0xd042d887e29687 0x2d0e20984251686 0x2bae00a801b15d5 0x2d2617082e70ca1)))) (q (q (q (w 0x109c5a7c0d90ed1 0x2d0e2098b4316a3 0x200a5a9c0d90eb9 0x4040e686b505e2) (w 0x20cc11f82b5020e 0x34c3858b578636 0x143a78413084e 0x2d0e5a1897f1002)) (q (w 0x2d6e0da8abd0fd9 0x2d0e2098b4316a1 0x2a364158a8d1579 0x1b425a8c5f509e1) (w 0x16b45a146d182e6 0x2d7e0be84f096bb 0x12642f684a11089 0x1d7a5b0cb53114a))) (q (q (w 0x6145b04b6381b2 0x104c5ae8427164a 0x4c36441859686 0x2143644b25803a) (w 0x51c096812b0446 0x2c42042cb25029a 0x156c42c85c9091a 0x1c04189857705e6)) (q (w 0xc6618c85eb0e46 0x2722592c2e71095 0x2d0e06b811f0e96 0x2b3c597c0d7165d) (w 0x2d760c284a7147a 0x2d765ae8a3d0a35 0x2aae36480871555 0x11ac250817d05a1))))))) (q (q (q (q (q (q (w 0x2d860c2870b0fae 0x11e43bf8a5911b5 0x28f40c2845d16c2 0x239252ccb5d0b5a) (w 0x16b45ab4b5d81de 0x2d862d6870a96af 0x46c5b2c0ef1065 0x2d84069816916cf)) (q (w 0x2964006897f16ae 0x11cc5a1851a94b3 0xf3c07c845d09ba 0x5f445248db91b6) (w 0x236c3ae8165102e 0x1d7416881850eaa 0x61423584a111b6 0x29a168ca590eaa))) (q (q (w 0x117457448db8126 0x2d5e597851a9687 0x1d4c25089850ed1 0x47a168ca5905a2) (w 0x2d0c0c24a5980ca 0x9e413e82229687 0x3ec09380bc96c3 0xa7421480330c02)) (q (w 0x104c553828513f2 0x36428d41278c62 0x18da28dc2d1144e 0x20c20b3c16701f2) (w 0x59c3eb84a10bd6 0x1428d878b16a6 0x21228dc2d10522 0x10a2042c71505e6)))) (q (q (q (w 0x12cc1d886af0016 0x1a7a259c45d15d2 0x12cc1c186a5024e 0x49e2098aa708ba) (w 0x18f430281c904ad 0x147c192832105ce 0xf541e9869b050e 0xa7436d829f079e)) (q (w 0x4331847d0242 0xe941d880270066 0x104c06c8a270852 0xb440c2845d000a) (w 0x1db20e4c51b09b2 0x1c6c03e83d584da 0x18bc094813b045e 0xa7c01986010c36))) (q (q (w 0x3cc174816915fa 0x2ba41e7843701ee 0x11742098a270852 0xb4406d851b09b2) (w 0x7260c281c908f2 0x146c26c81270309 0x49e16881c9147a 0x18cc2cf84fd0345)) (q (w 0x2f430585fb0b82 0xcc172813905da 0x36c420829b0852 0x2a9c1428a3d024e) (w 0x1420982d10392 0x88a093c18508ba 0x2b3a0e4c3170622 0x2002168c4a716ae))))) (q (q (q (q (w 0x12ce09382ed8b5a 0xe941a185a90fc9 0x6143d382d11002 0x104c06c8429024e) (w 0x8bc04e807c874b 0x4a417f813b064e 0x74c30d862f0576 0x147c01387ef0c02)) (q (w 0x166c1438121053e 0xe94523816905d2 0x10dc07780f701e6 0xec45a183cf07a6) (w 0x12cc3b580d90852 0x61422e841305a2 0x1e043d380050ea2 0x16b43b5409d824e))) (q (q (w 0x1e9c002816701b2 0x27604e81271002 0x10a2093c53b09c1 0x104c59785450742) (w 0x138c1e48ace8253 0x10cc19a81770252 0x2742098127100a 0x616019887c824f)) (q (w 0x484271806306f1 0xb462ad8812845f 0x182c27e84610b3d 0xde62b2882a864f) (w 0xa7414d8ad1064d 0x17ac16843278852 0x7c00d802085a3 0x9dc17943a5802a)))) (q (q (q (w 0x100c04180af029a 0xb1447f84f8815f 0x25dc1aa83e0858b 0xf86263884487a7) (w 0x1dfa230c5f10dee 0x3bc41984b38b5a 0x49c52d809d100a 0x14ee2068b4a8a37)) (q (w 0x296c2e0c97f0965 0x27455881270a36 0x186e09586ce8a37 0x18c626684d51621) (w 0xc9c31ec0330415 0x5cc3704327853a 0xdf403180790242 0x10cc1ab8429067e))) (q (q (w 0x10bc20e845916a6 0xa4404e85b50826 0x49c00287430a36 0x10a41938426824f) (w 0xb9c0ce8298864f 0x1abe06c851a8d37 0x184432883d500dd 0x37c2ff8607000e)) (q (w 0xa1c14f81210066 0xf5652382e902d2 0x13c513800508c2 0x109c1d8846b0866) (w 0x201407984130852 0x2a2c0fb837a88c3 0x10a419f8a3b1066 0x131c18d815d025e)))))) (q (q (q (q (w 0x104c1ab870b02fa 0x10cc077800d080e 0x1abc23088050826 0xf5404e851b024e) (w 0x109c21483b101e6 0x13c51380050d5e 0x146c40284130866 0x49e04e8ab1013a)) (q (w 0x2c221eac01b1681 0x2b3a230c03305ce 0x4a60bb84e10252 0xbb609382ed0ed5) (w 0x1f6422c8177045d 0xd5c2da842f083a 0x364214833f0866 0x153c561422f8826))) (q (q (w 0x26b43f983290526 0x181c35d80070ca2 0x10a41d885450416 0xc9c143859b113e) (w 0x201407b80f301b2 0x104c09382ed0f4e 0x2d2c3774293813a 0xcfc013812102e6)) (q (w 0x198c22d8af50526 0x10a426c83b106ae 0xd6406c80050ea2 0x227c3d3822f0866) (w 0x27409382ed0826 0x11c40c2829e845f 0x3dc3d3822f05d2 0x227c1d8809d100a)))) (q (q (q (w 0x104c17680d90852 0x1d5c3f74185824e 0x1e042198357030a 0x1d4404e84131562) (w 0xe5204ec127000a 0x257c1d685450792 0x12a408880d709c6 0x63c5564127866a)) (q (w 0x8be3ab86ca830b 0x71c322868106bd 0x147412880510527 0x104c21b8819055e) (w 0x1404e8307095e 0x1474128829285db 0xc1c2ed88c907a2 0x104c219804f000a))) (w 0x149c09d100a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544992735355641897),(3,55528894341140),(4,1026920227353051177),(5,15089819494550180372486),(6,756671264831758421),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(26,7674638256168252850309),(29,118761216065669),(30,98967322140813),(31,1040433780048076967),(32,108312969494662),(37,8523726907),(43,15503270023),(44,1035923583082487951),(46,104465886920727),(48,7305658333200229924999),(66,5131994378353703164645150538383414),(76,67102983767830900373586054),(78,4649124500410815144021),(81,15089936610131060293671),(82,1013430876867526816),(87,42041298004417267048426539611791171720),(94,26297162090371741957390355),(97,118209647976595),(103,1823994134915096582),(111,30225949706249592599814150),(125,47832917008403),(126,468430991934283783),(138,172881056573557672137484684199246769995780),(139,2854801676432688159676591173902785701699682358),(146,245019256846076880535025400744721302872068),(147,314468810091766587698750611477),(148,262472608248006018795557109783),(152,999920078253432979),(154,100616454529047),(165,7564052382712138514580),(173,1153047412648550576),(177,8302034753247149031569),(179,32039744336098754493218836),(193,572024229395554336),(194,1067443828376248418),(195,14351828127814722674706),(196,1787965339640979460),(204,3837377684775725506565),(208,722988418740655753939327975428),(209,10773348923201055662084),(210,10773348927599370608644),(215,828761848849604741),(216,810742502202318980),(217,1026919682631049348),(221,140754603008175),(223,163425616602537183589726994436),(226,10846928735012546469894),(227,10847144907794660253702),(228,105015642783906),(229,10847144912193109417990),(231,127006881996969),(236,819750800968704134),(237,1035923583082487942),(241,15302303844),(249,454896551270432809),(250,17614360195764928077464284904494039061),(261,247613700556306142509884555268),(264,1416241616613679270966477313500772560546471959),(265,38085074311363111413989420),(268,262463237744594295481530769412),(270,103915929854108),(271,752167665607172197),(272,1148548762702717136),(273,102266259734690),(279,59848580340443732211957862),(286,140753461969069),(287,104465954168995),(288,130855843766437),(290,76471494859125663271723153),(295,30239925592079),(297,990910679573176468),(304,77077507516117049029140630),(305,131404995559591),(306,1067410293204492356),(312,2150158271677774314969489413120046),(321,34088820334630),(327,1459221259950268420),(329,36573917221512203092009015),(339,932341890627543180),(340,441397847418920998),(354,9408979015304477073461),(359,144296340851476987808024374821576117501972),(360,631425892711026211776493756566),(362,123709555261636),(364,1135011022027194523),(366,103366643867802),(374,299613529878632471329365221398),(376,851279847053607069),(377,1139514621251829917),(381,119687567288493311217205314),(382,32988100558865),(393,1148522920622260386),(396,631425893412187144059192344604),(398,140754603008225),(408,80273342496835),(412,224307217989731),(413,887298196832829572),(414,896305396087570564),(418,118210252169382),(419,1468220762757849094),(426,1026937276964839556),(430,6612337908430164117279736797970438),(431,1468229558850871302),(432,1648386740299874350),(440,1035945575865442438),(444,1076417492459233350),(449,1567305453124837404),(450,127008023109777),(453,3837377684775725842509),(454,6612379995671306050116424070217734),(456,140204712845502),(457,1567311500640231452),(458,15053020595190753755202),(460,923326993851793540),(461,8302003224201131196573),(462,932334193106534532),(464,37935298805765),(465,986377388634980484),(466,981897982155915292),(467,119860593524899),(470,53332622811168),(471,468429892288651341),(475,17613609726801645310645872814238875652),(481,990910679572062229),(489,313097664906103861118466553564010214727816),(490,981897982156013608),(491,15973802199),(492,9445804942310728138925),(496,1153061707440685213),(502,123615875158396114588303364),(507,1071978770998018193),(509,1013429776952729733),(515,140204712927415),(546,122060287959175),(551,136904298913942),(560,2028411816040115190003808122060806),(561,52232909922324),(562,1349336659091600942988275394019983037609164804),(567,17114652887),(601,12215296054),(602,140204645736550),(619,1004372540053184550),(633,1153045214564909216),(636,140204712976574),(640,4021795574921199894572),(645,572024229395554366),(659,30225949706249592599789572),(664,130857387614374),(669,1013418780964233361),(674,1842020080779714564),(675,1153060608667254845),(677,200118431940684),(678,200118431940652),(680,1639370194458083372),(689,9445868003702574022860),(694,31435797989182994966487072),(695,314470321470415540720478142508),(703,1144045712428351662),(706,98531217857769513719308294),(708,855784546662424726),(735,8523287566048020906046),(736,55919497423524017543487542),(737,7181320242),(755,1121523314164293729),(756,123615875099849318895640596),(765,1751936540138848260),(766,16710443045),(767,1769950938648330244),(768,1787965337157812228),(769,3726656680787848798228),(770,1751958533056086060),(771,1823994134176776196),(772,3318039),(773,1842008532686258180),(774,69826370846779),(775,19948751844240868136501252),(777,3252489),(778,3318025),(779,29140078370836),(780,30831150566895094356574212),(781,6641535016898080571444),(782,3318029),(783,30239321489415),(784,3318031),(785,3350799),(786,50583239319571),(787,207993875794555023565875363844),(788,8275485590897981956027835883208736),(789,25994340335139282386731012),(790,16979525716),(792,1148541065248735328),(794,3252517),(795,32040223960462316294815764),(797,1010197459362776192571587182654),(798,2028451434957370807081445693210630),(800,3252519),(801,468429889805295621),(803,3350823),(804,1769972931565568044),(805,262462330902642123870004674578),(806,1783483730447679532),(807,141574248110166344176815814798035784974340),(808,1819512527466643500),(809,1842030525603495980),(813,14352044320389790793794),(814,14499402080404399087634),(815,21103644606216427290403542375573471260),(816,14499618272979467206722),(817,262472305979671133941301526556),(820,140754602959055),(821,172881056005563541084963187352185109266436),(823,1648378493358686257),(824,468429889603969032),(826,8043748802220791185540),(827,3252549),(828,3318085),(831,3252551),(832,3318087),(834,14942340130748496445506),(835,1040449724577095816),(836,2150175606465433851069546549665796),(837,3689691126247949647876),(838,76774722528260949912895504),(839,3318097),(840,32039854998555396720312336),(841,140203236507838),(842,17114652870),(843,3318109),(844,436900846203625504),(845,55528894382125),(846,3318111),(848,22541464928263),(849,80273342496875),(851,9335079391288017813558),(853,756685010740740136),(854,1026900988382969956),(856,954843394345042004),(858,138548264091780),(859,1643850149081956356),(862,1143994578694602878),(865,963850593599782998),(868,819735405523927094),(869,1035908187637710950),(870,1008886589873487968),(871,810728206269186100),(872,85771570913308),(873,657604719426961424),(883,436899746557763616),(884,8302034753247149424800),(888,3984965149811403989012),(892,9335079443514820132892),(893,3837377668281373466665),(899,5963328036398969960842355181682711),(904,1153060607592603709),(907,1482859),(908,138548934582325),(909,2150098844208105591415719610859524),(910,6510051376),(914,118210789040223),(918,2150098844208105591415721020260358),(920,1153060607593250989),(926,1117012568181407864),(933,47832446869511),(939,127006882062505),(946,262474118076930293647676858374),(950,29140279623709),(957,117110270566547),(962,127008023158934),(964,9445746397716005191887),(966,140203236188329),(968,532369834232716843631435153543),(970,69825297080375),(972,79791317906538344745058308),(973,262468981064678267941168398340),(974,743151119899574340),(976,1116972980930379896),(978,17114652838),(980,382843355748802580),(986,1013431976379195575),(994,1819524075560099884),(1001,139103590449316),(1007,91813382119446),(1012,554003234286264358),(1017,468430992672546863),(1019,279256165937225769),(1021,262474724200294771623815618598),(1025,6936804533563372576901),(1026,51682885672982),(1027,69825297276990),(1028,441397847687389234),(1029,46733271146546),(1030,46733271162933),(1031,1148536666665377990),(1032,46732801212438),(1034,14905446622258300067881),(1035,47832447057940),(1036,572017629976780822),(1037,1013432525396541492),(1038,51682885484599),(1039,34088551882774),(1040,50583374045204),(1041,6936791011218812985484),(1042,123709488226454),(1043,3691421725),(1044,1482872),(1045,495453140528439366),(1046,12950091770787864870978),(1047,7932847631706153353351),(1049,140200082071702),(1050,15503909030),(1051,127008090284182),(1052,6510313552),(1053,572017632124526614),(1054,69827176415287),(1055,8412724170455587283040),(1056,30240126828564),(1057,2039860),(1059,139100301197364),(1060,16979230772),(1061,262470492037476332793191841836),(1062,16979525684),(1063,968383332164452484),(1064,101167351906367),(1065,2150190453584585897409895756611588),(1066,1121523315238346888),(1067,1153060607593390268),(1068,1153060606586618013),(1069,972894631258988691),(1070,53330475032593),(1071,572011034853392434),(1072,47834460618772),(1073,69825498669118),(1074,77380587521269540660576461),(1075,46733808001044),(1076,1144045712428294318),(1077,1153052360450875589),(1078,1153060606787821737),(1079,572010484828921878),(1080,32989040254996),(1081,454896551270359060),(1082,69822679760934),(1083,118761551667336),(1084,45633759518740),(1085,69825297047590),(1086,144296839291692997547935750815164783443972),(1087,53332018634781),(1088,32989040255012),(1089,262473514794756239832709087236),(1090,572010484829143110),(1091,4464575992130506661895),(1092,69822679744544),(1093,139103120875677),(1094,4058752127206357917734),(1095,34088551882790),(1096,3837386693623106936873),(1097,3837377660034230853670),(1098,69822679785510),(1099,54431530385428),(1100,436895898602479645),(1101,896286151345365074),(1102,6510329948),(1103,50583239802933),(1104,572010484829044791),(1105,120411020517526),(1106,98966516178965),(1107,6509723656),(1108,8191210155471317213334),(1109,123315119551120691188826178),(1110,468430992873545735),(1111,855785096551333908),(1112,981897982156111924),(1113,46732935602212),(1114,67623992074260),(1115,17249017982),(1116,122060556427421),(1117,140202498285725),(1118,53332018757661),(1119,7674638254518985392264),(1120,46732801359908),(1121,104466222637213),(1122,1121500773102297238),(1123,69825297104947),(1124,572008833883758630),(1125,238715522013962260),(1126,141304223744096),(1127,47834259308599),(1128,436895898602283028),(1129,436896998315434013),(1130,436900846605959197),(1131,7342659925882056720471),(1132,2150170653798360943369593620054020),(1133,6494042131851214160008),(1134,50583239802909),(1135,12839352759550854438940),(1136,140203706245310),(1137,981902380337037398),(1138,47834460635158),(1139,30240126844950),(1140,391851654179504150),(1141,16711843924),(1142,29139205685253),(1143,47833453879334),(1144,7674624745369370738828),(1145,86321730322579),(1146,117108525678739),(1147,1157564204535513140),(1148,140754603065559),(1149,454910295635566633),(1150,17047691390),(1152,69825498677335),(1153,752158315597078564),(1154,819740899793092629),(1155,1013428677844263110),(1156,1040455223679320279),(1157,972895730301067411),(1158,140754602959038),(1159,109413756493959),(1160,1819512527466668073),(1161,441397847553171511),(1162,47831507435527),(1163,9445746396616225038496),(1164,9445872500154570481824),(1165,1153045214162182304),(1166,9445746394417134698656),(1167,9445746394417134690464),(1168,127005942538415),(1169,8707854109071897624645),(1170,1013431976379195542),(1171,846777897163235461),(1172,828762946817564807),(1173,8191210148874247389329),(1174,1319609671501783044),(1175,140753327890608),(1176,495453140528439334),(1177,1148541614534877334),(1178,140202632265839),(1179,8301827554674377588872),(1180,468430992873930790),(1181,252559716987521837668862312452),(1182,123709555261576),(1183,64079746868077093224218708),(1184,16711950520),(1185,1040455223477338247),(1186,1153061707238965410),(1187,17594132267013),(1188,495452590638030889),(1189,69822209974304),(1190,139102919516317),(1191,15503646895),(1192,69822679752751),(1193,127008492937366),(1194,9445881514498435940514),(1195,4161200147),(1196,10805764116),(1197,53332421550148),(1198,572010485097168925),(1199,572010485097603104),(1200,140754602877118),(1201,1153060605445120093),(1202,4501460462632102674469),(1203,47833453936695),(1204,32038784983802034472189980),(1205,118761685704839),(1206,140202229817551),(1207,1117015317564457080),(1208,981897982156251301),(1209,110621398422651286210592814),(1210,1144034165945630846),(1211,7674638256169058181253),(1212,121501739794452),(1213,1117010915222388856),(1214,69827176046639),(1215,55919571480725637013626965),(1216,34088820146205),(1217,140754602934455),(1218,140204712902839),(1219,122060220711095),(1220,2576128491365168170659189658861612),(1221,1157564204669730870),(1222,127008492937429),(1223,122106193731485717961637917),(1224,3099395315889445421062),(1225,122060220833942),(1226,140204713033950),(1227,468430992873914404),(1228,140204712902846),(1229,463926292258414633),(1230,999917878961037335),(1231,4685941425713019543593),(1232,1135025315879510148),(1233,8523595835),(1234,1482836),(1235,30239858483222),(1236,468430992672219143),(1237,84023517546414327094984713),(1239,46731995906053),(1240,486445941273698340),(1241,262473817100029646078455365636),(1242,2765580996633101165590055642176848905862545412),(1243,3837386691975785865248),(1244,1837514832556367876),(1245,1040450275608494216),(1246,140754602877111),(1247,136354073288824),(1248,138553432137854),(1249,1153061707843240112),(1250,486445941273698372),(1251,53332488609824),(1252,2150165702038093121384051967574020),(1253,4021809092317285990449),(1254,4021732513529488326700),(1255,8523702366),(1256,15944260919304),(1257,633901773380108981306104496285),(1258,140754603008222),(1259,140204444541150),(1260,140754602934447),(1261,122408425186410819356295234),(1262,119688342092277903713206338),(1263,15503843494),(1264,1004420928631717972),(1265,131400163115070),(1266,140202162454711),(1267,7674633752568625479820),(1268,972891882479747205),(1269,14497276111),(1270,8412688191692588777604),(1271,1040440377788924038),(1272,120411020517574),(1273,8412688191693260423366),(1274,1148556458747240655),(1275,936844940499099788),(1277,8412548563055132721192),(1278,3837386693622704234528),(1279,549493036985049138),(1280,1468220762757849127),(1281,56628540227631),(1282,17614360195764928077450771906454241284),(1283,468430992672694351),(1284,1765480330611507246),(1285,4026900497),(1286,855785096552505513),(1287,1148538315999994054),(1288,55531511914501),(1289,53332622876701),(1290,136905171460193),(1291,824251100920053800),(1292,8486358059002946240680),(1293,1035925232349929606),(1294,9445872506202488479932),(1295,1153045214564901024),(1296,5839020087),(1297,15436521574),(1298,46734747664437),(1299,5704802357),(1300,1946337300),(1301,463901001544704022),(1302,53329870954518),(1303,6509740052),(1304,572010484829167645),(1305,1153045214564942039),(1306,990910679572783237),(1307,8302034753247350358161),(1308,9445746397716004733073),(1310,67),(1311,15973802191),(1312,549493036112338997),(1313,855785096552431751),(1314,29140413816852),(1315,46732801359901),(1316,46732935602205),(1317,1153061708313141438),(1318,140754602811582),(1319,76472970819351034742751408),(1320,1013431976714764448),(1321,14227628085),(1322,69823015346224),(1323,118761685901462),(1324,17593662578695),(1326,69827176546359),(1327,1121523315238158504),(1328,69822679760918),(1329,69822679785494),(1330,47832917008437),(1331,1153052360450580625),(1332,69826371108919),(1333,688195),(1334,15101255815),(1335,8302034753247350726816),(1336,1153045214564941984),(1337,22542136016913),(1338,77380661308244735987212496),(1339,8302025743848535875744),(1340,1139534415481462938),(1341,8302034751047790600349),(1342,69824827285557),(1343,436896998315450421),(1344,7563957791726800871560),(1345,17114833071),(1346,6510067760),(1347,441403896880578610),(1348,123709555245192),(1349,140200014823574),(1350,906210194384796718875747663942),(1351,140200082071718),(1352,1040432681274646678),(1353,423386197419933718),(1354,981901280825409620),(1355,29139474292756),(1356,14905446627756328017964),(1357,15053034108739421585474),(1358,2576128490155799620174094440783916),(1359,727940178971584252433408524294),(1360,1148556447135899687),(1361,1153045214564942040),(1362,1837537925454880826),(1363,391858251249393671),(1364,1468229559052197894),(1365,539804123523457941504101761078),(1367,1013428127618597000),(1368,51682885673015),(1369,140754603008190),(1370,1013431976379072662),(1371,4685909891720273322016),(1372,122609573044256),(1373,1153060607928934576),(1374,544992186539229222),(1375,544996034964398118),(1376,544992186538844167),(1377,544994935452770340),(1378,4161085457),(1379,1035953266741813289),(1380,1116968032187777040),(1381,8486529173794392449040),(1382,454893802491289620),(1383,123314344747336099095494722),(1384,454892702778163205),(1385,468430988847120391),(1386,1148557009174143198),(1387,1153060606787821713),(1388,1153060606586691772),(1389,9445746396616224669841),(1390,33539064520742),(1391,3837386668333064380454),(1392,47832446959624),(1393,1153045214564942037),(1394,51682885648403),(1395,9371702663459204046949),(1397,138553096519884),(1398,454892702174257172),(1399,14315123789751604518916),(1400,51682885427238),(1401,13429698115552707969092),(1403,69826371084375),(1404,30830486412040401280090116),(1405,2576128491667288936085707345477676),(1406,46733271195701),(1407,8486529194685113376822),(1408,12876304794493026664514),(1409,117662039179350),(1410,262463237744553761983627837444),(1411,1035947774888738918),(1413,262460819745340580137078677510),(1414,572017631654699070),(1415,436899197473169440),(1416,1008926177124515936),(1417,140754468847821),(1418,262474421895012378518772949070),(1419,14905446626106859135008),(1420,4058752127205888016406),(1421,1153060608197394608),(1422,454892702778335252),(1423,116558701961237),(1424,1121500773102198934),(1425,8117540287063663362181),(1426,2150158270771006118243477641142318),(1427,1148557008301703358),(1428,262474119257666047147430658054),(1429,463904850171043881),(1430,46732801130504),(1432,3837386668332997222408),(1433,130857387212871),(1434,123616465476733269268643844),(1435,6125021676485269176348),(1436,121502545084448),(1437,15033868384),(1438,121501739794500),(1439,125907236135081),(1442,139100435546166),(1443,140204712976567),(1444,1819512527668027438),(1446,468429893160902701),(1447,138550545391637),(1448,9335065933273747816608),(1450,1842030525804879918),(1452,2150190453584401461496005454520324),(1453,9298194932881251147846),(1454,83018967064646),(1455,9445746397716005126301),(1456,102266461036706),(1457,1026919677798555669),(1458,140200082071575),(1459,1148519072330416148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6bc17881c91419 0x41c36643279006 0xd0c1f6451b8202 0x153e00284130846) (w 0x1abe04e84a91675 0x1b6e06580d70c15 0x45a167c54f059d 0x51c097800f1316)) (q (w 0x58208bc17d0932 0x25c1f983e504ce 0x45c0428aab021e 0x51c0a6812f0256) (w 0x24140be849905ee 0xd5c25484a1085e 0x153c1ca4085813a 0x208421486370762))) (q (q (w 0xcd425784ad010a 0x1dfc209809d086e 0x16b4193870a810b 0x2a4451140978026) (w 0x10c1178101021f 0x32c20986db166a 0x2a4208bc0d3012e 0x10c35a87ed0202)) (q (w 0xe2c27b835f0b5a 0x35c08b8683072a 0x104c069809703c6 0xcd404e84af095a) (w 0x45e2d8897f06ae 0x20841d882cf0729 0xcd425784ad0852 0xb3e209809d086e)))) (q (q (q (w 0x21416781170019 0x2163578413086e 0xfb408bc1690741 0xbde1d883950cc6) (w 0x167c19582cb0cb9 0x13dc31f85d30b9a 0x78c51187071056 0x10c400284130222)) (q (w 0xccc17b42cb81e6 0x2a4416588210852 0x3bc259897f0b62 0x340028413010a) (w 0x27425784ad0952 0xb2e07c82ec810b 0x17a408d4085810a 0xe54254866302d2))) (q (q (w 0x12bc25688210762 0x104c06284290666 0x1f6a042c085013a 0x71449842ed8b62) (w 0x140a17bc3090b9e 0x119427b838d1396 0x6fc0f1868306b2 0x35c06986db1446)) (q (w 0x3bc4d185b11522 0x1094219804f066a 0x201420984290166 0x27400684b312fe) (w 0x217c58a4327810a 0x43c0f1835909ee 0x3bc25984130b62 0x78e17b8466821f))))) (q (q (q (q (w 0x10cc21185c1021d 0x6fc04e88050826 0x268c00680b30062 0x104c219804f066a) (w 0x214193809d100a 0xbb654882ec821f 0x192c359854b0469 0x2bdc28b859f030e)) (q (w 0xc2419083230b7a 0x4840b4865f0cc6 0xcc01682ed06b2 0x268c20980270686) (w 0x1862016c3b1066a 0x11f443e82eb0f32 0x1a0c3528611071a 0x182c2ff81bf022a))) (q (q (w 0x10cc02783351346 0x16c43ba41158826 0x104c219800d005a 0xec408a834301de) (w 0x214402810f1042 0xb61938005013a 0x25fc0d687d30efd 0x4541a1802d13f6)) (q (w 0xcfc402800d000a 0x43c41083b1010a 0x20140798327013a 0x193c105400d810a) (w 0x9c453402d8826 0x43c00680f3005a 0x10cc0278335064e 0xa4c04288050826)))) (q (q (q (w 0x23dc538400d810a 0x5f43b4802d8eba 0x10a4212846b114a 0x12a43ae84a10826) (w 0x1b5a042c00d013a 0x5f4016410f8a76 0x1d7425088a50932 0x343b4809d0952)) (q (w 0x198c08b8124830f 0x61c41082cf0762 0x12a425684af010a 0x2160068755013a) (w 0xb208bc5930bb1 0x21f4016c3a91036 0x5f41c18af9071a 0x1d740df86830d4a))) (q (q (w 0x49c06b80d30db6 0x2cc2358769114a 0x343aa8429084a 0x104c219804f1346) (w 0x2ce04e8085100a 0x9c0908173021d 0xcfc1ab875d022a 0x3cc39b84130866)) (q (w 0x1a62087c3b10846 0x104c219812902ee 0x2be40f18394822b 0xaea092c5ff0c7e) (w 0xd643b0812783a6 0xd0431d82ff024a 0x18bc09186db01de 0x34c02780310c02)))))) (q (q (q (q (q (w 0x1d5408a810f084e 0x2cc39b87530866 0x340798413000a 0x27404289a3100a) (w 0x48c016828e8247 0x1b6c24c817d0cf6 0x43c2138031114a 0x2cc3b481150eba)) (q (w 0x2144028433009e 0x343aa809d0826 0xb2c149400d800a 0x104c512400d801a) (w 0xfe4278402d801a 0x22a411140858bea 0x25f419440b38392 0xa3c00387c515f6))) (q (q (w 0xa7c2cb82870066 0x108c00682e9148e 0xec432d86730d0a 0xccc04e84ad095e) (w 0x12b425483b10cc6 0xb4199809d095e 0x43e0068413113e 0x4840198321053d)) (q (w 0x84407980df0416 0xec421183330826 0xccc32f8123809e 0x48c46341258762) (w 0x9745894123948e 0x176a094c2f31576 0x45409241878ade 0x104c21983330246)))) (q (q (q (w 0x43c016800d100a 0x104c44f402d813a 0x68a006c00d005a 0xb614e829b045a) (w 0x6d40e985210fcd 0x1d8a04ec5410a7e 0xe4a087c00d0e2e 0x9c0b483ed0d4a)) (q (w 0x1743cb811d0236 0x101c3fc85d705fe 0x227c04e853f0fa2 0x1de43fa80d90852) (w 0x1504209859f050a 0x150c08780050e92 0x3bc5454115801a 0x13743fc811b0247))) (q (q (w 0x227c04e81150952 0x1406c87490ef2 0x104c2a1859f050a 0x456006810f0a82) (w 0x17540778a8b0ff1 0x1de404e8115100a 0x150c209859f050a 0x343a485410a7e)) (q (w 0x1e82002c10f000a 0x1c22006c1070202 0x34c380410f81a6 0x496069870c822b) (w 0x4f20d1c3b10cc5 0x1cf203dc47900f6 0x384479413d890e 0x78e0b48708837f))))) (q (q (q (q (w 0x212108c4c50e79 0x43c2134085898a 0x8d6266873c821f 0xa4e43e83430851) (w 0x10ca165c173102d 0x2b52167c359095e 0x125c09e42ed8af6 0x15541a5850e827b)) (q (w 0x8d626a823485ef 0xc8e37a88a511a1 0xc9e24284951161 0xd7e1be83570865) (w 0x1e821c5c5650a59 0x29f43be438d8256 0xf960e48b208727 0x1ad21f6c90f0679))) (q (q (w 0x10a21fcc101020e 0x9f42c5442389fa 0x11962c284de8863 0x13ca233c4010b21) (w 0x5f426384b388ae 0x13f60e18b0489bf 0x10a21c5c3570715 0x145e14e820b0066)) (q (w 0xc29dc4731105 0x152e28b8429084e 0x109a29dc0010a75 0x23020d1c4290346) (w 0x118606c829b08c2 0x1c222a7c26d0659 0x127c057457b948e 0x15c45898234815f)))) (q (q (q (w 0xc0454c458593aa 0x15ee24c857a8b83 0x12ec39e812910b1 0x1264397808514e2) (w 0x1a42a2412982fa 0x1ec1ca811b0242 0x12bc0b482e901b2 0x11ac08745cd895a)) (q (w 0x1734375817f1472 0x1c243cf84130942 0x15fc0e48126821f 0x172410e8b1310da) (w 0x12ec39e84050ab2 0x101c3978a71010a 0x23b2093c41312f2 0x1ec1ca854500d2))) (q (q (w 0x1ee06c816905d2 0xa7a10ec1c90575 0xa7a2e6c7a90c7a 0x260c3ff45d9804a) (w 0x1baa2f4c4a10952 0x5f42508a390596 0x3643ea857b0faa 0x29243848ab1050a)) (q (w 0x15ee1608a908597 0x1c32308c12b0291 0x654335461981b6 0x18ee1838b2a8c5f) (w 0x22ca31ec17514e5 0x232c396464b832e 0x197607c88e68c9f 0x197e14f87110de1))))))) (q (q (q (q (q (q (w 0x161a331c4ff0851 0x171c39e89bf0ae6 0x2c34145c7891a 0x1196209842708ca) (w 0x14e437984990e85 0x14e43e6466b8df2 0x16a439346738e86 0x1f9234cc70f0a72)) (q (w 0x15f429546af95ce 0x1d7c29c87368afb 0xa6c09c80bc8e0f 0x104c06d84270a2e) (w 0x258c37840bd850a 0x16a43f04139884e 0x19760de865c8a2f 0x82a388c40b1635))) (q (q (w 0x149a105ca270512 0x21821d0c8610742 0x149e002884109fe 0x150c2a08a410ec5) (w 0x1c562098a2102ce 0xfe111803f0af9 0x15f62b8857312e9 0x88a38bc55b0445)) (q (w 0x1f14196472d862a 0xd0c30387979222 0xb8407b80f30852 0x23ec0bb811b05ce) (w 0x1e7c3f8841301b2 0x16162f585848f33 0x28fa3e9c13308d1 0x4cc16e48138ae6)))) (q (q (q (w 0x1cf42e4855b0446 0x28c438488590b8e 0x204c2d087ff0e5e 0x12ec3e94133929e) (w 0x172439e855b0446 0x1684397849910b2 0x1c2417488fa85bb 0x253c09987d505ba)) (q (w 0xe4c2d08813109a 0x4ce2d087ff109a 0x213409982df11f5 0x17d43cc87d48267) (w 0x1f842c287ff0266 0x88a099c5a1109a 0x2a0c26a83a71186 0xb7642c89830636))) (q (q (w 0x25521c9c5351361 0x161617982f90af2 0x260a2e3c2df10e5 0x36409c4235846a) (w 0xa7209cc5350826 0x244444947998512 0x3dc07988530c0e 0x23ec08d82e705c2)) (q (w 0x65c283834302ee 0x1402283c53509ee 0x364283482188da 0x1e7c3f885f50faa) (w 0x141c2e381388a0f 0x1d9c3f081330fd6 0x16843b380d90b42 0x4e60b487008267))))) (q (q (q (q (w 0x2862099c5a90265 0x6d41c54507858e 0x4cc2d0874c8717 0x171e0e481608267) (w 0x1d363e688990e05 0x138a418c1c9056d 0x5cc090484587d2 0x181c5a4484d80da)) (q (w 0x18c6318898290a7 0x152c213853b0851 0x152e033811e8a77 0xc9c27789191035) (w 0xa1c42544ef9236 0x88c2b085c89037 0x20c1e2456185e6 0x157c1a5849f0806))) (q (q (w 0x101c165877c8abf 0x242242fc7d50bda 0x13242234873889a 0x226615e8a9090fb) (w 0x2242334c5ed0cd1 0x17d455d48918a6a 0xe6e0be839a914f 0x1c42259c5f70965)) (q (w 0xcdc3cd47118bea 0x22a611589cc8f37 0x2be2465c5371661 0xcd406f48f3866a) (w 0x137e2fb84de81bf 0x18c22c2c5eb0b09 0xccc4414631880e 0x220e19a8b288667)))) (q (q (q (w 0xb4204bc2bd012d 0x1c445274217842e 0x1c460e08ade85a3 0x2ba47dc5351125) (w 0x12406f40af80f2 0x23fe0b2881681bf 0x22742398b0f0525 0x5dc08d80f70826)) (q (w 0x226c3ff42938952 0xdfa44dc78d0eae 0x2d941ab859103fa 0x28bc21984010ab2) (w 0x1ffc2f585e9046a 0x104c44d87eb0526 0x1fc453f877d0f3e 0x11642d085a90fc2))) (q (q (w 0x1684217841d0faa 0x1c240778a2883fb 0x21b43978129043a 0xb2c3be81d30816) (w 0x16840fe84d90bea 0x227c238807a846b 0xd64093817f0dd6 0x43c08d843301de)) (q (w 0xb2c3be879f0826 0x5a43f584d90fe2 0x4cc2fa81290e12 0x4cc0fe85a10ece) (w 0x1ffa03dc5a10ece 0x136411a807b10be 0x16843b3813303fa 0x43e25d821080f7)))))) (q (q (q (q (q (w 0x2ca03dc5ad00f5 0x52093c1c91256 0x572094c3ff07e6 0x1541bd4133825e) (w 0x846031837a83fb 0x1daa11ac0d30de5 0x36c38242938c32 0x14447942cb8ec2)) (q (w 0x35c07c88cf055e 0x1daa1acc0fb0826 0x2bc1e945e981b2 0x2be207817b00f2) (w 0x16843b380d900f5 0xbcc42c407b8b5a 0x1866077889887a7 0x2b1c3a285330e8d))) (q (q (w 0x1d0c29b87ce8e8f 0x226e2d682c690bf 0x239244ec07b0b6a 0x163c1ab825b00ba) (w 0x1760ea85750a5a 0x136423588dd0cd5 0x36419088b483ab 0xf4427185d50bb6)) (q (w 0x104c25488850792 0x11cc23688828cd7 0x104c21a804f08ca 0x104c25488850cd6) (w 0x23241c585da88cb 0x14ea1c5c4a9110a 0x2bdc2ea859701b2 0x12a4442866b0a26)))) (q (q (q (w 0x161a29dc0050826 0x273c232466b8af2 0xfcc53b48838952 0x10cc1ab8528913f) (w 0x275425085710826 0x1ec00287470bd6 0x1ce429c8774916b 0xe2e183838a9193)) (q (w 0x1194467c5ad0e0d 0x12a444289cf066a 0x1d1c28884130ce6 0x1b8a19ac07b000a) (w 0xe84418817315ae 0x109c07980ef0762 0x1f7448a863710c2 0x1a64209853916c6))) (q (q (w 0xcd420585f5113a 0x22d43578707144e 0x2ca339c07b000a 0x3bc250855b02fa) (w 0x10cc2e486f300ba 0x26d416f82e911ca 0xd0c27f8341053e 0x3644308427067e)) (q (w 0x10740ea86730e8a 0x144434c85b50826 0x102c2fa84d90e8e 0x1abc3838a27066a) (w 0x16b403d8005116a 0x17453e88c880bb 0x1ec00288b50d5e 0x16a403d8005119e))))) (q (q (q (q (w 0x2ce513888280bb 0x18dc0eac4af06b1 0x52a19acab101f2 0xcfc0958429018a) (w 0x2241e2834d0732 0x52e2ad8401093e 0x8740a5888b0af9 0x1c3407784a105e6)) (q (w 0xdac46988e50866 0x1f6439a876b06ae 0x1e343ab894f0a56 0x52e02e81d30826) (w 0xd663b58a7f0f01 0x13345b083d9007d 0x15c44ea83150a52 0x1f6201fc5eb09f2))) (q (q (w 0x634295435986b2 0x1741ac8571007e 0xd5c472403f8296 0x8743ab80ef0297) (w 0x149c3c0835983a6 0x1dac205886d0bd2 0x1ec02e87e50e6a 0x17d418e803f0bea)) (q (w 0x14cc3f7403f807e 0x15642a343d98fca 0x14cc27f8b07053e 0xb743938584895f) (w 0x11ac257874d042e 0x1406c8861084e 0x3bc266831b149a 0x17ac4c184a1086a)))) (q (q (q (w 0x1d8210bc07b0826 0x2ba16ec75f0a66 0xcb40bc8acb0502 0x1704447893b048e) (w 0x33406e869b0c0e 0x2a9c14280c50596 0x1f9c3bb87cf0a4e 0x107421785330e52)) (q (w 0x289c02e81dd0826 0x2be03d800505ba 0x2bc3e68a7f0ee9 0xfc16e83d9042e) (w 0x1f3a057c07b000a 0x3642934217907e 0x1ec00285330eee 0x1be45af87028597))) (q (q (w 0x1a9c55380bd0816 0x104c20384c70596 0x2bc26c83d90bd6 0x1401f82dd144e) (w 0x1514455403f80f6 0xd0c4da88e50866 0x2184213833f0762 0x16d4209841d01b2)) (q (w 0x2cc3e880af944e 0xd5c29740bd8a22 0x104c3ae82cb910a 0xb2c3e643d983a6) (w 0x104c0e983d9017a 0x109454d8508817b 0xa5c1ca85930682 0x2bdc2ed8b0d0bae)))))))) (q (q (q (q (q (q (q (w 0x24ec4a8825114aa 0x2a9c07d80dd0016 0x1dcc18388950a4e 0x144420980b30fa2) (w 0xe2c3ae400b947a 0xe2c3ba40b38ea6 0x104c059800b0f9a 0xfc02e81dd017a)) (q (w 0x26d45ae400b80f6 0xe2419f8343043a 0x2bc43084270e56 0x16d4209841d01b2) (w 0x102c4368a270a22 0x1740e985f509b2 0x21b41ac40b380f6 0x17405987130816))) (q (q (w 0x2ce00585f5007e 0x1ec53e8779015d 0x2cc005851109b2 0x75438a40bd807e) (w 0x2f43a98307103a 0xfc02e81dd0166 0x3bc31b40b38a22 0x102c4368b63043a)) (q (w 0x1f743c7800b0bea 0x1740e980b30e4e 0x2c53e87748017 0x2e01f80b30ebe) (w 0x14cc3f384650f9d 0x1400582dd144e 0x1f32059c07b007e 0x289c3ed87dd0a76)))) (q (q (q (w 0x1400582dd0166 0x2ba059c07b007e 0xb7401f85330fce 0x136403d80050016) (w 0x128446340af8166 0x17340b2832114e2 0x3dc07983a108c2 0x109c31b83b108d6)) (q (w 0x2bc3ee8b6310c2 0x289c02e81dd0826 0xfc002800b05ba 0x16a405985f500f6) (w 0xfe28984328017 0x1ca2005c5ad0015 0x1cd202ec7270a66 0x18b203dc18d0f4a))) (q (q (w 0xb8445440af8016 0x2f60cb865e8167 0x1c14f819f0e35 0x67e02381ca81f7) (w 0x41c030c07100c1 0x1eea0e5c1d706d6 0x268c3cb41d5968e 0x1ecc0ea86070952)) (q (w 0xa7a1acc00b0f06 0x1dba1c4c32f03ca 0x16ac39f438b8b56 0xf6620c88848743) (w 0x24543ac861706b1 0x46c079812100d6 0xb8448843598016 0x11860c682b8884b))))) (q (q (q (q (w 0xe821acc5ab06b1 0x214419544658016 0xd661ac8464895f 0x93446488930ee9) (w 0x2d24488832d0b5e 0x1de439c838905c2 0x3cc232c6070ea6 0x2454090811b00d6)) (q (w 0xd6451e87390ede 0x1821acc0af0016 0xd62030c1d706d6 0x9ac4a5435982ee) (w 0x101c5a487bb0a13 0x1ecc3d686070712 0x2c03585ab0f06 0x149e09080f701e6))) (q (q (w 0x12ba29dc55b1439 0x1d0c418853b05be 0x118400585270e7e 0x12be2da82c701de) (w 0xe2430382e10f2d 0x17d43e8878b0c2e 0x58e0be81628713 0x3cc03583891199)) (q (w 0xe26257812101ee 0x12bc1c485f50e85 0x13ba1c4c0af06b2 0x1b436b817f11ee) (w 0x1cdc3ae84530242 0xd6400583890eb2 0x1dbc03584648713 0x3cc1c48a3d0e72)))) (q (q (q (w 0x2bc090811b008a 0x14e437843898016 0x17243d7854908cb 0x1bf424c82f90b52) (w 0x11843d681691062 0x12be2da82c70b56 0x16ac277c5f50f59 0xe240058359095e)) (q (w 0x1b3a293c0af01de 0x2040a680e700c2 0x1b5c37a88f505f2 0x5cc0b484911062) (w 0x118429387590eba 0xb1c005835901de 0xe240b280af0b6a 0x1fc0ab80a88a4f))) (q (q (w 0x40424c86b11472 0x103425786fd020e 0xd643d686dd02d2 0x1b4031838902ca) (w 0x2bc0058527023a 0x12be2298ada82af 0x55a293c92105e5 0x118441841578b56)) (q (w 0x16ac00584ee8a77 0x211c1ac815709df 0x18435541578016 0xbe4040814d01ce) (w 0x1244387883111ea 0x54c1fd80a880c3 0x18c0a28153825e 0x285c08e807f01ce)))))) (q (q (q (q (q (w 0x1b54379806101de 0x1d0c0b981690922 0x2c1ac81570e7e 0x59405785b5058e) (w 0x124425740618712 0x1dcc0b986d91316 0xe240b280610ede 0x582030c00b06b2)) (q (w 0xd662628157812a 0xe2624284951529 0x2c9212dc25b0445 0x201c14d81830612) (w 0xeb42ce85950832 0xfee25482cb1346 0x5a451481350655 0x12be4548504826b))) (q (q (w 0x273c165833707f5 0xba409a43378952 0x159446b852c826b 0x165440385d505fe) (w 0x1eea165c4a90596 0x5dc19b811b0246 0x2c2d588490f5a 0x1bf2091c06103a6)) (q (w 0x29c219bc4910932 0x1d5a1fdca950976 0x124479457d867a 0x274c2ac83fa8b2b) (w 0x5f41c4871f0bea 0xf7c09a86fd0713 0x16ac424852b0eae 0x1840e9800b0246)))) (q (q (q (w 0x1fc0be815280c3 0xb8c17586508247 0xf7e1368a8482a7 0x186030800b0715) (w 0xa6a1c5c1d30595 0x2ccc4b345cd850e 0x1f7c07c88190aca 0xc8443845e981f2)) (q (w 0x3e414282ab0236 0x197e00588488c6f 0xc1c2f446378c6e 0x18631b80608bd3) (w 0x192231bc41b1275 0x24ec31f841b0b86 0x1d2c11682c9038e 0x2b84438824d004a))) (q (q (w 0xa144208a65055a 0x18da2e1c0f9147a 0x20745498435061a 0xcba31bc0f9147a) (w 0x19ce173829f044e 0xe2234cc0510871 0xe26005817d010a 0x2141fd852710b1)) (q (w 0xcdc0be8389058e 0x1dbc3d6871f0dfa 0x184068800b0b56 0xfee0bb832a8713) (w 0x156c11181c91185 0xb1c49082f30b92 0x5dc270846b0716 0x16ac3b7871f0dfa))))) (q (q (q (q (w 0x34400583890952 0x4042be438980c2 0x149e2d587ac8717 0x13bc1c4457d8016) (w 0x20ec1e885948713 0x32406a81130872 0xf6446f43d18952 0x151434186a51552)) (q (w 0x24041e8811f01ee 0x2c51e817709c6 0x12a406a80d10a22 0x152a030c0610712) (w 0x18432f438981ee 0xf4607c886e80c3 0x18da030c5e900c1 0xf6607c8a930d32))) (q (q (w 0x2442030c5a100c1 0x13be197832b0606 0x16522a5c58510b1 0x10de21a8437094e) (w 0x128440e81d50edd 0x17ac27c89d505fe 0x18400585ab0f76 0x122424d88b080c3)) (q (w 0x10d620c843483ab 0x122618681b7111d 0x6a054c0910151 0xa7a1ddc3bb07ba) (w 0xf0e0cb86fb0786 0x264224dc28503e5 0x28aa2cac29f0512 0x12e44ea4637850a)))) (q (q (q (w 0x1a6626a89d88cbf 0xbb2075c0bf01d5 0x6f43fd42ed8986 0x8f611e83128d4f) (w 0x1a6652686990e59 0x1392355c153162d 0x9ac196447788ee 0x263a355c6ab060a)) (q (w 0xd82357c95d0d0a 0x1b5635f89491336 0x77e1c981df157d 0x7a2371c27b0445) (w 0x6f458c46f9833e 0x11fe580847e8e2b 0x65c0f985950df5 0x1c9e03589468b2b))) (q (q (w 0x138a035c06b11d9 0xcba394c4a9156e 0xa62395c2eb04de 0x16f441e4299902a) (w 0x1fe427c87e68e5b 0x11de1f584768e6b 0x181a39ccb4d1415 0x144c442474791da)) (q (w 0x2bda289c41915ee 0x4d201fc419007e 0x1764090413581a2 0x1d3606781528bb3) (w 0x1e361fa84010029 0x1e3e07b835b0871 0x28da3cbc41b15c9 0x9a452a47df8302))))))) (q (q (q (q (q (q (w 0x20565a689688ff7 0x195240ec3031301 0x20fe13a88318c0a 0x21b625f844d0879) (w 0x1fe418d87350fe9 0x42c3bc47358ef2 0x16a43fa486f8f86 0x1f7410f82b89107)) (q (w 0x1de429f886f1106 0x16843fa421f8e6a 0x87c445c7f110df 0x7140ee889a843f) (w 0x1441a386830c8e 0x83c1c7851f0a42 0x21bc3fa85410a7e 0x1f7210fc21f0e6a))) (q (q (w 0x87c44dc5330b52 0x1cd443787f10fea 0x1cd629b851e843f 0x1482437c17905f9) (w 0x22762a0853f0a6e 0x2092455c5ab0f65 0xb1c15b48b58216 0x24f2461c5b503ba)) (q (w 0x1f9c2928357089a 0xaec0fb81b503a6 0xbfc4618749056e 0x150c2d6810b0bae) (w 0x1f0c10f85410a7e 0x1fc2292c7f50ef2 0x14963fa85250b42 0x175c17f810b056d)))) (q (q (q (w 0x222a0c53f0a86 0x150415e87491106 0x1502441c7d10f86 0x1f9a2a0c5b5058e) (w 0xaec0e9809d1136 0x150c2eb82ff0fea 0x220c2a0810b0a7e 0x1de43e1821f0a4a)) (q (w 0x87e43c8426813b 0xeda04ec09d1115 0x17dc3eb41b7836e 0xf2c2cc8432876f) (w 0x12145514525940e 0x1d64005875a8a83 0x2be05787c68eb7 0x1c842d5800b0d61))) (q (q (w 0x1de600e80130032 0x1e2243cc3630879 0x1fa42eb4789897a 0x12f422688789107) (w 0x222e226891e90f3 0x5419d867505a9 0x226e226801b003e 0x1d043e385390f7d)) (q (w 0x238c0058a949187 0x233e25b85409193 0x234e44589591049 0xcea46bc48b1175) (w 0x46a46ec10d020a 0x23ba011c11f0046 0x2c9a0e1c1c306b6 0x1144d9435b897e))))) (q (q (q (q (w 0x23be508811b0242 0x17e34a805f0f49 0x1e6a479c22d03d1 0x10ac2138045004e) (w 0x148a47ac11b0242 0x2b0408f80470092 0x242613686909203 0x2c12487c9a70659)) (q (w 0x8c08f828b008e 0x255c48782ab055e 0x243e19e843c8557 0x24563b8800b0edd) (w 0x154632986bb0aa1 0x200217ec17305f9 0x63429746bb93ae 0x22c248dc72106ce))) (q (q (w 0x1d6a48fc4cf0992 0xaa4324475b8b56 0xaa61a3879b0cfa 0x64c1c9822b03d1) (w 0xab414586489243 0xaa41b089a90d7e 0x20b425842a9800a 0x24ae25f8ad4905b)) (q (w 0x2d6240cc3071031 0x125c53749318062 0x252e4a683a6928f 0x245a4a7c417084d) (w 0x280428f4917891e 0x16b438949558a42 0x42c545495981b2 0x21c4364818d12bb)))) (q (q (q (w 0x258e00c8013003a 0x2924bfc0470239 0x42c0934981881a 0x32c06b86069307) (w 0x264625e8444931f 0x17fa4d3c4b70889 0x1fcc4fe49ad8192 0x1c405447f389ee)) (q (w 0x13dc29a89b69363 0x27360058800936b 0x524e7c7f31095 0x241a4e9c49d0916) (w 0x8ac197490786da 0xc0441842338466 0x296413a483184ea 0x1924303865701ee))) (q (q (w 0xcbc19582490ca2 0x51416c814c8caf 0xb6625b8440828b 0x1ba216ac36705a9) (w 0x89c14f46e98926 0x168428b49d78452 0x276626087c88a2f 0x119a4e1c5f11385)) (q (w 0xd8c00a44678aba 0x99c11146758cea 0x424081890e93f3 0x90c4fc490f8882) (w 0x90e16b85910b1e 0x50a0adc40102b5 0xd2445849f9825a 0x241e48382d510e6)))))) (q (q (q (q (q (w 0x112448385af05b9 0x1b5c0ba811e920f 0x3bc4dd806300f2 0x132c45849fb906e) (w 0x26344fd840107b6 0x112c2d782dd0e0e 0xf6c483875c87b7 0x241e08186ce87b7)) (q (w 0x4821bac3750859 0xa603480a10052 0x2863b48341108d 0x1d8c452816911e9) (w 0x102c55749fb8dea 0x4842158063067e 0x1bd40b4875b114a 0xb542d482dc93fb))) (q (q (w 0x210c3b3875b089a 0x28064a686f485ab 0x11d4234812f0de9 0x281e27184e50942) (w 0x23ba48fc91f13a9 0x1d7423a88d50956 0x1d8c197826905a2 0x1d6445282df0ebe)) (q (w 0xbcc37a816907b6 0xb741b38707039e 0x1c4c42187670eb6 0x15c4589891e839f) (w 0x1daa48fc75b0bd6 0x1d9c16e891f039e 0x19bc54241cf9086 0x3bc3a98819060e)))) (q (q (q (w 0x28363ad8447130e 0x128425589db0d8a 0x1d5427284e308e6 0xd9c3af85330ec6) (w 0x5dc3ad83db0eb2 0x1d9c16e891f0ed6 0x11c1574a179086 0x1d4c3608601060e)) (q (w 0x42c50680cb023e 0x12ac22388ef01de 0x1d542708a110942 0x1b060bb875b0ec6) (w 0x1d5c0da887b0ea5 0x285c36084db0a5e 0xd9c3af85330e0e 0x1dac3ad83db0eb2))) (q (q (w 0x210c3b382dd123e 0xb5456c89f28d83 0x1d7447b840b089a 0xd9c1ed81cf0d82) (w 0x210c3b3875b05ba 0x23dc22688ce839f 0x73a16ac75b0eba 0x11d44fd41cf8b52)) (q (w 0x20c45f42dd8dea 0x21c1e243db80f2 0x2d341974087869a 0x11b44d1898904e2) (w 0x134c27084e30ed6 0x148c12880990942 0x1d740bc882b136e 0x73c3b18755014a))))) (q (q (q (q (w 0x1d8427b836306ae 0x1b5c2d4875f06ce 0x40c2d587590752 0x127c04386cf0256) (w 0x253433a84010ab2 0x2663ad83690e26 0x11b433089891411 0xd0c4e2417989c2)) (q (w 0x257c4ee85010c02 0x5e425089950ed6 0x26dc3f985650e72 0x5f43ae89011056) (w 0x1b3c058809902ca 0x16ac24f8759010e 0x19d41d484010ab2 0x1c4c3b18755129a))) (q (q (w 0x13dc1b48357039e 0x1d9c3ad83670ec2 0x1b5c2d4875f1086 0x1d5423b89da8133) (w 0x13aa0b6c16d0ec6 0x23dc205844d064e 0x54a0bcc75b0eba 0x5bc3b1832b02da)) (q (w 0x174c1b184a102f2 0x1d6c1b387610ad2 0x26543b5416d8dea 0x20ac250856502da) (w 0xd5c2d4875f039e 0x5b63ad83670ec2 0x5e40b788d5108d 0x2352193c75b06c6)))) (q (q (q (w 0x16ac3ae875902de 0x1bd40b683270982 0x26636b875b0132 0x5b63ad810b0881) (w 0x9fc11183110689 0x163c0b7c71304f6 0x148c0da8099081e 0x1d7c415856509ee)) (q (w 0x1d840e783570b52 0x299a193c75b06ce 0x267c3a94477881e 0x26423b8737064e) (w 0x20ac2b289950ed6 0x73c1ab85a90ebe 0xc9e3ad83670ec2 0xd040bb8691140d))) (q (q (w 0x19d4225845b0eb2 0x15642e2816d138a 0x1c4c3b187550a92 0xc9c2b380990136) (w 0x1dac39b899f0ea6 0x5e44158565132a 0xd5c2d4875f06c6 0x1d6c1b38761039e)) (q (w 0x267c3a9816f0b16 0x6d404c840f0e6e 0x26543b584f70a46 0x16a43af882b0aca) (w 0xd9c3b081cf06ae 0x614100409b8eb6 0x26c14080790b16 0x20ac2918565036a))))))))) (q (q (q (q (q (q (q (q (w 0x1d8427b8357039e 0x16a43af875b06ce 0x80204dc099081e 0x5b603c82810f3a) (w 0x13dc0b681b51271 0x73c03c8381067e 0x1d841ab85a90ebe 0x10ec04c840f06ce)) (q (w 0x1d4a0b6c75b0136 0x76c29181bd02de 0xda41ab81cf04f6 0x1d6c1b3876109ee) (w 0x1cdc04c85a90ebe 0xde42c7416f82da 0xd5c2d4875f039e 0x103c3ad83670ec2))) (q (q (w 0x15ba0c2c16f0132 0x19d40c980a108b6 0x15242ac8ac3138a 0x1cd44d185650b16) (w 0x5bc0c285eb0ed6 0xd5c0e787130eaa 0x1d6c1b3876109ee 0x16a43af88430ece)) (q (w 0x26c2508099081e 0x5e204cc16d0e6e 0x1d6c3ae83970982 0x126423589fc8137) (w 0x1e243ae84910eb2 0x23dc16a809b1162 0x26e3ad875d089a 0x20ac55f80510f35)))) (q (q (q (w 0xebc1918a11136e 0x11ac0ea87591672 0x159404d81cf0ec6 0x13dc4218767132a) (w 0x1d7c2f589d50ec2 0x1f4c38b40a18b52 0x2164458848d0b92 0x151a0b6c71305e6)) (q (w 0x156c0b8832b0142 0x99c0b686f5128a 0x1c4c4cc899505fe 0x134c3b585eb0136) (w 0xb72050c75b0ed6 0xea425084ab02da 0x28404d85ab0eb2 0x284c1e986f482db))) (q (q (w 0x1644589825d02da 0x1d642ac84010e26 0x141a0b6c09b0b56 0x2054437416f87ae) (w 0x1d4c0b7827b0dae 0xbfc18483070b26 0x1d7c3b185db0baa 0x1d6450989a30e6e)) (q (w 0x16a40e7875b0b56 0x196a0b7c8430136 0xc242b5866510c6 0x5e65a6896905de) (w 0x1d820c2c71d0135 0x6140bc84f707ae 0x1d54134858302de 0x268c1d4875f0ec6))))) (q (q (q (q (w 0x1d642d481cf1426 0x5be04d875b0b56 0x22a404189230a05 0x205443781850dae) (w 0x176c2ea83090b26 0x1d7c3b1858b0aca 0x1cdc2ac84010752 0x284c37a849f1346)) (q (w 0x16ac3ac85a9039e 0x1be20b7c16f0136 0x2054116867109ee 0xc0c18483070f8a) (w 0x5e6322827310ba 0x5ec4d8861b0291 0xb7c0bc86d70106 0x18420bcc6f50ec6))) (q (q (w 0x26c44fb86cf05e6 0x21bc36b808302f6 0x1bd424f808702f2 0x1564200875f0e26) (w 0x5e62d481cf0136 0x5e40b8881d0d5d 0x5b40b789db0956 0xea43b187550e6e)) (q (w 0xb720b6c0a10136 0x4dc0b7ca130956 0x26c2d587590752 0x10fc222890682f3) (w 0xcfc5798428830b 0x10c03986db06f6 0x1b3c081844684bb 0x12ac35c839504ba)))) (q (q (q (w 0x1d5425089db094a 0x2643af875b0ec6 0x9762d481cf0136 0xbbc10489731699) (w 0xcbc13682708413 0x1a4433286bf0412 0x138c4d1865b0cc2 0x1b5c14083da8413)) (q (w 0x257c271820907d2 0xea43b1875502ee 0x21c12e86f50802 0x5b40bc86f5093e) (w 0x10042ac85ab0eb2 0x16a43af81cf0752 0x28020b6c0a10136 0x4bc16e41799426))) (q (q (w 0x97625084ab08d2 0x20e2133c4a10309 0x26c3af8473075e 0x26a13dc5a9039e) (w 0x1d6c0bc827b04ba 0x5ba0bcc8490136 0x12343ac86f504f6 0x22c404d80a103aa)) (q (w 0x5b4458817902da 0xec13340a18142 0x5ac23a88ee82db 0x5be3b186f5114a) (w 0x1a44300818914b1 0x23bc1d780cb13ba 0x5e650884a509ca 0x25520eac1770135)))))) (q (q (q (q (q (w 0xe142b2876109ee 0x9761e3842f07ee 0x255c04780290c01 0x255448085d30ad2) (w 0x1b5c506867f09ee 0x2774362867f04ba 0x2b3c239862313b6 0x1d640ea817909b6)) (q (w 0x1d8c3aa816d0896 0x2643af875b085e 0x73c05083f5078e 0x210c3b385a90136) (w 0x23e2bb89948053 0x2644c380290ea5 0x1d6c050808f0ed6 0x4dc39682088053))) (q (q (w 0xf1c3af87630eaa 0x16a40e783ad0142 0x2c8c0c2416d8136 0x5b40b787590896) (w 0x1b5c0ba84e108d6 0xf1c04c875f07ee 0x23c3b585a907ea 0x26e04d875b0142)) (q (w 0x1dac04d856514d1 0x261c3a980a1011e 0x134401480990eb6 0x2652014c0a10eb6) (w 0x260a047c577099e 0xdbc221409982f6 0x28608282b88137 0x26a014c0290ed1)))) (q (q (q (w 0xc1c1fd409b8212 0x5b6114832c8213 0x5dc18382ab0212 0x5e604880aa82df) (w 0x1e120c2c2290555 0x26b20e7c34f11ba 0xf2429241d581aa 0xb5c11c825a8413)) (q (w 0x35401288408473 0x100c4d8425b91da 0x1814359854c84bb 0x227c25d8aea84cf) (w 0x12041c3847a84f7 0xb5e2d4873285ab 0x1f1a16ec10b0f09 0xf12191c7b70016))) (q (q (w 0x16ac399403d807a 0x8442c894a864f 0x1c4c4b182e905be 0x17ac361808f0b5a) (w 0x1c7c399800b12b2 0x64009801d064e 0x259c28a82ae8043 0x444195436f81f2)) (q (w 0xe16096815e86f3 0xd621c3c4c10f69 0x5fc4c0435982fe 0xf4e24f8560875f) (w 0x90a1edc53d0aa1 0x14f413342438472 0x49e0bd812684cf 0x24821fac3a71135))))) (q (q (q (q (w 0x3243cc43f78a6a 0x83e10789088807 0x9c221dc5350d4d 0x14cc480420f841e) (w 0x1fb429987e284e3 0x11ee20589c288ef 0xec408e80df11c9 0x37e4308413084e)) (q (w 0x28f400581670efd 0xc1e7833282cf 0x37e47280df100a 0x1dfa240c00b0ed1) (w 0x3642e184a58016 0x14440ee85b10902 0x3bc59f821c8903 0x74c43088e5067e))) (q (q (w 0x2c399875706ae 0x2c2d88481169e 0x155401e82f68903 0x12ec45c8718807b) (w 0xf40c78aeb053e 0x109c19f846b0a1e 0x102c2098b4f10c2 0x16c43b484811026)) (q (w 0x3bc06f44cf8016 0x218421383b10a76 0x104c2da82c7169e 0x120427d800b0fea) (w 0x1554575845b0b62 0x133c2ab88130016 0x1dfc183833481bf 0x144427d800b0fea)))) (q (q (q (w 0x1a5206fc0df147a 0x7c00d8015067a 0xa4c213433592ea 0xa4c2b882208527) (w 0x155401e846b092e 0x16c440983350696 0x1ec240840b0826 0x17c432f403d81be)) (q (w 0x37c01e89cd00f7 0x121c25d8b5e807b 0x88629b87ec81bf 0x143f6830706dd) (w 0x2734252803d0016 0xcd62d88b4e8527 0x109c23588ff09e1 0x102c209800b066a))) (q (q (w 0x129414984b90be2 0x59459e84f08527 0x8dc287833f065a 0xc4c2ab892f04d2) (w 0xec4013868a846f 0x10a409080f301ee 0x34c0b48a29084e 0x155c218436f8826)) (q (w 0x10c618b81c90afe 0x1ad403b835106f5 0x574083810106e2 0x1c2c0be812f0862) (w 0x14dc3a784bb06de 0x2c21787330fda 0xf427d840b000a 0x8da1b8c293073e))))))) (q (q (q (q (q (q (w 0x12e42f182ff0042 0x104c14983710be2 0xc4c2f140218816 0x2bac1a58b3f046f) (w 0xa4e39985df0aee 0x7e40f883130569 0xd2c17b815b167e 0x17c414984c315d6)) (q (w 0x12b401f415b8e66 0xcd416781a2807f 0x56c400836f007e 0x8427d841309b2) (w 0x14dc3a787a30fea 0x2c002803d0fda 0x8419a81668043 0x2c3fa87ed0a6e))) (q (q (w 0x842010c03d000a 0xd5c430811d067e 0x11dc002403d91ca 0x1d3a01fc0210016) (w 0x158a0adc7e30a72 0x2c0ad416790d6 0x21820adc021000a 0x3dc2a286db0686)) (q (w 0x1da430c803c8347 0x74c00580d3026a 0x1f1422e88c683e3 0x1da4112847d1182) (w 0x226410e86070d4a 0x3bc07980f70346 0x109c1a184ff0682 0x1ccc2098861007a)))) (q (q (q (w 0x7c40e987a30fea 0x2c00285e90efe 0x22641b5838a807b 0xf45a78757012e) (w 0x1ccc2f4877f03e2 0xfc205800b09b2 0x8400587e302b6 0xfc2f8831c8043)) (q (w 0x86010800b1002 0xf63e688910f9d 0x1efc01fc00b0f5d 0x56e2fb8ada812f) (w 0x48408f80f50db5 0x2242ae83c48347 0x7c611385048113 0x279a0fcc08304b9))) (q (q (w 0x16ac3d842118822 0x20b2149c00b04bb 0xa4c3e042cf88c6 0xcd61f98b068527) (w 0x13b21b7c4c10525 0x12640be894d066a 0x12dc58343358526 0xcd61498335097a)) (q (w 0xcd41b7817d128d 0xcd42268292866b 0xdbe08682ba866b 0x27621b8c3a10e9d) (w 0x16ea1c5c76914fa 0xe7e26c8457076e 0x137c259838b1001 0x1dfc524870b02fa))))) (q (q (q (q (w 0x16d4414874f0582 0xe7c2d287b91086 0xe7e1c3877e8717 0xe861bb83bf13e5) (w 0xe2c42185fd1165 0xea1dbc5a50f72 0x42c1fc87c90296 0x16943dc840b01de)) (q (w 0x52e1db877f08ae 0x169c5a7884d0715 0x56a1c5c5a50f72 0xe2c376817f12f2) (w 0x52c22787c90826 0x16943dc85a7169e 0x124c51a414b88ae 0x2d4404895682b7))) (q (q (w 0x18cc30285fb0516 0x271401782310342 0x19d2017c4f7132e 0x5d437640b5928e) (w 0x68628e883a82eb 0x2d9a145c2d31549 0x16943dc8b4f02ee 0xb040a587d70b4e)) (q (w 0x15ec0c387ec8717 0x1f5c40084a90f46 0x843fe41878296 0xbec1af43b78296) (w 0x18c01384730c02 0x48421380f301ee 0x1fd4430833f0236 0x107422c84130f46)))) (q (q (q (w 0xbee1db87d7085e 0x13c1e4846d1391 0xeb4271880509c2 0x104c3d187f50866) (w 0xd7e06b83b70fae 0x151459a8437023d 0x129c25186290826 0xbec06b80cb06be)) (q (w 0x1f5c20987a30fea 0xedc3eb8177076e 0xd7e1d5833285f7 0xbea1e4c5711429) (w 0x168c3f143f38b4e 0xedc39487d68863 0x1da432e874e8867 0x128425486ba886f))) (q (q (w 0x2ac417d83b70fae 0xfce1f984370fda 0x178221bc84305f5 0x13342f1444f8636) (w 0x98c0fe81da88af 0x1004214833f0576 0x113c2bc845715d6 0x17bc18d8a4d0792)) (q (w 0x1ac219868883fb 0x3bc0fe880109c2 0x1fd45a781770236 0xedc3eb84130f46) (w 0x10dc14883f30efe 0xf12131c2fb0e9e 0x8ec213834d08d6 0x1004233855d07f2)))))) (q (q (q (q (q (w 0x2d3c5268aeb03fa 0x22dc18d823708ae 0x98c25084a91002 0xedc3eb84130e66) (w 0xa4417d83f30efe 0xb840c341fd886e 0x89434287c50656 0x3bc23983e50866)) (q (w 0x12a4587811b09c2 0x29fc3bf838b1002 0x1ccc3d187f502ee 0x7f417d83b70fae) (w 0x61e17d884301b2 0x181c06780f10235 0x7f60b487270d56 0x48411dc06904e9))) (q (q (w 0x181c067865504c7 0x22244a881530c0a 0xb8c17580f501e2 0x33e0bb810902de) (w 0x54e51e825b10a5 0x5bc07a81fd019d 0x1b1c33740cf947a 0x12c28581c70c8e)) (q (w 0x8a44b482cd15ba 0x28f40b780f502a6 0xc1c4ab888912a2 0x33e06781770212) (w 0x1b1a084c5331389 0x17c457140a38146 0x5be1a9842c82a7 0x23c20e3c27f0dc5)))) (q (q (q (w 0xc1430241fd8102 0xbee2aa858a85d7 0xaba1a6c1b51069 0x6f429b899f133a) (w 0x5f43744353860e 0x113405a438b898e 0x172411c858c816b 0x13e43e043b78ab2)) (q (w 0xf961e7851e8793 0x238c27484e7076d 0x1ec2b882ed13aa 0x238a03dc72109f2) (w 0x2812176c4b90986 0x264400d43b781e2 0x11d43dc43f3934e 0x1744329828a8827))) (q (q (w 0x5044fb428b85a6 0x506049817b02be 0xfa0afc5f510c9 0x5ec0fc403f8b56) (w 0x10242ac83c483f3 0xf16340834685a7 0x10ce3e481870f71 0x7aa0f3c29703cd)) (q (w 0x3d431788410226 0x223c31b830b01e2 0x1c4412b4113837a 0xc3412785690382) (w 0x93e12d81888383 0x4c62648131109d 0x207c156824d09f9 0x123c1294257850a))))) (q (q (q (q (w 0xeac07a88d884a7 0x48420b8415004e 0x22f446a811b09ca 0x5ac23a80d311a2) (w 0x10de1e584e482d7 0x8da227c9c711dd 0xd9c01d445d897e 0x1bfc01086fc8903)) (q (w 0x238c0108a94894b 0x15402982b2894f 0x237419e83768567 0xdda256c10d020a) (w 0x19d400d801f0676 0x113443c84ad05b2 0x242c16c86748967 0x94a082c44d020a))) (q (q (w 0x843d8425388a6 0xeb423f44bd8f82 0x133e2be87bc88ff 0x2bf201fc03f0f7d) (w 0x2d2427744df85c2 0x114421944e78a12 0xac6158844289d3 0x1f5a099c4cd0265)) (q (w 0x12642e4414b8296 0x1bf400586fe89db 0x26004802889df 0x52278c5a10295) (w 0x53227ec497090e 0x16843bf44ff85e2 0x141e2d284328a07 0x11442dd450b8b42)))) (q (q (q (w 0x179c15845158a16 0x16e441a850309e2 0x14b2158c50b0a2a 0x24fa1b6c57306da) (w 0x20da285c6fd01ca 0x246c2564515895a 0x10cc21788370902 0x16942db8a150b02)) (q (w 0xac42f9850309e2 0x61e00581868563 0x12b603a80710d79 0x5ba21ac4a30869) (w 0xdfa0b7c01513a6 0xeee1be852d0776 0x128e41a81b510e9 0x140e53180ef088d))) (q (q (w 0xdf2094c1290075 0xeea02bc36b00ae 0x28ba029c05300b6 0x1154274405b81e2) (w 0x11562d084328777 0x13a6294858113e5 0x15a28ec36708a9 0x16ea02bc00f06aa)) (q (w 0x27bc29781f709d2 0xa942d185a500ae 0x27c422a40578562 0xf7402b89ed002a) (w 0x168c2d2852913e6 0x23f202bc5a50a3a 0xabc2dd83070bba 0x21540da80ef03ee)))))))) (q (q (q (q (q (q (q (w 0x20d441b8367087a 0xac42d28a1508aa 0x15e2d0814b00ae 0xa9402b8a5f0a0d) (w 0x16841dd85a10562 0x2a740c4881e80af 0xac6064811a83ef 0x11021ddc4c10f7d)) (q (w 0x5a436843dd8206 0xbae18082ea88ab 0xa2274c1c70069 0x13540ab45078b5a) (w 0x11d437388f482af 0x1d243798235117a 0x166421188c08a3b 0xa2211c0d90b36))) (q (q (w 0x10140af452581d2 0x14b62698944880b 0xa22a2c1870e81 0x206c14d4547918a) (w 0xcac19782490ce6 0x3a607484fe8a93 0x19ca27fc8ab0fe9 0xbca2a6c16901a2)) (q (w 0x2a5442c808313ee 0x10442fa808501be 0x4dc19b817f0e3e 0xbd617a80288aa3) (w 0xa20d3c1a70051 0xafc01441af835e 0xa8e1518028857f 0xa22aac8230051)))) (q (q (q (w 0xa4407645619006 0x396072802881db 0xa2070c0e10051 0x16c401445638b66) (w 0xa8615080288ae7 0xa20d5c1ab0051 0x6b401442bd857a 0xb1e14882c6835b)) (q (w 0x6c2161c2910585 0xa440d941b18522 0xbc617880288367 0xa22bbc9270051) (w 0x269401440c38186 0x16062c480288af7 0x1820dfc1bf0051 0xa4407540618522))) (q (q (w 0x516148814481d7 0xa2148c50b0051 0x219c568402981d2 0x167446040e98686) (w 0x9e01380250852 0x142e3db80570f61 0x1b0a2c1c0f50d41 0x8622c4c1070202)) (q (w 0xc2c14282ad0912 0x8660ca8191111e 0x1f02156c0f10c0d 0x26ea185c50b0016) (w 0x12fc50f450b889a 0x163e225896c8b1b 0x38e51a80e30731 0x249407580370701))))) (q (q (q (q (w 0xffc1a485630982 0xffc1cd8253089a 0x53c2348014806f 0xdc43c892501d6) (w 0x1134260856314a2 0x53c205839a829f 0xe062d586b4829f 0x53c1f9842d069e)) (q (w 0x11a20a7c44d006e 0x7c25b84410182 0x113401b8879029e 0x123c43c8aea806f) (w 0xde01b84910906 0x30624284950ce9 0x7c20a7c9970f5d 0x13242ef41f18456))) (q (q (w 0xd3e23583ae8457 0x1ee43eb839f0f91 0x1bfc27687c88737 0x223a1cfc2df05d2) (w 0x482128c25104aa 0x133c3eb425582ca 0x137412d81f687e7 0x7de51e84ab13ba)) (q (w 0x2bc445081a107b1 0x68606a84a901f2 0x7860f08b590539 0x1ba21b8c18706e1) (w 0x16ac3a743d98816 0x10b60288b0a87ff 0x28ca234c2e10b99 0x16a43a744b78982)))) (q (q (q (w 0x12de2fa84b689bb 0x13b603f80e50299 0xcaa2ccc2271101 0x19f44aa416d82da) (w 0x18342eb86490b26 0x25f412387e88b47 0x169e2fa8a32848f 0x1bcc28e8475086d)) (q (w 0x207a21bc3ff0e7e 0x235228ec88f009a 0x5dc3798437886e 0x23d22d6c3ff0e7e) (w 0xbca1d5c42b0756 0x10042ac88590cd6 0x16ce1b089548b63 0x1d3a2dbc67d0d7e))) (q (q (w 0x113c06c85b98a0e 0x5dc26e87450e92 0x2a122ddc3ff0e7e 0x83e34287c5041e) (w 0x176c03786150f89 0x11410783cd07d2 0x2044090800701d2 0x136c4d185b901b2)) (q (w 0x13743a2873b0e92 0x1cfc239817712be 0xf7c5aa420f87fe 0x1524022806f0f8a) (w 0x2044090800701d2 0x141c0bb895f01b2 0x276c4ee8acf0c26 0x1d3c10784e30956)))))) (q (q (q (q (q (w 0x1cec3a485bb08e6 0x1cfc0bb84dd0e8a 0x21641ea420f87fe 0x2a0c04785eb05e6) (w 0x83c3a8874f129a 0x126425b420f8e1e 0x83e3a7820f0e86 0x3a21e6c675101d)) (q (w 0x83c2a240dd81ba 0x57a074c3ff0e7e 0x1d3c46783d50982 0x5a408d80ef104a) (w 0x1bcc1ff873f046a 0xdc43a0844d01d2 0x3a42d6420f8816 0x1d3a107c20f0e86))) (q (q (w 0x10da107c20f0bea 0x1cfc107874302e2 0x3a607486f307fe 0x25d2107c49510ad) (w 0x1134467888b1232 0xdc610c88b2846b 0x95a1eac51d0ec9 0x299406482930602)) (q (w 0x13fc51e806101f2 0x182c4dc42578016 0x1ac30384e687ff 0x9062078240886f) (w 0x136e07880f50bf5 0x1f2a209c4130e15 0x1b7a26ec7bb0016 0xc2a005c6dd0016)))) (q (q (q (w 0x14d429c88c300ae 0x18f2185c09703ba 0x2b4c21b454581b2 0x3fc001806e8b5b) (w 0x81e10380e880df 0x3a20d6c1ad01d1 0x6d447442038406 0x3e4294852b06ae)) (q (w 0x9bc32945298ae2 0x2d54195832f0606 0x2441c645b98a12 0x7ba0aec16102ba) (w 0x19040cb8893033e 0x15fa1c6c64d07b6 0xf6e2c3859104f2 0xcac2a682490e35))) (q (q (w 0x48408d832f008a 0x1c2a124c0d105d2 0x73417845879452 0x73615e823f056a) (w 0x58410a809103b5 0x85618d84d30132 0x24c12c84090155 0x29a014c49d0052)) (q (w 0x114c0ad40a780ea 0x160404980588157 0x2cdc263831b02c2 0x172c0b282a508aa) (w 0x20ca02cc26102d2 0x1eb202cc059057a 0x217c04180050052 0x8543ea8b110f7a))))) (q (q (q (q (w 0x4cc2a381570b02 0x1c8c370831b1516 0x5cc0b280590e02 0x29a014c16902ee) (w 0x41c50d81db0126 0x1eb202cc51b00fe 0x1f5442f80050ac6 0xc6c02c82b5057e)) (q (w 0x158202cc10b0f7a 0xc6c02c82bd039a 0x16638086e10a36 0x16418d85f11219) (w 0x5cc0bb81690052 0x5dc09c402982ca 0x1bac01086dc80b3 0x8414840a78dbe))) (q (q (w 0x1b0a099c1070b12 0x2a209cc2910042 0x155435881071252 0x55e0d782f50102) (w 0x1fc2bb81230285 0x48c4fb82f08247 0xa44358807f0287 0x72415b81070202)) (q (w 0x40609b871f02ae 0x1fc0e48143056d 0x50e39080e5035e 0x1b0c02ac0550151) (w 0xae40e48081037e 0x1c840a18589056e 0x29c20681010042 0x158c0b985b502ca)))) (q (q (q (w 0x6bc1f68ab48203 0x30c23082b70392 0x406080810b0982 0x1e420a1c1770dc1) (w 0x2040bb86cd04fe 0x118415b81c9035e 0x50c0b2810b0186 0xfca0abc10102e6)) (q (w 0x406080815702ee 0x4040bb88430fa9 0x24c206803482af 0xd44a0800c806b) (w 0xd618b82b504b2 0x32072c0e50245 0x39617880e51086 0xd407289410e5d))) (q (q (w 0xd60ab810102ca 0x3960b989410dd5 0xd60ab8101006a 0x3960ab810101c9) (w 0xacc08780830151 0x2440fe81c9024e 0x1e82054c4110e5e 0xadc0e481af037e)) (q (w 0x394421872f0152 0x5940808157006a 0x2a62d584a4806b 0xd40b485070e15) (w 0x39624a83ae806b 0xe92080c3af0151 0x3940808485104a 0x115438580a90216))))))) (q (q (q (w 0xafc0f1805902d2 0x11342204059806a 0x13b2054c10b0982 0x4060ae812705ea) (w 0xbc427680550f41 0x404087808313ee 0x104415d8359027a 0x55409e814880ab)) (q (w 0x20413f81fd054e 0x104418b81c905e2 0x13b400680548203 0x20c08740558202) (w 0xbc40a080930422 0xe1427440938822 0x43c1ac8095001a 0x362088497027a))) (q (q (w 0x38609580e1028d 0x404049800d00aa 0x2440ac400d8dd6 0x51c29281390266) (w 0x15607084ed026e 0x149409c813f02f1 0xd6400d4093826e 0x158c3584101820e)) (w 0x20c08086c30042 0x4b40e38093029a 0x13b42088055025e 0x5581c2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,55528894341140),(4,1026874047126208553),(5,1139528367697166352),(6,5030594710037626399374049657913360),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,123703179010133),(17,2147663877),(19,382835106726879237),(20,1148544361098018849),(22,88255274419400942389723140),(23,1182081070102621274382749162847808696671707142),(26,101167351103521),(27,15101255893),(29,118761216065669),(30,69521647351997886754103337),(31,139103523487844),(32,108312969494662),(37,8523726907),(41,8523377665533124206727),(42,2509133318878288539862578597900964256174514228),(43,2040039),(44,100615783350305),(45,53330005098515),(46,1035953269560516713),(47,17114652807),(48,139103723774005),(53,29139809861637),(55,5639163528149804608873601035214854),(61,633902378470208089878615564374),(66,1139534415548506272),(67,8707854109071897763973),(68,8117504253867792375965),(71,140204712845519),(73,20554753237846240603617828640635635121143556284468),(75,1139536064413335652),(76,67103315912816914985099409),(77,127008090284167),(78,7181353014),(80,968375087236694163),(81,13540410107939457957927),(82,1013430876867526816),(83,9150598488138068394000),(84,15101255863),(85,123709353599109),(87,139104865665144),(89,4021732515179024228398),(90,557140121105158535093331165341),(94,633901772789241148365995319316),(96,9335065932723656384674),(97,118208037281844),(103,4685950432364330410024),(110,55531041890309),(111,1153045214363517085),(112,8117414157133615882292),(113,544758907139062813325907894406),(114,1139534415212945553),(116,1376296),(117,702644564997996597),(118,954845044417790005),(125,262473816140686350512724017158),(126,468430991934283783),(130,8302003219251651166355),(132,544994935452770372),(137,314468810350093051878288302121),(138,1008892084881104917),(139,69825632911422),(146,1144000075715485717),(148,1013429777422925957),(152,631415919036265032420110344324),(154,100616454447133),(161,123154966257680),(162,623988277066311086771828523061),(165,16913473632),(167,68916593605952107541200932),(169,1148541614937571541),(175,9335065933273479381197),(177,8302034753247149006993),(179,9445868003702574022853),(181,3911146639523953696797),(182,4161118240),(183,65894427121817113412665477),(186,138548129570849),(193,572024229395554336),(194,262463237892195274617109348374),(195,712789),(196,1787965339640979460),(204,3837377684775725506565),(207,10847144912193109417993),(208,38386973832958183658029077),(209,15089819494550314680328),(210,10773348927599370608644),(211,95119098552372),(213,92919806599220),(214,125905154768936),(215,828757449729155124),(216,774711505958502453),(217,1026915284114505781),(219,2150098843603716459575852614696964),(221,140754603008175),(224,4685941425712012869679),(225,56630687752199),(226,10846928735012546469894),(228,105015642783906),(229,127005875118215),(231,8523364153084907806882),(234,1769950940997263366),(236,819750800968704134),(239,36574064813484140019458089),(240,17614360195763416514307347751828004868),(243,18438074320190232779202568),(248,468429893160804397),(249,454896551270432809),(250,17614360195764928077464284904494039061),(251,21103644608692609600492259725489381420),(252,112710479126663),(254,7674624745370176069774),(257,828753601908244520),(259,828759099466383400),(260,468430991934496847),(261,247613700556247612757293187076),(263,1153060607928934588),(265,38085074311363111413989420),(267,8486529217774857560160),(268,314468808947924322346483367973),(270,824253300950188182),(271,414377898989232148),(272,1135033558055591977),(273,102266259734690),(277,1153061708313092311),(279,59848580340443732211957862),(281,7315234848),(282,77380624540860126845993086),(283,9445881505702342918306),(284,105016045478050),(285,91880170278820815613009925),(286,77380661366784932395278498),(288,130853494890641),(289,1153035866635477154),(290,76471494859125663271723153),(291,4685968447862754123823),(292,3911007010341037252612),(295,14647012062340917231639),(296,61026586763311),(297,123709353992340),(298,10804690952),(299,626462340619732997704782094340),(301,30240126795781),(302,139103656788052),(305,752682354924100121503320932357),(306,1067410293204492356),(307,490947338857463852),(312,4464575992131244785671),(317,76170628674978484984578208),(321,34088820334630),(325,4538376475924081524780),(327,1459221259950268420),(329,139103657705574),(332,122105418761066291059302436),(336,12685090868),(337,846777896022474804),(340,6328060360181297961070076001270360651977022056877330660638724),(341,32038969469258819210313750),(342,14942159967518256578564),(344,29139205799955),(350,101717107875892),(351,136901614297140),(353,136351858475061),(354,9408979015304477073461),(355,136351858360373),(357,8523220012053610373207),(359,2150173131189781296628164591108116),(360,9335065929424920166576),(361,9335043405928150999180),(362,1567305453124878364),(363,1876131),(364,1013430327178879126),(366,127008023158967),(373,1751958533391704108),(374,9408852910117939150934),(377,1139514621251829917),(379,15369609380),(381,1071982619355881648),(382,4026867729),(389,76472970769809782392668201),(393,1148522920622260386),(396,631425893412187144059192344604),(398,140754603008225),(401,1139547059529613432),(403,1745059),(408,80273342496835),(409,32040223973969267557703684),(410,1139537164662710374),(411,1139534415614607388),(412,224307217989731),(413,887298196832829572),(414,896305396087570564),(418,118210252169382),(419,1468220762757849094),(422,15503908903),(423,123709487718493),(425,549710667369640007405794680873),(426,1026937276964839556),(429,1148557008301646014),(430,6612337908430164117279736797970438),(431,32040223973970916959363076),(432,1648386740299874350),(438,127008023109798),(439,968378385771577479),(440,314468809648950137843664363558),(442,8117540287063730061449),(444,34088887181333),(448,117107787350148),(449,1567305453124837404),(451,123709488275639),(452,47831507533831),(453,1148541614333493405),(454,1215534910325526378290101323074912215022010409),(456,140204712845502),(457,486445391383175204),(458,15053020595190753755202),(460,923326993851793540),(461,1134959888427548726),(462,932334193106534532),(463,77379960331966627763953717),(464,8412710711890688999622),(465,986377388634980484),(467,119860593524899),(469,32039928803547739469381652),(470,53332622811168),(471,123709823836305),(475,17614360195764928077450771906454282244),(477,1026944425064693846),(481,544758907138607916221928480809),(482,1824005133320118278),(484,9408979005958091751510),(486,77077064753744478157242530),(488,69825498636343),(489,77380587431177754084917405),(490,17614339903451804111510816558892253223),(491,15973802199),(492,1013431976244543645),(493,77380624464301681490378921),(494,122060287959187),(495,53330475081745),(496,1153061707440685213),(498,4058752127208774164559),(506,1013429777355882700),(507,463926289976598566),(508,138550747259012),(509,6510067772),(511,25390246427791075900964868),(513,3557064723),(514,1139534415682797773),(515,140204712927415),(521,1135023664799686749),(529,55531981676597),(530,14905446626656480796713),(534,262464748901864310168371920935),(536,16913473636),(537,16913187028),(538,53332421566486),(539,314468808947915308549554716678),(541,3911173669917072728105),(546,122060287959175),(551,32040260898990309553471508),(555,140754602909886),(558,77380661308241984993198242),(561,52232909922324),(562,4464598510126361813012),(563,140751247114413),(564,3959857172),(567,17114652887),(571,1135033565236371561),(573,140203236532400),(575,17614238570642527759756376763237924892),(576,1040450275608494213),(580,571987392802971689),(589,454896551404675113),(593,1040449719945846834),(594,8301998720048258031644),(595,68010121097625910757654649),(598,1143994579432841342),(599,257522057164208510473557360676),(601,68010010390135471145762948),(602,140204645736550),(603,139103322210519),(606,8486515701484524347494),(615,139103255052384),(619,1004372540053184550),(621,1751936542622015492),(622,1144053407936053374),(623,5704736821),(627,14905541226987667136544),(630,66497856775238581174181940),(631,1139528367697264668),(632,2039904),(633,1153045214564909216),(636,140204712976574),(638,1013431426018943109),(639,876628),(640,4021795574921199894572),(641,8191322751507100000309),(643,2072628),(644,69822142816288),(645,1040455223410819208),(649,4685945929314459148375),(650,69823436044572958741774468),(651,16979525732),(654,34088551882759),(658,117108525670452),(659,139103254085716),(660,140203235401783),(662,1153061706769203362),(664,130857387614374),(669,101167352086678),(672,9445872500154973249752),(674,436895896656224273),(676,2150158270771006118242927549612052),(677,77380661434337277001351325),(678,3557138461),(679,34088014839825),(680,9335065927771961303124),(687,1139536613564719249),(689,1744948),(694,31435797989182994966487072),(695,314470321470415540720478142508),(697,1876020),(701,688180),(702,139103254085719),(703,1144045712428351662),(705,30239321391111),(706,9408978992213727133853),(707,138548934262804),(710,1153061707440644256),(711,140202162692303),(714,257522056647699677509469937670),(716,270246217769164845),(721,21103725760616665366321801553984733228),(723,1139534415682830551),(726,21103644626026187005835980423169310738),(728,9445881522746249461917),(729,7424169089927126147656722250580014),(731,970583075800442688314964295726),(732,15090008667724762652704),(735,8523287566048020906046),(736,1819512527802261548),(737,3763527634444456624148),(739,67102135271651103980306574),(748,270245116848013317),(765,1751936540138848260),(767,1769950938648330244),(768,1787965337157812228),(769,3726656680787848798228),(770,1751958533056086060),(771,1823994134176776196),(772,3318039),(773,1842008532686258180),(775,19948751844240868136501252),(778,3318025),(779,29140078370836),(782,3318029),(783,30239321489415),(784,3318031),(786,50583239319571),(787,207993875794555023565875363844),(789,25994340335139282386731012),(790,16979525716),(792,9445881522746182525024),(794,3252517),(795,463901001746030614),(797,572013781216305193),(800,3252519),(801,468429889805295621),(804,1769972931565568044),(805,454910295300022313),(806,1783483730447679532),(807,2150098844208105591414070947512326),(808,1819512527466643500),(809,1842030525603495980),(811,17614035677211874224287235610173915140),(814,463918594066391081),(816,14499618272979467206722),(817,3874271165776117669908),(820,140204712927439),(825,29140078297108),(826,981902929958592674),(827,3252549),(828,3318085),(831,3252551),(832,3318087),(834,14942340130748496445506),(835,1040449724577095816),(838,76774722528260949912895504),(839,3318097),(841,140203236507838),(842,17114652870),(843,3318109),(844,1153061706232332450),(845,55528894382125),(846,3318111),(849,80273342496875),(853,14905446623357140467741),(854,1026900988382969956),(856,954843394345042004),(858,138548264091780),(859,1643850149081956356),(862,1143994578694602878),(865,963850593599782998),(868,819735405523927094),(869,1035908187637710950),(870,1008886589873487968),(873,657604719426961424),(874,118479379365666524575940649),(884,8302034749398522790045),(888,3984965149811403989012),(893,3837377668281373466665),(906,4058752127205888040982),(910,6510051376),(914,118210789040223),(916,572010484829118496),(917,24741763350557),(920,1153060607593250989),(924,468429893160771601),(926,1117012568181407864),(931,122406174444907307244519430),(933,47832446869511),(934,32038969464750270773895174),(950,29140279623709),(956,16980295843),(957,117110270566547),(962,127008023158934),(964,9445746396616225120463),(966,14631444613),(967,56631157776391),(970,69825297080375),(971,6308945939),(976,1116972980930379896),(978,17114652838),(980,382843355748802580),(994,1819524075560099884),(1007,8302034753247350333585),(1017,468430992873742368),(1019,279256165937225769),(1021,97315302375479),(1027,69825297276990),(1029,46733271146546),(1030,46733271162933),(1032,46732801212438),(1033,1892559),(1034,2150192940044241205894887984447516),(1035,47832447057940),(1036,69826370789398),(1040,269900248446815801249853095980),(1042,123709488226454),(1043,3691421725),(1045,495453140528439366),(1047,7932847631706153353351),(1048,262462330939522098469628346384),(1050,15503909030),(1054,69827176415287),(1055,32038674262801896899411984),(1056,30240126828564),(1057,2039860),(1058,436900846203306001),(1061,262470492037476332793191841836),(1062,2751627281),(1063,968383332164452484),(1064,101167351906367),(1065,262463237855265752722788368388),(1068,1153060606586618013),(1069,972894631258988691),(1075,46733808001044),(1076,1144045712428294318),(1078,140202833797318),(1080,32989040254996),(1081,127008694296791),(1083,118761551667336),(1086,1148538315932745878),(1087,53332018634781),(1088,32989040255012),(1089,4685968447862754230310),(1090,572010484829143110),(1091,4464575992130506661895),(1092,69822679744544),(1094,4058752127206357917734),(1095,34088551882790),(1096,463926291520200745),(1097,3837377660034230853670),(1098,69822679785510),(1099,54431530385428),(1102,544994385696464934),(1105,120411020517526),(1107,139103322087600),(1108,490934144717955118),(1110,468430992873545735),(1111,855785096551333908),(1113,46732935602212),(1114,123709488226487),(1115,17249017982),(1117,140202498285725),(1118,53332018757661),(1120,46732801359908),(1123,69825297104947),(1124,9335034403677772824780),(1125,4464575966839121977352),(1126,141304223744096),(1127,9445872500154771898583),(1129,1153045214095073300),(1131,140202431127709),(1133,6494042131851214160008),(1135,12839352759550854438940),(1136,140203706245310),(1139,30240126844950),(1141,16711843924),(1145,3837197513300155637798),(1148,140754603065559),(1149,3800484171886811750438),(1153,752158315597078564),(1154,819740899793092629),(1157,972895730301067411),(1159,999917878961782916),(1160,1819512527466668073),(1161,441397847553171511),(1162,1139528367697477686),(1163,9445746394417000456352),(1164,9445872500154570481824),(1165,15503482966),(1166,9445746394417134698656),(1173,1148557009174143191),(1174,1319609671501783044),(1176,17614360203194986091019809019274780693),(1177,1148541614534877334),(1178,140202632265839),(1179,8301827554674377588872),(1181,252559716987521837668862312452),(1182,123709555261576),(1185,1040455223477338247),(1187,8302034751047588905117),(1188,495452590638030889),(1190,139102919516317),(1191,50583239294995),(1192,69822679752751),(1193,127008492937366),(1194,98531513050719486512644174),(1195,4161200147),(1196,139099160354837),(1197,53332421550148),(1198,140202162446502),(1199,572010485097603104),(1200,140754602877118),(1202,4501460462632102674469),(1204,32038784983802034472189980),(1205,118761685704839),(1206,140202229817551),(1207,1117015317564457080),(1208,981897982156251301),(1211,7674638256169058181253),(1213,1117010915222388856),(1214,69827176046639),(1215,21441953300487),(1218,140204712902839),(1221,1157564204669730870),(1222,127008492937429),(1223,1824004582758588422),(1225,122060220833942),(1226,140204713033950),(1227,468430992873914404),(1228,140204712902846),(1229,463926292258414633),(1232,1135025315879510148),(1233,8523595835),(1236,468430992672219143),(1237,84023517546414327094984713),(1239,46731995906053),(1241,262473817100029646078455365636),(1242,3800484196078147936288),(1243,3837386691975785865248),(1246,140754602877111),(1247,136354073288824),(1248,138553432137854),(1250,486445941273698372),(1253,4021809092317285990449),(1255,144297005627761392682585259239464449179680),(1256,15944260919304),(1257,995412629462950021),(1258,140754603008222),(1259,29140346839060),(1261,122408425186410819356295234),(1262,119688342092277903713206338),(1263,15503843494),(1264,1004420928631717972),(1265,131400163115070),(1266,140202162454711),(1268,972891882479747205),(1269,14497276111),(1273,8412688191693260423366),(1274,1148556458747240655),(1276,6936818032816577216652),(1279,549493036985049138),(1281,56628540227631),(1282,17614360195764928077450771906454241284),(1285,4026900497),(1287,1148538315999994054),(1288,55531511914501),(1295,1153045214564901024),(1299,5704802357),(1300,1946337300),(1302,53329870954518),(1303,6509740052),(1305,1153045214564942039),(1306,990910679572783237),(1310,67),(1313,855785096552431751),(1314,29140413816852),(1316,46732935602205),(1317,1153061708313141438),(1318,140754602811582),(1321,14227628085),(1322,69823015346224),(1323,118761685901462),(1324,17593662578695),(1326,69827176546359),(1328,69822679760918),(1329,69822679785494),(1330,47832917008437),(1333,688195),(1334,15101255815),(1336,1153045214564941984),(1338,77380661308244735987212496),(1340,1139534415481462938),(1341,8302034751047790600349),(1342,69824827285557),(1344,7563957791726800871560),(1346,6510067760),(1347,441403896880578610),(1348,123709555245192),(1350,906210194384796718875747663942),(1351,140200082071718),(1355,29139474292756),(1359,727940178971584252433408524294),(1360,1148556447135899687),(1369,140754603008190),(1372,122609573044256),(1374,544992186539229222),(1375,544996034964398118),(1376,544992186538844167),(1377,544994935452770340),(1378,4161085457),(1379,1035953266741813289),(1380,1116968032187777040),(1382,454893802491289620),(1383,123314344747336099095494722),(1384,454892702778163205),(1385,468430988847120391),(1398,454892702174257172),(1399,14315123789751604518916),(1401,13429698115552707969092),(1403,69826371084375),(1407,8486529194685113376822),(1409,117662039179350),(1411,1035947774888738918),(1416,1008926177124515936),(1417,140754468847821),(1421,1153060608197394608),(1422,454892702778335252),(1423,116558701961237),(1429,463904850171043881),(1430,46732801130504),(1442,139100435546166),(1443,140204712976567),(1444,1819512527668027438),(1446,468429893160902701),(1448,9335065933273747816608),(1450,1842030525804879918),(1453,9298194932881251147846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fc0a680930291 0x38402a81c90102 0x10ca02ac41109da 0x141c15080550926) (w 0xafc02c8173001a 0x360548165006a 0xafc0068563014d 0x360548173006a)) (q (w 0x94c37484bb074d 0x1cbc010871f0a4a 0x13140b14055857e 0x104438f849300aa) (w 0x1cbc39086d30042 0x3400e80130032 0xd415f81650152 0x1f5a006c17300b2))) (q (q (w 0x5dc00680358a0e 0x1562fa820e801b 0x2202cc5ab1229 0x95448c40818876) (w 0x16ac1cc86b112b2 0x19c35b40938bea 0x24c20b8af30332 0xd5421484f70752)) (q (w 0x1ccc2d489590d5a 0xcfc19880e90a6e 0xdc35886cb089a 0x2a619d842f1236) (w 0x17d40af84bf07b5 0x102c22686b5072e 0x246c01b83550782 0x2a6054833b085e)))) (q (q (q (w 0x59c27584bf0afd 0x2a439785f70b42 0x86c1aa8397077e 0xdc19d842f1236) (w 0x1ad2054c40b089a 0x29d2054c0a90b52 0xc9c19d40e18be2 0x41e0c386b08203)) (q (w 0x2a605486c30202 0x22080c5a10d69 0x26dc280410f9122 0x271411884f702ee) (w 0x1b2c02e895b132e 0xcec19f83311236 0x1e841aa83a90d5a 0x1ac405486cd0202))) (q (q (w 0xcec39985ab020e 0x17648d805c8153 0x2a619d82d70151 0x234c46780e5074d) (w 0x213436985f5089a 0x19cc1d9882081cb 0x43c22789b508ca 0x39436681770012)) (q (w 0x246c2d086cb0f42 0x1ac40c389590d86 0xcc435180e90b56 0x39635a85a90d5a) (w 0x193415d81890d91 0x2d3417f82c900d2 0xa041978a850da6 0x3bc031820104d2))))) (q (q (q (q (w 0xcc4351811b0242 0x16ac38f410182ee 0x1fcc080410792b2 0xe9a080c4f702ee) (w 0xddc03183630126 0x11342058a89119e 0x41c08086cd0bea 0x168436587a100ba)) (q (w 0x1ab40c6818b1236 0x1ad421780a90b52 0x17635a877901ca 0x1ab43518177089d) (w 0xe0435880d90b52 0x2a636680938d6a 0x28142b780f11031 0x11cc23681f70f2a))) (q (q (w 0x102c25940e58126 0x1a145a485488203 0x26dc3f98473020f 0x1b340bb809312be) (w 0xcc435185330202 0x16a4356842301b2 0x23242d087a10d62 0xe741cc83a30702)) (q (w 0xe32049c6b500ba 0x12c22783b51152 0x5dc23285390a12 0xf5c36680e90aca) (w 0x24c58383f5045e 0xcf435182a5000e 0x1ac406c85a90d5a 0xe0446485a10f42)))) (q (q (q (w 0x1741ce83990746 0x128c583404b8d6a 0x232402586c9050a 0xe641ce86b50702) (w 0x392049c05d0746 0x67456883310d46 0xa140e080d91082 0x1ac42d486ad0a66)) (q (w 0x1ad41c085a10f42 0x39425b86cc81cb 0x232402586c90126 0xe741cc83a30702) (w 0x2a2025c6b500ba 0x2324025846b07ea 0xe741cc83a30702 0x2a2025c6b500ba))) (q (q (w 0x12c35e833d10da 0xe741cc83a31192 0x24e1c086b500ba 0x5dc4db87f3020d) (w 0x14cc049847308da 0x21b436586cd09ee 0x36402586bd08de 0x16a42d086ad0f42)) (q (w 0x232419e83310d46 0xe741cc86b50746 0x12e1c086b100ba 0x13fa049c18714d5) (w 0x7402e40a9830e 0x39625f82ec80bb 0xa2a080c1730285 0x39c0b741078a86)))))) (q (q (q (q (q (w 0x48e2298916821f 0x58a00ec01d0209 0xbe412241058926 0x4b62f8845c824f) (w 0x1ea097c03705a1 0x92c123407b8bda 0x4e62998a8c8267 0x9c2013c0d7004d)) (q (w 0x9f407440d789ee 0x4fe0d380e8827b 0x3a20a0c2c101d1 0x9e407441438502) (w 0x53613b80e8828f 0x3a203cc07901d1 0x6ac074407380e6 0x55e15e80e882ab))) (q (q (w 0x3a20acc1d301d1 0x1dc074415b8352 0x5760fd80e880ef 0x3a20afc1d101d1) (w 0x814074416183fe 0x3a610080e882c7 0x6c20b7c1dd03b1 0x774163417983ba)) (q (w 0x63607882b08317 0xbc08489cb0855 0x12c283402f8a66 0x614195404b8d6a) (w 0x5642974185865a 0x69e12f816e833b 0x20fa0d4c389086d 0x60449b41ab92fa)))) (q (q (q (w 0x1f8a0d8c07f0286 0x9414e41bf957e 0x3a20e3c0d5023a 0x51420941cd82b2) (w 0x102c3eb84e508d6 0x21f44b8414587ce 0x162c2c883e30bf2 0xdec226834b0a1a)) (q (w 0x54422341d186fe 0x10040458101028a 0x3b40e8840f0816 0x16d4074815b035a) (w 0xdba045c5af0866 0x20bc045813d0392 0x10cc29b810d00e6 0x1ccc29785af0fda))) (q (q (w 0x1c2a007c00f002e 0xdac2974017826a 0x1f8c23b853902b2 0x57c0eb82208117) (w 0x3c1b4843281db 0x3e076808b0b5e 0xe40ae80a10095 0x3640ba81208073)) (q (w 0x28400e81570fae 0x1e401c804b05ee 0x10cc3dc806300ee 0x6c4259401d8b5e) (w 0x1f5c0a1840f1502 0x4d40bb86ed0e16 0xe60b2873302e6 0xa3a045c59d0415))))) (q (q (q (q (w 0x105c4a784290762 0x18cc31c85fb0cf2 0x9c022808b005a 0xe4076c1210236) (w 0x80a01cc0d90f46 0x7401c8157035a 0x10cc41a87ed0a6e 0x7627d85af0f72)) (q (w 0x6cc0ab83f90571 0x1f5c055870a8073 0x200209ac2cb026a 0x55409ac1350f4a) (w 0x5e3bd8016828b 0x5140258039027e 0x743f1853908ee 0x5c02540398f92))) (q (q (w 0x3a40b0807702ae 0xe400e87e30a72 0x2fc00b82a281d3 0x1ccc15a82b90472) (w 0x2fc00b8156817f 0x80c09a8156802f 0x3a400b86b500ee 0x14e423b87c90072)) (q (w 0x268200bc01d0fc6 0x112c3c2837d00ee 0x1ccc00b8367039e 0x743f1853908ee) (w 0xe6205850a802f 0x5c05fc8350865 0x2cb200bc01d08ee 0x273a00ecac1008e)))) (q (q (q (w 0x113c239846d136e 0x2742074c4f702ee 0x1764124413581a6 0x5a0a2c0d105d2) (w 0x5a40a2400f801e 0x5463d187f5002f 0x5564c7894f0c0d 0x25bc22383730881)) (q (w 0x143c1a5835112f6 0x5762b3882a82b7 0x51e09e81470445 0x152a0bac9a90231) (w 0x13043d541ad8bd6 0x10bc03082928363 0x14e432183fe8367 0x124027811c839f))) (q (q (w 0x13e4e98a348093 0x13c507848b0261 0x51c2c541318b1e 0x3642d787ac828f) (w 0x58e0ac816283a3 0x21020e9c5391125 0xa0a018c0330062 0x76613789110b82)) (q (w 0x85a0edc4a90f1d 0x1b409a41dd8b5e 0x2afc4988aec826b 0x1e2c3e6803d03e6) (w 0x16a417487cf0fa2 0x1dcc11b8319044a 0x159417f87cf1656 0x132411585e313aa))))))) (q (q (q (q (q (q (w 0x1f320f1c4cf0e46 0x36c54b81970b52 0x1f320fbc5ab0f5a 0x16a416f87730936) (w 0x7dc3808859035a 0x1c8c01a81e31622 0x78e3eb84cf011e 0x1c044a685b11621)) (q (w 0x1f5c267808f0e46 0x1724121896083ef 0x11ac31885590802 0x209c3b980db043e) (w 0x1eb439181f705d2 0x36e3eb84cf0b56 0x4e009801900b9 0x1f8a00cc78d13d1))) (q (q (w 0x16bc23b405d8b5e 0x7ee0de888c83ef 0x7fe24a848507e9 0x21b2100c731046d) (w 0x28cc24b84870cea 0x4e2101c013097e 0x28e55e882b0146 0x12a09cc8110f71)) (q (w 0x5600a801f0036 0x5200dc45309e5 0x48c00d84c30972 0x57c08682b88037) (w 0x143b8401f82ae 0x55c4f2410d8ede 0x216417c852c8247 0x82e33983b6840b)))) (q (q (q (w 0x2a1a091c1230efd 0x17ac06d420f88be 0x101c21942118fae 0x5460a8870a842b) (w 0x172210dc4050029 0x17c4047855b03fe 0x88c16d8a788443 0x1541108579002a)) (q (w 0x8861ad892b011e 0x52115c4570029 0x16c400a422f812a 0x8c62f5808f129a) (w 0x2bfc11bc5a90efd 0x8fe496802c8473 0x11cc11887ed01d2 0xa2420b894f0852))) (q (q (w 0x19cc01380450c56 0x36426f88110242 0x10bc04e801302ee 0x26140a840e9944e) (w 0x21fc26980e90dee 0xcc11f40e98422 0x8fe213842908e6 0x54264848d0401)) (q (w 0x17ac04781ad0b0a 0x230420b823e8403 0x114013808b0c56 0x1e8c29981210236) (w 0x134c18d89990fda 0x8e4217817701b2 0xc6c4cc87d68117 0x3a411c808b09a6))))) (q (q (q (q (w 0x14fc4aa87e68117 0x108c19685c1071e 0x181c01682690d06 0x3c431982070c16) (w 0x136c0c78063008a 0x22cc090811b0ce6 0x10bc0bb80d904b6 0xa941618a3d050a)) (q (w 0x1f9c2e040e98b6a 0xb41348533065a 0x18c3198607040e 0x136c0c780f501e2) (w 0x22cc40886730242 0x3a40bb80d904b6 0xa941618a3d050a 0x93c08d40e98b6a))) (q (q (w 0x8c43eb4239947a 0x22c0748a490e02 0x102c052408b8026 0x3a604781fe814b) (w 0x28cc074820302a1 0x22c101c4bf0be2 0x1ee411886fc8117 0x1ecc0098177028a)) (q (w 0x90e04587ad0f06 0x102c07080e90f71 0x22e0458243089a 0x2d5434086c70b65) (w 0x13dc3f989b71692 0x3843f980fa81c3 0x10cc02285a90f7e 0x5dc06c88110242)))) (q (q (q (w 0x143de87c10f86 0x10ca074ca270b96 0x1efa07dc7bf0b52 0x61c07d42438b52) (w 0x1fb2123c533048b 0x3a412382498526 0x101c08640e98116 0x1a6425342478866)) (q (w 0x129442c855b01be 0x203452482df073e 0x17c42198407021a 0x92e01080130816) (w 0x84125853301f5 0x3a604580e9097a 0x17ac0d68a4d0455 0x1bf4009876f0636))) (q (q (w 0x1ecc3c18177028a 0x8ae505860e828b 0x47c12b80c905ce 0x3e407e881704b6) (w 0x1eac3d88783028a 0x3a43d687b902ee 0xcdc1f0408b8116 0x101c3b788270dfa)) (q (w 0x22c07487b90bda 0x1ebc2d487b88117 0x3a43d8808b0a66 0x35c1a38a9e8117) (w 0x107c08440e989ee 0x141c09140fd9396 0x15cc3f141098116 0xf1405141238a0e)))))) (q (q (q (q (q (w 0xfec50583010b82 0xbc210844e8147 0x244c542841501fa 0x28f40b588150602) (w 0x5dc4db80d70fe6 0x7c4418402f89ee 0xbc19783fb0146 0x5dc3f980d7136e)) (q (w 0x141c3f687f509ee 0xd400285cb0246 0x10ca017c1090116 0x22c01780a38a0e) (w 0xdfc24380b4805f 0x103403c87df0302 0x141a05ac44d0026 0xf3400a40fd8116))) (q (q (w 0x11340098497090e 0x42625f85f11466 0x34c2c380ef1265 0x3f408481238e16) (w 0x22c051802f089a 0x141c2b98476805f 0x1ee2017c08b005e 0xbc04580fd8a0e)) (q (w 0x8cc1d98500805f 0x22e3c18ac3029e 0x8fa0a2c4670029 0x8e4326414f8cc6) (w 0x8ce2f588f883e3 0x3bc4a942398efe 0x8e411988e71382 0x14c40ac81b50b96)))) (q (q (q (w 0x1e92119c02f0ae2 0x133400a423982b2 0x1dc416283650497 0x17ac2ef8b130472) (w 0xbc2b881870866 0x27c19642338466 0xe5434281a30b82 0xfac0bb8a3d07d2)) (q (w 0x93e237802e813f 0x28a129c159151d 0x1ee2051c24f0466 0x93c3d5802f00c2) (w 0xbe05180fd0146 0x28e19684250655 0x93e59582ff0bc5 0x24d212bc0cd129d))) (q (q (w 0x6f4157871505fe 0x12fc22080ef097e 0xa3a12fc537089a 0x9862148b1d08e6) (w 0x33420b82570512 0xa3c21440cd8006 0x9de1e4843284e3 0x9e613b85a90969)) (q (w 0x1dfa13ec5eb1379 0x74c1228391056e 0x62c10980ef049a 0x3640bb86731022) (w 0x172c2da821109be 0xbc0c3809d05fe 0x199c23a82ee83a7 0x69431c863502aa))))) (q (q (q (q (w 0x7b40f48067045a 0x1e8c3bf895d036a 0x26bc16485a90866 0x240bb871d09f6) (w 0x9e20d2c02f030e 0xd400481a50a6e 0x61c17f802f03a6 0x14e42b987cc806b)) (q (w 0x7bc126819e834b 0x1fb20cfc1971126 0xe443fa41d38722 0x5dc30b81f083df) (w 0xc14180802f01b2 0x91617f803503de 0xbc29b846f03a5 0x2a844798968849b))) (q (q (w 0x914283871d02d6 0x28f417f81ef049a 0xd41828301005e 0x9161758aee83df) (w 0x2af41fb81990551 0x6f44a4899b09ee 0x18dc0c883b6849b 0xc141808a3d050a)) (q (w 0x14dc0de81e9004a 0x1b5412241919196 0x91618283010c92 0x64412283f70485) (w 0x232c0de81e9004a 0x9dc21987c30a6e 0xbc17f85cb030e 0x141a012c1ef006a)))) (q (q (q (w 0x943eb85eb01b6 0x17c425f85e2804b 0x36e01282ff006b 0x8406d82150ee1) (w 0x17c455940db804a 0x7be12f87ec8323 0xd6c25f85e50ae2 0x3ea10ac02f0be2)) (q (w 0x15942b884bd1292 0x17c417f82151496 0x9401080db005e 0xd40c884bc804b) (w 0x2a1201ac02f0a6e 0xc6c3bf40db804a 0x1e9402f81a68323 0x78c2f587d6834f))) (q (q (w 0x36e06d802f03c7 0x17c433485410435 0x5942c64215897e 0x942f8821b865a) (w 0x1264252424581b6 0x154072816914e2 0xb7c21981650be2 0x9140028329065a)) (q (w 0x1dda072c02501b6 0xd401785370636 0x8f2122c0db01ca 0x9142b881a70816) (w 0xd42f8802f0026 0x12f211ec0db01ca 0x17c429b80250436 0x69c06d80e5005e)))))))) (q (q (q (q (q (q (q (w 0x36c01a823d054a 0x84a012c02f01ca 0x9ac04e85cb09be 0x26ac090403584de) (w 0x19e406680d90272 0x9f40bb80a30c12 0x1404e81e3006a 0xd60178025046e)) (q (w 0x7f44bb80910095 0x103c061817b0132 0xf2c231835e8123 0x139427088bd01a6) (w 0x270404884130e16 0x1dfc3768029135e 0x9a400985cb0a0e 0x9cc27d8005013a))) (q (q (w 0xbc0f18035004a 0x1dfc11886f68053 0x1f8c1008702806b 0xa1c1a084ae8123) (w 0x65c0f986fb0b36 0x181c56981d28133 0x65c06e8a27019a 0x2645aa867b1692)) (q (w 0x274012802f04d6 0xd4048831b000a 0x78c004801310fe 0xa60148005005e) (w 0x38201ac87f0a0d 0x141c1358099064a 0x172c21985a9012e 0x1ef40178005004a)))) (q (q (q (w 0x1404e80290f82 0x1fb42f58b1a8053 0x2b1c13986e5081e 0x9a401780290a6e) (w 0x16a43f64029804a 0x181c4c7805a8123 0x1fd40ec405b947a 0x187c4d7805b1542)) (q (w 0xbc01285a902ee 0x336269824e80b7 0xbc066864b0fb5 0x1f740ef87e6819b) (w 0x1f8a06dc53d0a7e 0x3342f587ed0876 0x336017802501b6 0x14017805b0012))) (q (q (w 0x16a404087be80b7 0x16c3e087c30866 0x14017802903c6 0x14dc0488ac68053) (w 0x11bc014c02f0052 0x13bc120812680b7 0x10cc36f8313006a 0x9cc02d810d04ee)) (q (w 0x94134802f0026 0x1401485710a22 0x1a4a01ac02f03c6 0x172c0d384f91382) (w 0xd41528029005e 0x16c0d3827680b7 0xa9400280290a22 0x3ea01ac02f006a))))) (q (q (q (q (w 0x16e017853908de 0xa601a8029030e 0xa201acb450efd 0x10442c840818406) (w 0x141c3f186ed0aae 0x9cc01485f104d2 0x4b40408025005e 0x3ec01480350026)) (q (w 0x1c2a01ac0290042 0xb7c17482210212 0x48a040c26b0132 0x2042838109089a) (w 0xd4012802f0026 0xd601482470052 0x16c3f685a90fb5 0xbc01a85370a72))) (q (q (w 0x141a01ac0290042 0x7bc01a85a9019a 0x11ec0178029006a 0x16e014802504d2) (w 0x9342c8834104c9 0x25c208847b097a 0x10cc05385a90616 0x9cc135805b0f86)) (q (w 0x9413485cb0b6a 0xbc01485f10042 0x26143dc4025806a 0x2784014c0250ede) (w 0x7ea01ac0250b96 0x26544cc856505fe 0x278401780250f72 0x1ec401a80250b96)))) (q (q (q (w 0xa541074035804a 0x65c05e85950116 0x16a43d7888709ee 0x138c1d6846b0412) (w 0x1ee42f5802f09c2 0x6b4125405b804a 0x293402d81710dfa 0x1ee42f584a10026)) (q (w 0x1ee418d8507004a 0x1dbc01480250f62 0xd401287ab0f5a 0xd62d487ae8053) (w 0x943d9802f0876 0xa43d8805b8a0e 0xa601287b9004a 0xa4040cb470f71))) (q (q (w 0x22e012876f004a 0x5417483d30df9 0xc5426684d50fee 0x13e42ef81bb05fe) (w 0x1ee42b880130bd6 0xbc0458029004a 0x1ee2014c02501fa 0x1dbc0148025080e)) (q (w 0x16c3dc408b804a 0xc743d8405b804a 0xa42f8802500b6 0x2043d840298116) (w 0x9401780290a6e 0x5420082fa80b7 0x69c0b7825911c2 0x17c3d2857100b6)))))) (q (q (q (q (q (w 0x14e43d7869506ca 0xbc01485370f62 0x21c0bc4025804a 0x280c1058a2e8053) (w 0x21c41708177050a 0x1c2a017c17704b6 0xf1c00a405b945a 0x213c42d867480bf)) (q (w 0x163c225804f0262 0x16c3eb40818026 0x264c21e80ef0102 0x20601285ab0896) (w 0x158a045c5ab0049 0x9401b80250102 0x38c075408189a6 0x14c03b83bd06ea))) (q (q (w 0xd9c3c2837d06ee 0x14e00983490896 0x5ec540822f0159 0x27204bc1430123) (w 0x2662a1853f14ba 0x2a0404883fd0029 0x9442ed40a78286 0x13442e340ad861a)) (q (w 0x42c1fe809503fa 0x2b3a04ac01302f6 0x147442940bd8b72 0x33624483070fee) (w 0x3fa06dc0330665 0x5ec05340e19352 0x38e5688516814f 0x1e7c3f88b490c0e)))) (q (q (q (w 0x15ac2ed40e5850a 0x182a075c3070956 0x3940758acf01c6 0x204440580f101ea) (w 0x1e7c3f880d902ee 0x1cf2071c2850b42 0x17ac047894d040a 0x16843be80e30ffe)) (q (w 0x1c06d408f8026 0x1baa06dc7a9053e 0x36a071cac90122 0x11b4567884b16aa) (w 0x1e7c3f880db88e6 0x2c402540e581b2 0xd1430480ff02be 0x48440887c5008a))) (q (q (w 0x1cf42ac80870ce6 0x25344df80e5078e 0x10bc17f83030612 0x8043ff82a50fe2) (w 0x11ac2d0817701b2 0x36a058c013011e 0x278c2c540db88d2 0x1cf42ac832d04d2)) (q (w 0xf1c0bb894d137e 0x4c10087ff0956 0x2c43cf87f101b6 0x23e04785a101b2) (w 0x26fc134826d01c5 0x23c4a680e3950a 0x176a047c5a10162 0x2c606d84ab0ace))))) (q (q (q (q (w 0x26fc56480970dd5 0xc1c50180b0812f 0x23c31640b1850a 0x1c2423a862c811f) (w 0x1ff4047c5a1011e 0x22ec09e814481b7 0x22dc400896d0a5a 0x11ac2d2841308a2)) (q (w 0x21a40a340e58026 0xc440e484010aba 0x228c15b8015062e 0x504085844314ae) (w 0x3ae009845100ae 0x172c07580b10efd 0x16943dc80d901ca 0x15c3f687f50f46))) (q (q (w 0x52047c08f01b6 0x22401440b18996 0x2262d587fc8053 0x12a06dc0130461) (w 0x7e404381490256 0x5ec39e85590106 0x1bac043c40f129a 0x204c2ba884d05e6)) (q (w 0x1fac00980d907ae 0x2243db84750e12 0x396235808f0ffa 0x1bac16f8095010d) (w 0x18ec2a2829f0efa 0x36c3ff80d9032e 0xd2c01482f6810f 0x1cf41e380bc8053)))) (q (q (q (w 0x21c3f085530052 0x25344df817708d6 0x1fc43cf80db0ffe 0x1edc07284750e12) (w 0xa604787fd0112 0x1fb202fc55f00bd 0x15e01480570b42 0x26bc09081e111f5)) (q (w 0x9ac45486f0810f 0xa7c17382e1010e 0x21e29a819702ee 0xa42d085a50f71) (w 0x3962d08430817b 0x21a075c8671639 0x16843d187f501b2 0x15c05e847301ca))) (q (q (w 0x1f3a014c08f0052 0xa42784057866a 0x23e0be80a4810f 0x21c014844d0fa9) (w 0x233c3c48014817b 0x1ff4072c5f5080a 0xa43ea84c1017a 0x236a014c46b010e)) (q (w 0x87c3db4087829a 0x34417480290112 0x624071864c817b 0x253404b812100d2) (w 0x21c4408846905ce 0x5dc3cf87f1060e 0x18aa071c7fd01b2 0x48403280690c4a))))))) (q (q (q (q (q (q (w 0x10bc4a680971022 0x3640bb879f0052 0x36c3ff80e30ffa 0x1c2404487b70ffa) (w 0x12a04bc7d5017a 0x1dec4b589eb009e 0x63c0ad404f8896 0xa4213859d1182)) (q (w 0x180c3f0855301b2 0x1edc01487fd01b2 0x52044c0970112 0x25e226882505b2) (w 0xbca05ec0130445 0x4c33a40db8026 0x3ee00981c881c7 0x243a07ec0130439))) (q (q (w 0x4c28a41098026 0x4e00980c0821b 0x1dc10380411511 0x38c09740418096) (w 0x11342fa88cf114e 0x4e00983a08183 0x102c2d484c10b4e 0x224091c44d006e)) (q (w 0x214446340898ffa 0x36c4fc80bc824f 0x137c5024087810e 0xdc205ec28512ae) (w 0x123c00a412b837a 0x4be027870a825b 0x12c07180630031 0x11141ee843f0242)))) (q (q (q (w 0x138407784a11146 0x11443dc80d90236 0x52c2d285a102ee 0x6604480290b42) (w 0x14aa014c40b0715 0x56407e408982b2 0x1ff400c80ae81fb 0x4e603486068263)) (q (w 0x181c32687c50a9d 0x1ff20a0c0690c02 0x1dec02540af815e 0x282c3e240ab8156) (w 0x1940a041458656 0x5060ac82ca80cb 0x13820a3c5a10f91 0x1cc025414988fe))) (q (q (w 0x640a3407380ee 0x169409840198262 0x640c3813111d6 0x1de20185ac8033) (w 0x5206fc0df0029 0x6842e141318976 0x56e1bc829a829b 0x1b720afc5ab0e15)) (q (w 0x3320b7c6fd0aa2 0x1bda066ca6301e2 0x10b429040f1870e 0x16ac3dd41718a3e) (w 0x290a0d0c0d902f3 0x2043e041a783ae 0x2043c041ad8fde 0x4f407e41bb8ee2))))) (q (q (q (q (w 0x100c0e4c18f039a 0x1f220e6c0ef0c56 0x1dfa0e9c8010102 0x10bc124814d0282) (w 0x1ef404087d88283 0x112424880e4829b 0x75e14281f481cb 0x76609983091509)) (q (w 0x56a0efc16f0735 0xc1c530851d10a6 0x32406a82850382 0x3c60788b1e83c3) (w 0x78e1428a03076d 0x1fe20f7c2110fb1 0x1e9a0fac7c30102 0x6820fcc7870102))) (q (q (w 0x1f5a0fdc0190102 0x1643bf41fd8afa 0x6f444e811280b3 0x7ec0e941138032) (w 0x166452a41fb8032 0xf5c3b8420185ce 0x15c38242038eee 0xb9414d40578fda)) (q (w 0x1140904205850e 0x48403782078236 0xf5444a406f8236 0x2241014209860e) (w 0x77e0ef87ac8113 0x223a0f8c46903e1 0x21c40f8832107aa 0x2043df420388d2)))) (q (q (q (w 0xdc3d8420b8fca 0x1e4053420f8492 0x212c4ed88448423 0xc241ef42139692) (w 0x95c14d84730426 0x29c31586e50512 0x257c1038063004e 0x36426f81210236)) (q (w 0x1c14027894d0f62 0x5c12487ed0eee 0x1dba027c0cf02ee 0x84e1b380a7833a) (w 0xcfc1bd8ab9088d 0x3bc31580bb0852 0x46c1038063004e 0x16ac10980d90242))) (q (q (w 0x119c058421b86ce 0x3f41b68447027a 0x17e43bf81590216 0x642da83670436) (w 0x9c0e640b189b2 0x48408d820700c6 0x1dc42d587ab01b2 0x33c02780b10f92)) (q (w 0x287a027c5cb02ee 0x1bb436f86e10bea 0x21040c781610286 0xcb40b281730222) (w 0x82405689510942 0xb0c0ad81b505c2 0xa14183889514c6 0x2b600c85b5054a)))))) (q (q (q (q (q (w 0xe420181c90ee5 0x3bc03180270c56 0x36408d8121040e 0x262c2608a1e8163) (w 0x2c40b2819d0ee6 0x2c62d5821306ce 0x1dfc01b8159017d 0x36a058c0b10fae)) (q (w 0x17d402a8b130aea 0x17d44ef80df017f 0x1dc43de81590816 0x2b405887c90dfe) (w 0x13e00b804f00ae 0x63418283df0c1d 0x3640908203040e 0x5dc12d85ab0f76))) (q (q (w 0x6ea056c0190102 0xd9c05680b1833a 0x1f2a056c019035a 0x64056808b8116) (w 0x8d40318254815b 0x7bc04081fb0072 0xe600c81d3119a 0x1f2c012807b0035)) (q (w 0x2b40f788cd0072 0x6402781ad03a6 0x27452e81f48037 0x6400d85430a7e) (w 0x100c05d814e8037 0x114013862b0512 0x6e51e801a8073 0x134426580530029)))) (q (q (q (w 0xe4090404f931a 0xe60bb80d91022 0x140c0da84a10b7d 0x52029c307112a) (w 0x1c0c43988b5017e 0x84203dc7cd0eea 0x2b63808101129a 0x1dec05580731285)) (q (w 0x29f400b805902be 0x2a40a081fd08a6 0x10bc12484330126 0x1bb408281fc819f) (w 0x10e40b981770942 0x24ec3a58051023e 0x35406488e7060a 0x57c2e180f914ca))) (q (q (w 0x10cc0548093002e 0xa40fe4051885e 0x14411c805881b7 0x924028c0cf1002) (w 0x6e00d842f0366 0x33e420822d10e1 0x15a06fc0d904b9 0x275c173854d0e3a)) (q (w 0x5e207ec7ed01be 0x20406780d900a6 0x5ba080c3670032 0x40407e410582e6) (w 0x3ec1a241018036 0x11f433b869e8223 0x17541d8828f08c6 0x66c10f87a90aca))))) (q (q (q (q (w 0x5dc05380890b2e 0x19cc003829b053e 0x10bc51e801701fa 0x29a044c2e7041a) (w 0xd9c027808901b2 0x2c4080801b01fa 0x6421783670202 0x1ee2044c01b01fa)) (q (w 0x13e06780d9009e 0xd9c027819d0efd 0x13e00d80fd0112 0x3643d5869b1605) (w 0x924030801b019e 0x21a044c285009e 0x1dec025807f01ce 0x1c121407f82f6))) (q (q (w 0x72c03f87ab01b2 0x282c37f86df00f2 0xb9c1068225002e 0x28f404480610ee2) (w 0x6e02782490036 0x92400d80510f91 0x654066401b809e 0x1f9c0d680df1082)) (q (w 0x13e51e8019085e 0x6c027836700a5 0x2b342d4820a809f 0x13c2d587bb01b2) (w 0x64040842f0036 0xa2405d8260809f 0x19e402280ff02aa 0x46c09087b10c12)))) (q (q (q (w 0x5dc2d584e700d6 0x1e4c06f801700ae 0x10bc027809d0036 0x14e02681e680a3) (w 0xeb4270827111bd 0x167c2de85d109c6 0x2c740f28339150a 0x10dc14484030176)) (q (w 0x5c08d8121008a 0x1a5c33c85b900d6 0x7aa03cc17709ce 0x16a43d781970a72) (w 0x10dc033811f009a 0x5dc03c80d90192 0x16ac529842f013a 0x13600c804f0036))) (q (q (w 0x36442683af0db1 0x1dcc37b876f0932 0x21e21781de80ff 0x1ec58e8725024d) (w 0x1fc1b3810b0b52 0x294c217809d002e 0x14c21b407b8b56 0x5cc13982fd023e)) (q (w 0x364064808700da 0x294c00b804d00f6 0x16d4028818b0b56 0x13c217809d0036) (w 0x3ac105404d8032 0x18c346833f0b52 0x36442681770242 0x6b40dd82dd0f76))))))))) (q (q (q (q (q (q (q (q (w 0x14600c842f0102 0x113448584ad1279 0x213437780510fb2 0xd9c16e87bb01b2) (w 0x6c02681ad0376 0x13c21780190102 0x12c087805a809b 0x3bc08187d70996)) (q (w 0x2634225809b13d6 0x862027c785006e 0x13c3dc88b3069a 0x10bc0e987f50f46) (w 0x72c02540518032 0x1134206890b0902 0x1e442687d70dda 0x1dfc02787b901b2))) (q (q (w 0x1fb40e9836700a2 0x10bc02687a30fea 0x1eaa026c01b0032 0x1e406c804f8b56) (w 0x4c2028c7870f86 0x6045a88085017e 0x36442686df081a 0x1ef424c85ab0f56)) (q (w 0x6c00b86ff00a2 0x92403087c30f0e 0x1840454051809a 0x13412480510032) (w 0x5dc3cb81a880a3 0xbfc56240538952 0x2ac0e581a70dda 0x1640af805303fa)))) (q (q (q (w 0x16d453e80170316 0x1fd43d182490036 0x13402887c90866 0x126c02e405b8032) (w 0x32417381b680c3 0x28bc03088e70602 0x1fd43d180f914ca 0xa62030c17700d6)) (q (w 0x1914051819f063e 0x65c29c84030c0e 0x1ac03085af0fc6 0x1e8c00d81770712) (w 0x1443e484330fea 0x57c06d8019009a 0x10cc02d8801002e 0x1443d187f50f92))) (q (q (w 0x2534048401b809a 0x146054809c809b 0x80419582e103c5 0x28f404c830714c6) (w 0x7d40d0802e80b7 0x5dc12d8a3d00b6 0x18600c8081085e 0xb427b89b701d1)) (q (w 0x1bc07f80690512 0x182434086350c82 0x81c328864d0c2a 0x11a4339811b0242) (w 0x512034c1770032 0x35c01a406d9692 0x84436e806d0c0e 0x3540648b1f129a))))) (q (q (q (q (w 0x5dc0ec806901b2 0x1442d58a53085e 0x1be00d801900c2 0x1bc29980390069) (w 0x18421785ab14a6 0x8fa037c0190036 0xa2405d84030fe6 0x11401c862b00d2)) (q (w 0x3644088121004e 0x1bc0fc85ab0f76 0x10bc040806100a2 0x9e0bb80190036) (w 0x5dc1e8825b00b5 0x1eac06c806880b7 0x18c3a3806c80df 0xd5c108837f0016))) (q (q (w 0xf9c22d8419110a 0x1ca43cb84e30292 0x1bc0c384a903b6 0x5c277817703b2) (w 0x2e02d85ab14a6 0x1be52980390f55 0x12a439485130291 0x5c005806f030e)) (q (w 0x16d42d58a5308b2 0x6c02d817709b2 0x16c0288019004e 0xb840eb400b8036) (w 0xa145018a3d05ce 0x89c18081d680b7 0x16c197832b1102 0x280c51e8177005e)))) (q (q (q (w 0x2a43e1402f850a 0x1be01284dc80b7 0x9c00580798b56 0x14dc03b400b8032) (w 0x214419640278032 0x46c09080ef03ca 0x36401a407782ee 0x65c2d58b4500ee)) (q (w 0x5dc2da818b004e 0x2c00d863b00a2 0xfa03bca3d0032 0x17c199407b8b52) (w 0x10a4239846d0416 0x2ec12b894d163a 0x81c31586ef0512 0x1eec06c8811109a))) (q (q (w 0x7d400b870d0b56 0x1ac217808100c2 0x6403c801902ee 0x17c04981f880bf) (w 0x6c00c800b00ee 0x12400e8abc8017 0x220a00ec01901b2 0x14dc2b481b90612)) (q (w 0x194070811880bf 0xa243e281ab0c12 0x1db419585970b36 0x209c2a68a45040a) (w 0x26406882e902d2 0x16f44ff883c80c3 0x14641f783b9072a 0x19644a82850ace)))))) (q (q (q (q (q (w 0x168c2ed859307c9 0x1de183809914ba 0x99c032817304b5 0x2b4401582d500ee) (w 0x181c34786970062 0x14742348b4916aa 0x210443881c112ae 0xa14183820103c2)) (q (w 0xd1a015c42f0132 0xc60b88a9f0ace 0x407f81c70b36 0x194434086090006) (w 0x26423486490c7e 0x26a44bf85228003 0xa2430380038092 0x18cc000802d0b36))) (q (q (w 0x11a404c86510c0a 0x18ac307811c8003 0x166c144819b0006 0xb9c0b9829b053e) (w 0xc2000c0010ce6 0x192431f86510d02 0x18401580008007 0x7443e6402d885e)) (q (w 0x16ac04786fc8063 0xb40188065866e 0x2af2016c42f00c2 0x22b4024811d008e) (w 0x26423480070006 0xc627b8019085e 0x149c19b808f01e1 0x184015802d0062)))) (q (q (q (w 0xae00d800b085e 0x2554258867f0d51 0x164c2de851f079e 0x15a418485d70bb6) (w 0x10542588806805b 0xcc2b3869d0852 0x22cc05e80770ca2 0xb404c83070402)) (q (w 0xa018c4df01b2 0x13dc00e8007800e 0x36426f80310002 0x10bc04c802d0056) (w 0x1a015c01b0016 0x4e2003c4f708d2 0x46c090820701e6 0x181c07b8a588067))) (q (q (w 0x1b401980d50192 0x16ac00b816f020a 0x11e267805b009e 0xcb42d582e90209) (w 0x11c09983090652 0x740034047899e 0x364018802d0002 0x133c02380210003)) (q (w 0x2c00c802b00b6 0x7743d640078036 0xac01b80348057 0x1c299800b0a22) (w 0x3b2015c01b0032 0x7fc27a402d81b2 0x11342fa840b11a6 0x5c0168165015a))))) (q (q (q (q (w 0x10bc01580d90132 0x6400385330016 0x1c299807b0036 0x1e0a003c01b0032) (w 0x289c3c58787006e 0x19c0ba402b8126 0x5a4522864f0b36 0x6429b80d105d2)) (q (w 0xc403285268063 0xac02f863b00a2 0x25400a40358032 0xf419f82d2802b) (w 0x5424f855f0106 0x1dcc38086e1129a 0x169c2d483ba802b 0x10bc2fa88d303fe))) (q (q (w 0xd406c884d002a 0xac02f80510062 0x5628880190c76 0x66400e84030c0d) (w 0x54018c19709ee 0x36426f86170ca2 0x14402f802b006a 0x5600c85370c76)) (q (w 0x2cc0e7403580f6 0x100c1c983b30b2a 0xd40cb889115a6 0x6429b805f0056) (w 0x1944018807a806b 0xd406c84df0c2e 0x18ec02f8051002a 0x2c01580070a6e)))) (q (q (q (w 0x1eea003c0190036 0x1e404087d9006e 0x59405240158032 0xe0c1b040318932) (w 0x5c40aa86970d8e 0x1fcc0f886510ca6 0x14cc27b80dd003a 0x1c34018802d0ce6)) (q (w 0x107411984dd0fb2 0x61c0fa802b002e 0x5406c801908d2 0x12641d786ee803b) (w 0x1374386884d0fb2 0x7d400b801d004a 0x5420e80d9030e 0x6c005802b000e))) (q (q (w 0x4bc3bf40078032 0x1fd43d1802f002e 0x2e00387b90036 0xd5c2d7816706f5) (w 0x1dec442856500e6 0x1c2c1f3841915ee 0x1ca427181490efe 0x5dc01780170bf2)) (q (w 0x172c3fa87a30b6a 0x1f2425487b909b2 0x6400d80070016 0x1e8c3fa8052802b) (w 0x1c00587c9002a 0xe40ec80688017 0x1c3fa87a3005e 0x6c005818701b2))))))) (q (q (q (q (q (q (w 0x11cc05d8270802b 0x19e40aa8607032e 0x26bc2738027040e 0x36400a81771022) (w 0x1fd43d1801b0016 0x21dc13d400b800e 0x5f43bd807307b2 0x29f4385877f0926)) (q (w 0x114c3fa87a3002e 0x563eb80370f92 0xea40138325039d 0x65c44883c30f2e) (w 0xf643f184a104f6 0x2ac0be80430b5e 0x44c3bf81510926 0x114c3e481f7002a))) (q (q (w 0x6c28887b9006e 0x1f5c3fa87a30032 0x2d200ac0070016 0xb40b986ed0982) (w 0x5c38580010a66 0x61c3eb87f50f46 0x600c841d0866 0x13040858a7b012d)) (q (w 0x21340a886ed081a 0x1134000812b0efe 0x5420e80d90866 0x1e8c00d800b0fae) (w 0x1942000c0070fea 0x1f8c37687f30066 0x11a433985af0422 0x235c0bb851103ee)))) (q (q (q (w 0x1e8c0e980170e16 0x200400c80250fea 0x7141b081be8017 0x26dc0ea863f0d7e) (w 0x1f8c27b80d70fe6 0x5dc017800b0b5e 0x940fb87f50f46 0x1c00085111002)) (q (w 0x1c2a005c0190036 0x2c3eb80170052 0x200401287f50f46 0x2e00c80070002) (w 0xc3c14381f300b9 0x200401287f51692 0xa5c0f440158032 0x540dc826b0e3a))) (q (q (w 0x754303866d0146 0xe2403588af0192 0x16d40c881770316 0x940fb87f50f46) (w 0x19743bf85111002 0x40e9801b0016 0x542005c0070032 0x9400587d70052)) (q (w 0x6400380011002 0x1c3404086fe8003 0x2e01287ba800f 0x6c400ac1290211) (w 0xdc4398367089a 0x42c4a38096802f 0x27d4241812c8033 0x6e26385af02a6))))) (q (q (q (q (w 0x5200ec10b012d 0x1fea00ac87306ce 0x9e02a88a705be 0xd4a014c0010ac5) (w 0xae18381bd09ae 0x68a016c0010ae5 0x2b3c30086590476 0x1e540c189dd13b6)) (q (w 0x8a42398969059a 0x196413a402f8002 0x12ac1d5809f131e 0x3d401784e109ca) (w 0x255c0b589510452 0x22244af81850656 0xbe0bb83070132 0x51a018c4ab0755))) (q (q (w 0x1d40254033830e 0x40d7403580e2 0xf600082a28073 0x141a021c0011085) (w 0x406140478002 0x13e000857a8093 0x189a028c00112d1 0x400440538002)) (q (w 0x36000800c8013 0x4fa02ac00102ad 0x400f405b8002 0x600081a4803f) (w 0x74a02ec0470ff9 0x38c01d405f808e 0x2944a3804b090e 0x1304205844d14da)))) (q (q (q (w 0x1dfa01dc17d0092 0x52c3fe4061808e 0x10cc019832280cb 0x2e00587b68067) (w 0x1f2a034c14d0fa9 0x14ea035c7c7004a 0xd4026406d8216 0xca01ac40f0092)) (q (w 0x98a019c43300de 0x3d40c486550e9a 0xb8c155864d0c0a 0xcac4a880990452) (w 0x15b2026c3071112 0xbc030406f88e6 0xbe0168a3d0012 0x13c01780470fad))) (q (q (w 0x12c01c80fa805f 0x1540858049056e 0xc42724039803e 0xf420980c509c2) (w 0xcac02d804705be 0xe415b82ff01f6 0x107400480550216 0x3402782a5013a)) (q (w 0xa018c02d005e 0x1fcc0b684f705c6 0xbfc10b87cf0656 0x11415c82b702b2) (w 0x45408d812101de 0x27402a80390e02 0xb43e6800d054a 0x64c48181108007)))))) (q (q (q (q (q (w 0xd201cc22504de 0xbf419786e104d2 0x4dc00687d700a2 0x2e44b28428807b) (w 0x263c300811b082e 0x1160f681e900ce 0x9a413980350dc1 0x1f5c01e8303065a)) (q (w 0x27401c800d0a12 0xc00087cd054a 0xb4027802f0062 0xc7c08b8504806b) (w 0xe64d188a903ca 0x173c55f83f106b9 0xbfc15d81b5008a 0x1f409d8039065a))) (q (q (w 0x23423884790d0a 0x1a043478155016e 0x1934315861d0c42 0xa9404e89a30ca2) (w 0x21343958509135e 0x46c07782070242 0x1a1c3e74039801a 0xcfc16783cf02ba)) (q (w 0x105c4a7842908f2 0x1b8403180390c56 0x213408d8121040e 0x26bc01a8701022a) (w 0x1f343c580030002 0xa9404e800d0062 0x174016804f005e 0xe02384328003)))) (q (q (q (w 0x6027841d0002 0xbe1a188970331 0xa000c0430001 0x6000842f0052) (w 0xe016803f0fc5 0x113420580131465 0x4e01680e50bea 0xc601680470fc5)) (q (w 0x12c4f9836309f9 0x5f40248a7b014a 0xb4536840b089a 0xe60b4804c806b) (w 0xdc00980350e15 0x451e80390982 0x5e00b820e8027 0x11343f684c10029))) (q (q (w 0xd9c01389f2802b 0x4205844d006e 0x5fc3724027805a 0x9c02b891d026a) (w 0xac00b80150bea 0x1364009844d0816 0x101400e40138002 0xdc3b787b90362)) (q (w 0x2d6a00ac001089a 0x242c050810d06ae 0x15400f80410022 0x102c22680c10efe) (w 0x1dfc02a806c8023 0x4008813d008e 0x26cc1a786ec8023 0x34c09a80d702ba))))) (q (q (q (q (w 0xd5c1b3870b0fda 0x744d7843f14f6 0x1dfc00684c10216 0x241200bc001089a) (w 0x7fc24c88d3003a 0x17d422685a7080a 0x5400880170982 0xc404e80010816)) (q (w 0x56423b40118026 0x11c016877f001e 0x4c01880110a72 0x3c02387c8801f) (w 0x18c1348162801f 0x3bc006811f065a 0x56415a82ff0572 0x48c032400d80aa))) (q (q (w 0x46000800f09b2 0x19400885a10f8d 0x3e007800109b2 0x5f4260844d0031) (w 0x4010804e8023 0x10bc0574001801e 0x60218001001e 0x1f843f280810005)) (q (w 0x17a001c001005a 0x1ce4083400f8002 0xa3420d86ed0b3e 0x235c0a480530422) (w 0x5dc400841d026e 0x8ac32b40138002 0x4c38580c70e9a 0x3e40bb8023145e)))) (q (q (q (w 0x26dc0c2811f0602 0x13dc0bb84350fe6 0x14cc0e180a90b56 0x6c0fe401381f2) (w 0x42d588010026 0x28f4007842f00b2 0x42db40138006 0x284406585fe802b)) (q (w 0x54330846d089e 0x1bc3f980d7136e 0x13dc51e806902ee 0x43fc80030a66) (w 0x2c0c380330246 0x400980251002 0x11c400400380ba 0x401480250027))) (q (q (w 0x1544f2806a802b 0x5400187ff0052 0x61c00540038002 0xe00080030052) (w 0x922005c0010025 0xc02c85290102 0x174005800f0102 0x1fbc01480248017)) (q (w 0x2c001800d0002 0x1ffc12987ea801b 0xc0058055001a 0x1a2001c0430002) (w 0xc01680010012 0x1f9429c80050013 0xc000804f0ffe 0xab4355400b805a)))))))) (q (q (q (w 0xbc514858302d2 0x1e9c3fc8125000e 0xc3f28539000a 0x360168001009e) (w 0x1ac006803b0015 0x1f9429c80050376 0xc02780010ffe 0x1012006c029005a)) (q (w 0x3bc0e980970982 0x4409280071452 0x1f9429c8005089a 0xb4001804f0002) (w 0x14035800b001a 0xc3f287ff0a72 0xb40008029009e 0x13c0c380088007))) (q (w 0x9410a8064800b 0x14014844d09b2 0x61c03540038006 0xc000804f0052) (w 0x86 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h12 h28 h32 h44 h58 h59 h62 h64 h76 h79 h100 h116 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u137 := (R Z3401 u205 205)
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
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4167 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1038 u116 116),(R u120 (R u100 Z2049 100) 120),Z3321⟩,⟨Z287,(R u120 Z1227 120),(R Z2355 u62 62),Z3649⟩,⟨(R u79 Z550 79),(R u32 Z1554 32),Z2560,Z3952⟩,⟨Z818,(R (R u100 Z1870 100) u116 116),(R u120 Z2893 120),Z4064⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1073 85),Z2126,Z3388⟩,⟨(R Z375 u136 136),(R u122 Z1327 122),Z2382,Z3746⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u32 Z1609 32),(R (R Z2616 u59 59) u179 179),Z3998⟩,⟨Z904,(R u101 Z1896 101),(R u122 (R u121 Z2973 121) 122),Z4098⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),(R (R Z2219 u105 105) u123 123),Z3501⟩,⟨(R u65 Z443 65),Z1429,(R u79 Z2415 79),Z3821⟩,⟨Z705,Z1729,(R u37 (R u21 Z2719 21) 37),Z4024⟩,⟨Z954,(R u101 Z1937 101),(R Z3129 u62 62),Z4126⟩⟩,⟨⟨Z139,(R u85 Z1167 85),(R u37 Z2284 37),Z3559⟩,⟨Z491,(R u32 Z1501 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u79 Z775 79),(R Z1789 u36 36),Z2799,Z4043⟩,⟨Z992,(R u101 Z1997 101),(R (R Z3259 u123 123) u125 125),Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u21 Z1044 21),(R u120 Z2053 120),Z3326⟩,⟨Z293,(R u57 Z1245 57),Z2361,Z3665⟩,⟨(R u79 Z556 79),(R u32 Z1562 32),(R (R Z2566 u58 58) u178 178),Z3958⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1876 37),(R u120 (R Z2907 u116 116) 120),Z4084⟩⟩,⟨⟨(R u1 Z40 1),(R u21 Z1078 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3422⟩,⟨Z401,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2388,Z3753⟩,⟨(R (R Z644 u5 5) u15 15),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4004⟩,⟨Z922,Z1905,(R u122 (R u121 Z2977 121) 122),Z4102⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1131 21),Z2250,Z3517⟩,⟨(R u12 Z462 12),(R u21 Z1449 21),Z2420,Z3854⟩,⟨Z721,(R u100 Z1749 100),Z2753,Z4028⟩,⟨Z960,(R u37 Z1959 37),(R Z3208 u125 125),(R Z4131 u62 62)⟩⟩,⟨⟨(R u12 Z152 12),Z1182,(R (R Z2325 u105 105) u125 125),Z3602⟩,⟨Z504,(R u32 Z1512 32),Z2470,Z3913⟩,⟨(R u32 (R u12 Z789 12) 32),(R u100 Z1800 100),Z2824,(R Z4048 u62 62)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2020,(R (R Z3263 u123 123) u125 125),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1057 21),(R u120 Z2057 120),Z3352⟩,⟨(R u79 Z331 79),Z1288,Z2367,Z3689⟩,⟨(R u12 Z566 12),(R u79 Z1591 79),Z2594,Z3983⟩,⟨Z894,(R u37 Z1882 37),(R u120 (R Z2911 u116 116) 120),Z4088⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1083 21),Z2188,Z3449⟩,⟨Z406,Z1375,(R Z2404 u15 15),Z3774⟩,⟨Z651,Z1659,(R (R Z2645 u116 116) u123 123),(R Z4013 u62 62)⟩,⟨Z930,(R u37 Z1910 37),(R u122 (R u121 Z2981 121) 122),Z4117⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1142 21),(R u100 Z2257 100),Z3524⟩,⟨(R u12 Z471 12),(R u21 Z1461 21),(R u79 Z2426 79),Z3896⟩,⟨(R u79 Z759 79),(R u100 Z1754 100),(R Z2778 u62 62),Z4033⟩,⟨Z970,(R u37 Z1970 37),Z3227,Z4135⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1196 32),Z2336,Z3613⟩,⟨(R u12 Z515 12),Z1532,Z2485,Z3942⟩,⟨(R u32 Z793 32),Z1817,(R u120 Z2837 120),Z4055⟩,⟨Z1016,(R (R Z2037 u36 36) u56 56),(R u120 Z3298 120),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1064 85),(R u57 Z2076 57),Z3372⟩,⟨(R Z349 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2371,Z3696⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1597,Z2607,Z3991⟩,⟨Z899,(R u101 Z1890 101),(R u57 Z2926 57),Z4092⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1104 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3495⟩,⟨(R u1 Z420 1),(R (R Z1391 u89 89) u123 123),Z2411,Z3816⟩,⟨Z681,(R u37 (R u1 Z1678 1) 37),Z2662,Z4018⟩,⟨Z943,(R Z1931 u166 166),(R u122 Z3094 122),(R Z4122 u62 62)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1156 85),(R Z2272 u76 76),Z3550⟩,⟨(R u12 Z475 12),(R u85 Z1481 85),Z2435,Z3902⟩,⟨(R u79 Z771 79),Z1782,(R u120 Z2793 120),Z4039⟩,⟨Z983,(R u101 Z1985 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4140⟩⟩,⟨⟨(R u100 Z186 100),(R u120 Z1215 120),Z2347,Z3639⟩,⟨(R u12 Z522 12),Z1546,Z2511,Z3947⟩,⟨(R u32 Z797 32),(R u100 Z1866 100),(R u120 Z2841 120),Z4059⟩,⟨Z1026,(R u120 Z2045 120),(R Z3313 u96 96),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1039 u116 116),(R u100 Z2050 100),Z3322⟩,⟨Z288,(R Z1229 u96 96),Z2356,Z3651⟩,⟨(R u79 Z551 79),(R u32 Z1557 32),(R (R Z2562 u58 58) u178 178),Z3953⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1873 37),(R u120 Z2894 120),Z4081⟩⟩,⟨⟨(R u1 Z37 1),(R u85 (R Z1075 u69 69) 85),Z2135,Z3390⟩,⟨(R Z378 u136 136),(R Z1335 u89 89),Z2383,Z3747⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1614 32),(R (R Z2618 u59 59) u179 179),Z4000⟩,⟨Z906,(R u101 Z1898 101),(R u122 (R u121 Z2974 121) 122),(R Z4099 u62 62)⟩⟩,⟨⟨Z88,(R u85 Z1111 85),(R (R Z2220 u105 105) u123 123),Z3503⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1443 u76 76) u96 96),Z2416,Z3823⟩,⟨Z718,Z1732,(R u37 (R u21 Z2720 21) 37),Z4025⟩,⟨Z956,(R u101 Z1938 101),(R u122 Z3196 122),Z4127⟩⟩,⟨⟨Z141,(R u85 Z1168 85),(R u37 Z2287 37),Z3560⟩,⟨Z492,(R u32 Z1503 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3910⟩,⟨(R u79 Z776 79),(R u100 Z1796 100),Z2804,Z4044⟩,⟨Z995,(R u101 Z2000 101),(R (R Z3260 u123 123) u125 125),(R Z4146 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1046 21),(R u120 (R u100 Z2054 100) 120),Z3327⟩,⟨(R Z296 u69 69),(R u57 Z1248 57),Z2362,Z3666⟩,⟨(R u79 Z557 79),Z1566,(R (R Z2567 u58 58) u178 178),(R Z3959 u62 62)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1878 37),(R u120 (R Z2908 u116 116) 120),Z4085⟩⟩,⟨⟨(R u1 Z41 1),(R u21 Z1080 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3427⟩,⟨Z403,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2390,Z3755⟩,⟨(R u79 Z645 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2642 u113 113) u116 116) u123 123),Z4007⟩,⟨Z923,(R u37 Z1906 37),(R u122 (R u121 Z2978 121) 122),Z4114⟩⟩,⟨⟨(R u1 Z100 1),(R u21 Z1133 21),(R u100 Z2251 100),Z3519⟩,⟨(R u12 Z463 12),(R u21 Z1452 21),(R u79 Z2421 79),Z3866⟩,⟨Z722,(R u100 Z1750 100),(R (R Z2774 u56 56) u62 62),Z4029⟩,⟨Z962,(R u37 Z1960 37),Z3211,Z4132⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1187 32),Z2329,Z3603⟩,⟨(R Z506 u76 76),(R u32 Z1514 32),Z2482,Z3915⟩,⟨(R u12 Z790 12),(R u100 Z1801 100),Z2826,Z4049⟩,⟨(R (R Z1013 u28 28) u148 148),Z2026,(R u120 Z3292 120),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),Z3353⟩,⟨(R u79 Z334 79),Z1293,Z2368,Z3690⟩,⟨(R u12 Z567 12),Z1592,Z2600,Z3984⟩,⟨Z896,(R u37 Z1885 37),(R u57 Z2923 57),Z4089⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1085 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3488⟩,⟨(R u1 Z408 1),(R Z1388 u89 89),(R Z2406 u15 15),Z3810⟩,⟨Z654,(R u37 (R u1 Z1666 1) 37),Z2649,(R Z4014 u62 62)⟩,⟨Z934,(R u37 Z1911 37),(R u122 (R u121 Z2982 121) 122),Z4118⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1143 21),(R u100 Z2260 100),Z3525⟩,⟨(R u12 Z472 12),(R u21 Z1462 21),(R u79 Z2427 79),Z3899⟩,⟨(R u79 Z761 79),Z1756,(R u120 Z2790 120),Z4034⟩,⟨Z971,(R u37 Z1972 37),Z3231,Z4136⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1199 32),Z2340,Z3632⟩,⟨(R u12 Z516 12),Z1536,Z2486,Z3943⟩,⟨(R u32 (R u12 Z794 12) 32),(R u100 Z1846 100),(R u120 Z2838 120),Z4056⟩,⟨Z1020,(R u100 Z2042 100),(R u120 Z3301 120),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1065 85),(R u57 Z2080 57),Z3375⟩,⟨Z353,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2372,Z3742⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u79 Z1598 79),Z2610,Z3992⟩,⟨Z900,(R u101 Z1892 101),(R u57 Z2927 57),Z4093⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1105 85),Z2201,Z3496⟩,⟨(R u1 Z421 1),(R (R Z1393 u89 89) u123 123),(R u79 Z2412 79),Z3817⟩,⟨(R Z692 u142 142),(R u101 (R u65 Z1692 65) 101),Z2700,Z4020⟩,⟨Z944,(R u101 Z1932 101),(R (R Z3103 u116 116) u123 123),Z4123⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),Z2276,Z3553⟩,⟨Z478,(R u85 Z1487 85),Z2437,Z3905⟩,⟨(R u79 Z772 79),Z1785,(R u120 Z2794 120),Z4040⟩,⟨Z985,(R u101 Z1986 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4141⟩⟩,⟨⟨Z262,(R u120 Z1218 120),(R Z2352 u62 62),Z3641⟩,⟨Z528,(R Z1547 u96 96),Z2541,Z3948⟩,⟨(R u79 Z805 79),(R (R u100 Z1867 100) u116 116),Z2849,Z4060⟩,⟨Z1029,Z2046,Z3317,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1040 u116 116),(R u120 Z2051 120),Z3323⟩,⟨Z290,(R u57 Z1239 57),Z2358,Z3661⟩,⟨Z554,(R u32 Z1558 32),(R (R Z2563 u58 58) u178 178),Z3954⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1874 37),(R u120 Z2905 120),Z4082⟩⟩,⟨⟨(R u1 Z38 1),Z1076,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3413⟩,⟨(R Z379 u136 136),Z1341,Z2385,Z3749⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1620 32),(R (R Z2620 u59 59) u179 179),Z4001⟩,⟨Z908,(R u101 Z1901 101),(R u122 (R u121 Z2975 121) 122),(R Z4100 u62 62)⟩⟩,⟨⟨(R u1 Z90 1),Z1128,(R Z2221 u123 123),Z3505⟩,⟨Z459,(R (R Z1445 u76 76) u96 96),(R u79 Z2417 79),Z3824⟩,⟨Z719,(R Z1734 u36 36),(R u101 (R u85 Z2736 85) 101),Z4026⟩,⟨Z957,Z1957,Z3198,Z4128⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1169 85),(R u37 Z2290 37),Z3598⟩,⟨Z502,Z1506,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3911⟩,⟨Z777,(R u100 Z1797 100),Z2806,Z4045⟩,⟨Z1001,Z2009,(R Z3261 u125 125),Z4147⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1048 21),(R u100 Z2055 100),Z3328⟩,⟨(R (R Z321 u5 5) u15 15),(R u57 Z1251 57),Z2365,Z3668⟩,⟨Z558,Z1571,Z2586,Z3960⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),(R u120 Z2909 120),Z4086⟩⟩,⟨⟨(R u1 Z42 1),(R u21 Z1081 21),(R Z2165 u105 105),Z3428⟩,⟨Z404,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z3756⟩,⟨(R u79 Z647 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2643 u113 113) u116 116),Z4008⟩,⟨Z924,(R u37 Z1907 37),(R u122 (R u121 Z2979 121) 122),Z4115⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1140 21),(R u100 Z2254 100),Z3521⟩,⟨Z469,(R u21 Z1456 21),(R u79 Z2424 79),Z3868⟩,⟨Z723,(R u100 Z1751 100),(R (R Z2775 u56 56) u62 62),Z4031⟩,⟨Z967,(R u37 Z1961 37),Z3225,Z4133⟩⟩,⟨⟨(R u12 Z158 12),(R u32 Z1190 32),Z2330,Z3608⟩,⟨(R Z509 u76 76),Z1517,Z2483,(R Z3916 u62 62)⟩,⟨(R u32 Z791 32),Z1808,(R Z2829 u56 56),Z4052⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2034 u36 36) u56 56),Z3293,(R Z4152 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1060 85),(R u57 Z2070 57),Z3357⟩,⟨(R u79 Z335 79),Z1294,Z2369,Z3691⟩,⟨(R u12 Z570 12),(R u79 Z1595 79),Z2604,Z3986⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z4090⟩⟩,⟨⟨(R u65 Z62 65),(R Z1102 u150 150),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3491⟩,⟨(R u1 Z415 1),(R (R Z1389 u89 89) u123 123),(R Z2408 u15 15),Z3811⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1672 1) 37),Z2651,Z4016⟩,⟨Z936,(R u37 Z1913 37),Z3052,Z4119⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1144 21),(R u100 Z2263 100),Z3545⟩,⟨(R u12 Z473 12),(R Z1470 u157 157),(R u79 Z2428 79),Z3900⟩,⟨(R u79 Z764 79),Z1763,(R u120 Z2791 120),Z4036⟩,⟨Z980,(R u37 Z1973 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4138⟩⟩,⟨⟨(R u100 Z180 100),(R Z1205 u56 56),Z2342,Z3633⟩,⟨(R u12 Z520 12),Z1543,Z2487,Z3944⟩,⟨(R u12 Z795 12),(R u100 Z1857 100),(R u120 Z2839 120),Z4057⟩,⟨Z1021,(R u120 (R u100 Z2043 100) 120),(R u120 Z3304 120),(R Z4158 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1066 85),Z2117,Z3378⟩,⟨Z365,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2373,Z3743⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u79 Z1599 79),Z2613,Z3995⟩,⟨Z901,(R u101 Z1894 101),(R u57 Z2928 57),Z4094⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1106 85),(R (R Z2217 u105 105) u123 123),Z3498⟩,⟨(R Z429 u137 137),Z1422,Z2413,Z3818⟩,⟨(R Z697 u142 142),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z4021⟩,⟨Z945,(R u101 Z1933 101),(R u57 Z3117 57),Z4124⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1159 85),(R u37 Z2278 37),Z3555⟩,⟨Z479,(R (R Z1496 u89 89) u125 125),Z2439,Z3907⟩,⟨(R u79 Z773 79),(R Z1787 u36 36),(R u120 Z2795 120),Z4041⟩,⟨Z989,(R u101 Z1987 101),Z3245,Z4142⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1221 120),(R Z2353 u62 62),Z3644⟩,⟨Z532,(R Z1548 u96 96),Z2551,Z3950⟩,⟨(R u79 Z807 79),(R (R u100 Z1868 100) u116 116),Z2850,Z4062⟩,⟨Z1032,(R u120 Z2047 120),Z3318,(R Z4165 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1041 u116 116),Z2052,Z3325⟩,⟨Z291,(R u57 Z1242 57),Z2359,Z3663⟩,⟨(R u79 Z555 79),(R u32 Z1560 32),(R (R Z2565 u58 58) u178 178),Z3956⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1875 37),(R u120 (R Z2906 u116 116) 120),Z4083⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1077 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3417⟩,⟨Z400,Z1358,Z2387,Z3752⟩,⟨(R (R Z642 u5 5) u15 15),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2639,Z4002⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2976 121) 122),Z4101⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1130 21),(R (R Z2222 u105 105) u123 123),Z3506⟩,⟨(R u12 Z460 12),(R (R Z1446 u76 76) u96 96),(R u79 Z2418 79),Z3825⟩,⟨Z720,(R Z1735 u36 36),(R u101 (R u85 Z2742 85) 101),Z4027⟩,⟨Z959,Z1958,(R u122 Z3201 122),Z4130⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1170 85),(R Z2299 u173 173),Z3601⟩,⟨Z503,(R u32 Z1511 32),Z2465,Z3912⟩,⟨(R u12 Z788 12),(R u100 Z1799 100),Z2823,Z4047⟩,⟨(R (R Z1010 u28 28) u148 148),Z2011,(R Z3262 u123 123),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1052 21),(R u120 (R u100 Z2056 100) 120),Z3351⟩,⟨(R (R Z326 u5 5) u15 15),Z1256,Z2366,Z3670⟩,⟨(R Z562 u76 76),(R Z1579 u15 15),(R (R Z2590 u113 113) u116 116),Z3982⟩,⟨Z883,(R u37 Z1880 37),(R u120 (R Z2910 u116 116) 120),Z4087⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1082 21),Z2170,Z3445⟩,⟨Z405,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2399,Z3757⟩,⟨(R u79 Z648 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4012⟩,⟨Z926,(R u37 Z1908 37),(R u122 (R u121 Z2980 121) 122),Z4116⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1141 21),Z2255,Z3522⟩,⟨(R u12 Z470 12),(R u21 Z1458 21),Z2425,Z3872⟩,⟨(R u79 Z751 79),(R u100 Z1753 100),(R (R Z2777 u56 56) u62 62),(R Z4032 u62 62)⟩,⟨Z969,(R u37 Z1969 37),Z3226,Z4134⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1193 32),Z2333,Z3610⟩,⟨Z512,(R Z1525 u62 62),Z2484,Z3917⟩,⟨Z792,Z1811,(R Z2830 u56 56),Z4054⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2036 u36 36) u56 56),(R u120 Z3295 120),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1061 85),(R u57 Z2074 57),Z3359⟩,⟨(R u79 Z346 79),Z1305,Z2370,Z3694⟩,⟨(R u12 Z576 12),(R u79 Z1596 79),Z2606,Z3989⟩,⟨Z898,(R u101 Z1889 101),(R u57 Z2925 57),Z4091⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1103 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3493⟩,⟨(R u1 Z417 1),(R (R Z1390 u89 89) u123 123),Z2409,Z3813⟩,⟨Z671,(R u37 (R u1 Z1677 1) 37),Z2656,Z4017⟩,⟨Z941,(R u37 Z1914 37),(R u122 Z3090 122),Z4121⟩⟩,⟨⟨(R u65 Z118 65),(R Z1154 u151 151),(R u100 Z2266 100),Z3546⟩,⟨(R u12 Z474 12),(R u85 Z1475 85),Z2429,Z3901⟩,⟨(R u79 Z768 79),Z1765,(R u120 Z2792 120),Z4037⟩,⟨Z982,(R Z1983 u167 167),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4139 u62 62)⟩⟩,⟨⟨(R u100 Z183 100),Z1214,Z2344,Z3635⟩,⟨(R u12 Z521 12),Z1545,(R u57 Z2490 57),Z3945⟩,⟨(R u32 (R u12 Z796 12) 32),(R (R u100 Z1865 100) u116 116),(R u120 Z2840 120),Z4058⟩,⟨Z1023,(R u100 Z2044 100),(R u120 Z3307 120),(R Z4159 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1068 85),Z2122,Z3380⟩,⟨Z372,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2375,Z3745⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u32 Z1608 32),(R (R Z2615 u59 59) u179 179),Z3996⟩,⟨Z903,(R u101 Z1895 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4097⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1108 85),(R Z2218 u105 105),Z3500⟩,⟨(R u65 Z434 65),Z1424,Z2414,Z3820⟩,⟨Z702,Z1712,(R u37 (R u21 Z2716 21) 37),Z4023⟩,⟨Z946,(R u101 Z1936 101),(R u57 Z3118 57),Z4125⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1166 85),(R u37 Z2281 37),Z3557⟩,⟨Z484,Z1500,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3908⟩,⟨(R u79 Z774 79),(R Z1788 u36 36),Z2796,Z4042⟩,⟨Z990,(R u101 Z1996 101),(R (R Z3258 u123 123) u125 125),Z4143⟩⟩,⟨⟨Z284,(R u120 Z1224 120),(R Z2354 u62 62),Z3645⟩,⟨(R Z538 u15 15),Z1553,Z2557,Z3951⟩,⟨(R u79 Z812 79),(R (R u100 Z1869 100) u116 116),Z2858,(R Z4063 u62 62)⟩,⟨(R Z1037 u116 116),(R u100 Z2048 100),Z3319,Z4166⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
