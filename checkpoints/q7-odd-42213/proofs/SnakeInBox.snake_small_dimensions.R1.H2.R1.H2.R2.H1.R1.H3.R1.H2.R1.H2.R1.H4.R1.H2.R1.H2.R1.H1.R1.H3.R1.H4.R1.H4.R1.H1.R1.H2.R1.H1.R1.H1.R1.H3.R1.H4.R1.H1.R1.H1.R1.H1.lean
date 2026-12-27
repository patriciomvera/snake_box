import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s2755658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342687) (lf 57349) (lf 57349)) (lf 1026919682631049348) (lf 14564335813) (lf 7047274537)) (node (node (lf 11342520453) (lf 2080894) (lf 11342520453) (lf 11342520453)) (lf 4228259887) (lf 53331750395921) (lf 2056439)) (node (lf 99516071190675) (lf 9002857885867424759956) (lf 6376104027) (lf 9445881521099734106334)) (node (lf 990895282853200020) (lf 12953575611) (lf 17114587351) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3309947) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 1794255) (lf 7315497005)) (node (node (lf 1216014783430656015) (lf 126458199326806) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 16040583343) (lf 14430150867) (lf 16443416757)) (node (lf 1237015) (lf 8254890043) (lf 68725987057741) (lf 3195139)) (node (lf 35736342700049) (lf 141300197744817) (lf 9445746397716005191840) (lf 3178813))) (node (node (node (lf 4764803079) (lf 1245208) (lf 4764803079) (lf 4764803079)) (lf 8560081976655523119240) (lf 13758931085) (lf 69826438291503)) (node (lf 2951695233922430500872) (lf 4362477585) (lf 8117540287063797563540) (lf 16846119099)) (node (lf 18143619768329) (lf 68723839311925) (lf 139103322218701) (lf 3326221)) (node (lf 10805780625) (lf 1459212463857246212) (lf 468429893160960036) (lf 3260741))) (node (node (node (lf 22541666164743) (lf 138549740404776) (lf 22541666164743) (lf 22541666164743)) (lf 7315234853) (lf 14027448519) (lf 495455339618631728)) (node (lf 3025491222364862709779) (lf 12148170899) (lf 9076798002144061571222) (lf 9445872513900345131228)) (node (lf 1269787) (lf 139101174472885) (lf 12913288357932669026382) (lf 3293467)) (node (lf 55528894341157) (lf 1468229558850871302) (lf 495453140528414790) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 1044953874766020804) (lf 860201)) (node (node (lf 11342651529) (lf 125357211287616) (lf 11342651529) (lf 11342651529)) (lf 7449468967) (lf 15101206735) (lf 2056419)) (node (lf 117110136283283) (lf 106115288703145) (lf 8255168603) (lf 9445881518900173848766)) (node (lf 14966595739) (lf 17114341567) (lf 53332690051153) (lf 3260715))) (node (node (node (lf 11074084997) (lf 98965710602256) (lf 11074084997) (lf 11074084997)) (lf 468396903785332744) (lf 6241787981) (lf 139104127590605)) (node (node (lf 113809185431687) (lf 126458870415456) (lf 113809185431687) (lf 113809185431687)) (lf 35737416622121) (lf 14430134419) (lf 2056315)) (node (lf 1252047976952643590) (lf 3959840795) (lf 12839492374438441861196) (lf 3293443)) (node (lf 1297071879269580816) (lf 141300197695649) (lf 1859683) (lf 3309885))) (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 8707854109071898083468) (lf 131407143362735)) (node (lf 7674566190327676371080) (lf 106114751783057) (lf 9003002018649834291348) (lf 68727731888189)) (node (lf 17593863946248) (lf 11658900736126696767540) (lf 14832804045) (lf 3227925)) (node (lf 15100813457) (lf 13758931077) (lf 9003074085041039229124) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 123157382692916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879686309) (lf 14966972615) (lf 1007715)) (node (lf 7748434236364146507923) (lf 33538661834789) (lf 123709622509781) (lf 9335178535360133824700)) (node (lf 1269907) (lf 12685058221) (lf 15101321435) (lf 3326241)) (node (lf 10773348927599370608644) (lf 15503909063) (lf 9076870068535266394310) (lf 3227987)))) (node (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (lf 1324114368627269638) (lf 1044953874766020744) (lf 15638241449)) (node (node (lf 1207006484530044932) (lf 117661971955796) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11879702695) (lf 15101206673) (lf 1859763)) (node (lf 99516071190661) (lf 105565532881064) (lf 14967070875) (lf 141304358772929)) (node (lf 12819062927) (lf 35738356260913) (lf 53332622934096) (lf 3211569))) (node (node (node (lf 11074183301) (lf 117657408552976) (lf 11074183301) (lf 11074183301)) (lf 101716168335525) (lf 7315628109) (lf 138554371571884)) (node (node (lf 13892706439) (lf 138553766936676) (lf 13892706439) (lf 13892706439)) (lf 3288719377) (lf 50583239802948) (lf 8523833435)) (node (lf 14429659287) (lf 12819325083) (lf 139103322218715) (lf 3178761)) (node (lf 1319057) (lf 9445602264933327044768) (lf 1876069) (lf 3244351))) (node (node (node (lf 13355786375) (lf 139648178307096) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 7449747535) (lf 131407076245678)) (node (lf 1204243) (lf 106114751733905) (lf 51682885648454) (lf 68727664771132)) (node (lf 101715094446217) (lf 106115557187765) (lf 53332690034775) (lf 3211543)) (node (lf 123708011454617) (lf 125908377247941) (lf 9003074083391570215076) (lf 3342663))) (node (node (node (lf 9731907719) (lf 139650057355316) (lf 9731907719) (lf 9731907719)) (lf 11611185293) (lf 14966972559) (lf 811059)) (node (lf 46732801122323) (lf 32988906012708) (lf 123709622509721) (lf 69827243663423)) (node (lf 12550627475) (lf 9298023808194401697964) (lf 140202833862863) (lf 3260709)) (node (lf 125906229469349) (lf 127007486173319) (lf 9076870068535266164902) (lf 3244381)))) (node (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (lf 127005338427527) (lf 745551) (lf 7315693645)) (node (node (lf 11610988677) (lf 138552693194836) (lf 11610988677) (lf 11610988677)) (lf 12819226791) (lf 5704933395) (lf 16980549845)) (node (lf 14295408773) (lf 1531963) (lf 68725987057755) (lf 141304291655872)) (node (lf 999903581619568790) (lf 35738289143856) (lf 53332488618016) (lf 3227955))) (node (node (node (lf 1105927) (lf 138548129792016) (lf 1105927) (lf 1105927)) (lf 101716705222793) (lf 14832771277) (lf 7449927727)) (node (node (lf 26940249612297) (lf 139654889193596) (lf 26940249612297) (lf 26940249612297)) (lf 4362477613) (lf 121510330785941) (lf 16980599003)) (node (lf 963853893275631750) (lf 35738222026805) (lf 16980353243) (lf 3326217)) (node (lf 15100813465) (lf 46734412128261) (lf 57731139018789) (lf 3350935))) (node (node (node (lf 13355901063) (lf 117659019165736) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 7449862223) (lf 7449747505)) (node (lf 5570207763) (lf 3557187603) (lf 423386199232135190) (lf 141304224719069)) (node (lf 7969822190145161576596) (lf 139100906021045) (lf 69825498701903) (lf 3326231)) (node (lf 29139809902597) (lf 56630687948871) (lf 61029808365639) (lf 3260747))) (node (node (node (lf 84122371432581) (lf 1835104) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 6510223439) (lf 2056437)) (node (lf 46732801122309) (lf 99517816152213) (lf 14564368537) (lf 69827176546366)) (node (lf 12684894357) (lf 1432179870104240174) (lf 14967070935) (lf 3211559)) (node (lf 125905692565637) (lf 15637995717) (lf 7047274597) (lf 3211615))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (lf 1368103) (lf 14027366537) (lf 860261)) (node (node (lf 92919001391241) (lf 116561118134336) (lf 92919001391241) (lf 92919001391241)) (lf 3288719375) (lf 5436448785) (lf 2023651)) (node (lf 117108257235091) (lf 9002839869819446395028) (lf 6241869907) (lf 9445881521099734106302)) (node (lf 990895282853200012) (lf 140200686117051) (lf 17114587343) (lf 3162411))) (node (node (node (lf 2508919334607006007301) (lf 3342715) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 26940786663433) (lf 14631420108) (lf 68726792429645)) (node (node (lf 1216014783430647814) (lf 138552827412566) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040452239) (lf 14698586323) (lf 17114783975)) (node (lf 47830433718291) (lf 4228341811) (lf 68725718556749) (lf 3227907)) (node (lf 53328528744465) (lf 141300197728441) (lf 9445746397716005126304) (lf 3195197))) (node (node (node (lf 1543626759) (lf 105563317338136) (lf 1543626759) (lf 1543626759)) (lf 8560118005452542083208) (lf 15906611405) (lf 13503584176538181550126)) (node (lf 2951695242168969052168) (lf 91880723694654925561987088) (lf 9003002018649834406036) (lf 2072701)) (node (lf 18143619751945) (lf 68723839311917) (lf 15101305037) (lf 3162383)) (node (lf 12953329817) (lf 1459221259950268420) (lf 486445941139210276) (lf 3293509))) (node (node (node (lf 13745036271621) (lf 139649252048936) (lf 13745036271621) (lf 13745036271621)) (lf 4094009357) (lf 14966989007) (lf 60480387940400)) (node (lf 10134659219) (lf 12550824083) (lf 9076770979996205891734) (lf 9445872513900345131196)) (node (lf 155035032051730) (lf 12953559213) (lf 12913288357382577635406) (lf 3326235)) (node (lf 55528894275589) (lf 14430101703) (lf 495453140528414758) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (lf 1324083581899038726) (lf 972891882010476680) (lf 15638257893)) (node (node (lf 1155085) (lf 126456722931776) (lf 1155085) (lf 1155085)) (lf 4228243471) (lf 14027448465) (lf 2056403)) (node (lf 10268876933) (lf 106115288703129) (lf 4501428942933745877018) (lf 9408965512754617893054)) (node (lf 12819112087) (lf 17114325179) (lf 53332690051105) (lf 3309867))) (node (node (node (lf 13221568645) (lf 1179664) (lf 13221568645) (lf 13221568645)) (lf 468400752277372936) (lf 7315529805) (lf 139104127590573)) (node (node (lf 11745239183) (lf 138553498501216) (lf 11745239183) (lf 11745239183)) (lf 26941189333009) (lf 14698569875) (lf 8523849851)) (node (lf 10268893331) (lf 4501284810151336230938) (lf 12839492372788973043788) (lf 3318163)) (node (lf 1297089471455625232) (lf 7121298999747529801888) (lf 6913040483) (lf 3326269))) (node (node (node (lf 2582715319200744800263) (lf 125354526933016) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 483373) (lf 1695823) (lf 140203773255855)) (node (lf 7674638256168252850316) (lf 106114751766697) (lf 1761367) (lf 68726792364093)) (node (lf 17593863929864) (lf 11658900736126696767532) (lf 16980353237) (lf 3277077)) (node (lf 15101075617) (lf 15369674949) (lf 9003074085041039229092) (lf 3227975))) (node (node (node (lf 9740061023700435124228) (lf 125356405981236) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12685025453) (lf 16040714439) (lf 1007699)) (node (lf 1220629) (lf 33538661834773) (lf 14564384981) (lf 9445872510601273245884)) (node (lf 1532059) (lf 139100905971885) (lf 123710025162959) (lf 3178789)) (node (lf 99517413531813) (lf 14430036103) (lf 9076870068535266394278) (lf 3277139)))) (node (node (node (node (lf 1409359877) (lf 3211631) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 1044953874766004360) (lf 128108541542568)) (node (node (lf 9731940485) (lf 123159530176596) (lf 9731940485) (lf 9731940485)) (lf 12819243183) (lf 1728595) (lf 1728691)) (node (lf 117108257235077) (lf 105565532881048) (lf 9224371956933029675162) (lf 141304224555201)) (node (lf 14966841499) (lf 35738356260897) (lf 436900847076114464) (lf 3260721))) (node (node (node (lf 13221666949) (lf 123154966773776) (lf 13221666949) (lf 13221666949)) (lf 128105521160359) (lf 6241755149) (lf 1957999)) (node (node (lf 13892968591) (lf 139653278580836) (lf 13892968591) (lf 13892968591)) (lf 35737416605737) (lf 50583239802900) (lf 8523833403)) (node (lf 118207768879239) (lf 12550824091) (lf 15101305051) (lf 3211529)) (node (lf 1581217) (lf 9445602263833815416992) (lf 59930162520133) (lf 3277119))) (node (node (node (lf 10134610055) (lf 98967321215016) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 6375989319) (lf 139654017433774)) (node (lf 1543675923) (lf 797232803100295312) (lf 51682885648406) (lf 563017030879117372)) (node (lf 119309428007061) (lf 12953559227) (lf 69825498701915) (lf 3227927)) (node (lf 1351717) (lf 125908377182341) (lf 9003074085041038983332) (lf 3162443))) (node (node (node (lf 92919001325703) (lf 1572928) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 16040714383) (lf 679987)) (node (lf 29138736029701) (lf 32988906012692) (lf 14564384921) (lf 69827243532351)) (node (lf 10403094669) (lf 1564735) (lf 15101321423) (lf 3309861)) (node (lf 125905424130181) (lf 127008023044231) (lf 9076870067985174806694) (lf 3277149)))) (node (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (lf 95668787273862) (lf 181425459019852) (lf 7315693613)) (node (node (lf 13758472325) (lf 139652204838996) (lf 13758472325) (lf 13758472325)) (lf 11745419407) (lf 6107619411) (lf 16980549813)) (node (lf 14295670933) (lf 4228358203) (lf 68725718605909) (lf 141304157438144)) (node (lf 999903581619568782) (lf 35738289143840) (lf 141302345474265) (lf 3277107))) (node (node (node (lf 1006706695) (lf 139647641436176) (lf 1006706695) (lf 1006706695)) (lf 128105521225897) (lf 15906513101) (lf 8523735119)) (node (lf 44532435656713) (lf 35737416572945) (lf 121510599237829) (lf 16980598971)) (node (lf 1253401) (lf 68723839311931) (lf 123709890928845) (lf 3178765)) (node (lf 12953329809) (lf 55530505150469) (lf 59930162274341) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 123156577386536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 6375989263) (lf 7315529777)) (node (lf 1812127763) (lf 3959840787) (lf 122609976533143) (lf 141304224653533)) (node (lf 7969822186296669536392) (lf 16980091067) (lf 69825364451415) (lf 3162395)) (node (lf 55528894308389) (lf 56630687883271) (lf 61029808365607) (lf 3293515))) (node (node (node (lf 9731907717) (lf 1867876) (lf 9731907717) (lf 9731907717)) (lf 8707709976289488437388) (lf 53331750412305) (lf 2007267)) (node (lf 10182836929063844724740) (lf 103915996881045) (lf 15101272217) (lf 69827176415294)) (node (lf 14832279693) (lf 1432213955031851066) (lf 17114587355) (lf 3227943)) (node (lf 125906229436549) (lf 15638077639) (lf 57731273498665) (lf 3277151))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (lf 25841275035655) (lf 14564237449) (lf 7047258153)) (node (node (lf 10268844169) (lf 117660629778496) (lf 10268844169) (lf 10268844169)) (lf 7449485359) (lf 6510223377) (lf 2023635)) (node (lf 12147925139) (lf 9002857884217955877012) (lf 8255152219) (lf 9445881521099733975230)) (node (lf 990895282450497676) (lf 12953575599) (lf 9371954918371161194702) (lf 3195179))) (node (node (node (lf 9463472261) (lf 83572547584016) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 1679437) (lf 68726792429613)) (node (node (lf 9731956871) (lf 139652339056726) (lf 9731956871) (lf 9731956871)) (lf 8781505959783715618958) (lf 14295916691) (lf 17114783959)) (node (lf 47830433718279) (lf 4228341787) (lf 12839366271999406669900) (lf 3252619)) (node (lf 53330676293657) (lf 141300197728433) (lf 9445746397715736690848) (lf 3244349))) (node (node (node (lf 2617434119) (lf 116558433779736) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 14832738445) (lf 140203773452495)) (node (lf 2951695242168969035784) (lf 106114751783081) (lf 9002984002601856041108) (lf 68727732019293)) (node (lf 17593863946260) (lf 68723570810925) (lf 16980386013) (lf 3211535)) (node (lf 15100813465) (lf 14295867589) (lf 130307766132901) (lf 3342661))) (node (node (node (lf 22541666164741) (lf 1474612) (lf 22541666164741) (lf 22541666164741)) (lf 7315365933) (lf 16040730831) (lf 60480119504944)) (node (lf 10403094675) (lf 102266662445202) (lf 9076798002144061472918) (lf 9445872513900345000124)) (node (lf 155037179535378) (lf 139101174472877) (lf 123710025195735) (lf 3211553)) (node (lf 10773132750418941878276) (lf 15503843527) (lf 468430992672604198) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (lf 1324114368627277863) (lf 1044949476048404616) (lf 128108608659625)) (node (node (lf 1206988890464952324) (lf 138551351017536) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 7449600047) (lf 15101206733) (lf 2056371)) (node (lf 12147957909) (lf 101716973658265) (lf 14967087323) (lf 141304359002337)) (node (lf 12819062935) (lf 17114325167) (lf 53332689952801) (lf 3326251))) (node (node (node (lf 11074117765) (lf 105562780467216) (lf 11074117765) (lf 11074117765)) (lf 468400752277356552) (lf 6241755205) (lf 139104127393965)) (node (node (lf 13892722831) (lf 139653010145376) (lf 13892722831) (lf 13892722831)) (lf 3288719401) (lf 1744981) (lf 8389615707)) (node (lf 118207768879251) (lf 12819341499) (lf 12839492374438441812044) (lf 3326211)) (node (lf 1297089473536073744) (lf 9445602264933595545760) (lf 194620404039779) (lf 3162431))) (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 483375) (lf 5436465223) (lf 139654017630414)) (node (lf 7674638256168252850312) (lf 97318390276241) (lf 52232641470535) (lf 68727664902236)) (node (lf 101715094462601) (lf 11658900734477227950124) (lf 16980353229) (lf 3293461)) (node (lf 106113677861009) (lf 14295801989) (lf 8707908163813707907236) (lf 3260743))) (node (node (node (lf 84122371432583) (lf 126455917625396) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 13893165199) (lf 1007667)) (node (lf 29138736029715) (lf 29140480991253) (lf 119311441764505) (lf 2089087)) (node (lf 1794203) (lf 16980091061) (lf 140202833862871) (lf 3195173)) (node (lf 125905692598437) (lf 15503777927) (lf 8781695141208057757862) (lf 3178845)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 647245) (lf 1941613)) (node (node (lf 11611021453) (lf 125358553464916) (lf 11611021453) (lf 11611021453)) (lf 11879702671) (lf 5839167571) (lf 9224480056518695862450)) (node (lf 117110136316053) (lf 101716906541208) (lf 1810525) (lf 141304291885280)) (node (lf 855771900466610318) (lf 35738356162593) (lf 53332622934048) (lf 3309873))) (node (node (node (lf 13221798021) (lf 125353990062096) (lf 13221798021) (lf 13221798021)) (lf 101716705222821) (lf 3984911095072614285324) (lf 8523735143)) (node (node (lf 927837190414786694) (lf 138553901154406) (lf 927837190414786694) (lf 927837190414786694)) (lf 26941055115281) (lf 46734747664404) (lf 13946306041455445753914)) (node (lf 14429642899) (lf 9224227824150620029082) (lf 139103053766869) (lf 3227913)) (node (lf 1843361) (lf 1613893) (lf 59930162520101) (lf 3309887))) (node (node (node (lf 11208351879) (lf 1376296) (lf 11208351879) (lf 11208351879)) (lf 12483674284) (lf 7449731143) (lf 7449976913)) (node (lf 1812111379) (lf 1466419) (lf 47834259308566) (lf 68726725247036)) (node (lf 6789122479188201341064) (lf 139101174472891) (lf 53332690001999) (lf 3277079)) (node (lf 29140078370853) (lf 1026937276964839556) (lf 1892455) (lf 3195211))) (node (node (node (lf 10268778631) (lf 1736788) (lf 10268778631) (lf 10268778631)) (lf 12684992653) (lf 8781650092566125265038) (lf 67076786634802)) (node (lf 46730922074117) (lf 29140413874196) (lf 15101272277) (lf 69826438225983)) (node (lf 12684845205) (lf 69823350956091) (lf 17114603743) (lf 3326245)) (node (lf 99517413499013) (lf 1035945575865442438) (lf 1908841) (lf 3293533)))) (node (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 1695949) (lf 8389501005)) (node (node (lf 13758734477) (lf 123159664394326) (lf 13758734477) (lf 13758734477)) (lf 16040452263) (lf 5839151123) (lf 16443547861)) (node (lf 117110136283269) (lf 4094124083) (lf 53332555767885) (lf 3162371)) (node (lf 999903581619536014) (lf 35738289045536) (lf 9445746397716005191888) (lf 3309875))) (node (node (node (lf 1543577607) (lf 92369177608216) (lf 1543577607) (lf 1543577607)) (lf 6789194545579406164104) (lf 14832738501) (lf 8523735087)) (node (lf 1771031555610981269512) (lf 4362477609) (lf 119311307415701) (lf 17114816731)) (node (lf 18143619768341) (lf 68723570860085) (lf 139103322218709) (lf 3195149)) (node (lf 15100813457) (lf 55531042021381) (lf 486445941139456068) (lf 3195205))) (node (node (node (lf 1122313) (lf 125355600674856) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 7449731087) (lf 60480388137040)) (node (lf 3422740499) (lf 1378133375302656018) (lf 9076798002144061571270) (lf 141304224653501)) (node (lf 7969822190145161576584) (lf 106115557138605) (lf 69825364418639) (lf 3244315)) (node (lf 55528088969221) (lf 1468229559387799623) (lf 56631493189671) (lf 3342667))) (node (node (node (lf 92919001325701) (lf 1884262) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 5436465169) (lf 2007251)) (node (lf 10182981059645083369476) (lf 6936804533563976614036) (lf 1008925627905638552) (lf 69826371108926)) (node (lf 846764701211852940) (lf 1432213955031851054) (lf 140202699579599) (lf 3260711)) (node (lf 810742502202318980) (lf 14027382921) (lf 860263) (lf 3293535))))) (node (node (node (node (node (lf 141838207991812) (lf 3309923) (lf 141838207991812) (lf 141838207991812)) (lf 56628003282983) (lf 15638143113) (lf 7047258153)) (node (node (lf 11342585993) (lf 123158187999296) (lf 11342585993) (lf 11342585993)) (lf 4228243495) (lf 12396644407632502292496) (lf 2023603)) (node (lf 14295408787) (lf 9002857885867424645268) (lf 6376087635) (lf 9445881521099197104318)) (node (lf 990895282853150860) (lf 140200686117039) (lf 1843297) (lf 3244331))) (node (node (node (lf 10000343173) (lf 92368640737296) (lf 10000343173) (lf 10000343173)) (lf 468400752277372964) (lf 5436448837) (lf 13429788191944442740780)) (node (node (lf 96216999387271) (lf 125359358771296) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 14698602707) (lf 16577781975)) (node (lf 1252013892092182534) (lf 8254906427) (lf 12839492374438441861204) (lf 3260675)) (node (lf 53330676293649) (lf 141300197695665) (lf 9445746396616225063072) (lf 3277117))) (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034107016) (lf 15906480269) (lf 140203773452463)) (node (lf 6493974569610265067656) (lf 97318524493969) (lf 9003002017000365523092) (lf 68727732019261)) (node (lf 13745371906056) (lf 11658630518499585720364) (lf 139103053717709) (lf 3178773)) (node (lf 12953329809) (lf 15369609413) (lf 130307497435301) (lf 3162439))) (node (node (node (lf 22541666230281) (lf 105565196386356) (lf 22541666230281) (lf 22541666230281)) (lf 3984766962290204639244) (lf 14027448463) (lf 59380607877168)) (node (lf 12013756563) (lf 1482805) (lf 9076798001593970114710) (lf 9445872513899808129212)) (node (lf 155037179789339) (lf 16980123837) (lf 140202833862875) (lf 3244321)) (node (lf 10773348923201055662084) (lf 13893165191) (lf 495453140528185382) (lf 3162451)))) (node (node (node (node (lf 9798992004) (lf 3309933) (lf 9798992004) (lf 9798992004)) (lf 1324114368224616454) (lf 1044953874094915720) (lf 15638257833)) (node (node (lf 1207006482650996740) (lf 139650862661696) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 4058562945784431820814) (lf 14027432081) (lf 1859795)) (node (lf 14295441557) (lf 106115288604825) (lf 14832853147) (lf 141304359002305)) (node (lf 14966546583) (lf 1581121) (lf 53332555735073) (lf 3178801))) (node (node (node (lf 13221601413) (lf 116557896908816) (lf 13221601413) (lf 13221601413)) (lf 97318121824421) (lf 7315497029) (lf 130307430383788)) (node (node (lf 11745222791) (lf 126459138850916) (lf 11745222791) (lf 11745222791)) (lf 4362477615) (lf 51132995510293) (lf 8389615675)) (node (lf 10268893319) (lf 12685107355) (lf 123709890978005) (lf 3350935)) (node (lf 1319065) (lf 9445602264933595480224) (lf 15504023779) (lf 3211583))) (node (node (node (lf 11208302727) (lf 138548666662936) (lf 11208302727) (lf 11208302727)) (lf 163831125229612) (lf 6376005711) (lf 139654017630382)) (node (lf 7674638256168252833928) (lf 106114751766673) (lf 52232641372183) (lf 68727664902204)) (node (lf 119309428007063) (lf 11658900736126696718380) (lf 1826911) (lf 3326229)) (node (lf 123705863905425) (lf 15369543813) (lf 9003056068993060733092) (lf 3293511))) (node (node (node (lf 92918464454791) (lf 138550545711156) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 16040845519) (lf 811091)) (node (lf 46730922074131) (lf 33538661720085) (lf 15101272279) (lf 69827243663455)) (node (lf 14698111123) (lf 16980091053) (lf 15101321431) (lf 3227941)) (node (lf 99517145063557) (lf 127008023109831) (lf 9076843046387410583718) (lf 3195229)))) (node (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 745549) (lf 8389501029)) (node (node (lf 13758505101) (lf 126458065109076) (lf 13758505101) (lf 13758505101)) (lf 16040468655) (lf 6107603027) (lf 16980549861)) (node (lf 12147925125) (lf 105565532782744) (lf 53332555817045) (lf 141304291885248)) (node (lf 999887088542466190) (lf 35738221944865) (lf 53332622835744) (lf 3162419))) (node (node (node (lf 7231862348606289805445) (lf 126453501706256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168319113) (lf 14027432133) (lf 7449927759)) (node (node (lf 1187857) (lf 139653412798566) (lf 1187857) (lf 1187857)) (lf 3288703017) (lf 50583239688212) (lf 17114833147)) (node (lf 14429642887) (lf 1548349) (lf 14832853205) (lf 3293449)) (node (lf 12953329817) (lf 55531042086981) (lf 55531981545509) (lf 3326271))) (node (node (node (lf 11208417415) (lf 105564391079976) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 5302181903) (lf 7449976881)) (node (lf 3422724115) (lf 3959857203) (lf 51682885550102) (lf 139105067180221)) (node (lf 7969714099905612644488) (lf 12685107381) (lf 69825498701911) (lf 3293463)) (node (lf 55528357437477) (lf 1630279) (lf 61029942616135) (lf 3244363))) (node (node (node (lf 11342520455) (lf 1753174) (lf 11342520455) (lf 11342520455)) (lf 15906349229) (lf 1712209) (lf 2023669)) (node (lf 46732801155093) (lf 32988905898004) (lf 123709622493337) (lf 69827176546398)) (node (lf 12684845197) (lf 69823350956079) (lf 140202699612375) (lf 3162407)) (node (lf 125906229502117) (lf 14564253893) (lf 7047274597) (lf 3342685)))) (node (node (node (node (lf 4630683653) (lf 3277179) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 1794253) (lf 8389500973)) (node (node (lf 918828891648401540) (lf 125358687682646) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226767) (lf 12470404365078758055954) (lf 16443547829)) (node (lf 7822230218758660702340) (lf 4094124059) (lf 68725987057749) (lf 3187075)) (node (lf 1318945) (lf 35738154827808) (lf 8302034753247350751392) (lf 3326259))) (node (node (node (lf 2617319431) (lf 98966247473176) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123428) (lf 15906480325) (lf 69826438291535)) (node (lf 2951623176328392572936) (lf 3288670225) (lf 9003002018649834406084) (lf 17114816699)) (node (lf 13745439023113) (lf 35738221977645) (lf 15101305045) (lf 3293453)) (node (lf 15101075617) (lf 1459221260487196741) (lf 486445941139456036) (lf 3227973))) (node (node (node (lf 13745036271623) (lf 126455112319016) (lf 13745036271623) (lf 13745036271623)) (lf 4094009381) (lf 4058707078566841466894) (lf 60480388137008)) (node (lf 5570224147) (lf 12550840499) (lf 8191327264458147414166) (lf 139104127525053)) (node (lf 7969822190145161560200) (lf 12953559221) (lf 12913153249393756520526) (lf 3277083)) (node (lf 29140078338053) (lf 1468220762757849094) (lf 61029808136231) (lf 3178833))) (node (node (node (lf 10268778629) (lf 2064508) (lf 10268778629) (lf 10268778629)) (lf 3288719399) (lf 6510223437) (lf 2007219)) (node (lf 10268876947) (lf 9002857885867424759972) (lf 1794139) (lf 572024230268092478)) (node (lf 990879889287708812) (lf 1432213954964701230) (lf 14967038159) (lf 3309863)) (node (lf 1026915284316102788) (lf 14564253833) (lf 7047274537) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ee1ec855509a1 0x51245ec5fd10f9 0x19fc18348bf81ee 0x7d41b482fd85fa) (w 0x7bc17e48c1822e 0x1aac37d48c3822e 0x231e24a84d2918b 0x2326366866b0961)) (q (w 0xe0e1c1838704a9 0x11d2465c66b0df5 0xa5c2b9819d00b2 0x183c20648cd8526) (w 0x1106220809e919f 0x1b9e37586790dcd 0xc02375c0f705e5 0x234e1af88d18616))) (q (q (w 0x2356352857d09b9 0x17362e6867b0ba5 0x17aa2e9c2a30169 0x1be246bc6870d22) (w 0x1a2c38048d98c6a 0x15a421148db8d0a 0x134a46fc57311bb 0x19f426048e18ce6)) (q (w 0x1a2c26144c18992 0x238e34c86e10993 0x239634c86b70dc1 0x1382473c4950965) (w 0x1b42474c1310d4a 0x4bc00748eb8d56 0x1392477c12b11db 0xf8c26fc4df0d0a)))) (q (q (q (w 0xf3426248f18ad6 0x19e408ec11d11e7 0x20543be48f58d16 0x22ac0df888c8efb) (w 0xc34185885691ef 0xe041c2825491f3 0x23f60db815c91f7 0x23f247fc5ab0bc1)) (q (w 0x1c3c3724901861e 0x45426149038d6e 0x241e24a84d0920b 0x1b92484c81d0fa9) (w 0x1a6c481490b8d6e 0x1c442d0490d86c2 0x1b92488c575121f 0x244e38686b706d6))) (q (q (w 0x221a48ac5fd0cc9 0x5740dc885b1202 0x215c30888889203 0x246630885c8922f) (w 0x21cc48dc30f10a9 0x17ba48fc841123b 0xfa4271492187d2 0x249635586f69247)) (q (w 0x1344493c66b0ded 0x20f418488429253 0xf1425f492b91f2 0x24be27d8886925b) (w 0x1b8a498c6ab0df1 0xfac27249338d6e 0x2412272c6a50b02 0xfac26f49058d42))))) (q (q (q (q (w 0x24de27c8874926b 0x65249cc70d1215 0x1a1c180493b835e 0x24fe0868154927b) (w 0x13024a0c2cb04a9 0x6bc0cb4943878a 0x145430a86e8928b 0xb5c37b837e928f)) (q (w 0x116c05149498cda 0x45443a40a38516 0x1cac3ab494b90ca 0x219c18788528e57) (w 0x45444d475791f2 0x18d448a48f990e2 0x253e35486fa929b 0x106c3c587ff0fb5))) (q (q (w 0xb841804951849e 0x24a24aac10912a7 0x3a22bc45708ba 0xd84372445d87d6) (w 0x6dc1c483b09253 0x93c397878c92af 0x256624a84b48f1b 0x1b924adc6710b81)) (q (w 0x9524aec36d0d36 0x1604474495f8d76 0x25860d7815691d3 0x130a3a9c8190ea5) (w 0x21524b1c54b0d32 0x259e4328965861a 0x25a620784370821 0x9523acc72f0eb1)))) (q (q (q (w 0x19f4372496b84d2 0x25be1f584e292db 0xf142a481070981 0x25ce301884a92e3) (w 0x21424bac169001d 0x5a407449778d6e 0xc1434984c692f3 0x1a840f883cb12f7)) (q (w 0x21a40e8886692fb 0x224c0e8888292ff 0x7140e188869303 0x261630a86e69307) (w 0x1bea4c3c56f09bd 0x1ae428949898d62 0x263633984b49317 0x1bf23c5c78b049d))) (q (q (w 0x85c122498f8c6a 0x15144ae49918c1e 0x12ac0b785129327 0x16ac31a85e082df) (w 0x70c1b383b2932b 0x26662a48942932f 0x57a4cdc19f073d 0x14442c2499d8216)) (q (w 0x14460ce819508d2 0x1a524cfc3cb0b9d 0x19cc17946c18d82 0x268e35b87009343) (w 0x1e1c4d2c8190e45 0x9cc31849a7800e 0x91a4d4c5c90b9e 0x26ae318826d04e6)))))) (q (q (q (q (q (w 0xd661ac836b04a9 0x106c00389a50fad 0x26b640c87d6934b 0x13424d7c6690b7d) (w 0x14e428949b18aae 0x18a42e449b382da 0x26de31485ca936b 0x26e617186bb0d29)) (q (w 0xd6e1ad836f04a9 0x1cb24ddc1db0b81 0x19bc2de472d8e5e 0x4144a9472f8962) (w 0x253e1b9894e92a7 0x18144dec1db044d 0x12cc06a8162937f 0x270635586cc81ab))) (q (q (w 0x12c24e1c6b90d29 0x185c43d49c58ce6 0x272635f8254938f 0x23ea4e5c61f0d9d) (w 0x6cc1d983b106c6 0x273e2428596939b 0x1a4e8c1b30759 0x12ca391c7250e46)) (q (w 0xeba392c2f50ce6 0x662148c2990522 0x19c0a449d382d6 0x275e1a086d093ab) (w 0x1b324ecc1210289 0x3ac25b49db885e 0x277e10a825493bb 0x93a4f0c16b0305)))) (q (q (q (w 0x19b417949a7934e 0x275c1a080f713c7 0x275c1a089e293cb 0x279e171869493af) (w 0x1b323c3c787049d 0x16f24f4c4b30cd6 0x1f5c20d49eb8cd2 0x27b61a882548faf)) (q (w 0x27be1b4835704a9 0x27c6258866b0da1 0x144a4f9c68d0609 0x1af42bd89f582da) (w 0x27e615e89be93ef 0xbd24fdc26f0601 0x39c17249fd81ee 0xb96049818681cf))) (q (q (w 0x172a4ffc2d50609 0x19b437d4a018c56 0x281628e84b09407 0x1c7638f871d000d) (w 0x1c2a38fc557120d 0xed425849078af6 0x282635b8702940f 0x1b32505c3d30b9d)) (q (w 0x3cc0a54a0d8c2e 0x28460b48180941f 0x1b42509c0950195 0x206c3ad4a158cda) (w 0x60404989748eb7 0x12ee25e84bb030e 0x12f642c855710c5 0x130a50bc38b0e15))))) (q (q (q (q (w 0x5b40c04a198a96 0x187c1a286ce9437 0x106c48487f8943b 0xdc22b1c5631213) (w 0x1afc50b432f865e 0xa6e14d80b486e3 0x27b250bc08902bd 0x18f437b49ed86ba)) (q (w 0x28862b7859e943f 0x197a511c3b50981 0x19c42df4a258c2a 0x1782514c2f5144f) (w 0x28b626a8a2b8cde 0xbfa517c6910ba1 0x9b4371868d04d2 0x28ce059819a9463))) (q (q (w 0x1bda51ac0ab0199 0x2540c34a378c6a 0x129c2b284dc9473 0xecc13482fc9477) (w 0xd4c1b18254947b 0x29062d585e2947f 0xbfa3dec81d0f79 0x94612882df03fe)) (q (w 0x194a521c1d305f9 0x19044a84a4588d6 0x12342d346418c7e 0x1742524c541148f) (w 0x15bc2d242fb85f6 0x29362a185a69497 0x293e2b285330b41 0x170a528c6170d9d)))) (q (q (q (w 0x9c0ac4a538c2e 0x43417e4a5582ba 0xecc16788fa94af 0x5ac19a4a59875a) (w 0x29761da85c094b7 0x9e013802905f9 0x86a52fc16b0301 0x225a14cc29900ae)) (q (w 0x1c4c4c94a618c6a 0x25ae149896a94c7 0x25aa532c0510bdd 0xecc180830705be) (w 0x299e08a84c4860f 0xbfa534c6351249 0x17ba535c67b0d22 0x1a441814a6d8d46))) (q (q (w 0x10ec2d34a6f8cf6 0x1cb6396800694e3 0x20ea539c56d09bd 0x2ac0ce4a75857e) (w 0x29e605280cc94ef 0xc0a53dc3ed0821 0x18d432f49fb93f6 0x290e19b8a4294fb)) (q (w 0x179253fc02d030d 0x1aa43744a818b56 0x9cc3734a838c2a 0x2a1e0568474950b) (w 0x2a260278055018d 0x179a545c2bf1069 0x14f42614a8d8c6a 0x2a4614b89c8951f))))))) (q (q (q (q (q (q (w 0x2a4e1b2835504a9 0x1efa54ac2bf1059 0xf0c4d6c41b135a 0x2a6630b861d152f) (w 0x1c1254dc6890ba1 0x2a764e482550716 0xc1e1b083070759 0x1c1e38386810e11)) (q (w 0x1c26016827103fd 0x11022e9c4730ba5 0x15414d402f805e 0xa6e27788f080ab) (w 0x234a073c33301cd 0x1a6c4894333821a 0x139609b84e48883 0x26da469c0771321))) (q (q (w 0x1a744cf48f18d2e 0x264634b8a009227 0x299a4cfc69d1415 0xdac51849b78d42) (w 0x28060dd8a5886d7 0x233222bc55d08ad 0x1ca400348cd852a 0x1c8639080068e53)) (q (w 0x93a003c727000d 0x1e1412747278f06 0x93e3c4824e8f07 0xb723c2c79905b9) (w 0x1e7416e47898f36 0x1e5e3cb82dc8f33 0x106a16ec79f05b9 0x1f5420d479b8fa6)))) (q (q (q (w 0x1e7e3ec841a8f3b 0x106a3e9c7db0835 0x1fa424f441b8fba 0x1f663f5849e8fab) (w 0x16b224fc7e7093d 0x20242d647db900a 0x1f9e40385ac8fbb 0x1ad22d6c8030b59)) (q (w 0x208c35a47e9903e 0x1ad641086b48fd7 0x1d0a3d6c81b0f59 0x206c3bb47439036) (w 0x1f1e40d87c68eef 0x1e5a393c81b0e4d 0x206c3cd47979036 0x127e40d849e8f37))) (q (q (w 0x1cf22d6c81b0b59 0x20743b6473d903a 0x1e8e40e87a28edb 0x20323f7c81d0fdd) (w 0x20743904803903a 0x1e0e40e87828e43 0x1cd23cec81d0f39 0x20643a447359032)) (q (w 0x1dbe40c876e8e93 0x1efa3bdc8190ef5 0x20643e547bf9032 0x1e1640c87848f97) (w 0x1f6a3eac8190fa9 0x20543b847db9032 0x1f0640a87c08ee3 0x1f323c9c8150f25))))) (q (q (q (q (w 0x205400347cd902a 0x93e40a824e800f 0x1cda3cfc8150f3d 0x1ffc39f47378ffe) (w 0x1d363ff874c8e7f 0x1f0a3b0c7ff0ec1 0x1ffc3e747c38ffe 0x1f8e3ff87e28f9f)) (q (w 0x1ff23fac7ff0fe9 0x1ffc39447fd8ffe 0x1f4e3ff87d28e53 0x1dd23dbc7b90f6d) (w 0x1ee43b147758f72 0x1e063dc87808ec7 0x1d3a39cc7b90e71 0x1ee43d5474f8f72))) (q (q (w 0x1d063dc87408f57 0xb723b4c7b90ed1 0x1a6c1b542dd8f72 0x12ee0d884ba86d7) (w 0x28a23dcc67105e9 0x18542e847ff83b6 0x76c2e148058daa 0x76c4ad82f0900f)) (q (w 0x12941e6800e9013 0x1a6429e84c30982 0xb6416b89a6901b 0xbdc17981d9102b) (w 0x206e2b884229033 0x207631782770dc9 0x130c260843f0d16 0x207e29e88e30d32)))) (q (q (q (w 0x234c12182690401 0x21b2100c2170c1e 0xb041ce48218c6a 0x238e30188b29047) (w 0x22524adc60310f5 0x20743704a0b8c06 0x28a6252800e903b 0x2a42518c0670459)) (q (w 0xeb4382870704d6 0x1a942c083890762 0x299e15f8a3094b3 0x131a548c1db05e1) (w 0x19b45484a9f876a 0xa7c0634aa194a2 0xc417f4aa38526 0xf02128c25105be))) (q (q (w 0x1c240c34aa58f76 0x1b32554c2fd154f 0x2692555c5bf0cd2 0x1662556c499092e) (w 0x9cc3174aaf88fe 0x1b9417f84431563 0x2ace34086870dc6 0x257a55ac98d05e5)) (q (w 0x257e37386e504da 0x269a55bc9e30da1 0x1c1255cc2070412 0x18cc32f4abb8d6e) (w 0x2af64998a090c2a 0x2afe39387a10699 0x94616f82510601 0x2b0616782c904a9)))))) (q (q (q (q (q (w 0x1c24116805d019d 0x31a561c21d03a6 0x154c4c44ac580e2 0x11e423f841a9313) (w 0x2b2630c841a958f 0x1bda565c105001d 0x2b3e5638acd8d62 0xc14317868d0dd1)) (q (w 0x61c3848095012e 0x1972569c69b15a3 0x1a2c2714ad58c32 0x6540b98ac495af) (w 0x2b32562c0a5026e 0x1d540944acd8aa6 0x251c3334ad9800e 0xb7c52d49478b32))) (q (q (w 0x2b0456ec6bb15b7 0x1a9455e4adf875e 0x199437a8596957b 0x2b8e15e839e95c3) (w 0x11fc572caad0965 0x142a573c58f08f2 0x2b1c24b86b101aa 0x356127878d0ebe)) (q (w 0x194030814315cd 0x15e425389b295cf 0x4d407449b38d72 0x5a417080e98952) (w 0xe40074ae9820a 0xc1433a8117155a 0xfa42f986910b52 0x18cc31a887d0d4e)))) (q (q (q (w 0x35435983230dee 0x75c0ee8203050e 0x2b9c561822d0456 0x163c2c6847908fe) (w 0x20ac43d819f08ee 0x2a22561cae90346 0xfcc0ca85f302e6 0x45c00780a5026e)) (q (w 0x14543748ad30d12 0x1bd443e85910d4e 0x199430a86330c6a 0x20ac5748ac30cce) (w 0xdcc34d821d074e 0x20aa561c1a3033e 0x9441d58aeb9582 0x8740cf81a31586))) (q (q (w 0x2b62561c3730d36 0x3d4576c0ef008a 0x2bbe0a581490456 0x24c578c0a5001d) (w 0x174579c0cf019a 0x2b8423b8ae915de 0xe9c1288aea95eb 0x2bd44154251843a)) (q (w 0x20aa57acae1090a 0x94457a8af7838e 0x2b0c34d8ae1090a 0x205c321425190ea) (w 0x1c3c1288880902f 0x1f4c407862684a3 0x1840a18ae49587 0x156420d4ae580ca))))) (q (q (q (q (w 0x2b1c2cc85970a3a 0x3d40eb83c295eb 0x12c431e87bf01aa 0x1f5c11686b30966) (w 0x2b9c37d88cb0dfa 0x163c2c6847908fe 0x271419540d59312 0x1437d81650b16)) (q (w 0x1e34108834f0d66 0x106c3b187810f56 0x9844c486190b76 0x162c572822d0456) (w 0x106c3c686b30df6 0x18f443d86190c36 0x199c33286350c76 0x1b0c173898901aa))) (q (q (w 0x75c13340d5871e 0x18f432a878d0692 0xf0c37d86fd0d66 0x2ab425984b50b12) (w 0x11fc3eb87bf011e 0x1eac4c4848508f2 0x23e39680ef0e82 0x1bbc133c5b30ce9)) (q (w 0x21ec2cb86670cca 0x37404780df096a 0x18439680ef028a 0x262457a8aef00ca) (w 0x3541c786c305ce 0x35643a8251011f 0xcaa128c0eb0969 0x354440434982ca)))) (q (q (q (w 0x67c4ec40d58e1e 0x35606a8876869f 0x2baa3a0c5170961 0x67c0d183af15ba) (w 0x145c2a98594938b 0x2b76108822693b3 0x19d431a8ae58b6e 0x1854354865f143e)) (q (w 0x16241e186e70dca 0x12cc25a80dd0a2a 0x2ab439180ef028a 0x2bbc3df806500c2) (w 0x11e457a87d70f02 0x2b84573c9d908fe 0x23c34d8373138a 0x23e304887501aa))) (q (q (w 0x2aea56fcadf1075 0x71c56f4ae18d4a 0x16542a78ae11076 0x261257acac70a2e) (w 0x2be62cc86670a2a 0xdee1bd824d06f9 0xdf634d8abd15bd 0x271455ec3891101)) (q (w 0x1adc0e3883a938b 0x12cc28a837d0dca 0x184556872d01de 0x1a6c57a8aef00ca) (w 0x2be423c847f090a 0x23c43b8abd138a 0x23e30480d510ea 0x178206ac1a510e5)))))))) (q (q (q (q (q (q (q (w 0x1f24143821107be 0x1ca439082270efe 0x12c407785bb0b66 0x185437485150966) (w 0x1604385437d8cbe 0x184556837d0c66 0x11fc23c8aef00ca 0x1a9434d86b7128e)) (q (w 0xdf606a887b06e6 0x3541be839d10e5 0x182443a808f10ee 0x22045738af886fb) (w 0x161c1be871901aa 0x23c43a869b0c12 0x35602e822c811f 0x32a1bec6bb0dc9))) (q (q (w 0x2940ce49c5815a 0x2b9e28e8aae95bf 0x1c3c2c0838915c1 0x2bd627584c295df) (w 0x128434d854b0236 0x2bee13481fe95f3 0x16f42df81dd0781 0x1e6c3f6852a95fb)) (q (w 0x23a580c50115ff 0x6c4416408f95f2 0x2c0e2a586e895f3 0x21da582c3890e0d) (w 0x46c261408f811e 0x2c2622186e4960f 0x24b2585c3e311a9 0x16ec3334b0d8a8e)))) (q (q (q (w 0x23e1b6808e961f 0x1974541ca830ded 0x24c03d80ce9623 0x2c563878aba9627) (w 0x2c5e245848f0845 0x12ca53cc07114f1 0x185432e4b198a2a 0x2c761c483ae9637)) (q (w 0x2c7e3db86b306f1 0x2ba408b8ac5001d 0x2c8624580ce958b 0x2c8e049807b0846) (w 0x2c8c007813715bd 0x14542a685910a9e 0x26cc4158ac515a6 0x15345694ac595d2))) (q (q (w 0x16a569c1171646 0x4dc05283eb1512 0x2b4c04a800f00e2 0xe141c0882b04aa) (w 0x31a56fcae91366 0x21ca592c0a5012a 0x3a562cac515be 0x11dc4158ad314f2)) (q (w 0x87457489b3158a 0x29e615e82bf054e 0x2be2562c2bf15ed 0x29e456282bd057e) (w 0x2b1622c865c94f3 0x23a569c1b315f1 0x23e1b6887714f2 0x29e625084eb09c1))))) (q (q (q (q (w 0x24d256fc6350cb9 0x185c2de4935826e 0x2c9e28f859895f3 0xd1a594c6ab14a1) (w 0x2cb63938b2b8f42 0x2cbe36a86cd0642 0x21fc43d86170a3e 0x1e345634b3185ce)) (q (w 0x1b342cc86ad0642 0x147c5554b338daa 0xadc5984b358c2e 0x21d404782bd055a) (w 0xc843cd8b2a9663 0x1b3423c847f0d5a 0x185c0eb86670daa 0x21ec59bc51f166a))) (q (q (w 0x2cee12787b29673 0x2ce61738b3910fd 0x106c33284590b2d 0x23c59c4b3d958e) (w 0x2ce61c786091662 0x19a435689ad15f9 0xc6c4628642935b 0x89c0eb8347049a)) (q (w 0x1a9c1f485f30406 0x2bf42d485ab112e 0x1e743d587bb1026 0x14642c48ac70f36) (w 0x18cc4d68a510d9a 0x199c32f847908fe 0x2ce444c88950c2e 0x2cc404782e7071e)))) (q (q (q (w 0x2cdc4444b398c12 0xa345994b3f834a 0x2cdc0eb865f073a 0x2d0628f8b350c2e) (w 0xb9c43f8b3f10f6 0x2ccc28c8b3c967f 0xd0c23f828d0f1a 0xe74333865f0676)) (q (w 0x220c30b81a5073e 0x2ce459f8899112a 0x2cc6304808f1662 0xf024b7c13712dd) (w 0x2cce11685c300ca 0x190c3c6831b1189 0xa341ce83468c87 0x2ccc0eb8643049a))) (q (q (w 0x1eec4098afd0b56 0x2cf43cd879d0f56 0x1b3428c858f0b12 0x11e423f89ad14a2) (w 0x190e30b86670cbe 0x108c409c57f09bd 0xf34007813707d6 0x130c26285370a92)) (q (w 0x46c57484a109d6 0x1abc36849ad8d42 0x2cce352870a95fb 0x3324d6c9ad1661) (w 0x3c2008405014e 0xb8426184c704aa 0x254182869305be 0x71c0c387090126)))))) (q (q (q (q (q (w 0x2244350811b06be 0x221459785150a3e 0xaf415682b71062 0x87417382a7057e) (w 0x2cda053c89f0c2e 0x29c3218b41034a 0xb9c4d6889f1146 0x472047c08f0c12)) (q (w 0x81c2f140a78d42 0xa1437c411d8c72 0xa1437e44018502 0x1c3c49946438502) (w 0x2cc618b82fc935b 0x170a59bc1b31639 0x1e6c3ef4b39803e 0x1a9c1f484dc967b))) (q (q (w 0xf0439687c4967f 0x1d1c07e4b41803e 0x74c4ff40fd8e3a 0xc7433a49ff8cea) (w 0x2d162d586749687 0x1cba5a3c25b0da9 0x2bf25a4c623076e 0x27ac3664b4b8676)) (q (w 0x17925a6c623084e 0x9fc5204b4f808e 0x3d40a54b51850a 0x16ac2df4b5380ca) (w 0x12dc1db8aac96ab 0x11642f04b578966 0x2d3a5adc45316b3 0x109c1e04b4f808a)))) (q (q (q (w 0x2d7e2c088b896bb 0x2ce25b0c5ab0b79 0x10c42e14b3983ba 0x3bc2954b63885a) (w 0x1f5c3cf87230fe6 0x2d9e1bc86f896cb 0x1b925b4c36d1661 0x1bea5b5c3050d1a)) (q (w 0xbf25b6c3750d66 0x10c42de4b6f86be 0x2dae34d8b6a96e3 0x17a25b9c6a11131) (w 0x16ac5a74b7587d2 0x2de630a86e096ef 0x15642cb84510ded 0x2df61ba839a96f7))) (q (q (w 0x1b145bfc5b50ce9 0x27ae4f586ce9703 0x2d1a5c1c5811101 0x1c6c3824b4784ba) (w 0x774032822c970b 0x12842758922970f 0x2dce34d8b729713 0x1cba553caa71661)) (q (w 0x1bea397c4270856 0x1acc37c4b8b8ab2 0x109c21588c8971b 0x2e461a189a6971f) (w 0x1b425c9c51f0b29 0xcec5be4b958d5a 0xaa4159878a96fb 0x2e661bb839c972f))))) (q (q (q (q (w 0xdfa5cdc5830845 0x1a2438547b38f66 0x2e7e24b84b0973b 0x2cfe27584a1167d) (w 0x16525d0c3e90821 0x75c2e14ba3889e 0x15642a987d2974b 0x15642a987d6974f)) (q (w 0x1d0624b87409753 0x16525d5c6170ccd 0x186c32e4bad8a2a 0x14742408598975f) (w 0x2ec628f887e8903 0x16f25d9c3e30845 0x1ab43664bb5884e 0x2ee61a1839e976f))) (q (q (w 0x13725ddc3e909bd 0x103a5dec3e30afe 0x86a1eac96907aa 0x86e2f785e9053a) (w 0x2efe208802b0811 0x268c5e0c2a10ca1 0x123c2054ae195c2 0x3a5e1c07b0792)) (q (w 0x25c0c34bc58952 0x2f2605280c6978f 0x194a5e5c2e10609 0x46c1824bcd88ca) (w 0x2f465a8839c979f 0xf7a5adcb5b0b2d 0x1f0c4074bd38092 0xedc4644bd58786)))) (q (q (q (w 0x2e8c2cc4bd78c46 0x114422685e09747 0x15dc26e4b5b96b6 0xef407a84b697b3) (w 0x2f761a086ce97b7 0xc025efc3cb03fd 0x1d540934be186c2 0x12242d24be3800e)) (q (w 0x2d25f3c57317cb 0x2fa60cc8197053e 0x3a0bdc17b0191 0x5740808beb80ea) (w 0x4440af4bed82b2 0xd7451e4bef80fe 0xc1a51ec7110706 0x2fc638983078d36))) (q (q (w 0x13025f9c54f09a1 0x185c4f54bf58a7a 0x13e0278a6497ef 0x2822532c60310b9) (w 0x4844634bf98e1e 0x2ff6242866697f7 0x3a5ffc4850b31 0x4bc0ae4c0185c2)) (q (w 0x3016095800e9807 0xb4a603c54f1269 0x1340af4c09852e 0xf345ef4c0b82b2) (w 0x303653785ce97bf 0xf0a607c4770819 0x29f2608c71d0f76 0x305630a8c138bfa))))))) (q (q (q (q (q (q (w 0x67260bc4a3098d 0x1a8418040b5816a 0x306e28f88ea9833 0x307607f810b001d) (w 0x55260fc5af0b95 0x1302610c10b00f2 0x152c4814bdf97be 0xa9c32f4c2386ce)) (q (w 0x12ca613c633184b 0x18ec37b4c2981ee 0x117e22b845e9857 0x28fa616c4a1097d) (w 0xe241d68707052e 0xeaa617c9cd0366 0x2aaa618c1bb1582 0xf2c25f4c3383a6))) (q (q (w 0x13d45ef4c3589ea 0x16ac2fb85be97bf 0x2b2e08b8aca986f 0x30e61a18b47073d) (w 0x30ee28085070965 0xecc1d6833112d5 0x25ae1a08aa08663 0x51261ec6ab0ce9)) (q (w 0xa8c0ce4c3f834a 0x13dc4824c418e0e 0x28be5178304920b 0x310e08c83cd0981) (w 0x17a2622c3670dc9 0x311e351864507ca 0x312618681f105f9 0x2dd2625c4770b3d)))) (q (q (q (w 0xf2c2624c4d8d4e 0xd9c37344c58d3a 0x248e3538922989f 0x314638786971889) (w 0xbf2198c33105f9 0x131a629c1f10612 0x160c3834c558b8e 0x2c0e34c8b0298af)) (q (w 0x1a5c35b83650dc5 0x1dbc0f34c598c56 0x317635b899298b7 0x173262fc5af1225) (w 0x1a645474c618796 0x319630885ce98c7 0x42c0c3802502ad 0x31a60d2859498cf))) (q (q (w 0x1382635c2bb0739 0x18ba636c4dd00b2 0x4dc2734c6f887e 0x31ce0da85a098e3) (w 0x31d623b854f0b39 0x31de0dc812f0339 0x2f063808bc10e09 0x13ac586c6991619)) (q (w 0x68c4e74c798942 0x1a640878a1898f7 0x55c1d4815a9433 0x31fe47d83aa98fb) (w 0x16824b6c68b12d9 0x85c5364c8189f6 0x1b9a536c3ed0b5e 0x7442d04a7194e2))))) (q (q (q (q (w 0x13bc49a4c838e26 0x12342cf4c858ade 0x322631a8930990f 0x602645c35f18a5) (w 0x52a646c1cb06be 0xf2c2604c8f80ce 0x169a649c1151923 0x12942614c958372)) (q (w 0x326613c8630992f 0x173a64dc4a50989 0x15cc2cf4c9d8b5e 0x262e2b2898a993f) (w 0x308a494c7131251 0x1a2c3704c238d32 0x1a6421b843b097e 0x1a9c1f485f09943))) (q (q (w 0x272e1a189ca9947 0x248a652c2bd0cc9 0x25c0674ca78952 0x32ae0e985cc9953) (w 0x32b60e1810d0301 0x12c2649c4f91925 0xfb42f44caf8a3e 0x30b61e58c2c9963)) (q (w 0x208a659c4a709c1 0x15e42704cb5834e 0x40c64d4cb7894e 0x32e603a815c9937) (w 0x32ee37486150ccd 0x12fa65ec1a7073d 0x239265fc53d0d32 0x552660c53d0e1a)))) (q (q (q (w 0x572661c159080a 0x331e27d8cc58112 0x842664c3270731 0x9c40fe4ccb8ef6) (w 0x333e0b88334999b 0x2b6a668c3410735 0xfcc5e24adb8716 0x138635384df09c2)) (q (w 0xbfa5e2c2970ca5 0x2502669c1f105be 0x125426a4941858a 0x10c4280841a99ab) (w 0x2e263538b8899af 0x82a66cc03503f9 0x336e2f085e50512 0x165a543c48b150d))) (q (q (w 0x6fc52c4cdd8282 0x3e43964a598e22 0x147c4f84cdf81e2 0x76c1a0862699c3) (w 0x14c4253898a99c7 0x122424684229317 0x1a2c17d86e899cb 0x95217dc68f0cfa)) (q (w 0x1b8413b8ce7865a 0x9411e4ce98dca 0x20541794025805a 0x30b634e8c2c902b) (w 0x2f6635284a717b1 0x1b424b0c12f12c1 0x845f14ceb868a 0x12bc17982f705b2)))))) (q (q (q (q (q (w 0xa8c239865099db 0x194622683e08547 0x29a677c7d30d69 0x153c26940a789f2) (w 0x249c2694cf18e16 0xc1e0868306924f 0x1b8a679c6930605 0x264267ac5410c5e)) (q (w 0x6dc1d64cf783ee 0x128427584c499f3 0x33f639c806899f7 0x145430a83370dd1) (w 0x33fe2cc8667073e 0x34061608485034e 0x1f625bac5af16e9 0xa5c46b4d038f3e))) (q (q (w 0x18cc2a7870691af 0x1c2c34584e69a0b 0x1aac2ab86f69a0f 0x342e28f88e69a13) (w 0x31fa686c6a30e09 0xd446694d0f836e 0x1972669c3090d3e 0xf2c2634d118c66)) (q (w 0xfb42f74d138d3a 0x281a68bc2171a2b 0xcdc4c24a078a2a 0x346613c862e930b) (w 0x13ec50b4d1b888e 0x34760448154942f 0x1f043d34d1f8242 0x1b92690c34b0786)))) (q (q (q (w 0x1a2c2634d238a96 0x288e0758a229a4b 0x348a693c30f19f1 0xb1c51a4d238d6e) (w 0x34ae04481569a53 0x169a696c4f91431 0x10a42954d2f88c6 0x31a62ab8c689a63)) (q (w 0x2dec226866b1361 0x34d60d2839e9a67 0x2a0269bc3d7081d 0x4b46534a818bf2) (w 0x34e62798922994f 0x2bd6250869915e9 0x15045384d3b8a96 0x1a642748a8e94e3))) (q (q (w 0x111c64c4a8f8942 0x31663878c589933 0x326a616c4eb1859 0x13cc6534c9b89f2) (w 0x34f62fc8a40994f 0x30d25bbc5f916ed 0x10e46504c358d3a 0x24a634d89289943)) (q (w 0x2032656c35f1959 0x17dc4ca480d89ea 0x2f5e2918bd6932b 0x2aca100c0090401) (w 0x1a945704ab38cee 0x2be63018af895c3 0x2ee2671c25f19c5 0x6c45794bb98572))))) (q (q (q (q (w 0x2e163518b8495e7 0x17b62f686830be1 0x2d22100c0770401 0x10a439745f18a46) (w 0x2d362148b4c8e5f 0xf525c7c523171d 0x22ba1eac40f0066 0x106a69fc6010c0e)) (q (w 0x26ea6a0c5170a3a 0x1a2c62a49bb8b56 0x152c37286e716d6 0x131a62ac11b06da) (w 0x1b9c345827318de 0x46c1b6895d16d6 0x26ea6a1c6990a96 0x346c0c349bb8bf2))) (q (q (w 0x89a6a2c6e71a37 0x78c17a4d4796a2 0x352e38689a29a93 0x353635c853912b9) (w 0x169a6a7c43f0dcd 0x1c3c6864d518922 0x1c3c6274d0d8d6e 0x5240698b409aa7)) (q (w 0x48c2694d558296 0x26961ec89a49aaf 0x356646384d10246 0x356e3ce87f90ac1) (w 0x12c26aec6190b79 0x30446afc41b0a36 0x276c2584d618e5a 0x7c5c84d638a46)))) (q (q (q (w 0x2e4625984b10da2 0x359638e874701f5 0x7a26b3c30d1a39 0x4040ac4d6984b2) (w 0x7bc5b74d6b825a 0x13dc0e8815e96df 0x35be32385ec9adb 0x5526b8c6470e15)) (q (w 0x26bc5284d73825e 0x34bc2d049af8c2e 0x140c283859094a3 0x9fc14486649a5f) (w 0x30ae3358c2a9aeb 0x2b0a6bbc0f70ffd 0x35e632e866504ba 0x28ca6bdc3430da1))) (q (q (w 0x9d46734a33871a 0x25140bf8181053e 0x4d427042758332 0x2542005c00b0ade) (w 0x17042df842f0c36 0x1a9c1f48a3a853f 0x1ac42ad86f6928b 0x339e3e883e09477)) (q (w 0x254258ccb190b3d 0x1baa6bec55b0aba 0x1a3c26346eb85ae 0x10a42ca4d7f8cf6) (w 0x41c0074d818b2e 0x34c43cf87f29b07 0x227c62f88a09b0b 0x2dd63058b7498bf))))))))) (q (q (q (q (q (q (q (q (w 0x1cc26c3c1db10f5 0x362e0358d898e3a 0x36360f387290ee5 0x363e3c3877b0415) (w 0x33ba6c8c55d0df9 0x33be33a8b570a0a 0x1fa46c9c5570df9 0x143421147e98cea)) (q (w 0x365e33885e29b2b 0x61a6ccc6151849 0x353a0c4c1850312 0x76c17a443d887a) (w 0x9e413b81869a9f 0x1e6c3f685249b37 0xbcc00e8d8c9b3b 0x9b41d74d8d85e2))) (q (q (w 0xc2c5f74d9f84ee 0x1bdc227865c9b43 0xbbc2e14da38c76 0x1ece12787b29b4b) (w 0x1f5a6d3c0d31ac9 0x13026d4c5550aa2 0xf340898dab89f2 0x36be0ed87249b5b)) (q (w 0x23126d8c51f0965 0x1a4c4db4db38aae 0x1f5c3e583e0936f 0x574071815e9b6b) (w 0x2ffe0d18bfe9b6f 0x12da6dcc0f7028d 0x121a6ddc5cd076a 0x187c4a84b3d967a)))) (q (q (q (w 0x303e1eb8c0e9b7b 0x35b26dfc0670455 0x1cb46734d6d8226 0x172c66c85c899cf) (w 0x370624e867499b3 0x2fe26e1c10b02a9 0x3940074bf98d46 0x3fc00740338066)) (q (w 0x70460e81569b8b 0x37265f184d49b8f 0x24fa52eca5d098d 0x16fa49fc30d0112) (w 0x1e326e5c25f04ca 0x2ae26e6c339067e 0x2ea26e7c2d705b2 0xd0c4a84dd18e46))) (q (q (w 0x7641164dd38676 0x36266c480689bab 0xe726ebc25f073d 0x1dbc3c34dd9834a) (w 0x1ab428d86cc9bb7 0x19dc34382fe9bbb 0x37860788be29bbf 0x25426f1c4cd0ce9)) (q (w 0xbbc1cf4de58c72 0x37a628f89e49bcf 0x1b3a6f5c1db186d 0xef46ac4ded8d56) (w 0x37c6394877e9bdf 0x2ad26f9c5570b21 0x18644a84df581ee 0x29542704df78c36))))) (q (q (q (q (w 0x7f252ac1b90262 0xb5c1784df98062 0x156431f86f69bf7 0x15bc274859e9bfb) (w 0x146c5cf4dff8a7e 0x380e2ef82289c03 0x38160eb82b30459 0x381e09180ef028d)) (q (w 0x38260ee83bd0b81 0x2a0610483db1501 0x2882705c3751719 0x30ac2684a2189de) (w 0x1a9c5ba4e0d889a 0x106c3b481ac96eb 0x38462808d9c9c1f 0x167a709c067090d))) (q (q (w 0xa1c1154e158922 0x38661b386e89c2f 0x30b270dc4310b31 0x14043664e1d8a96) (w 0x4f44734e1f8d5a 0x14645634e21918e 0x1cb2711c5950b2e 0x1b3a712c123024a)) (q (w 0x189a713c6af067a 0x96c4a84e298856 0x38b61da89589c57 0x3342717c7350f0d) (w 0x1fcc2944cd1834a 0x38ce2ae8e318f3e 0x38c271ac4f50b3d 0x10a43334e37885a)))) (q (q (q (w 0x1b34214865c9c73 0x185c32e4e3b8c3a 0x2b1c30e865c9c7b 0xddc1ba878a9c7f) (w 0x390e5bb8cd49c83 0x106a6b1c4951ac5 0x15146274e4588aa 0x1e041054e478e26)) (q (w 0x392e29f84c09c93 0x24fa726c30d142d 0x393e46381210386 0x28dc728c6690bc5) (w 0x1e841a54e538c6a 0x1f46e14e558e4e 0x395e0e183aa9b87 0x3966143828d0bc5))) (q (q (w 0x31aa72dc4770815 0x13cc6954c6b834e 0x397e22a86649cbb 0x1c843e4865107c2) (w 0x231c2688123024a 0x4940a34e61892a 0x1241154e6380c2 0x399e1f080411ccb)) (q (w 0x106c3e48e2509aa 0x113c3324e698f3a 0x30ec7348e6b88b2 0x39b60d088229cd3) (w 0x1344737c0471b4d 0x3352738c495118e 0x1f2c07d8e6701a6 0x39ce20d87d70e9e)))))) (q (q (q (q (q (w 0x39d600981dd0459 0x12d42168e691cc1 0x2b92730c4950966 0x1ac451d86750c7a) (w 0x1c843ce878101ba 0x11c73387c90fa2 0x2b947068e5e95cb 0x36d426a4e5f89a2)) (q (w 0x39de22984d49cd3 0x1c3455d4e79918e 0x39f612f878a9cf7 0x8b439482870636) (w 0x4941ce839f0456 0x7a273fc13d027e 0x8ac11381431bae 0x335c60884b09baf))) (q (q (w 0x177c48a865f0856 0x1ca439687731bae 0x231c26a8e6b07b6 0x3bc07a84951cfe) (w 0xf6c26a4e81857a 0x199a741ce250e5a 0x3a1e5c78e858c3a 0x106c1e18501173d)) (q (w 0xf466a4b9f8f8a 0x3a2610483db0456 0x1f0c745ce411b21 0xe62746c3c3152e) (w 0x3a3e3cc8323063a 0xedc2588cd70b79 0x135422985090fae 0x3d424a8e7f118e)))) (q (q (q (w 0x1c8c747867501de 0x3d424a8e830e52 0x3a462d58e8901de 0x12c2194c3290a15) (w 0x39e25b8c3b716e2 0xc8c3eb839b027a 0x2d2c19d86750a36 0x1ca4391878b0d5e)) (q (w 0x39e607780f5092a 0x357e3e283c31abd 0x14a4749c5050ce9 0x3a0c39487f71d1e) (w 0x30ec2298e309d2b 0x3a5409188c709aa 0xef4259842d05ce 0x2a042d58495096a))) (q (q (w 0x35641ec8b589d2b 0x2d6624a8e830836 0x8844a88625186d 0x75c3204221840e) (w 0x88474bca41044e 0x16ac355867505b6 0x231c26a84531ab6 0x146c5ac81231c0e)) (q (w 0x3a5454085ab092a 0x12d41de84b3085a 0x11544924221892a 0x3a662ae84d11d2b) (w 0x1aa721c3db1c85 0x8847304e9b8342 0x88624a84b5077a 0x33423680a507e9))))) (q (q (q (q (w 0xaf41104e9d881a 0x30ec3fb85288443 0x10b426a84d11c4a 0x3a7e24a84b3096a) (w 0x169a750c4190a51 0x19442684ea3837a 0x398445d8d409d4b 0x6940a28e25057a)) (q (w 0x125425a83bd0966 0x3a42110c8550442 0x398611082e7057a 0x1cb426a80611cc9) (w 0x114c7334e919c4a 0x39fc24a88c709aa 0x3d424a8e910fa2 0x146c5ca4ea781de))) (q (q (w 0x39fe15e8e7e972b 0x88473082bd1d4d 0x113428b87d68443 0x165c2688d810b2a) (w 0x1cbc2cc4e61892a 0x15546d48d411d4f 0x49471287231cc2 0x15145534ea9834a)) (q (w 0x2152553c1b506da 0x114c67342218442 0x3ab607780f51d57 0x8ac2ef86ff1101) (w 0x1a6c1b68939057e 0x52c0d6887f10f2 0x24e44c788808dff 0x3abe43c869b06da)))) (q (q (q (w 0x20e424886130819 0x1740338eaf1156 0x19d43cc83230dfe 0x145c282851b076a) (w 0xb9c25984b50a2a 0x231c09182210b62 0x16ac26885d507ae 0x27fc2e046ff892a)) (q (w 0x20e607584af0a0a 0xca633683290f31 0x151449c8a63111d 0x165443c49ff8d36) (w 0x19d435486b113fe 0x1a6c1b688390652 0x19d241cc49505ce 0x21fc28d86ad0652))) (q (q (w 0x1d9437f813d1072 0x2dc4390872916b2 0xb9c24a85ab1c12 0x231c09281230442) (w 0x1adc58d86e88653 0x220237fc69b111e 0x1a6c37f87659206 0x190c70b46ff86da)) (q (w 0x165c35983790282 0x14a437f86f70dfa 0x1d92321c6c30a2a 0x1bfe34d887306c2) (w 0x190a41cc3230f31 0x1fdc259842d0442 0x106439087af1c4a 0xef46738455089a))))))) (q (q (q (q (q (q (w 0x231c0918125096a 0x27fe24a84d10652 0x3392757ce3d1119 0x1c440cc85a302da) (w 0x21e4758c1bf0aea 0x3abc55e8eb39102 0x27fc43f851f124a 0xef4673844d08aa)) (q (w 0x88425984b50a2a 0x48c090849509a2 0x27fe19488c7024a 0x8a4116827f0421) (w 0x190e22a86429d5f 0x350428e8517089a 0x1fdc463849509a2 0x3ad432885929d6b))) (q (q (w 0x2cc43468a6310f2 0x4ec34d836d060a 0x4f407584d10442 0x12543d78e250fa2) (w 0x1c843bc8eaf03a6 0x27fc09f812301ea 0x3ad646381250652 0x3ade29985430845)) (q (w 0x113422a89c70cb9 0x3d475a887f19ce 0x48c092832913fe 0x16c424a88c709a2) (w 0x114c2c58e0e8653 0x381c26a814500ce 0x12cc61d8b590246 0x382454083290442)))) (q (q (q (w 0x27fe24a85ab16e2 0x220443c86b714c5 0x2e544464e0790e6 0xa9c5188aea9c1f) (w 0x1b4c38883af0b76 0x220443c835f0396 0x381c7078abd10fe 0x19d43cc831d0632)) (q (w 0x1404284855b0962 0x3bc5ac87290aa2 0x2a047048b7113fe 0x88417384950b56) (w 0x114c3cd43198652 0x30ec2948e9f0fda 0x125425984b5085a 0x28c67128d4093ff))) (q (q (w 0x12cc2c58555028a 0x1840a34a81892a 0xf825acce250e5a 0x2d643e484d5000a) (w 0x2dc620d879d1c4a 0x3aca37fc55d0dfd 0x157426a8abd0242 0x1254259851508a6)) (q (w 0x21cc5408b711c1f 0x12d461d842d077a 0x8a25b8c4950966 0x18426a8e9f8092) (w 0x4fc7574eb3824a 0x3ab439084d50ef2 0x3bc07a84951d66 0xc743cb8b2a9d5b))))) (q (q (q (q (w 0x16ec2db86d30cea 0x1e5e28085090962 0x21ca595c2bf0359 0x1c3c3824eb58442) (w 0x21e42ab8abd1102 0xc14343868d14c6 0x3ae62a7869b06da 0x3a441128b2b0291)) (q (w 0x157420d87691c4a 0x3bc07a84950ab6 0x2baa75dc5f11d5a 0x2440b583af017e) (w 0x1cec0e581990e22 0x1c7443c888106be 0x484092813d027e 0x113c22d84d5157a))) (q (q (w 0x153c75d8d5b08a6 0x21fc3cb85f101ea 0x75c07581d31d72 0xb9c5b880ef1d5a) (w 0x1abc1a3473b892a 0x1eac575c6d50d9a 0x1554258841b0b76 0x17c43cb873b0a3e)) (q (w 0x75c75a8eb910fe 0x3ac0778ead03a6 0x1254194831916e2 0x88642a822105ce) (w 0x72c38985451a89 0xca61c48d0c8633 0x1cee007807115e5 0x350437b8b1f0df9)))) (q (q (q (w 0x2bce0918c108f2f 0x34362168b71824a 0x1ba4756c6a90ded 0x8415e822c9d6b) (w 0x48c6088ebb802e 0x1b3a75ec42d024a 0x3af44394ebf8d5e 0x12542598ebd896a)) (q (w 0x9241084ec1918e 0x3abc6b481e90456 0x3b0c74088729d87 0x1c8439487790ee6) (w 0x3b0407a813f1d03 0x494091822105ce 0x1aa451b4ec1918e 0x3b1e43c8a631d8b))) (q (q (w 0x2434440838f0f2e 0x81c2ef87978a2a 0x304400b80210452 0x231c092812307b2) (w 0x12cc25a842d09a2 0x10643214ec9892a 0x1f3c3d883e10ca2 0x1de43bf877b0fde)) (q (w 0x343400b80211d5e 0x134446381251d92 0x12cc25a842d071e 0x1c4443c4643892a) (w 0x3b261d787ef9102 0x2494765cabd06be 0x3aba766c87f0a3e 0x177c22a841b0f02)))))) (q (q (q (q (q (w 0x21fc28d8ecd1d9f 0x8a4116819f054e 0x343400b802116a6 0x12cc25a842d0c86) (w 0x125426888c7024a 0x21e46a085948c87 0x74c182868d14c6 0x381a531c3610d36)) (q (w 0x304421385931d8e 0x9fc2ef87970962 0xe3c5318229045a 0x1ca43b98ec307b2) (w 0x134417387210ef2 0x177c3304797892a 0x298e1738d690456 0x8b415381b31d91))) (q (q (w 0x270455e835f14c6 0x12c4213842f0b26 0x1e5c43f8d610a46 0x1de43b98ec307b2) (w 0x4fc71287210e52 0x190c07580f5027a 0x134409181251d82 0x8841738495118e)) (q (w 0x8b415e88728b27 0x3af2321c0170042 0x1e5e24a84b30442 0x162c20d87691655) (w 0x67c765855d045a 0xe3c11682a70b16 0x5c0108b530f2e 0x164c61d822115e6)))) (q (q (q (w 0x12cc25a842d1cc6 0x19454b4797892a 0x1e5c26a814708a6 0x12cc25a8c3b085a) (w 0x1e5e2c98221092a 0x49407a80ef1d01 0x8843cb813f05ce 0x7a4130866094c7)) (q (w 0x6cc76582a7045a 0x106c22784590aba 0x12c2595c2e70a02 0x12546d48b2b15e6) (w 0xa9c1d74b2b824a 0x6cc389822d11f6 0x21ec43c81d303ee 0x381e1af887f1d72))) (q (q (w 0x148c4e0842f0961 0x105424a85611c0e 0x109c2cc4e07882e 0x10547038d410962) (w 0x1fe43b98a631656 0x1c84394872d0e46 0x3ac2c98221092a 0x4f409280ef01ea)) (q (w 0x3aca531c797027e 0x1dd4748872d1ad2 0x1acc2ef86f89657 0x35a45cb83950452) (w 0x1bcc1cc4e078ee6 0x17740f4867504be 0x381c115822d1d1e 0x114c3948ce70ee6))))) (q (q (q (q (w 0xf6c15e8e669c0f 0x135422981491c0e 0x2d0a703cb2b0fa2 0x1acc5c6839b0bb2) (w 0x2d0e1598b971c82 0x3a3c37985dd0ce9 0x1dcc5a1839d1bae 0x1840a1872919ce)) (q (w 0x15844398b439c0e 0x3d40778b2b1002 0x135422982e70442 0x164c280849514c6) (w 0x13542298d410f2e 0x3bc5318b2b0b26 0xb9c110879701ea 0x233439d4dd7892a))) (q (q (w 0x3c12a84230922 0xb7c170816d013e 0x6040c381fb03ee 0xdb40da8b690602) (w 0x2224443888d0d3e 0x23361b689388e77 0x2da62b08417173d 0x270444685450e75)) (q (w 0x156c20d8425085e 0x4ec18b8b69110e 0x164c26a845301d6 0x3bc5318b2b1002) (w 0xb9c110879701ea 0x1cee24a8dd70962 0x3bc26a84531685 0x114c5b4849501ea)))) (q (q (q (w 0x3bc595880109aa 0x164c39d849501ea 0xb9c110879714c6 0x97c12d822c8e77) (w 0x399a5a1c6af068e 0x1dc41ed8eb31ad2 0x1f443d087a70e3a 0x109c1e147a79656)) (q (w 0x1cec43981a50b32 0x3d40778b2b0f8a 0x12c417382210f2e 0x168a39dc4951bae) (w 0x35340d98b6999ca 0x148c43c887f0e26 0xb9c595854f0836 0x114c2808515092a))) (q (q (w 0x3d4077849509aa 0x6cc2a28b689baf 0x21fc43c87131a9a 0x10bc2b089c10a9e) (w 0x135422983c3082e 0xb9c59588010f8a 0x3bc6eb84950962 0x24344404b6981ea)) (q (w 0x35a41154d4d90fe 0x2d1c5974dd78452 0x1c1a703c667055a 0x220443f870f1a22) (w 0x50c5a14d11957a 0x34442cc86cd0daa 0xf0c3d38427085e 0xb9c59587c509aa)))))))) (q (q (q (q (q (q (q (w 0x155c6a084b1071e 0x114c595873b16d2 0x3d40778a6309aa 0x12542c9854f0f2e) (w 0x3042110c22105ce 0x88442a4593885a 0x1cee00b8c108443 0x51c2298017152d)) (q (w 0x5c0a5479789aa 0x12cc540858b0f4f 0x1e5a531c495096a 0x12d421688c71876) (w 0x199a540c4950966 0x1c5c2d14b438582 0x372c1a54b698922 0x219c0ed82f705ae))) (q (q (w 0xcfc55c89f89a23 0x21940ed82f705ae 0x339c2d586751a22 0x1ea429484190a0a) (w 0x1b2c17b4d118e52 0x21946bb81db1d03 0x10b40928d111d73 0x2d643fb84b3096a)) (q (w 0x231c091849509a2 0x12cc25a88c71a1a 0x125425a8643092a 0x3d473f88668c87) (w 0x231c091864301ee 0xb5c1a546438442 0x76c4fe82f704ca 0x1ea41c788651aee)))) (q (q (q (w 0x231c09281230e52 0x12cc25a88c71a1a 0x3ae46084b59892a 0x12cc25a842d16b2) (w 0x125446381250246 0x3436146837896b3 0x23ac49288c50636 0x35de07b88649a23)) (q (w 0x96c72a4b5996b2 0x21944fe82f705ae 0x177c7574e7f871e 0x249422a89509d7b) (w 0x3b1e1ec89509d83 0x3b0455e83150755 0xbdc16b8337068a 0x39fc28d886513fa))) (q (q (w 0x8a411682a704fe 0x12d40cf842d0042 0x3d40328b530966 0x1254268864316b2) (w 0x1e5a321c13b0442 0x12ca579ce6315e6 0x190c4ff84951d72 0x30ec5794b598442)) (q (w 0x125425984b5085a 0x39fe1568e6a95e7 0x2bce3218b5915e5 0xc623ccc7290f31) (w 0x358c20d431986ce 0x2d662ad855d0d56 0x2bce57982211aed 0x18a435c84890845))))) (q (q (q (q (w 0xd9c34b86e50b46 0x72c38985451c8e 0x3b2611088649d73 0x11643bc85e11d5d) (w 0x8b413f89510f06 0xb5c12d8ecb8452 0x3b244fe82f70ce2 0x10b401084cf045a)) (q (w 0x12cc25a8c3b028e 0x2bcc00080f500ca 0x3af2321c4950c86 0x8a420d8d790f02) (w 0x28161db8a0495e7 0x35642268cdd1d5d 0x38943908d410ef2 0x49409183bd03b6))) (q (q (w 0x145c25a84d1118e 0x125407b84b30a3a 0x96c13f8e5499bb 0xbdc114822d05ae) (w 0x6945b8802113fa 0x147c66e873b0296 0x3dc25984b50a3a 0x231c091812510ca)) (q (w 0x2bac4374b71892a 0x219c2dd8abd162a 0x1a8c2c581a50962 0x3acc43682590292) (w 0x38947418e9100c2 0x1e6c20d87230f42 0x15542a784951b52 0x3d42ab88710aa2)))) (q (q (q (w 0x28145b88a6301de 0x6942cc4a05892a 0x1c3c18a83ac95d7 0x33761c481b306ce) (w 0x219c66e8e0710dd 0x12c4213842f15d6 0x2814595841b1a82 0x21c453180f501de)) (q (w 0x15442ab8555092a 0x190c110813b16e2 0x281407b8a62940b 0x886110864316e2) (w 0xcfc0f0c1e105ed 0x1bf42828e448c87 0x1ca4502ce410df6 0xef43218e251657))) (q (q (w 0x494091842d01ee 0x23141468ec096e3 0x10474d4cdd924a 0x389426a8147028a) (w 0x88442a4e458e72 0x16ac61e89fe9d23 0x10439683e105b2 0x38943e584d5028e)) (q (w 0x10b42ae841b0fae 0x12d41de8c3b0966 0xde261ec49501ee 0x3a6e146841b0f6e) (w 0x1d43848bcb001d 0xdb46338157030e 0x24bc0e2810d0d36 0x397a5e5c887111a)))))) (q (q (q (q (q (w 0x16ac1f087cf172e 0x2db45f180dd0cea 0x319e20c84d1008e 0x21046338bcb10cd) (w 0x3a4424a85050a36 0x10b428a88c70242 0x89a633c3bd0b62 0x28145cb821103ae)) (q (w 0x397a502cb6d0efe 0x21cc71883d9057a 0x231c24a84d1085a 0x2d141f04e5f877a) (w 0x1f5c39687cb01ba 0x249435584550836 0x319c72f8b45808e 0x231c26884b3085a))) (q (q (w 0x319e24a84b5077a 0x213c62ec70d18b9 0x397e41f884910a2 0x37439482bd1d1d) (w 0xe62747c5ab0cea 0x9341248287069a 0x1a415d82270422 0x1e0439c85b71d5e)) (q (w 0x1f243e886750f46 0x3a3c67383e101ba 0x2f2c2688e8f808e 0x397c2d885150242) (w 0x294452484229797 0x21c427d870d038a 0x397c5e5886910de 0x106427f85050a36)))) (q (q (q (w 0x14544638e91092a 0xe345044bcb877a 0x2102759c6a30c8e 0x38dc2594ebd9d22) (w 0x1254764c4b51d83 0x3b4662e88809d9b 0x11542268ca510e5 0x12cc25a8bcb1d9a)) (q (w 0x3b3624a84d118ce 0x3b4e22684551949 0xdfc103828d1481 0x1abc3648b970732) (w 0x1cb406e867510e6 0xf6420d87d30f6e 0x36d276ac0470b56 0x3b5676a88731da6))) (q (q (w 0x3b5e0ce82a30e15 0x3b3276cc4551c79 0x10b46338bcb1daa 0x231c26880470966) (w 0x2f2e24a84b5077a 0x74427d8da117d9 0x231c09088790616 0x115431a8ae498cf)) (q (w 0x125426888c70cca 0x159c2114ae5877a 0x20a415f8ae510e2 0x169c52884770922) (w 0x13ec3898c831492 0x319c434886f12fe 0x2b961c78e911082 0x2144633c3891d61))))) (q (q (q (q (w 0x2aa276ac8491d9b 0xc2c76dc10d06be 0xc2c4c18eda9dbb 0x13ec4884edb871e) (w 0x3b6c434897f10e2 0x2b9428d8b451daa 0x4847488bcb071e 0x10b428a84d1118e)) (q (w 0x12d41de85b10966 0x176433a4911892a 0x10642828a3b07c2 0x1f1c3f8852915cb) (w 0xf0c06e87bb0f7e 0x1344023842d1822 0x3aec5a2c8c7092a 0x89c2ef82109797))) (q (q (w 0x1b3c20d82610f02 0x924159834308aa 0x146c66e89250d56 0x11c2168b6d1796) (w 0x397c463849509a2 0x3aec7698a969797 0x10b42688bcb0a36 0x2f2e24a84b3096a)) (q (w 0x18cc2f981bf0521 0x95451b86f7109a 0x1aa435d86e70c56 0x24a438986810d12) (w 0x125426883d706c2 0x847018db48523 0x249422a8a97002e 0xa444278e5f8a36)))) (q (q (q (w 0x1344023842d0a2a 0x212c41f88c7092a 0x21245e588431d9a 0x145425a88c70242) (w 0x3b1a148c4950966 0x1e1c3c2821115ca 0x2e5c3e787830ef2 0x9fc4398b6d0566)) (q (w 0x5c010822d0452 0x11c2168b450006 0x397c463849509a2 0x12542688047085a) (w 0x23344404b45918e 0x2192466c69b0a2a 0x2f2e43c887f1da2 0x1f9a72fc72b024d))) (q (q (w 0x14141f086750f9e 0x2d145e54ec78832 0x3b460f482269d9b 0xe641bf8249050e) (w 0x19d435786c9172e 0x1f0c3d685ad0eea 0xf6406e87bb0f8a 0x10b454b8c110786)) (q (w 0xcec75f4edb808e 0x21cc75d8eda9dbf 0x2d14766851b092a 0x125426884b3096a) (w 0x375a5a2c911118e 0x1f1433a87750bba 0x2a5c1e180dd0a0a 0x3b36023842d1822))))))) (q (q (q (q (q (q (w 0x8b457982bf090d 0x177c51d879b0fbe 0x10b476680210452 0x13441ec88c7008e) (w 0x176451d47df892a 0x2a5c06e85050cea 0xf643ef80170e76 0x12542688047085a)) (q (w 0x1dd476147df918e 0xf0c3dd87c50eee 0xadc313865c95e7 0x1f3c1f0865108aa) (w 0x3abc3bc877f1006 0x10b45798021045a 0x24a443c4803808e 0x19d4354886510fe))) (q (q (w 0xf0c06e87bb0b5a 0x1f7c40180170e76 0x1344023842d0a2a 0x21923efc8c7092a) (w 0x1f0c1e148039a9a 0x22b2761c7731253 0x21fc432890d119a 0x1c4c1d948cd8a2a)) (q (w 0x1f7c4664ecd86c2 0x8470183e08fbf 0x11543eb8a970f96 0x12542688047124a) (w 0x1fbc19848cd918e 0x260c0868cad06be 0xcc6432838f0616 0x146c2168515119a)))) (q (q (q (w 0x249419847ef8fbe 0x1fbc00b8a9708aa 0xa445a287df0a36 0x12d421685151d22) (w 0x244424a84d10966 0x1f7e3968b2a8523 0x161c28a871912b9 0x36423f7c51f109e)) (q (w 0x113422a8597072a 0x23365b682a912a2 0x24461ec820712a1 0xddc595cccb0f0d) (w 0x24446da84551b22 0x2db470288cd0456 0x1254268804710e6 0x23325a2c517118e))) (q (q (w 0x32f403448cd8566 0x350448887391b96 0x145c2d583d91d2e 0x1ce439b8a04995b) (w 0x36440d3837700d2 0x36d422684550b2e 0x21cc5b688cd195a 0x231c24a84d1008e)) (q (w 0xef42168b450a2e 0x1ad41908cc8919b 0x3b4c3e98e8f0d6b 0x13442168873057a) (w 0x147c28b88c7092a 0x233674888cd077a 0x2a5c3ac8003024d 0x1bdc22a8a059a82))))) (q (q (q (q (w 0x11c21687ef0d52 0x28123f7c6ed0a2e 0x1f12502c517085a 0x2bce1e18af319fa) (w 0x21cc0238ed31409 0x12542688e91119a 0x11546da48cd918e 0x32b60e18edc968b)) (q (w 0x3a442d8884110ca 0xb4a65ec8cd0a2a 0xeac1bc826d04fa 0x67c1b983271d6a) (w 0x364437b80b70d36 0x1eb4579887f0b2e 0x1eec45d844d08aa 0xe3c02383c3152e))) (q (q (w 0x177c6da40b789a2 0x395c1b986fd08aa 0x841168229054e 0xd7c18580b7002e) (w 0x219426880471082 0x147c28a8d4c816f 0x21ac35b8c508f5b 0x2dc3d6886f10e2)) (q (w 0x231c74888cd197a 0x145c2168515092a 0x12cc25a82910a3e 0x32b442040b7892a) (w 0x253c1d6429190e6 0x7411647ad8dca 0x397c5cb486f8026 0x11c069886f119b)))) (q (q (q (w 0x21cc5b6894f97c6 0x11c05b80d31d22 0x2bce463849509a2 0x20b4052806d00b5) (w 0x5a4101800f057e 0x7443782750452 0x15d473880110026 0x221c421888f0372)) (q (w 0xf5c090851501d6 0x3146463849509a2 0x1adc43c870d1325 0x32f615e886e9327) (w 0xe3453b4cc99ce2 0x2bcc6648c5094ef 0x265a579c0b71d22 0x21e442087130616))) (q (q (w 0x146c7678924932f 0x8a4023887f0a46 0x2dc7388013003a 0x231c24a84d105ce) (w 0x21bc15389971d22 0x2bcc05b8e911ce2 0x115432e499785ce 0x11c5f14af3889a)) (q (w 0x231c24a84d11997 0xc2c0e88bf099fb 0x1e1a6a6c84110f2 0x7c73742ab8556) (w 0x125446384b109a2 0x381605b8e911c07 0xbda4cbc99705ce 0x280a72bc1d5067e)))))) (q (q (q (q (q (w 0xbd417b822d0722 0x378272fc0170042 0x397c3ef4e6f81f2 0x397e25a8e57085a) (w 0x2db40698047129d 0x265c74880b710ce 0x253e463849509a2 0x3a3e0ea825b05ed)) (q (w 0x1bec22a86b10835 0x182c2e74e978dfa 0x3b3e34b83b50b5e 0xf6431a8a3b152d) (w 0x3b4c767888a9da7 0x11547184ecf9112 0x3b6e37d86fd0d62 0x24a676d89291c81))) (q (q (w 0x74c0ed81d51d9e 0x134467e82d905ea 0x12cc25a842d0d86 0x76c6084ecf892a) (w 0x1dec51b8eae9dbb 0xb5c12d827f0f0e 0xbdc11682290cda 0x3b860ec801705ea)) (q (w 0x134402384b51d9e 0x3782767c8c7092a 0x231c24a84d1008e 0x39bc7674de181f2) (w 0x13440238e91129e 0x21924a7c8c7092a 0xc6c3c34997932e 0x19d450f86fb0fb6)))) (q (q (q (w 0x21ec34b86e50d52 0x76c0ea83371da6 0x33f416c82f505e6 0x10b428a871309a2) (w 0x3b8424a84b3096a 0x12d446384d1008e 0x18f437e4a1f892a 0x3b4e07c8be29d9f)) (q (w 0x253c7488de1143d 0xb6467e494f932e 0x12d40ed83bd05ea 0x253c43c4a1f892a) (w 0x1344494888c929f 0x125425984b5085a 0x146c19e8cdc9253 0xb6417989291dc3))) (q (q (w 0x7640ed81d519fa 0x12cc25a842d09a2 0xd1466e4929892a 0xb5c72f888d0a36) (w 0x24a417a82f705b2 0x10b446384d1008e 0x24a624a84b3096a 0xb641798ee110fd)) (q (w 0x12cc25a842d09a2 0x24941a54cdd892a 0x1dec3d08eaf0bbe 0x9fc74787870e4e) (w 0xbdc114822d05ae 0x11c0ec801705ea 0x125425a88c709a2 0xbd40ea8cdc9dc3))))) (q (q (q (q (w 0xe3c7708cfd05b2 0x13440238e6f1252 0x16a494c8c7092a 0x24a44cb4cdd814a) (w 0x1f4a494ce91129e 0x280c37b883908aa 0x22ec75748398cda 0x1d443aa879d0efa)) (q (w 0x24443bd8eae8efb 0x49a4a7c2290f0e 0x12c43a0851d0efa 0x39c4009801f003a) (w 0x34c24a84d1008e 0x24a474880b7118e 0x265e45d8a968efb 0x3b8e359831b0df5))) (q (q (w 0x3b9628e85171b69 0x3b9422a8e8d1a41 0xb6417989971dc6 0x11c0ec81d519fa) (w 0x145c25a88c709a2 0x12cc28f8a1f0a3a 0x3b8467e4a1f892a 0x287c17a82d91cbe)) (q (w 0x125426880470966 0x13440238e6f118e 0x3a443be88c7092a 0xa24330477d9252) (w 0x2f8a330c2ad0456 0x8b2494c04703b2 0xb5c6658017119a 0x2336023892905ea)))) (q (q (q (w 0x24a621681d91db9 0x1ffc6e586cb0695 0x10b439187a51822 0x134402384b3096a) (w 0x19c417b88c7092a 0xd2a50fc2f505ae 0x1c9c4a787a10a36 0x8a41168e8f04fe)) (q (w 0xbdc16b8a1f002e 0x10b4466892905ea 0x134402384b3096a 0x197a494c8c7092a) (w 0x17643e1880f19c6 0x141433a8ec70786 0xaa40ed842d092a 0x1fcc3e083c28a0b))) (q (q (w 0xf0a3f9c42d0a52 0x1fcc28287870f7e 0x76c21683390682 0x1f4c3f3450583aa) (w 0x1eec1ec85ac901f 0x1b2433a83c3152e 0x1d923f9c42d0fe6 0x21fc439887b0d2e)) (w 0x145424a87f30a36 0x765866e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,1040455223477985427),(18,6789194545579405975685),(19,846777897163235461),(23,108313439240333),(25,108312298430598),(39,9076843046387410083975),(42,113260906021007),(71,8412530502476195242009),(81,1216024130420334598),(83,959382181498790021),(90,549707644132965457773498335366),(91,415979288739577498482359214100),(106,617050326775963684),(115,12081062043),(116,968371786755506323),(126,3099287203109908037636),(142,468430992672415785),(183,1126021967399051411),(189,66800826099900788803485832),(196,1004423675800354956),(240,454896551270391828),(256,8523422683936004055175),(269,74357498236005667501834374),(272,6198574430962116272153),(295,220455974060076),(296,81919321194564),(307,4501496501875354673202),(314,67103500276664964442407060),(328,8412706189046654173208),(332,105014636109975),(333,123709488226454),(335,257522057164271571864060805156),(337,16040902799),(341,14610082542097340375057),(366,1842004136921817106),(370,8117414157133011886213),(381,626468994951359375908892221589),(382,846777897163456660),(387,77380587377133459514589337),(396,1139536065151377556),(404,1148557008704356545),(407,9298023808193998979227),(408,8117436671281381244980),(409,1098984424098644121),(420,698235057715145910666859528210),(423,88520819679252),(428,139100905971886),(429,16980091054),(437,9445872477612233072813),(440,1148553160883421371),(445,174830805057599),(446,9445872510600199241915),(449,140200686117036),(490,70126110225840184721842312),(512,69827176046639),(525,224306412503116),(542,1153060606586691772),(544,9408979012007419617453),(555,69824827482127),(558,118210855846020),(559,38387453479846891496267846),(576,436895898266763281),(591,14351972260597132320786),(605,8006846303025088307334),(606,9371909852130196578344),(608,990910679573102740),(610,1031443076219551892),(612,9261364524272049627284),(623,999917878962077846),(624,8523395679932774531204),(626,140202229817479),(642,637589989224636318727120256205883186102708558690720464900),(648,628941247698974383220416757902),(689,4649007398023202455628),(713,3689767687441614946308),(726,213861857525859),(742,1062977070777794724),(745,131401304367238),(758,1071984270166769830),(760,563007134804648013),(800,38387490413869084560539692),(801,454899300049461268),(808,1468229559052197894),(816,3984965138266129244168),(858,122106156919098101251711024),(864,74357940935341590908985522),(883,1153060608667254972),(885,382838957635182617),(895,76472675473221492698374208),(899,1153061708313116862),(900,125355601207437),(910,213856219611140),(911,572010484829167686),(912,216055242866692),(913,218254266122244),(914,414377898519330836),(915,213858904293420),(916,222652312633348),(917,3318039),(918,224851335888900),(919,468429892288651341),(922,3252489),(923,3318025),(924,3350793),(925,3689691126247949672454),(926,3219725),(927,3318029),(928,53332421550148),(929,3186959),(932,3252501),(934,3318037),(935,3350805),(937,3252503),(939,833250047998459944),(940,3350807),(941,3186971),(944,3318043),(945,3350811),(946,1405083076406820062241524810286352031816237060),(948,3350817),(950,3219749),(951,3252517),(952,3285285),(954,3350821),(955,3186983),(957,3252519),(958,50779570365235191695974441),(960,3350823),(961,216057927548972),(962,1787960941393371154),(963,217707194990636),(964,1801471740275482642),(965,222105241501740),(966,224854020571180),(969,3285297),(971,16617276999079299553541270503644381204),(972,2140056527769685770244),(973,213861052039244),(974,216060075294796),(975,220458121805900),(977,3219773),(979,310765968152494085),(981,3350845),(982,42540427918928269018173453686568640606),(985,567488191557648428),(987,3350847),(988,54429382639636),(990,3219781),(991,3252549),(992,3285317),(993,3318085),(995,3187015),(997,3252551),(998,3285319),(999,3318087),(1001,222657145061452),(1002,14647120165776485146642),(1003,217709342736460),(1004,14757800630218742456338),(1005,218259904036963),(1006,224307217989731),(1007,21103401209868102256751613842127110148),(1009,3318097),(1011,222108194734179),(1012,544472392338743929706584993514618278592562),(1013,15053110685878018850874),(1015,17540038072324084650683347446289824522741265661975),(1017,136128899390811753019663568973790565515268),(1018,3318109),(1022,3318111),(1023,3984965149811403989012),(1025,990898029350322228),(1026,604183958513249628683049336892),(1027,3984965149812410720297),(1028,3837377668281373466665),(1030,1139534415078260870),(1031,3763586205431351590988),(1033,972895730905170070),(1034,18135842856281024290144260),(1035,14905536726140107472942),(1036,18135842856281025699545094),(1037,1148541615004664012),(1038,77380587633871626778149068),(1039,77380587534781988810170516),(1040,1035926878865449012),(1041,35738288914449),(1052,314465183056003779485535461394),(1079,468400752277233669),(1117,463924093772251215),(1118,1884265),(1119,382835107532316694),(1120,101167217877125),(1121,846777897163497605),(1122,69827377741886),(1123,51682885672982),(1124,563009333223923780),(1125,69825297276990),(1126,17281404167141138037840340292271767570),(1127,8523332619641111781512),(1128,73751596286481079238598804),(1129,1040432680804884615),(1130,9408812373322977894598),(1131,8560329680133324923046),(1132,69827176489022),(1133,1153061708313116883),(1134,123710025089228),(1135,15101321420),(1136,51682885394454),(1137,139653278580841),(1138,9445881522748330311893),(1139,50583374045204),(1140,1148536666665402521),(1141,69827377725500),(1142,84122774159492),(1143,10268893316),(1144,9335097462319832735908),(1145,9002984002601855647877),(1146,1130522268021465221),(1147,1134995625105686592),(1148,9371635122109512581172),(1149,12953575596),(1150,7969862735735947444360),(1151,495453140528439366),(1152,534845713204365852970920181800),(1153,9408979022452780179644),(1154,8302025742199402438809),(1155,9408965512754617868478),(1156,192970331111500),(1157,9445881522748867182780),(1158,1148557007965921461),(1159,77077323035185857238147232),(1160,2089311044680134223620899460161575),(1161,1044961022799683748),(1162,60480052396080),(1163,1049444273005002792),(1164,9003074083391570215081),(1165,106115288473640),(1166,101715093749800),(1167,101709120864280),(1168,9076843046387410722982),(1169,1040450275608510614),(1170,69827377872990),(1171,572017632124526614),(1172,2109603357804432137406232192516114),(1173,833265441161150488),(1174,9003002018649834406093),(1175,977386682524106816),(1176,69827377872958),(1177,9445881522748867313852),(1178,122060287959175),(1179,14563876948),(1180,9408979022453115945148),(1181,855768601864618126),(1182,9113790554088039424148),(1183,815244452025278614),(1184,106115355779241),(1185,990910679573176468),(1186,1040455223679320279),(1187,5132068673494926748087891515539488),(1188,96113661366432238636785710),(1189,84122639433780),(1190,69825901232176),(1191,1159761266432580034302558510024558872509874182),(1192,3320765255823988736044),(1193,1098981675520925843),(1194,9002970478057333629075),(1195,9445881489759491457177),(1196,47834460618772),(1197,1867881),(1198,1153060609606779061),(1199,77380587606836832189685934),(1200,972861642084778119),(1201,1139529467276443796),(1202,101716973527080),(1203,101715093651496),(1204,1044953874564694152),(1205,563005483121025065),(1206,1153060607593439420),(1207,1108004270019068039),(1208,118761551667347),(1209,125354526973976),(1210,10402971780),(1211,1139548704635600920),(1212,945853788350218387),(1213,604181237950540163048856125588),(1214,69219120699700039325655188),(1215,6641553030194527731764),(1216,7822144650911939199040),(1217,88520954478656),(1218,1153060607592603709),(1219,1013428677844189334),(1220,69825498669118),(1221,1139534415481462938),(1222,46733808001044),(1223,69825901346878),(1224,9335097462319832473764),(1225,140204712566880),(1226,69825901404230),(1227,2089335806503751061167824572030980),(1228,118761551667348),(1229,88515048603696),(1230,7969822190145161461893),(1231,8560320698775009263749),(1232,45633759518740),(1233,9445881522749001547998),(1234,255042852133805447216663412740),(1235,2140029502323630850052),(1236,76171329691790631067287748),(1237,76171071437359852419358856),(1238,9408979022453853921468),(1239,563007134804443172),(1240,572010484829143110),(1241,16980336855),(1242,76473561146694288360972484),(1243,7969952814327443906713),(1244,76473634987712128386293907),(1245,463926291520200745),(1246,3837377660034230853670),(1247,454892702644117542),(1248,69827377856604),(1249,76473634987712128990462130),(1250,7674777876553801015436),(1251,15301845101),(1252,140204578291884),(1253,68727664549933),(1254,140750441873584),(1255,53332622442513),(1256,1153027620231151800),(1257,999903583431557270),(1258,184665178586136593),(1259,563000535318700052),(1260,572010485097603104),(1261,563017029805252677),(1262,81919790981188),(1263,1040433780048076967),(1264,990895284665188492),(1265,67623992074260),(1266,4612100396326712680473),(1267,75566940623001156505264275),(1268,563009333223923732),(1269,4612172464368527114300),(1270,106115557138606),(1271,12685058222),(1272,563000536661000252),(1273,9261364506677514371220),(1274,1126021967399051474),(1275,140202498285778),(1276,454899300049428518),(1277,9002839869819446468756),(1278,382835108740366361),(1279,307038147467718293178493861892),(1280,1153027620096901265),(1281,69825297104947),(1282,2028481148843450010019420191252486),(1283,121509256011858),(1284,9445881522749001547966),(1285,125358553505876),(1286,68727664844892),(1287,238708374114467845),(1288,990895282853150867),(1289,7674638263316085088398),(1290,68725651243059),(1291,8301863588420205617300),(1292,1139529467276443801),(1293,990912327162527892),(1294,68727664451629),(1296,1013430876867526816),(1297,990910679572062229),(1298,130299510718512),(1299,486445941139071012),(1300,117112149426308),(1301,495453140528291910),(1302,4058752127208035762198),(1303,604186074244114431924260602004),(1304,240188478356786131135161884676),(1305,9408839390520346411162),(1306,7674638264415596716168),(1307,69827176489054),(1308,8117414164280642797713),(1309,69826371084375),(1310,631417429234200764237563035796),(1311,12953559214),(1312,495453140528439334),(1313,828761847171096613),(1314,139654017376430),(1315,9445746396616225038496),(1316,9445872500154570481824),(1317,9445746394417134698656),(1318,9445746394416664912032),(1319,9445746396066469306528),(1320,9445746396616225054880),(1321,563007134804508708),(1322,69823768117495883099472025),(1323,846777897163456665),(1324,1148541614467588280),(1325,1126004373065261234),(1326,4949452701291341344343972727504932),(1327,990895284665188500),(1328,1035944471051493460),(1329,3579096240098713477140),(1330,125355600715816),(1331,468396903651024913),(1332,69827377815646),(1333,1022420481855627428),(1334,9408884439714383601799),(1335,1022418282630906004),(1336,77380587521266241387331744),(1337,9408852906269715513494),(1338,1143993478645424169),(1339,9408839372927153651857),(1340,1108007568553975958),(1341,8560329700476370092167),(1342,572016533284118576),(1343,8117414159882596286597),(1344,3689740674640413638676),(1345,626471412470813050467133530206),(1346,9445872497403912102053),(1347,1071978770998018193),(1348,6494006103054195196039),(1349,1026899886588960809),(1350,572014334193483814),(1351,1139534415213011092),(1352,454896551270432809),(1353,139101174472878),(1354,864770297587703849),(1355,3689754181594427990020),(1356,4612176960270029594628),(1357,9261364533069014925476),(1358,9445881518899099713708),(1359,9003002017000365129797),(1360,563005482785480745),(1361,7047444454062500708488),(1362,1747442840008957956),(1363,626466576952020076776746320020),(1364,564567155771016743521914978452),(1365,4612172464368527310884),(1366,3136320334185749331972),(1367,53332488593440),(1368,130307430383781),(1369,77380587620352029118365877),(1370,382843355748802580),(1371,563000534983155732),(1372,31131979875570177766735876),(1373,9445881522749001416894),(1374,12953575550),(1375,4575067281746565644332),(1376,106115355779217),(1377,37480722248671019093557292),(1378,486445940736655439),(1379,224306882363473),(1380,1837528578129608782),(1381,12147925126),(1382,69826371133531),(1383,15053115181779320029265),(1384,42041784839208411259169566986350002321),(1385,10805051408),(1386,495453140394049613),(1387,9261373529272213880982),(1388,387322213545590788),(1389,1148555356550946997),(1390,727940178934465571109608914950),(1391,572016533284118608),(1392,77380661434351023514378446),(1393,35738154770464),(1394,6612379995671306050116424070217734),(1395,53332018831392),(1396,14429888659),(1397,436899746759057433),(1398,25995041243861188786429956),(1399,140204712845505),(1400,80274080784516),(1401,59380607868999),(1402,1139531666433941652),(1403,12953329680),(1404,68726255534148),(1405,1026918033095172228),(1406,68725651243067),(1407,4575211414528975290444),(1408,4575220423377497473100),(1409,1139548160517644476),(1410,1153061708313116865),(1411,9003002018649834406069),(1412,77380587633871627382005948),(1413,1148536666665402575),(1414,1139529467276443853),(1415,3837377674879047172133),(1416,5132053810960900509426757543903312),(1417,936845490254913669),(1418,9408979023552426025150),(1419,14631444625),(1420,557140121031340012155456602132),(1421,130299510718544),(1422,9445881489759759892640),(1423,15090008677071349866542),(1424,7637744768020833730696),(1425,8043699247229109936261),(1426,6494033124651959386247),(1427,563003285440167968),(1428,69827377799228),(1429,3763397025106856566790),(1430,2361457992901419450412),(1431,37782916774043436552929324),(1432,58035376132517817715196052),(1433,9408965508355497582782),(1434,4612154448320481894436),(1435,1153061705292939440),(1436,3984965149810598518789),(1437,175375997321260),(1438,3542180230654153293840),(1439,127008492937429),(1440,3099395315889445421062),(1441,486445939729899537),(1442,4095636601008636354566),(1443,68725651152941),(1444,4612154448320146350157),(1445,68725651284027),(1446,563007134804615245),(1447,468430992672219143),(1448,468430992873758767),(1449,382828510462550021),(1450,486445941273698340),(1451,30528771529027799841030148),(1452,15053115190025522962517),(1453,3837386691975785865248),(1454,1459212464192790532),(1455,1135029716073300092),(1456,486445941273698372),(1457,468429892825489444),(1458,2515249074903823188992562502352900),(1459,96114288681857373589422126),(1460,628949710585643654532501340305),(1461,77380587498732848476881044),(1462,69825297129531),(1463,7121271974300468019333),(1464,1416234809803246058619917554695154723790725143),(1465,134702322122836),(1466,130857387729111),(1467,56631627014151),(1468,9445872513900345000045),(1469,572024229395554336),(1470,572025876515348512),(1471,4501496501875354517541),(1472,37782953708079925550268453),(1473,14967038078),(1474,631425591586592153365460287678),(1475,3837377657284981891077),(1476,127008023158934),(1477,572024229395554366),(1478,69826370846779),(1479,68725181653069),(1480,20771662115917615945649282286008549382),(1481,563003286044188704),(1482,68725584339004),(1483,1819489987478298665),(1484,571992890025566240),(1485,140202699604172),(1486,9408947493957323702462),(1487,123314123377395616809844740),(1488,8560329700476840444040),(1489,53332488609824),(1490,3984965149812410654761),(1491,1824027674583752780),(1492,1783495277937418316),(1493,563007134804607024),(1494,121502545199136),(1495,495453140394049581),(1496,138544975421525),(1497,119861197504711),(1498,3984965149814424215629),(1499,68726725247067),(1500,68723839180832),(1501,1040453574210543766),(1502,1108004270019068111),(1503,1044953874766020741),(1504,77380661420849021262217422),(1505,972890232742617221),(1506,139654017433777),(1507,8117490733720645304465),(1508,6493974569610130817159),(1509,69277554835508),(1510,139654017458350),(1511,9002970478057132277924),(1512,31435871794158843363450912),(1513,1468220762757849127),(1514,1643868844672458756),(1515,68726255427661),(1516,1148538315999994054),(1517,454914145603756037),(1518,563017030878896181),(1519,68010194880076613185478804),(1520,76473560971029160861778068),(1521,108099036648620036),(1522,9445746397715736682656),(1523,1153045214162182304),(1524,67102983767830900373586054),(1525,84122438541444),(1526,65288783476248604302295172),(1527,7969822201690503454853),(1528,76472859994754359898669204),(1529,122601385640006),(1530,9335065929974743072916),(1531,563007134804508732),(1532,9408979019154983493822),(1533,83019436843093),(1534,486445940870610961),(1535,53332488167441),(1536,99517815898244),(1537,7969822190145161461895),(1538,84122774061188),(1539,118761685311583),(1540,1076457629264707728),(1541,7969822190145161560199),(1542,604184865318294815096062640276),(1543,1044942874816946247),(1544,3689691126247949647876),(1545,69826236964912),(1546,130300651561008),(1547,9003002020299101733012),(1548,7859159753297432559764),(1549,572025878663045180),(1550,10268876934),(1551,9003074085041173471396),(1552,6789122479188201316485),(1553,140204712829121),(1554,97314161918056),(1555,131403518673000),(1556,414377900465627161),(1557,69825297277007),(1558,125908847091925),(1559,1153061707239137464),(1560,7121298999747664085137),(1561,6087988553658181394524),(1562,1031448024491663570),(1563,59380540940324),(1564,563000535318634528),(1565,52232909922324),(1566,314467298897634611162333487129),(1567,436884899660742676),(1568,77380661294717441678770326),(1569,120960776315013),(1570,9445872513900345000129),(1571,1148545463832297679),(1572,8449455562006065258644),(1573,8302034753247350358097),(1574,1071984270166999255),(1575,1153060608667254977),(1576,17539424736491759729538740421922167410839244701717),(1577,8449478083853298245780),(1578,9445872510600803426485),(1579,1153061708312993982),(1580,1148557008569901229),(1581,14647165178680061501444),(1582,140204712927413),(1583,70125593703468927250366550),(1584,1062977070777933988),(1585,9335065929974743187604),(1586,9003042556542897692836),(1587,1148541614803132566),(1588,4685909894469454929945),(1589,436884902143926289),(1590,9076798002144061571207),(1591,130307430326444),(1592,9076798001593970114695),(1593,1153045214564942040),(1594,9445746396616224137297),(1595,8302034736750447935623),(1596,139102651064525),(1597,53332622385169),(1598,77681453772958617790742664),(1599,7121289990348714901664),(1600,9445746397716004733081),(1601,76472860125378542650794137),(1602,15101255815),(1603,8302034753247350726816),(1604,69827377815614),(1605,1031430429688012948),(1606,8302025731202339782804),(1607,184665178586120209),(1608,1031445275444158612),(1609,1031445275242569881),(1610,9445746396616225063065),(1611,9003002018649833898131),(1612,16913375373),(1613,125908376821907),(1614,9003056070092773687460),(1615,8302025743848535875744),(1616,9445872495206566863053),(1617,1071984270166909094),(1618,495453138984640553),(1619,127008022667411),(1620,7674768869354546274440),(1621,1062977070777794597),(1622,8412706195644597207193),(1623,563003285440184388),(1624,9076870068535266394247),(1625,9076798003793396162710),(1626,53330676531217),(1627,1108005919353659542),(1628,7969822190145161576583),(1629,626473226745130336671731679280),(1630,468410098126069765),(1631,9335065929974743187652),(1632,1148557009039925461),(1633,7268845915344198615188),(1634,7969822195093433688214),(1635,8301863588420205617302),(1636,2109603357804432191455476175798293),(1638,810740302977540228),(1639,9224227824150620029075),(1640,4612122903329531928601),(1641,1031430430090764457),(1642,47834460635158),(1643,1837528577726980174),(1644,604186074354943536044875022504),(1645,88859885128367218314510342),(1646,7305658333200229924999),(1647,1842018980395655174),(1648,563003285440069692),(1649,901253294632539205489865859109),(1650,15101280465),(1651,3763487110841554223108),(1652,77380587633871626241040558),(1653,563017029805056045),(1654,230282539526668469289428901894),(1655,11510708177673530382704159784512483238466725920772),(1656,631424986976139899957829845014),(1657,9002961468658854166676),(1658,5192923331761572794916313897599148),(1659,9335097462319832539309),(1660,9445602264933595545753),(1661,125908511531156),(1663,5132068673491827663548964063805472),(1664,76473782561597640269111313),(1665,27204004159657838140555282),(1666,1153061705090981983),(1667,631423777755100336306609701014),(1668,572025879535558743),(1669,563003285574426644),(1670,1432205708694642746),(1671,7121289990348714901657),(1672,11732701256757736603712),(1673,1031445275242807444),(1674,9076843046387410321543),(1675,9076843046387410346119),(1676,130307430383757),(1677,8744783632612264771732),(1678,6789163015433339715732),(1679,6789163015433339699223),(1681,9445881522748867125436),(1682,9261364524271848161428),(1683,9445602264933595422873),(1684,7674633757517434462344),(1685,7969754636150751019156),(1686,139102516822169),(1687,53332421533776),(1688,12839492372788973043793),(1689,4685909891720273322016),(1690,436884902009765913),(1691,1044953873960206407),(1692,1040449725516685462),(1693,139102651064468),(1694,60480052568102),(1695,126459138875433),(1696,1837521980522930254),(1697,1153060608130326709),(1698,77380587534779238151618708),(1699,31435871794148946349441060),(1700,454892702778163205),(1701,9408979023553500029150),(1702,9334921795540850835480),(1703,454892702778335252),(1704,9445746396616224669841),(1705,1148557009039884481),(1706,25390246427772384673071110),(1707,423386199231766547),(1708,17115717215089039464917264092310323204),(1709,4649011904371877331020),(1710,468429893161033796),(1711,1010196854678464927274843602948),(1712,2535548814157015163209898149330948),(1713,563017029469773901),(1714,1918569481602930360324),(1715,6678482550991082406036),(1716,10773348927599706152964),(1717,65289927187903518518485139),(1718,68009936535594184767242373),(1719,9408884439712303276198),(1720,77078245480481981489201327),(1721,6789122479188067025031),(1722,57179973738535),(1723,98961750958101),(1724,307042379040186887255003611212),(1725,563017029805154349),(1726,38386900045993434027507756),(1727,1022438075987951764),(1728,53332622811168),(1729,117107988676740),(1730,37480131907821365780660300),(1731,125347882672165),(1732,885524789128048197636),(1733,1475820599486753849348),(1734,247606143699950350403966746630),(1735,2140029502325107515398),(1736,572017631654699070),(1737,572017632325853246),(1738,122610379243724),(1739,495453140528029734),(1740,130304007061608),(1741,1067474069577007252),(1742,3542193746401240399948),(1743,9445800424966601416864),(1744,7969862734087149789317),(1745,572024230133956687),(1746,32644834507263269157642261),(1747,1918569482702643314692),(1748,1783478785128718412),(1749,990909029164458132),(1750,120960574496901),(1751,3726656680787848798228),(1752,563003285440184340),(1753,572025878663061566),(1754,3763541157889266212870),(1755,7969822190145161552008),(1756,382835107062530056),(1757,71335183677927803335647252),(1758,37782953658532082909397038),(1759,3837138962656239230993),(1760,549493036447842323),(1761,6789163015433339715717),(1762,84122639843460),(1763,7969682573058617966726),(1764,26297162157911442179801092),(1765,468429893160902701),(1766,1842007985816510510),(1767,31131795439656287464644612),(1768,38386973868998523199995908),(1769,37782252628212986168188974),(1770,3837161484502867968005),(1771,722988418703555085364703068164),(1772,436884902143983641),(1773,161082346160172),(1774,68726725238869),(1775,1112492474403037348),(1776,3468379745757778083861),(1777,4501446958981254275122),(1778,33551491928951996283306028),(1779,2398315446753254703125),(1780,4612122914324849532953),(1781,486445391383273513),(1782,69827377856572),(1783,140213118581642789757407029574218696302598),(1784,162179173105668),(1785,572010485164728400),(1786,382843355748802585),(1787,4021845121114304888878),(1788,810742502202318997),(1789,32989308690468),(1790,572024229798355023),(1791,1013428127954239648),(1792,68725584339012),(1793,28413151353713248478363669),(1794,415979288739600017582222377001),(1795,309517654655811806194563448873),(1796,3837377684775725506565),(1797,69826370871355),(1798,572008835561693263),(1799,58334212999157808974389268),(1800,3542202755249762582604),(1801,831924723608170158328480210953),(1802,8302034753247350358161),(1803,3837206520499544596488),(1804,9335178535360133824705),(1805,490945691066671136),(1806,139103590605013),(1807,68726725271643),(1808,3468402264857574121497),(1809,1837537373954228256),(1810,1842020078028251140),(1811,68726724976693),(1812,13429788191944442781740),(1813,27203708975711765798461486),(1814,108307734503444),(1815,145689183371308),(1816,4575224926977527496780),(1817,314474250221097398578958753868),(1818,8302034753247149424800),(1819,4575224926977527496773),(1820,486445940602413104),(1821,563017031013433421),(1822,563010433540989008),(1823,123315045782163743333630029),(1824,1819524072808636460),(1825,463926292795531271),(1826,1012661249297576467108089462788),(1827,139104060448961),(1828,1841997539046645766),(1829,1013428677709955220),(1830,8301850077621323505812),(1831,58337349278952996511342677),(1832,554003234286264358),(1833,572014334193680422),(1834,4575080794195117850668),(1835,292763115857453076),(1836,468430992672546863),(1837,972886384317628497),(1838,7932861148003331915924),(1840,14610258207224705490976),(1841,391835709247488007),(1842,3837242549296160636935),(1843,98531291680769657035685929),(1844,252566972055261712116812529670),(1845,57180980633648),(1846,35738288857105),(1847,3136185196506557620230),(1848,28412966877247168307175428),(1849,9500898103172103200294135469250187886761919815684),(1850,3837377657284981858309),(1851,427889798859579414),(1852,170157468268197705247493073479826606825478),(1853,9408979023552627589310),(1854,1819487788455018533),(1855,468426593350836265),(1856,4612176961917619044372),(1857,123616465476733266517180420),(1858,563007133395296304),(1859,563007133730840624),(1860,31435871731119442756968455),(1861,122106193749516061940129836),(1863,238717721305751572),(1864,756661917842055193),(1865,441403896880578610),(1866,572025878461669447),(1867,15053115172981817532478),(1868,572025877991931983),(1869,33551012259561783989624890),(1870,4706088545150464891001834642219144),(1871,3837242545447534395399),(1872,12839492374438441771084),(1873,9445746396616225063057),(1874,98531217857769513719308294),(1875,31435797989182994966487072),(1876,17282012708760540060641942222846181380),(1877,3763563672035219521540),(1878,137997233012830),(1879,88859885123832280323784710),(1880,9408852908467262308502),(1881,1153061709319823535),(1882,626471413061253009550160543838),(1883,15101305038),(1884,1139536614907429057),(1885,468412298760101893),(1886,756688307261988949),(1887,68726724984891),(1888,307038147283241843596433334292),(1889,1319609671501783044),(1890,137997232955486),(1891,252569994591212212169598189574),(1892,37480242588286357860892692),(1893,1159772156797833466235783947336243416435589126),(1894,76472859994754359898800288),(1895,69825297104943),(1896,5922721126019523290836145675747332),(1897,25691629129781720025022470),(1898,66498041206646671684665368),(1899,631424986976103888759909777558),(1900,4612154448319340994631),(1901,314474250221092894978391728190),(1903,68726725025851),(1905,69825297096763),(1906,30831187487404843432730630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755658,get4 s2755658 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755658 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9250fc7e70ce9 0xbd417981db0a0a 0x12d4494800305b2 0x125426880470966) (w 0x1df474880b7118e 0x1d961b388728a0b 0x24a615b82ad0f0d 0x1f5a665c4310c4d)) (q (w 0xaaa67ec5230a36 0x362411442ab856a 0x1c8c3c382ab04fe 0xad619e8dfa8557) (w 0x3a82401c80310e5 0xaac1134d21882a 0x17741134dfb9572 0xd2c3f5825b0cea))) (q (q (w 0x1c8c3d28dfb068a 0x1fae36386748f4b 0x14140698e911da5 0x231c24a84d1008e) (w 0x3a360698be29cbf 0x231c24a84d1008e 0x33267488cc89d43 0x1972769ce5f0a0a)) (q (w 0xcc476a4edd8b6a 0x7c258851518a2 0x14143be8e911d42 0x397c46384950242) (w 0x164c25a43319da6 0x10bc36a45058966 0x33f46b084b10b27 0x19b43664c518e46)))) (q (q (q (w 0xe4c2d687e89cbf 0x165c3dd87c10672 0x113422a83c305e6 0x281400182d91176) (w 0x12542688047119a 0x12bc28e8517118e 0x304439d8dd48f83 0x19d44cb87e68fd3)) (q (w 0x7543d5834b0642 0xbcc17a87c50f86 0x233600182d90786 0x8a416b827f129d) (w 0x1fa40ec8e8f05ea 0x1f044668c110e76 0x12542688047095e 0x1f0628e8517118e))) (q (q (w 0x1fa626880471cdd 0x378425a48cd892a 0x16423e0c4950f82 0x34c07c8c11084e) (w 0x11c3e084b30962 0xcc4463849509a2 0x109c6af47c19d22 0x164407c8cdf089a)) (q (w 0x1f0428f84b30962 0x125446384d1008e 0x332405b47c18662 0x1f0440149978f82) (w 0xcc428f8515132e 0x1f0470248038efa 0x19446ba47c19006 0x1e2c15587d1137a))))) (q (q (q (q (w 0xb5c39687291bf6 0xbdc1de826505b2 0x76c25a87ff05ea 0x134446380471bc2) (w 0xaae74887c1092a 0xa4443f8d5310e1 0x2ce430a82bd10e6 0x3a4428a8e711cea)) (q (w 0x2dc3e085b10efa 0xc2c17e477d8556 0x12c41de8e709007 0x2dc3e08e910efa) (w 0x380a3bec4950556 0x3a443be87c18a3e 0x2de15580b70662 0x3a7a155c6b90845))) (q (q (w 0xf411443318082 0xcc619884d5008a 0xe641cd82bb0355 0x6ae0ea82ef1c82) (w 0x38c215dceb91095 0x10b456186670b12 0x12cc25a8c3b1cae 0x199a3bec2bd1cd6)) (q (w 0x2a5c2138997885e 0x38c42188e389993 0x21040dc8c809aa7 0x33326afc8790a8a) (w 0x1c344404ccd805a 0x357e2a78d5f10f2 0x354e73585011aa5 0x106a6afcd5f10fd)))) (q (q (q (w 0x2b0a4cbcac7132e 0xe7c2c68667085e 0x337c19881d505de 0x1df415e8e6b132e) (w 0xcc24cbc551092a 0x162c66f839f05de 0x39ac4cb84b11a82 0x265e24a877d057a)) (q (w 0x10bc561833f0731 0x39ac65286670dea 0x6ac1984dd5857a 0x106c3e9876919be) (w 0x12c42ad8dd5084e 0x1df44cb8d531abe 0x3a4424a82bd1cd6 0x2ae42f141ab816e))) (q (q (w 0x265e38988ac8efb 0x221a6afc5450b41 0x223a6eac70f0e1a 0x21ca4cbcdd5132e) (w 0x36641d74dd58e1e 0x21043b281b7135a 0x21cc55e87070c66 0x21ec34b89ad9baa)) (q (w 0x3a4443f854f1102 0x12d26ccc1ab016e 0xaec4244de19c6e 0x151427d8c828577) (w 0xaec2ab854f10f2 0x6ac2a78e9110e6 0x21fc6cc80b70aae 0x335c16c872c8357)))))) (q (q (q (q (q (w 0x12d43ff82f5077a 0x372215dc1db0966 0xef416c8d9988a6 0x125425a82f50576) (w 0xb5c6fd42bb83b6 0x142433a861b1b93 0x339c20d85ab186e 0xedc5f184d508a6)) (q (w 0xaec66f80f101f2 0x37ee24a81db0662 0x2d8c2808da90a51 0x1c8c3fb8dfb0962) (w 0xaec07c80f119be 0x12540d581db0662 0x14a20d5c0b71d22 0x106a6fdcb630a02))) (q (q (w 0xb646084e059cd6 0x158432085e69c73 0x25443ed87f9040e 0xf0a738c7d70f3a) (w 0x81c2f34e758f8a 0x1e341e187bb0b5a 0x19d473884591cea 0x75419e86c90fe6)) (q (w 0x147c71c82f505e6 0x12d461d84b30a46 0x1efc4944e39892a 0xf4022822b0786) (w 0xb5c54b845309aa 0xf0c3e187e69ce3 0x135422c80450bce 0x1b243f98a970cea)))) (q (q (q (w 0x147c71c8e7105e6 0x12d461d84b30a46 0x253c76546c9892a 0x19c416b834504fe) (w 0xbd417b8229045a 0x1b2400081d9002e 0x12cc25a8c3b0a46 0x10bc60846c9892a)) (q (w 0xbac33684af0da6 0x3e424a82ed0662 0x366467e42eb81e2 0x3e424a83310e46) (w 0xbac25886d381e2 0xbae364849505da 0x2e5436a842f1c09 0x1fce1a08b4b172e))) (q (q (w 0x339a4a7c2ef0da9 0x1354177833d0f4a 0x105420b8be318a2 0x1f145ac87f30786) (w 0x3c407c8cdf0e52 0x1b24257849505d6 0x19d435789288f4b 0xf0c3dd87bf0b5a)) (q (w 0xf4022822b0bce 0x356c229845909aa 0x2e542c9849501f2 0x1e9419882ef11d6) (w 0x1b2424a82eb095e 0x164e74880b70356 0x154436a842f152d 0xcc417785930aaa))))) (q (q (q (q (w 0x1b2407c84af0f4a 0x125474880b70356 0x114c09384d48b27 0x1c20d87550f4b) (w 0x3c407c849519be 0xe647208560800f 0x1f4c3ce87f9057a 0x1d5629185010a3e)) (q (w 0x1fce22784591949 0xf6c54647558eaa 0x1aac33a87db0412 0x33f43ce87f90ac2) (w 0x148c280851f092a 0x1e1c1bd8348951b 0x19d43ed87b10eba 0x179c32e82ad0d8a))) (q (q (w 0x135401e80450456 0x114c22784590aba 0xbbc0038755151a 0x140429186d303aa) (w 0x3c417585930962 0x6ac05b8e910d92 0x18946e442eb892a 0x339c2d58c370cea)) (q (w 0x2f8c20c850909aa 0xaec07c80f1000e 0xbac0ed85f10662 0x6ac05b8e91092a) (w 0xaee2aa88788357 0xbae3f9842d1ab5 0xd263778635143d 0x2dc61d8e3305d5)))) (q (q (q (w 0x125425984b5085a 0x1147618dd685d7 0x422984d5007a 0x12d461d8ec086f7) (w 0x21fa2c9c0b7092a 0xbac2c988650dfe 0x2dc24a84b30a2a 0xaf467f42eb8356)) (q (w 0x220435b89ad0b27 0x16242c588650d36 0x21fc2a784950966 0x2dc74882eb0aae) (w 0x353443942eb8356 0x21bc66446c990ca 0x1b4c6a984b08da7 0x7c54b46ef857a))) (q (q (w 0x1d5634485c88dff 0x15742ad84950ddd 0x3ac36446ef9796 0x2dc748887f0dde) (w 0x1b4a364c2eb0356 0x1b4e2a88555057a 0x162c44086b70b25 0x125436984b10b12)) (q (w 0x164e432869b0aae 0xd840db870f0759 0x21cc440830b157a 0x155c43285931082) (w 0x3a4417586c910fe 0x352a175c1ab016e 0xeb22c9c6a30c8e 0x1b2618581d1147a))))))) (q (q (q (q (q (q (w 0x199a369c62b03f9 0x1f3c1f046ef857a 0x21c4194886c935b 0x7c6b2432990ce) (w 0x2a3612f8adc943f 0x1e041a38249168e 0xf843e487d10f46 0x7a23d1cda709aa)) (q (w 0x3ec12f874b0ee2 0x1abc3d180050662 0x1bfc2178d630daa 0x6ac110849505d6) (w 0x87405b85510aaa 0x7a23d1c01f095e 0x32bc1754add84c2 0x1e8e10e84950f46))) (q (q (w 0x16b433a831d0f11 0x2e5456e876b0ee2 0xbac37f85091c3e 0xdec1988005003e) (w 0x125410e80b70356 0x1eec2d686748f13 0x14246b083c301ae 0xbac05b84950dfe)) (q (w 0x2f2e3c4801f043a 0x1e245e58e8d1ced 0x874110801f016e 0xf46eb4789892a) (w 0x399c5e5c4d5008a 0x1352628c3311ad2 0x1f346288e8d07c2 0x15843fc87fb0eda)))) (q (q (q (w 0x105420b842f1382 0x2dc11084950f12 0x12bc10e82eb0356 0xc2c4204789803e) (w 0x1e8e3d187888f9b 0x1e6c3b884531795 0x407d87470e96 0x114c6da47fb800a)) (q (w 0x1e925e5ce8d09aa 0x1de43bf879d0e56 0xc009801d1d5e 0x148c3d2c7fb1796) (w 0xbac3d184b10a02 0x2dc11081ab092a 0x191c4f647a3843a 0x1c441c48707075a))) (q (q (w 0xec414b89ec9797 0x1c4418581d10d92 0x314634f83328d93 0xcc474487711ad1) (w 0x125407d8d650e96 0x1d2e10e82210356 0x1bfc213842f1c0d 0x6ac24a851f195e)) (q (w 0x87405b85510aaa 0x21223b8c21d05d6 0x1352664c1b7037e 0x1054229837b1d1a) (w 0x1c1c151819c86f7 0x28f4364870699ff 0x21e442087110386 0x1b2643987cd1102))))) (q (q (q (q (w 0x31dc0074a3d90ca 0x7ec56082d3052a 0xeac16f82e103ee 0xdcc1af833305fa) (w 0x32b434f88791912 0x1f34664884105a7 0x12c428a886510e6 0x15743558d630dfe)) (q (w 0x88424a8a3d0ab6 0x87405b854f0356 0xbac3b887a301d6 0x4344204771843a) (w 0x6ac11088650d92 0x342c10e80b70a9e 0x1c4461746c98ee2 0x87436482ea8f47))) (q (q (w 0x19d43ed8cfc8d93 0x43419982d305aa 0x14543558cad0d3e 0x332410e87cd1082) (w 0x88424a88e710ca 0x21cc3b8854f0356 0x2dc364855d0aae 0xb4e10e82eb043a)) (q (w 0x1f1c364c2071ccd 0x135439987310f06 0x89c1168e8d00d2 0x1b2411547338662) (w 0x14069806909aa 0x1c9c39b874d01f6 0x7a43b587730f8e 0x69c1a183970e66)))) (q (q (q (w 0x109c21785990daa 0x15540d582210dfe 0x147c5a580b70aa2 0x32bc00f82d3043a) (w 0x81c11346c9892a 0x1b541a1878303d2 0x1ff4217876d172e 0x1e242b08d5b0ff2)) (q (w 0x2d2c36481ab016e 0x87416984b1003e 0xaa411341e9892a 0x17743ba878d15ba) (w 0x35ec26a8675173e 0x142470f80d301ae 0x1e240f4874b082e 0x2d2c36481ab016e))) (q (q (w 0x87416984b1003e 0x12c400f837b092a 0x6ac05b8221092a 0x114c6ad41e9843a) (w 0x12546d3837b89aa 0x140436482210356 0x32f4291821d016e 0x7a428085230ff6)) (q (w 0x8840d580b7092a 0x39020f4c2d3043a 0x19d42ec89311396 0x1d2c6d380d709aa) (w 0x1e942ae87d30ff6 0x6ac2ad86ab1ac6 0x2dc11081e9092a 0xb4c65e821d05a6)))))) (q (q (q (q (q (w 0x30ec3f98d5a83d3 0x12cc2918d0b016e 0x874169849503d2 0x7a475d84b48bbb) (w 0x2a5a169c49505a6 0x12d416985dd0aba 0x12cc29180b71876 0xbac10e849503d2)) (q (w 0xf426a41e9843a 0x290c36a42d38456 0x99a175c6171556 0xd1a2eec9c105ba) (w 0x351c4a846c99b96 0x16ec31286ff9222 0x19d435786c90daa 0x35c26a8db50b56))) (q (q (w 0x1eac07d800501a6 0xedc6d4841b0e92 0x15542a88caf077a 0x2dc11081ab092a) (w 0x351a399c1e9043a 0x1bfc6da474b9222 0xcc46d384d508a6 0x1b5435785bb0c4a)) (q (w 0x6ac05b8b950da2 0xef42f8821d0442 0x1bfe0f484950962 0x35923b8c6af0d91) (w 0x16cc198867501ae 0x1e262848e1f0b76 0x16ec3d487710d99 0x3ec198874d0b6e)))) (q (q (q (w 0x114c26a80d31d1a 0x88437f87891ab6 0x1ccc10e80b70356 0x125425883bd0be2) (w 0x35c33a473383d2 0x27043a785b301f6 0xef439986ab16b2 0x6ac05b84950962)) (q (w 0x239c0f4821d0442 0x1cce2808d5a8b67 0x16cc2578bf703d1 0xdee069837a8ee3) (w 0x148c05b8501092a 0x1e9610e85b30a3e 0x1e6c22784591db9 0x170c3d280fb0e8e))) (q (q (w 0x1dc43658b390b7a 0x7a429180b70a02 0x12bc10e82210356 0xa1c49847718b66) (w 0x100411387a58512 0x16ac6da47cd8d56 0x34c06b84d50cea 0x3aba3edc6ab000a)) (q (w 0x4c00e8e090b56 0x1f6c3f9c0fb0002 0x15745ac87810e9e 0x2dc28084950ee2) (w 0x8840d581e90a46 0x1e2a3a7c5b3043a 0x189433a82db0e96 0x18962d585bf0d8a))))) (q (q (q (q (w 0x21ca362c6c504cd 0xd7c1d6474b9c1e 0x8746ad80b68ee3 0x148c05b85010e96) (w 0x8742d9851f0e9e 0x1b3c2dd86248e97 0xb6c06e86c909aa 0x89a364c5ab0cea)) (q (w 0x3abc1088069057e 0x37433a85b70f9a 0x143648db509aa 0xb72364c7d30d56) (w 0x16ec33a86cf063a 0x1b2439683310b6e 0x2d643c087390f56 0xef43a5855d0d56))) (q (q (w 0x1404291874f096a 0x6ac05b84950b66 0xb760f4821d0442 0x8ac1468c6b00d1) (w 0x1e3400282071482 0x2e5c1a180fb1ce6 0xef437f87350e92 0x36a420d87d31696)) (q (w 0x154428f8caf1a16 0x6ac05b84950aaa 0x8740f485f10442 0x114c10282d28b67) (w 0x1d343cd8727172e 0x81607d8d650e8e 0xdec35582671381 0xd0c3c4820501ae)))) (q (q (q (w 0x12c45a586ff077a 0x2dc110849511ce 0x8740f485f10356 0x116471e42058b66) (w 0x17c405b8733089e 0xb7410285b3043a 0x2e042de426783d2 0x1fca169c5ab0c4a)) (q (w 0x36d21bdc7490ef6 0x16ce00287d30c4a 0x3743628dd30d9d 0x1aac3e685b309aa) (w 0x3743208e688b67 0x390433a86f905b6 0x12542d981d70b6e 0x17c42ae87d30d56))) (q (q (w 0x87405b850103d2 0xb4c6da42db800a 0x12d406980d709aa 0x1f4c24a800505b6) (w 0x14040f485f10aba 0xb7405b8267040a 0xcec3c242d3843a 0x16dc2dd86750d9e)) (q (w 0x12d41de87230662 0x1aac3eb82d306f6 0x81428082670aba 0x8840d580b7092a) (w 0x87416e81e90be2 0x99e33686ce840b 0x21941b6870f1565 0x21cc55e887f162a)))))))) (q (q (q (q (q (q (q (w 0x220442088650616 0xb4e439854f0aae 0x21cc43f8d4d10c9 0x125425980eb05a6) (w 0x87405b82210356 0xb4e0f482050b62 0x22ac45c8bcb1169 0x1454148886485b7)) (q (w 0x16c410e81ab0442 0x18ba148c2d303d2 0x61c37484471b36 0x220435b836d05a7) (w 0x1ad433a42dd8d36 0x35c15e8db50b56 0x1f4c7468a1f09aa 0x16cc00280fa8b67))) (q (q (w 0xef41db8da90e92 0x6ac24a84b30962 0x155410281e90442 0x87405b85510aae) (w 0x6bc16e45b38522 0x14544328841021a 0x6ac110887f0b66 0x155c10281e90b62)) (q (w 0x21fa16ec21d016e 0x123431745b3840a 0x1adc220859d0dc2 0x108a220c69b0e1a) (w 0x13ec0dc862597ce 0x110429885410d6b 0x13ec440870d0883 0x153c11088791082)))) (q (q (q (w 0x87416e85b1016e 0x6ac43285b303d2 0x2a9c42445b3843a 0x21fc1c785b1107e) (w 0x125414884b301d6 0x6ac10282dd03d2 0x3292364c21d0442 0x167c1f084770c6a)) (q (w 0x14069854509aa 0x6ac110849506f6 0x1f2c2ae81e90a9e 0x13ec10e80b70372) (w 0x12c41db855d0fae 0x12cc2d9887f0ab6 0x8140f484950522 0x21e4364821d016e))) (q (q (w 0x10c437741ab85ba 0x7a4718872f0443 0x6ac28082dd040a 0x16cc10e80b70aba) (w 0x1a6c16940b78522 0x167a0d5c36d0d6e 0x13ec6af41e999ca 0x2072102c70d0372)) (q (w 0x3a0c20d42918876 0x12cc25880ef076e 0x792169c49517b6 0x185c59a86d504be) (w 0x1f5c3b7887f05bb 0x12545ed84b1076e 0x15442aa82e7016e 0x27b41d6437b9082))))) (q (q (q (q (w 0x1c441c487708b67 0x21fa364c1b50612 0x23dc16d46ff9c7a 0x113c22c86fe85b7) (w 0x125425883b71ab6 0x1dfc126820a8dff 0x178c1ed87290f32 0x16ac33a85ab11fe)) (q (w 0x1c4450688aa8e5f 0x2232399cabd0e0e 0x1cbc3198733141a 0x19d45ed84b301ae) (w 0x35e2d580b7092a 0x1cbe1d682c513d9 0xb6a06bc2e701ad 0x35c506888d0612))) (q (q (w 0x22042a786ff0a12 0x35e1bd8ebd1082 0xe24388872f0761 0x21046bb88e685b7) (w 0x214206bc0d706f7 0x3a37fc8711852 0x359c095812f16de 0x253c16e472f836e)) (q (w 0x21fc16ec617166a 0xef41db8da90ede 0x239c05b84950962 0x1ce63d1885a8e67) (w 0x387c6ad844f1589 0x285c45547478c2e 0x1ce425883b70e8e 0x33242a780b7092a)))) (q (q (q (w 0x3ac06b813b0e66 0x17c62f887468e73 0x1d2e05b830f10c2 0x1ccc3a5873911cd) (w 0x1dbc16e473381ae 0x342c1de83b71b52 0xb7605b8495195e 0x1ccc44685f1111a)) (q (w 0xc3c0758a168be3 0x22b447380b710c6 0x22e444781b705ba 0x2a5a06bc0d70be2) (w 0xa1459742dd95ce 0x2a64743865d168e 0xb742c6801f152e 0x7c2a8855505ce))) (q (q (w 0x30322f8c495195e 0x322c45847338d3e 0x12cc75e80eb0be2 0x229a2f8c0d7092a) (w 0xc240d982db1916 0x22ca16dcebd01d6 0xb6c39cc0eb1916 0x239c2f88ebd01ae)) (q (w 0xb2c1c142db86f6 0x2a5a2f8c3ad0766 0x21523a5c01f1d0e 0x174c678474d816e) (w 0xcd4090812f0d0e 0x27240b581990336 0xb1416882cb1282 0xe240e1830f0756)))))) (q (q (q (q (q (w 0x6a22e9c495066b 0x106c4a887690562 0x1b545a386af085e 0x7c16e874b0da2) (w 0xcdc43f84950962 0x15542a8813b0ba6 0x35c16d874d0a9e 0x114c68f84d48353)) (q (w 0x1b54284842f1ab6 0xcdc18784b10da2 0xcd624a854f066a 0x153c19a87a31155) (w 0x3ac0d481c3061e 0x27320d4c2db0e9a 0x154438a874b054e 0x12c418785870aaa))) (q (q (w 0x35c16d874d1172 0x201206bc4950352 0x285a19aca6f066e 0x6a406b88ad03a2) (w 0xb6c3a6830f01d6 0xcd417e40d791ce 0x221a0d4c1f10d3e 0x21ca16dc983142e)) (q (w 0x1d944e840d781ae 0xca219ac70f157a 0x210419a830905a6 0x3dc42042d39d7a) (w 0x154447382d30653 0xb4e2a780d70aaa 0x21a219ac70f185d 0xcd2284c0eb0632)))) (q (q (q (w 0x153c28483358612 0x2122284c5b11d7a 0x3ac28480f70632 0x125416984b30b62) (w 0x25041d542d381ae 0xb7c0d988fb0633 0x3ac17e830103d6 0x1a6c1b088e70612)) (q (w 0x35c24a82d30dfe 0x185461342d39d7a 0x6cc3718707075e 0x21ac34b83670712) (w 0x153c42080f7066a 0x239c38786b71d7a 0x12ca19ac0d705a6 0xb4c19a86ff0e72))) (q (q (w 0x2502169c4951d7a 0x6dc4ab85f106aa 0x142618783358e1e 0xe0c2e9c9410761) (w 0x17c41b283550dc7 0x14243a646ff8e1e 0x3a06bc0d705a6 0xbf4170812f03de)) (q (w 0x91a169c3011ace 0x1ce61878d0f03da 0x257c66986bb19e9 0x3b34162836b1282) (w 0x22023a5c69b06c2 0x95206bc87301ae 0x19dc49e474f871a 0x1e1619488648ee3))))) (q (q (q (q (w 0xda3c4cb4f19b5 0x1f360f787a38126 0x1b523edc5bb03cd 0x219443f87f38682) (w 0x1cb402084d48ff3 0x6940778e250292 0x106c42087fb892a 0x12c400f85510aaa)) (q (w 0x6a44254805892a 0xedc2138aeb109e 0x12c40758805076a 0x1d3406b88e7092a) (w 0x3ac17582dc9163 0x239c24a84b1003e 0x1f3400748f790fe 0x20ac095812f0106))) (q (q (w 0x23dc0cf81a71ace 0x12c41da88e701d6 0x35c2a88555092a 0x21ea3e6c8b10e9a) (w 0x1cca0d4c87f0352 0xbc2399c1f10c22 0x1b440f388b18cda 0x1fe41a086170c3e)) (q (w 0x36a43b7886510fe 0x1254258801f11ef 0x255e21787f8927b 0x12c447387cd127a) (w 0x1f3605b80d7092a 0x20142138aeb1081 0x125425880b712ca 0x23da402c0d711ce)))) (q (q (q (w 0x1254258801f016e 0x255c06b880511ce 0x35c24a84b1100a 0x109c20d47cd8f9a) (w 0x12c400f8aeb0ff6 0x359a402c8e7092a 0x69c41d48f7835e 0x6a617581a8927b)) (q (w 0x12c41da88e701d6 0xbae43f8ebd092a 0x21524b2ca6f18c9 0x239c07580b70352) (w 0x260e24a84b1076a 0x22ac4e8c1b9142d 0x2dc175898310c2 0xbae47380eb0f9a))) (q (q (w 0x38943e287470785 0x7c6ad845309aa 0x21043e684950962 0x1a7c517498391ce) (w 0xcdc30b887b03e2 0x260c70f8b950c2a 0x12c41da88e701d6 0x2dc4b38ebd092a)) (q (w 0x173a175c2eb05ce 0xcdc4c1c3050d22 0x21540f8869f0c22 0xedc217887b0daa) (w 0x239c07580b705d6 0xbae24a84b1076a 0x32724f6c0870819 0xbac43f4a1f8c1a))))))) (q (q (q (q (q (q (w 0x1784306887c85d7 0x21ec22984590b9a 0xbc40e985bb1ab6 0x1b445ca866d0cd2) (w 0x21943fc83410c2a 0xed43e680b710aa 0x125406b82eb0962 0x35c17584b112ae)) (q (w 0x13ec69542eb892a 0xce419f878a8f9b 0xbae175887e8ff3 0x255e42480f710d1) (w 0x79a517c8b10da1 0x15444024a3d9d86 0x264c17548058aaa 0x220406b8841100a))) (q (q (w 0x290e3148422900b 0x359a4c1c6111305 0x6bc06888c311da 0x4ec17380fb06da) (w 0x12c400f830d01d6 0x1d243a6849511ce 0x201417583b71b52 0x312207dc4950962)) (q (w 0x1d3443d874986da 0xbac47380eb01f6 0x13ec22040fb900a 0x2dc431885b0e1a) (w 0x3ec40282eb0a9e 0xdb40d782d28883 0xbac075830d0d36 0x239c40285b10882)))) (q (q (q (w 0x1a1c1c68aba85a7 0x1a6c624830306b2 0xe2c67f444183e2 0x2a6654e82550d46) (w 0x1c1a54ec38d1881 0x317442d4aa7871a 0x1742559c0b710c6 0x31242208a6f0dba)) (q (w 0x1106186869b03e2 0xc3422089d1114d 0x22cc0f889648883 0x153c559830d0882) (w 0x12c41da80eb0d36 0x125407d82d30966 0x168a07dc80505d6 0x2a9c1ad42d3836a))) (q (q (w 0xdee07d837a8883 0x1ba404a80970c5d 0x34dc26a4805830e 0x233a0a7c121029e) (w 0x35c2467c48b07ca 0x108a4b2c6a3071a 0x20144e8c54d0a72 0x2016680882b119e)) (q (w 0x5a412a8099001d 0x29be0c3818102d6 0x19144d186d91009 0x29bc2a685390846) (w 0x21f4351896506b6 0x1c04480391c86 0x3ac2a785b1076e 0x154435b813b076a))))) (q (q (q (q (w 0x1b660d780b710aa 0x294211848b0199 0x5b4333800f054e 0x111c049861502d2) (w 0x6bc0c386e90302 0x1c2c1c6835a888f 0x1102402c6b70d06 0x18cc40285c90dba)) (q (w 0x184454b842f0cba 0x1d3a220c697076a 0x1a0c0f6870b06e2 0x9521b8c5c90b9a) (w 0x1c1c3a7c38d0716 0x18cc1b886db0c56 0x2a5c223842f0cba 0x20ac04186110882))) (q (q (w 0x153c16e8d010b1a 0x12c400f83b501d6 0x155435b84950966 0x1a5c05b88550aa2) (w 0x12cc43286d910f6 0x3ec1bd84950962 0x21e206bc0d705d6 0xbac1bd854f040a)) (q (w 0x81442d40d781ae 0x1f340a78a1681f7 0x2a62102c0890c22 0x35c44042dd953a) (w 0x1e1ed800681af 0x2104175c0f50ff5 0x145443f890d10e6 0x35c2aa8d410a3e)))) (q (q (q (w 0x6ac624885486e3 0x3ac0d7836d06f7 0x145405b837110fe 0x21021b8c0d70a3e) (w 0x154012444194c6 0xe34519819b052a 0xdc4f781770126 0x3c03e81ef1186)) (q (w 0x6bc6b3812b025e 0x96430830d021a 0xdb408681af06f5 0x12d41da8441004a) (w 0x153c05b849506e2 0x9606b851f0a2a 0x3af443c86c910e5 0x20ac04b842280ab))) (q (q (w 0x61c0b6808b017e 0x1d1c3f3408b8302 0xdfc2f3824b1cf2 0xe6c1cf82810416) (w 0x1dfc3da808b066e 0x4fc09281b50e52 0x210443c80f5027a 0x113c2258515016e)) (q (w 0x34c075845908b6 0x14046ad845319aa 0x15602a80d70a46 0x26e007809b0845) (w 0x18540f886110b99 0x113c3a3865d10f6 0x15425a83b508b2 0x3af428084951ab6)))))) (q (q (q (q (q (w 0x197a02ac0d70a46 0x15443f41778d96 0x285a02ac0251326 0x39344554295821a) (w 0x1d240d5437190c2 0x12d4075837101f6 0x12546ad8523085a 0x140428a854f016e)) (q (w 0x15401281af01ae 0xdc66b3885a81f7 0x9d40b684fb03d1 0x48428a854f04eb) (w 0x4341b8845319aa 0x335409081af016e 0x9406b80fb08a6 0x7c450f402580aa))) (q (q (w 0xd8c37140558d3e 0x3ee38885f106a6 0x31a1a9c2c7018d 0x9443243638156) (w 0xdc602f8148804b 0xdee06b851f10f1 0x9417387850881 0x140415d8e308883)) (q (w 0x255c24a84b5085a 0x9417380d70882 0xd6c53742bb86f6 0x340453b882a8883) (w 0x21ec26a86970242 0x259443e8e4307b6 0x1adc28488730882 0x125443f8855035e)))) (q (q (q (w 0xdfa364c039016e 0xe7c332831b051a 0x337a36cc2c11046 0x15546a080eb0d92) (w 0x1454012837b0576 0x33ba371c54f01ae 0x1c8c16c82f30672 0x1d1e25a83bd0b56)) (q (w 0xe6c17982d706fd 0x18e434b8447066e 0x12543a38d7910f6 0x35c28087d70a2a) (w 0x2dc42a808310fe 0x1d260b58254888f 0xd6c0c38181012a 0x111c43e89650ff7))) (q (q (w 0x1b6441586b7035e 0x21cc2a785150dc6 0x21fc05b88550a12 0x16242c587b706f6) (w 0xaec2aa8d410a3a 0x31a223c0d7004a 0x5cc1c68255059a 0x2940cb819d02d6)) (q (w 0x3fc085800f025e 0x1b644158083088e 0x1edc2c585890a9e 0x21542848873035e) (w 0x35041bd887f016e 0x20e06b82bb0aaa 0x20c01c8c1d0d91 0xaec1bd85150a9e))))) (q (q (q (q (w 0x12d2041c87901ae 0x1584216880119be 0x21ca0b9c5011ab6 0x6d407d42bb98ce) (w 0x135409082ba86f7 0x356c2298515092a 0x161c06b85010a46 0x1dac0f342bb8106)) (q (w 0x1b3c38e85bb04c2 0xbcc17b866d0042 0x3dc09281231bea 0x33544208447816e) (w 0x356c22982bb0682 0x20c2c380250a02 0xd2a15dc0d70a46 0x6b416b80c104b6))) (q (q (w 0xbd417b87ab0ed2 0x8400d87f70296 0x113c22d8d21002e 0x27fc0008173096a) (w 0x9406b849501ee 0xa3a00dc0830b0e 0xcfc3bb8727041e 0xb5c2f083970726)) (q (w 0x114c22d84590fda 0x52c17a87b905ee 0x840008e310a52 0x6c4ff842d002e) (w 0xaec42080f7096a 0x35c28080b7092a 0x6e0418587004a 0x5ce42a80fb10e5)))) (q (q (q (w 0x3312107c91d035e 0x2dc10742bb925e 0x116e041801b041f 0x1732284c0eb0f99) (w 0x16ec43e887b0c16 0x74c36785e10c2a 0xbdc1da866d0ce2 0x48428484b505e6)) (q (w 0x356c229845909aa 0x6e42c38501092a 0x2dc42a80830036 0x941a080d70a46) (w 0x1c34640402588b6 0x14542a7802510fe 0x35c041801b0372 0x9627d8e148037))) (q (q (w 0x20e43986ff10fd 0xa5200dc01b1101 0x5ac18c40d7838a 0xc661848872852b) (w 0x7c0238e2117c5 0x34c25884d10b2a 0x116e24a88c711ce 0x145443f890d10e5)) (q (w 0x142622d88650a3e 0x12d218cc31910c9 0x12541758e250f4e 0x165c2268d4085d7) (w 0x21040d282eb85d6 0x116c28488c709a2 0x210222dc01b092a 0x165a284c4951852))))))))) (q (q (q (q (q (q (q (q (w 0x38946ac87d10ca2 0x4940cf814b002e 0x20c24a84d10ac3 0x210407b88c7096a) (w 0x147c28b8ebd092a 0x6c22d85090a3a 0x13442b0891e8107 0xf546a24561892a)) (q (w 0xebc34b823b0472 0x21fc1b3870f1206 0x17472d4239957a 0x222a11dc14b0b2e) (w 0x245c30783bd1ab2 0x68c41643d5892a 0x103c02e80870296 0xf5c2b0823907aa))) (q (q (w 0x49425a84d1076a 0x20c48f88c701ee 0x145428b851f0a3a 0x6c05b84950a12) (w 0x12b426584fd1d7a 0x239a041c45b0b0e 0x125426880471cde 0xbac6144239918e)) (q (w 0x231c2688841034a 0x6c24a845b0106 0xbae33f8a5a8107 0xf5624a8e030965) (w 0x11ac380445b8276 0x3472284c3f508d2 0x239c0758595033e 0x247c46381210e9a)))) (q (q (q (w 0x21fa2b0c13b016e 0x215409d891f066a 0x158428f8873016e 0x24fa19ac01b0106) (w 0x8e41ea4561835e 0xf56242882a8473 0x24fc0cf81c10b2e 0x19fe42a812110ca)) (q (w 0x1b2610980af00b5 0x20c00d867f118d 0x1d1c43d467f816e 0x11342068db50c22) (w 0xf5c2cb8e6108ee 0x125425a83b509a2 0x1f5c3a38a048db3 0xe5c33284551b6a))) (q (q (w 0x145c023858f19da 0x1b8e25a851d0a3e 0x233437180890db1 0x11c28e851f0a2e) (w 0x19fc24a84d1118e 0x1d34041813b0472 0x5ca041c01b066a 0x5ce43c88730396)) (q (w 0x5ca11cc01b118d 0x3af418c8083016e 0xe2454e85b282e7 0x74438881210aea) (w 0x216c42b8853118e 0xaea19ac0b70eae 0x221c11c81210372 0xcd405b87571c9e))))) (q (q (q (q (w 0x8e600d808302e6 0x25fc43380fb10d1 0x5cc3ab83350472 0x3ee041801b016e) (w 0x6a20b9c99310fd 0x239c0758ebd0d86 0x5cc24a84b1076a 0xabc73c41a98106)) (q (w 0x197433287e70c3e 0x106c22684551c7a 0x3d471287291ab2 0x48c24a84d1008e) (w 0x194476c4239918e 0x38946ac87d10836 0x13444638047077a 0x1ccc43d42bb892a))) (q (q (w 0x8e425a83b50576 0xcd624a8ebd1082 0x17344d5843b0819 0x3c0f8861100ee) (w 0xaec082811710f6 0x13441eb8ebd1082 0x3ac25a83b50d86 0x148c28d8335092a)) (q (w 0x20c00d81a902e6 0x142a0d4c86501f6 0x3a1c11c43358d5a 0x388461c8787055e) (w 0x1c8c3ae8163066a 0x2d2c268804701ea 0x125446381230966 0x12444f643359082)))) (q (q (q (w 0x18440a581a11056 0xed415d887b0e76 0x148c28d8239096a 0x11c1eb8ebd066a) (w 0x2104091849509a2 0xc4c43c8173118e 0xe3c041801b0352 0x158442d40fb81f6)) (q (w 0x4342ba827482e7 0x48405b8173035e 0x219422d8515118e 0x3ee00d808301f6) (w 0x14120b9c341088d 0x20c43c41a98042 0x8e609d8e6e8107 0x8436785bb0a09))) (q (q (w 0xbdc25a866d05b2 0x8e413ac49505e6 0x3ac211cc0470682 0x12cc28a8873157a) (w 0x125400d88c70242 0xaee07d80830652 0xd040b98e6f04e9 0x3dc7374173808e)) (q (w 0x134419ac04704eb 0x6c463849508b7 0x18545a145b381f6 0x11dc24886e71056) (w 0x6d416e85a306de 0x21fc2ba870d0242 0x12cc28a84d102e6 0xaec2d988c7092a)))))) (q (q (q (q (q (w 0x5ce00d80fb0106 0x83e0b9820f0105 0x168453885670d69 0xcdc43f870d09f6) (w 0x12d428a813b19da 0x6bc02384950966 0x6c46384d10472 0x12542d9808302e6)) (q (w 0x6e44080fb041e 0x20e1ad8a5f04a9 0x1f04430869b17c1 0x1fc03a800f05c2) (w 0x231c09081b702aa 0x214c75e8e910aae 0x301207dc0eb016e 0x13ec0ac8bef1816))) (q (q (w 0x3ac07d885b03a2 0x3ee05b88531d7a 0xccc03f80751801 0x1a6c08681c302aa) (w 0x342c46388610242 0x5ce05b8ebd0aae 0xbf40c381f7013d 0x1234086835f195a)) (q (w 0x12cc28a8b19004a 0x74427d8bef092a 0x4845f6420f9d7a 0x2fbc107854f118e) (w 0x5cc42d81d109f6 0x2dc4298ebd01f6 0x2dc75e88570eae 0x113420d40fb8036)))) (q (q (q (w 0x165c4ec8d811c4a 0x5ce2ab813d01ea 0x273a107c5570f81 0x1bc1d58825033e) (w 0x23ec057821300b6 0x7bc4a08255001e 0xbf416f82e103d6 0x213c34d83610602)) (q (w 0x20fc421892b041e 0x3ec05b80eb02e6 0xf5c2ab88c70242 0x2be24a801b1362) (w 0xb7c30789df0bdd 0x1a6c180887d0d22 0x7ac1de8d5910fe 0x314c17e877110f6))) (q (q (w 0x2104439849506be 0x21f46f7887a841f 0x84e207860f0c22 0x230c082800f00ee) (w 0xd7c1da84951082 0x161c27e820f10e6 0x11c1eb84ad0996 0x342c2ab88c71362)) (q (w 0x12cc28b84b5085a 0xc6400d8495015e 0x3232057c86501f6 0x21ec0b48a0d0a2a) (w 0xd7c4618c53001e 0x1c8c01c80eb10f2 0x358c2ae855b0fae 0x1aac42080f501de))))) (q (q (q (q (w 0x83e00d80af01f6 0x21ca11cce2516b1 0x12bc529420f841e 0xbf442581d3141a) (w 0x1aac1af80eb18a6 0xa5647d82948577 0xd7c17e818103d6 0x1254259851501f6)) (q (w 0x14c0cc42dd8366 0x14e14a88fb0336 0xdcc64488d310f9 0x3c02982cb0756) (w 0x41408b835f0a9e 0xb7400d81b301f6 0x602107c873041e 0x83c43242dd852a))) (q (q (w 0x27a107c0fb0632 0x5f41d5844505a2 0xb7614a88fb05ba 0xcce17e81eb03de) (w 0x1d2a222c1bf10f1 0x2fc443f45b38e26 0x21e42d9887e8cff 0x2bc10785b38366)) (q (w 0xc64432887301f6 0x33f4688420f81f6 0xaec07a87230f62 0x231c02380d30612) (w 0x134435586f708aa 0x19fa15dc4950036 0x3ac43c83090366 0x3ec10780af0576)))) (q (q (q (w 0x19d42ec87e68577 0x3b8c75f83230d8a 0x3a6a18cc6ab0dee 0x125426886f708aa) (w 0x1bdc22a87d30632 0x148c28d84b509a2 0x125435588c511ce 0x2bc2d9467f8036)) (q (w 0xaec33f80fb0612 0x2be4328873041e 0x334c3088941048d 0x434397420f83e2) (w 0x2dc057875701f6 0x16ce0398d728577 0x43400d855705b5 0x2dc3ab80fb0576))) (q (q (w 0x1d5c50b42bb815e 0x25fc07d8869016e 0xaec00d8557015e 0x19fe16588fa85b7) (w 0x240235acd270766 0x3c039812f09f6 0x21a416d810b01fe 0x3ec00d85570576)) (q (w 0xaee05780b70eae 0x3ec46381210ac1 0x3472057c2bb015e 0x2bc43240fb97f6) (w 0x12bc1de8e44815f 0x21e215dc0b7092a 0x158600d82db8aae 0x1b1607780f50e59))))))) (q (q (q (q (q (q (w 0x156c47382bb0f2d 0x1aac6b1849516b2 0x2d2c2ee46d98036 0x3bc07a84af152e) (w 0x2d642ae855b0db2 0x1aac0578d63092a 0x2da441545dd8036 0x145402081490342)) (q (w 0x177425a84b10d8a 0x1b0c2a7838f0dda 0x6d424a84d516b2 0x1584420801b015e) (w 0x122432484748bbb 0x21f4220809b0166 0x12543628e830072 0x6d407a80ef07ae))) (q (q (w 0x7c44c146e38a8a 0x1bfe1da83b710f6 0x1cbe01c8adf07c1 0x122423a82a10339) (w 0x110404d81390166 0x12c466b84290e5e 0x1b8c3e8841b0dfe 0x6040c3816d02d2)) (q (w 0x132c0da854506da 0x15742ad854f092a 0x1a6c00d884107ae 0x10b415d841a8137) (w 0x26c47384b51502 0x6c26a855d0ab6 0x26e43f8841092a 0x26a059c259073d)))) (q (q (q (w 0x15843a680af0bba 0x16bc66d887c8137 0x7c430885cf0b52 0xed41de887b0d3e) (w 0x8e43c086c5096a 0x6c05b849516b2 0x354a11cc125099e 0x7966fd81e504b2)) (q (w 0xc1432e82d50691 0x10a40f2887b03e2 0x21fc34d84b10862 0x1fdc20d876b0dfe) (w 0x1b141b6871d0e52 0x21fc34d884101ea 0x7946f088e683cb 0x210409181250472))) (q (q (w 0x155c3a680b7092a 0x26c00d855d0ab6 0x125436c84b48137 0x38c407588410472) (w 0x156c473842d0aae 0x125407584b50aba 0x1d34057809b0036 0x79631e86f88137)) (q (w 0xc3411cca1710f1 0x1d3400d8557035e 0x6e411c42a18136 0x43415042d590f2) (w 0x48447b409b8136 0x1d4c67e8b908543 0x1aac462812706ee 0x1254268804716da))))) (q (q (q (q (w 0x231a093c01b118e 0xa8604d874d0542 0xddc378820b1481 0xa8608682a08693) (w 0x146c20d80f51c49 0x12c43558d63024e 0x231c24a84b501a6 0x134449284550036)) (q (w 0x2b7a093c01b092a 0x14a467384310852 0x1f443fb8ae51a42 0x210407a86c50f32) (w 0x13440238b6d092a 0x12d406984b10542 0x49c00d88c7092a 0x2102093c0af0136))) (q (q (w 0x231c25a812702e6 0x6c24a809b09a2 0x12bc5c841278542 0x37441c442981a6) (w 0x146c6da85d90cea 0xddc22a842911ce 0x1aac46289251ac6 0x1254268804716da)) (q (w 0x37600d80af118e 0x194422584570115 0xd24285408b87c2 0x304474b808b1ab2) (w 0x1a6c1b685450dfe 0x2dc43c887f036a 0x1cb43e884af01d6 0x4fc09e87210ef2)))) (q (q (q (w 0x1c8c3ae8e8d02c6 0x12542688047003e 0x6c5b688c701a6 0x7c2578e8d18d2) (w 0x125426880470e9a 0x37400d80af118e 0x3272045c09b024e 0x11545d7434983e2)) (q (w 0x1f443ef8ce70ca2 0xd2443d82bb077a 0x1344023887d0c1e 0x10b41da88c7092a) (w 0x21fc34d801b11ce 0x28dc3588e308577 0x210415d834987b2 0xa8424a84d10e9a))) (q (q (w 0x239c216809b01ba 0x49c00d80af0116 0x374091884081bb 0x37604d82a1118e) (w 0x12542828ea917c5 0x1fbc0d2814a8577 0xaec1c78017077a 0x239c06e88410246)) (q (w 0x11c15081270116 0x26c463849509a2 0x22e432801b015e 0xe6204dc26105e1) (w 0x287472086f90cae 0x2be35583410d9e 0x1c5c16086c31aa5 0x3ac11c830f123a)))))) (q (q (q (q (q (w 0x942d0882b096a 0x21e427d854f0a2a 0x21e437681b90962 0x3743c284b481bb) (w 0x22c17380b7092a 0x2dc42a801b0aae 0x49e200839881bb 0x331c071810b11d9)) (q (w 0x155c43c81b90472 0x2bc48e42398036 0x1f4c04580b70472 0x156c2ae86ab1ac6) (w 0x10b471942398036 0x155c06e855b0472 0x1c43e42398036 0x48430783b709aa))) (q (q (w 0x8143e6814f10f6 0x239c07582d50112 0x4ec43c81b90472 0x156c2ab808b092a) (w 0x1e06e83b50036 0xbdc13080210fb5 0x197a102c3410d9e 0xa8620082398c7a)) (q (w 0xd1419e86cb0f16 0x1f4c3558a81088e 0x30a461e842d1c62 0x125400388410f0a) (w 0x156c2ab808b05ce 0x215406e801b0aba 0x1c8c67e4007816e 0x12d425880f101f2)))) (q (q (q (w 0xc64102837881bb 0x1e743e9876f0f5e 0x358c257851b19fa 0x115406e828d0d56) (w 0x12542688047124a 0x3c407c89a681bb 0x23ac2598ceb1dc6 0x2494023828d01ba)) (q (w 0x1aac46288c709a2 0x22c00d80b7092a 0x116c25a40dd800e 0x1c0458495118e) (w 0x841c982f681e3 0x48c39d85050296 0x10b4257849516e2 0x34841f04205808e))) (q (q (w 0x363c3e787f51ca6 0x814676833f1c82 0x2dc5b68edb06ee 0x161c216808b0036) (w 0x231c24a84d1008e 0xa1c58f4205800e 0x1e0c3d783788577 0xc660f382f485ab)) (q (w 0x10a672086410df9 0x1f4c214833f19d9 0x10a602383d9085a 0x165c37e839319d9) (w 0x10a46da844d08aa 0x82c3bd87d68853 0x183c1a4887c8883 0x13ec26883d7081e))))) (q (q (q (q (w 0x1c00d84950b0e 0x3c421683b501ba 0x2db421444478112 0x10a60238517085a) (w 0x85c2258bc50bd9 0x21f46da860f11a6 0xa1c724445787ae 0xf644c78e531a82)) (q (w 0x42c07f800f08ae 0x247443981c31a3a 0x48426880470852 0x111c43c8517118e) (w 0x1bb405b84950276 0x10b4003808b0036 0xb5c1bc442981e2 0x1bec1468ec70f6e))) (q (q (w 0x1ac451d83bd0fa2 0x2bcc6da8ce707c2 0x6c1a48e470c2a 0x134443f842d0116) (w 0x21cc2c38007092a 0x48c06e80f1040a 0x10a442088c7024a 0x21c109401b800e)) (q (w 0x145c11d81a31056 0xf5c00d887909fa 0x2104463812509a2 0xed4257842d0852) (w 0x125426584ad01e2 0x1fa4463401b800e 0x12542598c29000e 0x1f32003c08b0036)))) (q (q (q (w 0x1c42a401b838a 0x97c0f34007816e 0xc3c68e408b85e6 0xed420640b7835e) (w 0x3c664c803681bb 0x49439442058b9a 0x231c0b984d08427 0x9945964173892a)) (q (w 0x2640be423b851a 0xd260f689908133 0xcca09cc04d0271 0x272456d433386be) (w 0x10ec2d1442984aa 0x1c342ba881d0dc2 0x1bc59244478d6e 0x116e1b68a5688af))) (q (q (w 0xbf223ac62b04a9 0x32522b0c10d13de 0x168e40e86e10876 0x106a2eccbc50bd1) (w 0x7ac12a45dd8d8a 0x190618082fd05be 0x36f222bc2cd08ad 0xd9c43346c58c3a)) (q (w 0x199c228865e8db3 0x192e325870a8dc7 0x352a37cc54518e5 0x108a37fc6450d46) (w 0x1702397c5310a82 0xddc09342ed85da 0x8e61578238824f 0x103c209846107e9)))))))) (q (q (q (q (q (w 0x7cc1e785cc87eb 0xf3c07887338c22 0x8455a40f183e6 0x19dc34185ce8e8f) (w 0x1d3601f85e48e97 0x14e16583a500a5 0xb2c1d282950305 0x148c28d8950874b)) (q (w 0x1d762db84b48eaf 0x16421c5c38b13a5 0x28fc2f847699d4a 0xb141d845f18386) (w 0xe1e0e185f1070e 0x12d21d8c3db1349 0x17c617a85050042 0x107c29c809f0749))) (q (q (w 0xa5449d84710b0a 0xb2c16883a100a6 0x70c6e183670e72 0xa563088a6c80a7) (w 0xe860b3875b0ed5 0x79a1d2c0ad0199 0x107e17982f5067e 0x11c616682c704a9)) (q (w 0x28c229ccddb03cd 0x125425a84b3077a 0x18ec3fa8e8a8b0b 0x2ff239cce370a52) (w 0x23ec2e9475b8582 0x6dc35a836506aa 0x1ad619b81868ba7 0xbda3cbc0631c49)))) (q (q (q (w 0x1b820d4cab50352 0x1a5c31483c70eaa 0x1e6612f8e548eab 0xf6c51647a78636) (w 0xae46c747b1824a 0x1f6e2bd8b9a8f83 0xeb23efc0f7187d 0x19fc1d647e791f6)) (q (w 0x1fa60d9867f939a 0x257a33fc1bf0cfd 0x31641c147ef8526 0x208e1b38902900b) (w 0x1adc381846f1575 0xeb41b588fa8e07 0x68c4ea436b9d9a 0x21860d18c8e9073))) (q (q (w 0x3abc116877b1251 0x230e2228d5e90d3 0x230a466c44517cd 0x2924461c8cd11ba) (w 0xbdc4c287fe919b 0x239e0df87e691bb 0x7f247bca5b04a9 0x1b6c0c3492f84de)) (q (w 0xb62e785c9005a 0xb2183c1c3060d 0xb634b83cf0216 0x17ba49dc07502a9) (w 0x1b4c2e7493f8432 0x173a369c6970b92 0x20f24abc3cf03f6 0x281c4af497f8c12))))) (q (q (q (q (w 0xebc11a82c5143e 0x87448f42358d2e 0x1fa24c1c00712fe 0x1c4bf898306ce) (w 0x1da466f87d08fd3 0x17624c1c4950966 0x1b941d786770cf6 0x165c1b986a9033e)) (q (w 0x11542268d910dee 0x147428b8db50896 0xf5c02389830a2a 0x12542ab89b1118e) (w 0x182453245d98dda 0x1ae429886e4930b 0x13ec5248be70846 0x261434b860910b6))) (q (q (w 0x1fa42fa85d91992 0x174a4c8c367000e 0x1fa44c889a5861e 0x269e4a082449323) (w 0x26944e9c60910bd 0x26463f480071322 0x36524eac60910c5 0x110c4028abb0e06)) (q (w 0x275435189031266 0x2fe24f6c9850d2e 0x201454989ff8c8e 0x27b64f6898513aa) (w 0x17aa502c603114d 0x26944f645eb8c8e 0x217c187838693db 0x26444f688b70c12)))) (q (w 0x214a1c3c0070fd2 0xc2c18347e98c12 0xe1c003897f0fd2 0x26464d2883e860f) (w 0xd244a089df047d 0x8fe2d78cd303e2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,6980034645),(5,1040455223477985427),(13,1013402835159793812),(18,8302034753243592204433),(19,846777897163235461),(22,5213205735924504865724674262376581),(23,108313439240333),(25,108312298430598),(39,9076843046387410083975),(41,192333435606402245377061775814330239125674061236076679),(42,1040457421158785193),(65,9335043388884110278804),(69,722987208043732520057752944644),(71,8412530502476195242009),(76,6936754982421592703109),(77,490925348289396781),(81,1216024130420334598),(83,959382181498790021),(87,1819524076835184693),(89,292766964148117536),(90,549707644132965457773498335366),(91,869287647083937940),(106,617050326775963684),(107,1013411083376205977),(110,1044949476047913029),(115,12081062043),(116,968371786755506323),(120,9298190430382947631237),(125,455613017476545894945722654805),(126,3099287203109908037636),(142,468430992672415785),(147,572024227247915055),(156,963853893275631753),(167,574463422419562005420531441746),(183,1126021967399051411),(185,38386973864500975383027733),(187,4612181471567244927024),(189,66800826099900788803485832),(196,1004423675800354956),(212,247613700556279139054196506630),(213,77078356079875580388180116),(240,454896551270391828),(242,69827176153135),(244,8302034753247485034656),(256,8523422683936004055175),(258,623991905946860888497117528197),(263,8449478081654274990216),(265,14942254526617757040644),(269,74357498236005667501834374),(272,3837341646082565218345),(282,2854839789553347279832565014023735570521038930),(284,572016533283807279),(285,33551713172779043142451252),(287,626467786099367260074792100009),(295,220455974060076),(296,81919321194564),(307,68726724984883),(314,382835106928304134),(328,633901773896676371514936492241),(330,1148544913941799047),(332,105014636109975),(333,123709488226454),(335,257522057164271571864060805156),(336,572024230133956655),(337,16040902799),(341,139105066926284),(346,68723436593188),(349,15090008677071349866535),(361,1153045214564942032),(362,288265014660677676),(365,123153825914967),(366,477901681466855204862767038596),(370,8117414157133011886213),(373,1126034609769251003),(374,31435797993673398306627605),(381,626468994951359375908892221589),(382,846777897163456660),(387,5192923314531575392779215827370008),(396,722987208043732522256977526788),(404,83568588398613),(407,9298023808193998979227),(408,3837314625581896466439),(409,7121271974300468117652),(410,382845004546236437),(420,9335097462319832473769),(423,88520819679252),(425,52896740328292604724740232),(428,139100905971886),(429,16980091054),(433,6494042131851214160008),(437,633901772974109457307475026080),(440,144128933447737351),(445,1148541612991119529),(446,9445872510600199241915),(449,140200686117036),(451,5192923314529140355006390834995224),(453,1148539963320828054),(464,161084493742107),(466,7674777876553801015432),(472,31133160660864922755940356),(490,9664471121),(506,70126184012817578937352326),(512,69827176046639),(525,224306412503116),(527,722987208486467894123423760388),(532,1148521271220617388),(542,1153060606586691772),(544,27203708975703518253211654),(546,12953329760),(547,77078356151937575425900704),(555,779215655006249095),(557,1139511872942538905),(558,118210855846020),(559,38387453479846891496267846),(568,102266461036689),(570,1139541013222080686),(576,436895898266763281),(591,14351972260597132320786),(605,8006846303025088307334),(606,9371909852130196578344),(608,990910679573102740),(610,1031443076219551892),(612,9261364524272049627284),(623,999917878962077846),(624,8523395679932774531204),(626,140202229817479),(642,30226281806164425760096260),(644,633902378359595182179548192902),(648,628941247698974383220416757902),(668,30225285519868054475153412),(688,828761848916770969),(689,4649007398023202455628),(706,250093207596888787963529584660),(713,9408979015306290380975),(721,5192923331761572794916313830719641),(726,213861857525859),(729,6789163015433339699335),(742,1062977070777794724),(745,9445872482560236658841),(748,2854839789719541344124280087691136684016705589),(750,27203967239144241109311494),(757,77078097843478997297914022),(758,1071984270166769830),(760,247613700556247612207537471494),(786,9445746395516713402528),(800,73751411801025943365296276),(801,454899300049461268),(805,77078245480477032680243375),(808,1468229559052197894),(816,3984965138266129244168),(831,9445746381770938843305),(858,990879888884990013),(864,74357940935341590908985522),(866,4612176960270029504558),(868,7305698876042572267655),(873,626467786025566774630070681732),(876,1139514621653680180),(881,59380607868976),(883,1153060608667254972),(885,382838957635182617),(887,486445939729899561),(892,1153060607929073880),(895,9408979015306290381007),(897,9445881522749001294014),(899,1153061708313116862),(900,125355601207437),(910,213856219611140),(911,572010484829167686),(912,216055242866692),(913,218254266122244),(914,414377898519330836),(915,213858904293420),(916,222652312633348),(917,3318039),(918,224851335888900),(919,139103322218702),(921,129757741392005),(922,3252489),(923,3318025),(924,21104009689588990678385347671427129388),(925,3689691126247949672454),(926,3219725),(927,3318029),(928,53332421550148),(929,3186959),(931,3136216737647807332357),(932,11678351515),(933,1112516666678870180),(934,3837386691973973352455),(935,17114325164),(937,3252503),(938,9445872504003733717197),(939,37782363340203724858834988),(940,3350807),(941,486445940870750225),(942,3726688205987186515988),(944,3318043),(945,3350811),(946,16980090944),(948,807167736801559851526183862278),(950,3219749),(951,3252517),(952,1112492474403037332),(954,3350821),(955,3186983),(957,3252519),(958,2231322579063310783879495375011844),(960,3350823),(961,216057927548972),(962,98966247743509),(963,217707194990636),(964,88859885128367218314510359),(965,222105241501740),(966,224854020571180),(969,3285297),(971,15089828479207433445385),(972,4575080794195117850661),(973,213861052039244),(974,216060075294796),(975,220458121805900),(977,7231862348606625349765),(978,69827377356839),(979,4575080795294830805029),(981,3350845),(982,42540427918928269018173453686568640606),(984,4058752127208035393543),(985,567488191557648428),(987,3350847),(988,54429382639636),(990,3219781),(991,3252549),(992,19647184611751947590230022),(993,3318085),(995,3187015),(997,3252551),(998,8301796029477522948244),(999,3318087),(1001,222657145061452),(1002,14647120165776485146642),(1003,217709342736460),(1004,14757800630218742456338),(1005,17114587340),(1006,224307217989731),(1007,3579051192005664382998),(1009,3318097),(1011,9445602263833815384224),(1012,98967321649204),(1013,4612176964668344475698),(1015,77380587606836832391102641),(1017,563009333223759925),(1018,3318109),(1020,1819489987679658030),(1021,9335043388883304874129),(1022,3318111),(1023,3984965149811403989012),(1025,7121289988698641997972),(1026,1148557008569901247),(1027,3984965149812410720297),(1028,3837377668281373466665),(1030,1139534415078260870),(1031,3763586205431351590988),(1033,972895730905170070),(1034,18135842856281024290144260),(1035,14905536726140107472942),(1036,18135842856281025699545094),(1037,1148541615004664012),(1038,77380587633871626778149068),(1039,77380587534781988810170516),(1040,1035926878865449012),(1041,1148557009576755393),(1052,436871705521209361),(1072,436871705521192977),(1076,31435834707002716082733062),(1079,468400752277233669),(1112,67623992074276),(1117,463924093772251215),(1118,1884265),(1119,382835107532316694),(1120,101167217877125),(1121,77380587521266241320263776),(1122,69827377741886),(1123,51682885672982),(1124,563009333223923780),(1125,69825297276990),(1126,77380587521266240581795936),(1127,8523328114940160647304),(1128,73751596286481079238598804),(1129,1040432680804884615),(1130,9408812373322977894598),(1131,8560329680133324923046),(1132,69827176489022),(1133,1153061708313116883),(1134,5192923322689463487414233655967764),(1135,15101321420),(1136,51682885394454),(1137,139653278580841),(1138,9445881522748330311893),(1139,9445746381770938843308),(1140,1148536666665402521),(1141,69827377725500),(1142,84122774159492),(1143,10268893316),(1144,9335097462319832735908),(1145,9002984002601855647877),(1146,1130522268021465221),(1147,9224227824150016016556),(1148,9371635122109512581172),(1149,12953575596),(1150,7969862735735947444360),(1151,495453140528439366),(1152,534845713204365852970920181800),(1153,9408979022452780179644),(1154,8302025742199402438809),(1155,9408965512754617868478),(1156,192970331111500),(1157,9445881522748867182780),(1158,1148557007965921461),(1159,77077323035185857238147232),(1160,2089311044680134223620899460161575),(1161,1044961022799683748),(1162,60480052396080),(1163,1049444273005002792),(1164,9003074083391570215081),(1165,106115288473640),(1166,101715093749800),(1167,101709120864280),(1168,9076843046387410722982),(1169,1040450275608510614),(1170,69827377872990),(1171,572017632124526614),(1172,217707195015209),(1173,833265441161150488),(1174,9003002018649834406093),(1175,851279296895164548),(1176,69827377872958),(1177,9445881522748867313852),(1178,122060287959175),(1179,14563876948),(1180,9408979022453115945148),(1181,6789122479188201341063),(1182,9371594577066536214561),(1183,74357498236005667501891719),(1185,990910679573176468),(1186,1040455223679320279),(1187,5132068673494926748087891515539488),(1188,96113661366432238636785710),(1189,84122639433780),(1190,69825901232176),(1191,4612172457768235868181),(1192,3320765255823988736044),(1193,1098981675520925843),(1194,9002970478057333629075),(1195,9003056068993060610181),(1196,47834460618772),(1197,1867881),(1198,1153060609606779061),(1199,77380587606836832189685934),(1200,972861642084778119),(1201,1139529467276443796),(1202,1148555359436914863),(1203,101715093651496),(1204,1044953874564694152),(1205,563005483121025065),(1206,1153060607593439420),(1207,1108004270019068039),(1208,118761551667347),(1209,125354526973976),(1210,10402971780),(1211,1139548704635600920),(1212,945853788350218387),(1213,604181237950540163048856125588),(1214,69219120699700039325655188),(1215,92369178140696),(1216,7822144650911939199040),(1217,252569087933745495694482251782),(1218,15302197353),(1219,1013428677844189334),(1220,69825498669118),(1221,1139534415481462938),(1222,46733808001044),(1223,69825901346878),(1224,77380587377131259685142552),(1225,140204712566880),(1226,69825901404230),(1227,1157564200911634496),(1228,118761551667348),(1229,88515048603696),(1230,7969822190145161461893),(1231,8560320698775009263749),(1232,45633759518740),(1233,9445881522749001547998),(1235,70124818818631641123307656),(1236,76171329691790631067287748),(1237,76171071437359852419358856),(1238,1824013929413140486),(1239,563007134804443172),(1240,572010484829143110),(1241,16980336855),(1242,76473561146694288360972484),(1243,7969952814327443906713),(1244,76473634987712128386293907),(1245,463926291520200745),(1246,3837377660034230853670),(1247,454892702644117542),(1248,69827377856604),(1249,76473634987712128990462130),(1250,7674777876553801015436),(1251,15301845101),(1252,140204578291884),(1253,68727664549933),(1254,140750441873584),(1255,53332622442513),(1256,16980353230),(1257,126455112343654),(1258,139649252049001),(1259,563000535318700052),(1260,572010485097603104),(1261,563017029805252677),(1262,81919790981188),(1263,1040433780048076967),(1264,990895284665188492),(1265,67623992074260),(1266,4612100396326712680473),(1267,75566940623001156505264275),(1268,563009333223923732),(1269,4612172464368527114300),(1271,12685058222),(1272,563000536661000252),(1273,9261364506677514371220),(1274,1126021967399051474),(1275,140202498285778),(1276,454899300049428518),(1277,9002839869819446468756),(1278,382835108740366361),(1279,9408979015304142635183),(1280,1153027620096901265),(1281,69825297104947),(1282,125359358812256),(1284,9445881522749001547966),(1285,125358553505876),(1286,68727664844892),(1287,238708374114467845),(1288,990895282853150867),(1289,7674638263316085088398),(1290,68725651243059),(1291,8301863588420205617300),(1292,1139529467276443801),(1293,990912327162527892),(1294,68727664451629),(1295,9003051565391419875492),(1296,1013430876867526816),(1297,990910679572062229),(1298,130299510718512),(1299,486445941139071012),(1300,117112149426308),(1301,495453140528291910),(1302,4058752127208035762198),(1303,563000534983155748),(1306,7674638264415596716168),(1307,69827176489054),(1308,8117414164280642797713),(1309,69826371084375),(1310,30225949706237499448532996),(1311,12953559214),(1312,495453140528439334),(1313,1139541013222342862),(1314,139654017376430),(1315,9445746396616225038496),(1316,9445872500154570481824),(1317,9445746394417134698656),(1318,9445746394416664912032),(1319,9445746396066469306528),(1320,9445746396616225054880),(1321,563007134804508708),(1322,69823768117495883099472025),(1324,1148541614467588280),(1325,1126004373065261234),(1326,4949452701291341344343972727504932),(1328,1035944471051493460),(1331,468396903651024913),(1332,69827377815646),(1333,1022420481855627428),(1337,9408852906269715513494),(1338,1143993478645424169),(1340,1108007568553975958),(1341,8560329700476370092167),(1342,572016533284118576),(1343,8117414159882596286597),(1345,626471412470813050467133530206),(1346,9445872497403912102053),(1347,1071978770998018193),(1348,6494006103054195196039),(1349,1026899886588960809),(1350,5963285945831621582885781317689350),(1351,1139534415213011092),(1352,454896551270432809),(1353,139101174472878),(1354,864770297587703849),(1355,3689754181594427990020),(1357,9261364533069014925476),(1359,9003002017000365129797),(1360,563005482785480745),(1361,7047444454062500708488),(1362,1747442840008957956),(1364,564567155771016743521914978452),(1365,4612172464368527310884),(1366,3136320334185749331972),(1367,53332488593440),(1368,130307430383781),(1370,382843355748802580),(1371,563000534983155732),(1372,31131979875570177766735876),(1373,9445881522749001416894),(1374,12953575550),(1375,4575067281746565644332),(1376,106115355779217),(1377,37480722248671019093557292),(1379,224306882363473),(1380,1837528578129608782),(1381,12147925126),(1382,69826371133531),(1383,15053115181779320029265),(1384,42041784839208411259169566986350002321),(1385,10805051408),(1386,495453140394049613),(1387,9261373529272213880982),(1388,387322213545590788),(1392,77380661434351023514378446),(1393,35738154770464),(1395,53332018831392),(1396,14429888659),(1398,25995041243861188786429956),(1399,140204712845505),(1400,80274080784516),(1402,1139531666433941652),(1403,12953329680),(1404,68726255534148),(1405,1026918033095172228),(1406,68725651243067),(1407,4575211414528975290444),(1408,4575220423377497473100),(1409,1139548160517644476),(1410,1153061708313116865),(1411,9003002018649834406069),(1412,77380587633871627382005948),(1413,1148536666665402575),(1414,1139529467276443853),(1415,3837377674879047172133),(1416,5132053810960900509426757543903312),(1417,936845490254913669),(1418,9408979023552426025150),(1419,14631444625),(1421,130299510718544),(1422,9445881489759759892640),(1424,7637744768020833730696),(1425,8043699247229109936261),(1427,563003285440167968),(1428,69827377799228),(1429,3763397025106856566790),(1430,2361457992901419450412),(1432,58035376132517817715196052),(1433,9408965508355497582782),(1435,1153061705292939440),(1437,175375997321260),(1438,3542180230654153293840),(1439,127008492937429),(1440,3099395315889445421062),(1442,4095636601008636354566),(1444,4612154448320146350157),(1445,68725651284027),(1446,563007134804615245),(1448,468430992873758767),(1449,382828510462550021),(1450,486445941273698340),(1451,30528771529027799841030148),(1453,3837386691975785865248),(1454,1459212464192790532),(1455,1135029716073300092),(1456,486445941273698372),(1457,468429892825489444),(1458,2515249074903823188992562502352900),(1459,96114288681857373589422126),(1461,77380587498732848476881044),(1462,69825297129531),(1465,134702322122836),(1466,130857387729111),(1467,56631627014151),(1468,9445872513900345000045),(1469,572024229395554336),(1470,572025876515348512),(1471,4501496501875354517541),(1473,14967038078),(1474,631425591586592153365460287678),(1475,3837377657284981891077),(1476,127008023158934),(1477,572024229395554366),(1478,69826370846779),(1479,68725181653069),(1481,563003286044188704),(1482,68725584339004),(1483,1819489987478298665),(1484,571992890025566240),(1485,140202699604172),(1486,9408947493957323702462),(1488,8560329700476840444040),(1489,53332488609824),(1490,3984965149812410654761),(1491,1824027674583752780),(1492,1783495277937418316),(1493,563007134804607024),(1494,121502545199136),(1496,138544975421525),(1497,119861197504711),(1498,3984965149814424215629),(1499,68726725247067),(1500,68723839180832),(1501,1040453574210543766),(1502,1108004270019068111),(1503,1044953874766020741),(1504,77380661420849021262217422),(1505,972890232742617221),(1507,8117490733720645304465),(1508,6493974569610130817159),(1510,139654017458350),(1511,9002970478057132277924),(1512,31435871794158843363450912),(1513,1468220762757849127),(1514,1643868844672458756),(1515,68726255427661),(1516,1148538315999994054),(1517,454914145603756037),(1518,563017030878896181),(1519,68010194880076613185478804),(1521,108099036648620036),(1522,9445746397715736682656),(1523,1153045214162182304),(1524,67102983767830900373586054),(1525,84122438541444),(1527,7969822201690503454853),(1529,122601385640006),(1530,9335065929974743072916),(1534,486445940870610961),(1535,53332488167441),(1536,99517815898244),(1537,7969822190145161461895),(1538,84122774061188),(1539,118761685311583),(1540,1076457629264707728),(1541,7969822190145161560199),(1543,1044942874816946247),(1544,3689691126247949647876),(1545,69826236964912),(1546,130300651561008),(1547,9003002020299101733012),(1548,7859159753297432559764),(1549,572025878663045180),(1550,10268876934),(1551,9003074085041173471396),(1552,6789122479188201316485),(1553,140204712829121),(1554,97314161918056),(1555,131403518673000),(1557,69825297277007),(1558,125908847091925),(1560,7121298999747664085137),(1561,6087988553658181394524),(1562,1031448024491663570),(1563,59380540940324),(1564,563000535318634528),(1565,52232909922324),(1569,120960776315013),(1570,9445872513900345000129),(1571,1148545463832297679),(1573,8302034753247350358097),(1574,1071984270166999255),(1575,1153060608667254977),(1576,1031430429688086681),(1578,9445872510600803426485),(1579,1153061708312993982),(1581,14647165178680061501444),(1583,70125593703468927250366550),(1584,1062977070777933988),(1585,9335065929974743187604),(1587,1148541614803132566),(1588,4685909894469454929945),(1589,436884902143926289),(1590,9076798002144061571207),(1591,130307430326444),(1592,9076798001593970114695),(1593,1153045214564942040),(1594,9445746396616224137297),(1596,139102651064525),(1597,53332622385169),(1598,77681453772958617790742664),(1599,7121289990348714901664),(1601,76472860125378542650794137),(1602,15101255815),(1603,8302034753247350726816),(1604,69827377815614),(1607,184665178586120209),(1608,1031445275444158612),(1609,1031445275242569881),(1611,9003002018649833898131),(1612,16913375373),(1613,125908376821907),(1615,8302025743848535875744),(1616,9445872495206566863053),(1617,1071984270166909094),(1618,495453138984640553),(1619,127008022667411),(1620,7674768869354546274440),(1621,1062977070777794597),(1624,9076870068535266394247),(1625,9076798003793396162710),(1626,53330676531217),(1627,1108005919353659542),(1628,7969822190145161576583),(1629,626473226745130336671731679280),(1631,9335065929974743187652),(1632,1148557009039925461),(1633,7268845915344198615188),(1636,106113677393944),(1637,13429788191944442880044),(1638,98967322140813),(1639,9224227824150620029075),(1640,4612122903329531928601),(1642,47834460635158),(1643,1837528577726980174),(1644,604186074354943536044875022504),(1645,88859885128367218314510342),(1646,7305658333200229924999),(1648,563003285440069692),(1649,901253294632539205489865859109),(1650,15101280465),(1651,3763487110841554223108),(1652,77380587633871626241040558),(1653,563017029805056045),(1657,9002961468658854166676),(1659,9335097462319832539309),(1660,9445602264933595545753),(1661,125908511531156),(1664,76473782561597640269111313),(1665,27204004159657838140555282),(1666,1153061705090981983),(1667,631423777755100336306609701014),(1668,572025879535558743),(1669,563003285574426644),(1670,1432205708694642746),(1673,1031445275242807444),(1674,9076843046387410321543),(1675,9076843046387410346119),(1676,130307430383757),(1677,8744783632612264771732),(1681,9445881522748867125436),(1682,9261364524271848161428),(1684,7674633757517434462344),(1686,139102516822169),(1687,53332421533776),(1688,12839492372788973043793),(1689,4685909891720273322016),(1690,436884902009765913),(1692,1040449725516685462),(1693,139102651064468),(1694,60480052568102),(1695,126459138875433),(1696,1837521980522930254),(1697,1153060608130326709),(1698,77380587534779238151618708),(1700,454892702778163205),(1701,9408979023553500029150),(1703,454892702778335252),(1704,9445746396616224669841),(1705,4575260957424149569584),(1706,25390246427772384673071110),(1707,423386199231766547),(1710,468429893161033796),(1712,2535548814157015163209898149330948),(1717,65289927187903518518485139),(1718,68009936535594184767242373),(1719,9408884439712303276198),(1722,57179973738535),(1723,98961750958101),(1726,38386900045993434027507756),(1727,1022438075987951764),(1728,53332622811168),(1729,117107988676740),(1730,37480131907821365780660300),(1731,125347882672165),(1732,885524789128048197636),(1733,1475820599486753849348),(1734,247606143699950350403966746630),(1735,2140029502325107515398),(1736,572017631654699070),(1737,572017632325853246),(1738,122610379243724),(1739,495453140528029734),(1741,1067474069577007252),(1742,3542193746401240399948),(1743,9445800424966601416864),(1744,7969862734087149789317),(1745,572024230133956687),(1746,32644834507263269157642261),(1748,1783478785128718412),(1749,990909029164458132),(1750,120960574496901),(1751,3726656680787848798228),(1752,563003285440184340),(1753,572025878663061566),(1754,3763541157889266212870),(1755,7969822190145161552008),(1756,382835107062530056),(1757,71335183677927803335647252),(1759,3837138962656239230993),(1760,549493036447842323),(1762,84122639843460),(1763,7969682573058617966726),(1765,468429893160902701),(1766,1842007985816510510),(1767,31131795439656287464644612),(1768,38386973868998523199995908),(1770,141304359002176),(1772,436884902143983641),(1774,68726725238869),(1775,1112492474403037348),(1777,4501446958981254275122),(1778,33551491928951996283306028),(1779,2398315446753254703125),(1780,4612122914324849532953),(1781,486445391383273513),(1782,69827377856572),(1784,162179173105668),(1785,572010485164728400),(1786,382843355748802585),(1787,4021845121114304888878),(1788,810742502202318997),(1790,572024229798355023),(1791,1013428127954239648),(1792,68725584339012),(1797,69826370871355),(1798,572008835561693263),(1800,3542202755249762582604),(1801,831924723608170158328480210953),(1802,8302034753247350358161),(1803,3837206520499544596488),(1804,9335178535360133824705),(1805,490945691066671136),(1806,139103590605013),(1807,68726725271643),(1809,1837537373954228256),(1810,1842020078028251140),(1811,68726724976693),(1812,13429788191944442781740),(1813,27203708975711765798461486),(1814,108307734503444),(1815,145689183371308),(1818,8302034753247149424800),(1821,563017031013433421),(1823,123315045782163743333630029),(1824,1819524072808636460),(1827,139104060448961),(1829,1013428677709955220),(1832,554003234286264358),(1833,572014334193680422),(1834,4575080794195117850668),(1835,292763115857453076),(1836,468430992672546863),(1838,7932861148003331915924),(1839,68726725247027),(1841,391835709247488007),(1842,3837242549296160636935),(1845,57180980633648),(1846,35738288857105),(1853,9408979023552627589310),(1854,1819487788455018533),(1855,468426593350836265),(1856,4612176961917619044372),(1857,123616465476733266517180420),(1858,563007133395296304),(1865,441403896880578610),(1866,572025878461669447),(1868,572025877991931983),(1870,4706088545150464891001834642219144),(1873,9445746396616225063057),(1875,31435797989182994966487072),(1877,3763563672035219521540),(1878,137997233012830),(1879,88859885123832280323784710),(1881,1153061709319823535),(1882,626471413061253009550160543838),(1883,15101305038),(1890,137997232955486),(1892,37480242588286357860892692),(1895,69825297104943),(1896,5922721126019523290836145675747332),(1899,631424986976103888759909777558),(1903,68726725025851),(1905,69825297096763),(1906,30831187487404843432730630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755658 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ac11f85d312e5 0xe1c10e85f51322 0x217a183c007060e 0x21b418586090ba6) (w 0xe1c0038307109a 0xe1e304891c860f 0x1b4c1da82511985 0x231c09081c3005a)) (q (w 0xe1c304885b0aae 0x1c4c2fa849505ce 0xb638789d5130a 0x254c090893b001d) (w 0x155c46381c3021a 0x255c304830b10b6 0x17d42d7802d0fd2 0x1a5c38789d50e26))) (q (q (w 0x1b7466c402d930a 0x16bc016836506c2 0x26144bf869713a6 0xb618380070bea) (w 0x9461e781f3143d 0x132c029c12f00a5 0x224187870f0e26 0x3ee07f80fa870f)) (q (w 0x1a5c1288387001d 0x70c187855701f6 0x256c2fa871310f2 0xb740298dc481f7) (w 0x70c187870f0e26 0x1a5c12880890996 0x3ec47185af0692 0xc1c420870f0bea)))) (q (q (q (w 0x21f41b38007005a 0x14e2fe8006805b 0xe0c4ff402d805a 0x28da07dca9306ca) (w 0xb6428243078cd2 0x145c5a286f686cb 0x12cc33689b10772 0x12544ac85f10a0a)) (q (w 0xe1e30480068707 0x49409180111821 0x12cc46386d3085a 0x3dc2d78959076a) (w 0x1254429885d13a6 0x22f21dcc0070bea 0x1c2fa88650bb2 0x8d2282c0070bfa))) (q (q (w 0x11143d6823591f6 0x1a5c1a484b30a2a 0x125445e895b0b5e 0x35dc28280070bea) (w 0x1c30185fd0772 0x22f411f895a8773 0x8fe42a83090bea 0xee61c380070772)) (q (w 0x1c1438184431b29 0x1a5c40289031266 0x22f44ad86b70d46 0xee4282c0071102) (w 0x19fc1a482348773 0x256c22288790b5e 0x125442a85f5117a 0x1c1dc8557070e))))) (q (q (q (q (w 0x1a11ac02d0a0a 0xd9c11a43b98c06 0x175c1c18878846b 0x48c2f8866d0dee) (w 0x125446384d1024a 0x35dc43282db000e 0x8d4389802d0772 0xb6e2fe88ae805b)) (q (w 0x1c0168387047d 0x8fe3878880805b 0xb6439802d046a 0x1a8c12a89df0bd5) (w 0xe0e1e389b4846b 0x3221dcc5fb16a9 0x3ab437245058916 0x176623c85968ba7))) (q (q (w 0x17ae24485730b39 0x52a2fdc47b0b2d 0x11d233fc0670342 0x10ac56144758d76) (w 0x1fa603081488dbb 0x1cbc2d08a4911bd 0x3acc1ad485397ce 0x11d437348df9a8a)) (q (w 0x1b8223ac35b0dca 0x1bd433242918522 0x247615787f891c7 0x1122495c6371bc9) (w 0xf1c2a6848f012e 0x754178448f8c52 0xb9608582e49283 0xf3c0ab80310b9d)))) (q (q (q (w 0x13bc4a2497f80fe 0x264634f8c54928b 0x233a4d2c1b51bfd 0xc3406b48cf810e) (w 0x960e7802481af 0x83a0e7c69f12ad 0x27bc214420f8612 0x3c604080f0861b)) (q (w 0x2952214c69708e9 0xc2419944758ade 0x255e2278e0c8667 0x230a16ec1b305b9) (w 0x5340a748c38b0e 0x53e5568d60829b 0x254e34d836d12a5 0x131c2e3827318dd))) (q (q (w 0xc0434686e90d26 0x46c17e869b0a96 0x26446a145c786da 0x1cee020873a9323) (w 0x11d222bc1b108ad 0x6cc199447589e2 0x230e38988c28667 0x164e55d859319d1)) (q (w 0x17a24dac1b917cd 0x1b7433249ed88c2 0x1ae429885a28dbb 0x17b423386528b47) (w 0x85c02d86c90822 0x1d4208446787da 0x18ec31a8ce68d93 0x281e132865e93ff)))))) (q (q (q (q (q (w 0x39f2518cb091265 0x19145434a338e52 0x5b40cc4a558b06 0x297e0ec82f494af) (w 0x192a531c36d15a1 0x1412325c583071a 0x8c42f74505815a 0x21742fc885e94cb)) (q (w 0x155c0b9485d9a7e 0x278e1c989e282e7 0x165c37b86fd04ea 0x26c4023844d08aa) (w 0x9d624a855709a6 0x134c0238ee51305 0x155c4d88275092a 0x182442a4275892a))) (q (q (w 0x14c42b485a09307 0x29be2448c9e94db 0x21ea538c983000d 0xfb40074a778c0e) (w 0x2a661eb8cd49503 0x175c2684a9d8242 0x1cec22685848baf 0x14740a589b10b2e)) (q (w 0x25640a285950246 0x16162ab8495034a 0x1a6c1ac837d04a9 0x2a9e4ad800686fb) (w 0x1b9216dc60305b5 0x103a559c6890cf6 0x17f44364abb953a 0x3c25589e6958b)))) (q (q (q (w 0x311c11a82950846 0xe0c44086b70d46 0x1a5c016827504a2 0x29c42d783490baa) (w 0x9d600385f5154e 0x279e12583391b19 0x22f4432827510f1 0x26b47204275800e)) (q (w 0x231c2688a03008e 0x220439c84190ab6 0xbd419b833f1272 0x10b450f81d305ee) (w 0x256425983b50a2a 0x161c53884950d86 0x2a9c34b85d504ea 0x1ce63c2802d805a))) (q (q (w 0x1ce412888ef0035 0x2a9c34b8a7104ea 0x22f4432802d01d6 0x38b402a401b800e) (w 0xb65388aa70036 0xb8400789df1a29 0xc14128868705be 0xd240f8869706da)) (q (w 0x6c07585f50b5e 0x1c0168a71154e 0x237200dc007117a 0xb6417a402d83b6) (w 0x1ce6252897884eb 0x190c17b81e31029 0x194428184d0902b 0x134a328c7cf0fa6))))) (q (q (q (q (w 0x1f4c3288503024a 0x12744ff48dd88f2 0x277e01f8210935b 0x13d4369803117e9) (w 0x16bc30583cb1226 0x14d42a3842295a3 0x2b762a58c4e95b7 0x29fa56fc0fb1205)) (q (w 0xf2c48986d30062 0xc62d7854b0c16 0x257e1d782c912bd 0x2b961cf822505ed) (w 0xddc2a5890b1101 0xce45cb87f9073a 0x2b940918729066e 0x398c0a5814500ca))) (q (q (w 0x6c43288750d32 0x1cb4563490b90aa 0x11e467389b10936 0x26c2575c5570b2e) (w 0x1d945004af38936 0xc544308a019056 0x242e485887310aa 0x68c43983151401)) (q (w 0x1bda485c90b034a 0x26f443d4a019a1a 0xe740188287130a 0xce43fc8b970362) (w 0x219442a8ae5066e 0x1c3c575888095cb 0x48c3948ae510e6 0x52c0a2882b00ca)))) (q (q (q (w 0x215443a88611cc6 0x2c2648585d50036 0x2c6617b8ee310d1 0x21a643482d705e9) (w 0x16443b4849b158d 0x24a477188188ed3 0x163c66586670cc2 0x1c8c3e4880b0ed2)) (q (w 0x155c390871d0e5a 0x16f4216852a8cc3 0x27fc4d8866f0936 0x2c7e00d86c30cba) (w 0x3ad429589ff15e5 0x163c58f86150c32 0x1cb43e487ed0ed2 0x6c36187210e3a))) (q (q (w 0x135c4ff89268ed3 0x76c3304af38aae 0x50458c81d503b2 0x19862ab86c30246) (w 0x135c49380651359 0x1986330814709a6 0x26b618d80151465 0x22042ab8e630cc1)) (q (w 0x2194439870f0c12 0x242c58481a510aa 0x195475a490b8baa 0xa343934a338c2a) (w 0x280c75a8b098f42 0x185430d8ee30696 0x76c3ff82f705ea 0xcc45f14b198d86))))))) (q (q (q (q (q (q (w 0x242e48588408663 0x3a8a154c2a91731 0x20ec29e84f50922 0x24741ce4b1f915a) (w 0x2c96720891d8736 0x194415872915c9 0x215443a887300ce 0x52c0a2803d0246)) (q (w 0x181c3ff4ae58036 0x2cd60ec8eae965f 0x61a59cc4f51aa1 0x13525a1c0930232) (w 0x19cc16c88e11d56 0x2b446c382f4968b 0x17540a08065168a 0x6c43a886510aa))) (q (q (w 0x2d1e29e8b38968b 0x8e46ba842b19c5 0x1de472082110732 0x389439087291022) (w 0x21a4440822b03b2 0x2d1c3868609057a 0x20ac5a281470246 0x21cc7318e570342)) (q (w 0x2154432887510f2 0x17544858ae5033e 0x2b40ce48698036 0x16bc305891295cb) (w 0x67423180cc968b 0xf442e84b47815a 0x1d925a7c6990c52 0x1fbc1d94b55871e)))) (q (q (q (w 0x2d5422283b3875a 0x21e434c853d0e26 0x6c4348875062a 0x9523f7c8411216) (w 0xabc40a42938526 0x242e15c8e4090d3 0x906139826d0481 0x2d662d781f3133d)) (q (w 0x5400b87b90b81 0x16fc2178d7c96d3 0xba450181e50b82 0x2b22217c66d0ce2) (w 0x18f411c8d911476 0x352471287230f0e 0x48c3218339085e 0x21a41cc442f824a))) (q (q (w 0x10be3018125085e 0x2052434c04119cd 0x84a564c3770726 0x35241c981450246) (w 0x242c1cf421385e6 0x151c3ed490b8736 0x2af43518adf162a 0xf142114b6f9102)) (q (w 0x167c53784130ad2 0x174415849109ea 0x5140a3819f0342 0x6c43a853d0c1e) (w 0x170600b85c096e3 0x1ca40a5867105d2 0x390456488150426 0x48c4ad842f06ee))))) (q (q (q (q (w 0x84e43d8643024a 0x1a8c38685750b25 0x9243fc42e98d6e 0x1ca4217cb251216) (w 0x3c02784668b27 0x13d461a8685094a 0x84c5ac85af0242 0x1a6429e82e91102)) (q (w 0x6c43a887316e2 0x1942109c8650c1e 0x119e2ab842f08f2 0x31a42ab85971b02) (w 0x6940a281250baa 0x34045b48d8a902b 0x21d434c887b12b6 0x14d42894ac98036))) (q (q (w 0x1f6c21184a502e2 0xa541c18c47001e 0x16bc1a48b59046a 0x21d434c821d1592) (w 0x1adc09281230036 0x5140a588151102 0x21cc1098879034a 0x5c63f788650c1e)) (q (w 0x1c4c2c384f51199 0x21d4109c587088a 0xa344d647db8036 0x232c02082f305ea) (w 0x135c4708927093a 0x308c440855709a6 0x205600d8875028e 0x372c37b8b090695)))) (q (q (q (w 0x19b433882d71406 0x1da40f18d4905ee 0x1a64361887b12b6 0x6c43a854b0eca) (w 0x41c57847698aae 0x128c0b68d13032a 0xe0c47d88cf0846 0x1da42d783490796)) (q (w 0x308c2a58b431102 0x67c0d1882b0eca 0x6c43a86990baa 0x48c090838f0c1e) (w 0x1f6c43c8815024a 0x280c3da8a008ed3 0xbd43288ee30cda 0x360400a847905ee))) (q (q (w 0x155c57585970b2a 0x233e34c8b6e919b 0x233c3b488cd0295 0x21e440a8123024a) (w 0x21d40b8838f0fb6 0x1fbc2ea801b10ca 0xcdc1cb8cba82e3 0x1f6e16b82f28ed3)) (q (w 0x28420b8c1711081 0x2cc17b47ef820e 0x1d240cd40b3867e 0x205665084228e93) (w 0x33245368a510b4e 0x207a466c53d0b0e 0x13d464849ad89ea 0x26b629e89ad1403)))))) (q (q (q (q (q (w 0x280e43c817101d6 0x284629e868b1869 0x164a1e8c3d10845 0x3b4079814300c2) (w 0x6c50188748b27 0x360446e842e9407 0x21cc0d28c690b2e 0x237650185570baa)) (q (w 0xc4c50082011019 0x1bb438c854501d6 0x21ea501c17111ba 0x164c11681db15a2) (w 0x21cc42a8983057a 0x2374376871902e2 0x164e00d88751406 0x135c493845510d1))) (q (q (w 0x155c07680f3027e 0x1b945088d4491bb 0x21e43b2854b0396 0x5c40758699071e) (w 0xfdc2f44a038b26 0x258c37b86330c1e 0x1a0434586a9098e 0x1d942a58ab30dca)) (q (w 0x28462ab838f0d32 0x3cc092813d15d5 0x67c0a44a6d81da 0x152c1d988dd14da) (w 0xe3c2ea8765062a 0x164c5018a110d32 0x6c43a817101d6 0xecc38988788767)))) (q (q (q (w 0x12ec41543b38b26 0x124c0d184c712c6 0x2bcc26981490072 0xd9c2a58a6d11ba) (w 0x3cc07585d50d32 0xecc43a855701da 0x21942c981710036 0x12ee09287e88767)) (q (w 0x152c35c84a313e9 0x1fa66f3822c8b27 0xe7c1cd8375172d 0x27d61d9888091bb) (w 0x3ac4fa870d1359 0x1fe41cf49ad82e2 0x28460b784229407 0x237a4d6c9ad10f1))) (q (q (w 0x151417481b50d2e 0x26b444d88930e1a 0x5c41d980eb0036 0x2ac1c682a485d3) (w 0x1fec3238215058e 0x155443443b38362 0x18ba434c4d309aa 0x35bc1ad8b030482)) (q (w 0x258c68983f7078a 0x152c35b8699098e 0x131c4b184050c1e 0x1fa2120c54b0d32) (w 0x34640c243f7857a 0x3c1ad81691606 0xf341e28201042a 0x1a642638d130482))))) (q (q (q (q (w 0x21a4249854b0d6e 0xc4c2ea81a50292 0x61661188731846 0x32d406180a30b2d) (w 0x1d1441582c1090a 0x4f443987210766 0x3ac0c28125027e 0x308c2a580ed01e6)) (q (w 0xcdc56389468147 0xaf4030839f0e5a 0x344c4c281a510aa 0x52443484930936) (w 0x6160d2854b0d32 0x4fc42a898307ed 0x3cc07581a5030a 0x1754051887301da))) (q (q (w 0x5c41748c230d6e 0x18b412a40a393ea 0x6c0518874827f 0x8cc2f440a390ca) (w 0x126c26941858be6 0x29ba119c55b0403 0x2102120c423036a 0x6c43fd42e98146)) (q (w 0x13542aa83e08767 0x127406987c709a6 0xfc0348d890e62 0xaf44378227045a) (w 0x11dc37740d39a02 0x101637085a70c2a 0x3372316c10f05d1 0x44c00745118a22)))) (q (q (q (w 0x29406447318206 0x55c015800e8193 0x13dc63184a517ea 0x6e427b815700ea) (w 0xc42316c2e90c5a 0x108c0af8465030a 0x167c21b800f0056 0x134c26a854f07ae)) (q (w 0x48429e81b9071e 0x1a3c249868517ea 0x43c63184a3094a 0x108a0c2c2e909ee) (w 0x167a3f4c43708ca 0x1fa4269854f0372 0x61402c80570be6 0x1a14249868f0946))) (q (q (w 0x14f40878c6317ea 0x18b409082e909ee 0x40c08988ec830b 0x153c641887291bf) (w 0x124c29e812109a6 0x61446f84f718c6 0x16ca0c2c62d05d2 0x61443c45b3861e)) (q (w 0x76c5138a90830b 0x237e0758a9e8c5b 0x26b634c802d1012 0x76c4048a2305ed) (w 0x6c0c2887493eb 0x288e00d8874830b 0x2a7e087854b1a89 0x2ace17b82d91681)))))))) (q (q (q (q (q (q (q (w 0x1a6429a84a3097d 0x2bae00c81e695a3 0x21c246fc8df100d 0x152c6224af19322) (w 0x10fc2604af38d32 0x1adc34c88e5103a 0x2c961da88069613 0x23425b4c68b097d)) (q (w 0x13e458648d1822a 0x2dbe3198c56961b 0x2dc641e8deb1095 0x286627b84a31431) (w 0x7442d385a31029 0x205629e869909ee 0x2e0627b81d114a1 0x2e4627b81c514a1))) (q (q (w 0x192410c83f10be5 0x13d4244859c87e3 0x14f45c088148c93 0x2e5e23285e8902b) (w 0x2e6627a848d0b39 0x290e66085711485 0x14f434c81791271 0x15c62b886fe82f3)) (q (w 0x130c0ab84a517d5 0x36b447784f91b5a 0x2e7e4c888668dff 0x1b225d7c1af0dfd) (w 0x87c69e46c989f2 0x43c37f421f8772 0x1bfa5e2c83d0773 0x1a644c8883f1296)))) (q (q (q (w 0x43c2a586fe9797 0x67c0d2884b17c3 0x2b7442b4be38d32 0x2fb61b3885697cf) (w 0x18b45f8c3671111 0x1b6430a8985066e 0x277c1134bed97da 0x26b44384bf7845a)) (q (w 0xba25fcc8b310c6 0x28dc42f8bfb961a 0x26b45f84c0d8846 0x2fec41049ad866e) (w 0x1bdc60689ad0846 0x1aa435c8bf90aae 0x2fb447286e10d16 0x2fb64c283370d32))) (q (q (w 0x87e6098635043d 0x219a5f6c36d17d9 0x26145f389ad15ba 0x107440e86d70d16) (w 0x1b5e5f6836d0d32 0x238409e801f0661 0x2a4417b867305b2 0x1b5a198c80903b6)) (q (w 0x67c58e46d78a96 0x209c0dd89c4935b 0x26b42cc8477090a 0x2b6c317826d04f2) (w 0x24cc48184430a2a 0x7344af49c58d32 0x273c0cf8a9e839b 0x2a7e34c81cd104e))))) (q (q (q (q (w 0x2a7c56ec99105d1 0x1bec51b837310be 0x218c34c86e50d52 0x152c26589c5097a) (w 0x237c01644bd90ae 0x271657888df8d32 0x1b9445986150d16 0x152c34c89030dce)) (q (w 0x223a54fc985097a 0x2a7e34c8a9f1a46 0x22bc41a81cd05d1 0x1aa42ab8a37139e) (w 0x7344144af18dca 0x237c41089cf05d2 0x1a2c373861515e2 0x261437d83730dee))) (q (q (w 0x1a6437286a90aae 0x237c51b88ae839b 0x3ac0a981711042 0x18bc21e84c7097e) (w 0x7340cf87ad1b3e 0x261437d86f706e6 0x1a2c37386150aae 0x264434c86e50d52)) (q (w 0x152c36b8a9f097a 0x1a2c46f8b9e82a7 0x1a6437386e50c2a 0x12f40a9854b1112) (w 0x21520a9c9850dae 0xcdc0b8c39f057a 0x1a645e241cd82a6 0x1b5e08784c6897b)))) (q (q (q (w 0x18b443847ad8d32 0x1eb43428a091166 0x18bc32f843f0c66 0x9de19b861504ee) (w 0x2394370868b17f1 0x2dc4426462d8d32 0x185413b82e9107e 0xaf41cc83730c5a)) (q (w 0x12f44c88337130a 0x54c0e6819f034a 0x28ec3e941cd8a96 0x9de1cf890b0cb2) (w 0x155c2cb8d811a66 0x1a645f0883c897b 0x18b625e81a5033e 0x6c5e5833117c5))) (q (q (w 0xcc60d2819f0aae 0x261419b862d097a 0x7360a981cd0a96 0x22ca316c6991a45) (w 0x185434586b7138a 0x18be34c86e70dca 0x2b0c4a8828d0cbd 0x26142a5862e8f5b)) (q (w 0x1dfc546462f90aa 0x11c2338651157e 0x119e24d89b109a6 0x1bec1c88a371b0a) (w 0x145469986e50d52 0xaa42ca85971b02 0x1a6400d86c3097a 0x18bc2ab8b6d10aa)))))) (q (q (q (q (q (w 0xe4c19844bd930a 0x1a6437286a90df6 0x18bc25e854b0aae 0x26140a981cd10aa) (w 0x7361b686d882a7 0x6ec3198c25075d 0x12142a788270e0e 0x197a198c5990b2a)) (q (w 0xcc44d682a716de 0x1c0c351885f0bfa 0x240c30a851515b6 0x215c43188051266) (w 0x1d9431643318d32 0x29d45fe883a875f 0x18b60dd895e897b 0x185431588fb097a))) (q (q (w 0x223c34c854b0dce 0x1d9419883af13aa 0xc9c1bc433182a6 0x28da1d7c98f146e) (w 0x106c4c78e530576 0x18be3548b788577 0x1b6646884f9136d 0x1b9434583cb0dad)) (q (w 0x18b441b46d78d32 0xdcc36b8add0d32 0x1b943548a370df6 0x1a642ca89cf0a2a) (w 0x1d94198855702a6 0x1b5e15f86668c5b 0x2da43724829890a 0x124c4d848d18d32)))) (q (q (q (w 0x102c0bd83d7098a 0x12144158085015a 0x151c2c8842308ee 0xf2c56888d10a2a) (w 0x67c2ab801b126e 0x68c4af883691bf 0x28dc37d884d06e6 0x23960cf86e50d52)) (q (w 0x257e56387b7075d 0x1a64174854b11c9 0xfc421148e58aae 0x237c4c888e487e3) (w 0x18b43b2833102a6 0xcdc0b8833190e6 0x18b634c83b882e3 0x1992472c19f0a96))) (q (q (w 0x26b631a8c131c52 0x69442088e502e1 0x13120b8c33102e2 0x264401844c589f2) (w 0x1a6469188628063 0x197c682859490c7 0x24cc37286150a2a 0x6bc1dc48e58d6e)) (q (w 0x1eca1dcc6990a96 0x10a4438827d067e 0xdcc472854b1322 0x1a64571839d0636) (w 0x18b44bb4429857a 0x67c0d2854b0dca 0x54c34c88630852 0x2b6a214c1710662))))) (q (q (q (q (w 0x274c37285af188e 0x17d44ea85fd0d6e 0x5c40a986990852 0x361460984668853) (w 0x165c28a84791466 0x2b8c15485951b02 0x2db415e801b0d86 0x2132233c5570c12)) (q (w 0x174c31a88df0062 0x119c0d2819f0aae 0x10a442a854b0d32 0x21e40a9833102e2) (w 0x28dc3178c128063 0x1c244f98b0282a7 0x46c1d481871a36 0x46c0d541718b8e))) (q (q (w 0x2d8c57f43318a96 0x2a4455988088753 0xb5c548442983b6 0x152c68d8b0288cf) (w 0x18b60328e248ba7 0x23fa317c065141d 0x298a372c63707b2 0x8fc01848098236)) (q (w 0x34cc2cb48638b0e 0x152c34c880891bf 0x152c34c81709013 0x2a0c10f417186ce) (w 0x5c4174884d0c6a 0x239634c854b06ce 0x2c6440380f316b9 0xd9c519821f10da)))) (q (q (q (w 0x1a6400d82e90a96 0x1e6c2c887bb02e2 0x239400d86c315fe 0x21544c283b910c6) (w 0x1fb2403c5870062 0xab415b86b30e4e 0x164433286f70a56 0x1b0c40384790c76)) (q (w 0x261443188550036 0xd9c5368b188a57 0x1a6417488210a96 0x28dc24d84d31476) (w 0x218c47281710d62 0xc442a89850772 0x48c4ff47ed8b0e 0x19bc4d884d3008e))) (q (q (w 0xea421681dd0b7a 0x11fc30c85910cba 0x23943f6852b082a 0xee400d86c310c6) (w 0x26142c3803110aa 0xea619882e883bb 0x257a0eec1dd10e5 0x394c51d8b11040e)) (q (w 0x22cc17488af0c6a 0x1c3c2a5836702e2 0xee44c281dd1112 0x1a642c3803110aa) (w 0x7762ab823e82e3 0x77411fcdd50e31 0x5c62c3803102e2 0x10a40eec94b175d))))))) (q (q (q (q (q (q (w 0x134426980470ed2 0x6c3618aff0936 0x165c35b86070d32 0x164411085910a2a) (w 0x177c06942218c0e 0x197c4fc81db0ffe 0x205a069c607057a 0x2afc0eb8c370ca2)) (q (w 0x185432f828d01a6 0x134426986e9008e 0xe7424d83370636 0x14542c78d8515c6) (w 0xaf4303801b0d86 0x185407587fe81a7 0x10a419b86e90ba6 0x27e40ed822d007e))) (q (q (w 0x77415e86990036 0x75e35b86990036 0x1c6430381af0a96 0x5c42c38031071e) (w 0x8840eec47f10aa 0x5c41c7871910aa 0x75a110c5870062 0x165c2c8819f0a2a)) (q (w 0x34b20ebc4150c0e 0x75c22684d10926 0x161c01887190442 0x75e0b8838f10aa) (w 0x35d46fb87f908cd 0x2eba110c6ef13f2 0x1f4c110894b0a96 0x15442aa86990036)))) (q (q (q (w 0x21540b8860703ae 0x10a630c86ee83af 0x5c442a860703ae 0x27e414387f883af) (w 0x75e0ee81d6889b 0x1f146738b5d16c1 0x389430a80470246 0x2e1c37484d109a6)) (q (w 0x2bfc06983370936 0x16542cb8ae30a2a 0xaf4303801b0d86 0x7760d2884081a7) (w 0x21540eb869901a6 0xe3c38c86b70dda 0x34e2c3803102e2 0x67c0d283a91099))) (q (q (w 0x1c6423c86e50b2e 0xea62c38031071e 0x34c214c47f0851 0x215430381710752) (w 0x113441f40d383ae 0x20943e981b11012 0xd3430d8ba48753 0x1efc3d0844d16ba)) (q (w 0x15546d4879b0fa6 0xea45c3831b0aa2 0xaf4571839d0b32 0x1a640eb8d0115fe) (w 0xc41c787190d6e 0x5c42aa86070b0e 0x6c069855110aa 0xcc441f43a98d86))))) (q (q (q (q (w 0x67c0d2858d0442 0x75c30387d30752 0x5c41c7871910aa 0x15442aa85870062) (w 0x2154303842901a6 0x155c46f40d382e2 0x21ac19f878283af 0x6c41bf83310f5e)) (q (w 0x197c146831b0dda 0xe7419b8b030c2a 0x340441a82bd15c6 0x21545f186b70d32) (w 0x161c018838f0e32 0x34e069898502e2 0x394c4c78287075d 0x324c6d686d282e3))) (q (q (w 0x11c6da42218796 0x2b02198c4d109a6 0x1c4066819502d6 0x1fbc211800f0162) (w 0x6cc2478abd1686 0x484387883b06ce 0x126c26988730163 0x11e42428d8509fe)) (q (w 0x11dc28a801b0d86 0xebe08784c08753 0x11361e5842989f2 0x182c0e980d50819) (w 0x8aa06ac3cb168a 0x2134712821100ca 0x1dfc3e8844d01aa 0x28dc32c865107c2)))) (q (q (q (w 0x134c14683d7008e 0x1ac44c48a3b09a2 0xea446f8d850936 0x16542cb851508ee) (w 0x34c42a801b0d86 0xeca108c5870062 0x1c407580cd0592 0x108c0078145015a)) (q (w 0x11dc2478b430162 0x2bfc5ff85991076 0xd9c2c981b30fde 0x1b0c38788510a96) (w 0x15542ab854f0036 0x8441dc823f0aa2 0x2c606985870062 0x108c00783e7150d))) (q (q (w 0x164c0d98b230fde 0x153c38784bd06ce 0xa9c319823f0aae 0x145421886670cba) (w 0x10946c0847f0b32 0x21542c380310162 0x172436d82208163 0x1a644e983cb0b5e)) (q (w 0x182405842118bea 0x28ec15d40b190aa 0xeba110c6351176 0x8fe1e584f90a96) (w 0x19ac11042bb81a6 0x2c42110c557146e 0x155c31a822108fe 0x108c0908b468443)))))) (q (q (q (q (q (w 0x128c1c282c909a6 0x1a6426383b30926 0x48428843a98a96 0x263c493820306e6) (w 0xba442f86351ca6 0x1c405283a90236 0x1fbc2478b43001e 0x20f40d18367104e)) (q (w 0xf2c0cf85870996 0x86434285ee8407 0x3c04184c707da 0xba40fd81f70236) (w 0x1fbc2d78b450c16 0xebe1e58699109a 0x1c41d480eb0cc1 0x2d0c3f7800f0072))) (q (q (w 0xba441b886d091e 0xd9c1d781a30796 0x24fc43e43a9833e 0x7ec1eb8083001e) (w 0xc14268862b0b8a 0x1a4c24984a51606 0x131c6bf86850d16 0xd9c11083a90236)) (q (w 0xf2c0cf86990406 0xc438780d310c6 0x80e05882bb0b0e 0x80a110c60b0b91) (w 0x182c32742038a96 0x3342068a870592 0x3c056807107ce 0x2c5c2478b430846)))) (q (q (q (w 0xd9c2c9883b0fde 0x155c42881a30a96 0x1c3c1e582030a9e 0x67c06985870062) (w 0x80e43982bb0162 0x1a1425183f1001d 0x1fbc08d84c70106 0xd8467b81cf0db6)) (q (w 0x16bc17485c90706 0x17f410889d30796 0x67c2c380310d32 0x182442b40838bea) (w 0x34c05882030106 0x97c71780688107 0x177c1158227002a 0x1a61eb80d5109a))) (q (q (w 0x97c032886f0045 0x1e0c39083bf04c6 0x48c1bf87af0f7a 0x11c32f828d00d2) (w 0x1ba426984d10c2a 0x361419b831b0936 0x215415e8ae3073a 0x11e438c86ed0d6e)) (q (w 0x360428a8477090a 0x6c36185950b2e 0x16c42c380310d32 0xaec041838f01a6) (w 0x9243db837e8047 0x11fc18d87ad158e 0xe7419b86b7128e 0x215415e8ae30e32))))) (q (q (q (q (w 0x8c2ab85550aa2 0x161c01886990d86 0x20c1c780d30b62 0x1a61e58daa8047) (w 0x2102058c64b0845 0x20c01181a50576 0x1a5417c8d128047 0x80e251842281ab)) (q (w 0x172462386db01aa 0x1a8c5a282e90706 0x274c1e586b70b5e 0x1a6415d85fd0e32) (w 0xe3c06985870062 0x8e01185f50106 0x20aa018c6351475 0x1c6437340838382))) (q (q (w 0x224308841281a7 0x2c1206ac3cb09f2 0x1a3c1c142118e1e 0x21c6948a9284bf) (w 0x2bfa131c9030376 0x1cb215dc65d0862 0x6aa17cc0f301da 0x122c1d241ab92fa)) (q (w 0xdb40d881aa86ff 0xaec2cc41ab8236 0xe9638c89908577 0xea630883cb0819) (w 0xebe33784cd0bc1 0x20aa1dfc3b91081 0x362a131c87304c6 0x5140a4849d01e6)))) (q (q (q (w 0x113626b83db09a6 0x11dc28a848504c5 0x8c34c85970b2a 0x126c0798b6484c7) (w 0x36042ca84d3028a 0x1ebc51d879c88cf 0x220425ec1710c6a 0x98c2cb8d8108f2)) (q (w 0x98e1dc82e910fa 0x135c23d804108cd 0x119e2cb844d0292 0x1fec0758ac90295) (w 0x49410e81b11a52 0x126c6c2447b8246 0x11ec1d483d709a2 0x6c361882b010e))) (q (q (w 0x145423b8d810046 0x11e434c8d010b2a 0x11341d4c3bf0b2e 0x8c10e86991a02) (w 0x219435b83bf04c6 0x283c0f185c0889b 0x220476283a888f7 0x1b0c011821d08ce)) (q (w 0xe440a943a9877e 0x75c13b898f0e32 0x1a6422683a910e2 0x36042cb838f0b0e) (w 0x21f413185950a2a 0x1e22131c3b905d2 0x133c71280150f72 0x2bfa13bc1450296))))))))) (q (q (q (q (q (q (q (q (w 0x21ca1d4c5510aaa 0x155415d42118422 0x1e0413b42bb8aa2 0x3cc0768e8284ef) (w 0x2b1c15d427784ee 0x9de1d782770aa2 0x6c36182110c66 0xefc2a78023043a)) (q (w 0x98c2ab88651102 0x108c2458e9c8423 0x6c42c986110796 0xa9c415887b010e) (w 0x10c4212866716c2 0x132c2cc83a9085a 0x34042a783b905d2 0x98c10886990d6e))) (q (q (w 0xaee361801b0046 0x11fc32c87d31405 0x1b0c13b86390576 0x1554011821d0036) (w 0xefc10882630aa2 0x8442ab88808423 0xba443e886504c6 0x2eb448642118772)) (q (w 0x6ac41542638422 0x165428a86b71a02 0x84434c826310e6 0xc242e341ab8046) (w 0x18d451d8d8484c7 0x16546c0888103ae 0x6c36181ab0b2e 0x9de1b6821083af)))) (q (q (q (w 0x16f40e983b512f5 0x1a643748615186e 0x3ac2a582bb8b56 0x8441df8277028a) (w 0xeec30c8b608753 0x1e243bc87210f3a 0xea426781250246 0x15442aa821d0b56)) (q (w 0xea61df802303ae 0x2f3a1d7c6111225 0x7c413b83af0d22 0x84434c83a910f6) (w 0x155c44086b70046 0x7c45a241d783ae 0x844131802284ef 0x8442c381ab074a))) (q (q (w 0x152c08d83b28357 0x25944398d011056 0x155c44088cf0d6e 0x1a6443e81ab0a9e) (w 0x2c420d5c1d70422 0xc24174887d0c6a 0x23ec06683ab08ee 0x155c22b806f014a)) (q (w 0x1fbc1688881001e 0x20ac2a58c231686 0x8c34c88730eca 0x68c0d2819f0772) (w 0x17f40d5c3bf0356 0x846174884c83af 0x326c1e58a81081d 0x98e5ac84f90112))))) (q (q (q (q (w 0x17221d2c5fd1115 0x8421d4c43b086e 0x22f20ebc1d70772 0x6ac0eb813b0146) (w 0x22f413b895a8147 0x8e0d580230146 0x1184211825f1619 0x22406a8ad1081e)) (q (w 0x28e1e5869909f2 0x6ae2ca8d8115fd 0xba20ebc6031111 0x8465a2826303e2) (w 0xaec0e9868b14b9 0x46c2d586991662 0x1acc15b8b3a84bf 0x28dc0a98171040e))) (q (q (w 0x286421141719ca6 0x14f466086291722 0x45427b881e84c7 0x101419b899a84ef) (w 0xaee15e86b71272 0x169c2028ca10555 0xaae29e869914a2 0x8b21ddce0b1221)) (q (w 0x984243839f0176 0x1e7456187e104ca 0x304c652842b12ae 0x2ee31a82bd1476) (w 0x2c2414881790b4d 0x14f434c86b70e1a 0x1f84736848682f3 0x18643e9879d1c82)))) (q (q (q (w 0xa4632f86650c36 0x39621dfc02310f1 0xc8c6f144318ce2 0x244425e86b3171a) (w 0x290451d861b0c32 0x265c31a821f132a 0x97a191c6e50b56 0x384c116425f86da)) (q (w 0x2b0c3ce82610fc2 0x304c332842b12ae 0x27da21bc6351476 0x2054425444d8946) (w 0x9dc43344579112 0x115c01688cd1086 0x14f42fe881f01d6 0x1c4c439427789ea))) (q (q (w 0x3394364427784ee 0x168c4ca800f07ae 0x6c6d688f90206 0x13d440f853d0d32) (w 0x54c63a8ca48207 0xaec08188510c6a 0xaf40758699005a 0x40e29e84f5103e)) (q (w 0x207c081810f1095 0x9dc30984f50bfa 0x104a081c855077e 0x174568845799ca) (w 0x76c4dd822d076a 0x18641dd446789ea 0x26545208a3b0c36 0x21c441083bb9826)))))) (q (q (q (q (q (w 0x67c37f44d3857a 0x18543748337073e 0x2fd434583b516c2 0x14f434c8115120a) (w 0xeea27fc2bd09ea 0x134c27f88510c6a 0xefc38685fd08ce 0x40c43d8855057a)) (q (w 0x184c1df885504ee 0x9de61188728207 0xeee43381bf10a5 0x234421e85eb0845) (w 0x223c57983610d72 0x199221ec4f50a7a 0x54e31a815318ea 0x88c0a384cf02e1))) (q (q (w 0x18d44ca8a4102a6 0xb413b83bb087a 0x17f429e88550d32 0x40c27a881f01d6) (w 0x6fc59c402d877e 0x308c45984371516 0x8c361802d1112 0xefc081853d10aa)) (q (w 0xc8c444402d8bfa 0x17f4011802d0e26 0x1022016c3bf10aa 0x323a111c41300a2) (w 0x54c1558b1f033e 0x207c07582bd0576 0x13d429e80230d32 0xe3c09d825e82a7)))) (q (q (q (w 0x1c3429e846709a6 0x17f4309810302a6 0x215401682bd077e 0x97c05d88b284bf) (w 0x40c01681530e1a 0x21542fe80230d86 0x98c421402d877e 0x2e0421140bb9846)) (q (w 0x5c2081c88f10a2 0x197423b859d0a9e 0x2ec08181538c6a 0x1a6437086150c52) (w 0x13d41e58ad10bfa 0x2ee29e8c350d16 0x2ec38984291085 0x108a05dc53d0796))) (q (q (w 0xf2c5688a430c92 0x1a64370862909ea 0x14f4081cc350d16 0x54c579888e82e3) (w 0x1a64370861502e2 0x30d434584f50bfa 0xf6425e41538a7a 0x153c21184d1084a)) (q (w 0x12440de859f14de 0x265c21b82bf105a 0x1b0c05d81530e26 0x2b442d885fd0046) (w 0x30d424984f50796 0x266c20240bb8a7a 0x1a644688337057a 0x1a2c27a83cb0bfa))))) (q (q (q (q (w 0xb405d853d186a 0x21420a9c855077e 0x9bc6fc4171847e 0x304c30a85d10dd2) (w 0xf2c34c82e702e2 0x23e44284171857a 0x2d3c49786e8837b 0x102c1f384230c52)) (q (w 0x324c007807519ca 0xf2c56886991b5a 0x1294347868b09ea 0xbea11fc53d186a) (w 0x6f411f883f182a 0x280400d82bd02e2 0x30d4347868b0796 0x22020b8c0bb0a7a))) (q (q (w 0x1c340b882bd086e 0xb42d880bb02a6 0x1b0c2fe8855077e 0xefa016c87d0046) (w 0x186422040bb8426 0x21ca0a9c65d1aea 0xee442440bb8176 0x6d422341718046)) (q (w 0x20720dec53d0d32 0x1adc38685751732 0x5e4440421390a2 0x1a64109817109ee) (w 0x304a0bcc1710a7a 0x37dc14f8d8f04b2 0x1b945208a3b07b6 0xddc2d58635132a)))) (q (q (q (w 0x54a109c21d06ea 0x28ec1ed854f1896 0x263c37281b91482 0x8741098635132a) (w 0x210443d853d09ee 0x5c405d802d02f2 0xf6c26b415385b6 0x12746ab4171824a)) (q (w 0xefc0de888082f3 0x97e0e48e14847f 0xf6c1488b510f81 0x265451d8a41171a) (w 0x8c10986350dca 0xb6c11f887b043a 0x2ee01680bb02a6 0x8c42486110145))) (q (q (w 0x304a011c02d0176 0x1de415c879d0c42 0x902051c20b1b1e 0x30d4568868f0706) (w 0x1a6427a83cb0c22 0x2ec01680230a7a 0x30d434783ae8047 0x1d54461415383e2)) (q (w 0x1c4c29e84f50c22 0xb405d83bf10e6 0x84e16b89e68417 0xefc29e870d0205) (w 0x26b2081c8810176 0x1c9c6c6880b0722 0x26c609423f8426 0x236411f82b9067e))))))) (q (q (q (q (q (q (w 0x28c2f186710cd2 0xe8204dc6350426 0x384179841f063e 0x8fe00182d901da) (w 0x92415786dd0471 0x133411f809b8136 0x16c4516892707b2 0x18d451d87b1043a)) (q (w 0x28ec1ec809a847f 0xddc051409b8c6a 0x19a418388d90aba 0x84c04d85e70bc2) (w 0x1ec451d823f0246 0x87436181030c6a 0x82c01680bb0b62 0x54c43240238046))) (q (q (w 0x2ec01183bf0a7a 0x8e43e85fd005a 0xb634386910435 0xba204dcdcb157d) (w 0xc12051c0230772 0xd6205dc6e91562 0xdf2081c80d07e2 0x2ea0a9c359150a)) (q (w 0x1a3c25183c50206 0x2fd4342868b0d26 0x13d429e869918c6 0xefc05180230236) (w 0x7ec1e985d08177 0x33941f684088207 0x2f7c5688109001e 0x7ec1df853d09ea)))) (q (q (q (w 0x1724108862b0146 0x16bc5a283cb0c16 0x8e34c80230176 0x1372051c7270f1d) (w 0x137205dc56d09de 0x268425941098cfa 0x84630a8bdc8417 0x84e30b86050cbd)) (q (w 0x2b8211fc67905d5 0x14c463942418e1a 0x220c011888484c7 0x9de01e814a84df) (w 0xa4633982d90351 0x137214fc6151c8d 0xaae2b584ef07c6 0x2f9215ccab90455))) (q (q (w 0x17ca15dc4ef0ad6 0xba635384dd0d1e 0x1682175c6a51a95 0x13c40e885450ade) (w 0x19dc08442fb8e26 0xc1e098815c8213 0x1be205dc6a50175 0xc7e38984ef0ade)) (q (w 0xa6a191c68115ad 0x1bf214dc2bb069e 0x11321a7c5590c76 0x4c0a243598a6e) (w 0x2d2c3c340138292 0x15b473d437d9872 0xf45ab43a18d4a 0xebe5ed81450296))))) (q (q (q (q (w 0x1b9c37486b70e31 0x1aec1aa8cce8773 0xeee1a2894086ab 0x106a1dfc6150da9) (w 0x5c55643d38a32 0x52c25b84b3007a 0x1042f243f1828a 0x10165bb8149007e)) (q (w 0x1096343869309b9 0x221221bca2310ed 0x2044313443d800e 0x11fc56a44418f1a) (w 0x1136495865c888f 0x74c33682110b99 0x8461a082f705e6 0x119e00d80231125))) (q (q (w 0x16921ccc3410731 0x24242af44bd89e2 0xbae2b682ea899b 0x1b52269c2bd0425) (w 0xed42dd84c10a2a 0x14461a08c1a89ff 0x341a295c543190d 0x674352846d08e6)) (q (w 0x56472e8310833b 0x164e24c84b28a87 0x35042d1c7ab0695 0x2fa423681968b83) (w 0x14ec523419789be 0x1c442b684bc88db 0x28e05182c2897b 0x17162f18bd30bc1)))) (q (q (q (w 0x27a22e9c519176d 0x289c6a445df8a3e 0x14bc2d041e383c6 0xc5e10e83168bcb) (w 0x1b3a2f5c4f50985 0x17ce30a8c990d6a 0x18162788131130d 0x188607780f50e51)) (q (w 0x17bc2f4829d0ca5 0x19263558a0c8bd3 0x193e3eb87cb0b89 0x2cba328c09502f9) (w 0xa1c6be46598c2e 0x19862f38c891c76 0x31b234ac4f71c95 0x159463646b58ad6))) (q (q (w 0x1b3e0e8890e8d93 0x305a26ac66b09a9 0x1c3413146db8d42 0x7f4014840c8dbb) (w 0x26a42e482730876 0x1b9e31d89248053 0x45460c46ef9cd6 0x1c8607687208df3)) (q (w 0x1d562d58e5917a1 0x2a423b2c0710191 0x235c3204769942a 0x14842cc46418602) (w 0x1dfe0e38b208ef3 0xf023c4c2bd0731 0x4dc00747a18f7e 0x11bc26f47ad826a)))))) (q (q (q (q (q (w 0x14dc21147b788d6 0x9741cf47b98a92 0x14fc50047bd84ca 0x5fc19781868f83) (w 0x1f862b28cb2865f 0x26ea3f6c5370985 0x43c34a47fb876a 0x201e29f8e348d2b)) (q (w 0x202612d825905ed 0x57c261802b1451 0x71429f86951816 0x147c5c785988057) (w 0x202e21c84228d2b 0x1d5a40ac10b02ad 0x62c2d248178c76 0x2ea43588a36903b))) (q (q (w 0x207e3e487cb0f3a 0x193e5738b5b0c9d 0x30da3d6c7ad09c1 0x186e30d8c1304b2) (w 0x108a410c2bf1b7d 0x41c263482782da 0x100e20184c0898f 0x20d624489450845)) (q (w 0x119423088db11a9 0x20f62d58af89077 0x20fe2bc857f0845 0x1c3c35288050e05) (w 0x182c14e85ee8e07 0x194c35383e90b5e 0x15b4120429d8c9a 0x193603f8bea8483)))) (q (q (q (w 0x2492327c9d90c9d 0x23ac18d86cd0476 0x340a11dc6ab118a 0x8ea06cc50701b2) (w 0x1294263423b834a 0x360a252c69d0796 0x152441f44c78232 0x141c4a1883e8a0f)) (q (w 0x8ee11d85948a0f 0x3b8c4a8834306f1 0x1aac37d8925051a 0x144a3dac7d30f6a) (w 0x32a019c4bf0066 0x28fc4f040cb814a 0x2f02164c2c91582 0x120c04848058d7a))) (q (q (w 0xd22048c0c3017a 0x1c8205ec5af0c1a 0x4c447e40c381e6 0xcb413582928693) (w 0x272c33683ba8527 0x14b420b8526865b 0x12ae25586c08a4f 0x1ba2296c4a71385)) (q (w 0xaf454a45478a8e 0xa0421589508d83 0x2d2c1cf839b0daa 0x1c4c1b547219872) (w 0xeaa1b5c1bf06c2 0x8d2429c1b70616 0xc0235fc6890d7e 0xbf434f81fb1802))))) (q (q (q (q (w 0x2314146892490af 0x218e0b5819a90bf 0x2d62433c5fd13a5 0x1a844aa486b8c1a) (w 0x159e2b386dc90db 0x26d2172c1c105c9 0x1a5c1c146dd89f6 0x16ce0db85b28707)) (q (w 0x12f2081c69f0205 0xe041aa44bd83a2 0x1b2625386c886ab 0x151a41dc57d1075) (w 0x1a8436c45478d32 0x6762c1819c8db3 0xb2241ac48d1069 0x3b413a42c9838e))) (q (q (w 0x150e279854284eb 0x1042202c5f90809 0x103a438c08909f6 0x17d400780591c5a) (w 0x57c08580eb000e 0x224187815d1b6e 0x167a02cc1d109f6 0x2a740ab83fd17e6)) (q (w 0xfb400780ff1d6e 0x74427d83d707ca 0x164003849510ce 0x86c3428978861f) (w 0x3407f812b005a 0x219c4c285af0bea 0x3ac4b0402d800e 0x1d420783b512b2)))) (q (q (q (w 0x17d4187802d001e 0xb602c800709f6 0x42c1e78abb02ad 0x1644c2802d00fe) (w 0x74427d80070bea 0x2f3406e8958805b 0x1c2fa80eb06f6 0x17ba02cc00f00ee)) (q (w 0x16432087710cf6 0x269c2f682c506a2 0xb6c1f6821711a6 0x17d40078077041e) (w 0x22d202cc309000e 0x41419940dd8bfa 0x83c553405980b2 0x103202cc0590102))) (q (q (w 0x1f142468e251532 0x20439983c31356 0x1c2fa801b0022 0x3352107c5b1076a) (w 0x12cc21681470e76 0x1e2a187c959092a 0xc741b987d303ca 0x664355855d143a)) (q (w 0x21fc44085f10352 0x49424a801b10ca 0x11543da41998a9e 0x1aac0cc86f709a2) (w 0x21fc44081a90a36 0x394187812510ca 0x83c08f80d101c6 0x1254259842d0396)))))))) (q (q (q (q (q (q (q (w 0x256c2d880eb12b2 0x164256801b06f6 0xb44208007005a 0x394633819881a3) (w 0xc08f830f01c6 0x72c1988a970022 0x10b428a802d095a 0x125407589590966)) (q (w 0x22040cc86e6841f 0xc3c07180e518ce 0x72c0088003023e 0x10b428a802d095a) (w 0x21fc28d820f12b2 0x125407584b30036 0x256c2d888bd0baa 0x114c46340e3800e))) (q (q (w 0xf0c3e28e2519aa 0x175428d820f01c6 0x256c45e85b110fe 0x1c4ac84b3085a) (w 0x34448f84950036 0xe3c10e805901d6 0x38e00d887e81a3 0x231c0018453152d)) (q (w 0xb720ccccd5061e 0x19dc00783ed14ca 0x173448c816903da 0x19b419b85f30302) (w 0x49409185f10352 0x3c40e585af0332 0x256c43288bd0b62 0x34400385f50036)))) (q (q (q (w 0x12d42168515076a 0x12cc02c80e30a36 0x1e140168841092a 0x1c4c18059005a) (w 0x17d47168210805b 0x18546554059800e 0xed425787f3145e 0x366c19740d18682)) (q (w 0xbc19741819932 0x19e450888ec805f 0x83e45e80068353 0x3c40f681a9183d) (w 0x604017820f12b6 0x25a428a84890922 0xf5c2a784b110e2 0x53466a88c7076a))) (q (q (w 0x125450b87cd0242 0x6c01680070bea 0x29c406b808909f6 0xb6c02c80dc805f) (w 0x103c1f683a5158a 0x42c4ac800f076a 0x35c01780eb01fe 0x6c01680070bea)) (q (w 0x6e4538808909f6 0xca402c8872805f 0x166016802f01c6 0x16e414881250331) (w 0xbdc1798959085a 0xd0407b89e5172a 0x1c02c81d712e6 0xb6016802f01c6))))) (q (q (q (q (w 0x6d407585151b35 0xf1c4ac84b10c62 0x7c402a85cb076a 0x16bc2fa84950d3e) (w 0x1c538801b117a 0xb60168865154e 0xbe299856905a5 0x19d202ac5d71249)) (q (w 0x14043684059901e 0xb444240d78d5a 0xf3c2e740dd9106 0x182c490414d8c16) (w 0x200a0c0c6a70b5e 0x2540c141998222 0x6a61c288fb147e 0x225a0ebc107192d))) (q (q (w 0x1972107c01b0046 0x30ec26642918882 0x83e10788a085a7 0x3a5216ec5650845) (w 0x113c492430f88a6 0xa342f3432f88a2 0x8c21b4331850e 0x17921bdc4cb06a3)) (q (w 0x1fc40a43858ad2 0xff62ff8a7c874b 0x2eca228c53f1885 0x14cc28944538a56) (w 0x14bc61a445582da 0x13cc5dd44898946 0x1cb2257c5810262 0xf2c01444b183b2)))) (q (q (q (w 0xa634e85af168a 0x1406251852f1209 0x32e2289c67d19e5 0x1042297c13309e6) (w 0x18b40a545b987ce 0x2b1c3bc45d7828a 0x388c2aa85510836 0x179e0d7815e8bcb)) (q (w 0x217a2f8c10f02bd 0x131c67d45f38aae 0x19063cd8aa48c5b 0x2932373c8351441) (w 0x2146e34733836a 0x1c9a39dc4df07d6 0x1adc38d477986ee 0x1cee279873a8f0b))) (q (q (w 0x11423e6c1b5100d 0x1c842cc445189ea 0x164421586cc8e43 0x182c01447f38a42) (w 0x1f362ba87cc8053 0x1eb4188807d1029 0x2012407c4750262 0x13bc22944218842)) (q (w 0x199412e80a288a7 0xd8443240a38cba 0x201621689da86c3 0x1ad636486b50845) (w 0x108a00fc01f0c81 0x14dc50d45738ae6 0x20561718a5a8d93 0x2b0416788fb10c5)))))) (q (q (q (q (q (w 0x301403a8c02906b 0x228c071889890c7 0x21c62bb842090cf 0x342a08cc11911e5) (w 0x321400748bb81ee 0x11562b484549187 0x5a453c868701d1 0x1ee2074c135020e)) (q (w 0x4646218677177a 0x128449a80e9001e 0x5bc22e40e989d6 0x2bf208cc6bd0aee) (w 0x14fc2d0416f867a 0x168628a87688ad3 0x14543658b250981 0xe945f581568d0f))) (q (q (w 0x1a942bb8cb28ed3 0x14ee29d89428aef 0x3a466c4fb022a 0x14be5f78d6b0a5e) (w 0x7bc05b85b31809 0x6dc29740b79006 0xeba2d9c30b09e6 0xb646e048cf9746)) (q (w 0x169428685a691a3 0x234e07b87248a1b 0x2356452802d1135 0x235e30a83b51955) (w 0x225a29dc4f50a75 0x254246cc8a1005a 0x98417b48db9c4e 0x23961a28ded11bf)))) (q (q (q (w 0x22720ccc1f50331 0xce437541f588ce 0xaa43fc88dc88cf 0x12ae25584228ff3) (w 0x237617980ed1b19 0x2f72476c57b14ad 0x2e9c21748f38cda 0x1ffc075868691f3)) (q (w 0x3a343c1db1556 0x1e323ffcc4303ae 0x23cc17948fd8686 0x16862d089f491e7) (w 0x219247fc5d70bc9 0x342c071408f811e 0x8062a882009207 0x103c2f687e90821))) (q (q (w 0x236e50e88da8fd3 0x24162708133001d 0x1386482812d09c1 0x1fb2482c1311025) (w 0xf9452a47ed8946 0x27ac27f89ae87cb 0x13c53d44ff8c2e 0x24265808596809f)) (q (w 0x2436055838d0335 0x243418689ef0ca1 0xc32082c10502d2 0x1946486817d012a) (w 0x1fa2487cce5177d 0x1332026c04d00ae 0x15f44d140578d62 0x18ec36247e98c8a))))) (q (q (q (q (w 0x12ae17184aa9223 0x1eda490c65b0455 0x904175883b103a 0x14fc0eb42418ada) (w 0xf2c244845683af 0x108c67285b885d7 0xfd61e683f488af 0x10822dcc54b1885)) (q (w 0xcc26144218d4a 0xce35c85350d32 0x12fa29ac35f10c9 0xe0452d43d187a2) (w 0x3321afc35f05be 0x43c4cc41398272 0x1ae62c18ae48703 0x24123dbc6791a49))) (q (q (w 0x12da1f1c3e309e6 0x13d40f4481d8b76 0x1d744fe41e98912 0x1d7607b86710cde) (w 0x57a0b6c16d162d 0x46c43249058622 0x43608688648237 0x32dc2118bb31025)) (q (w 0x2c2c345864a9027 0xb8617088649267 0x5d60ba82930329 0x1992149c6791535) (w 0x237249cc63d0802 0x287419e82d71652 0x238c1ce493f8d56 0xc2e185886491c7)))) (q (q (q (w 0x22c24a0c2611825 0x1ef41cf8bdd04b2 0x2d8c7084259867e 0x185c46289c11b46) (w 0x74c0fb88951416 0x6440d447bd8d56 0x64647d82cf1426 0x6a625e87111075)) (q (w 0x2192167c1331711 0x7ac432436986d2 0xbfe17f886483d7 0x2192181c30310c9) (w 0xc04432483b9182 0xd761ae88648603 0x219208ac11510c9 0xbf44324305860a))) (q (q (w 0x47e173811e85fb 0x219208bc11710c9 0x44443241018202 0x1a6e34d88648223) (w 0x2192350c6a110c9 0xc24432469f8d3e 0x7be0f788648613 0x219216fc2df10c9)) (q (w 0x7c4432435786ae 0x7de0fb886483e3 0x21920fdc1fb10c9 0xb9c18a48b191ea) (w 0xc4e1738312862b 0x7f2188c2e70621 0xdb443241fd85ce 0x23064ae886486db))))))) (q (q (q (q (w 0x39a47ac9ef10c9 0x9c43240e785ce 0x250e4fd8864804f 0x21924a3ca6b10c9) (w 0x2dcc432494b95d2 0x255e5b5886492ab 0x21924accaa910c9 0x2b2c432495d9926)) (q (w 0x29e053886492bf 0x21924b2c99110c9 0x377c43249739b42 0x25e64c9886492ef) (w 0x21924bdcc5110c9 0x1dc4432430d861a 0xcce19988648ee3 0x21922b0c56110c9))) (q (q (w 0x171c432445b88b6 0x1b4e17386d28b8f 0x21924a9c95310c9 0xb9c0c241cf839e) (w 0x54e0a98864830b 0x219236cc6d910c9 0x200c43241038206 0x150e17385429007)) (q (w 0x24ba37cc6f910c9 0x21b4432492f85ce 0x25f61738ccc90db 0x219236dc6db10c9) (w 0x214c432436b86d6 0x215e42b886490a7 0xa2280c50110c9 0x144c432402985ce)))) (w 0x2de05b88648a27 0x2192297c52f10c9 0xb9c40745b38b66 0x101f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,6980034645),(5,1040455223477985427),(9,17593863946245),(13,16979255381),(15,3320792278522472734741),(17,16980287575),(18,1013431976714248337),(19,846777894210412596),(20,76170850062925117764468789),(21,73752777004220178804973716),(22,15100207189),(23,140752589643984),(24,69825901322327),(25,76472749431401102286930054),(38,70126220915314025257164935),(39,74357498236005668710121607),(41,6912925781),(42,38388006931717495716503634),(43,38387933104204405648506956),(44,302088200883787143912926838834),(52,1031445275242340500),(65,10805780496),(69,722987208043732520057752944644),(71,8412152194057900466201),(72,663550369790256805917331881988),(76,6936754982421592703109),(77,307040565540767977725334290478),(81,272378243665860954894954201104),(83,959382179619577908),(87,1819524076835184693),(88,9408965512753275568303),(89,292763115857379348),(90,549707644132965457773498335366),(91,7121289982100833992756),(93,1148541614467727558),(94,1139537714687090857),(97,1769943792292634630),(100,7674566190327542120583),(101,7674638256168252833927),(104,574473393843658247406673633301),(105,76776124661002921754230972),(106,1031441426616230041),(107,68725852823612),(108,28715161434176124608938005),(110,1013427578131185728),(113,8322211925),(115,12013756469),(116,14899929301),(120,1135033011521355909),(125,1148557008704118973),(126,3099287203109908037636),(128,84122639949876),(129,8707894651364685422644),(130,9408839376225688510609),(132,1103503968993730758),(134,10268876852),(136,84122639835188),(138,117108257234996),(139,10000310324),(140,9408830389920846110852),(141,14295408692),(142,468430992672415785),(143,7822104116319625445429),(147,572024227247915055),(156,4340950691436439894696506841768078),(159,1139541011611467950),(166,9003051565393433100421),(167,309515236103133249538357248004),(169,9445872497402972512308),(182,14027022481),(183,68725651234869),(184,463922444504342535),(185,4685909891720541315093),(186,6973666484967252861070),(187,4612181471567244927024),(188,51682885181459),(189,66800826099900788803485832),(192,127008962699430),(194,1139537705760907317),(196,1004423675800354956),(200,8117504247270386958481),(203,549710667369788644338594611334),(204,7121289988699245977733),(206,9408807865323961450646),(212,77077323008161510090875033),(213,37480279499791652702765088),(222,1148557008503054549),(230,139100905013300),(231,1044961022799028276),(235,1099002018633785491),(238,83569393803297),(240,454896551270391828),(241,3984965149811403816965),(242,69827176153135),(244,8449622217735689380000),(245,95119098552372),(247,92919806599220),(248,125905424130100),(250,139103255052384),(251,125905692565556),(253,125905155432500),(254,774711505958502453),(256,53332421566486),(257,117112150016204),(258,623991905946860888497117528197),(261,414377898989232148),(263,139103657705574),(264,70126147029208501911461908),(265,563010433339228201),(269,74357498236005667501834374),(271,572016533216993321),(272,9003074084491283415236),(273,1044953874766004359),(281,69825095983126),(282,77077581330138582339649705),(284,572016533283807279),(285,38388006895683750760710169),(287,134702926627003),(288,633902378470203586279122854079),(295,220455974060076),(296,1099005318040723589),(300,562985691106353184),(303,1013431976714764433),(305,9445872500154973249752),(307,68726724984883),(311,1139528366354497600),(314,29139474259987),(315,144128933514870791),(328,2515291169097210935354792943665196),(329,1130533264211607716),(330,1148544913941799047),(332,105014636109975),(333,9445746393866840514580),(334,1144045712361316558),(335,139103321989229),(336,572024230133956655),(337,16040902799),(340,571992889958408224),(341,1108009217821393103),(346,68723436593188),(348,2109625631959061982451267304226820),(349,1153045214095073440),(356,990898032773046412),(359,1040449725718012039),(361,29017724939481407440912404),(362,288265014660677676),(365,15436906601),(366,1013432526134952140),(367,12550823988),(368,12013690932),(370,990895282383364229),(372,71939609662750368669941926),(373,8560320698225455177864),(374,31435797993673398306627605),(380,1842001386330562566),(381,1139534415212847257),(382,846777896022474804),(383,9002857885867223318580),(384,9002857885867223187508),(385,9002839868169239298100),(386,9002857882567748780084),(387,7969961814928219381896),(388,106115288604724),(389,106115288473652),(390,140199410892852),(391,69827377619015),(392,105565532782645),(393,105565532651573),(394,101716101103669),(395,105565532651561),(396,722987208043732522256977526788),(399,139103322169537),(401,1130522268155822230),(404,83568588398613),(406,562985691106353193),(407,69827377635407),(408,468430990793498671),(409,106114214690868),(410,382845004546236437),(420,7969961819877632319624),(423,69825498570814),(424,16980295767),(425,52896740328292604724740232),(426,1139516821147631763),(427,12685107252),(428,17114554581),(429,16980091054),(430,106115557072948),(431,137451907014837),(432,139101174472756),(433,6494042131851214160008),(434,247613700556247612757293187076),(436,12684992564),(437,1139534413736378420),(438,16980090932),(440,144128933447737351),(445,2072663),(446,14610384306913283522592),(447,932341890627543176),(448,118761551667353),(449,1139538264443338957),(450,9445746396066469290144),(451,5839167529),(453,1148539963320828054),(460,562985691710398512),(464,1148557008301646014),(466,972865490711134341),(468,9003056068993060839629),(471,30528771529027800646492180),(472,31133160660864922755940356),(473,1139531663681945745),(476,76473561164705937688625340),(477,562979093835259945),(479,130300517253180),(488,604183958291987807583545737422),(489,15053106167432971141196),(490,9664471121),(497,14430101657),(498,140203236384913),(504,27808430148951556166459412),(506,574473699433001616000639090821),(507,31434469625423263170732040),(510,572016533216559145),(512,69827176046639),(513,8117540287063730061449),(514,3800484196624749502471),(525,224306412503116),(527,722987208486467894123423760388),(528,9445881510103007060183),(530,999917878962077875),(532,120960574849177),(535,1819524072808554528),(536,468430990323638319),(539,16980295892),(542,963875880353570880),(544,37480722248663321169739820),(546,12953329760),(547,495453140394188877),(550,267426484357386766872950030380),(552,15101239429),(553,8302034752147771941024),(554,137454054760658),(555,70125999554385141145075847),(557,1139511871801598004),(558,118210855846020),(559,38387453479846891496267846),(563,382841706414252057),(566,9445746394417000456352),(568,102266461036689),(570,1040455223410622617),(573,31435797993665150559920133),(576,436895898266763281),(580,125909182669013),(583,139103590523025),(591,14351972260597132320786),(594,125908847075475),(597,74357940935334443680751763),(599,140203236450457),(600,15089675365617135403014),(605,391835709717291015),(606,9408852905719489896601),(608,990910679573102740),(610,1031441426750316692),(611,14295408774),(612,9261364524272049627284),(614,3542202753600629358668),(617,563010433339367465),(618,67625804152854),(623,999917878962077846),(624,8523395679932774555780),(626,140202229817479),(639,65289853238766847010840636),(640,1013430326977044532),(642,932333093527847048),(643,1004421478589571220),(644,633902378359595182179548192902),(646,9445746396066469249184),(648,4686035998007666155573),(649,950360687451996212),(659,1567320846489067604),(661,1013431976446238880),(662,76473634987712128990503090),(663,7969961814928219381812),(666,12953559092),(668,30225285519868054475153412),(669,123709353992340),(673,64986847074670685694623797),(675,9335178530960543686844),(688,828757999954894900),(689,4649007398023202455628),(691,1148557008301678808),(692,9445746397715736731808),(696,1148557008704381135),(697,123710025187532),(699,1148538315999994006),(706,38386973832974677137629204),(713,50583239294995),(720,534854476883333206077973372969),(721,15089995133836673368108),(726,213861857525859),(729,118210453250100),(732,139102718173317),(736,2515258979331090100191407926362156),(738,98531513050719486512644174),(739,139102516609076),(742,1062977070777794724),(745,68726725288027),(747,15089828488004130512916),(748,53332622827552),(750,27203967239144241109311494),(751,563009333559468052),(754,1837537373954170912),(755,972878684850651272),(756,76775866388575340004491462),(757,9003024538846994514068),(758,1071984270166769830),(760,7969952807728964640904),(761,572025878663061551),(765,436900846203306001),(770,123709488152729),(781,69825901404205),(784,1824004580007124998),(786,9445746395516713402528),(790,125908511531142),(791,238713322386694149),(800,3320792278522472734724),(801,454899300049461268),(804,69827377799260),(805,1148555360443424943),(806,10268852361),(807,2576138397908276708167416998961184),(808,631416522355323563336361214097),(812,563005482315620372),(816,172884214057997228639926765092038360121388),(831,292756517445337105),(835,4381527874628413211676686955225129),(842,563003285440143392),(845,16980549684),(847,16443547700),(848,16443416628),(858,74357239914028594649202823),(860,9408771827179080302737),(863,9408970008657193697449),(864,105562780344361),(866,4612176960270029504558),(868,986405429000274068),(871,77077323035185857238147225),(873,626467786025566774629265080373),(875,486445939729702929),(876,7859195787042723405876),(877,8117553797861739757620),(878,140752589545625),(881,59380607868976),(882,468430992874070095),(883,1040455223746420896),(885,382838957635182617),(887,572025879132758064),(892,7859159753297231028276),(895,9003002016997009727636),(897,9408979014206107541697),(899,1153061708313116862),(900,125355601207437),(910,213856219611140),(911,572010484829167686),(912,309514329667076999896604573728),(913,218254266122244),(914,414377898519330836),(915,213858904293420),(916,222652312633348),(917,3318039),(918,224851335888900),(919,139103322218702),(920,117108257235078),(921,1153045214162190541),(922,3252489),(923,3318025),(924,959364587232329875),(925,999917325045121169),(926,3219725),(927,3318029),(928,53332421550148),(929,3186959),(931,3136216737647807332357),(932,8191210148325296963726),(933,1112516666678870180),(934,3837386691973973352455),(935,17114325164),(937,3252503),(938,3837386693622905561120),(939,37782363340203724858834988),(940,3350807),(941,486445940870750225),(942,454917993894682649),(944,3318043),(945,3350811),(946,936836693155217543),(948,7969714099905612644498),(950,3219749),(951,3252517),(952,1112492474402766900),(954,3350821),(955,3186983),(956,14352138882237063446572),(957,3252519),(958,2231322579063310783879495375011844),(959,7637821338010592051336),(960,3350823),(961,216057927548972),(962,1157565308812918976),(963,217707194990636),(964,562985691710398505),(965,222105241501740),(966,224854020571180),(969,3285297),(971,15089828479207433445385),(972,4575080794195117850661),(973,213861052039244),(974,216060075294796),(975,220458121805900),(976,1787975236655292420),(977,7231862348606625349765),(978,69827377356839),(979,4575080795294830805029),(981,3350845),(982,1040453574210543748),(984,4058752127208035393543),(985,567488191557648428),(986,38388006882170751916015677),(987,1130524467044843668),(988,14832804046),(990,4300319022560505133439245309607998),(991,3252549),(992,125909182619796),(993,3318085),(995,3187015),(997,3252551),(998,140202833780944),(999,3318087),(1001,222657145061452),(1002,14647120165776485146642),(1003,217709342736460),(1004,14757800630218742456338),(1005,32989308690452),(1006,224307217989731),(1007,3579051192005664382998),(1008,9076811514592278274198),(1009,3318097),(1011,9445602263833815384224),(1012,77380661434359820211380431),(1013,4612176964668344475698),(1014,1098998720098902164),(1015,990909028627644563),(1017,563017030140936269),(1018,3318109),(1020,14905541204447678767136),(1021,887265758219247657),(1022,3318111),(1023,1098999269854716038),(1025,7121289979352054923316),(1026,68727664648261),(1027,1013431976244936864),(1028,29140346839060),(1029,121510666313934),(1030,1139534415078260870),(1031,4685793758564567239486765115056181),(1033,1108004270019018902),(1034,1126004373065261203),(1035,314474553005945612848089907244),(1036,18135842856281025699545094),(1037,1148541615004664012),(1038,4021845122214286106644),(1039,12064742637990081839180),(1040,468396903785242641),(1041,1148557009576755393),(1043,13826097307),(1044,486445940870553617),(1050,8191223660772641087630),(1052,436871705521209361),(1053,101166680678452),(1054,68726389776452),(1055,14967038156),(1065,7121298999746992742452),(1067,8449455563653923258420),(1070,126459139391593),(1071,69827377741871),(1072,436871705521192977),(1073,7969822190145161584772),(1075,138552828133500),(1076,252569087675446006927650267140),(1077,1040457422299537541),(1078,959370087072161844),(1079,468400752277233669),(1080,9445881518899636953303),(1112,1130522268021071924),(1117,4612122915425703338009),(1118,1884265),(1119,382835107532316694),(1120,1153060609606778932),(1121,123709487726724),(1122,69827377741886),(1123,51682885672982),(1124,563009333223923780),(1125,69825297276990),(1126,1013427027905519769),(1127,30528956027997583424299028),(1128,549493036447866899),(1129,414377898519330841),(1130,1144038014773264510),(1131,1044961014946766885),(1132,1035951623716372582),(1133,309521886043745401688390279214),(1134,247606143699950350403966803974),(1135,490925348289355796),(1136,51682885394454),(1137,38387232123417757311434784),(1138,572025875709927444),(1139,9445746381770938843308),(1140,1148536666665402521),(1141,69827377725500),(1142,1148538314254712982),(1143,10268893316),(1144,9335097462319832735908),(1145,4612172442925298786324),(1146,12685000756),(1147,9224227824150016016556),(1148,38386973868998526354497568),(1149,12953575596),(1150,15089999637986056552494),(1151,37782510923143171079872532),(1152,534845713204365852970920181800),(1153,53332153114644),(1154,534848132052210340200843477128),(1155,9408965512754617868478),(1156,307038449625372706996845379616),(1157,1819524072808611872),(1158,9408839372927153684625),(1159,8560302679978654875781),(1160,38388006958742391746936878),(1161,1044961022799683748),(1162,60480052396080),(1163,1049444273005002792),(1164,9003074083391570215081),(1165,106115288473640),(1166,1819489987746766880),(1167,101709120864280),(1168,4021858626962901483528),(1169,1040450275608510614),(1170,69827377872990),(1171,572017632124526614),(1172,217707195015209),(1173,4095641104608263618604),(1174,9003002018649834406093),(1175,851272699623800885),(1176,69827377872958),(1177,9408947481861890367663),(1178,122060287959175),(1179,14563876948),(1180,572024229865324591),(1181,6789122479188201341063),(1182,9371594577066536214561),(1183,38388006724524421442379782),(1184,572013780746477605),(1185,9002839868169843277876),(1186,127008694296791),(1187,1022420481855488052),(1188,96113661366432238636785710),(1189,14429610036),(1190,69825901232176),(1191,4612172457768235868181),(1192,3320765255823988736044),(1193,139100570148916),(1194,134698496589876),(1195,77380587498732847335899188),(1196,564567155771016736374552428596),(1197,1867881),(1198,1031445275242340404),(1199,10000318516),(1200,972861642084778119),(1201,1139529467276443796),(1202,140754468642868),(1203,101715093651496),(1204,1044953874564694152),(1205,563005483121025065),(1206,1153060607593439420),(1207,1108004270019068039),(1208,118761551667347),(1209,7969862722541807771700),(1210,10402971780),(1211,1112492474402897972),(1212,140204711870516),(1213,1031430429486555188),(1214,92370050850869),(1215,4949482416688578074015010187821189),(1216,7822144650911939199040),(1217,1376361),(1218,15302197353),(1220,69825498669118),(1221,1139534415481462938),(1222,46733808001044),(1226,69825901404230),(1230,7969822190145161461893),(1231,8560320698775009263749),(1234,123709488275664),(1236,76171329691790631067287748),(1239,563007134804443172),(1241,16980336855),(1244,76473634987712128386293907),(1245,463926291520200745),(1246,3837377660034230853670),(1247,454892702644117542),(1248,69827377856604),(1251,15301845101),(1252,140204578291884),(1253,68727664549933),(1254,140750441873584),(1255,53332622442513),(1256,16980353230),(1259,563000535318700052),(1260,572010485097603104),(1262,81919790981188),(1263,1324114368627269641),(1265,4538191810746502094868),(1266,4612100396326712680473),(1268,563009333223923732),(1270,74357719601440902302277839),(1272,563000536661000252),(1275,140202498285778),(1278,382835108740366361),(1280,1031448024491663508),(1282,125359358812256),(1283,495453137709432877),(1285,125358553505876),(1286,68727664844892),(1288,9224371956932157210771),(1294,68727664451629),(1295,9003051565391419875492),(1296,1013430876867526816),(1298,130299510718512),(1301,495453140528291910),(1302,4058752127208035762198),(1303,563000534983155748),(1304,77380661434362020106969276),(1306,7674638264415596716168),(1307,69827176489054),(1308,8117414164280642797713),(1310,30225949706237499448532996),(1311,12953559214),(1312,495453140528439334),(1314,139654017376430),(1316,9445872500154570481824),(1317,9445746394417134698656),(1319,9445746396066469306528),(1321,563007134804508708),(1324,1148541614467588280),(1325,1126004373065261234),(1327,238718270792957957),(1328,1035944471051493460),(1331,468396903651024913),(1332,69827377815646),(1335,1013430876934627488),(1337,9408852906269715513494),(1339,15301681193),(1343,8117414159882596286597),(1347,1071978770998018193),(1348,6494006103054195196039),(1351,1139534415213011092),(1352,454896551270432809),(1355,3689754181594427990020),(1360,563005482785480745),(1361,7047444454062500708488),(1365,4612172464368527310884),(1366,3136320334185749331972),(1367,53332488593440),(1370,382843355748802580),(1371,563000534983155732),(1372,31131979875570177766735876),(1374,12953575550),(1376,106115355779217),(1377,37480722248671019093557292),(1379,224306882363473),(1382,69826371133531),(1383,15053115181779320029265),(1385,10805051408),(1388,387322213545590788),(1389,139103053717710),(1391,9408979022453518598337),(1393,35738154770464),(1395,53332018831392),(1397,10773348923201055662093),(1398,25995041243861188786429956),(1399,140204712845505),(1402,1139531666433941652),(1403,12953329680),(1404,68726255534148),(1405,1026918033095172228),(1407,4575211414528975290444),(1409,1139548160517644476),(1411,9003002018649834406069),(1413,1148536666665402575),(1415,3837377674879047172133),(1417,936845490254913669),(1418,9408979023552426025150),(1419,14631444625),(1421,130299510718544),(1427,563003285440167968),(1428,69827377799228),(1429,3763397025106856566790),(1430,2361457992901419450412),(1433,9408965508355497582782),(1434,727940178934488086356751859717),(1435,1153061705292939440),(1438,3542180230654153293840),(1439,127008492937429),(1440,3099395315889445421062),(1442,127008962683044),(1444,4612154448320146350157),(1445,68725651284027),(1446,563007134804615245),(1449,382828510462550021),(1450,16980123837),(1453,3837386691975785865248),(1455,1135029716073300092),(1457,468429892825489444),(1459,96114288681857373589422126),(1466,130857387729111),(1469,572024229395554336),(1470,572025876515348512),(1471,4501496501875354517541),(1473,14967038078),(1474,631425591586592153365460287678),(1476,127008023158934),(1477,572024229395554366),(1478,69826370846779),(1481,563003286044188704),(1483,74357498236005668240351430),(1485,140202699604172),(1486,9408947493957323702462),(1488,8560329700476840444040),(1491,1824027674583752780),(1492,1783495277937418316),(1493,563007134804607024),(1496,138544975421525),(1497,119861197504711),(1498,3984965149814424215629),(1500,68723839180832),(1503,1044953874766020741),(1505,972890232742617221),(1507,8117490733720645304465),(1508,6493974569610130817159),(1510,139654017458350),(1514,1643868844672458756),(1515,68726255427661),(1516,1148538315999994054),(1517,454914145603756037),(1518,563017030878896181),(1531,88859885123836129285840932),(1535,53332488167441),(1538,84122774061188),(1539,118761685311583),(1540,1076457629264707728),(1543,1044942874816946247),(1550,10268876934),(1552,6789122479188201316485),(1553,140204712829121),(1555,131403518673000),(1557,69825297277007),(1558,125908847091925),(1560,7121298999747664085137),(1561,6087988553658181394524),(1563,59380540940324),(1565,52232909922324),(1569,120960776315013),(1571,1148545463832297679),(1574,1071984270166999255),(1581,14647165178680061501444),(1583,70125593703468927250366550),(1584,1062977070777933988),(1589,436884902143926289),(1591,130307430326444),(1592,9076798001593970114695),(1596,139102651064525),(1597,53332622385169),(1598,77681453772958617790742664),(1599,7121289990348714901664),(1602,15101255815),(1604,69827377815614),(1612,16913375373),(1613,125908376821907),(1617,1071984270166909094),(1618,495453138984640553),(1619,127008022667411),(1620,7674768869354546274440),(1624,9076870068535266394247),(1626,53330676531217),(1631,9335065929974743187652),(1640,4612122903329531928601),(1643,1837528577726980174),(1645,88859885128367218314510342),(1646,7305658333200229924999),(1648,563003285440069692),(1650,15101280465),(1653,563017029805056045),(1660,9445602264933595545753),(1661,125908511531156),(1664,76473782561597640269111313),(1668,572025879535558743),(1673,1031445275242807444),(1675,9076843046387410346119),(1687,53332421533776),(1688,12839492372788973043793),(1690,436884902009765913),(1692,1040449725516685462),(1693,139102651064468),(1696,1837521980522930254),(1700,454892702778163205),(1703,454892702778335252),(1705,4575260957424149569584),(1706,25390246427772384673071110),(1710,468429893161033796),(1718,68009936535594184767242373),(1722,57179973738535),(1726,38386900045993434027507756),(1727,1022438075987951764),(1728,53332622811168),(1729,117107988676740),(1735,2140029502325107515398),(1737,572017632325853246),(1739,495453140528029734),(1742,3542193746401240399948),(1745,572024230133956687),(1746,32644834507263269157642261),(1751,3726656680787848798228),(1752,563003285440184340),(1753,572025878663061566),(1756,382835107062530056),(1757,71335183677927803335647252),(1765,468429893160902701),(1766,1842007985816510510),(1767,31131795439656287464644612),(1768,38386973868998523199995908),(1772,436884902143983641),(1774,68726725238869),(1780,4612122914324849532953),(1782,69827377856572),(1784,162179173105668),(1785,572010485164728400),(1786,382843355748802585),(1787,4021845121114304888878),(1790,572024229798355023),(1792,68725584339012),(1797,69826370871355),(1803,3837206520499544596488),(1804,9335178535360133824705),(1805,490945691066671136),(1806,139103590605013),(1807,68726725271643),(1810,1842020078028251140),(1811,68726724976693),(1813,27203708975711765798461486),(1821,563017031013433421),(1823,123315045782163743333630029),(1827,139104060448961),(1832,554003234286264358),(1833,572014334193680422),(1834,4575080794195117850668),(1835,292763115857453076),(1836,468430992672546863),(1839,68726725247027),(1841,391835709247488007),(1842,3837242549296160636935),(1845,57180980633648),(1846,35738288857105),(1855,468426593350836265),(1856,4612176961917619044372),(1857,123616465476733266517180420),(1858,563007133395296304),(1865,441403896880578610),(1868,572025877991931983),(1875,31435797989182994966487072),(1882,626471413061253009550160543838),(1883,15101305038),(1892,37480242588286357860892692),(1895,69825297104943),(1896,5922721126019523290836145675747332),(1899,631424986976103888759909777558),(1903,68726725025851),(1905,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755658 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21920ccc19910c9 0x41443248cd919a 0x19463288864820b 0x21924c3cb0710c9) (w 0xb9c482435f86be 0x1ef63de886485cf 0x21961de898d1a91 0x5425a867313f9)) (q (w 0x16bc0a64905802e 0x16bc30586d3029b 0x18d42e246d3943e 0xa8446d45c58b56) (w 0x1aac30b8da31bba 0xbda46dc60317ae 0x108a3a3c0f90e8e 0x3cc52f498d8a92))) (q (q (w 0xc6c2008e2a931f 0x37b46d1865f1c3e 0x1aac71d89251262 0x1c2c3c287069323) (w 0x13bc12047858d46 0x30ca120c3a10e1a 0x264e4ac82fd0a2a 0x185c4c98337135d)) (q (w 0x1d5c5a489509327 0xc324cbc6171bba 0x2e824ccc8f51472 0xd5c182499b89de) (w 0x252c461435785be 0x24ac0ec877c9343 0x33944a284208efb 0xf42210c56d0b4a)))) (q (q (q (w 0xf4627484a10d3a 0x394a015c4f70055 0xcec47e44e98aae 0xba414c870a8b4b) (w 0x137c62386450c1e 0x1a9c26e868f0d16 0x243447a429987d2 0x7444b942e98ca2)) (q (w 0x12842758b0a8ca3 0x44c49785d091fb 0x44e25f84c10d1e 0x2642486cc431b05) (w 0x12344d2492b8c2e 0x13bc62188c2891b 0xb745084107820e 0x19e426083cd001e))) (q (q (w 0x130c33b86b50556 0x13bc24684a1020e 0x15045d941078a7e 0x36043eb42dd8a62) (w 0x1236079813d0e46 0x130e43a810710ed 0xdec43f453190f2 0x108a298c53106f7)) (q (w 0x13bc15d8a4904c6 0x10dc38984450ade 0x14c443f84ad10f2 0x1152131c37710e6) (w 0x15bc4074445894e 0x6bc2a1453189e2 0x1b3a35ac1310a83 0x12f62b684bd0872))))) (q (q (q (q (w 0x1d4279813302ad 0x1eae3d588108d9f 0x8b2407cb7b12a1 0x1a4c262481180c2) (w 0xc2c08a869d0602 0x230e4428535110a 0x275c1a080d119c1 0x43418040d18a3e)) (q (w 0xb8439c492f86da 0x1b7e36f86308e73 0x5524b9c2e10601 0x268e007807511de) (w 0x13124d2c80303f6 0x31f418844c5821e 0x62c17349a782b6 0x269e4d3838905cf))) (q (q (w 0x7e42e88279006d 0x14244d3870a806f 0x9e647d82e683f3 0x1aac15a8ceb0cc1) (w 0x21f443f84d90c6a 0xb9e250849310ee 0xb9c09081c302ad 0x18c42e881d31102)) (q (w 0x1a7434780370a2a 0xb9c011887685cf 0x12840fc83d70bea 0x3c03486850d16) (w 0x11ac23483e70e62 0x104c305841d0816 0x326c32680d509f2 0xc442f341f98796)))) (q (q (q (w 0x102c1f3873103f2 0x326c32680d50796 0x1b7c18240d589f2 0xdc06a81fb0206) (w 0xf9c398800f00d2 0x1a3c349869d083a 0x326c32684f90816 0x10a4251898d0796)) (q (w 0x118421140698796 0x154c38588a481ab 0x1b1428582790aa2 0x199c0b08d750d8e) (w 0xafc3b4817d044e 0xcdc27c88550386 0x1c044404103945e 0x1c6c36089150c6a))) (q (q (w 0x20aa0b0c9171116 0xad41a081610206 0x25f40e985f5145e 0x373c2ed87ea8207) (w 0x89c1a286670cca 0x22a441982bf145e 0x442fa810310b6 0x1c2c45c401183a6)) (q (w 0x67c6f9876904f2 0x4445188ab0b32 0x16c401b86310ba2 0x124c345868509f2) (w 0x12e428a84770c9a 0x122c232844b19ca 0xf2c34789a908c6 0x108c23080290d3a)))))) (q (q (q (q (q (w 0x1a464d84a30872 0x258400740118942 0x193427c84b90022 0x461e584291936) (w 0x2464207843b01a9 0x13e41e5869d0c22 0x326c32684a30d1e 0xe0c06a402980d2)) (q (w 0x151a01bc68f081e 0x108c56d843b0226 0x356251868b0d3a 0x152c34e81130dd1) (w 0x1b5c41841038d16 0x40c30a802310b2 0xdc2fa80d50916 0x128427c83cb0022))) (q (q (w 0x128c03484770c9a 0x2532008c0291936 0x216c45488ad0d82 0x37cc49e888e806f) (w 0x11dc4bd80370b32 0x20c201bc8770a2a 0x8c0fa885918d6 0x1c6a06ac38f0e36)) (q (w 0x354461802312f6 0xdc380870b06e6 0x1184231840f0c16 0x10e421184650916) (w 0x3394014801112ba 0x128c250864d00d2 0xf2c342868b0d26 0x4626284f91936)))) (q (q (q (w 0x2e72014c53d03e9 0x173201bc5830d06 0x1fcc3da4069877e 0x40e2ab8a6881ab) (w 0x44e2eb84bb05f1 0x18dc1ec8a2b09a1 0x18d449341618aaa 0x7dc18241f98aae)) (q (w 0x9745be880e83ef 0x49c1cf85210a32 0xd044758bdd034a 0x15245e3425d8d56) (w 0xb9e672859c84f3 0x363a1dfc81f07bd 0x4c439d43e78092 0x13cc0988812883b))) (q (q (w 0x111635e84448853 0x234a230c3771d9d 0x552231c0f71d02 0x3942234c06d0266) (w 0x11ae31a89391aea 0x128e200827f1ca1 0x11261fd84491765 0x109e25b842707e1)) (q (w 0x4344a586cf001d 0x4c40d784f3074a 0x13164ee83048973 0x193a26cc0eb0609) (w 0x1aec1af45098c6a 0x14f66728a2086bf 0xb9a07cc0f910c9 0x13bc2b6870d0ace))))) (q (q (q (q (w 0x262c073852c85cf 0x14b623289ec81cf 0x151e18481ef05f9 0x159e31787290ff1) (w 0x38ec70583771af9 0x272c31a8c8914d2 0x157422f459d8d56 0x205222fc32f0c7e)) (q (w 0x175e1c482350d7e 0x21d2128c69704a1 0x18340e745db9762 0x1a5c2ed41cf8b5e) (w 0x7cc2d7860d0b9e 0x42c07845e790d6 0x42e1e785e681e3 0x179e44d801b1149))) (q (q (w 0x3dc4f486151b75 0x3c4420463783e6 0x21d4085860d0c6e 0x73c128887f10d6) (w 0x42e016887681e3 0x94643c81cf90ea 0x1aa31bc3e90175 0xd4a327c1290006)) (q (w 0x2e6c38543538156 0x91c42a4661920e 0x1a1629a82fc848f 0x1aee34d83610601) (w 0x102e21f843b0815 0x10fe33d86910601 0xc020f8c1f110a9 0x21da33dc67d0d26)))) (q (q (q (w 0xd740cc45b38b66 0xd2627983488333 0xc2c08082e10d75 0x406080897286bb) (w 0x56c028867b09c5 0x4bc49d40518266 0xc2c0db89a2825f 0x224c6d9889a89c7)) (q (w 0x86c1b9885d000e 0x2bec1ff84070756 0x21fc34f815502b2 0x21b41ae81010256) (w 0x16cc0db84e3001a 0xc2c21f87711006 0x10dc38a400d816e 0xeb42d984cb0db2))) (q (q (w 0xd447d81b70616 0x36401800d0332 0xd633c868d0601 0xc2c30183331325) (w 0x3a080c1c303a6 0x7ac2a385d71a2e 0x1c2fa82db130a 0x10fc3b88101112a)) (q (w 0x1aec43f86f91006 0x16cc18583010d3e 0x5f40c781548203 0x26940ff8709004e) (w 0x6dc05b885304d2 0xd43b883890e16 0x40417088030616 0x30c41348c08806b))))))) (q (q (q (q (q (q (w 0xc2c05b838910a6 0xd408082df1006 0xb43de88d4806b 0x2bec0ff83ab06e6) (w 0x21fc37c81b70996 0x342c385b30d76 0xc2c180869f006a 0x2562080c0b71006)) (q (w 0x9c473815f0b36 0x3434f81010332 0x6dc01a830b0602 0x19440074027816e) (w 0x6dc185812f09f6 0xd4006802705c2 0x2152006c10d0a6a 0x4443d402780e6))) (q (q (w 0xae087802a806b 0x3a039c24310a9 0xc6c5c640b7994e 0xbd43388dca8203) (w 0x2eca0c7c7991caa 0xfac2508c790066 0xdd4159878c8067 0xaa46e6839b073e)) (q (w 0x33c287880a8333 0xe9c0c3817d0efe 0x6a210dc0930746 0x98c0f241a989e2) (w 0x376421580568487 0x26f44ef822c80af 0x13d40eb426983b6 0xace61d855e83af)))) (q (q (q (w 0x311c11a84ab001d 0x16bc05e82950706 0x256c4c186a30d2e 0x28c205ec5f5117a) (w 0x3c405e42358d6e 0x2f645e895b1306 0x2a8a078c35110ed 0x5fc1ad8c1d00da)) (q (w 0x25c0e081930306 0x64e14986e88307 0x294063817501a5 0x25c0e080c90876) (w 0xc441b640c980da 0x11c4064818908d2 0x294063819502d6 0x160409881c100da))) (q (q (w 0x108c0c180970ade 0xc42036c9b30afe 0xb9403c836d06a6 0x25d409881c11842) (w 0x1b460e83b302fe 0x15fc21180970382 0x5445e4406d9366 0xb240c483ab183a)) (q (w 0x25c0c1806d06ce 0x26cc0e0857f0846 0x1b64e880f1083a 0x1b9203cc2e306a9) (w 0x1a9443840c78bee 0x34e45d80e28193 0x261a0a8c4f508d9 0x1a8c3f441758d42))))) (q (q (q (q (w 0x60e2be829882ff 0x24ba0c4c4ef0841 0x13c425e41958d36 0x4762ff811c8527) (w 0x24ca14ac4f30a5d 0x1a5c36942998d4a 0xc2e0d9883485cb 0x2442142c2850945)) (q (w 0xd0447943338c7a 0x49e355812686a3 0x2662174c1b105d1 0xfe422443538362) (w 0xd761ec845e86ab 0x17121d1c0f51209 0x16ac20243ad8bee 0xfe634385a087b3))) (q (q (w 0x2152165c2cb10a9 0x7ac42a42cd859a 0xb16162885483d7 0x2152168c2d110a9) (w 0x184442a43ff8c1a 0x101e3078854880b 0x2152184c30910a9 0xb1c42a422f845e)) (q (w 0x21e0438854858f 0x2152044c08910a9 0x1bc42a407d80fa 0x1de03b885480df) (w 0x21520f7c1ef10a9 0x85c42a4215842a 0x7b60f68854842f 0x21520f9c1f310a9)))) (q (q (q (w 0x8c442a40818102 0x8de11b88548463 0x215211ec23d10a9 0x8740ff4245848a) (w 0x7f610e81fc83ff 0xc52210c21d0c25 0x8741884315843a 0xc460e984d8843b)) (q (w 0x10ae2778ce50811 0x10de2798089081d 0xb5221dc69d0ba1 0x12ec2b3444991ca) (w 0x113c06b872088bf 0x27042b140d78b32 0x1c8c1be44698ba6 0x3bc1bec3d90eaa))) (q (q (w 0x51c00a82f488db 0x19cc1b2447181e6 0x12d421683c286cb 0x12ae35083048947) (w 0x12f61c686470f09 0x1d3c0c683690131 0xc3204cc1170316 0x164c394418d8c96)) (q (w 0x8640c044d98c42 0x162449c89508433 0x138e35585210ab2 0x5640ab821d0111) (w 0x7cc1e782048a1f 0x2427c83f4840b 0xfd62b788908013 0x35b2297c11b0d09)))))) (q (q (q (q (q (w 0x35fc21d454780fa 0x15f600e81e68877 0x167a2c4c61707f1 0x2efc007459b972e) (w 0x16bc14e8465009e 0xfa43538b750c16 0x1040238146809f 0x16863dc8c4288cb)) (q (w 0x16845ec85370231 0x181c2c4411991fa 0x16ce4e883b88a6f 0x3ac07b8cfb1125) (w 0x17463458ed68b8b 0x175e1f682170bd9 0xffc2d781f3133d 0x246c04489008bef))) (q (q (w 0x4440f782fc8c0f 0x84c14489bc8223 0xcf43ed4213855a 0xad4258841a8513) (w 0x5c2258c6c50c3a 0x2bbc0fa41718aae 0x246c04483488c1b 0x183e1c48cf88693)) (q (w 0xb74277818b14e5 0x62e0c483a105ce 0xa4e06482930845 0xe142b943a18352) (w 0x15a627a8568870b 0x110c21145738aea 0x13bc15d850d0b4e 0x254166827a8577)))) (q (q (q (w 0x7b42e5427b83da 0x3a0f6c6970c56 0x91a013c02700fa 0x220a03ec26d04e6) (w 0x1c43b426d887a 0x20aa21ec87504e7 0x23b4211406d80da 0x140c749419d833a)) (q (w 0x177c46b84b68a07 0x2a4211450d91a6 0x2a606580cd012e 0x1c3c48d83670c1d) (w 0xb2c162830c8197 0x14d41c481b30756 0x1b2c22645758612 0x2672226c5190a42))) (q (q (w 0x307428745a78386 0x139627984e50262 0x15dc211450f835e 0x15de27983e30262) (w 0xabc0d883d50cc9 0x2cc09087b31dae 0xca40d28467117e 0xf561b986ed1082)) (q (w 0x1a941b98b330c66 0xf4035460f8b02 0x24740a587370746 0x21040d280f7117e) (w 0x183e35b860f196a 0x18464208de910fd 0x21e428788730c1e 0x1c340c5460f917a))))) (q (q (q (q (w 0x183c0e284e48317 0x9842dd8a3c89cb 0x1d1c17b8ab50a46 0x3dc1a089e506a2) (w 0x62c420826190fe 0x6d4222853c8317 0x183c272818a8c27 0x12cc24982aa8317)) (q (w 0x1a9430985151d6e 0x62c272884301ee 0x22d20c5c8750c1e 0x17f4454820f01a2) (w 0x62c13985f505b6 0x23642fe843c84e7 0x9b2139c18b04e6 0x62c139888b0bfa))) (q (q (w 0x9b6315827a8317 0x1eca0c5c18b10e9 0x9ce14482f30862 0x3a13dc4050409) (w 0xdb44a9811100a2 0x1a942798967021a 0xf641ef8cda80a3 0x2c418642ab8b56)) (q (w 0xdb4247826d1366 0x66a058c6b70d4a 0x2ccc15180cd02da 0xe6c1cf8373054e) (w 0x1d6409440cd8362 0x125c556841b0026 0xc7419086750932 0xf645ad80cd0136)))) (q (q (q (w 0x2c443d85ab0eaa 0x2b9c5c1882b010e 0x210443c81a51a02 0x1bb435b869b00a2) (w 0x4e43f80070316 0x176c2cc84850105 0xa540cf86c310f2 0xb84007405192ce)) (q (w 0x1a7c01c8205060a 0x21ec0a7840503e2 0x3ac07780f506fa 0x20ac2138337010e) (w 0x2b9c5ff844f01ae 0x176c0d28b271726 0x144361884110f2 0x21cc43e818b0026))) (q (q (w 0x257c1f58c708027 0x14617f82fd0d26 0x158c22c8b1b0771 0x3572041c5150a2e) (w 0x4c21e409b876e 0x104429984528027 0x1244043825f0392 0x1a4426240b189de)) (q (w 0x1a7c2e685cb076a 0x23d418240cd8c2a 0x7bc08484250532 0x26844af84530846) (w 0x6d42958c85088a 0x4c0c584ef0ada 0x1a2009c8bd087a 0x21d2034c9f1076a)))))))) (q (q (q (q (q (q (q (w 0x10f41a480138026 0x301207ac5fd01af 0x3ac0aa812f040a 0x83c4508903036e) (w 0x101407a88a90692 0x3d6009891b0112 0x35e07a82db01ad 0x1c4401683a110ed)) (q (w 0x143206bc01301ae 0x208a07ac87f0bb6 0x3d4381869713a2 0x1014084c3291082) (w 0x4be43c801301ae 0x1a5c06482350845 0x177a064c70f0e06 0xca4577887f138e))) (q (q (w 0x4c097815590f2 0x22f421e40d781ae 0x62206bc0d7025f 0xb443b816d8396) (w 0x35e00980d70e22 0x332064c3610191 0x35c2ba40cd866e 0xe240ce40138026)) (q (w 0x52a04bc1c7012e 0x2aba06bc1450f2e 0x4c43a418b8a42 0x165c04185988027) (w 0x13cc420408395ce 0x66e1c1842317b2 0x101c21b83cf016d 0x6760c0821707d2)))) (q (q (q (w 0x2124068819b109d 0x3c0f9814c8337 0x108c12a84a71372 0x101c1c1869703da) (w 0x60410a82170b5e 0x6740cd82610393 0x101c35185af188e 0x25a4211419b87d2)) (q (w 0x2242798bd90306 0x2104102c3e9080e 0x91c2dd8c26841f 0x1a3c0e984b5189a) (w 0x2b6427382750932 0x51402e803d0242 0x69407c8b830296 0x132c203887910f6))) (q (q (w 0x83c4ad80f707d2 0x1a8c376819b0626 0x66e0098873040a 0x1d3c349835b11ed) (w 0x108c4fb857b097a 0x1adc0f6838313a2 0x16bc0688c4710ce 0x66c43c8013080e)) (q (w 0x83e4ad843c81a3 0x346439819b01a2 0x243c254804d001d 0x25141f4863714e6) (w 0x3440e7819b89de 0x2b7a068c013080e 0x1c3c0bf869713a2 0x8140aa887f02ff))))) (q (q (q (q (w 0x271a11ac01301a2 0x101c19485df0212 0x8d4009820501a2 0xb44418410990f2) (w 0x2c542a78b3718f6 0x3ec06588470712 0x38c433889d0e1e 0x42406880130d46)) (q (w 0x28fc40a800e8197 0x7cc1f689c904aa 0x1cc2f782cb058a 0x3ee2d786a3048a) (w 0x8fc171814d001d 0x8bc4e4825514b6 0x85451f83ab0596 0x70c55e80fb042e))) (q (q (w 0x256c044891b0dda 0x344009843d0bea 0x3d44ad40d18212 0x101c21e83291082) (w 0x34443c86c30026 0x9a065c0cb0212 0x3460ac815f0256 0x66a07dc0f70bbd)) (q (w 0x32c0858109880e 0x191c65840cb8026 0xb7c0f5800f04aa 0x254c22d8111087e) (w 0x1a8c1b6810d032a 0x311c0e4410b92ce 0x43620386a30b5e 0x274410b895f06a5)))) (q (q (q (w 0x313462385ef0c8e 0x4461f484070d46 0x5140908b8309cd 0x4ae43c8873034a) (w 0x17b430a86450b65 0xc140e982310b7e 0x16a409580eb087e 0x21ec08886910d1e)) (q (w 0x3404415836d021a 0x21cc43c8841017a 0x1a8c37686b70d36 0x8141f484070196) (w 0x232205ec87f0026 0x172c2e78615076a 0x4362d781f10d3e 0x11e423f84691725))) (q (q (w 0x176c08689c70b32 0x21cc43c8841034a 0x2f420382050d86 0x2f626580cb0026) (w 0x44603b8081001d 0x6c404a82cd019d 0x4361ff810c819f 0x1982085c4070215)) (q (w 0xe0c3a7830d0c8e 0x1adc35185af03da 0x31bc1dc412b880e 0xf94067841313a2) (w 0x20c4188477010e 0x4ac44f86031a02 0x13f442381a506da 0x1adc34d84070216)))))) (q (q (q (q (q (w 0x1bb40718867110a 0x42e05e80cb0026 0x42c28f810d041d 0x21e405e80cb0026) (w 0x337205ec0cb0aea 0xfcc10b806f026e 0x2f4084801280df 0x2f643a80bd039e)) (q (w 0xad414486170af9 0xabc3ba878d1dbe 0x69469a85e504b2 0xb1c15240cb8682) (w 0x191c10a838d0156 0x4261c7850e8157 0x37643d9863907a9 0x21045c18e5708ce))) (q (q (w 0x1adc376887d0652 0x182408482bd0d4a 0x4260978879017a 0x42e1c7850f0c21) (w 0x1e244508e590f65 0x19a43578609070e 0xd0451786d103aa 0x1bb408588670a3e)) (q (w 0x42643c8109017a 0x424085caef10e5 0x21ca00dc01b10ee 0x174447441098212) (w 0x2af435281b70262 0x4362c084f30dda 0x187433784970ef9 0x36c439285930c3e)))) (q (q (q (w 0x21fc19485df0512 0x6c08686090bb6 0x21f40978109017a 0x42630688868037) (w 0xa4a00dc01b10f1 0x6c28781a90e22 0x6c120887e821b 0x1e2419482728257)) (q (w 0x21cc3768341065a 0x43405e86010256 0x6c388816c821b 0x6e097887d021a) (w 0x1f7c420410d895e 0x4fc374412b8242 0x6c44e884230716 0x19f4680882b07ca))) (q (q (w 0x26cc1ad83e909ce 0xe3c25e86b70d46 0x182400d85810256 0x43430880bd021a) (w 0x4ac085887e8257 0x4ae36186108217 0xca40aa860b01e9 0x1b0c09588731082)) (q (w 0x21e400d810d0216 0x21ec305819a81eb 0x15c439782e68217 0x4ae43f80f50036) (w 0x42e05e896b0215 0x42c18a8a5910e5 0x2f407a801b0256 0x2f41c38877021a))))) (q (q (q (q (w 0x20ac5c1841c8037 0x1adc37688791a02 0x182400d887f0d36 0x6c0068873017a) (w 0x2f645e1842281eb 0xfa427984e10306 0x189c3d5834c8217 0x2ccc319865f04ca)) (q (w 0x2b9c1ce83730636 0x2102086c2bd15c6 0x77408685b1011e 0x2f430480f50996) (w 0x25e2086c6b70036 0x121a086c10d0036 0x1604086412b8dc6 0x189c5ea8740825f))) (q (q (w 0x197c23c82651586 0x2d7c383413f922a 0x2b9c1b9813f0c66 0x34d46ec8b530b62) (w 0x22d438d808f034a 0xaf409788ab109e 0x132c00d86ed071e 0x53607a80bd0c12)) (q (w 0x1d940aac07b001d 0x25618680950a0a 0x2b4c24784230c96 0x26cc23b8485105a) (w 0x1a9437680831296 0x23c34d86b70c12 0x6c0e680bd0996 0x192c24580948107)))) (q (q (q (w 0x26cc35b848f0846 0x68c416894b012b 0x3243528083033e 0x3d442084cb011e) (w 0x4240a6801b017a 0x117463840c9829a 0x1ec10d414d801e 0x326064887e80f7)) (q (w 0x67c0d180951059 0x5fc18b808312a6 0x2f40868841011e 0x3d435284cb0036) (w 0x422041c5810192 0x20e43f8083025e 0xa1c11383111875 0x19e434685630f66))) (q (q (w 0xdcc2a7844f0e0a 0xe742ca8599066e 0x1bb45dc869515c6 0x2d2c15e86a50996) (w 0x20aa04ac51f0c12 0x2540d381310e76 0x20c361838f0e36 0x69442080bd0036)) (q (w 0x1b0c1c7871b012a 0x160400d80bd0106 0x6c00688728193 0x18449040f58192) (w 0x158c0a78ddd0412 0xfc45a985b101de 0x132c3768841011e 0x16542cc847f08f2))))))) (q (q (q (q (q (q (w 0x3be43e851f0c12 0x29402d80971511 0x3c22e813700e2 0x2b046188b3700f6) (w 0x14d44a582e902d6 0x36c4249814c80b7 0x252c02d80eb022e 0x1bb40d18abd1056)) (q (w 0x21040cf86a50036 0x3d443980ef00b7 0x2f400d80830192 0x42c416407b8b02) (w 0x1c6c04a8599090a 0x1b0c05e801b001a 0x25603d80830a3e 0x212c2d7869f0441))) (q (q (w 0x37741da86150c2e 0x113c23f85631c02 0x132c37685950b32 0x20c03d80950a3e) (w 0x185411040958036 0x158c7008ddd076a 0x1a7c23c847f0b2a 0x25404785990b5e)) (q (w 0x2f4265801b0dda 0x1ee03d80830a3e 0x3d40ee805b10e5 0x16e2c0808300f6) (w 0x1ee08b8a7f0609 0x15da02dc05b10f1 0x16c278856d0a56 0x7da041c05b0372)))) (q (q (q (w 0x2ea04ac69f06d2 0x15b434586bd08a6 0x108c41d818c812f 0x1a9418b84451342) (w 0x62429580970e22 0x15b405e801b09de 0x215a00dc08300b6 0x6d400d408392be)) (q (w 0x14d4041401b80b6 0xe1c00d887680b7 0x179200dc875017a 0x134c76840978226) (w 0x1694437828d050e 0x179447f83430eea 0xaf46ec81a51a6a 0xf0c25a40a58c12))) (q (q (w 0x2f61da82108177 0x326439800d1081 0x3be28f881d0bbd 0x3d636882650d99) (w 0x426444800d1095 0x1662085c4ed09c1 0x3ac1a8410d9212 0x11744b88bb28227)) (q (w 0x23f427585a10232 0x128435284eb09ba 0xc5c2e341198036 0x4662c08118825f) (w 0x13421c890d0805 0xfa45c4840f0812 0x1bf2026c3c509d6 0x395209bc6f713c6))))) (q (q (q (q (w 0x1e9c17a414f8202 0xa24224415f85e6 0x5b60d7830682d7 0x9b20bfc3ff0b95) (w 0x1a0422a418386de 0xd8a0c4c4a70fc2 0xac4332418d858e 0xecc049811e832b)) (q (w 0xeac12980790592 0x1e60d983671862 0x47e2b2856b07a1 0x14f20cdc63d102d) (w 0x1e1a0d4c1310312 0x9ea0e4c33d068a 0x3fc01340818102 0x166a0aec15d02b2))) (q (q (w 0x73635383ef0ad6 0x27340d982cb0fcd 0x7765278ce4839f 0xb520f9ce631031) (w 0x7de2ad88c510be 0x1322102c0210c81 0x1a740bf42098cf2 0x33943e6417f8b5e)) (q (w 0x8460d18370841f 0x28fa10dc0630e51 0x73e4e681cf058a 0x27a110c4f90be1) (w 0xeca04fc6290c56 0x1c442b942278a96 0x8c635887d2845f 0x1c8a068c1af01a1)))) (q (q (q (w 0x397c26a898f024a 0x5bc3c386c50d9a 0x8d62a880970b16 0x22b211fc0351081) (w 0xec2120c89b01a6 0x94e290858b02f2 0x206212fc94f1555 0x373c5484261824e)) (q (w 0x34608780d084cb 0x2f61a080bd1569 0x148428c8da30fa5 0xcf432486170f16) (w 0x96c503426d8d56 0x19d4697849e84b7 0x9ee0f3876b0b5a 0xa4e31d85590ded))) (q (q (w 0xa561568e1703c9 0x108a14cc6a710f9 0xffc07383a90a5a 0x232a151c6970b5e) (w 0x12dc1c983971aa6 0xa9607b8df5096a 0xa9e404894105ed 0xac6375853905ed)) (q (w 0xb262f083e70bc5 0x53c179867105ae 0x18d412d82a6859b 0x21dc5478874854f) (w 0x47e29f811e85b7 0xe6415786570591 0xbcc30f867104e6 0x1dec59a872284e7)))))) (q (q (q (q (q (w 0x239419882d48593 0x24fa170c2891912 0x287411981f7024a 0x5fc43d42e38d56) (w 0x99c179417f90fa 0x22dc08c88a084cf 0xba608c888085cf 0x464451430790ee)) (q (w 0x1e9411543119172 0x21e2189c6ab0802 0x464442431d84ba 0x4644564321911e) (w 0x18fc1594329913a 0x1e2c49888c50ffa 0xddc6ec42b385aa 0xce43ed4285850a))) (q (q (w 0x3c6078887e865b 0x99e1a288df04cd 0x1aac20087a5137d 0x21dc5ba887a869b) (w 0xb544c4435390fa 0x31ec1618667158e 0x1e343c58441174e 0x2ffa1adc7830f22)) (q (w 0x28c37e865d19ae 0xda6319835286c7 0x105423f82d506c6 0x12a1adc78d06b6) (w 0x16541b1c143027a 0x2e9c10683dd0a06 0x1f1c2d68ac70142 0x121423f87430eee)))) (q (q (q (w 0x9ec3b587730eea 0x237400e80ed03ce 0xb5c37582f105e6 0x53a00ec6b30526) (w 0x761ad801d06d2 0x4ae220812b0ccd 0x11f44a886b116cd 0x110432e865f0586)) (q (w 0x9ee3c187af0f22 0xd6e1bc855f0df9 0x21fc43c831f10ed 0x105420b835a86df) (w 0x1ebc1a9863304f6 0x743c687831002 0x3ac16d887884f7 0x40437582f310fe))) (q (q (w 0x9ec16b83530c66 0x5456c401d803a 0xf417982f705b2 0x7b447d874884f7) (w 0x21ec20381b30b5e 0x7b6237847310fe 0x1bb443e83530ca6 0x11c200ec01d04fa)) (q (w 0x2b1c33342db8252 0x2ffa1b8cdf706b7 0xdc42de82c3085a 0x1e443c689511bee) (w 0xde44c4437d8f06 0xbcc338837d06f3 0xdf63c18e550f5e 0x37c086875d0ce9))))) (q (q (q (q (w 0xf40358129090a 0xe2e6a481450296 0x1406f806b028d 0x12dc002c6750fb2) (w 0xb0c33385bb0b6a 0xe2c0d1858b0b1a 0x1e7c39a87530f1e 0xbd46a487d70f36)) (q (w 0x21dc2038c4c8717 0x10b42de838d8b52 0x16dc00243998b32 0x1cdc0468435076e) (w 0x1e443ca87930e7a 0xe640d1858b0586 0xe2c23f86190cce 0x57c43e8ee31312))) (q (q (w 0x1acc6a482f305ea 0x18cc00e837d05ae 0x10c05f40058c76 0x2ffc02f82110866) (w 0x2b1c1b882c30346 0x1e0c3c8878d12a2 0x1e0c39487af06f2 0xbbc195408d8f16)) (q (w 0x1d7c32a81650b86 0xb5c3cf8641021a 0x11fc30c8398817f 0x12a05fc633017e) (w 0x28610683dd0142 0x1dec3e587230e8a 0x2820b2c7d70f3a 0x2863a187770f8e)))) (q (q (q (w 0xb0c3c8878f0186 0x594061c6190cce 0x50c09e81a30b1a 0x1acc07b86fb017e) (w 0x3cc076808d10fa 0x2fe00e863b000a 0x4f40b2847f0185 0x1bd463d81ab0286)) (q (w 0x3cc07680f7017e 0x2fe00e863b000a 0x1eea061c38d0a05 0x16f41e08b410142) (w 0x50c09e86550cde 0x30c2ca85910a16 0x154c4c48c7b064a 0x1acc43e80bf082e))) (q (q (w 0x3cc076808d05ae 0x18cc31d800501ee 0xa4c1be4005803a 0x286179866d05ae) (w 0x2ffc16185b50cbd 0x36457f87950cea 0xbc437b8553174e 0x111c04682d70d66)) (q (w 0x28407680f301ee 0xc9c051408d829e 0x11e41a7829318f6 0x74002808d0ab2) (w 0x2365bf82f4800b 0x328a050c2770289 0x2dfc17840a3880e 0x30e33882ec817f))))))))) (q (q (q (q (q (q (q (q (w 0x652002c00506dd 0xc09440d9890a 0x1ea41a582f282cb 0x7944c487d30cda) (w 0x11ea0cac24d069e 0x19b433886f70b1a 0x284035420d9a92 0x2ea42c687350296)) (q (w 0xbcc2d18ac684ef 0x9dc37b866d0d62 0x6541408665041a 0x18f406c8447049a) (w 0x114021828e841b 0xfc01d828e808b 0x43432d80450292 0x1994141804a8077))) (q (q (w 0x50c09e858d1aea 0xbe43e583dd0076 0x19a420d87d70b7a 0x7944c486fd003e) (w 0x3dc31e8447069e 0x1bcc1b181aa8077 0x30c1a583dd017e 0x1ea417c87cb0faa)) (q (w 0x1f4c20d87d7003e 0x11e456680ed01ee 0xa2c140865f0cca 0x111c106803b050e) (w 0x21f200fc63d049a 0x12d401dc875167e 0x21dc227865d0b76 0x2ed432e403f8a9e)))) (q (q (q (w 0xfc26640458c32 0xea01fc01d05ea 0x153c022803f01ee 0x19a433586b10dfa) (w 0x90c13188770cda 0x74002863d003e 0x12a40884005860e 0x33942b784dd0822)) (q (w 0x101c35384ef128a 0x14439401d87d2 0x273c24288e2800b 0x284327401f8582) (w 0x2b1a01dc1450296 0x2b3c32e403f8d62 0x382c3c6844111f2 0x11fc70d865c8097))) (q (q (w 0x21d205fc3690096 0x85443f882b044e 0x30c05188768187 0x165a051c63310fa) (w 0x1e3447c86f7007e 0x2fc0518e0b088e 0x7c01d80eb01ee 0x69421787370e56)) (q (w 0x28e672899a807f 0x142c3e940bf928a 0x1d7433385270906 0x1bd43788675011a) (w 0x39b416c80df01b6 0x1cdc01d81290582 0x2840a2863b0e56 0x21d206dc63306a6))))) (q (q (q (q (w 0x175c2f680c3098e 0x30e43b840707d2 0xe4c1ca8b0f05ed 0x121c16986b10df6) (w 0xa943ae809b0fa6 0x36c0d083530186 0x36e43e86330c76 0x1864046847d0461)) (q (w 0x37c32f8665083e 0x4a4160806305b2 0x51439587370076 0x2363b780a10296) (w 0x227c44e802903d1 0x6ae43f8875167e 0x157c20a844f0521 0x6ae2a781ab1876))) (q (q (w 0x7a643a8b3f10ed 0x14a473583970415 0x1d7404d8c3b0fa6 0x4dc2a781ab03d2) (w 0x200406d808d033e 0x1e2c3c387e50fee 0xfc43e832d0f1a 0x5240218090807f)) (q (w 0x1ca406182c100be 0x3dc43e842f0e7e 0x10e01f80f301da 0x21f402181a10185) (w 0x3ad2021c03f01ee 0x1bf419b8391144a 0x1b84406871880bf 0x1141e085bd0c2a)))) (q (q (q (w 0x19a402f82f103ce 0x1bdc56d89490d52 0x153c23786990dfa 0xe3c43f81e910ea) (w 0xe43b786330dda 0x1e1c3e287290f5e 0x382c3c6878b0f06 0x3cc07680430c66)) (q (w 0x21f401f80eb01ee 0x22cc08c889e807f 0x11600182da8087 0x79201fc03f060d) (w 0xddc3328e6b00ae 0xabc11c863d08c2 0x1401f830700af 0x2cfc63c883e800b))) (q (q (w 0x3ac28a8af4807f 0x4842a781450b2a 0x176202fcb89167e 0x276457387d311f2) (w 0x21cc10a81ec811b 0x256c0c08b75053a 0x34ea048c6030232 0x19b40af409b81d6)) (q (w 0x15e402684228187 0x12026cb3f0afe 0x21d2048c87d0122 0x134046c42f011a) (w 0x142fa8091034a 0x41c43c409190fa 0x21e4389829a81b7 0x256c5ba829d10e6)))))) (q (q (q (q (q (w 0x46406d887501ee 0x36e4090892282bf 0x266c25a805d0926 0x10ac67280f7076a) (w 0x13bc083894510ea 0xfa42fa815f1156 0x1dac3bc839c82bf 0x1ac1b2841f0582)) (q (w 0x52c39b803d0746 0x119c07b842f028a 0x21e4058882a80d7 0xd4c31981370a9e) (w 0x21d407b806b0342 0x57c2fa860301b6 0xc1c002887d0122 0xda002c37b10ee))) (q (q (w 0x83a01bcc470c8a 0x101c026406b86b2 0x11cc23787488123 0x6045ba85e9042a) (w 0xfa420386a70b5e 0x21ec0c781e08163 0x23ec0d980b112b6 0x924125825710e6)) (q (w 0xaea058c87d0232 0x391c38981cb19ca 0x21d206dc873128a 0x2c6058813781ee) (w 0x30ec29487bf0fe1 0x18cc37b842d0786 0x19b40ef820b156a 0xbdc0d2887506a6)))) (q (q (q (w 0x132c059864305e6 0x2440588137067e 0x132c183800510fa 0x64403c400581e2) (w 0x74c1da82e480f3 0x36bc46984b710f6 0x2c5c03c40b181ee 0x2bdc05885151366)) (q (w 0x21d407b88611056 0x170203cc31510e6 0xbdc33682d70526 0x21cc18f88788163) (w 0x17a01fc03f00f2 0x17e0838879034a 0x36042ca80bb1a61 0x19d435886f30b2e))) (q (q (w 0x353c11287dd1bb2 0x159c16c827501be 0x18bc0a2814b007a 0x1fe43fa87c30332) (w 0x18241fb4079834a 0x1e4076856700c2 0x21f4002803f034a 0x1c8c1c980a080f3)) (q (w 0x19cc24c88cb05e6 0x105420b855f1d92 0x9a45fb812b03b2 0x1e1c3f187fd0ef6) (w 0x182415e80570f16 0x132c43a832d0cfe 0x17c03c813700be 0xc1c002887d007e))))) (q (q (q (q (w 0x1946f8403f8996 0x18241168bf71022 0x9d40ea8249056e 0x21fc01f800503aa) (w 0xafc24280c4800b 0x234a01fc0670346 0x15e07b82f50162 0x117a002c00501e1)) (q (w 0x17e2ab81a502f2 0xa9c43d820d0599 0x152c4b18c2d01d6 0x13ac25085fd0c6a) (w 0x108a03cc307000a 0xa9c16640b186fe 0xf7a05dc6350bfa 0x65440f833108ca))) (q (q (w 0x2ec235847f08f2 0x1409b85fd054e 0x1e043e482aa8177 0xebc28e8d410f3a) (w 0x3162d589d916b6 0x21dc18380790175 0x1fec43d407986f6 0x13ac2a58c2d097e)) (q (w 0x128400280790d32 0x21d405dc02310ee 0x89409f82f28257 0x1424573814b0ce2) (w 0x76c07b86350c02 0x11fc09f415f83b2 0x18040a782ad08d6 0x162c51b413f8c6a)))) (q (q (q (w 0x4fc179820b0cda 0x15c0ed81d902be 0x4ac02bc0f7054e 0x1403c84cb0c02) (w 0x180402b88908257 0x28dc10380c280af 0xc46c98179091a 0x5c427481f902c2)) (q (w 0x18d430080570aae 0x132c095830680af 0x30c02b85e68187 0x1403c80bb0036) (w 0x16ac5ad82aa80af 0x4a403182d9083e 0x1f3c3b7877b0076 0x1e2c3c387370e56))) (q (q (w 0x2cc0a2814b0142 0xa1404d81a5065a 0x30b443d403b8996 0x15c01d85f90a96) (w 0x694046403b800a 0x132c18380570076 0x2c5c1638a348077 0x21c1ac81b1044e)) (q (w 0x1e600d85e680c7 0x12fa01dc03b01e1 0xeb4025408d8ff6 0x245419f847f08f2) (w 0x180415e863515c6 0xaa402f87f90f9e 0xec02b8005034a 0xa3451283b88097))))))) (q (q (q (q (q (q (w 0xcdc19f83390f66 0x152c15e8ae3073a 0x161c17480790d32 0x12c30081a5071e) (w 0x1600280570076 0x137c09a85b9001d 0x13ac41f8033126a 0x22c4fe403398f2)) (q (w 0x128a01dc0f706ca 0x1c743e184d901be 0x3dc01d876b0ee6 0x12e2e288a68077) (w 0x52c05081230435 0xf401d4057828a 0x3dc0a2814b0746 0x6d44d9853c8077))) (q (q (w 0x3c443c80798a8a 0x41c44d4005800a 0x21fa045c119115a 0x5441c24005800a) (w 0x1c5c04dc4f50ad2 0x2a205dc1b50167 0x2a6589800f00e2 0x21da061cb171582)) (q (w 0x13643e8407009a 0x262419984e31381 0x592095c931118a 0x9dc05081450ea6) (w 0x249406c858d1752 0xb5431e89391c76 0x239414486ab0256 0x2a5c2ac8c2a81b3)))) (q (q (q (w 0x12dc07788050042 0x147c07d8463092e 0x1aac02688751b62 0x141c0744021800a) (w 0x13443a40ef89d6 0x8601080f701f7 0x1f5c5948c5b0569 0xa4c17187b505aa)) (q (w 0x3cc35587f3143a 0x17cc2ab88c502d6 0x1412e80050042 0x32a209fc3070043) (w 0x5461688087162e 0x20ac0d180d70bc9 0xdc0d9842302a2 0x2204439838906b2))) (q (q (w 0x84439640d7880e 0x20ac0d185e51c4a 0x6cc01b842302a2 0x22044398359157a) (w 0x35c07980ed080e 0x14010813f10fa 0x35e00d889a806f 0x8409f80d3006e)) (q (w 0x86002813f0196 0x36201bc40518c1 0x36600280210bfa 0x163402380410291) (w 0xad416a846b0662 0x185c3b9872303ce 0x38ec4c88ba71752 0x18d46448a37143a))))) (q (q (q (q (w 0x3cc07686ab0bfa 0xc1c002802101b2 0xdc30b80428083 0xad471381d30c2a) (w 0xa0412e87b301ae 0x37a46688d3504b2 0x140208341034a 0x72428c88ea8083)) (q (w 0x3cc17c87230836 0x5e446287f302d6 0x37f42f9855704ba 0x5da021c6ab02e2) (w 0x133c2f1859504fe 0x19c43c68cdb0c72 0x5417b82f5068a 0x52c05087811c4a))) (q (q (w 0xa242fe85e5028a 0x11e29083d2802b 0x1ab4285817902c5 0xd6a050c5510936) (w 0xb0c02380a10d8a 0x1e2c39387610f1e 0x365c17940d98f1a 0x17f42c7844d1aea)) (q (w 0x2c209fc6390512 0xd64168808702a2 0x35c43988811056 0x10c0d1819f01a6) (w 0x140108041002a 0xf6c337874c802b 0x389417c8e830292 0x3b407985fd0bca)))) (q (q (q (w 0x162c12984d68087 0x38fc1d840b18402 0x17f43d88a2d05f2 0x4f410080ed01e6) (w 0xd1436a40d38086 0x34c31c80d90d8a 0x4f410080b102de 0x5407980430346)) (q (w 0x1042fe8161000a 0x1402080cb0042 0x865c48876802b 0xa84026875710e9) (w 0x1aac13d86cb1b46 0x1401e893f04ce 0x180c01d80fa807b 0xf60a58145007a))) (q (q (w 0xec43e802110e9 0x514090803d0c92 0x6fc04d4021800a 0x35c44e88a50e22) (w 0x243c3d6403b8116 0x13bc1f4856f007b 0x6c45688a5128a 0xc84203803b095a)) (q (w 0x54010804185ce 0x30457584628043 0x30ec2af832f0cc6 0x7940d689250516) (w 0x20043b384010c7a 0x1d643a9876d0f06 0xe8c0a381290ea2 0x1aac001800101f2)))))) (q (q (q (q (q (w 0x12da000c28904ce 0x103416983b50a46 0x29143298bcd0896 0x24c4492816b04fa) (w 0x1041a986ed0c66 0x9f405a4003880e 0xdcc0b5854f0896 0x148c4988925099a)) (q (w 0xa24133851b0336 0x236c0018077010e 0x28f2021c87d0082 0x270446984b70c3a) (w 0x1740a381210086 0x21d400088db0006 0x14133804d10fa 0x840cf80150082))) (q (q (w 0x228408388968003 0x86005804e8007 0x22a444e80911125 0x13bc1fa803c8083) (w 0xf6083894507d2 0x82410184550845 0x14fc27a853b14de 0x2244026c1b50087)) (q (w 0x1040018407007a 0x407580f7002a 0x1d6402281e68003 0x1f243e882f50eda) (w 0x119472c83df0ce2 0x99c170816b061e 0x18d44c886171912 0x62422940038bfa)))) (q (q (q (w 0xe0018306807b 0x4dc43b81070095 0xc31a89910c2e 0x42fe8005002a) (w 0x10401d83208083 0x14000800301ee 0x5fc1284001802a 0xbdc6f6861503a6)) (q (w 0x44417540038996 0x21ec29f84f50fde 0x6cc0018337080e 0x48c391400390fa) (w 0x15c05c8147024a 0x2d343c786670586 0x36743c587870e4e 0x19240f18da30542))) (q (q (w 0xa2413386170c06 0xc128403b8d56 0xa240fb84cb0076 0x372001c02d04ce) (w 0x21e400181b50166 0xe26586c30dda 0xee0d9822f1101 0x35c01d806b111d)) (q (w 0xe0018879005a 0x1bb405d81b30085 0x132c361887904a2 0x54000800301d6) (w 0x13443c403b800a 0x3dc075803b01ae 0x1400a80010006 0x19c423883188007))))) (q (q (q (q (w 0x1e341708e59099e 0x106c49f876f05f2 0x38ec3d886170fae 0x18d45348a1d1322) (w 0x1aac2fe8c890062 0x1ac440403186ba 0x14c06b88790077 0x1400080030062)) (q (w 0x744424001802a 0xed46d240039116 0x185c07584c109fe 0x13d429f8a011166) (w 0x4941f0401d81d6 0x156c24d823309a2 0x1d1c15840318832 0x1fd4018852501ee))) (q (q (w 0x2bc50e861d0f9e 0x49c4758b291bda 0x35a018c3410d56 0x21e401dc02d0076) (w 0x17f42ce40318062 0x76035801c8083 0xd041a8832d04e5 0x7443c40438bfa)) (q (w 0x14c02080d70086 0x13200ec0310bfa 0x5400e403181d6 0x21d200ec0050002) (w 0x5443c80f70062 0x16ec09382b08083 0x99c1a88ab505ee 0x21d2021c3410e8e)))) (q (q (q (w 0x1bb41c786c30176 0x1400080410086 0x74183801510f2 0xe7c0cf809a8003) (w 0xe3c1a08717057a 0x228200ac6ed0d86 0x153c1118a370c16 0x339429f88070ffe)) (q (w 0x227c1e584890d3a 0x13d435581bf0a6e 0x140008015110a 0xaf43774015820e) (w 0xcb409387570c12 0xd0407b89d704ce 0x39fc169401d90ea 0x18d453482b31c76))) (q (q (w 0x182414482670d56 0x21ec010887c8083 0x161c37688db0082 0x3dc00e887709de) (w 0x1400080150986 0x37c1708058802b 0x1c8c0a283df05b2 0x154c5d4858d0f96)) (q (w 0x19403089251c76 0xb54189863d1272 0x182414482670256 0x7635582930cb2) (w 0x1f4a020c31d10f2 0x1e2c31189891716 0xd341fc82b505aa 0x13ac355887b03b6)))))))) (q (q (q (q (q (q (w 0x84c136404394ee 0x1aac50e86091542 0x12e16a812a808b 0x14540e986150875) (w 0x13e0b782b51c4e 0x1844928e3b1ba1 0x13c02583130c7a 0x2274022889f0796)) (q (w 0x1163558a1d0c12 0x11467d804310f1 0x3ac07980ed143a 0x10618e86ab0082) (w 0x21e412e81370039 0x5400280010082 0x761a08260802b 0x234439480650591))) (q (q (w 0x1e343c38c890fba 0xa24304816b0f16 0x1aac50e8e63003a 0x19c71d8b3c8083) (w 0xa5431e89390aba 0x740fb804110be 0x28743048e630512 0x18242c480310d56)) (q (w 0x21d200ec4f50b0e 0x30ac74c4031805a 0x7401840418aba 0x760028001002a) (w 0x135c25886571cc9 0x4f40a18e270402 0x36cc0b5804b02f2 0x17cc684855700be)))) (q (q (q (w 0x28743048879012e 0x5400e80410d56 0xc1c00ac001000a 0x3cc21687a0803b) (w 0x196452981c904be 0x2a840ed82130c2e 0x19b450e40318c12 0xec00e40418776)) (q (w 0x6c120403b802a 0x11658b80a88087 0x28bc09e858b11c1 0x1b52025c2f705e2) (w 0x4f406980b10cae 0x76402082ad03e6 0x7ca02bc0970096 0x25c0208ab7027e))) (q (q (w 0x182402b82b880b3 0x25c02581d90082 0x16602c887c80af 0x50c027805710f9) (w 0x2d1402c80eb01da 0x12c0e9887b0796 0x12b40188879012e 0x7400a803b0086)) (q (w 0x1b12025c0050002 0x11c3af86cd0142 0x19c408e878d049e 0x18240b080410cda) (w 0x2ae4494822a808f 0x18240a381230e46 0x2b1c742404f9cc6 0x127407040578836))))) (q (q (q (q (w 0x15c3b1872d02ce 0x13c11281410402 0x584023898f05ea 0x135c2aa8234808f) (w 0xab455c8b2b0092 0x4f40a1822d0452 0x12607980ed05de 0x182411682c91251)) (q (w 0x1940a08868809f 0x9d417a8673009e 0x2d1443e404f9cc6 0x398c023804f03a6) (w 0x12404b80410c12 0xcf4304809710f6 0xc443c804b0082 0x5401d8043095a))) (q (q (w 0x60028001003a 0x160b48135032d 0x24b2000c0011081 0x25bc3dc84230cee) (w 0x3a4263857f0af2 0x5627584a101de 0x38c003849500a9 0x185c08984fe803b)) (q (w 0x13bc01040318682 0xee03588508043 0x14c2020c14f04c9 0x9c0ab4043838a) (w 0x13c409881b90016 0x246c23a400b8002 0x17dc08f810a808f 0x227c04480be8093)))) (q (q (q (w 0x180c2fa8001140a 0x9c2d3800e8097 0x9e0ae812d0266 0x4025819d10ed) (w 0x3ac005404b90fa 0x22420380a28017 0x10c43e404f928a 0x15643b8001071e)) (q (w 0x402380430001 0x151c007404390ee 0x574530812d0266 0xcf41a2863d132e) (w 0x13c46f689911b46 0x185c355891b03a2 0x222c00082fb116a 0x12c02a8043115e))) (q (q (w 0x13c173404390ee 0x10e43b80010086 0x21e2023c3411651 0xd2400040438086) (w 0xffc00580bc8097 0x55c11b81588017 0xfcc26d8c1d11e2 0x167c0e685e90846)) (q (w 0xa8c07381c50a8a 0x21d4005887f0d2e 0x1a9c1ff84f10232 0x2e00080490b5e) (w 0x247c43981d1004d 0x2c00084f10276 0x21e443e804310ee 0x9e0c288668017)))))) (q (q (q (q (q (w 0x40dc86ed0165 0x246c43186068087 0x13e48d80d08093 0x21e427b80230086) (w 0x9a021c0010016 0x9e00584cb008e 0x22427d85a70091 0x9c4c080dd1236)) (q (w 0xb42658043112a 0x9e005800110f2 0x3c443d895b0061 0x1ac38b40318996) (w 0x40dc838f0136 0x11e08780008087 0x9c06b80230085 0x10e0058879005a))) (q (q (w 0x35c27b804f111d 0x1260008879005a 0x10c024806b10f1 0x21e4016802701ae) (w 0x94400080110016 0x9e43e800b0996 0xb3c21b83cd016d 0x443b840707d2)) (q (w 0x400884f90062 0x10e0e18220805b 0xb448f808910e6 0x10a016c0010276) (w 0x6c44040438112 0xcd44634049805a 0x21d438f85571206 0x12401685d5004e)))) (q (q (q (w 0x25a4214402790ee 0x13cc044840707d2 0x42ea80270532 0x4427c8030804f) (w 0x10a016c8730002 0x21dc000802d1236 0x226c02988b6805b 0x4e013802d0026)) (q (w 0x155c43e801d10e9 0x944009802d004e 0x1ad2009c877005a 0x760098001008e) (w 0xf8c03681a7003d 0xc1c000801310fe 0x21d2016c0130996 0x132c01683070a22))) (q (q (w 0x76439801d0026 0x20ac23b82c11299 0x15bc16e80250b3e 0x132c00586050372) (w 0x4009887909e2 0x2222016c01d10fe 0x19dc341897f132a 0x3943f0800f07f6)) (q (w 0x940cb853d1442 0x13c464282dd0a86 0xf5c2b781b90262 0x221c44680010c0a) (w 0x132c00e800b005a 0x7140d4400b8026 0xca42788545004b 0x74000800b0622))))) (w 0x92005c0130996 0x21e447584f10a2a 0x9600980010682 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,8301899580378618265640),(2,67103352950413652403552390),(3,6980034645),(4,70126184003809827041116293),(5,864759305155813416),(6,12953264180),(8,15369674905),(9,14361731112),(10,1761493),(13,2089172),(14,864748309569773608),(15,4685941422414148927505),(16,1144041314314887383),(17,16980287575),(18,4686035997456568066088),(19,15502581800),(20,1139532216122646624),(21,1099002018432221337),(23,140752589643984),(25,16980304085),(26,14295441508),(27,1062975420436348968),(29,1013427024348299288),(30,68010268680587348486127766),(31,436871705521168396),(32,1416266118439661635280398022922181942897336324),(34,981881486528626833),(37,118210452430888),(38,15101239444),(40,609140251994726333643394154548),(45,1031430429889052724),(49,9408979005405517717544),(52,70126146885093315647807548),(55,1040449721154461736),(57,8560118003803140194344),(59,9195020328),(60,16980386007),(61,73752592410659409078820916),(62,8744801627218558124072),(64,1135033010111946792),(65,1031427681109983284),(67,9731907624),(68,10268778536),(69,118205956489300),(70,4949452702198146668742014006632489),(71,8412152194057900466201),(74,1031422182813761588),(76,1148522918474457140),(79,9335119980312466137220),(82,37782510923156366561714201),(83,959382179619577908),(85,1148544910317723688),(97,8043649713130767007889),(98,172880724449120225729424099012614637690900),(99,56631627538511),(100,4295393304),(102,574473395282612384192801513524),(103,936843839980765224),(106,314474553411792001818159595581),(107,14228111444),(109,1139537714418999360),(120,1753212),(122,68727664771117),(126,3099287203109908037636),(128,69826370838587),(129,572025879065796695),(130,9408839364679943987252),(131,15101255893),(132,1026875694917255192),(134,37480279454750158468251680),(136,9799016488),(138,117108257234996),(139,10000310324),(140,2089175),(141,14295408692),(142,56631425884201),(151,9335011873580980273193),(156,4340950691436439894696506841768078),(166,9076798001593969688708),(169,9445872497402972512308),(170,80274080735366),(182,972895729361297544),(185,4685909891720541315093),(186,990910679573217332),(189,66800826099900788803485832),(193,1139536611417137192),(197,68725986926624),(198,6457081081462711713832),(201,626471413061293559543624073380),(222,1148557008503054549),(231,140750441873448),(235,134155519828115),(238,9445746394417134706848),(245,95118829191208),(247,90718635196456),(248,125905154768936),(250,139103255052384),(253,125905155432500),(254,774709854475821097),(255,1026915284114505769),(258,3320792278522472734757),(266,127005338427432),(267,127004801294376),(268,1040457422433804423),(270,105565531840553),(271,572016533216993321),(272,959367886438342792),(285,38388006895683750760710169),(286,6789194543930004275240),(287,14295007256),(290,8560118009300832550952),(291,8560118009300698333224),(296,14363033696),(301,60480119349293),(311,1139528366354497600),(316,7859236316688711581841),(335,139103321989229),(340,571992889958408224),(354,106114751782952),(357,106114751766568),(367,12550823988),(372,1761406),(382,846777896022474804),(383,9002857885867223318580),(384,9002857885867223187508),(385,9002839868169239298100),(386,9002857882567748780084),(387,1032278),(388,106115287646248),(389,999905232027787406),(390,140199410892852),(392,138546921832534),(395,105565532651561),(401,1130522268155822230),(404,123153758814294),(426,71335220530913249177690252),(427,1098981124422664244),(428,17114554581),(431,139101174456372),(432,139101174472756),(436,61029741264982),(437,1139534413736378420),(438,16980090932),(445,1015895),(447,932341890627543176),(448,118761551667353),(449,1139538264443338957),(451,5839167529),(466,972865490711134341),(476,76473561164705937688625340),(479,314467903397397369279287451654),(492,463926289104052231),(497,14430101657),(498,140203236384913),(504,27808430148951556166459412),(510,572016533216559145),(514,15638241320),(515,15638257704),(517,1067471872701546632),(528,128108541542441),(530,999917878962077875),(532,135254360293529),(542,14363033704),(552,15101239429),(553,8302034752147771941024),(554,137454054760658),(555,70125999554385141145075847),(566,170158465513752716510522844070335540797444),(576,436895898266763281),(594,125908847075475),(597,7859159749997756579892),(604,14429659188),(605,391835709717291015),(608,990910679573102740),(640,1013430326977044532),(642,932333093527847048),(649,950360687451996212),(663,959372835851370548),(666,12953559092),(667,7969952775289411379241),(669,123709353992340),(672,7932964726946269397045),(688,828757999954894900),(698,140200684978216),(706,38386973832974677137629204),(739,139102516609076),(745,68726725288027),(749,138552692973661),(750,27203967239144241109311494),(757,9003024538846994514068),(765,436900846203306001),(770,123709488152729),(781,69825901404205),(786,9445746395516713402528),(790,125908511531142),(800,3320792278522472734724),(804,69827377799260),(806,10268852361),(816,9408965512754617745598),(847,16443547700),(848,16443416628),(860,9408771827179080302737),(868,986405429000274068),(877,8117553797861739757620),(878,140752589545625),(883,1040455223746420896),(895,9003002016997009727636),(921,1153045214162190541),(924,959349193935314996),(925,999917325045121169),(933,1112516666678870180),(935,17114325164),(941,486445940870750225),(977,7231862348606625349765),(987,1130524467044843668),(988,14832804046),(992,125909182619796),(1014,1098998720098902164),(1023,1098999269854716038),(1027,1013431976244936864),(1037,1148541615004664012),(1040,468396903785242641),(1043,13826097307),(1044,486445940870553617),(1052,436871705521209361),(1054,68726389776452),(1072,436871705521192977),(1112,1130522268021071924),(1118,1884265),(1120,1153060609606778932),(1126,1013427027905290292),(1127,30528956027997583424299028),(1141,69827377725500),(1143,10268893316),(1146,12685000756),(1157,1819524072808611872),(1161,1044961022799683748),(1173,572025879535616101),(1178,122060287959175),(1179,14563876948),(1185,9002839868169843277876),(1187,1022420481855488052),(1189,14429610036),(1192,3320765255823988736044),(1194,134698496589876),(1195,77380587498732847335899188),(1197,1867881),(1199,10000318516),(1202,140754468642868),(1203,101715093651496),(1206,1153060607593439420),(1207,1108004270019068039),(1211,1112492474402897972),(1224,572025879535648872),(1226,69825901404230),(1227,309516445619280200825825509420),(1232,123709487611956),(1236,76171329691790631067287748),(1241,16980336855),(1245,463926291520200745),(1248,69827377856604),(1251,15301845101),(1256,16980353230),(1260,572010485097603104),(1280,1031448024491663508),(1285,125358553505876),(1286,68727664844892),(1312,495453140528439334),(1317,9445746394417134698656),(1331,468396903651024913),(1332,69827377815646),(1347,1071978770998018193),(1376,106115355779217),(1385,10805051408),(1389,139103053717710),(1393,35738154770464),(1395,53332018831392),(1398,25995041243861188786429956),(1403,12953329680),(1404,68726255534148),(1409,1139548160517644476),(1419,14631444625),(1428,69827377799228),(1430,2361457992901419450412),(1449,382828510462550021),(1450,16980123837),(1453,3837386691975785865248),(1457,468429892825489444),(1474,631425591586592153365460287678),(1476,127008023158934),(1491,1824027674583752780),(1493,563007134804607024),(1497,119861197504711),(1517,454914145603756037),(1535,53332488167441),(1539,118761685311583),(1543,1044942874816946247),(1553,140204712829121),(1558,125908847091925),(1563,59380540940324),(1583,70125593703468927250366550),(1597,53332622385169),(1599,7121289990348714901664),(1602,15101255815),(1604,69827377815614),(1612,16913375373),(1618,495453138984640553),(1619,127008022667411),(1631,9335065929974743187652),(1650,15101280465),(1664,76473782561597640269111313),(1673,1031445275242807444),(1692,1040449725516685462),(1706,25390246427772384673071110),(1727,1022438075987951764),(1745,572024230133956687),(1772,436884902143983641),(1782,69827377856572),(1804,9335178535360133824705),(1806,139103590605013),(1875,31435797989182994966487072)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755658 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x4c4016c56f0079 0x221c27881c50c0a 0x2c00e8001004a 0x4c26583070026) (w 0x2c01388bc8017 0x2c02580128017 0x8740b680008017 0x3fc2a040138016)) (q (w 0x1d40078001025a 0x13cc000801300fe 0x2741aa40138002 0x1a2419181fd0706) (w 0x18a41e386e90326 0xe944d989d10846 0x4c4279800b06ce 0x41f18013036e))) (q (q (w 0x1a64046401d8d2e 0x2c250803515b6 0x9600083e309e6 0xef4520811d0081) (w 0x21ec4dd85ab0c36 0x21fc0128875003a 0x4c31a800b071e 0x1cec002800e803b)) (q (w 0x29a42a783a5126a 0x4c4279887d003a 0xc1c0098001036e 0x38642ed40058996) (w 0x21e443a84b30a2a 0x19340ab840b01d6 0x10a4191867d0926 0x329c1f48d391712)))) (q (q (q (w 0x4c427980050d4e 0x160098001036e 0x13cc002802d0c09 0x4c00081b70262) (w 0x14304800a800b 0x2009c0f1000b 0x24dc29b401d806a 0x4c2568001003a)) (q (w 0x6002843d0016 0x1636482790845 0x600586090001 0x1bb4005c71912c9) (w 0x2c0a009c0010b0e 0x25ba00ec00106da 0x18b427584050e96 0x40f884a10796))) (q (q (w 0x9e184852e804b 0x41c785870015 0xb616282548017 0x32fa005c6ed0015) (w 0x303c32e403189ea 0x21c33086330bc2 0x22943ad88310e9e 0x2e01185fd0016)) (q (w 0x9bc1b08309128d 0x16a4018889d0016 0x18ac31486890d1e 0x1d2c62f89130c2a) (w 0x16c41e58405006e 0x8c01281f1095a 0x21fa005c00110fe 0x16c411f40259c3a))))) (q (q (q (q (w 0x1a4c03d809e8063 0x344c0c3801d008a 0x6cc36d87b7074e 0x171c08d8965094a) (w 0xd841e5869f0a96 0x4e43f80130002 0x2c6118001025d 0x8c00988a50022)) (q (w 0x2802005c02510fe 0x227401480010236 0x21fc01180250016 0x461ab82548017) (w 0x1ce2009c9470b95 0x14d4002401d8002 0x41409c40058002 0x160c05686b90616))) (q (q (w 0x71c1ac8005162e 0x1600083890236 0xc240e74025904a 0x9e00080268053) (w 0x2546bf85490c61 0x1a4400586c30236 0x101401b89130002 0xd600081f10796)) (q (w 0x26a464c8443030d 0x1a7c1e5860b0b92 0x46c2d7800b0d86 0x1f0201bc5350002) (w 0x8ea01ec0010236 0x18b42758515180e 0x21dc183800b185a 0x10601888790002)))) (q (q (q (w 0x31ec43e8af7006d 0x21cc00585570206 0x6407e40378002 0x299c43084bb0246) (w 0x40d18839007e 0x64002882a8033 0x21cc01b8881000b 0x4ec2568609014a)) (q (w 0xd4000800b0996 0xf401888790082 0x429f81748017 0x1a406689c08033) (w 0x425c40318002 0xde4208877006b 0x4423800d1109 0xfe00080c8807b))) (q (q (w 0x22f42b0821500e5 0x2c21e84050112 0x44b381f10996 0x10e1c388748083) (w 0x210400580370082 0x9ac03e8012806f 0x40f882470d3e 0x22040b985848027)) (q (w 0x532020c01b10ea 0x18a408b84230afe 0xee44b689570d02 0x252c4d9836d1182) (w 0x42023c0010d3e 0x2b41bf817b052e 0x6c45d98b17150e 0x26cc4e8854d0306)))))) (q (q (q (q (q (w 0x404381f10d3e 0x145402385da8023 0x255a023c5870016 0x242c07583370022) (w 0x2e9c415887f07e2 0x2ffc018854f0ab2 0x7c420280470b2a 0x161c43b838f0e32)) (q (w 0x10443a830715ce 0xdc0d2800b0036 0xff443e40118002 0xee404182190c2a) (w 0x14542ed804702a6 0xc5c2c3800b0d3e 0xc600080370276 0x156437a825b12a1))) (q (q (w 0x37641ba80310b2a 0x2b8c30482bd066e 0x276457380110552 0x1c6443a830710ee) (w 0x161c1c781a50082 0x46005801b006e 0x112018c00106bd 0x2b0400089b31296)) (q (w 0xa2020c1bb0062 0xb2014c7150002 0x1dc16f82470026 0x1a7c29a805b05fe) (w 0x4184840503e2 0x2bb2009c01110e6 0x2084430883916a6 0x32241b440458346)))) (q (q (q (w 0x1ea41a3831b0202 0x8ec07a861d174e 0x176c35588eb1382 0x21cc2d8804110fe) (w 0x11441588770022 0x10c304801b1102 0xdc00588750026 0x1c40aa40118002)) (q (w 0xde00083028027 0xc12021c0010601 0x417e40458002 0x126000811a808f) (w 0x1a7a025c0010d41 0x416f404f8002 0x15600081fa80a7 0x23d202bc0011161))) (q (q (w 0x44a140598002 0x176000894a80b7 0x14d202fc00112a9 0x404740618002) (w 0x19e00080a680cb 0xc32034c00112ed 0x4596406b8002 0x1c6000836a80db)) (q (w 0x2332039c0010a25 0x42e340778002 0x1fe000850080fb 0x257a041c0010229) (w 0x44d0408d8002 0x36000800c811f 0xc22048c00112cd 0x40f740958002))))) (q (q (q (q (w 0x26e00081ea812f 0x14204ec0010ae9 0x425540518002 0x2660008098813f) (w 0x1ea050c0010211 0x4052407b8002 0x6d401786248003 0x109422a8452805f)) (q (w 0x154022868d0d26 0x13c030808f011a 0x13bc642856f037e 0x13e00d88a4808b) (w 0x20202ac05902f9 0x3214047808d00f2 0xba02cc01110f2 0x1bb427787170e66))) (q (q (w 0x21e4652847700f2 0x1641c786350bfe 0x21e4376802110fa 0x21ca010c2e90022) (w 0x4443c8021008a 0x2e005801104a2 0x21d2008c0151125 0x2102010c877002a)) (q (w 0x1474753402f806a 0x3145ad85dc808b 0x276403285ab07b2 0x17ea022c00b008a) (w 0x209c02a40598ab2 0x1e8c282818d0792 0x3c04680970126 0x17400981b100de)))) (q (q (q (w 0x7c022882b10fa 0x1940d2887b12b6 0x8401788790016 0x31fa009c87710e6) (w 0x95416280610366 0x18404d804300a6 0x12c04a8049004e 0xb2c04d823c803f)) (q (w 0x25c0234021812a 0x7c4224027801e 0x1f4014401f801a 0x2d6c1df402f812a) (w 0xba021c5ab132a 0x142022c0130dda 0x4345b181d300d2 0x31ec02c84850a9e))) (q (q (w 0x30c41781a317fe 0x6cc5aa889500be 0x22644d9805d0062 0x9a023c00b1416) (w 0x2540234027811a 0x7e009801f008a 0x7c37686c30051 0xbc449401f8026)) (q (w 0x7e00986ed003e 0x3403280151089 0x44005801f0026 0x5637680288023) (w 0x85c010802d0489 0x1740188111004e 0x7e2038b55012a 0x10a010c38f007d))))))) (q (q (q (q (q (q (w 0x21f401c81a30902 0x10400f80271056 0x2d54010809500ba 0x54005887b12b6) (w 0x4643c80130022 0x2c1c78065007d 0x21dc009801110f2 0x4e02d81fe8023)) (q (w 0x35200ac37b0021 0x180c6d18b290ba6 0x7e30b86ab0aae 0x7c010c00b10f5) (w 0x4643c80150022 0x7fa00ac0490099 0x61c03d809f04e2 0x7e00580490096))) (q (q (w 0x4e0058013006d 0xa643f80790021 0xd0c083899710e9 0x37b46d1863d0676) (w 0x21ec4ad89c71322 0xa400586ab0022 0x254038402990ee 0xa016c87310fe)) (q (w 0xb2001c0110052 0x21fa016c0110052 0xb410f8873053e 0xb600880290042) (w 0x21fc43e80db0021 0xb60148877005a 0x18d42fe892b0041 0x9a001c003005a)))) (q (q (q (w 0x321404a806100ba 0x21ca001c0030022 0x1b9c00840278052 0x87c008887d0396) (w 0xb432485150c2e 0x21dc0018021004e 0x256c00a843c8007 0x2c00184cb0022)) (q (w 0x7c34985ea8007 0x14fc02580490396 0x224110401180c2 0x464428401f8122) (w 0xc0488027908e 0x9e00180268053 0x23bc04b807300cd 0x20c04484f902b6))) (q (q (w 0x20c40248062805b 0x1adc2fc804b1a02 0xc01981f5114a 0xc4401988a5037a) (w 0x841bd80030016 0xc60018880805f 0xbe01780338036 0xa601380290059)) (q (w 0x9c0148035009d 0x5c32040278006 0x2be40c585d31aaa 0x2d6c1ec84ad0c2e) (w 0x5e2fc85ab034a 0x147c4678bdb08d9 0x35a014c1a50bf2 0x9c0178029002e))))) (q (q (q (q (w 0x20f200bc0030042 0x14fc02484c1076a 0x774525402789ea 0x13c27781b50e2e) (w 0x1b0c1c780270036 0x5c1948021005e 0x1d6c41540178006 0x2c00f81c1138e)) (q (w 0x12c017802b10f2 0x17e400b800701ae 0xc42080910042 0x62c2e98204803f) (w 0x1c30b8af9186e 0x17e40d285ab16b6 0xa401388788053 0x17e400380d7003e))) (q (q (w 0xc00b8021005e 0x2ac067806a800f 0x1ffa00bc087162e 0x21da00fc11108ae) (w 0x7a010c0310232 0x75c29f87ed0a76 0x7e27a804b0092 0x1d6c4158359002d)) (q (w 0x271c4ad801f10f2 0x3c400584070036 0xc408c800710fa 0x31c1028c36800f) (w 0x21ca00bc617107a 0x2740184007800e 0xc06b4007800e 0x1d400e800e8037)))) (q (q (q (w 0x13e402483a502ae 0x206c403400f835e 0x71403f807719ca 0x4e3498012803b) (w 0xc428800d111d 0x21400488ee803f 0x21342108837001e 0x2e12004c00b000e)) (q (w 0x23bc2c180570132 0x1bfc27c800f0f72 0x5c1f2887c801f 0xe0423f882b0846) (w 0x24dc41485d30fda 0x21044e38bab0106 0x84011887f10f6 0x12c15e860910f2))) (q (q (w 0x8600580070062 0x21e40788001060d 0x600180070232 0x35a013c609000d) (w 0x1b72010c0030042 0x1dc01184230e2e 0xe3c42888a500fe 0xc01085870116)) (q (w 0xc00e803a8053 0x6e00d80210052 0x1c00580650651 0x400d40218006) (w 0xc06b80150062 0x12c006800e8003 0x94421400d8092 0x5c0048ad3001a)))))) (q (q (q (w 0x21e401388290ba6 0xf4011887f0c2e 0x28406b801f0232 0xc00580070002) (w 0xab4357806c8013 0x2eac50686d5056e 0x185c004847f0a42 0x21e406b802310fe)) (q (w 0x46401e80a1004e 0x2c0038001003e 0x7442140098006 0x24003801f0022) (w 0x26001800101ae 0x220443c800510e5 0x4ec06b8001004e 0x1c00480210996))) (q (w 0x4c00c40018006 0xc5c27a804908a2 0x35c00880070096 0xc00480010276) (w 0x1984ad000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h27 h28 h44 h58 h59 h60 h64 h78 h79 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u56 := (R (R (R Z4061 u27 27) u91 91) u120 120)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3757,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z934 u81 81),(R u100 Z1855 100),(R u60 Z2656 60)⟩,⟨⟨(R u100 Z183 100),(R (R Z4064 u27 27) u91 91),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1131 21),Z2026,(R u121 Z2935 121)⟩,⟨Z488,Z1337,(R u37 Z2278 37),Z3258⟩,⟨(R u78 Z720 78),(R u79 Z1582 79),(R u79 Z2427 79),Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3871,(R u1 Z45 1),(R u1 Z45 1)⟩,Z992,(R u101 Z1895 101),(R u56 Z2769 56)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4126,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z2982 121)⟩,⟨Z512,(R u21 Z1456 21),Z2343,Z3319⟩,⟨Z794,Z1641,Z2484,Z3598⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3924 u27 27) u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,(R u101 Z1938 101),Z2824⟩,⟨(R Z376 u136 136),(R u56 Z1202 56),Z2165,(R u121 Z3150 121)⟩,⟨Z570,Z1513,Z2369,Z3380⟩,⟨(R u78 Z814 78),(R (R Z1734 u33 33) u36 36),(R (R Z2565 u58 58) u178 178),Z3637⟩⟩,⟨⟨⟨Z149,Z4032,Z149,Z149⟩,(R u21 Z1083 21),(R u101 Z1985 101),(R (R u56 Z2882 56) u184 184)⟩,⟨(R Z429 u137 137),(R u121 Z1271 121),Z2219,Z3205⟩,⟨Z618,Z1539,(R Z2406 u15 15),Z3447⟩,⟨Z901,(R (R Z1788 u33 33) u36 36),(R (R Z2615 u59 59) u179 179),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,(R u100 Z1865 100),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u100 Z187 100),Z4071,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1142 21),(R u100 Z2042 100),(R u121 Z2939 121)⟩,⟨Z495,Z1431,(R u37 Z2290 37),Z3262⟩,⟨(R u79 Z754 79),(R u79 Z1589 79),Z2437,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3901,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1907 37),Z2796⟩,⟨⟨Z333,Z4134,Z333,Z333⟩,Z1187,(R u121 Z2106 121),Z3105⟩,⟨(R (R Z538 u15 15) u27 27),(R u21 Z1464 21),(R Z2353 u14 14),Z3325⟩,⟨(R (R Z798 u14 14) u15 15),Z1651,Z2488,Z3603⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),Z1957,Z2851⟩,⟨Z401,Z1216,Z2169,Z3168⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1523 u14 14),(R u78 Z2373 78),Z3415⟩,⟨(R u78 Z818 78),(R u100 Z1751 100),Z2588,Z3644⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4041,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨Z455,Z1293,Z2250,Z3209⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1543 78),(R u79 Z2412 79),Z3475⟩,⟨(R Z908 u17 17),(R u100 Z1799 100),Z2641,Z3701⟩⟩⟩,⟨⟨⟨⟨Z35,Z3817,Z35,Z35⟩,(R (R Z962 u17 17) u27 27),(R u100 Z1869 100),(R u100 Z2689 100)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4114,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1156 85),(R u100 Z2055 100),(R u121 Z2943 121)⟩,⟨Z499,(R (R Z1442 u91 91) u124 124),(R u101 Z2317 101),Z3300⟩,⟨(R u79 Z764 79),Z1608,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3908,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1017,(R u37 Z1913 37),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u79 Z344 79),Z4146,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u56 Z1192 56),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u79 Z545 79),(R u85 Z1487 85),Z2358,Z3351⟩,⟨(R u79 (R u78 Z805 78) 79),Z1657,Z2541,Z3609⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3939,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R (R Z2855 u117 117) u120 120)⟩,⟨Z406,Z1225,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z605,Z1527,Z2383,Z3424⟩,⟨Z822,Z1755,Z2592,Z3651⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4049,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R u57 Z2927 57)⟩,⟨Z469,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2256,Z3226⟩,⟨(R u79 Z656 79),Z1548,Z2416,Z3493⟩,⟨Z924,Z1810,Z2645,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,Z981,(R u37 Z1879 37),(R u56 Z2765 56)⟩,⟨⟨(R u78 Z290 78),Z4122,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u121 Z2978 121)⟩,⟨(R u78 Z503 78),Z1447,Z2332,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u79 Z773 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3557⟩⟩,⟨⟨⟨Z88,Z3916,Z88,Z88⟩,Z1032,(R u101 Z1933 101),(R u56 Z2813 56)⟩,⟨⟨Z370,Z4167,Z370,Z370⟩,(R u56 Z1197 56),Z2150,(R u121 Z3137 121)⟩,⟨(R Z562 u91 91),Z1501,(R u78 Z2365 78),Z3359⟩,⟨(R u79 Z810 79),Z1730,Z2557,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4024,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u37 Z1972 37),(R u56 Z2869 56)⟩,⟨(R u1 Z415 1),(R u57 Z1245 57),(R (R Z2196 u59 59) u171 171),Z3196⟩,⟨Z614,Z1533,Z2390,Z3430⟩,⟨Z897,Z1782,Z2606,Z3666⟩⟩,⟨⟨⟨Z178,(R (R Z4056 u27 27) u91 91),Z178,Z178⟩,(R u85 Z1112 85),(R u56 Z2019 56),(R u121 Z2931 121)⟩,⟨Z479,Z1322,(R u100 Z2264 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z709 78),(R (R Z1574 u15 15) u27 27),(R u79 Z2421 79),Z3500⟩,⟨Z928,(R u100 Z1847 100),(R u60 Z2649 60),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,(R u100 Z1857 100),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨Z184,Z4068,Z184,Z184⟩,(R u21 Z1132 21),(R u56 Z2027 56),(R u121 Z2936 121)⟩,⟨Z489,Z1338,(R u37 Z2281 37),Z3259⟩,⟨(R u78 Z721 78),Z1583,(R u79 Z2428 79),Z3517⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3872,(R Z61 u130 130),(R Z61 u130 130)⟩,Z995,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2770⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4131,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u121 Z3036 121)⟩,⟨Z516,(R u21 Z1458 21),Z2346,Z3321⟩,⟨Z795,Z1645,Z2485,Z3599⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3925,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,(R u101 Z1939 101),(R Z2832 u53 53)⟩,⟨(R Z378 u136 136),Z1203,Z2166,Z3158⟩,⟨Z576,Z1515,(R u78 Z2370 78),Z3382⟩,⟨(R u78 Z815 78),(R (R Z1735 u33 33) u36 36),(R (R Z2567 u58 58) u178 178),Z3639⟩⟩,⟨⟨⟨Z152,Z4033,Z152,Z152⟩,(R u21 Z1084 21),(R u101 Z1986 101),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u65 Z434 65),(R u121 Z1280 121),Z2220,Z3206⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1540 78),(R Z2408 u15 15),Z3449⟩,⟨Z903,(R u100 Z1796 100),(R (R Z2616 u59 59) u179 179),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z957 u17 17) u27 27),(R u100 Z1866 100),(R u100 Z2676 100)⟩,⟨⟨Z247,Z4072,Z247,Z247⟩,(R u21 Z1143 21),(R u100 Z2044 100),(R u121 Z2940 121)⟩,⟨(R u78 Z496 78),Z1432,(R Z2299 u173 173),Z3263⟩,⟨(R u79 Z756 79),(R u79 Z1595 79),Z2439,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3902 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1908 37),Z2797⟩,⟨⟨(R u79 Z334 79),Z4139,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1188,(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨(R u79 Z539 79),(R Z1470 u157 157),(R Z2354 u14 14),Z3326⟩,⟨(R (R Z799 u14 14) u15 15),Z1653,(R u57 Z2490 57),Z3604⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3932,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1046 21),Z1958,Z2852⟩,⟨Z403,Z1219,Z2170,Z3178⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1524 u14 14),(R u78 Z2374 78),Z3417⟩,⟨(R u78 Z819 78),(R u100 Z1752 100),Z2589,Z3645⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4042,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨Z459,Z1294,(R u100 Z2251 100),Z3210⟩,⟨(R u79 (R u78 Z647 78) 79),Z1544,Z2413,Z3488⟩,⟨Z920,(R u100 Z1800 100),Z2642,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3820,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,(R u100 Z1870 100),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u78 Z284 78),Z4115,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1157 85),Z2064,(R u121 Z2944 121)⟩,⟨Z500,(R (R Z1443 u91 91) u124 124),Z2325,Z3306⟩,⟨(R u79 Z766 79),Z1609,(R (R Z2457 u44 44) u176 176),Z3548⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3909,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1024,(R u37 Z1914 37),Z2806⟩,⟨⟨(R u79 Z346 79),Z4147,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1193,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z547,(R u85 Z1490 85),(R u78 Z2359 78),Z3352⟩,⟨(R u79 (R u78 Z806 78) 79),Z1658,Z2547,Z3610⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4017,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),(R u37 Z1969 37),(R (R Z2856 u117 117) u120 120)⟩,⟨(R u1 Z408 1),(R Z1231 u120 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3183 u58 58) u190 190)⟩,⟨Z607,(R u78 Z1529 78),Z2385,Z3425⟩,⟨Z883,Z1758,Z2593,Z3661⟩⟩,⟨⟨⟨Z175,(R (R Z4050 u27 27) u91 91),Z175,Z175⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨Z473,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2258 100),Z3227⟩,⟨(R u78 Z702 78),Z1553,(R u79 Z2417 79),Z3495⟩,⟨Z925,Z1811,Z2646,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z983 u81 81) u91 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2766 56)⟩,⟨⟨(R u78 Z291 78),Z4123,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u121 Z2979 121)⟩,⟨(R u78 Z504 78),(R u21 Z1449 21),Z2335,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u79 Z774 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2473,Z3559⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3917,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1033,(R u101 Z1934 101),(R u56 Z2814 56)⟩,⟨Z371,Z1199,Z2154,(R u121 Z3138 121)⟩,⟨Z565,Z1504,Z2366,Z3372⟩,⟨(R u79 Z811 79),Z1731,Z2560,Z3632⟩⟩,⟨⟨⟨Z139,Z4025,Z139,Z139⟩,(R u21 Z1078 21),(R u37 Z1973 37),(R u56 Z2875 56)⟩,⟨(R u1 Z417 1),(R u57 Z1254 57),Z2214,Z3198⟩,⟨Z615,(R u78 Z1536 78),Z2394,Z3441⟩,⟨Z898,Z1785,Z2607,Z3668⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4057 u27 27) u91 91),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1128,Z2020,(R u121 Z2932 121)⟩,⟨(R Z480 u14 14),Z1331,(R u100 Z2267 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z715 78),(R (R Z1576 u15 15) u27 27),(R u79 Z2424 79),Z3501⟩,⟨Z929,(R u100 Z1850 100),Z2651,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,Z942,(R u100 Z1859 100),(R u56 Z2660 56)⟩,⟨⟨(R u100 Z185 100),Z4069,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1133 21),(R u56 Z2031 56),(R u121 Z2937 121)⟩,⟨(R u78 Z491 78),Z1339,(R u37 Z2284 37),Z3260⟩,⟨(R u78 Z722 78),(R u79 Z1587 79),Z2429,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3895,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1001,Z1905,Z2771⟩,⟨⟨(R u79 Z331 79),Z4132,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1180,(R u121 Z2100 121),(R u121 Z3037 121)⟩,⟨Z521,(R u21 Z1461 21),(R Z2351 u14 14),Z3322⟩,⟨Z796,Z1647,Z2486,Z3601⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3929,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1040,(R u101 Z1940 101),Z2849⟩,⟨(R Z379 u136 136),Z1213,Z2167,Z3166⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1518,(R u78 Z2371 78),Z3384⟩,⟨(R u78 Z816 78),(R u100 Z1749 100),Z2580,Z3641⟩⟩,⟨⟨⟨Z155,(R (R Z4034 u27 27) u91 91),Z155,Z155⟩,(R u21 Z1085 21),(R u101 Z1987 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u65 Z437 65),(R (R Z1282 u81 81) u91 91),Z2221,Z3207⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1541,Z2409,Z3470⟩,⟨(R Z904 u17 17),(R u100 Z1797 100),(R (R Z2618 u59 59) u179 179),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z958 u17 17) u27 27),(R u100 Z1867 100),Z2677⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4077,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u21 Z1144 21),(R u100 Z2048 100),(R u121 Z2941 121)⟩,⟨(R u78 Z497 78),Z1434,(R u101 Z2304 101),Z3293⟩,⟨(R u79 Z762 79),(R u79 Z1599 79),Z2444,Z3525⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3903,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1910 37),Z2799⟩,⟨⟨(R u79 Z335 79),Z4140,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u56 Z1189 56),Z2117,(R u57 Z3111 57)⟩,⟨Z542,(R u85 Z1475 85),(R Z2355 u14 14),Z3327⟩,⟨(R (R Z801 u14 14) u15 15),Z1655,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3606⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3933,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1050 21),(R u37 Z1959 37),(R (R Z2853 u117 117) u120 120)⟩,⟨Z404,Z1220,Z2181,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z599,(R Z1525 u14 14),(R u78 Z2375 78),Z3418⟩,⟨Z820,(R u100 Z1753 100),Z2590,Z3647⟩⟩,⟨⟨⟨Z172,Z4043,Z172,Z172⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨Z462,Z1296,Z2253,Z3211⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1545 78),Z2414,Z3489⟩,⟨Z922,(R u100 Z1801 100),Z2643,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u37 Z1873 37),Z2753⟩,⟨⟨(R u78 Z287 78),Z4116,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R u121 Z2945 121)⟩,⟨Z501,(R (R Z1444 u91 91) u124 124),Z2329,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u79 Z771 79),Z1614,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3910,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1026,(R Z1931 u166 166),(R u56 Z2811 56)⟩,⟨⟨(R Z349 u69 69),Z4152,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1194,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3129 u53 53)⟩,⟨(R u79 Z551 79),Z1496,Z2361,Z3353⟩,⟨(R u79 (R u78 Z807 78) 79),Z1712,Z2548,Z3611⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4018 u27 27) u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1970 37),(R u56 Z2862 56)⟩,⟨(R u1 Z411 1),Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z612,Z1530,Z2387,Z3427⟩,⟨Z894,(R Z1763 u97 97),Z2594,Z3663⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4054 u27 27) u91 91),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1110 85),Z2009,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z474,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2260 100),Z3231⟩,⟨(R u78 Z703 78),Z1557,(R u79 Z2418 79),Z3496⟩,⟨Z926,(R Z1817 u97 97),Z2647,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,(R u101 Z1889 101),(R u56 Z2767 56)⟩,⟨⟨(R u78 Z293 78),Z4124,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u121 Z2980 121)⟩,⟨Z505,(R u21 Z1452 21),Z2340,Z3317⟩,⟨(R u79 Z775 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2482,Z3560⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3922,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1036,(R u101 Z1936 101),(R u56 Z2815 56)⟩,⟨(R Z374 u136 136),(R u56 Z1200 56),Z2158,(R u121 Z3143 121)⟩,⟨Z566,Z1507,Z2367,Z3373⟩,⟨(R u79 Z812 79),Z1732,(R (R Z2562 u58 58) u178 178),Z3633⟩⟩,⟨⟨⟨Z141,Z4026,Z141,Z141⟩,(R u21 Z1080 21),(R u37 Z1974 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u1 Z420 1),(R (R Z1256 u17 17) u27 27),Z2217,Z3199⟩,⟨Z616,Z1537,Z2399,Z3445⟩,⟨Z899,(R (R Z1786 u33 33) u36 36),Z2610,Z3670⟩⟩,⟨⟨⟨Z181,(R (R Z4058 u27 27) u91 91),Z181,Z181⟩,Z1129,(R u56 Z2021 56),(R u121 Z2933 121)⟩,⟨(R Z484 u14 14),Z1335,(R Z2272 u124 124),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z718 78),(R (R Z1578 u15 15) u27 27),Z2425,Z3503⟩,⟨(R Z930 u81 81),(R u100 Z1851 100),(R u60 (R u56 Z2652 56) 60),Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3773,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z943,(R u100 Z1864 100),(R u60 Z2662 60)⟩,⟨⟨(R u100 Z186 100),Z4070,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1140 21),(R Z2033 u36 36),(R u121 Z2938 121)⟩,⟨(R u78 Z492 78),Z1340,(R u37 Z2287 37),Z3261⟩,⟨(R u78 Z723 78),Z1588,Z2435,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3900,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1906 37),(R Z2778 u53 53)⟩,⟨⟨Z332,Z4133,Z332,Z332⟩,Z1182,(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨(R (R Z533 u15 15) u27 27),(R u21 Z1462 21),(R Z2352 u14 14),Z3323⟩,⟨Z797,Z1650,Z2487,Z3602⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1041,(R u101 Z1941 101),Z2850⟩,⟨Z400,Z1214,Z2168,Z3167⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1521 u14 14),Z2372,Z3412⟩,⟨(R u78 Z817 78),(R u100 Z1750 100),Z2586,Z3642⟩⟩,⟨⟨⟨Z158,Z4035,Z158,Z158⟩,(R Z1102 u150 150),(R u101 Z1988 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u65 Z449 65),Z1288,Z2222,Z3208⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u78 Z1542 78),Z2411,Z3471⟩,⟨(R Z906 u17 17),(R u100 Z1798 100),(R (R Z2619 u59 59) u179 179),Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3816,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z960 u17 17) u27 27),(R u100 Z1868 100),(R u100 Z2683 100)⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z4078,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1154 u151 151),(R u100 Z2050 100),(R u121 Z2942 121)⟩,⟨(R u78 Z498 78),Z1437,(R u101 Z2311 101),Z3294⟩,⟨(R u79 Z763 79),Z1606,Z2450,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3907,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1016,(R u37 Z1911 37),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u79 Z343 79),Z4141,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u56 Z1191 56),Z2135,(R u57 Z3112 57)⟩,⟨(R u79 Z543 79),(R u85 Z1481 85),Z2356,Z3328⟩,⟨(R u79 (R u78 Z804 78) 79),Z1656,(R u121 Z2516 121),Z3608⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1960 37),(R (R Z2854 u117 117) u120 120)⟩,⟨Z405,Z1222,Z2188,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z601,(R Z1526 u14 14),Z2382,Z3420⟩,⟨Z821,(R u100 Z1754 100),Z2591,Z3649⟩⟩,⟨⟨⟨Z173,Z4048,Z173,Z173⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨Z463,Z1305,(R u100 Z2254 100),Z3225⟩,⟨(R u78 Z651 78),(R u78 Z1546 78),(R u79 Z2415 79),Z3491⟩,⟨Z923,Z1808,Z2644,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,(R u37 Z1875 37),(R u56 Z2764 56)⟩,⟨⟨(R u78 Z288 78),Z4117,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u121 Z2977 121)⟩,⟨(R u78 Z502 78),(R (R Z1445 u91 91) u124 124),Z2330,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u79 Z772 79),Z1620,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3553⟩⟩,⟨⟨⟨Z87,Z3911,Z87,Z87⟩,Z1029,(R u101 Z1932 101),(R u56 Z2812 56)⟩,⟨⟨Z353,Z4153,Z353,Z353⟩,(R u56 Z1195 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨(R u79 Z556 79),Z1500,(R u78 Z2362 78),Z3357⟩,⟨(R u79 Z809 79),Z1729,Z2551,Z3612⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4019,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u37 Z1971 37),(R u56 Z2863 56)⟩,⟨(R u1 Z414 1),(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3193⟩,⟨Z613,(R u78 Z1532 78),Z2388,Z3428⟩,⟨Z896,Z1765,Z2600,Z3665⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z4055 u27 27) u91 91),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1111 85),Z2011,(R u121 Z2930 121)⟩,⟨Z475,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2262,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z705 78),Z1562,Z2420,Z3498⟩,⟨Z927,(R u100 Z1846 100),(R u56 Z2648 56),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3870,(R u1 Z44 1),(R u1 Z44 1)⟩,Z990,(R u101 Z1891 101),(R u56 Z2768 56)⟩,⟨⟨(R Z296 u69 69),Z4125,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1169 85),(R Z2086 u33 33),(R u121 Z2981 121)⟩,⟨Z509,(R u21 Z1455 21),Z2341,Z3318⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2483,Z3561⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3923,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1037,(R u101 Z1937 101),Z2823⟩,⟨(R Z375 u136 136),(R u56 Z1201 56),Z2164,(R u121 Z3144 121)⟩,⟨Z567,Z1511,(R u78 Z2368 78),Z3378⟩,⟨(R u79 Z813 79),(R (R Z1733 u33 33) u36 36),(R (R Z2563 u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨Z146,Z4027,Z146,Z146⟩,(R u21 Z1081 21),(R Z1983 u167 167),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u1 Z421 1),(R u121 Z1268 121),Z2218,Z3204⟩,⟨Z617,(R u78 Z1538 78),(R Z2404 u15 15),Z3446⟩,⟨Z900,(R (R Z1787 u33 33) u36 36),Z2613,Z3689⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4063 u27 27) u91 91),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1130 21),(R u56 Z2025 56),(R u121 Z2934 121)⟩,⟨(R u78 Z486 78),Z1336,Z2276,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u78 Z719 78),(R (R Z1579 u15 15) u27 27),(R u79 Z2426 79),Z3505⟩,⟨(R Z932 u81 81),(R u100 Z1853 100),(R u56 Z2654 56),Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
