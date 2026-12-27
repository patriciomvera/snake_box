import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125356540198966) (lf 57349) (lf 57349)) (lf 128104984289445) (lf 123709085573265) (lf 508967238281003088)) (node (lf 112161729912964) (lf 91882494649641645491191824) (lf 6376087635) (lf 68727664902236)) (node (lf 14429659287) (lf 8389140525) (lf 53332689952801) (lf 3277079)) (node (lf 10805780625) (lf 1468229559387742214) (lf 62129454243881) (lf 3318163))) (node (node (node (lf 9463472261) (lf 1835104) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 14698586323) (lf 1007667)) (node (lf 6493974569610265067656) (lf 8855234388183685070992) (lf 68725987057749) (lf 140204578824415)) (node (lf 13745371906056) (lf 11732696719620923899950) (lf 9445746397715736690848) (lf 3326247)) (node (lf 11611218085) (lf 5436448837) (lf 68727060930637) (lf 3342703))) (node (node (node (lf 4764917767) (lf 131955757547606) (lf 4764917767) (lf 4764917767)) (lf 7449485359) (lf 8117540287063797563540) (lf 2056371)) (node (lf 1220629) (lf 134152365310100) (lf 1008927827197329612) (lf 141304224686273)) (node (lf 12550627475) (lf 17114325175) (lf 130307497681061) (lf 3211583)) (node (lf 56627600613383) (lf 14832738445) (lf 1080994217999302828) (lf 125353990062096))) (node (node (node (lf 22541666164741) (lf 139654083887216) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 9076798002144061571222) (lf 16577650871)) (node (lf 1237015) (lf 1107989974220062870) (lf 140202833862871) (lf 3350935)) (node (lf 855771900466610318) (lf 55531042086981) (lf 495453140528185382) (lf 3342663)) (node (lf 1035923583082487942) (lf 16040714439) (lf 132507192058031) (lf 139648178307096)))) (node (node (node (node (lf 1106053) (lf 139650191573046) (lf 1106053) (lf 1106053)) (lf 1044928033423917192) (lf 1080987069898670284) (lf 132507192107185)) (node (lf 9731956871) (lf 132504104607919) (lf 14967087323) (lf 1153060609606975708)) (node (lf 12282159251) (lf 1564735) (lf 436900847076114464) (lf 3326235)) (node (lf 15100813457) (lf 127008023044231) (lf 7047258153) (lf 3309923))) (node (node (node (lf 10000375941) (lf 2064508) (lf 10000375941) (lf 10000375941)) (lf 7315234853) (lf 1744981) (lf 67076786634802)) (node (lf 7674638256168252850312) (lf 1378133375436873746) (lf 8389402717) (lf 9445881521099734106302)) (node (lf 119307280507017) (lf 140200686117051) (lf 194620404039779) (lf 3260715)) (node (lf 125905424130181) (lf 6241755205) (lf 13429734148748914294828) (lf 3195259))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 7449600047) (lf 9003002018649834291348) (lf 9224480056518695862450)) (node (lf 1677893637) (lf 34638307680279) (lf 53332690001999) (lf 1157564759124345024)) (node (lf 270357) (lf 35738356162593) (lf 8707908163813707907236) (lf 3326271)) (node (lf 10847144907794660253702) (lf 6376005711) (lf 62129856897103) (lf 139647641436176))) (node (node (lf 84122371432583) (lf 35737416622097) (lf 123709622509781) (lf 8389615675)) (node (lf 47830433718279) (lf 1007675) (lf 17114603743) (lf 3326217)) (node (lf 999903581216882830) (lf 1459221259950268420) (lf 131407143297191) (lf 3260747)) (node (lf 22542605918217) (lf 16040714383) (lf 140203773452495) (lf 117659019165736)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (lf 483373) (lf 1728595) (lf 9445818464107210014928)) (node (lf 13892706439) (lf 132503030833321) (lf 1810525) (lf 2089087)) (node (lf 14429642887) (lf 69823350956087) (lf 141302345490649) (lf 3260709)) (node (lf 123708011454609) (lf 745549) (lf 132506789404841) (lf 3244397))) (node (node (node (lf 13221666949) (lf 125358553464916) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 50583239802900) (lf 2007251)) (node (lf 3422724115) (lf 12550856883) (lf 8389369933) (lf 9408965512754617893054)) (node (lf 7969714099905612644488) (lf 12953575599) (lf 59930162520133) (lf 3211569)) (node (lf 15369281669) (lf 14027432133) (lf 132507057823949) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 126459138850916) (lf 13355901063) (lf 13355901063)) (lf 11879702671) (lf 51682885648406) (lf 16443547861)) (node (lf 10182981044251920580612) (lf 34088551858198) (lf 69825364418639) (lf 3187075)) (node (lf 6241296397) (lf 141300197744801) (lf 1892455) (lf 3227973)) (node (lf 127005338443943) (lf 5302181903) (lf 69826438291535) (lf 1245208))) (node (node (lf 92918464454789) (lf 62125695672361) (lf 123159866687700) (lf 17114833147)) (node (lf 10256632912558071889926) (lf 16845889723) (lf 140202699579599) (lf 3162383)) (node (lf 6509830169) (lf 125908377182341) (lf 9076843046387410583718) (lf 3211601)) (node (lf 57727112224777) (lf 53331750412305) (lf 1080995317645164718) (lf 131952670539816)))) (node (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 6107619411) (lf 9445818464106941382832)) (node (lf 44533509529617) (lf 106114751733905) (lf 68725718605909) (lf 69827176546398)) (node (lf 18143619768341) (lf 11732417495893935570990) (lf 9445746397716005191888) (lf 3211559)) (node (lf 55528088969221) (lf 1794253) (lf 1941613) (lf 3211631))) (node (node (node (lf 2617319431) (lf 139652204838996) (lf 2617319431) (lf 2617319431)) (lf 1062946280693858444) (lf 121510599237829) (lf 2023635)) (node (lf 10134659219) (lf 11946721428) (lf 123709890928845) (lf 141304358904033)) (node (lf 972865490711117960) (lf 140200551866551) (lf 486445941139456068) (lf 3309875)) (node (lf 25841275035655) (lf 14832738501) (lf 132507057627309) (lf 1179664))) (node (node (node (lf 13745036271623) (lf 131956831289446) (lf 13745036271623) (lf 13745036271623)) (lf 16040452263) (lf 119311441748167) (lf 17114783959)) (node (lf 10268876933) (lf 855784546461073558) (lf 123710025195735) (lf 3260675)) (node (lf 10805797015) (lf 1153027620231053472) (lf 61029808136231) (lf 3211591)) (node (lf 127005875364007) (lf 14027448519) (lf 13503584177088541343790) (lf 125354526933016))) (node (node (lf 756683911430455428) (lf 62126769446953) (lf 1794139) (lf 17114816699)) (node (lf 100615582834835) (lf 532539) (lf 9371954918371161194702) (lf 3326229)) (node (lf 35736342700049) (lf 56630687948871) (lf 62129454243941) (lf 3162451)) (node (lf 468400752277372936) (lf 12396644407632502292496) (lf 62129856946257) (lf 1490998))))) (node (node (node (node (node (lf 155653) (lf 126456051843126) (lf 155653) (lf 155653)) (lf 792726454291169416) (lf 132505178595473) (lf 508967238281003056)) (node (lf 1215997189231337478) (lf 106114751783081) (lf 8255168603) (lf 141304224768221)) (node (lf 100615582834823) (lf 1024065) (lf 53332622934096) (lf 3293463)) (node (lf 12953329817) (lf 127008023109831) (lf 7047274537) (lf 3342687))) (node (node (node (lf 10000343173) (lf 1867876) (lf 10000343173) (lf 10000343173)) (lf 401453) (lf 14295916691) (lf 811091)) (node (lf 7674566190327676371080) (lf 1466419) (lf 6510321749) (lf 140204578824383)) (node (lf 17593863946248) (lf 11732696719070832541742) (lf 9445746396616225063072) (lf 3162411)) (node (lf 125905692598437) (lf 6241787981) (lf 68727060930605) (lf 3252619))) (node (node (node (lf 4765048839) (lf 138552827412566) (lf 4765048839) (lf 4765048839)) (lf 4228243495) (lf 9003002018649834406036) (lf 1859795)) (node (lf 1677893651) (lf 16375906452) (lf 1826911) (lf 141304224555201)) (node (lf 119859250946194) (lf 17114325167) (lf 130307497435301) (lf 3244351)) (node (lf 56628540203047) (lf 15906480269) (lf 1135039063399170220) (lf 126453501706256))) (node (node (node (lf 22541666230281) (lf 139654889193596) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622121) (lf 9076770979996205891734) (lf 2056315)) (node (lf 30238247673875) (lf 9076653868811560468630) (lf 15101321431) (lf 3178761)) (node (lf 999887088542466190) (lf 46734412128261) (lf 131407277777063) (lf 3162443)) (node (lf 1035927981531652230) (lf 13893165199) (lf 140203907735759) (lf 100066832859176)))) (node (node (node (node (lf 1204357) (lf 1572928) (lf 1204357) (lf 1204357)) (lf 1044931881915957384) (lf 1080978823360118928) (lf 132507191877809)) (node (lf 11745239183) (lf 132503030849681) (lf 16846135515) (lf 1153060609606910172)) (node (lf 14429642899) (lf 35738356244535) (lf 53332622835744) (lf 3178789)) (node (lf 15101075617) (lf 117661570228358) (lf 7584161833) (lf 3342691))) (node (node (node (lf 11074117765) (lf 2080894) (lf 11074117765) (lf 11074117765)) (lf 892973) (lf 51132995624981) (lf 2023669)) (node (lf 7674638256168252833928) (lf 1499315) (lf 68725718556749) (lf 9445881521099733975230)) (node (lf 119307817394325) (lf 106115691372719) (lf 15504023779) (lf 3309867)) (node (lf 11611185285) (lf 7315497029) (lf 13429788193594314162220) (lf 3219847))) (node (node (node (lf 11208351879) (lf 131956428636256) (lf 11208351879) (lf 11208351879)) (lf 4058562945784431820814) (lf 1761367) (lf 16980549861)) (node (lf 5704458261) (lf 30239992635415) (lf 69825498701911) (lf 1157564758318907584)) (node (lf 6241394709) (lf 4362477601) (lf 9003056068993060733092) (lf 3350935)) (node (lf 10847144912193109417990) (lf 7449747535) (lf 62129856897071) (lf 92369177608216))) (node (node (lf 92918464454791) (lf 62126769446959) (lf 119311441764505) (lf 8523833435)) (node (lf 47832447000599) (lf 4228341811) (lf 140202699612375) (lf 3195149)) (node (lf 1318945) (lf 125908377247941) (lf 9076870068535266394310) (lf 3293515)) (node (lf 26940786663433) (lf 8781650092566125265038) (lf 140203773452463) (lf 123156577386536)))) (node (node (node (node (lf 872488965) (lf 125357211287616) (lf 872488965) (lf 872488965)) (lf 483375) (lf 5839167571) (lf 9445818464107210014896)) (node (lf 13892968591) (lf 106114751766673) (lf 53332555817045) (lf 69827243663423)) (node (lf 14429905047) (lf 69823350956079) (lf 141302345490593) (lf 3309861)) (node (lf 1008911880453030032) (lf 745551) (lf 132506789388457) (lf 3309933))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 46734747664404) (lf 2007219)) (node (lf 5570207763) (lf 12282388627) (lf 123709890978005) (lf 141304359002353)) (node (lf 972865490711134356) (lf 140200686117039) (lf 55531981545509) (lf 3326257)) (node (lf 1026915284316102788) (lf 14832771277) (lf 132507057823917) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 131956697071716) (lf 13356032135) (lf 13356032135)) (lf 16040468655) (lf 47834259308566) (lf 2007269)) (node (lf 10268876947) (lf 30239925518358) (lf 12913153249393756520526) (lf 3195139)) (node (lf 761877) (lf 106115624206496) (lf 57731273252903) (lf 3293509)) (node (lf 100616656707719) (lf 7449862223) (lf 69826438291503) (lf 116558433779736))) (node (node (lf 92919001325701) (lf 35737416605713) (lf 119311374647448) (lf 16980599003)) (node (lf 10256777027746147745798) (lf 12550824091) (lf 14967038159) (lf 3211535)) (node (lf 4362346513) (lf 116561924366468) (lf 9076870068535266164902) (lf 3244369)) (node (lf 216195324652584968) (lf 62128917192781) (lf 1144046262788145326) (lf 138549740404776)))) (node (node (node (node (lf 2483200005) (lf 139650862661696) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 5839151123) (lf 9445818463007429755056)) (node (lf 1771031555610981269512) (lf 132504104607913) (lf 6241869909) (lf 69827176546366)) (node (lf 13745439023113) (lf 96114251527134608856891438) (lf 8302034753247350751392) (lf 3227943)) (node (lf 1315075283132653572) (lf 1794255) (lf 68727060930661) (lf 3244399))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 121510599237781) (lf 2023603)) (node (lf 10403094675) (lf 16376021156) (lf 139103322218709) (lf 141304358904001)) (node (lf 1269787) (lf 17114325179) (lf 486445941139456036) (lf 3326259)) (node (lf 56628003282983) (lf 15906480325) (lf 139104127590605) (lf 116557896908816))) (node (node (node (lf 22541129293831) (lf 138553901154406) (lf 22541129293831) (lf 22541129293831)) (lf 12819226767) (lf 135804653084887) (lf 17114783927)) (node (lf 14295441557) (lf 1107989974220161190) (lf 140202833862875) (lf 3293443)) (node (lf 10805797007) (lf 1153027620231053472) (lf 495453140528414790) (lf 3227975)) (node (lf 127005338427527) (lf 14966989007) (lf 13503584176538181550126) (lf 126454038577176))) (node (node (lf 756688309476966532) (lf 62125695639569) (lf 6376104027) (lf 16846119099)) (node (lf 118207768879251) (lf 8389140539) (lf 1843297) (lf 3162391)) (node (lf 53328528744465) (lf 56630687883271) (lf 7047274597) (lf 3211615)) (node (lf 468400752277356552) (lf 12396716465226540220432) (lf 62129856946225) (lf 116560447045686))))) (node (node (node (node (node (lf 155655) (lf 131953610063926) (lf 155655) (lf 155655)) (lf 1044931881915957412) (lf 132506252353741) (lf 508967238012370992)) (node (lf 1216014781417381894) (lf 132503030849705) (lf 6376087579) (lf 9445872513900345131228)) (node (lf 118207768879239) (lf 1024045) (lf 436900847076114464) (lf 3326231)) (node (lf 15100813465) (lf 118211393151111) (lf 7584161893) (lf 3162467))) (node (node (node (lf 11074084997) (lf 1884262) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 14698602707) (lf 811059)) (node (lf 7674638247921714299016) (lf 3959873587) (lf 68725987057741) (lf 140203773386943)) (node (lf 17593863929864) (lf 106115691405495) (lf 1859683) (lf 3195179)) (node (lf 11342749829) (lf 7315529805) (lf 62129722466349) (lf 3162491))) (node (node (node (lf 10134560903) (lf 139652339056726) (lf 10134560903) (lf 10134560903)) (lf 7449468967) (lf 9002984002601856041108) (lf 1859763)) (node (lf 46730922074131) (lf 1499191) (lf 53332690034775) (lf 141303419248833)) (node (lf 270363) (lf 1581121) (lf 9003074085041039229124) (lf 3277119)) (node (lf 56628540137479) (lf 1695823) (lf 1957999) (lf 131951059927056))) (node (node (lf 9739988966106397196292) (lf 26941189333009) (lf 9076798002144061472918) (lf 8523849851)) (node (lf 47830433718291) (lf 516155) (lf 140202833862863) (lf 3211529)) (node (lf 999903581619568790) (lf 55531042021381) (lf 128108608413863) (lf 3195211)) (node (lf 1384489) (lf 16040845519) (lf 140203907735727) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 116561118134336) (lf 1204359) (lf 1204359)) (lf 1044931881915941000) (lf 1080987069898670224) (lf 141303419347177)) (node (lf 13892722831) (lf 106114751766697) (lf 16846119067) (lf 1139548161054703836)) (node (lf 118209782145171) (lf 69823350956091) (lf 53332488618016) (lf 3195173)) (node (lf 106113677861009) (lf 126457663250566) (lf 132506789404901) (lf 3178861))) (node (node (node (lf 13221601413) (lf 117661971955796) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 51132995510293) (lf 2056437)) (node (lf 1204243) (lf 1532083) (lf 6241820749) (lf 9445881521099197104318)) (node (lf 119307280490633) (lf 12953575607) (lf 15436906723) (lf 3326251)) (node (lf 15369347237) (lf 5167947789) (lf 13429788191944442740780) (lf 3309947))) (node (node (node (lf 13355835527) (lf 138553498501216) (lf 13355835527) (lf 13355835527)) (lf 11879702695) (lf 52232641372183) (lf 16980549845)) (node (lf 46730922074117) (lf 34638307581975) (lf 69825498701903) (lf 1157563658807279808)) (node (lf 761889) (lf 35738289045536) (lf 9003074083391570215076) (lf 3178821)) (node (lf 100617059377319) (lf 6375989319) (lf 69826572574799) (lf 100065759117336))) (node (node (lf 92919001325703) (lf 35737416605737) (lf 123709622509721) (lf 8523833403)) (node (lf 47832446984211) (lf 8254906427) (lf 14967070935) (lf 3293453)) (node (lf 2214797329) (lf 117111747289221) (lf 9076870068535266394278) (lf 3342667)) (node (lf 57727649128487) (lf 1712209) (lf 131407143362735) (lf 125355600674856)))) (node (node (node (node (lf 1409359877) (lf 126456722931776) (lf 1409359877) (lf 1409359877)) (lf 163831125229612) (lf 6107603027) (lf 8892402629997261095088)) (node (lf 927837190414786694) (lf 132504104607917) (lf 68725987057755) (lf 69827243532351)) (node (lf 118209782145159) (lf 69823216705591) (lf 141302345474265) (lf 3326245)) (node (lf 1351717) (lf 181425459019852) (lf 128108541542568) (lf 3342701))) (node (node (node (lf 1105927) (lf 131955623329876) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 50583239688212) (lf 2056439)) (node (lf 3422740499) (lf 12550824083) (lf 139103322218715) (lf 141304359002337)) (node (lf 972861642219094152) (lf 17114341567) (lf 59930430971973) (lf 3227955)) (node (lf 1368103) (lf 15906513101) (lf 139104396091597) (lf 100065222246416))) (node (node (node (lf 7305658333200028598407) (lf 138553766936676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226791) (lf 51682885550102) (lf 2007253)) (node (lf 117108257235091) (lf 34088551759894) (lf 12913288357932669026382) (lf 3227907)) (node (lf 761869) (lf 140750441922736) (lf 61029808365639) (lf 3342661)) (node (lf 127005875314855) (lf 6375989263) (lf 13503584177088541540430) (lf 117657945423896))) (node (node (lf 92919001391241) (lf 62126769446957) (lf 123159866687640) (lf 16980598971)) (node (lf 10256777044238822162438) (lf 16845856923) (lf 17114587351) (lf 3244303)) (node (lf 6509830161) (lf 125358017388676) (lf 9076870067985174806694) (lf 3293521)) (node (lf 468400752277372964) (lf 53331750395921) (lf 1144045712428351662) (lf 139649252048936)))) (node (node (node (node (lf 4630683653) (lf 1736788) (lf 4630683653) (lf 4630683653)) (lf 12483674284) (lf 12470404365078758055954) (lf 1007715)) (node (lf 2951623176328392572936) (lf 132504104607889) (lf 8389369947) (lf 69827176415294)) (node (lf 144128933447761928) (lf 11732696719620923932726) (lf 9445746397716005191840) (lf 3260711)) (node (lf 10773348923201055662084) (lf 14631420108) (lf 62129722662989) (lf 3285391))) (node (node (node (lf 1543626759) (lf 125358687682646) (lf 1543626759) (lf 1543626759)) (lf 3288719399) (lf 119311307415701) (lf 2056419)) (node (lf 14161191059) (lf 16376021140) (lf 139103322218701) (lf 141304358772929)) (node (lf 6107127827) (lf 12819292335) (lf 468429893160960036) (lf 3326269)) (node (lf 30239321546759) (lf 13758931085) (lf 139104127590573) (lf 117657408552976))) (node (node (node (lf 22541666164743) (lf 139653412798566) (lf 22541666164743) (lf 22541666164743)) (lf 16040583343) (lf 9076798002144061571270) (lf 16577781975)) (node (lf 14295408773) (lf 1107989974220161174) (lf 15101321435) (lf 3318163)) (node (lf 12819112087) (lf 140750441808032) (lf 495453140528414758) (lf 3260743)) (node (lf 127005875298439) (lf 16040730831) (lf 140203907735783) (lf 131951596797976))) (node (node (lf 9887797121270329483268) (lf 62126769446929) (lf 6241869907) (lf 1144052860663316666)) (node (lf 10268893319) (lf 1024059) (lf 53332690051153) (lf 3211543)) (node (lf 53330676293657) (lf 1468220762757849094) (lf 57731273498665) (lf 3277151)) (node (lf 97318121824421) (lf 12396716473473078755344) (lf 62129856716849) (lf 117659958689846))))) (node (node (node (node (node (lf 141838207991812) (lf 138550679928886) (lf 141838207991812) (lf 141838207991812)) (lf 8560081976655523119240) (lf 132506252353681) (lf 508966138500743216)) (node (lf 1216014783430647814) (lf 106114751783057) (lf 4501428942933745877018) (lf 1153060609606975724)) (node (lf 118209782161559) (lf 1423205656265441324) (lf 53332622934048) (lf 3293467)) (node (lf 12953329809) (lf 127007486173319) (lf 62129454227497) (lf 3195235))) (node (node (node (lf 13221568645) (lf 1966192) (lf 13221568645) (lf 13221568645)) (lf 368677) (lf 14430134419) (lf 679987)) (node (lf 7674638256168252850316) (lf 3691405331) (lf 6510321741) (lf 9445881521099734106334)) (node (lf 88520954929301) (lf 12953575611) (lf 6913040483) (lf 3244331)) (node (lf 15369314469) (lf 5436448781) (lf 68726792429645) (lf 3187075))) (node (node (node (lf 11208302727) (lf 125359358771296) (lf 11208302727) (lf 11208302727)) (lf 4228243471) (lf 9003002017000365523092) (lf 1728691)) (node (lf 5704425491) (lf 34638307680295) (lf 69825498701915) (lf 1157564759124345056)) (node (lf 761883) (lf 4362592305) (lf 9003074085041039229092) (lf 3309887)) (node (lf 10846928735012546469894) (lf 5436465223) (lf 69826572574823) (lf 138548129792016))) (node (node (lf 9740061023700435124228) (lf 62125695688745) (lf 9076798001593970114710) (lf 8389615707)) (node (lf 30238247673863) (lf 483379) (lf 15101321423) (lf 3227913)) (node (lf 999903581619536014) (lf 1459212463857246212) (lf 131407143526599) (lf 3244363)) (node (lf 26940786663461) (lf 14966972559) (lf 132507191861423) (lf 1376296)))) (node (node (node (node (lf 9798992004) (lf 117660629778496) (lf 9798992004) (lf 9798992004)) (lf 385069) (lf 1080987069898653840) (lf 141303419347121)) (node (lf 11745222791) (lf 97318390276241) (lf 9224371956933029675162) (lf 1153060609204256988)) (node (lf 12282159239) (lf 35738356211759) (lf 123710025212065) (lf 3227941)) (node (lf 123708011454617) (lf 647245) (lf 128108608659625) (lf 3195245))) (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (lf 11879686285) (lf 50583239802948) (lf 2007267)) (node (lf 1543675923) (lf 1466515) (lf 8389369941) (lf 9445881518900173848766)) (node (lf 720660063086346376) (lf 140200686117047) (lf 1876069) (lf 3178801)) (node (lf 125905692565637) (lf 7315628109) (lf 139104396091621) (lf 3342715))) (node (node (node (lf 11208417415) (lf 139653010145376) (lf 11208417415) (lf 11208417415)) (lf 12819243183) (lf 51682885648454) (lf 2072821)) (node (lf 5704425477) (lf 34088551858214) (lf 69825364451415) (lf 3162371)) (node (lf 172045) (lf 141300197744817) (lf 9003074085041038983332) (lf 3195205)) (node (lf 96218610196615) (lf 7449731143) (lf 69826572574767) (lf 105563317338136))) (node (node (lf 84122371432581) (lf 26941055115281) (lf 123709622493337) (lf 13946306041455445753914)) (node (lf 47832446984199) (lf 12819325083) (lf 17114587355) (lf 3326221)) (node (lf 4362346521) (lf 125907840311429) (lf 8781695141208057757862) (lf 3178833)) (node (lf 26940786647049) (lf 62128917192783) (lf 140203773255855) (lf 126455112319016)))) (node (node (node (node (lf 2483101701) (lf 131954281152576) (lf 2483101701) (lf 2483101701)) (lf 1433773) (lf 5704933395) (lf 9445818464107209818288)) (node (lf 1187857) (lf 132503030833297) (lf 6510321755) (lf 69826438225983)) (node (lf 1253401) (lf 69823216672815) (lf 123709890961569) (lf 3162407)) (node (lf 55528357437477) (lf 1695949) (lf 131957033566376) (lf 3162479))) (node (node (node (lf 1543577607) (lf 138552693194836) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 117112149942421) (lf 2023651)) (node (lf 5570224147) (lf 12013838485) (lf 139103053766869) (lf 141304359002305)) (node (lf 972865490711134344) (lf 12819325111) (lf 59930162274341) (lf 3277107)) (node (lf 30239724216359) (lf 14027432077) (lf 139104396091565) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 139653278580836) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 122610110882003) (lf 17114783975)) (node (lf 14295408787) (lf 100617327796375) (lf 12913288357382577635406) (lf 3252619)) (node (lf 414348759649124364) (lf 140750441922720) (lf 56631493189671) (lf 3162439)) (node (lf 127004935774343) (lf 4058707078566841466894) (lf 13503521126143398363182) (lf 123155503644696))) (node (node (lf 684626317392527492) (lf 35737416572945) (lf 123159866671256) (lf 17114816731)) (node (lf 10268893331) (lf 1126004372998078618) (lf 17114587343) (lf 3293455)) (node (lf 6510092321) (lf 1630279) (lf 1908841) (lf 3342673)) (node (lf 468396903785332744) (lf 62128917192721) (lf 1974385) (lf 105565330604086)))) (node (node (node (node (lf 4630814725) (lf 1753174) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 14430150867) (lf 1007699)) (node (lf 2951695242168969052172) (lf 8855301943827497320616) (lf 53332555767885) (lf 69826371108926)) (node (lf 17593863946260) (lf 11732696719620923932718) (lf 9445746397716005126304) (lf 3309863)) (node (lf 1315106069726666756) (lf 1679437) (lf 62129722662957) (lf 3309935))) (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 4228259887) (lf 9003002018649834406084) (lf 2056403)) (node (lf 7748434236364146507923) (lf 134152365310100) (lf 139103053717709) (lf 141304224686305)) (node (lf 1270064576834265106) (lf 140200551833775) (lf 486445941139210276) (lf 3162431)) (node (lf 56628540153895) (lf 15906611405) (lf 130307497500845) (lf 123154966773776))) (node (node (node (lf 13745036271621) (lf 138554572243056) (lf 13745036271621) (lf 13745036271621)) (lf 16040452239) (lf 8191327264458147414166) (lf 16577781943)) (node (lf 954846693886673028) (lf 1107986125593821334) (lf 123710025162959) (lf 3326211)) (node (lf 12819030159) (lf 1613893) (lf 468430992672604198) (lf 3293511)) (node (lf 819750800968704134) (lf 14966972615) (lf 132507192058063) (lf 138548666662936))) (node (node (lf 95117487743109) (lf 91882494582086001678942224) (lf 8255152219) (lf 2072701)) (node (lf 12282175639) (lf 532525) (lf 53332690051105) (lf 3227927)) (node (lf 53330676293649) (lf 1468229558850871302) (lf 7584161895) (lf 3293535)) (node (lf 97318121808009) (lf 132506252353743) (lf 62129722499121) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2196401857f1009 0xb6616c863b05c1 0xae615c86330585 0x1a72170c2ab05b9) (w 0x104c22848678cca 0x21ae30f842e90d3 0xccc10e486d8d02 0x187c34e43298652)) (q (w 0x1a3c316868a8667 0x1964278845c8d17 0x157c31282d28d1f 0x174030800690df) (w 0x1524317854e90e3 0xc5c0db82ce8a93 0x1c2c393819d042a 0x1b3c36a86d10dae))) (q (q (w 0x19142b6419d800e 0x3ac08f454f8c76 0x21d62e3869a90e7 0xb040d381a10b81) (w 0x21de32384370776 0x21e631c863f0d4d 0x110c2d7803106e9 0x19343398685087e)) (q (w 0x1884168487b8842 0x21fe313845090fb 0x110622486310881 0x1934342863f0885) (w 0x193433886848893 0x220e20984309103 0x404442c65908c1 0x3dc07e800e910f)))) (q (q (q (w 0x117c31c84649113 0x11963ce871c88bf 0x1c76426818b1031 0xc9e19383310439) (w 0x156a445c183026d 0x1adc344488d8a4e 0x36c221488f8ce2 0x224e3d587649123)) (q (w 0x1a2244ac33502c1 0x193c44748978ce2 0x226e35a88969133 0x207244ec3430439) (w 0x181244fc82108de 0x11b440f48a18afe 0x222c40848a39042 0x1aaa445c137030a))) (q (q (w 0xd0416e48a5866a 0x198416e48a78cb6 0x206c45387f69153 0x22b633286989157) (w 0x1a62457c4e308c1 0x60c44a48b18c3e 0x22ce2518434912b 0x224245ac6710d0d)) (q (w 0xc4434e48918caa 0x22e633a82f6916f 0x87245dc57b108d 0x18ec15e48bd8342) (w 0x230637e80f2917f 0xd72461c28d0439 0xc241a648c58536 0x23262cc868c918f))))) (q (q (q (q (w 0x36c40e48cb8922 0x14262618508919b 0x1c0a467c5af0d15 0x36c41c46dd8dba) (w 0x234606d88348e07 0x1daa469c6630d39 0x8541ca872b0f02 0x35c15782bc91ab)) (q (w 0x236614d835491af 0xd6a46dc64f0d11 0x237e0c188dd866a 0x23860ab84910d11) (w 0x1cb610a86e10e59 0xb72471c41f0885 0x74c16c48e58cb6 0x10ca474c32d11cf))) (q (q (w 0xca41aa48eb8826 0x19d410e48ed8342 0x221e27a888691df 0x1c1237fc7a30dfd) (w 0x8b410e47058dc2 0x23ce2da868a91e3 0xb6247ac3110699 0xce410e48f7839a)) (q (w 0x23e625087de8673 0x83247dc32d05b9 0x149c29e48fd8536 0x144e289868891ff) (w 0x117a480c5990d15 0x19ac34e490389c6 0x241e339848e920b 0x1462484c183025d)))) (q (q (q (w 0x196c16f490b897a 0x1cae3958214921b 0x243e0c284e90a41 0x156a488c5c70d3d) (w 0x832489c5270b8e 0x186a48ac28d0342 0x114248bc5b70522 0x198416f49198666)) (q (w 0x40c07c800e9237 0x247618882ce81f3 0x1e6233dc67b0c91 0x247e2eb83951126) (w 0x1b52490c6710d4d 0x1c39389238f46 0x152c11a85c2924b 0x248c3b349278a8a))) (q (q (w 0x1d9a491c395000e 0x132c22749298f46 0x1b7e37086de9257 0x14e2370c2af017d) (w 0xaf2496c42f0c46 0xd7c2a2492f8556 0xac410e4931885e 0x24d633286809267)) (q (w 0xe7249bc6730c91 0x186430983d90b72 0x186411886109273 0x24f633c821c9277) (w 0x48a49fc0eb08a9 0xfdc285494181c2 0x1b5c36a80069287 0x9541268354928b)))))) (q (q (q (q (q (w 0x25261268358928f 0x166c413494b84aa 0x18c091494d9046 0x19ee212867a929f) (w 0x47a4a8c72d0f41 0xeac340495381c2 0x255e49982dc92ab 0xaac15d495983b2)) (q (w 0x25760e8821c92b7 0x17ec1a983090d35 0xd94411495f84c2 0x2496492821492c3) (w 0xb3a393c7270429 0x187c34049638c4a 0x187429c49658862 0x1d9e3b3839492cf))) (q (q (w 0x21c24b4c3f70f71 0x151a36ac6d70daa 0x188434e46d78b7a 0x1b44367800690e3) (w 0x1b4619683528d9f 0x141a4b5c4a30861 0x5c4283496d8946 0x25c6070845492df)) (q (w 0x141a4b9c4ef0d61 0xd7c21749758986 0x25e6073812292ef 0x1aa24bdc0c1023d) (w 0x61c3de497d8ce2 0x175c186895092ff 0x260634c869d0492 0x260e229862705a5)))) (q (q (q (w 0x1a024c2c3710a95 0xd0435849878b36 0x262e26184609313 0x1fa63f484cb0fe9) (w 0x263621182b30c91 0x1f924c7c33b0d61 0x220a4c8c7f703aa 0x30421849938946)) (q (w 0x265e20f8460932b 0xbce17a82f30c91 0x224e1ca88930ef5 0x19e44c7499989ae) (w 0x266e12b8094931f 0x11124cec5990c05 0x12bc441499f883e 0x18641da86129343))) (q (q (w 0x114c311855a9347 0xd741498328934b 0x8b415d49a786ae 0x26a611886870c82) (w 0x10c24d5c5c70d31 0x137c22e49ad895e 0x4342138462935f 0x8b415c49b18cc2)) (q (w 0x138435549b386ba 0x1ee24dac661065e 0x149c2ae49b780c6 0x1d3e3d5874e9373) (w 0x38445549bb8ee2 0xab40d982ba9157 0x14c16f49bd8432 0x65415c49bf80a2))))) (q (q (q (q (w 0x270e1f085f29383 0x27162e885d311a9 0x15b24e3c6230abd 0x11c09b49c98a56) (w 0x273630e855a9397 0xd5c1ae8295064d 0x27462718520939f 0x274e1ff84df0a41)) (q (w 0xb7a4eac59b0a7d 0x4ca4ebc1b501c2 0xc9a4ecc1370046 0x276e1ab835d0526) (w 0x8724eec6410579 0xd74192832b052a 0x76416d49df86ae 0x271e4e3845293c3))) (q (q (w 0x1b0c34484bb01bd 0x2796192821c93c7 0x279e32d832f05b5 0xae24f4c469132d) (w 0x26d24f5c023004a 0x160c41249b58d7a 0x27be2d7868693db 0x15c2478c24f11e1)) (q (w 0xab447849f18092 0xb0e1ae82bd0586 0x22b24f9c0db0889 0x270429f49f58b8e) (w 0x18bc32282ba93ef 0x18bc32282be93f3 0x195420f89f293f7 0xf0e1e1808093fb)))) (q (q (q (w 0xb6a36fc6df000d 0x214a4a4c32b1292 0xb7a4ffc58b0b12 0xcfc19c4a0183ba) (w 0xcfe0d882be8673 0x96416d4a038ca6 0xb8412a82de940b 0x19d410e8a078556)) (q (w 0x197c1704a098c6a 0x283627088849417 0x283e0da830905b1 0x171c3014a118d3e) (w 0x9e413b87c49427 0x285e19c82e0942b 0x1a3250cc5270abd 0x28762cc8a1b8cc6))) (q (q (w 0xb8250bc65b142d 0x1aa250fc32f0cb6 0x9ec3dc4a21927a 0xc9c1ad4a23904e) (w 0x13c16d435b8316 0x289e25d8442944b 0xb62514c52b0ad5 0x9ec40b4a2b865a)) (q (w 0xc0c4034a2d8f6e 0x1aac2f2893c945f 0xc0c42d4a318d5e 0x28d618188289467) (w 0x24a61ca89290ea1 0x162c4134a3786d2 0xaac07f88a69473 0x263c44e8a309477))))))) (q (q (q (q (q (q (w 0xd7251ec6570bba 0x18f42a64a3f852a 0x87419d86aa9483 0xb0c1ab4a43927a) (w 0x1ab431a86ae8587 0xac11981b28d5b 0x1abe025899a8467 0x226a4cdc46b13f9)) (q (w 0x43c47449fd8c9e 0x1b5e32586d691d3 0x27ca4c2c6511309 0x197c4ac49f38caa) (w 0x22ae07588aa92b3 0x1a4edc18713b5 0x1b4c00346db8db6 0x1e36c80068da7))) (q (q (w 0x85236cc7230429 0x1ca410a47238e4a 0x1c9639a82a8842b 0xaa2394c7370551) (w 0x1cec15447358e72 0x1cde3b183948553 0xe5239cc7650729 0x1dac1ca473b8ed2)) (q (w 0xe563b683948ec7 0x14a220ec7790839 0x1e1c29447658f16 0x1dae3c485288ed3) (w 0x19ba294c7850a51 0x1ea4337476d8f5e 0x1e163d6866e8ef3 0x1cfa337c7a50cdd)))) (q (q (q (w 0x1e9c378473f8f4e 0x1bee3d386fa8de3 0x1d5a38bc7a70e2d 0x1e9c3cb47578f4e) (w 0x1b663d386d88f0f 0x107239bc7a70e6d 0x1e9c294441d8f4e 0x19be3d3866e8a53)) (q (w 0x1c32375c7ab0dd5 0x1eac3c7470d8f56 0x1b4e3d586d28f13 0x1ce2391c7ab0e45) (w 0x1eac3b447398f56 0x1de63d587788ed3 0x1c3a373c7a30dcd 0x1e8c38d470f8f46))) (q (q (w 0x1d463d187508e37 0x1c923adc7a30eb5 0x1e7438847258f46 0x1d763ce875c8e23) (w 0x852003c79d000d 0x1e7439d42158f3a 0x1bb63c086ec8e77 0x1c1a37bc7810ded)) (q (w 0x1e043a947078f02 0x1d7e3c0875e8ea7 0x1dfa3bac7810ee9 0x1e0436d477f8f02) (w 0x1d8e3c087628db7 0x1c523a4c74b0e91 0x1d2c38447158e96 0x1c863a587208e13))))) (q (q (q (q (w 0x1be2374c74b0dd1 0x1d2c39e46f98e96 0x1bbe3a586ee8e7b 0xaa2399c74b0e65) (w 0x193c4d442a98e96 0x1e064ac82d88e97 0x21da3c5c39910f5 0x1624411478f8c62)) (q (w 0x1e7632f85708f2f 0x101430847a383aa 0x28444dc46118b62 0xce447247a58b8e) (w 0x8941d588d48f4f 0xd323d4c53b0a7a 0x69415f47ab84fa 0x215c2c288608f5b))) (q (q (w 0x20042c288048f5f 0x21ee2c2882290ef 0x21624acc62d13b9 0x3a4d4c57b0b0a) (w 0xffc28c49dd83a6 0x291632688969423 0x18c0fd4a478976 0x292e19a83569493)) (q (w 0x2792524c27b1491 0xd741ab82870526 0x29361af844693cb 0x282527c5c50d35) (w 0xaea528c24f04b6 0x26f41568a53805e 0x1d2c127821d137b 0x2956161835d06ae)))) (q (q (q (w 0x1a0252bc74d06cd 0x248a52cc53b0c3a 0x143252dc417082a 0x8d42e04a5d87e6) (w 0x298602e8a5a94bf 0xaec52fc3bf14bd 0x18d431d86870d12 0x1a2411888ee94c7)) (q (w 0x70449248ef8d16 0x19c43554a658376 0x29563278a5494cf 0xaf401782350365) (w 0x1a2c34486410576 0x6540da81f494d3 0x29ae155895b05b6 0x26f615689bd0579))) (q (q (w 0x29b614982870439 0xd4a537c0e31289 0x6fc2ae4a718612 0x1caa539c5270b8e) (w 0xc540fa8a75832e 0x241253bc317059a 0xfcc1ca4905898e 0x16741ca4a7987de)) (q (w 0x29e42858607099a 0x1b7c36d8a77120a 0x47c030805d01c6 0x19ac2434a7b824a) (w 0x29f63358698890f 0x118a53fc59d0c01 0x131c53e4a818c7e 0xe5253ec5fd14f2)))))) (q (q (q (q (q (w 0x1334263869714fe 0xc543968a7d0a16 0x1a6c336872c94ff 0x2a0e48285fd14f2) (w 0x2514542c0c90249 0x39c07181eb150f 0x1cac15282d1059e 0x2a2625387630ece)) (q (w 0x3d2545c1bf1371 0x181a546c0070e02 0xc8a465c50d1196 0x7e2547c7230e82) (w 0x248a548c123059a 0x130c3534a9381c6 0x124430185070b8a 0x19c445a86890b32))) (q (q (w 0x198c3444a958cb2 0x181434b850a952f 0x109c08580be9533 0x2a7606584309537) (w 0x29da54fc1870f81 0x18402e80e30db6 0x298253bca91023e 0x32c092843100c2)) (q (w 0xfcc1f78a618946 0x2a8e251850c9543 0x29aa550c1711542 0x2a8440e4a6b8cc2) (w 0x1d8c3c985ac954b 0x2aa607386de954f 0x184555c05d0dbd 0xa9407182d0955b)))) (q (q (q (w 0x6f40db872d0dbe 0x7ec0fc8199032e 0x2ac615382d0955f 0x2ab45574ab381c6) (w 0xcb45354aad9566 0xaac08988fa94d7 0x14c431448fb8cc2 0x2ad60db8726955f)) (q (w 0x141a55bc493085d 0x2aee2498ab9898e 0x47a55ec1cb03e9 0x299a4ebc1f513ae) (w 0x299a55fc65909ea 0x12444804ac18cb2 0xc82480c50d0c0e 0x18a218ec31d0426))) (q (q (w 0xcd440443218a66 0xefc2e04ac3865a 0x189c1684ac58d0e 0x2b2633a8688958f) (w 0x2972565c08d014d 0xcd45604acd893e 0x2b4635b84f5159f 0x29e455cc4971571)) (q (w 0x18453d80c30dbe 0x8b40d94a7b80ba 0x2b561de808095a7 0x2a444158a7b1045) (w 0x2b5c54c882a95af 0x29e455688229533 0x1b7a56bc82b120a 0x7d40fd81bd00c2))))) (q (q (q (q (w 0xe545568aa70452 0x142c24b84a707a6 0x2b5c30386050a1a 0x2a6633f8a991566) (w 0x14e429d819906cd 0x29ae53587f895af 0xaf40ca80c113ad 0x193c53549d792b6)) (q (w 0x198415589d694d7 0x2b6630e8ad693af 0x162c0b88a9914d5 0x29ac35b8a9494d7) (w 0x29ae2c581710c9e 0xc445488a7b1025 0xd34556881294f7 0x29ee55c8a7914f6))) (q (q (w 0x4f454ac0c302ad 0x1bb436d849700fa 0x1cac030805d14f2 0xc3c54882ff0e5a) (w 0x29ec40d834d0616 0x1cb209ec3f307ee 0x1cf417283070626 0x83c17f8318860f)) (q (w 0x29e43a483070422 0xcc1ba43079572 0xc1c1a6880a8ddb 0x240409e882b0cfe) (w 0x5c42fb84fb0d96 0x47a09eca6b0b16 0x1c9a183c0e30186 0xc2c1878a910daa)))) (q (q (q (w 0x1b5618382ff069a 0x192423385670a59 0x1cf63fc82ab0226 0x157a480c3bb0dd9) (w 0x2a662938a7b837e 0x1ac2556c6d51015 0x202c1a683090e7a 0x19c432c84f5155a)) (q (w 0x5c43278a6b027a 0x207c552841f0b16 0x1cf61df8688827b 0x1b6a535c0dd0885) (w 0x287434c4aa58186 0x2ab62e68a1d8c02 0xb4a56dc621059d 0x1adc5334add837a))) (q (q (w 0x2b86248843095bf 0x2372571c5990c01 0x19b418c4ae58d6e 0x23ec3fc4ae78e92) (w 0x2b96572884495d3 0x2bae0c388fb0f69 0x1fe2537c0e714dd 0x2bbe1308aed8da2)) (q (w 0x2a0c34c82ed0e59 0x2bc628585fd14fa 0x2a1a579c2791015 0xa9416781eb037a) (w 0x129c1ca87670e5a 0x99c53f8a88950f 0x1334286847b04e2 0x1cb2544c8230a16)))))))) (q (q (q (q (q (q (q (w 0x29f653e8a83062a 0x2a0e13882671512 0x2a26248888f1055 0x299a57ac64f0a1a) (w 0x2bde41586b7066a 0x2bdc2618a890a0d 0x2a2c42e4a898c9e 0x2a2432c865d10ae)) (q (w 0x2a0c544caf50bfa 0x9e4405858b15de 0x29fc543850c95eb 0x1b443fe830714fa) (w 0x9845788ab9099a 0x9e4407827104ce 0x2bd441e880f15ca 0x162c09e827904c2))) (q (q (w 0x2bac5794a7d82e2 0x162c5418a7f84f6 0x29fc544880a9507 0x29fe2c582791506) (w 0x29f453f897f101d 0x4f413c827b02e2 0x48c0648aa8827b 0x14e24bfc125060e)) (q (w 0x12842864a7d8b36 0xba43968a7894ff 0x2a0e340850d0cce 0x2a1e2cd84a114b1) (w 0x166c0b884a91505 0x99c55088371062 0x1d12544c13d04e2 0x2aa618f8215842a)))) (q (q (q (w 0x24a456b4ae585ca 0x1a02494c61d0cce 0xfbc1f989290952 0x20c4494c59b0c0e) (w 0x2a2409e8aa1106e 0x17fc2864a898b16 0x20a40b884a91506 0x2a0e09e826704e2)) (q (w 0x7ec29f806106cd 0x2bc615286289543 0x1ac2579c4f308bd 0x24a44114af58cb2) (w 0x2a242148a831052 0x157209ec58b027a 0x1a6a494c5cb0376 0x1a7a541c23f0482))) (q (q (w 0x22d2544c23f0482 0x198c5274af78d6e 0x7dc01f86ce949f 0x33406285370246) (w 0xfec218842f00c6 0x1e4c39b8775082a 0xe941e485ab0f1a 0x2b0257cc50d0a0e)) (q (w 0x1b0457b85b70652 0x2bf639c877095f7 0x174091803f03ed 0x2bf657e83fa95ff) (w 0xa042d587890e61 0x16aa580c225074a 0xe94581c7370f1a 0x89457c4b05844a))))) (q (q (q (q (w 0xf241b08a6095f3 0x2be4496850d0a0e 0x7da530c13d02e2 0x8945814af980c2) (w 0x8f456d8a82960f 0x1aec46e4adb847e 0x149c2eb86989613 0x8843d48b0b8c3a)) (q (w 0x1cc43cc82810422 0x1b6439747a98e72 0x14fa587c281161b 0x293c30b4b11803a) (w 0xc2419385b70d0e 0x293e40286c106b2 0x2c3c589c315059d 0x14fc312822103ce))) (q (q (w 0x2c5657e83a10a72 0x14fc31281e7059d 0x2c0458a4b178a72 0x9845278b1595b6) (w 0x2baa58cc34507da 0x193c47d8b19162a 0x8942d54b15868a 0x2c4e1528b129633)) (q (w 0x741b386df0ea9 0x14fc0cc89229637 0x2bc0738b031636 0x1acc4904b03898e) (w 0x202432e85dd163b 0x299a58fc8051006 0x7ac1694b218682 0x740924b238246)))) (q (q (q (w 0x664030853f164b 0x2c8c07180e70da6 0x1e2458c8ad70c4a 0x2c9e1fd87710e9e) (w 0x2ca6369877b09ad 0x293e3278aeb149d 0x2bae26383c91629 0x4940918b030ff1)) (q (w 0x2bac031826f07ea 0x2012575c3c911f6 0x23ec581c80915f6 0x2c9a58ac64f0986) (w 0x1b045604b2b8792 0x2c5c413882b0612 0x2c5459583a1074a 0x2bec4154b158986))) (q (q (w 0x2bac58a80971446 0x193c28384c30a1a 0x19cc1c1839c95d7 0x14942938649104a) (w 0x1984155853908ce 0x107c089839f0742 0x207457e87f9160a 0x1c141ca4afb8c9e)) (q (w 0x2bea58acaff01ea 0x131c1e484c3027a 0xc441d08b1695f7 0x2bec4058afd160a) (w 0x2bee26383c9027a 0x14b2582c2771015 0x248415586490bba 0x107c33886590d66)))))) (q (q (q (q (q (w 0x209c40e882b0ff2 0x1acc5604b2b8c9e 0xbac3928726965b 0x130c09e8b2a85d7) (w 0x2c5a595cb0515f6 0xe841d286ab0612 0x2c9c35986710cb2 0x205258bc8271056)) (q (w 0x24842e285dd1516 0x205c40d86b30cb2 0x2bec58b8b2a964f 0x298409e8aeb160a) (w 0x143428383c90986 0x175c34d4a6182e2 0xd5257dc66d15d7 0x2c5e35d8b05865e))) (q (q (w 0x3a595c6250abd 0x20a2597c115021a 0x8f416a4a6194c2 0xbf446a4b31847e) (w 0x2a0c263850d0792 0x199434085a70446 0x2cd629386289667 0xd844964b378bae)) (q (w 0x1dd41fd4b398b4e 0xbf45874b3b8e56 0x270259fc223167b 0x2d0609281f70182) (w 0x1bac369807d1529 0x18402e83fb0ee2 0x25143b983fa8dd7 0x12143758b40952b)))) (q (q (q (w 0x2c22375c3c91332 0x1bac2864b41830e 0xe844b386808dd7 0x8f43754b438b4e) (w 0x14345a18223167e 0xf2459d46eb82e2 0x2cee17d850d1686 0x2cea59fc9bb07f5)) (q (w 0x5c411186eb04c6 0x25144e08afe8dd7 0x30417e87270192 0x9940928123015e) (w 0x5c459986eb00c6 0x1bae5308223027a 0x25ba530c4f51035 0x2c7c40346eb8dd6))) (q (q (w 0x2cce020855e963f 0x2cee120823d1371 0xa9436980e71645 0x2d161408b0f0e62) (w 0x20625a3c5dd10b5 0x3340924b27964e 0x149c29d4b4980c2 0x10d41b08a5a9697)) (q (w 0xf4c2ad4b4d8862 0x2c925a8c3cd169f 0x2bc36f4b2580c2 0x7bc0cc81250246) (w 0x2d56327892e96a7 0x1aaa599c03f1665 0x19c41a0865909ea 0x2d5e40c881b0fee))))) (q (q (q (q (w 0x7bc3128b010a75 0x2d660918b231662 0x2c625adc3a106cd 0x2d6c29f8b5d874a) (w 0x251436f87910eaa 0x2d8627a886296bf 0xc7a5b1c309059d 0x177430c4b6585da)) (q (w 0x2da6293853896cf 0x2be2588c1991621 0x1e343ca86cf16a6 0x2dae327895a95f3) (w 0x4945b6c0c10571 0x2dac50f886296df 0xefc278839c96e3 0x223c45a8b030912))) (q (q (w 0x201c3fb88090c9e 0x1fdc360880496e7 0x7bc5b74b75900e 0xebc29f4b77832a) (w 0x30c4a24b798752 0xc6434d4b7b8ece 0x2a0c14085d70422 0x18743a287330f3e)) (q (w 0x14ec39d83950ec6 0x2ddc5bc8b071696 0x1cce266847b09fe 0xf404ec1510139) (w 0xf60578199151a 0x2bc01e8b791629 0x1ccc0318123024a 0x13fc27e847b099a)))) (q (q (q (w 0x11f4059841c807b 0x44c17140b38856 0x10ae155841d8cc2 0x1a6417583cb166d) (w 0x2bc3c380b30d3a 0x48c092872f0cda 0x8840f78281161e 0x1d3c5ad40b39512)) (q (w 0x175c3d487990926 0x187459286990796 0x2cc5a5853b0a7e 0x142c1d18a891602) (w 0xbae0318b6e8167 0x1cc407380e30da5 0x7bc0cc82810246 0x2a4c59142818442))) (q (q (w 0x14ec29f8625164a 0x1cc657f8b79160e 0x1b4c37980870139 0x48c09280e701c6) (w 0x1cc40f781990502 0x13fc27e847b099a 0x1cce16681f6813b 0x1a643cd83cb0bad)) (q (w 0x38c30e8b25128a 0x2d2c29d853f15fe 0x2b6c580828116b2 0x2b5c21685388503) (w 0x1d543d08b5d1616 0xe8c0f38b5315f2 0x1cc416689048f53 0x272398c7a903ee))))))) (q (q (q (q (q (q (w 0x2ca01ec03d15b6 0x1a2204ec50b0502 0x2ce32782c10c82 0x2c4429f842d16bd) (w 0x1e3437d80f48503 0x65457f828116ba 0x48c09280af05d6 0x39c398428180c6)) (q (w 0x48c09280af0502 0x142c04e806307e2 0x1bac09e803d1512 0xebc583403d82e2) (w 0xa060be8b76813b 0x1ce4186879915d5 0x14ec5a5861d11aa 0x133404e828116f2))) (q (q (w 0x98c375813d08f6 0x1e52175c03d04da 0x1bee58c83f18e5a 0x1bec04e830d1209) (w 0x2d2c30e8980813b 0x14ea04ec09d0a76 0x1a64186861d0df6 0xe8c04e83cb0d3e)) (q (w 0x4f4175850b0502 0x9b4131817d0dd6 0x19b434e403d807a 0x205a175c30d013b) (w 0x2182398c6b30d6e 0x1cc6398881b0d82 0x2c6a3d4c47b1331 0x1aec4314981885a)))) (q (q (q (w 0x1cc6398885f1032 0x2d5a1c0c38107ad 0xf5e3988b7311f6 0x206c549c64f112d) (w 0x1cc45b98b711032 0x2bae1d7853895af 0x2506248894115ad 0x2d8456bc5dd0d59)) (q (w 0x2c0642f886310b6 0x2a2a583ca61164d 0xcd458086ad0b8a 0x2c1c059886316c2) (w 0x7bc4a081250182 0x25063988491032a 0x2602583c655106d 0x260429e4b0b8186))) (q (q (w 0x2c8c08f8625054e 0x14fa588cb7915fe 0x25143c88b191302 0x2c440718b7915fe) (w 0x1e4609280c9024a 0x8fc18f82111689 0x2c6429d8625059e 0x7ac0038af90e8a)) (q (w 0x38c3c8806100c6 0xf5c57f8b791622 0x1bac01e81711282 0x149c59943d7827a) (w 0x218c1a08b008f23 0x260620f84469283 0x2c4640484f5163d 0x1ea2140c28107ad))))) (q (q (q (q (w 0x30c57c47a996f2 0x7ac585853f1632 0x2de457f8123023e 0x2d6c249873895f3) (w 0x1d3c3c48b190a7e 0x2c2e5bc83fb0ee2 0x2c6458acb4b0395 0x1b7c36987950e32)) (q (w 0x2c8e0fb8125015e 0x1ea63d48b0b0a15 0x20a441586b3104d 0x193c44b882a9617) (w 0x2c7c4a0cb0b1282 0x124426183cd1432 0x2c7e27a882a9617 0xf1c50c89411621))) (q (q (w 0x7ac3d48b0b0a16 0x2de457f84911646 0x5f413b826315f2 0x1e3438b81ca8f53) (w 0x14fc29e8b190a4e 0x1ea40308b2503ee 0x4f41408aff16f2 0x98c0be803d0dd6)) (q (w 0xbe4395403d87ae 0xa0613682630db6 0xa043d4c0611509 0x2ddc57f8af901c6) (w 0x5f4375813d007a 0xf2c34c403d87ae 0x20221ebc4cd0a16 0xcc007494189ea)))) (q (q (q (w 0x1bac254803c950b 0x1bae06b800e807b 0x208a4bcc05d12f1 0x6c0fb403d807a) (w 0x2c2e03086da95f3 0x2de06280b70861 0x1aac35885dd0d99 0x7d457f8b149623)) (q (w 0x1c8c23281970456 0xf5a58ac7410e8a 0x129c3b185ab15b2 0x1cac3a6878d092e) (w 0xb9458a83230db2 0x1c843aa4323869a 0x2bfc5a58aa10396 0x65c11581f516f2))) (q (q (w 0x1840fd43238646 0x1acc4704aa18332 0x20a4327882b0ce2 0x5544138153028e) (w 0x12a4191834d0626 0xf409e84a30daa 0x5563278b06828f 0x1fe4191c66105c1)) (q (w 0x1fe45aa882895b3 0x2b64070897b15ff 0x12a40aa89d695b3 0x8741988ad893af) (w 0x1a2c34485b70cea 0x1fdc4028b75100e 0x4f4254815513ae 0xcc60a38491007a)))))) (q (q (q (q (q (w 0x1b043b38a9707ad 0x20a444788271056 0xc1c405894502aa 0x2a842548497094e) (w 0xf409e833112f2 0xb8a0a3c1470922 0x128c0a3433183ba 0x275e184869c828f)) (q (w 0x117a0a3c171028d 0x10ac3fc4a9781c2 0x6540fa86d5036a 0x10ae1a683090572) (w 0xaac171805308cd 0x3c36a87f90cc2 0x47c070834d0612 0x10ac06080dd01ae))) (q (q (w 0x202c20f85070986 0x1b56261845e8857 0x51c01e842b1039 0x1b4c07187f88857) (w 0x2c1e0ca853e95b3 0x2ad258ac6c1104d 0xfec03181f9060a 0x25e418389450ee6)) (q (w 0xbf428685070792 0x1dce3238460860f 0x24b61d083a51259 0x105c02e80631529) (w 0x24b40658431024a 0x2d2428685070792 0xddc36a4a95827a 0x2a560a38a948dab)))) (q (q (q (w 0x229258cc0870135 0x185a452c86316c2 0xe8459f4297852e 0x6dc5744b2396b6) (w 0x2ae439c4b2583ea 0x14341e48307063a 0x2ae439b43078a0e 0x2864183824b0baa)) (q (w 0xc143918b2503d2 0x1e1c042837d05fa 0x1dbc39f86f10eae 0x17403183fb0ee2) (w 0xd1428383c91542 0x2c62042c50d1686 0x1dc407a83fb036e 0x53c36986f30dfa))) (q (q (w 0x4940fc803f015e 0xf2455080850246 0x2162868b430a0e 0x149c4158ac11601) (w 0x2dcc16886290612 0x120c08f87310162 0x1ce456c84c70902 0xfec3b884c30da6)) (q (w 0x29dc59440f58792 0xb4c167811b01c6 0x14e429f862503d2 0x17407a8391074a) (w 0x2a841e480631646 0x2c0c14e8a4e81eb 0x3d440388050f6a 0x5541a284c307da))))) (q (q (q (q (w 0x1a6a07ac8fb00c6 0x2b3c452424b8cda 0xc1e1a287311056 0x25143d08afb0e4d) (w 0x48c09280af12fe 0x2a440df81b7060e 0xb0431d86410ff2 0xfc550815511f6)) (q (w 0x49406081f90246 0x3d40fd8197032a 0x141c04283c90986 0xf409e842b0a1a) (w 0x178c490403d828e 0x193c2db88b4810b 0xf654a803c81eb 0xfaa09ec5c5052d))) (q (q (w 0x23420185df0706 0x5c401e414789e6 0xa5e3598896807b 0x6d417143078c9e) (w 0xe841d2886c8807 0x1d8c3c985a88857 0x1bc63d085d68bab 0x249201ec03d1045)) (q (w 0x1284283473f8602 0x207c3cb803c8f0f 0x98c136872a807b 0x25fe189834c914b) (w 0x293e2f081d90ad9 0x28c253bc6b301e9 0x196c1978b17052a 0x11dc2304a918d76)))) (q (q (q (w 0x2a8631e86b0952b 0x1acc07a83390d55 0x107c2334acf8ce2 0x2bee20a842e95b3) (w 0x1a32580c3370439 0xca45184b038cea 0xca45104b178d76 0x288635d82950512)) (q (w 0x15f454583cf0abd 0xdd258cc1bf0a4e 0x2c8e22184450772 0x1a1a592c00b01ae) (w 0x14d43404b278cea 0xf242834b29885e 0x248412e8a42966f 0x1a1a59fc0f51582))) (q (q (w 0x141a5a2c21d0b6e 0xd0c5184b538952 0x1334263876296b3 0x1334263876696bb) (w 0x2ade20a8ab696bf 0x13b45b7c4f30739 0x2dce08988a696e3 0x14325bbc4910a0d)) (q (w 0x2dfe24f8b7d87ea 0xa2614a82890439 0x119a07ac0f50651 0x201a5c0c0e106ee) (w 0x276c3dc4b838942 0x2e1e3338680970b 0x17c2529ca530579 0x2b044908b8984ba))))))))) (q (q (q (q (q (q (q (q (w 0x117c07082d49583 0x2e36213800e9717 0x22025b9c2ab16e5 0x1aa2440c5b5097e) (w 0x27825c7c5e50686 0x32c4d649e1867a 0x2e4e598834c9723 0x8725cacb3b0699)) (q (w 0xdd25cbc291050a 0x2d442854b998776 0x2e6e021837c96a3 0x1e4e1b487530f25) (w 0x8ac00e8b9d8b52 0xd844364b9f8862 0x2cdc2864ba18b4e 0x81e0f18206966f))) (q (q (w 0x29bc5d1c1c505a5 0x2e9639587270db6 0x2e9e1e583c70ab5 0x8a40cd4b5196a2) (w 0xd9406684349753 0x2eb61f0838c9757 0x12e45d7c4b30739 0x1c38080f09763)) (q (w 0x2a40108080800f 0x5dc4b64021814e 0x58c12d80949767 0xf04040425b82ca) (w 0x28c054822f0052 0x1af44d983288103 0xb0e32782c2845f 0x196c4be43c18d86)))) (q (q (q (w 0x2ed6261869c9367 0x22d2289c50f0a25 0x12ec2204bb7846a 0x2ee62d786848883) (w 0x2882500c65f1401 0x22ba5ddc6570bba 0x27c2457c46d0202 0x16c42a449f1808e)) (q (w 0x2efe0838460977b 0x1fb63f685850fe1 0x25f41aa860915ed 0x2f0e35b897c9783) (w 0x14325e2c06f0271 0x3f409b4bc787ee 0xa825e4c0690302 0xca41ab4bcb84a6))) (q (q (w 0x25d25e7ca3f179b 0x11409c4bd182d6 0x19945944bd38266 0x2f564fd854a9653) (w 0x2f5e367874d06d1 0x7825ecc0c11105 0xdfa5edc2570cbe 0x5ac2834bdd879e)) (q (w 0x2f862de868c97bf 0x23525f1c57f1425 0x1a741e785cf0cda 0x59a5f2c44f0d3e) (w 0x195415e4095812a 0x16cc0d6854697cf 0x2fae295854697d3 0x3a502c25d1409))))) (q (q (q (q (w 0x118a5f6c109021e 0x3743754bef883e 0x2f0607a8bc097e3 0x180a5f9c04f03c1) (w 0x173434c4bf584c2 0x61c536835297ef 0x2fee12681e097f3 0x27925fec4bb0d15)) (q (w 0x131428349e58322 0x199434d4bff892a 0x11ec24084309803 0x300e07584528903) (w 0x1922602c4af085d 0xabc5424c078a56 0x111c604c2b9057a 0x303606588b29817))) (q (q (w 0x2eca607c1770a0d 0x17943564c118996 0x1ab412f81669827 0x22462378890982b) (w 0x305e35f84070a3d 0xae2068c0d102ad 0x17743534c19834e 0xba45784c1b8cae)) (q (w 0x107c2358886983b 0x307e1f6851a910f 0x178c610c4e50d59 0x309632e84629847) (w 0x309e35d829b11bd 0x111a614c1830265 0x13a43564c2b8a86 0x30be27b86ac985b)))) (q (q (q (w 0x192c45a4c318bc6 0x19345134c338b7a 0x30de3388b8e986b 0xf7e23083df08c5) (w 0x30e60c08075025d 0x111622183b90889 0x22da61dc3830d1d 0x1442304c3d8cca)) (q (w 0xeec2e04c3f88ba 0x4441c2845e9883 0x311608884669887 0xdd2623c5af0a8d) (w 0x1aaa624c5af0b6a 0x48a5c4c6a71712 0x132c61e4c4b81d6 0x313e0da82d4989b))) (q (q (w 0x50a628c38508cd 0xd4a629c675091a 0x12445ef4c55864e 0x315e0b9834c97bf) (w 0x30fa5dcc64b1771 0x300262cc6350c7e 0x69c15f4c5b8b8e 0x18c0924c5d8ca6)) (q (w 0xabc21380be98bf 0x2c9a05fc0fb01a6 0x14ac2a54b278b5e 0x241e26c890698c3) (w 0x27ba631c6c30d11 0x109461f49ef8c96 0x319e13c860498cb 0x2cfa61bc6b3186d)))))) (q (q (q (q (q (w 0x179c3094b3f8d66 0x16560f285948bcf 0x10ba634c38d08b9 0x3841694c6b8942) (w 0x36c23588e298db 0x31be212846091c7 0x13b621284ed08c1 0x31c634685990c0d)) (q (w 0xb8a639c6bf119d 0x196c4c44c758cc2 0x12ec326843e9313 0x31e60ea82de98ef) (w 0x36c63dc655057d 0x9c018813498fb 0x265e330899698ff 0x1a32198c3090661))) (q (q (w 0x194c15f4c818922 0x34c15f4c838556 0x212642c653034e 0x69c641408589ca) (w 0x322643f82d2990f 0x322e06980d9001d 0x117c23083891719 0xab415d4b8d8cba)) (q (w 0xa0c4614c8d834e 0x744142820a9187 0x324632f82da991f 0x15ca649c6570ad5) (w 0x235264ac5dd0cae 0x1e8a64bc315062e 0x62c5844c998a56 0x1af40c58a4a9613)))) (q (q (q (w 0x108c06b86e09937 0x12d421289068dc3 0x32761778142920f 0x58a4d9c3391365) (w 0x11c40994c9f993a 0x41c236845e9943 0x32962df854c9947 0x17c264cc58f1931)) (q (w 0x114a12fc25f07d2 0x329e07782d30086 0x2462654c3c706fd 0x4ba48cc3110996) (w 0x1e12655c0c10302 0x3743d64cad8ec6 0x5dc5a947ad8caa 0x32be2708ca296a7))) (q (q (w 0x2782658c8c711c9 0x5bc08f49e18cbe 0x32d606589a09967 0x32de35884c308a1) (w 0x1e6a4e4c1d91391 0x3204217479b8eb6 0x22c645884509903 0x1a1a65cc647057d)) (q (w 0xd5a65dc4bd0b82 0x195c4be4cbd8306 0x5fc4654cbf8bba 0x119a13ec27d07ee) (w 0x8122b3c6490ace 0x130c3564cc18342 0xeec1b94cc38b8a 0x1ac431f8466998b))))) (q (q (q (q (w 0x19942658698998f 0x332e254850c9993 0x323262ac18318a9 0x1b40974c8d8ca6) (w 0x333e1ed8522999b 0xf5c1e3861f1255 0x272632f89c899a3 0xdca50cc57b1431)) (q (w 0x101430d4cd38066 0x11a45134cd58b6a 0x30ca513c41f0c9a 0x1acc65f4c338d6e) (w 0x238e32a88e2997f 0x1e4266bc57b1371 0xa745a047918af6 0x2c9e3258b269683))) (q (q (w 0x29aa631c64f18c5 0x16446474cd98caa 0x1e2e25b878a991f 0x244a539c58114e5) (w 0x15ec5a545798af2 0x2c9632a8b249227 0x23b25d0c4ab1741 0x1ad452348ed8d6e)) (q (w 0x298e3158a62948f 0x2b02567c65b159d 0x193c5344ac18cb2 0x2f3e35d8bce94d3) (w 0x302a07ac6bb01e9 0x1b0c4f24c0b8caa 0x29f62c28a7c93cb 0x159a5a2c64f1689)))) (q (q (q (w 0x195c58845678cba 0x2f0635d8bc09623 0x103620783970819 0x103e2b786370ae5) (w 0x2a2a2b7c2af1909 0x108c59245738afa 0x2c962558b389517 0x2d0a496c3a31259)) (q (w 0x12ac2154b398746 0x2cfe32c8b3e8857 0x2daa5a1c64f1781 0x127c1ca4bc18342) (w 0x3245524c858926 0x2cc31f8c2a954b 0x1f9a615c6890d16 0x26dc3e84cdb93da))) (q (q (w 0x337e08987f699bb 0x1922670c6b51241 0xeec3454ce38a5a 0x334e1dc8cd299cb) (w 0x339e20d80e508a5 0x2c82674c4730a39 0xb9c1674b218cb6 0x258c2ae4ceb85ca)) (q (w 0x33b6120823f12c7 0x1faa677c06d001d 0x33c63ff88490ae6 0xb82679c0eb0241) (w 0x196c3244cf5865a 0x16dc3454cf78ce2 0x33ee25e839c99f3 0x28ec4314cfd896a))))))) (q (q (q (q (q (q (w 0x82267fc7df100e 0x248a680c06d03a6 0x21a422780e506f2 0x1ce43bd84d49a07) (w 0xe5424c842e9a0b 0xb4a683c6df17ae 0x10ba684c0ed054e 0x1cfa4aac4ab12aa)) (q (w 0x342e218842f003a 0x67a686c221033d 0x3645e24d0f8e16 0x3ec0698132978b) (w 0x344e0758c889a23 0x14325f3c0db17cd 0x13bc1ce4d1582ea 0x69415c44ef89ee))) (q (q (w 0x21ee43d88269a2f 0x315268cc5eb0d61 0x36c15c81a10506 0x68415e82ad043a) (w 0x346e32a80db0572 0x209a68ec0db0571 0x8a42d54d1f87ee 0x16ae311853d0a72)) (q (w 0x119a667cccf0a39 0x1812690c65909c2 0x2fda691c23d048a 0x11a463b4bf78c3e) (w 0x18141128aa698ef 0xfc0794d258c02 0x117a693c2d1059e 0x2352694c0450092)))) (q (q (q (w 0x14f429d83ab0b3e 0x19ac26786989a57 0x21f643e869a9a5b 0x10ca697c76106fd) (w 0x134446a436386c6 0x1ad45904d31899e 0x142c1d185069a67 0x2bf413988d49a6b)) (q (w 0x7542c7856c84e7 0x73410e4d378a56 0x190433a82df1a73 0x1b3c3714d3b8c6a) (w 0x71a69ec0670dc7 0x1a7a69fc7270e36 0x11fc6564d4189a2 0x3a656c629169a))) (q (q (w 0x23643e54d43855e 0xb4c312855c9a8b 0x11826a4c1bf1a8f 0x352e2138661021a) (w 0x812672c3b919c9 0x103a6a6c20b004a 0x41c4cb4d4f92ba 0x2e341c6845e932f)) (q (w 0x354e11883589aa3 0x173434c83c90c01 0x355e1c485709aab 0x1d9a6acc65d03ae) (w 0x175a6adc4c9098a 0x7344994d5d8482 0x280a499c2d90f4e 0x197c63c4d5f81b2))))) (q (q (q (q (w 0x195406e844698f3 0x34de32f8d369ac3 0x219a6b1c4a10861 0x1241c54d658996) (w 0x35a62c6856c9acf 0xaf4604864713e5 0x27ce32a80db17a6 0x30262b680530ad5)) (q (w 0xdfa6b5c0c11359 0x31126b6c7670eb6 0x18ec5294c458712 0x6fc0fc4d6f8c56) (w 0x35ce07789229ae3 0x2a8a5e3c17b178d 0x168c46a4aa382ea 0xb6c5f982dc9aeb))) (q (q (w 0x35de03181f897e7 0x1aa26bcc69705a9 0xddc2074d7b8cae 0x35fe0b681229afb) (w 0x25c2697c6df1a5d 0x15d44b8c2e306ee 0x189c6014d818cbe 0x1a543144d8385a6)) (q (w 0x361e07684509b0b 0x2f9a4e5c04f1395 0xf244914d898556 0x126c25687669b17) (w 0x5dc1a64d8d928a 0x364643882ce9b1f 0x300a6c9c3091b1d 0x31da563c0eb158e)))) (q (q (q (w 0x107c5354c77883e 0xb6a6cac4bb0c9a 0x113416a4d978556 0x14ea6cdca191b33) (w 0x4ba6cec2270456 0x92446a4d9f8202 0x1cc0d282089b43 0x6fc595891c9b47)) (q (w 0x369636f87609657 0x192460c6d31181 0x3bc4e346e38dc6 0x5f41a649c786f6) (w 0x199c24c86809b4f 0x36ae080845e9b53 0xaea6d6c16f0699 0x36426d7c62b0c76))) (q (q (w 0x6fc16a4db18986 0x2cac6cc8d909b67 0x23526ccc1bf0622 0x167446a4db58b96) (w 0x1341c64db78b3e 0x332e0b88cca809b 0x47a49fc4cb127d 0x2ea429c4db981c6)) (q (w 0x174434c4dbb8a7a 0xd9429e4dbd899a 0xdec50c4dbf8332 0x13441ca4dc18382) (w 0x3716186824a9b87 0x371e2ce892d0c0d 0x113a6e4c53703e9 0xb6a6e5c3c717ee)))))) (q (q (q (q (q (w 0x2c2c0924dcd836a 0x1c9c0de89449617 0x374607588689b9f 0x199e333847b0d01) (w 0x374e43481191105 0x141c285849514f1 0x39407486de9bab 0x376618486ac9baf)) (q (w 0x23526edc3a50b59 0x8943004ddd8446 0xd7c4754ddf8c0a 0x25be254896e91d7) (w 0x39407480190dbd 0x19a6f0c11f024a 0x1b9e3b386e702da 0x360a6f1c26b0e55))) (q (q (w 0x3796075803b0072 0xfcc6f3c4a70a19 0x37ae39187189bd3 0x168434083a30c01) (w 0x37b608989e88747 0x37b26f5cdeb0391 0xc343954ded8cc2 0x273443a4def8626)) (q (w 0x50c0b149cd8b8e 0x37ce20989549be3 0x237a6fac3cf0729 0x18742ae4df78d7a) (w 0x37ee2e389ab1bf3 0x25125bec4a516f9 0x7144e34dfd81de 0x90c124855c838b)))) (q (q (q (w 0x38061e786049bff 0x1b4c3ac8ca906fe 0x21a422780e501d2 0x3a40904e038826) (w 0x5341a64e0580ba 0xec02181f89c0f 0x126c39c4e0986fe 0x104c2278e090eb2)) (q (w 0x100e20181f49c17 0x1d646eb8e0908a5 0x3802706c739072a 0x104c2278e0b078e) (w 0xf4c1e486049c17 0x382c2408e0d1c1f 0x10c421983a904f2 0x26843f94e0b8826))) (q (q (w 0x38460b78b489c1b 0x37ba709c1790f55 0x167c6984e1585fe 0x1a5c3028603125a) (w 0x34ca70bc30d0626 0x7c0fd4d3389d2 0x38246548e009c33 0x113c02086df0ec2)) (q (w 0xd32700c41310d2 0xf342294e1b8292 0x36966d28ca89c3b 0x380270fc2791c35) (w 0x1b7a700c86901da 0x1ad45334e2181de 0xda423d8afa9c47 0x1cd2712c755072a))))) (q (q (q (q (w 0x2bac2174e2785ce 0xde45a74aeb86c2 0x375c1ca8b4f9a06 0x37040b7849b023e) (w 0xd9421883a90a4e 0x22b2681c4130866 0x13442278e29879e 0x38b60bc80669c57)) (q (w 0x104c4a28b4f0ecd 0x38be0b78124969f 0x26dc20381890a45 0x12444148e2f0d7e) (w 0x268441084130862 0x10a408b844b08e6 0x38c470588269c63 0x104c21983651a06))) (q (q (w 0x92a681c7e71326 0x382e6f784d11aba 0x24b42864e318e4e 0x340e0658d029c67) (w 0x248e0df8d091245 0xea41b28de51ada 0x10c42198cf30902 0x21a42098c03079a)) (q (w 0x126c2184e3581d6 0x2bac5a780cb0826 0x39420985271b7e 0x202271bc86901d2) (w 0x2b0c447885d1416 0x1fdc699881a9c73 0x193c71c8e3b9022 0x1a2435f88169c73)))) (q (q (q (w 0x1a7c18c8a891c06 0x33d2701c64f1022 0x21243ff8cf58cbe 0x198c3368e0318c6) (w 0x340c2518e390d32 0x1d04218849101c2 0xd9469783cf0da6 0x21a407280e90866)) (q (w 0x380e209844f1c6e 0x216c4038cf51031 0x380c71ec9a119eb 0x38dc43480e11a06) (w 0x7ec11e81ca9c07 0x32c7014e3783ee 0x2dac01780de9c07 0x10a43fc8e3f96aa))) (q (q (w 0x39044d688289c83 0x45c2408b4f015a 0x2bac6df8dc11c06 0x390606584130a4e) (w 0x132408f8dd71909 0x390e209843109fe 0x1b7c722c05d0241 0x134471d4e479bae)) (q (w 0x114c002837e9c93 0x1ce46eb8e470eb2 0x38471c4e47872a 0x392e1e684d108a6) (w 0x12442408e471c86 0x10cc1b284310752 0x38471e4e4d8826 0x391c20983cd08a6)))))))) (q (q (q (q (q (q (q (w 0x12041d483651c9a 0x38f620984310866 0x38f2723c04303ed 0x340c7018e410196) (w 0x380c0658e349c07 0x1fac63187f29c07 0x2d3c64284991c6b 0x10cc24883651bae)) (q (w 0x3a407284130862 0x197c3f785270c6a 0x1f8c070832d05c2 0x149c1bc8aeb0196) (w 0xcb4170865f0fde 0x104c434844f01c2 0x380c3f18d030fca 0x38f63618a68969f))) (q (q (w 0xd9472187eb1c1a 0x104c21884330922 0x340c70187e50a5e 0x1b9a5a7c0cb169e) (w 0x12041d483651bca 0x10c4219887319e6 0x21a42098c03079a 0x367464b46e781d6)) (q (w 0x32c3734d03899e 0x1cd25a7ce03169e 0x2f5a6cec19f0422 0xea40748e0381ca) (w 0x1a3433186989c1b 0x38467088e0c9c83 0x202a486c2ab1219 0x104c21884331c22)))) (q (q (q (w 0x83c0e54e1190d2 0x38dc686819f03f2 0x393e113819e9c9b 0x38465a780cb1c21) (w 0x2d240fd816b15dd 0x3ac7068019003e 0x104c218843310d2 0x3836515880695df)) (q (w 0x2bba728c7211c6d 0x2bbe5a78e110196 0x3492708ce490e6d 0x1dbc40b83f90b8e) (w 0x392471d8e11182e 0x5b440888190f6e 0x1244261816f135a 0x2d2427f816b01d6))) (q (q (w 0x120470283a91c06 0x104c2188b4f0866 0x243440d4e1195de 0x13440b7890d8fee) (w 0x384471b87190e72 0x6d45a480eb01c2 0x380c00c801f03ee 0x120470284310752)) (q (w 0x104c2198b4f15de 0x7ec0b5826115da 0x380c00c801f1692 0xea47028b4f01d6) (w 0x2bb620984310866 0x4841e68061146d 0x12041d48aed08a6 0x2d3c20984310866))))) (q (q (q (q (w 0xe842864aed95de 0xb540de8d2e95df 0x114c1e683111b32 0x34340fb4e038826) (w 0x34bc38981bf1ae2 0x22644044e118db6 0x34340fc4e53900e 0x32c5764e5583ee)) (q (w 0x395e00c8bd695db 0x21a407280e91c5e 0x10c421983a9169e 0x6451b4e598826) (w 0x396e2298121079a 0x13fc72ec0190249 0x104c21984311c86 0x375c6e187f49c87))) (q (q (w 0x4943f980191a66 0x390c3f5816f135a 0x120472d80eb0fc6 0x10cc1d48b4f1cb2) (w 0x370e57684130862 0xea443484811cb5 0x396620984310866 0x128c4d686351c69)) (q (w 0x3ac3f1832d05c2 0x370c3f28e5901c2 0x2d3c20984310922 0x156416a4aed95da) (w 0x2bb60658aec969f 0x22946e1ce150699 0xc6271ac2eb1c2b 0x22b443382e50492)))) (q (q (q (w 0x39862ac8e369cbf 0x1cd2731c37911a9 0x37cc1ca4e658db6 0x399e26784d10cca) (w 0xe5469287211cc1 0xe845eb472183ee 0x390e0658e429a4b 0x1a7434f847f1be9)) (q (w 0x38b26fac6db1bde 0x114c090811f0076 0xc62716c6e91bae 0x398612483950e92) (w 0x5363b1814d1c69 0xaac16e865f1049 0x39ae0cb81f49cd3 0xc241888e690ff1))) (q (q (w 0x5341e783791a82 0x113c1d480e11016 0xdfa0a6c8690826 0x1b7c3ad80b5166a) (w 0x19941e783950ece 0x53259ac041115a 0x104c21984310936 0x17ac1a1897c829b)) (q (w 0x34cc415497d8cae 0xbe46564e698ff2 0xdfc67f85271c76 0x1b7c3ad80ed016a) (w 0x10c41d483950ece 0x104c21983650082 0x39b635f8860995b 0x195c2ee84e91241)))))) (q (q (q (q (q (w 0x39be35a8825104e 0x19c434285990c02 0x39c6327882b0d6a 0xf3c1e384911052) (w 0x10c424d8cad06f2 0x113c5768869029a 0x34c0074e738826 0x212a73bc1dd1ceb)) (q (w 0x21346338e79860e 0xf3c7398811109e 0x21a45768cad078e 0x53424d8491089e) (w 0x1fe20a6c4130862 0x26840a64cad9476 0x39ce71e8828829b 0x15443d285c719e1))) (q (q (w 0xb7c5298e768f4b 0x33c6155892f0cbe 0x1cac1c9831517c9 0x1b6c6978a8904e2) (w 0x33c43ff80ed1c02 0x1b0442587a51092 0x193c44c8a69109e 0x1040708e73109a)) (q (w 0x14bc4348413089e 0x1e9657687d106ca 0xea4248814d1342 0x53620984330862) (w 0x34b41bf85550c51 0x1925f2c39308fe 0xde471a8e4d02e6 0x1c543748be5146e)))) (q (q (q (w 0x1d543a987170eae 0x2f5c1b480b50e9a 0x380622780410752 0xea470080ed17ad) (w 0x21a4405844f0082 0x2f947314e018826 0x1c6439387250396 0x2f7434f4be58e46)) (q (w 0x1d7c5f283111b32 0x202c175826d114a 0x7c0fd81f7047a 0xea470080030032) (w 0x21a4209844f0082 0xde424d8a3697bb 0x84c55e4be58752 0x18a413b866f1c9e))) (q (q (w 0x39343b5839300ca 0x2d42098be506fe 0x1045eb80ed0ea6 0x1c543a687570e2e) (w 0xea41b487550dd2 0x19be51d87fe8427 0x3c2109c2131015 0x1d9255ec7670dfe)) (q (w 0x38060fb85571ca2 0x38dc38f86dd01e1 0x10424d8abd06f2 0x18a43af876a8dbb) (w 0x2af61c9847f06fe 0x20ac41482791cdd 0x202c36e81bf1042 0x6400f81fb03ee))))) (q (q (q (q (w 0xea443482130006 0x84e5ee8413089e 0x7da36ec19f03e9 0x395c0df8bd7003e) (w 0x10cc4d0821297bb 0x2bb40a684130862 0x1c542ab8e548427 0x2d423f87550c52)) (q (w 0xea45eb8a3706d2 0x1b1442f45578082 0x38d60c7835d0d86 0x213442586c1119d) (w 0xfe271ace35108e 0x1c860fd872104f6 0x34b439b876f1c6a 0x7ec0fb82610ab2))) (q (q (w 0xea42488557003e 0x113c1bc88690082 0x155469645578826 0x28dc05a847f0c52) (w 0xde42ab80191cae 0x104c22780410752 0x1c54726447f90d2 0xda43a687550e2e)) (q (w 0x9c42d686008aaf 0xdfc65483cf1c6a 0x1c6438f87890ebe 0x7c0fd8e3704c2) (w 0x1041d484910aae 0x1ffc67888488aaf 0xd1467a8c630c9e 0x1d3429486290cc6)))) (q (q (q (w 0x6472b8369016a 0x1244070847f0aae 0x104c22780410752 0xf3c6a0447f90d2) (w 0xb341658abd1ada 0x395c5eb801f03ee 0xea402080ed17ba 0x21a4209844f08fe)) (q (w 0x218c31a8c6288ff 0xaac50f82df109e 0x1d4c1b445579ca6 0x34343b7c7130e2f) (w 0x1e260fc81f7003e 0x6467f8be51c71 0x3842ab81b50f12 0x1e261a283a90922))) (q (q (w 0x218a55ec6c306b9 0x2f760c78abd1bee 0x2f964268899109d 0x7c0fd826117ba) (w 0x1e240768e5717ae 0x1041d4849108fe 0x26844348413089e 0x10cc57687d10426)) (q (w 0x5360a684130862 0x2352109c6df1be9 0x1c9a23fc3790376 0x28ec40247899cd6) (w 0x3506174878499e3 0x5326fac0191c31 0x53620984310946 0x283e6fd8a0f1221))))))) (q (q (q (q (q (q (w 0xb726fbc1dd0ae1 0x275e31a866313ae 0xcae192832b0439 0x16645834e1985ba) (w 0x3632583c68b0166 0x5457c4d8d819e 0x2bc067800695f3 0x113c5768e358082)) (q (w 0x7ea71cc8690826 0x113a726c0150036 0x38d643484131c6a 0x1802727c1530299) (w 0x1a728c3c7079e 0x386a729c44f0082 0x398e1758311114a 0x202a735c1bf1a5d))) (q (q (w 0x2bc36d8e531cc6 0x104727842f003a 0x5344348413089e 0x9243934e6395da) (w 0x219c17e83051cdf 0x104c7294e77915a 0x63c1e04e5390d2 0x39ee5aa87cd0ffe)) (q (w 0x1c9a73ecaed0fa1 0x63c55e4e7f84ca 0x3a040c18ca09d03 0x4bc0c788489d07) (w 0x93402b81bf0aea 0xa840fd81f504a6 0x984144822d14da 0x18ec32282ad1d06)))) (q (q (q (w 0x39f415c82bd032a 0x112c214864f1cf6 0x3840a680c115da 0x104c227837710d2) (w 0x39dc3ef4e859cc6 0xbf41118e6e9d0f 0x2132737c8ad10ce 0x39bc4144e779cee)) (q (w 0x104c2278041128a 0xb344334e6f90d2 0x15c737882903f2 0x21a4070818f025e) (w 0x3a147438e531cee 0x7402089451cc6 0x21a4057842f089e 0x5340608aed0826))) (q (q (w 0x746974e539c9e 0x39be33583949cc7 0x39de34f869d079e 0x15d2580c33d1601) (w 0x27c3714e858bc2 0x272743c1fb013f 0x16f42a6409d862a 0x3a2e04480549d13)) (q (w 0x2f5c6548a7307f5 0x140c0ba83c70742 0x25b43b08777085e 0x113c02086df0946) (w 0x38d443480af0826 0x9c43cf8d5c8eef 0xf3c336872d0ec6 0x127c34f869d1cee))))) (q (q (q (q (w 0x2adc54482cd037e 0x6c72681f7085e 0x38d43bb8015003a 0x113c4348aed029a) (w 0x1a723bbce530826 0x324a6aec66d05ca 0x394e2c685dd0a56 0x20044238d3310ad)) (q (w 0x9c413387269cef 0x12ac24c87669d1b 0x9be1378e7e9d1f 0x9bc11e86e303ed) (w 0x1fe211ec9450e4e 0x7e273fc80b143e 0x2bc003409f813e 0x38e671c814c9d23))) (q (q (w 0x1db255acab503e9 0x4bc3e842e985d2 0x2f5c1d0809f02d6 0x36340df8057085e) (w 0x3846978e11010e 0x1bd40608413089e 0x21a407780ed128a 0x1e963d2880a8deb)) (q (w 0x1e8469785d90ae5 0xbb43144e938dbe 0x79c2998e95859e 0x33f44144e97854a) (w 0x2044741884c9d33 0x3a643d24e838fae 0x3840a680c11d06 0x10a42258aed10d2)))) (q (q (q (w 0x6dc17e87268f4b 0x3a660fd81f9032e 0x3a6402b89090fa1 0x251406080e11016) (w 0x3a6643480ef01da 0x3a4e6978b3b1d25 0x1bd40df820f0db9 0x2f5c1c783ad1a5e)) (q (w 0x1b6c3898413089e 0x1bd643480ef01da 0x67c31482110ed9 0x27c743876b0596) (w 0x36341e383d106f2 0x10bc0a8849b0296 0x1b7c209844f0dea 0x3bc07686db0e26))) (q (q (w 0xe3c5eb414b90d2 0x1b8c7278e11085e 0x52c07780ed04ee 0x21a4209844f029a) (w 0x54657687771c72 0x6fc3718ceb04dd 0x2f5c1c78d2f1c22 0x2f743e843d1928a)) (q (w 0x9840a88e831016 0x38422584290296 0x21a40a68aed0182 0x1b720a5ce390eee) (w 0xe3c70481bf060a 0x12bc2178bd707a2 0x1d84209844f0296 0x3b436d87130dbe)))))) (q (q (q (q (q (w 0x38e443480ef15da 0xc3c18587888297 0x7ea0a8ce1b059a 0x1f4448480571382) (w 0x30407081511016 0x3bc0a6814b128a 0x2bb471c886901da 0x1b760a9842e87a3)) (q (w 0x17ec3938e971225 0x3a4c2b98b3b04e2 0x1e922fdc9451a5e 0xd842fd83c50502) (w 0x104c22787770296 0x38e443480ed01de 0x53436e83d104c2 0x54474c42818826))) (q (q (w 0x21a407680ef128a 0xf46310868082a3 0x8fc29b86f5859e 0x2294587823d036e) (w 0x5441118e8d04de 0xa04257842f05fa 0x2bb44a286db0296 0x104c0a680ef01da)) (q (w 0x5340678e3910d2 0x10400e8e908297 0x14140ba86e282a3 0x2f5c1c783a11c22) (w 0x113c00e804102a2 0x104c43480af085e 0x393c0a6814b15da 0x1b8c2fd8d7082a3)))) (q (q (q (w 0x140c0ba83c71952 0x1b7c3b08e350a0e 0x2bb4727842f06ca 0x2bc0a8814b0eee) (w 0x104c2278041029a 0xce4533414b90d2 0x1a1440285bd0cb6 0x53632586711772)) (q (w 0x54635a86b31095 0x7da140c03b1c8d 0xa04229803f006e 0x214c0a688608503) (w 0x1b04408450590be 0xcbc56f45fb8d7e 0x29942ae47778cb6 0x1e96361884e8f13))) (q (q (w 0x2f7635b86b51021 0x1e965ee87a51035 0xb4a5eecb210fed 0x35a2675c44d1cd6) (w 0x35a632b852b0bba 0x384632d832f0d55 0x389a71cc1bf0ac1 0x1cdc3a683690006)) (q (w 0x10cc1d484810ec6 0x38da713c4130862 0x1c0400f801908ca 0x156c05a80f1000e) (w 0x389c1e683d308a6 0x119620984330c4a 0xa0438b87131b39 0xea423280050002))))) (q (q (q (q (w 0x119620984310866 0x1c064268b6b0ffd 0x11960a58aed08c9 0x202238bc3a91a09) (w 0x141467c8bb91412 0x39b4427414d829a 0x39dc633814d02a2 0xf4c2298cff01c2)) (q (w 0x130c38b83cd0792 0x5cc6e1414d8922 0x37bc125450584ee 0x114c13688a50ab2) (w 0x3c471b81fb03ee 0x1c7c001801f0032 0x1d8c39c86fd146e 0x1204576814d09a2))) (q (q (w 0x10c421983a90296 0x1dbc72a414d8826 0xf342298037007e 0x451b87178002) (w 0x1ffc63988048edf 0xea451b4d9d9002 0x104c21984810862 0x318c0c187d69c4f)) (q (w 0x18a46ce86630da2 0x9843908e011016 0x6407881fb08a6 0x1bf47138003003e) (w 0xea43b787390ee2 0x10cc24084310922 0x12c5ed40038826 0x3fc0b38e0d05c2)))) (q (q (q (w 0x201c40c871d065a 0x53426180030fbe 0x120421883a90ede 0x2bb40a584650866) (w 0x6d42ab40038826 0x3847258e490ac2 0xf4c268845319fe 0x1dbc0a68003079a)) (q (w 0x10cc24084910752 0x52c57684130862 0x53613c88ca8007 0x285a001c9930005) (w 0x194c497446581f2 0x1bf642a88070aaf 0x30437e8b550ff1 0x19be33787d68dfb))) (q (q (w 0x1512390c01d146d 0x31c6c64bdb8c7a 0xe37e80029b3b 0x206a37ec4a3085d) (w 0x2a4a51dc7cf1476 0x16342a24a9382a2 0x218429585af1c03 0x193c549885710ba)) (q (w 0x383413c8e0e9c1b 0x34141e683d31c72 0x2ac60768ab09c4f 0x9b413c8e0b1149) (w 0x1b7c00f801903f6 0x1dbc3b183950f3e 0xc446cc8ab109a2 0x102a705c35f1c4e)))))))))) (q (q (q (q (q (w 0x147c34589db0b76 0x1f8442b881b030a 0x2264408440b93fa 0x38342fb840b109e) (w 0xf141e683d31c72 0x102e26187a51a0a 0x36161538d851561 0x7dc1bf82cb08a5)) (q (w 0x18a436f801f0032 0x1344209876b1b0a 0x7c00c81f69c1b 0x205a713cd090dbe) (w 0x17ec3ee884b1d02 0x9841388e3791b6 0x34c400f801903f6 0x3614331866d0dbe))) (q (q (w 0x6dc0df876b1c1a 0x1ce41ca87591c4e 0x1344209876f0ec6 0x12442408e0b0816) (w 0x10c421983a906be 0xb0a205c8290826 0x1f84427881b031e 0x8bc1ab4e0b8f4a)) (q (w 0xec72a422f831e 0x114a723c1bd1c1b 0x1b4c07781bd1c1a 0x9e43034e0d8e1a) (w 0x392e0df837e9c93 0x1d347238e270eae 0xe4471283690e2a 0x1ab2712c01d0eaf)))) (q (q (q (w 0x157c2e2862516c6 0x2f5a727c1bf1c72 0x389422980af01de 0x740a584130722) (w 0x342472584529c4b 0x38343ae800501da 0x389426a877b0efa 0x389600e814b0826)) (q (w 0x1c5c22980af17ad 0x3894735c38f079a 0xc2058413003a 0x3412712caed0296) (w 0x39b623d83cd095a 0x13543bd80cf1c19 0x39b422980af08f6 0x39b62058413085e))) (q (q (w 0xf4c6338a931055 0x10bc2488e6d0792 0x52c00184131c4a 0x2ac47014a9395da) (w 0x9b47184e038622 0x251436d8e1b04c6 0x1e6470180ef1c3e 0x2ac4209801d1c1a)) (q (w 0x104c36e8d990622 0x1d5c26a4e1f8816 0x38c6706877b1c4b 0x1d5426a839106d1) (w 0x3bc70686df0ef6 0x20a2736c453015e 0x52c0018e1f1526 0x17a41ce4a9395da))))) (w 0x31c2098e309c3f 0x387c6704e31803a 0xe1f8cae 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,415985333737669000999305920553),(3,1992356458997280194564),(16,62871669684270893737582734),(30,1026874047126118425),(38,126457663250575),(64,66800826099900788803485832),(66,77380661434359820882550991),(74,549707644132965457773498335366),(78,69825297080375),(79,1159747648657206751264525863732923117592428548),(89,1153060607593054356),(91,414377896640176147),(95,118207836004499),(104,5598172856963712467614738533154820),(122,1148557009375207615),(124,100615582834820),(158,77380144848943668064821359),(163,1085494518219399313),(165,6198574434810541547561),(166,42041906573247772561218232999414669344),(168,1157565308946219104),(170,16442687572),(206,21103522817663573781386730943262277636),(226,468430991934283783),(259,4706088535477877643381044008779910),(265,21103401209868102256751613842127110148),(266,175375997321260),(279,9445881507352281292948),(281,125355601207437),(286,17281140446292341691412265411371122692),(293,69826370846779),(301,67102983767830900373586054),(303,131957436235919),(311,1783457341564592145),(313,2271852729299684337512623165022254),(318,626473226744648405331644784657),(320,3837314625581896466439),(324,132504104681649),(331,1148557009576927452),(340,1842004137056034834),(348,1343636),(353,1153060605781082260),(364,104465886920854),(368,135252682399894),(372,1837537925522219098),(373,69825297129531),(377,9076897086833086128283),(387,140204713058524),(398,1432213955031851062),(400,4501460462632102674469),(401,118210252169366),(403,12953575596),(404,140200686117036),(405,106115691372716),(408,74357461126318346468384831),(409,69825297276990),(412,140200551833772),(415,1099004215106371717),(429,1153045212618424492),(433,382851053470777349),(448,6612337908430164117279736797970438),(458,224306412503116),(465,4612235519711716900941),(480,1139534413736181908),(481,130303671771268),(488,68726725247027),(491,572024229395554336),(495,9076770979996205965462),(504,200664764760108),(513,4989943235028163332652132758528036),(517,168797335985209355352089722337922446983188),(518,131956429430928),(519,1071984270166769830),(526,968378385771675814),(533,68725181653069),(544,9335065929974743072916),(546,9002984002601856114836),(548,77380587570808037050065044),(559,999917878962077846),(562,1148518521837396100),(575,2089311044680134223620899460161575),(576,52232909922324),(579,4685896383670841393178),(630,1108005919353659542),(631,17114587340),(642,1819524072808456209),(644,1004356049392238624),(649,9335178535359395651745),(660,213861857525859),(676,1062977070777794724),(679,1071984270166614182),(683,15369429140),(691,5071206587893929989214439466221718),(695,125905424031891),(697,495452590638030889),(700,572019281996062790),(714,128108541542441),(725,901257829432703996034072281156),(746,33853944789827131569438764),(755,77380144848956864486310063),(765,1157564208629153856),(776,77380144857964065217847501),(819,68726725271643),(823,1148541056724680728),(829,74357940935341591244529842),(837,140754468831452),(839,9408812373322977894598),(854,1153061708313116862),(855,113260906021007),(871,213856219611140),(872,106115154444448),(873,216055242866692),(874,972895727079120967),(875,9335097462319832473764),(876,213858904293420),(877,222652312633348),(878,46734747664405),(879,224851335888900),(880,117108324352147),(881,885524789128048197636),(883,30528587061574419704127508),(884,3350793),(885,117107988676740),(886,125358017388709),(887,3350797),(888,15053047628335000698926),(890,4612172457768839995430),(891,3318031),(892,3350805),(893,307042983687456031321362907180),(894,53332018872388),(895,3252503),(896,1008896484806754358),(897,1143998427991883860),(898,3350807),(899,3318043),(900,3350811),(902,3219749),(903,3252517),(904,3285285),(906,3350821),(907,17281992421399176141212611169157980167),(909,3252519),(910,1134995625105686592),(912,3689754181594427990037),(913,216057927548972),(914,1787960941527588882),(915,217707194990636),(916,1801471740409700370),(917,222105241501740),(918,224854020571180),(920,1157494381789184064),(921,31434395847454167855718408),(922,1819486138919182354),(923,213861052039244),(924,216060075294796),(925,220458121805900),(926,9445872513900345139405),(927,37781330200920812314214404),(932,3350847),(933,140754468348077),(935,3219781),(936,3252549),(937,3318085),(939,1159774879056789143392310380096823257777643524),(941,3252551),(942,3285319),(943,3318087),(945,222657145061452),(946,224307217989731),(947,217709342736460),(948,216060880781411),(949,222108194734179),(950,15053110685878018850874),(951,17281992421400083020058273677016637447),(953,9076798002144061317270),(954,3318097),(955,1148557008100139191),(956,14499708363666732302394),(959,3318111),(960,1040435979809554582),(962,14905536733288342437946),(963,563003286044188704),(964,2231322579063310783879495375011844),(965,9445872508950864920789),(967,8855504625604421525673),(968,56631627014151),(969,1643868844672458756),(971,15301681193),(973,3006791),(974,8560329705973257527462),(977,8560329705973257527465),(978,1157564200911634496),(979,1148518522240204950),(980,22542136057861),(981,508942496181780497),(982,117109935120517),(983,1144046262049292393),(1012,9371909852130196578344),(1014,1080989266169634856),(1074,1080990366620786742),(1075,69827377741886),(1076,51682885672982),(1077,67626139820100),(1078,563009333223923780),(1079,3837386676579804168214),(1080,69825297104947),(1081,391843406298685460),(1082,572024230469492798),(1083,1080989267109158966),(1084,1153061708313116883),(1085,16107995241),(1086,572017629976780822),(1087,51682885394454),(1088,9445881522748665798861),(1089,50583374045204),(1090,9408839395470833500310),(1091,140202162692249),(1092,10268893316),(1093,7969682573058013659200),(1094,495453140528439366),(1095,1148557009576755393),(1096,1013430876733325465),(1097,192970331111500),(1098,9408708756992618053774),(1099,1153061709319930076),(1100,140204712886465),(1101,1148557009576796380),(1102,140200551858348),(1103,119307280056404),(1104,508967237945262128),(1105,119307280056406),(1106,1819489987478298665),(1107,140200014921878),(1108,968378385771675798),(1109,58035006949893827085934615),(1110,69827377872990),(1111,1108009217821393049),(1112,572017632124526614),(1113,53332018757652),(1114,1153061709319930092),(1115,572024229194113079),(1116,1139515171880190106),(1117,1026943867390058592),(1118,102266259710117),(1119,16577888404),(1120,3172948079714691497988),(1121,106115355779241),(1122,1153054008711389344),(1123,105007722922016),(1124,1139548161054572653),(1125,5132068673492159736476835082797088),(1126,10268876884),(1127,1153060609002873052),(1128,1080948033208582228),(1129,137997232881726),(1130,3320765255823988736044),(1131,16376307859),(1132,1153054008711561385),(1133,140754468946140),(1134,1153061705292841120),(1135,1153061705292841113),(1136,633901773896676258801437016076),(1137,120960709206169),(1138,1148522370866495638),(1139,855784545856962695),(1140,106115154387079),(1141,108307734503444),(1142,9408978994412280684709),(1143,9445872510600199151790),(1144,105015844151461),(1145,1153060609002799309),(1146,571992890495336480),(1147,855784546259771542),(1148,9297843613625530097688),(1149,14429986999),(1150,8892375584755768656008),(1151,468430992873914404),(1152,130307430326437),(1153,1013428677844189334),(1154,69825498669118),(1155,1139534415481462938),(1156,869278850789572744),(1157,77380587521269540660576461),(1158,7084297404314439647286),(1159,9445881507353825247385),(1160,572019281996005438),(1161,59380540940324),(1162,1044941228033253512),(1163,77380587593332631719485609),(1164,4685909891719199383574),(1165,968374537145335958),(1166,571992890495352870),(1167,33854018585810625662386222),(1168,9445881522749001547998),(1169,2089311044680208033113542966165508),(1170,2140029502323630850052),(1171,623995533130310267332200071364),(1172,4169432591651031081001),(1173,572010484829143110),(1174,468429892288651341),(1175,16376062100),(1176,604186074354943536038968729682),(1177,9408695262137929769110),(1178,69827377856604),(1179,76473634987712128990462130),(1180,633898146676441616215547707565),(1181,9445818464106941382829),(1182,140204578291884),(1183,4685909891719534927897),(1184,1004420926618452022),(1185,508960090515308561),(1186,218254266122244),(1187,140750441799847),(1188,77380329122715877623849120),(1189,1153027619224346784),(1190,131956697178221),(1191,184665178586136593),(1192,201764276387884),(1193,83015275585556),(1194,563017029335531597),(1195,9076653868811292082326),(1196,2056340),(1197,16376062116),(1198,1040433780048076967),(1199,58336574326533675205632049),(1200,125350030385157),(1201,4058752127206357917734),(1202,563009333223923732),(1203,554002134774620228),(1204,79172421296209),(1205,53332018872340),(1206,53332622876704),(1207,68725987065881),(1208,609126650398519927660924878935),(1209,9408965512754617868478),(1210,122602056810528),(1211,108308070047826),(1212,247720521641435143),(1213,81915763957782),(1214,1153061709319823535),(1215,571992890025566240),(1216,9003002018100078477460),(1217,391851654179504150),(1218,8560320698775009263749),(1219,563017031214735452),(1220,1148555359906676919),(1221,9076770979996205498463),(1222,75566940623001156706558099),(1223,1148553160883421371),(1224,8523260544995784310824),(1225,53332153114644),(1226,81919790981202),(1227,8191327264458348617881),(1228,4649007398023202455628),(1229,118211795779737),(1230,1067415241476603952),(1231,9002984003701568995476),(1232,68725315903508),(1233,9445818464106941358256),(1234,4058752127208035762198),(1235,1153061705292710033),(1236,131956831232101),(1237,572024230469492830),(1238,68725181661204),(1239,74357239914028594649227462),(1240,972895730301067411),(1241,9445881522748464226476),(1242,9408965501208202059959),(1243,79167588868105),(1244,495453140528439334),(1245,2761029),(1246,134155720941736),(1247,1107994922022486151),(1248,1212453),(1249,1144046262788087982),(1250,38387490413869084560539692),(1251,3837386685925653004295),(1252,8781695141208258961583),(1253,972869339471618183),(1254,4685981958661636407358),(1255,140753663172768),(1256,9445746394417134698656),(1257,77380144799408473029337248),(1258,4612194982366663966756),(1259,9261089781600605954142),(1260,972865490711134341),(1261,17181450385),(1262,824251651749724292),(1263,1153054008711504032),(1264,127005875388591),(1265,5132068673496292207999954059411588),(1266,1139534413736370321),(1267,1148524020133937318),(1268,9076811516241478590614),(1269,1122437),(1270,15435898921),(1271,1153060609606951141),(1272,9076843046387410083975),(1273,118761551298713),(1274,572025879736934494),(1275,666592125458882628),(1276,1859748),(1277,15235055764),(1278,140204712927452),(1279,131956697014313),(1280,1040432131183132807),(1281,125906027970693),(1282,1108016912255041711),(1283,135252212572310),(1284,1139548706716352662),(1285,127006345191574),(1286,9408852906269715611798),(1287,55313890842610679671480414),(1288,77380144799411771899838671),(1289,4685981960860727042096),(1290,1080943079768596521),(1291,140200014872726),(1292,56631627399206),(1293,1139544861982818427),(1294,5132053810958649943599370195419216),(1295,140200686051478),(1296,9408947495607329104049),(1297,131951059410985),(1298,9076653868811560345735),(1299,1139534415213011092),(1300,9076870068535266418886),(1301,106115154362518),(1302,8855301925678172479529),(1303,138550679445558),(1304,77380661402831873436532908),(1305,138553900974145),(1306,2064449),(1307,3689754181594427990020),(1308,16106987561),(1309,864791742225317912),(1310,9445881516150925017260),(1311,1153054008711422112),(1312,9261364533069014925476),(1313,9445881518899099713708),(1314,1153061709319733461),(1315,140204712927445),(1316,4169432557562009690129),(1317,140754602696864),(1318,9003002017000365129797),(1319,74357830281905344559374511),(1320,7047444454062500708488),(1321,16376021125),(1322,9445872501802294116512),(1323,1747442840008957956),(1324,4612172464368527310884),(1325,3136320334185749331972),(1326,508960090381459488),(1327,1080994217999442085),(1328,1004420927289540672),(1329,1153060609405616356),(1330,31131979875570177766735876),(1331,9445881522749001416894),(1332,1153060608130384040),(1333,9003002018649834406021),(1334,106115355779217),(1335,1787959290313760772),(1336,106114684551231),(1337,4685981958111746252841),(1338,14905424107008606674981),(1339,140204713058477),(1340,1837530776884428881),(1341,3837386691973973729321),(1342,563012082607079492),(1343,563003285440167968),(1344,9261373529272213880982),(1345,69827176046639),(1346,108312969494662),(1347,37783101295547713162223652),(1348,69825296998447),(1349,125358822826131),(1350,3173083187703512612868),(1351,4648863265240792809516),(1352,1148550411030372535),(1353,3407751853978984496719812339703849),(1354,609134207365628273693404889238),(1355,999917878962077719),(1356,3837386693623241170985),(1357,968371786755506323),(1358,50583239802905),(1359,1026926828717899792),(1360,9408947493957323702462),(1361,53332018855953),(1362,222652782518278),(1363,37480722248671019093557292),(1364,4648867771589467684908),(1365,15089621313624238792708),(1366,5132053810958649943596070989332559),(1367,4501496501875354673202),(1368,47832917008403),(1369,34088551653395),(1370,980479945325401194999694303268),(1371,53332421550148),(1372,69825498669088),(1373,572010485097603104),(1374,1139534413736312992),(1375,1153061709319692478),(1376,633902378470248625024578281678),(1377,106115690905654),(1378,633901773896676373164203942060),(1379,391851654649405465),(1380,1153060609204125883),(1381,7674777876553801015436),(1382,508960089911697440),(1383,1148557009375445175),(1384,140204712845505),(1385,1026918033095172228),(1386,108313439215748),(1387,9445881516150925017278),(1388,9076798001594171441302),(1389,69822679752751),(1390,247725470047715335),(1391,9408979023552426025150),(1392,121501739794452),(1393,1067415241476603984),(1394,567488741649006636),(1395,123617351082568498106777646),(1396,14429986870),(1397,3837377684775725842509),(1398,756661917842055193),(1399,436899746557763616),(1400,549493036112371767),(1401,972895730905170070),(1402,9408965508355497582782),(1403,1148557009576886465),(1404,468396903785209861),(1405,50583642480708),(1406,4132476041012858945552),(1407,9933127734),(1408,12819292332),(1409,1139544861982818491),(1410,1153061705292898480),(1411,77380587498710853076426820),(1412,1148550411231699120),(1413,122405252013124181435760646),(1414,167679415926828),(1415,33852284393686771224117264),(1416,631425591586592153365460287678),(1417,69822948237350),(1418,141304224292976),(1419,9408947495606255362220),(1420,463926292258414633),(1421,3099395315889445421062),(1422,9408979023553701462238),(1423,14967038078),(1424,1153061709319749815),(1425,73752887684684622807072900),(1426,563007134804648013),(1427,1153060609002873019),(1428,38388006931716396070641746),(1429,38387232159441056772317225),(1430,9408979020803647135934),(1431,118209782145156),(1432,30239858483222),(1433,468430992672219143),(1434,21104029984378296954341960026960355332),(1435,53332488609824),(1436,563007134804615245),(1437,468430992873758767),(1438,37783064221886989923090448),(1439,1148557009375445207),(1440,140203907358865),(1441,1148557009711145153),(1442,9445872513900143394990),(1443,9408974517205159870566),(1444,382828510462550021),(1445,486445941273698340),(1446,30528771529027799841030148),(1447,4095641094161963606038),(1448,3837386691975785865248),(1449,68725987065921),(1450,16980041876),(1451,77379185420048368298098742),(1452,77380661402831873436410028),(1453,1459212464192790532),(1454,1824027674583752780),(1455,1783495277937418316),(1456,1135029716073300092),(1457,105007051849766),(1458,11732696752056584101934),(1459,77380661380308928101482672),(1460,486445941273698372),(1461,16980041892),(1462,1343509),(1463,122610177990860),(1464,14967038156),(1465,17114521783),(1466,9482446177196128600118),(1467,121502545199136),(1468,468429892825489444),(1469,27203708975691972105781252),(1470,563003284902903825),(1471,436895898266763281),(1472,9076798001593969074199),(1473,9297978721614351212598),(1474,17181450256),(1475,68726725247067),(1476,633902378359595187678180262094),(1477,67103352950434537419497510),(1478,8523395679932774531204),(1479,9445881521099734130863),(1480,68725181661209),(1481,2398355982998862823446),(1482,31435871794158843363450912),(1483,132503634845865),(1484,130307430326404),(1485,1468220762757849127),(1486,33853944789819434383802372),(1487,277331515718272872864790708293),(1488,68726255427661),(1489,463901001544548359),(1490,2089231806845254059076751080964100),(1491,468430992672694351),(1492,1315111017260556292),(1493,454914145603756037),(1494,131407076188294),(1495,1013431426489106636),(1496,123709890928846),(1497,53332622876737),(1498,122604070322238),(1499,9445881522748866797733),(1500,9445872513900143747292),(1501,1148550411634352305),(1502,8892375604549394137252),(1503,74357129233564152391721113),(1504,139100503253161),(1505,9408979023553499766974),(1506,972865490711093381),(1507,508960090381033489),(1508,118757524643975),(1509,8855513613009849483408),(1510,1153061705292808352),(1511,140203907358880),(1512,122606351818844),(1513,972865490711117959),(1514,9003056068991047205012),(1515,3689691126247949647876),(1516,81919790997589),(1517,9261364533069216522436),(1518,77380661434346623453364278),(1519,121506840191070),(1520,9335178535359664062637),(1521,572019282331623472),(1522,8265132243051229446240),(1523,14295646361),(1524,9003096603039176081581),(1525,9003074085041173471396),(1526,12282159236),(1527,9076770979996407218326),(1528,14295408774),(1529,74357424264358147099312296),(1530,797199263834407016),(1531,572019281391935567),(1532,106115624288401),(1533,1035925232349929606),(1534,1153060608667295957),(1535,563003285842878496),(1536,69827377872958),(1537,391858252256043033),(1538,68725181661252),(1539,75566940623003906559590578),(1540,9076870068535266394247),(1541,990909030103941254),(1542,53332018757657),(1543,53332622934081),(1544,572010484829167681),(1545,9445881516150320775343),(1546,77380661294717441678770326),(1547,76473450434700800018350225),(1548,15369314452),(1549,9445881521099398504670),(1550,53881573171255),(1551,8302034753247350358097),(1552,9445881514501254799550),(1553,9445881516150522241214),(1554,8523368657784919343254),(1555,1148550409084018841),(1556,972883632652992660),(1557,77380587606841782139789460),(1558,1153061708313141438),(1559,1153061708312993982),(1560,1153061708514320574),(1561,1148557008569901229),(1562,9335065929974743187604),(1563,1148557009711145135),(1564,761192459732680849),(1565,9408879927867479834831),(1566,572025878461554743),(1567,9076798002144061571207),(1568,1080994217999245484),(1569,999917878962151559),(1570,9076838537839242788999),(1571,76473561187228334476247204),(1572,1139543212782297220),(1573,391843406298685448),(1574,4686035998007800373303),(1575,91813382119446),(1576,74357129229057803783684231),(1577,139105066508434),(1578,106114684649625),(1579,35738289045521),(1580,1130525566757953671),(1581,572025879736934462),(1582,125906028142740),(1583,184665178586120209),(1584,9003056070092773687460),(1585,1139548159779504321),(1586,9076798003793396162695),(1587,4169459613797343305769),(1588,609136020754362200886062203014),(1589,563003285440184388),(1590,83016819294246),(1591,9076798003793396162710),(1592,626473226745130295440045637680),(1593,1139543212245655772),(1594,7932955736241568268438),(1595,1139534415213011140),(1596,1040432131183288470),(1597,117109935079572),(1598,117109935079577),(1599,972885831676248197),(1600,76473782561670207231377476),(1601,125906363646100),(1602,1837521980522930254),(1603,125906363687060),(1604,423386197419933718),(1605,10268876934),(1606,15369461929),(1607,1085494515534733448),(1608,1040435979809603750),(1609,9408911461862038323398),(1610,9408924972660920205478),(1611,38386715538020300621275180),(1612,1040457421293019305),(1613,17114603713),(1614,119859586490514),(1615,67103426629303556386209934),(1616,67707742059733873673289876),(1617,8302034750497363517593),(1618,73752924623204367514050724),(1619,391858251249369095),(1620,1468229559052197894),(1621,689133216091668501),(1622,17114013750),(1623,9408852905718818726041),(1624,77075773310486788989911072),(1625,35735805804564),(1626,68725315903513),(1627,631424986976139899957829845014),(1628,134154579902612),(1629,5192923331761572848961158962192556),(1630,140750441922713),(1631,1148557009375518910),(1632,1044931882184417446),(1633,1153061705090981983),(1634,130306356584580),(1635,631423777755100336306609701014),(1636,572025879535558743),(1637,68725986951193),(1638,6235720156976914792583),(1639,9445746396616225054880),(1640,4685909891720273322016),(1641,121510263562405),(1642,77380587593332632860598448),(1643,60480052568102),(1644,990910679573217413),(1645,15436415081),(1646,83572547723273),(1647,968379483134885942),(1648,9408979023553500029150),(1649,75566940623003356736667826),(1650,140754468577477),(1651,47833453633555),(1652,633893310382813301946463813784),(1653,15786347212721500277244125434420969476),(1654,3837386668333064380454),(1655,761192459464155268),(1656,1148549856643383350),(1657,391843405828882440),(1658,9297834621270286139446),(1659,77078356151936474907336882),(1660,1153060609002799277),(1661,1139534415615705294),(1662,139103322218702),(1663,1134976383651856408),(1664,8560113501852780404871),(1665,21103604053777829379572631598937923639),(1666,4649011904371877331020),(1667,2535548814157015163209898149330948),(1668,47832447107091),(1669,2535529007116386538568810882023430),(1670,1315106070062211076),(1671,1747451633954234372),(1672,972895727750684819),(1673,423386197419933721),(1674,53332488618001),(1675,11342610565),(1676,77078245480481981489201327),(1677,117110941753497),(1678,14295531673),(1679,131947905556497),(1680,9408852905719624155286),(1681,508963937866604583),(1682,3689713644246086500356),(1683,84023517582450822507331602),(1684,999917878961578119),(1685,2292169807269803029477903456124964),(1686,69826371084375),(1687,3763487110841554223108),(1688,38386900045993434027507756),(1689,140204712927415),(1690,53332622811168),(1691,1071983720276615337),(1692,837770147548962983),(1693,9335183005420361162902),(1694,1475820599486753849348),(1695,17531416839961858464342022),(1696,1819523527012737114),(1697,12013584516),(1698,77380144655278987073093656),(1699,4058752127205888016406),(1700,4058752127205888040982),(1701,999917878961954963),(1702,1044931881915957381),(1703,71939646596761015184359593),(1704,67103352950438941372235908),(1705,9445800424966601416864),(1706,4686022496006420889679),(1707,74357498236005668642668679),(1708,8560329705974398263431),(1709,1783478785128718412),(1710,8523595835),(1711,125906028011653),(1712,990909030104334469),(1713,563003285440184340),(1714,572025878663061566),(1715,117661570228361),(1716,1148550411634647206),(1717,81922005573714),(1718,3763541157889266212870),(1719,2023557),(1720,3837386668332997222408),(1721,222855504085979446974875844612),(1722,309519165997544756920166334510),(1723,3837138962656239230993),(1724,4685972946511357853718),(1725,9445881521099197178046),(1726,1071984270166507591),(1727,13745371881480),(1728,4827785482278566801817606686490711),(1729,3210048751038498021398),(1730,38387010762492722228420627),(1731,423386199232012307),(1732,14295687321),(1733,28715308994614063085436932),(1734,3431477246560666009606),(1735,53330676531248),(1736,572008833883758630),(1737,105009870544944),(1738,9335065929974877429893),(1739,135252682399910),(1740,38387232159450402621153321),(1741,31133566525269388095316006),(1742,418881499824300038),(1743,968361891083747464),(1744,33551012259561783922475052),(1745,1044928033423827077),(1746,3763500621640436334596),(1747,436884902143983641),(1748,68726725238869),(1749,999917878962077849),(1750,35738289045529),(1751,2023588),(1752,1004372540053184550),(1753,463904850170945558),(1754,279808000370424894123485380652),(1755,34156176249234388490338350),(1756,247715573369307155),(1757,88255422209552704338198532),(1758,572024229798355023),(1759,3837377684775725506565),(1760,463926292795170823),(1761,1819524072808513568),(1762,69826370871355),(1763,4169432590550647283760),(1764,32947065962167475334619174),(1765,4685981953163004616783),(1766,1107989974220161063),(1767,143617668984422448746939432964),(1768,423386199433338905),(1769,3468402264857574121497),(1770,15053106176229332729888),(1771,1842020078028251140),(1772,1153061708313116735),(1773,13429788191944442781740),(1774,3320765255823988760622),(1775,508967238012370989),(1776,15089828503397293301780),(1777,14905478154053231190060),(1778,391843405828792327),(1779,53331683287072),(1780,62128917159968),(1781,30829748429675369062522886),(1782,1013431976379195575),(1783,1819524072808636460),(1784,67103426606785558249357454),(1785,563017029469773901),(1786,468412297619251205),(1787,74357498236005667501957255),(1788,554003234286264358),(1789,4685981958661636603942),(1790,14647106637931078631428),(1791,468430992672546863),(1792,73753367390112428683182276),(1793,21103604038919223993110154757191942148),(1794,391835709247488007),(1795,51131653275696),(1796,98531291680769657035685929),(1797,76776124264632270153318424),(1798,7971244495989633428868412368633860),(1799,508963938873499696),(1800,9445881521098123124919),(1801,508942496181723153),(1802,14905541204448014311456),(1803,21103786602892809174683443593027772464),(1804,9076667379610442629270),(1805,35738289045525),(1806,427889798859579414),(1807,77078356093389130801299660),(1808,15089828495700107870212),(1809,9408979023552627589310),(1810,261912603894866663025604948544655028742617831487905796),(1811,1012666387416795292665098059782),(1812,572025878461669447),(1813,572025877991931983),(1814,1012661249297576467108089462788),(1815,35735805788168),(1816,11510485168860083504626521897111620274719786606613),(1817,31435797989182994966487072),(1818,3468379745757845192725),(1819,626473225859488420968090042392),(1820,4058752127206894788649),(1821,9334917261701163778102),(1822,9335079445721897246888),(1823,1139527266239447186),(1824,76473561164703732423573598),(1825,436901396496424985),(1826,184661330094096391),(1827,722988418703640661454405820420),(1828,4169450606598088564777),(1829,98530332310453589293457414),(1830,468400752277233669),(1831,633902377325937933076073472041),(1832,508966138500735047),(1833,1148550411634647238),(1834,88255422205017766615908356),(1835,3689691126247949672454),(1836,3689740674640413638676),(1837,16617276999079299553541270503644381204),(1838,310765968152494085),(1839,11732701256757736374326),(1840,274849892430330134443007098934),(1841,30830486412042050748956678),(1842,2140065534968940511236),(1843,15053115190025522962517),(1844,139103321440310),(1845,17281992421399176141212607318988070916),(1846,94293894503301804069900459953498120684734695067525124),(1847,1837538475210555468),(1848,626465670072890648455405158480),(1849,8412728728486946340988),(1850,84122639843460),(1852,9408979011457663238240),(1853,9334921777395418972184),(1854,756688307261988949),(1855,140197799395382),(1858,74357830277398994273820838),(1859,1159747648657206746312765706591402017995931652),(1860,76473561133181838197891236),(1861,7305658333200229924999),(1862,1783487578738401321),(1863,1783494178157273166),(1864,1992356458997481521156),(1866,3615931166055800913958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x742098e311cd9 0x38c600e84131cd6 0x2c3a700c52b1c01 0x1c3c598826f0442) (w 0xa047238e09054a 0x38343ac8e63194e 0xdfa587c01d0826 0x36143b58e6b8ebe)) (q (w 0x13442098b0f000a 0x1c3c7464d85889a 0x329c7238e09054a 0x38347318e6d8eb2) (w 0x31c73bc01d0826 0x102c7188d8509a2 0x382c44c880a9b0b 0x38c421784910182))) (q (q (w 0x2bb40a5840b1526 0x104c0f2867f0006 0x3bc0578d8c9c63 0x1344576840b08a6) (w 0xc217814b1c62 0x363620981e50cfe 0x1cac3b4866d15e1 0x2cc413887590ebe)) (q (w 0x3a060008e4d06fe 0x3a047068e6d1a5d 0x18a4163887c9cdb 0x1da43cf86630bae) (w 0x2cc43ac875f1c6e 0x39341bf81f704c2 0x7de00080150036 0x1c3c59882210e4d)))) (q (q (q (w 0xa047238e09054a 0x38346978759194e 0x38c42688e6d03ee 0x1134209842f0922) (w 0xc2058a931b1a 0x794576814b0cfe 0xc576840b018e 0x7de0f2814b0cfe)) (q (w 0x1b8c0f58b1304dd 0x88c11e41eb928a 0x395416586290cda 0x1b3c3858d0d03d6) (w 0x21c0a48e868443 0x1a5416781b703d2 0x65416040878c52 0xa8c165879f83ea))) (q (q (w 0x89c0ce4b138c9e 0x18a4043866d03f6 0xe841d682211626 0x2bc36f80c1072a) (w 0x1b7c3798765003a 0x114c05780ef1c1a 0x104c0fb801d1b0a 0x2a4c57680030816)) (q (w 0x38c426884cf0cfe 0x38e2043c1e50296 0xa8c67582cf0d2e 0x7ac0fa81950582) (w 0x38c426880c10c9e 0x271c367870b1caa 0x7404381bf1a12 0xc576814b0816))))) (q (q (q (q (w 0x10ba0cec1e50cfe 0x6fc4e3819d1b3a 0x102c71884d1010e 0xc576814b0826) (w 0x3a52043c1e50cfe 0x2c4c314419d854a 0x1b8c0ce876d04de 0x251436f867f1caa)) (q (w 0x18a20f5c6cf0e16 0x19fc0f582cb05d2 0x398c3b284530dbe 0x131426584c90dbe) (w 0x74060814b010e 0x794576867f0006 0x39dc58741eb8826 0x104c0f580ef08a6))) (q (q (w 0x21c264867f0006 0x18a20f5c1e50296 0x1da43a481f796ca 0x6dc1bf87590ec2) (w 0x2c46848ab108a6 0x104c0f5800501da 0x132c264867f0006 0x7ae0f2814b010e)) (q (w 0x17643128249059d 0x8860df8e390abe 0xe541d08d150dc5 0x52c04384c50992) (w 0x1c2c72a8e27085a 0x2bb468489c70d9e 0x19fc001801d037e 0x104c37e81eb03ca)))) (q (q (q (w 0x21c209896b010e 0x5dc577839483d7 0x3822137c01d0dbe 0xb541d0850d0692) (w 0x3bc0de876f08a6 0x104c706875904de 0x1314264867f0006 0x21c0f581e50296)) (q (w 0x18a2165c01d085a 0xdfa174c7690ef2 0x114c18582e90eb2 0x1407680b11562) (w 0x19fc00184130596 0x21c26284cb0992 0xb2e0f581e50296 0x1e141a682c70c51))) (q (q (w 0x1bf2163cc1d114a 0xb2e04384130596 0x1dbc3b582c71c4d 0x13fc24f8c850ec6) (w 0x104c16584310866 0x132c264867f0006 0x7ac0f2814b098a 0x349428642c7810e)) (q (w 0x2be42518177085e 0x127c71383948597 0x271c16584310866 0x7ac16381bf1a12) (w 0xc04384c9098a 0x7940a584130cfe 0x2c40fb8ab0810f 0x7471386df036e)))))) (q (q (q (q (q (w 0x52428641eb8e92 0x132439081f78742 0x10b40f2814b098a 0x8a6114819e858f) (w 0xb1e20982c70df9 0x14a431482e70e51 0x199c114870b0e22 0x7400187210906)) (q (w 0x52c38b8281000a 0x18a2114c41303ca 0xda4058874d0a52 0x104c39084831a0e) (w 0x740f280030296 0x3a4470e42cb8452 0x740a582290596 0x8a620981e515da))) (q (q (w 0xfc165c0371ca9 0xa046868e0908a6 0xb9e1bf8452807f 0x1c343ae803f1d22) (w 0x24d426a877b0efa 0x8a41c783910756 0xc0a58aed0826 0xb1c00e842d03ca)) (q (w 0x7942098003180a 0x1dbc3ab84528453 0x7940a5841301de 0x1c5c5eb42e997ae) (w 0x52c20980c705d2 0xba600e822903ca 0x7aa1a4c6bd1495 0x1c343b4875d007e)))) (q (q (q (w 0x13543bd877d0f06 0x24d4414403f803a 0xe3c1c883ab007e 0x7940a5841305d2) (w 0x10b411482c7010e 0x7ae35e822e807f 0x20a4209803f1809 0x19a4578403f810e)) (q (w 0x13240fb8a368453 0x12840f2814b098a 0x7de2098c6b003a 0xd4c0ca826103e9) (w 0x60c19a822f8572 0x1f7c40c8863037e 0x52c26581f70006 0x30404381e515da))) (q (q (w 0x28ec3fb41f7807e 0x60c561822e858f 0xba40e08bd685d3 0x10bc06780c70182) (w 0x114a174c413095e 0x1b4c1bd81c10596 0x2a443ee42cb8e1a 0x130c17487e10f9a)) (q (w 0x1dec0a584d50722 0x2bb406380cf0596 0x1f5a174c41303ca 0x8ba1d6c1830316) (w 0x199c17e85a314ca 0x3040a584d505d2 0x31c06782cb0ef6 0x2bb41d68ac30826))))) (q (q (q (q (w 0x3a44229422f83ca 0xb2e1c783cd0e2e 0x7dc01f822f058d 0x33c257842f0596) (w 0x104c0f28aed0296 0xcbc4a48bf2845f 0x1c82165c2ab0cb6 0x133c26886651be6)) (q (w 0x104c257842f045e 0x277a117c1e50296 0x172c18f42e98d8a 0x189411082fd059e) (w 0x6fc71c855f07a6 0x8841e68e248443 0x1e643bd874103ee 0x52c36f8e671c1a))) (q (q (w 0x79457c84af085e 0xfc0df8d09138e 0x21c4148413045e 0x213a043c9a1007f) (w 0x9841a941f78cde 0xc4b5840a8443 0x2bb40a58413010e 0xb62001c03f03ca)) (q (w 0xc0c001403f821e 0x8be187872a810f 0xe84063876f04dd 0x128c2868431085e) (w 0x1314264841302ee 0x7940438a930296 0x99457e40038006 0xdc229408784ce)))) (q (q (q (w 0x14340438e0903f2 0x65c46a81b90292 0x1d6c4a28dc10502 0xbf426484c51ab6) (w 0x166c4e08a58810f 0xa0473286288373 0x120c33385370a62 0x38473f882a84cb)) (q (w 0x99468283cd08a6 0x31c0f2814b010e 0x10bc0018b25019e 0x2aba043c2fd0826) (w 0x199473389350552 0x104c21782fd010e 0x31c00181e50296 0x2a443e640879106))) (q (q (w 0xc0c257808684cb 0x251411e8ab4810f 0xa0417e8305047b 0x14dc33387668553) (w 0xaa44a2814b164a 0x10bc4d680c7019e 0x104c0f28aed095e 0x1bd2205c0870006)) (q (w 0x5240a7809f047e 0x6dc20583c907aa 0x65c0a589450e4e 0xaa429b85330452) (w 0x2bb44d680c7019e 0x12bc209842f03ca 0x329a04fc003010e 0xaa429b809f07a2))))))) (q (q (q (q (q (q (w 0x26b421780c7019e 0x7945768413095e 0x10c2043c003010e 0xa0204fc413018e) (w 0x8a66ad89451382 0x8a467f8e7b1c75 0x201c07f8cf48553 0x1fda1eace7b0fbe)) (q (w 0x37041ea881916aa 0x133c2688767128a 0xd8404f82290552 0x794576814b06ca) (w 0x10c406080870006 0x27e209842f0826 0x14076892305cd 0x382411f872a8453))) (q (q (w 0x114c15282d5032e 0x329c0de82811b82 0x1d6c114894501de 0x13242628d5b0ec6) (w 0x21341a48862847f 0xaa43d28a548553 0x14bc0f2880b075a 0x10bc1b08365047e)) (q (w 0x21c04f80030826 0xaa60f28aed0296 0xb540cb83171a61 0x329c0de8281054a) (w 0x13443b3894501de 0xd8406382a9099e 0x27c218842f06ca 0xc0f2814b0826)))) (q (q (q (w 0x6f65f28810813f 0x2b4a154ce731099 0x1ffc38086d1005e 0xeb41548e7b1c7a) (w 0x2bb4251852f1016 0x1244043800303ca 0x128c04f42e7813e 0xc2978e7287ab)) (q (w 0x27c24883d5037a 0x248a205c1e5010e 0x2c646e08aeb1b7e 0x120e00184130a4e) (w 0x102c40c89fd1035 0xf542488087037a 0x14bc15441bd813e 0xc04f8491010e))) (q (q (w 0xaea154c1e507aa 0xa0415183d5832a 0x8a44a2440b994e 0x102c6ce843306ca) (w 0x104c25687670eb6 0xc173809f08f6 0x7940a581bd09a2 0x27e40582a90c9e)) (q (w 0x35b42938d410c51 0x3a4413784530162 0xbe43c241bd8ec6 0x18a417c87248453) (w 0x1414085330452 0xd846ad8763037a 0x104c218842f06ca 0x1324043800315da))))) (q (q (q (q (w 0x7940a584c50996 0x8fa0dec4a3013e 0x104c217836506c2 0x6f40f280030296) (w 0x2bb467f41bd8946 0x7da114c1e5010e 0x7940de8aed1cd2 0x24bc3ff41f78452)) (q (w 0x31c4a242298c9e 0xaac15f81950502 0x1d9c1b2864f0ff2 0x133c217836109a2) (w 0x10c406081f71052 0x52c04380030826 0x21c414423f83ca 0x9e470b8e06810f))) (q (q (w 0x62460b87dd0553 0x12b43b185050f62 0xc2618aed0fae 0x8fc23d8491037a) (w 0x7dc0f2814b09a2 0x1b2a173c087013e 0x874344868d0b6e 0x58c19e833718a6)) (q (w 0x3c0c0808902ce 0x141406980d90f7e 0x3fc25687630452 0x1a4424883450ffe) (w 0xaa40a542298c9e 0x1ee2154c1e50006 0x6141548827182e 0x8a425687630a0a)))) (q (q (q (w 0x12440de84c305ce 0x52c268823f08f6 0x21c04f81f703ca 0x17142b987da83ef) (w 0x8a653386ad0cae 0xcec10e8bb70571 0x193c35a82290686 0x130c57687d70fc2)) (q (w 0x7dc0de80030296 0x104c21880c1010e 0x29dc51e422983ca 0xf4c633884b02a2) (w 0x212411fcd050792 0x7dc0a584c30906 0x27c2178361010e 0x213c0f280030826))) (q (q (w 0x37042ed42a9837a 0x166436d87a10c06 0xbfc346872b0e5a 0x386c187830b04f2) (w 0x213c338864f04f2 0x29d2173c84f1cf2 0x6fc6e081f50db6 0x167c140823c866f)) (q (w 0x1ac42e286030a6e 0xc2c19b88490cae 0x9e470d8309061e 0x8f40a888b4847b) (w 0x31c17384c1077e 0x19c4154839308f2 0x2bb4214884f0c9e 0x7dc0de814b0986)))))) (q (q (q (q (q (w 0x10bc1b28431010e 0xc20981e5013e 0x7dc2418e70847b 0xd8468283c907a6) (w 0x6f40018413085e 0x8f404381e50296 0xf1411e808719fa 0x104c21783611a0a)) (q (w 0x7940a581bd0006 0x17146ec8d9a8503 0xaa62618573037e 0xed4173ce1f1049) (w 0x19c435a86850a3e 0xcdc25e82e6866f 0x130c35a82a9030a 0xa0423c882b0c9e))) (q (q (w 0xc04381f70296 0x8a60f2823d0452 0x11ec26184ad047d 0x20aa11ec849109e) (w 0x120c0de823d13fa 0x21c114849108f6 0x7940a5809f03ee 0xd846b98e02810f)) (q (w 0x1344267800306ca 0x21c1888ab10296 0xe0fb81e5013e 0xc21781530865) (w 0x89c0cd40038826 0x1aec6a24087950e 0x1d9c38780870fba 0xcd4635836506c2)))) (q (q (q (w 0x390c3e787e10fbe 0xc20984c9098a 0x1f5c1d68348813f 0x2a740a5c7cf0fc2) (w 0x21a04fc413013e 0x2f3c6ad87f10e1e 0x31ac0c1836506c2 0x21e00184130fe6)) (q (w 0x3f40a9cd17001d 0x6f60c18ca101ee 0x30427d844b0852 0x21e441809f010e) (w 0x212a0fbc1eb0fd5 0x45c1d681eb179e 0x6e41a4884c8453 0x2f6408b83ad0452))) (q (q (w 0x21e405809f010e 0x1b1414d8a3f06b5 0x21e043882a813f 0xc209899503ed) (w 0xd741468bcc83ef 0x8f606587dc8453 0x8fe0a48acd146d 0x31ac00e84c50992)) (q (w 0x194c5ea42818826 0x1f62154c1a70b26 0xa0411e82a90196 0x39f42098c6b06be) (w 0x32c3ef423d8182 0x21c2098431047a 0xa06065814a847b 0xa02154c0cb0fad))))) (q (q (q (q (w 0x1fc211ec883047a 0x13140c18bcf047e 0x10bc00e81f70992 0x1fd420980030862) (w 0x7de11e80870006 0x8fa140cc1910a5 0x1324262842f003a 0x3064423423f8826)) (q (w 0x8fe06081eb047e 0x30411f8c270501 0x8f611e81f7010e 0x164c0d185b30a91) (w 0x8f460c8856847f 0x220c0fb80870182 0xce451840879016 0x32c3e841f78cb6))) (q (q (w 0xa062098431047b 0xaf447682ad1185 0x8a2173c64f0572 0x236219bc6b70306) (w 0x1adc11440f581ea 0x3d635b80f4867b 0x60c21880c10585 0x21c14086b70826)) (q (w 0x3f40d2800e86b7 0xaf465082b9055e 0x112c214864f17b2 0x60c27d80030fea) (w 0x45c0608e0a8727 0x323433a8cba876b 0xa0c3a588c311de 0x102e3278abd118a)))) (q (q (q (w 0xd741ab83251185 0xe4c1da84308907 0x21c209828106b6 0xd6e06587ce810f) (w 0x304a1c9cb8f1485 0x22fc1c943b58686 0xe4e327867114ee 0xefc2e08c371485)) (q (w 0x22d4344863b0342 0x19c460c82bd0572 0x327c0b344d58c9e 0x202a048c0fd0122) (w 0x18ac45f4087810e 0xac40ac82f689ff 0x1caa282c933043a 0x2002294c2fb0602))) (q (q (w 0x32c3e645339832 0x1a1618180868cdf 0x20a2379c0030fcd 0x163c63046858d0a) (w 0x1c5e084800e8e23 0x33842f48cfb0d11 0x1c9635a86710cae 0x1ca62c985af0a91)) (q (w 0xaf23a6c6b30725 0x31c1378ca70546 0x220c06086850c9e 0x21c21784c50992) (w 0x32b440440878826 0x212a043c281010e 0x1ad426a426f8726 0x130c41580c11042)))))))) (q (q (q (q (q (q (q (w 0x220c37980870d0a 0x1ab412f8166810f 0x290c10e86570676 0xe4e1a18c148503) (w 0xaf23abcc191045 0xaac32788830182 0x3462043c685010e 0xa02342c6570686)) (q (w 0xfdc3d842818726 0x128c04343938a1a 0x212c46486008ecb 0x213418386710c9e) (w 0x20a23b4c3d30792 0x34143b4876b93fa 0x11ec24884af095a 0x1c42043c765010e))) (q (q (w 0x1192388c653034e 0x239a232c1a1034a 0x3ac72c47658206 0x23a400746e78dce) (w 0x256a3b4c7f31032 0x20aa3b6c653034e 0x287c4554087810e 0x1046e980068edf)) (q (w 0x10bc2278507003a 0x104c4348883015e 0x1412003c0870946 0xcbc1aa8283051a) (w 0x1de66e887d08a0b 0x3282003c087000e 0x220c060850702d6 0x38427d844b0852)))) (q (q (q (w 0x16d4343477d90d2 0x1a3c2c64f0ce2 0x1e25180870efa 0x1dbe07082ab0edd) (w 0x1df63ff8c9b0fed 0x38450f876f0f9d 0x1c04388690efa 0x1dbc6e8814a8edf)) (q (w 0xd220a5c007010e 0xd24650476f831e 0x112c21488830182 0x21a4070880b0306) (w 0x1dbc257884c8693 0xd2440584911132 0x52e04380070296 0x1ffc1a4c2ab114d))) (q (q (w 0x2d543ef476f81c2 0x304065866f0efb 0x20123f9c8830f4b 0x1ae41a485330372) (w 0x1dbc44180c11cfa 0x290a299c86901c2 0x13a427f82b90342 0x30473e85290476)) (q (w 0x7422780410db6 0x220c0578413085e 0x1dbc0a5853310d2 0x1fcc0438869000e) (w 0x14ce3b788688a53 0xd2424889fd100d 0x14cc43480e1095e 0x1de400380870a52))))) (q (q (q (q (w 0x119415d4349810e 0x13ba232c64f0556 0x544425826f0f0a 0xc2c17f872682a3) (w 0x1efc0a887ab061e 0x328461c894502d6 0x10c421780c1003a 0x11943ff80ed01de)) (q (w 0x1fac426886901c2 0xc209844b0852 0x1ad427484d482a3 0x10c406087e71052) (w 0xc0c001841302a2 0x21c003814b0692 0xc0c3b58820810f 0x21c24880070296))) (q (q (w 0x22ac56188e4800f 0xa44309408781c2 0x20aa0a5c5910bba 0xaac63c4007800e) (w 0xc3c135834c82a3 0x31e432287a284df 0x375c1e383948693 0x3342858abb1a6a)) (q (w 0x1e1a08cc4cb0232 0x1f72232c4cb0292 0x1b043d8816b1286 0x73c02a806b06a6) (w 0x3c1938355011e 0x6840d288c3043a 0xaf415c82ad055e 0x1f3c23287df0c9e)))) (q (q (q (w 0x38437980c10232 0x24ac1bb84cb10d2 0x14ea232c413000e 0x11944b545298b32) (w 0x10b44fb44658826 0x1f643ee859b130e 0x1f341d68c87013e 0x199465a80c10fae)) (q (w 0x14ce00384650de6 0x14ce2998cb50f9d 0x6544c3842d13a9 0x30460c82b90fb2) (w 0x1f5c1d6809f0fba 0x1bcc65a86138cca 0x204a3b5c00708ca 0x189416a8d0318ba))) (q (q (w 0x1b7c65380430546 0x3ac60180c5019a 0x14cc733876b0f9e 0x134437984130182) (w 0x268400386651be6 0x1dae05c800e8a67 0x1f5c3ef83ad0781 0xd6e1ad80c10196)) (q (w 0x21cc3b7c18b0ffd 0xeb438e8b550ef3 0x1b0c205478582d6 0x1e1e3eb87df0817) (w 0x1e8e3ff8b551099 0xaac70c81090ed1 0x6840d283c1100e 0x1b9c3d182b909fe)))))) (q (q (q (q (q (w 0x1da600187850f0e 0xc9c51582f71a71 0x38fc05c80bb1a76 0x1de421482ab1782) (w 0x1c760b583ad0e3a 0x3c46180bb1171 0xcb415586d1034a 0x1ffc426870111d2)) (q (w 0x1de620588068e03 0x37c66b8d6f1b99 0x1b7c6b680ad0b8e 0x375c08e845300b2) (w 0x371c1b2839502da 0x98414c87c70866 0x215442f832d0da2 0x104c214840b05d2))) (q (q (w 0x1e1c00384d1099e 0x1c043bc876d0556 0x14cc1ad87690e3a 0x1e1c37386f308ca) (w 0xd6c00187690e3a 0x16637984650a66 0x202a056c1d3007d 0x1d0c72f405980b2)) (q (w 0x2bc30980cd128a 0x1c22788690082 0x3744309435b8826 0x1e1a1adc00706b6) (w 0x1e94299cdd1075a 0x1bcc02c846506b6 0x18a42aa8d6c86b7 0x1a641e78e608c27)))) (q (q (q (w 0x184a3c2c413089e 0xf3c6ae87850592 0x126422786990082 0x219c44188690956) (w 0xb2600384130cca 0x33d451581b51bf5 0x102c42f886901c2 0x1c74380877905d2)) (q (w 0x1bcc23280070ed2 0x14cc02c835b0592 0x1194379835b0592 0xbdc10e42e980b2) (w 0xb6400781cd0176 0x6845808d3b015a 0x193c155895b14a6 0x206443480e116aa))) (q (q (w 0x37443fb80cb0592 0x16437982e90f9e 0x1b0c0c5848280b3 0x7fc44489088177) (w 0xae40d281a118aa 0xbde205882885d3 0xd6e4d080c105d1 0x1b407e84711115)) (q (w 0x132c2258429001e 0xba406c80d3000e 0xd6c0c182f685d3 0x202c02c86f305d2) (w 0xd6e146832685d3 0x162232ccbd06ba 0x7fc1a944ab8306 0x38409783270572))))) (q (q (q (q (w 0x12ac43482b90342 0x14ce379805905d2 0x21a40708471026d 0x3c036844b0852) (w 0x34c06c82c905ee 0x1bcc25585330182 0x16640582e900b2 0x7260e48e6b0e3d)) (q (w 0xb542ac82450086 0x1344209845310fa 0xb2600180070622 0xf3c2ac82450391) (w 0xc188869f1b22 0x21a4209844f0082 0xd9471641c9800e 0xba60018413085a))) (q (q (w 0xbde06280cd0dbd 0x1cd2255c2e91cb5 0x24d429886290162 0x742168a3705f6) (w 0x3014058c7630cca 0x268426884cf0826 0x1c33280591be6 0x14e400d8ba8885b)) (q (w 0x1f643ed85270a7a 0xea417483948a63 0x19bc44184331cb2 0x104c00384d1099e) (w 0x1c5c47b42e98f9a 0x32c3be4533815a 0xea425583948c27 0x134426784331106)))) (q (q (q (w 0x1df43098413000e 0xba602c842d05d2 0xe54716816f1cb9 0x12ae44184330752) (w 0xc20987cd0cde 0x1c26884cf00b2 0x2c438a85308c53 0x133c00184131cce)) (q (w 0x199402c8df309a2 0x5446438cb5000e 0x1bcc31482e901c2 0x32c25540b19342) (w 0x104c31480b10efa 0x134426780590006 0x3ac3e84003800e 0xe00180590592))) (q (q (w 0x2c61b2876d0fb1 0xe543e8816f1bc1 0x134426788830752 0x1c20980c10866) (w 0x1a6a001c0590006 0x10b457f42e98b9e 0x256c0d08b00885b 0x822298c7650957)) (q (w 0x14c2314c1d70b1e 0x1fe4414800f0c9e 0x30406980d91342 0xc379842d0a63) (w 0x10bc1b08756885b 0x33c36f83951b3a 0x1d5a380c0ef0826 0xea41ca86df06ca))))))) (q (q (q (q (q (q (w 0x104c38088830866 0x3bc1888ab10de6 0x134421680590592 0x2092380c007099e) (w 0x1ca43148827139a 0xd7c4148961034e 0x1b7c257800f00da 0x220c21983a9072a)) (q (w 0x1c0406080d301b2 0xb24558844d01de 0x1344001842d0622 0x1c02c8413099e) (w 0x3a3c68540038de6 0x219c07883130dfe 0x104c227804105d6 0x38d2078c00710d2))) (q (q (w 0x1fe2164c003022e 0x18a6411842d990e 0xd9457f84991669 0xea4209844f0c52) (w 0x104c16488830866 0x1bcc003800310d2 0x375a164c6f30a62 0x3c424c8395019a)) (q (w 0x2bc21786651be6 0x1c43484130866 0x104c22788ad079e 0x30430940f1800e) (w 0xb2433784130866 0xc07884130866 0x32c74840f180b2 0x104c2278041003a)))) (q (q (q (w 0x14c600180f110d2 0x2c600c8e2f0161 0x113c02082ff0425 0x38bc3e642138826) (w 0x6416486f30162 0x14c444183a90426 0x1c02c800310d2 0x3943e8400781e2)) (q (w 0xc1648869000e 0xe02c80030392 0x147a003c61d0d39 0x206202cc6bf07fe) (w 0x180a058c6c50d7e 0x16441a440f18b9e 0x84e361880a8393 0x164c2d7864b17b5))) (q (q (w 0x90c57342c99772 0x71c38d87668693 0x12444ca82e68a63 0x3fc0c281328c27) (w 0x21a408c844e8c53 0x359c10541198826 0x1b5e0d186d68de7 0x16237fc5e10ad9)) (q (w 0x1afc5dc405989ce 0x16bc2c985468e03 0x1c764b389868e37 0x1c7e2a58cc50a8d) (w 0x3c239ac9451ab5 0xc466247579506 0xafc3b4c54b0a8e 0x22f23bcc6370c76))))) (q (q (q (q (w 0x1df615e82b9055a 0x1e16264837908a9 0x1e1e2e581c30ab9 0x180a3d1c5a11ae9) (w 0x290a3d2c6070796 0x195c67047ab96b2 0x122426047c78bd2 0x8a242ac3bf0fe7)) (q (w 0x1bca42fc2e70256 0xac42a783e1172e 0x7260ea8c790392 0x103a078c26b01e1) (w 0x97c35846f38b8a 0x18dc2a5488382ce 0x26fc007488b8c56 0x22ae12681e2914f))) (q (q (w 0xb4c45cc24315c9 0xfc61f885a8917b 0x148a45fc3ff1acd 0xddc37948c9880a) (w 0x8be185822e8de7 0x22d2232c18308c9 0x10141ce48e58b7a 0x1412476c3ff11cf)) (q (w 0x2692282c4830ce2 0x34fa484c0e906f6 0x12d4344492384ea 0x1c9633887251267) (w 0x62c1ae835b06ad 0x252612788ee86b7 0x259e22880e1141d 0x1aac4cacc330651)))) (q (q (q (w 0x1aa41f28a669343 0x145c53446a98ce2 0x1d2c19349bf94aa 0x253a3a5cabd06ae) (w 0x2b14477494f82f6 0x29b414382930cea 0x5ec62f49c186b2 0xb6c4a38bf2938f)) (q (w 0xd0c4728a4293ef 0x16dc19348e594ce 0xdca4fec68706aa 0x15142a3803319ca) (w 0x14ac32585af0b1a 0x311a515c7e70f2e 0x10a45154a3b8c96 0x27fc3f64a3d8006))) (q (q (w 0x28fe51c87e68fdb 0x1f442328003147a 0x290e461820a947b 0x218251eca3d1049) (w 0x15b2525c7f50b16 0x25741024a678bd6 0x32340d386d71186 0x215445a4a758a56)) (q (w 0x33c0208da490ab 0x24ac4348503015e 0x128c26584130862 0x292c361884b150f) (w 0x1faa549c6c10d6e 0x162c5494a87950e 0x1adc52586c3150e 0x292e51e80030d82)))))) (q (q (q (q (q (w 0x28f43608a7510f5 0x209400185771496 0x1f4423287e6947b 0xc2c1857f162a) (w 0x18f44984a3d947a 0x16bc46789ef0922 0xcac64849318c96 0x292e15581d51782)) (q (w 0x26aa543cbc10655 0x28ac51c4a938c3a 0x10a42c181e5104a 0x19044eb4a2b8006) (w 0x2a761ff839c93af 0x141c24888d311b5 0xd5418488c502d6 0x37443fc48d38536))) (q (q (w 0x234e46987e6955f 0x1db452589a910a5 0x234c3f88dd1100a 0x62c4ef48d38006) (w 0x1fac6e887e3156b 0x1dba55eca2b11a6 0x2a1c434876f81d6 0x2af414d88c506aa)) (q (w 0x212a434ca2b11a6 0x21a41adc7f106b6 0x10c2434ca2b11a6 0x29d443b48c5895a) (w 0x2142432c57710ca 0x1f9c432876d1496 0xc2c2857f0bee 0x21a651588691ba2)))) (q (q (q (w 0x1f9c4158505155d 0x1ebc53a885c90ef 0x21a443b47af8aee 0x2a7448b48699456) (w 0x33a41ac84b5064e 0x208414d8cd50316 0x45c22584290fce 0x130c51580030aee)) (q (w 0x28ac1ad88690996 0x211a1adc8690996 0x32c72c48778176 0x1db443b48d381d6) (w 0x161446987e710ca 0x28ac001835b0bee 0x20aa1adc8690996 0x184c44c40f581ea))) (q (q (w 0x21842bf87ae8c27 0x104c3f380f50c26 0x28f4515835b0006 0xcb40708a0a81eb) (w 0x4646e88e5916ea 0x160c42588590996 0x46600185890b16 0x292c2658dd116e9)) (q (w 0x16144d487ed1096 0xc51e867f0a5e 0xd6e07a86c30d82 0x374426582a90dcd) (w 0x15fc42842a9822e 0x1db4525861390a6 0xd6c15487e710ca 0xc51e867f0232))))) (q (q (q (q (w 0x46607a86c30d82 0x3d4154c6b71055 0x2c9c14440f58232 0x52e2db814a8233) (w 0x195c10e895d14cd 0x3d607a880a86b7 0x2d2a373c5e51365 0x6d437947af8afa)) (q (w 0x219619d889c8de7 0x492434c58d17d5 0x2c8243bc06302f2 0x13bc590489d8986) (w 0x245e1d28aa691a7 0x1b6a515c05d0245 0x17a44c44a3d81ca 0x29d62e48db494cf))) (q (q (w 0x2b5254ec3870ae1 0xaac3d64aaf805a 0x265e2358996957b 0x3652562c2ab1abd) (w 0x1ad40424ad588d2 0x1c6e325871a810b 0x2cfa527c65f149d 0x89437d4ae789ea)) (q (w 0x2bae2c18d708df7 0x1de2048c00d0121 0x70c67647798c56 0x21e162808695db) (w 0x14124dfc6c3137d 0x16440e445058d6e 0x2bbe1e48dca8393 0x395a578ca5b1a0d)))) (q (q (q (w 0xe6c0484aff8076 0x27e0c5809e8123 0x217a043c691010d 0x16140dc485f8d6e) (w 0x2c3e19d8b448373 0x1812589c4e911c9 0x19cc4994917922e 0x18d432082e29267)) (q (w 0x17342e38d2e9663 0x2cfe1158602966b 0x32fa3cdc79b0bad 0x1acc338897d161e) (w 0x1cf639e88b492fb 0x256a587c58103e9 0x25442ed4b4b8342 0x254632789bc8bb7))) (q (q (w 0x4c25acc2551ad1 0xa94393413180de 0x2dd60c78a5496cb 0x48a127c24f0d59) (w 0x32c3ed4b8f9bca 0x2ede3cb87e69753 0x2f363f585831091 0x2f562bf85830fe1)) (q (w 0x1a7a5eccbb70005 0x132c4958d910de6 0x16bc3258c808de7 0xec61d8837297b7) (w 0x15141af86fd1041 0xc2bb84130a56 0x336c5ec85af0c96 0x1afc49846fd8006))))))))) (q (q (q (q (q (q (q (q (w 0x15dc2098bd90dfa 0x1bf60018a3f0006 0x1acc65f814b0671 0x2e5c49c835a8297) (w 0x215c2bd885c9263 0x22ee45d884897b3 0x171417183090d3d 0x3842b8840f0c8a)) (q (w 0x197c495845106ee 0x15ec4124be58996 0x1df6327877c97d7 0x1f6a5f9c97d1055) (w 0x1352601c7d90af6 0x18641f685030986 0x3043be82850bca 0x1acc45d84a30862))) (q (q (w 0x15dc2098bf317b2 0x208226ac6fd0006 0x3d607a84d51822 0x18f4394835f17b5) (w 0x3d420981a70e36 0x2b2410e40f58dfa 0x2fac41144d58c9e 0x22ee0b788728e53)) (q (w 0x323c6a788bf0c31 0x186610d82850bc2 0x2b8467c88bf89aa 0x1afc2bb84130896) (w 0x2b2600186fd01ea 0x3043be82170c31 0x15dc22587291592 0x3d435f86fd0006)))) (q (q (q (w 0x2b2631e89ee8c33 0x1afc30c81a70e36 0x184a07ac6fd01ea 0x18bc34446139352) (w 0x21ec00146198c7a 0x3d4413462f81ea 0x1c6e2bf882481eb 0x23ac38840f581ea)) (q (w 0x1b72475c6fd0c5e 0x23ac388835f0826 0xc07a86fd0c5e 0x18be38d882681eb) (w 0x113a072c0e5023d 0x1d7c3b18ca908fa 0x1c6401c81ca88fb 0xe720e5c1fb0e46))) (q (q (w 0x1ec236ec4b7097e 0xa1c47746fd82ea 0x2274430428786b2 0x1a2426589d68e37) (w 0x23ae0c38286913b 0x34ba4d4ccd10a15 0xf3c6d049d7879e 0x115445884190666)) (q (w 0x132c1758d3508a2 0x2f660ec821c95c3 0x2f6e2cc85f91c81 0x213a5f5c26312fd) (w 0x59a5f9c6bf0d66 0x3d440e4c11811a 0x16ec1b5854c982b 0x19341434c198c9a))))) (q (q (q (q (w 0xd7260ec6c30976 0x26124a4c3571292 0x25c261bc52b0352 0xc242e2840f0a9e) (w 0x2f9430f83330d32 0xd32207c65f0996 0x153e17c82ff1bc6 0x3840b782e30612)) (q (w 0xbfc39549719966 0x10642434be585f2 0x6429e4487899e 0x311e1a58c708a7b) (w 0xc242ba86451921 0x22c419983770b8a 0x314e32f845108aa 0x21f42e28d7d158d))) (q (q (w 0x313e0758c4f01d6 0x1bce26583330de5 0x3bc169804308a9 0x31761b5839c8087) (w 0x275a207c1d5081d 0x48c22a88b100ba 0x28ae0748a2a93af 0x22c41e7841915f9)) (q (w 0x132c22a894f08a2 0x31c613c8dc298c3 0x34f263cc2491339 0x1142640c7e31bca) (w 0x361a642c4cf0832 0x5ac4634c878836 0x28e04480a2918f 0x61440586c31291)))) (q (q (q (w 0x2b724a4c4bb0c9a 0x1e2c4734add81de 0x11bc25d8523199e 0x1bc23c5c1850d7e) (w 0x14440b346f18e5a 0x327e3258868991f 0x178c1ce84b7111d 0x13bc3564ca78c9a)) (q (w 0x329e4408335194e 0x5940b083e709f1 0xf9e0b8887282cb 0x186426a86351d09) (w 0x142227cc8db19f2 0x17143aa86ad16b6 0x14e40e285731c4e 0x15ec0df89130332))) (q (q (w 0x14bc53145098a4e 0xa040c187d094c7 0x6fc6a380e101d6 0x87464687f117aa) (w 0x216453188531866 0x1ab432b85c50bde 0x234c27b86a9100a 0x226425b84bf073a)) (q (w 0x253a2f7c335194e 0x68415d48d381d6 0x23644fe83270c82 0x60c52a494f8536) (w 0x298e2f7882a93fb 0x2d141ce833b1861 0x30ce23a84428677 0x1922161c0db0585)))))) (q (q (q (q (q (w 0x2e6421f4ca78842 0xb243398c5c9953 0xf9430b42c99772 0x32d626d8c1a9773) (w 0xaac5b58a530365 0x32f606d82bc9977 0x162662c4f70769 0x236c339839d0316)) (q (w 0x333e0b5897a80b3 0x18fc3268a4d160d 0x16d402c4a4d91b6 0x135202cc4bb17fa) (w 0x12ec18346e78dce 0x33e43734b079056 0x1bb415f46e78976 0x112422086470b6a))) (q (q (w 0x16d625d864d186a 0x1df2376c3351861 0x5bc08f80c1198a 0x29dc4d987ff01d6) (w 0x179c10e49b38bc6 0x18f433a86d7172e 0x20aa2f3c5930b5e 0x1eb41ba4a77948e)) (q (w 0x224406d84410c8e 0xb223d6c4bb08de 0x171461742c98bce 0x2e5e25d889a8bcf) (w 0x17b40ed83870ae9 0x69c32082ba83b7 0x13943e3438791b6 0x2c1614d8b048f8f)))) (q (q (q (w 0x330a617ccf909a9 0x12dc19d4c318612 0x19c42778307076a 0x12dc183433b9102) (w 0x17dc53143b5873a 0x32408f4a639036 0x2f7e5ef8a54998b 0x8266ac0db149a)) (q (w 0x32a2145c2170516 0x2934345863f01ba 0x5c45bb864d11b6 0x202c66a87d108ea) (w 0x132c22587e70b12 0x11d6410833b14c6 0x2f9418782630699 0x2ae43b18e1496ef))) (q (q (w 0x335606d892e9953 0x32a2674c0c91bad 0x33ae69a850b19a2 0x132c676c2eb02ee) (w 0xcec3f38cf59056 0x11d6411882108ea 0x1762674cce9138d 0x33ee3cc85731632)) (q (w 0x79e3d781e719ad 0x9141e7879b06fd 0x21c4167892b0ab2 0xc4407783330d3e) (w 0x2352077c4cb1232 0x34d455c8cd105fe 0x91626582eb0a16 0x39655280e51615))))) (q (q (q (q (w 0x46e080e913ad 0x3965f280e5000a 0x244c22681e91431 0x2a942cc811f024a) (w 0x3946e08be50d16 0x3a619d8a6281cb 0x1a642e281190c2d 0x132c2d789ef0cc6)) (q (w 0x87409e869883d3 0xa2c4f78b270cc6 0xe740ba87b7011a 0x12dc26585af03d2) (w 0x140c1f6816b097e 0x132c46784910a0e 0x20aa074c47501d2 0x132c607413d916a))) (q (q (w 0x16bc326813c83d3 0x3a4467849103d2 0x2dea074c82108ea 0x3ac4bc811f0192) (w 0x2f8c2e381e6827b 0x7a60b588dc83cf 0x354a143c18d050d 0x5c43e84475866a)) (q (w 0x47c07587f88f37 0x2b7c31d82c10182 0x22d42e082350eee 0x130c19a84bf0c9a) (w 0x1ddc0b584748eef 0x170411a8d1d0fa2 0x2f7c25f864d116a 0x3244a2447594d2)))) (q (q (q (w 0x356c558897907ce 0x27041f983091586 0x5c43e4850d030e 0x21844fe87d1178e) (w 0x2f7c248864d08ea 0x1eda23ac7e714d2 0x5ac0ba83ed1596 0x1f3a3bbc5070a06)) (q (w 0x2940c080571896 0xfdc3db808d014e 0x24823dbc50d07da 0x36c2e282c10c76) (w 0x5c428087d10c02 0x1ddc2618bdd0f6e 0x124425b8231073a 0xefc2e08235046e))) (q (q (w 0x19c445a86890b32 0x193423a88171036 0x250c3d844758fda 0x3ac3da45018fba) (w 0x132c280811f138e 0x1dde3268c328a03 0x11d42658bdf14d1 0x6645ad447581d2)) (q (w 0x24ac311853b0a72 0x1d9c3a8875b1c12 0x142c69a8ab90bfa 0x202a29cc1e70996) (w 0x9ac5f2447588ea 0x1d8c117854e8f63 0x2c8426283f30fc6 0x5dc27b85070a1a))))))) (q (q (q (q (q (q (w 0x1b742e083c5043e 0x22d434483bf0922 0x153e3f8864d0ce2 0x11f420c80411255) (w 0x87c5708def11aa 0x1f8c6c081d9043a 0x22dc18485c50fde 0x19d434e86991356)) (q (w 0x186407886410cc6 0x12445ed8cd10d12 0xbac283850b1a6a 0x1fd43f4817708fb) (w 0x193422587f10a9e 0x195c42c454f8fda 0x2382284c6ab0a12 0x1c1c1d3813f16da))) (q (q (w 0x98c17c8be511aa 0x1424184834d1562 0x130c262871b100a 0x143410f8235078a) (w 0x12dc2e0839d0a0e 0x1a242cc83bf0922 0x214c4308671116a 0xe9e2a7864d01ea)) (q (w 0x125c284c76317c9 0x1a2c2cc86030492 0x142c69a849107de 0x186613c834d0a0e) (w 0x180c1f982490a11 0x9e434585991c92 0x3046eb8cb28e0f 0x190466a82c10fc2)))) (q (q (q (w 0x166445a86871012 0x7d430181950332 0x235411782430492 0x9e43268a790ec6) (w 0x8be26484c507e6 0x235438dc2490c05 0xbfc11787b7954e 0x132417282790cfe)) (q (w 0x124428683f3098a 0x186426484c50e0e 0x1fb41d38279069a 0x1d8a117c1770a9e) (w 0xe9e69a8c711572 0x132c1758ceb0a9d 0x3a423a8177045e 0x11d60748826845f))) (q (q (w 0x61c2e28bf506b1 0xfdc26187b30d5a 0x180a2a7c50d0a0e 0x153c0f482610bce) (w 0x1aa432b87ef17aa 0x223c2cc84910dba 0x1f943fa8995116a 0x351a0f4c64d0fe2)) (q (w 0xd522a7c1bf01c2 0x1ab42e2860304c2 0x179e28384c3066a 0x17be07485ef102d) (w 0x124445a85990bcd 0x162c32686710d12 0x3a411781e90bde 0xcfc44441e99016))))) (q (q (q (q (w 0x13bc47282810c76 0x5ac0b887d101b6 0x22d42de85bb03d2 0x20ac11780e90c9a) (w 0x26ac176831883d3 0xd244d542819222 0x259a176c9111bf6 0xd264d5833f8c3e)) (q (w 0x1ee2277cd1f0f89 0x1f0a143c64d050e 0x14022f3c64d11d6 0xd5453688ef13c2) (w 0xa1c2f387770182 0x19d44d5869d0612 0x1a2431f86410cc6 0x11d428389430922))) (q (q (w 0x3a4326844b0fce 0x32420f4c1e90996 0x5ac161428783ba 0x14060df8dfa8587) (w 0x202c0f482c30f35 0xb0e1758ca883d3 0x93e14f8253049d 0x48c06480c31901)) (q (w 0x6043e580eb07ce 0xfb43f1824f0042 0x13dc046850d1642 0x124436e87b302ee) (w 0x1a2413e85bd0b76 0x19343fa8671116a 0x330c2834021868a 0x1a242cc84910c06)))) (q (q (q (w 0x30aa127c671116a 0xfcc3db42538c9a 0x141c28684c9098a 0x1c0c12985e78922) (w 0x14bc07a867f05fe 0x9e4184824f05ca 0x92454745ef8c9a 0x1664060860307ce)) (q (w 0xbfc2f3868b04a6 0x1f84172852f0cfe 0xd34184824f0bde 0x840bb864d04f2) (w 0x11d40f4822f01d2 0x11f2010c0e9147e 0x28fc0bb84cb0c9a 0x142c1f783a6845f))) (q (q (w 0x8411781770996 0x208407481e908ea 0x7a66bc8d128043 0x100a117c5c71a91) (w 0x1b42127cb0117da 0x369a1d3ccbb0526 0x91612283131512 0x112c35987f50fd2)) (q (w 0x31e4346440382ee 0x11f66d3847597ca 0x842f3c6c11015 0x33a457e45ef89f6) (w 0x142c668839518c2 0x132c0b88ab91a6a 0x1a3448084468c33 0x32f415c86410c8e)))))) (q (q (q (q (q (w 0x1b4632680f511a2 0x27c405547038922 0x29b411988251816 0x13fc53986450c8e) (w 0x1fe465e89510572 0x23343dc8b55031a 0x191607a864d0b2e 0x1adc1f684911056)) (q (w 0x8438183f71046 0x142c28387e709f6 0x2b2a381c80b0bde 0xe74536823307da) (w 0x12fc4a882b90a06 0x23443688491096e 0x17bc07a88170f8a 0x1b46381817502d6))) (q (q (w 0x29b4346823518a9 0x32f44a882b90c82 0x5d4466864d0f72 0x140c24880f50e06) (w 0x8cc05347079016 0x2344a882b914da 0x12fc46687b9073a 0x1adc4158645096e)) (q (w 0x1c1c1f6880b01ea 0x17bc3f384fb0042 0x1b44381817502d6 0x8ce10c8bf8814f) (w 0x6d46fd88510f02 0x215c19680ff05b2 0xc2437946458d6e 0x21444a88bf90b2e)))) (q (q (q (w 0x215c32288010a02 0x29c40987c10d6e 0x8438181750da2 0x17bc3f687e709f6) (w 0x191626582a8814f 0x1a409746d19016 0x8436880a68de7 0x18643ee40a789f6)) (q (w 0x1846eb46198e62 0x2b0c1198cba8e07 0xfdc09e87c91012 0x141c285849707de) (w 0x8ce3e881711a6a 0x19b4133827111a9 0x2f6c29c86990c06 0x142c55c849119a2))) (q (q (w 0x14e607a8d350a0e 0x10a336cc871c41 0x321c36f866d10fe 0xccc18a8d2a8087) (w 0x6646b6892b0c46 0xe5453980430002 0x10e2e785cd0003 0xfbc28184911439)) (q (w 0x10c34f83170002 0xfcc25385028003 0x17f40cc81f48087 0xb342818041166a) (w 0x34b424b892b08a2 0x321c0008419120a 0x5ac37e83a70f9a 0x14e2000c0430a72))))) (q (q (q (q (w 0x1adc119800102e2 0x63f6867f0c32 0x47c091805d16f5 0x29e43d482339bae) (w 0x141c285849707de 0x10c00087cf02e2 0x2002000c67f0c32 0x1f0454f813d074e)) (q (w 0x142c55c894319a2 0x1f6435b817110ae 0x186402180011026 0x30c55540018cfe) (w 0x1ea46eb811f0246 0x5c46f4813d872a 0x1f3a1d3c7e1059b 0x1cc41d386b7059a))) (q (q (w 0x132c26484c50cfe 0x2232000c001059b 0x2ab21d3c5c906f2 0x29c000453987de) (w 0x13ec01087e70bde 0x1acc41540018c9a 0x173e27d8021014f 0x209c3f3800119da)) (q (w 0x1a3463c88d48e0f 0xbfc17c834d0ce2 0x17dc13c83ef0d96 0x142c24884970e0e) (w 0x19340bb8d350a0e 0x41a284fb0042 0x173a383c7e70b12 0x33c22e7c7070996)))) (q (q (q (w 0x129c3b18b77029a 0x19c40bb85890a1a 0x1409f80d0829b 0x7e40cc806500fa) (w 0xbe45f2824303ea 0x1ba437c86ef05fe 0x29e41a687630e12 0x209c13c83f707e6)) (q (w 0x173c365814d09fa 0x8432680f502ee 0x1624000834509f6 0x131426481170fce) (w 0x8cc1ca40058e0e 0x1e545ad85aa80cb 0x113c22a8dd70eaa 0x1963d48065078e))) (q (q (w 0x1f7203ec08b0515 0x19669a858900ca 0xfbc1a6876308e9 0x124424b806504f2) (w 0x19fc69a85070a16 0x1960bb858901ea 0xe72068c13d0fb9 0x4fe3e687db14ce)) (q (w 0x375c36f841b08a5 0x12dc25f813f00ba 0x66470485990d1a 0x7d40fc8cd70c06) (w 0x1d6c5bb82430492 0x356c3b1839511aa 0xd3426284c90986 0x9e42c482f905fe)))))))) (q (q (q (q (q (q (w 0x34433881770c9a 0x19426284c902ee 0x209a032c64d0ce2 0x173c36580651bd2) (w 0xd1427d802102ee 0x600287e70002 0x5dc26589a90585 0x60008822800b)) (q (w 0x37ec48882430501 0x1a6412485d680cb 0x1d14280806481a3 0x125c28583ef0e76) (w 0x1046b640658a0e 0x302a09fc44f08a2 0x1ee40c680db0de6 0x17f4704845501c2))) (q (q (w 0x4fc30f84110d32 0x20ac39c875900ca 0xfdc1f7880b0d6e 0x142c2488497104e) (w 0x1f42032c6d10a0e 0x186424b83ef027a 0x19433f85070a16 0x842f78065059a)) (q (w 0x1cc2032c7e709f6 0x19469a84cb1bd2 0x19627d80210cfe 0x8403285e7147d) (w 0xab45fc406589f6 0x2c54405413d997a 0x1fe20a6c4fb0042 0x66628089ab067e)))) (q (q (q (w 0xccc184864d0279 0x4fa09ec1750f72 0x8ce02184970a72 0x121c184813b02c9) (w 0xfbc09f8479120a 0x38427d844b0a06 0x1244119413b88a2 0x19340cc813d0276)) (q (w 0xaa402186b702d6 0x13ec01087e7029a 0x13ec010864500ca 0x1e6c03240439016) (w 0x1b0451f40438086 0x205a032c4fb0042 0x1943f2858b0bce 0x10e27d80210086))) (q (q (w 0x19626284970a0d 0x1cb409dcaa70e35 0xfbc1a682ff05f2 0x34d4285827914f2) (w 0x209c00280a6827b 0x19433f8d35027a 0x1d8c5bb8cac800b 0x20ac35988271bd2)) (q (w 0x1f9c00284cb0992 0x429784fb0042 0x2f9209fc04300ca 0x1f2a09dc2ff0276) (w 0x209c002814d8806 0x429784fb0042 0x29a002c043027e 0x8400288270996))))) (q (q (q (q (w 0x1ec423e400589f6 0x37a403287cb0ec6 0x142c1f785070922 0x29e032867f027a) (w 0x4f66f487630f61 0x1d8c09e813b1b4d 0x4ee6f4867f0f96 0xd3417f82f90f6d)) (q (w 0x29c264813b04f2 0x17dc6f486cb0ce2 0x193433f8065000a 0x429784fb0042) (w 0x5dc09f8043068a 0x24bc3fc40018086 0x20ac07788cd000b 0x17dc021864d01ea))) (q (q (w 0x28fc27d80210d66 0x53402140a78002 0x33d427d8021014e 0x13ec01086b30086) (w 0x2822000c001147e 0x10e1558635144a 0x142c283849714f1 0x3be2e38d2c814f)) (q (w 0x20aa09dcd1b0001 0x4f62838491060e 0x4ec09fc1771015 0x2f9209ec13d029b) (w 0x1d8c06d877d0476 0x202c69a89a91572 0x4fc09e80010276 0x4ec405413d8276)))) (q (q (q (w 0x4fe1378be48277 0x209c1f781658ec6 0x4ec69a850b00ca 0x3fc61c4065827a) (w 0xfdc46687f90f72 0x3d42858065104e 0x1960a6813d0002 0x37f209dc0d5001d)) (q (w 0x1acc4f740ed81da 0xcdc405413d8ce2 0x23343a6414d8002 0x37a4284419981ea) (w 0x209c466877d0476 0x37a40b2423381ea 0x40cc82328503 0x19426284c90986))) (q (q (w 0x20ac0a68177029a 0x2dea032c0650996 0x34d422a83c7092e 0x379a0a6c50b0a0e) (w 0x19c0a68d5b07ea 0x30c4a286d30dca 0x48c6f28067802a 0x5c407581e5023e)) (q (w 0x53603280010fa2 0x1f420ccc6c1129d 0xce4648406580ca 0x74c375877c8467) (w 0xa2e55e82d911ee 0x2af414580ad0e2d 0xaa60c383528517 0x19a161c14d0ff1)))))) (q (q (q (q (w 0x48c08f84550076 0xb361bb856080cf 0x3841618b4b142d 0x193400081e500ce) (w 0x664402433780ca 0x534000864d0fee 0x2a1c36088d8867f 0xfd6000880b078f)) (q (w 0x149c02185290d19 0x35c0ca8853001e 0x2f045438b6b0eda 0x12441fa881716aa) (w 0x455e864d0a0e 0xbb4053433f867e 0xcdc19f814d1012 0xec29e8d3c85db))) (q (q (w 0xd2408e845510ae 0xfdc22886230836 0x3844ee82d8823b 0x30406b8195023a) (w 0x2d545438b6b0eda 0x2af419b806503ca 0x206a08ec50b0002 0xcdc19f811d0692)) (q (w 0x914404411d85da 0x19419b811d029a 0x183c4ee820a85db 0x1a3402b86cb0c1a) (w 0x68450481250d12 0x24bc4ad80c101ae 0xd1427d864d157a 0x19c24880e105da)))) (q (q (q (w 0x79419b811d0a0e 0x1baa08ec0650002 0x1e9a176cb5511d2 0x256c06081a112a6) (w 0xb0c19bc2ab125e 0xcfe03280010c9a 0x6840078b010159 0x2af4497895b01ae)) (q (w 0x132c19f8809015b 0x534000864d023a 0xcfe629881a823b 0x20544c881a10465) (w 0xaac0f2850512b6 0x2af417688148467 0xcfa176c001023a 0x5440ea8a4b01c2))) (q (q (w 0x534326823305da 0x19a0a6c001023a 0x79442c815101c2 0x544122885c8467) (w 0x8cc14b806701c2 0x8ce283849103ca 0x3840a8889d10b9 0x17dc19b86cb00ce)) (w 0xd1428384910466 0x79427d864d029a 0x4161811d00ca 0xcf)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139527814988177495),(1,6980034645),(2,16375775286),(3,69825632911422),(16,9445872499604613038167),(30,1026874047126118425),(31,104465886920839),(33,9335183009269390082183),(38,126457663250575),(44,9445872508951267549377),(50,1139527810223366168),(51,76472416872028389438578720),(62,8892267504412428337297),(64,66800826099900788803485832),(66,9408979023553701355727),(67,77075773310452154306338839),(72,999912927468396679),(74,549707644132965457773498335366),(78,69825297080375),(79,132506252222633),(81,7674566190327542120583),(83,1837530776884461600),(86,134154714276009),(88,1157557610485874752),(89,1153060607593054356),(91,414377896640176147),(93,1139534413736370345),(95,118207836004499),(104,906210496653181138927253831743),(114,2854839787723589756992623820760080789459435545),(116,77380587593328234008477783),(118,1787976884513071108),(119,572019281995980887),(120,4685981960860726730799),(122,16979255381),(124,100615582834820),(140,9445872508951535820977),(142,76472416872031688174788640),(152,65287897906426778783719557),(157,959350843269759108),(158,140204713058533),(159,1819516376227176480),(163,1085494518219399313),(165,9408979020804250853545),(168,127005875314838),(169,92918665855110),(170,16442687572),(178,34155475169369098644021280),(204,1139544862318141609),(206,441397847418920998),(220,666601471911698524),(222,67707742059752016688914580),(226,468430991934283783),(228,8892371092701952942230),(229,17282032894600845644896264636416188452),(237,9076838540037728886919),(243,4685981960860659916841),(244,38387490341792246518718486),(245,1148541612990865556),(251,9445881516150320717996),(259,4706088535477877643381044008779910),(265,141304224555072),(266,175375997321260),(272,106115624075313),(276,1153061705292783776),(279,38387564205356124442271766),(286,10201243669),(287,1085493417432424617),(293,69826370846779),(295,4989925902356234620816319895117860),(297,9445872502353862238356),(301,67102983767830900373586054),(303,131957436235919),(306,77077913330981368240717848),(311,508942495712141344),(313,2271852729299684337512623165022254),(318,626473226744648405331644784657),(320,34155733477830425617817632),(323,1040435979809603719),(324,132504104681649),(325,1139527816465277097),(340,106115624206481),(348,1343636),(353,1139527815927701591),(355,864760401983094808),(356,633901773933556344464890044585),(357,77380661330747888502112416),(358,896276805966422054),(364,104465886920854),(368,135252682399894),(371,1148557006153785492),(372,572024230469156911),(373,69825297129531),(377,9076897086833086128283),(379,1842018978516606982),(387,140204713058524),(398,1432213955031851062),(400,4501460462632102674469),(401,118210252169366),(403,12953575596),(404,140200686117036),(405,106115691372716),(408,74357461126318346468384831),(409,69825297276990),(411,9408938456517605326873),(412,140200551833772),(413,1153061709319905493),(414,1148557006153785504),(429,77077581330138582339649705),(433,382851053470777349),(448,6612337908430164117279736797970438),(451,9445872510600803483817),(457,45944494316609227370790936),(458,224306412503116),(465,4612235519711716900941),(467,4169432591651232735311),(470,106113677393944),(472,116562259910788),(474,9408979020803043082444),(480,1139534413736181908),(481,130303671771268),(483,1139543209829392553),(488,68726725247027),(490,16376021029),(491,572024229395554336),(495,9076770979996205965462),(499,436896996301938708),(504,33853944789819433645621292),(517,1139534413736255648),(518,131956429430928),(519,70126220757662195010773079),(526,968378385771675814),(533,68725181653069),(534,125905423990838),(544,9335065929974743072916),(546,9002984002601856114836),(548,77380587570808037050065044),(559,999917878962077846),(562,140750441750681),(575,2089311044680134223620899460161575),(576,52232909922324),(577,1153027619761234080),(579,572007736318550042),(597,134153237881001),(618,1153060607593136300),(630,1108005919353659542),(631,1080943082923106385),(636,77380587593332082769182886),(639,2023572),(640,38387564205356127059632169),(649,9335178535359395651745),(664,222852783928999253625931096070),(665,855784546259771524),(676,1062977070777794724),(679,5571412163400812650537),(683,15369429140),(691,5071206587893929989214439466221718),(695,125905424031891),(697,495452590638030889),(700,572019281996062790),(714,128108541542441),(730,633901773564562913996251504788),(746,33853944789827131569438764),(749,38085258954455229361668140),(765,1157564208629153856),(776,77380144857964065217847501),(777,131956832239721),(788,1013428675696337044),(791,16108011625),(819,68726725271643),(822,15089860038491833032708),(823,819738700769837077),(829,74357940935341591244529842),(834,1148555359436914863),(837,140754468831452),(839,9408812373322977894598),(852,9445881522749001294014),(854,1153061708313116862),(855,113260906021007),(871,213856219611140),(873,216055242866692),(874,972895727079120967),(875,9335097462319832473769),(876,213858904293420),(877,222652312633348),(878,139103053717710),(879,224851335888900),(880,117108324352147),(881,885524789128048197636),(883,77380661434357071029641399),(886,1153061708514320577),(888,33854018585804027250196524),(890,4612172457768839995430),(891,3318031),(893,37480832969660160073408558),(894,684626314707345432),(895,74357830281905344559308966),(896,9335178533710396661980),(897,15089828488003660734473),(898,3350807),(902,3219749),(903,3252517),(904,127008962543785),(906,3350821),(907,100615448477828),(910,37783101313563761207640132),(911,73753035317191154599231620),(912,3689754181594427990037),(913,216057927548972),(914,77380661434358720699834590),(915,217707194990636),(916,15436906601),(917,222105241501740),(918,224854020571180),(920,1157494381789184064),(921,31434395847454167855718408),(922,29319956398883712532529156),(923,213861052039244),(924,216060075294796),(926,9445881522749270032589),(927,37781330200920812314214404),(932,3350847),(933,1153060607928836256),(935,3219781),(936,3252549),(937,3318085),(939,4686022496006420889647),(941,3252551),(942,3285319),(943,3318087),(945,222657145061452),(946,855784545856987271),(947,217709342736460),(948,73753035317191154599231637),(949,83023128215684),(950,15369429161),(951,58337386136381010359820311),(953,9076798002144061317270),(954,3318097),(956,1112516666679001252),(959,3318111),(962,463924093772226582),(963,4169432591651031146543),(964,2231322579063310783879495375011844),(965,1139543211977121945),(967,8855504625604421525673),(968,56631627014151),(969,1643868844672458756),(971,15301681193),(974,8560329705973257527462),(975,73751042703972542934491174),(977,37783101318059662709833774),(978,508966138500735024),(979,1148518522240204950),(980,22542136057861),(981,9445881518900375175340),(982,76472970819349934694015129),(983,486445391383175204),(995,1148557008704381135),(1014,131956697530473),(1017,1008928926910283980),(1066,633902378470266636124620038356),(1071,9408979007607561068697),(1074,17114325164),(1075,69827377741886),(1076,9003096605238333579428),(1077,67626139820100),(1078,563009333223923780),(1079,3837386676579804168214),(1081,391843406298685460),(1082,572024230469492798),(1083,292756517445337105),(1084,1153061708313116883),(1085,16107995241),(1086,572017629976780822),(1088,9445881522748665798861),(1089,5172633493308612027649046307143830),(1090,9408839395470833500310),(1091,140202162692249),(1092,10268893316),(1093,1112516666678870180),(1094,495453140528439366),(1095,1148557009576755393),(1096,1013430876733325465),(1097,192970331111500),(1098,9408708756992618053774),(1099,1153061709319930076),(1100,140204712886465),(1101,1148557009576796380),(1103,119307280056404),(1104,508967237945262128),(1105,119307280056406),(1106,1819489987478298665),(1107,9076694401208206639236),(1108,968378385771675798),(1109,1035927981732978822),(1110,69827377872990),(1111,1108009217821393049),(1112,572017632124526614),(1113,53332018757652),(1116,567488741648990247),(1117,391848905400328212),(1118,38083524784859270275760150),(1119,42540427911504256962039218507670192297),(1120,3172948079714691497988),(1121,106115355779241),(1122,46734747738132),(1123,105014165512240),(1124,77380144799410672119685280),(1125,5132068673492159736476835082797088),(1126,10268876884),(1127,1153060609002873052),(1129,3579060193706555678737),(1130,3320765255823988736044),(1131,16376307859),(1132,1153054008711561385),(1133,140754468946140),(1135,1153061705292841113),(1137,120960709206169),(1139,1085491219885859022),(1142,132506252427473),(1144,105015844151461),(1145,1153060609002799309),(1146,571992890495336480),(1148,9297843613625530097688),(1149,14429986999),(1150,8892375584755768656008),(1151,468430992873914404),(1153,1013428677844189334),(1154,69825498669118),(1155,1139534415481462938),(1156,4058752127208035393543),(1157,77380587521269540660576461),(1158,7084297404314439647286),(1159,9445881507353825247385),(1160,572019281996005438),(1161,59380540940324),(1162,1044941228033253512),(1163,20605326119331164377508251374140653612),(1165,968374537145335958),(1166,571992890495352870),(1167,33854018585810625662386222),(1168,9445881522749001547998),(1169,2292073234949162710815533139550214),(1170,2140029502323630850052),(1171,623995533130310267332200071364),(1172,4169432591651031081001),(1174,468429892288651341),(1175,16376062100),(1176,348491517758056674844917771386238482727081),(1177,1153060609204166875),(1178,69827377856604),(1179,76473634987712128990462130),(1180,633898146676441616215547707565),(1181,9445818464106941382829),(1182,140204578291884),(1183,4685909891719534927897),(1184,1004420926618452022),(1186,218254266122244),(1187,140750441799847),(1188,1139534415078301760),(1189,1153027619224346784),(1190,131956697178221),(1192,139103523266728),(1194,563017029335531597),(1195,9076653868811292082326),(1196,2056340),(1197,16376062116),(1198,1040433780048076967),(1199,58336574326533675205632049),(1200,125350030385157),(1201,4058752127206357917734),(1202,563009333223923732),(1204,79172421296209),(1205,53332018872340),(1206,53332622876704),(1207,68725987065881),(1208,8194702601689527294289130144604180),(1209,9408965512754617868478),(1210,122602056810528),(1211,108308070047826),(1212,247720521641435143),(1213,81915763957782),(1214,140204713058535),(1215,571992890025566240),(1216,9003002018100078477460),(1217,391851654179504150),(1218,8560320698775009263749),(1219,563017031214735452),(1220,1148555359906676919),(1221,9076770979996205498463),(1222,75566940623001156706558099),(1223,1148553160883421371),(1225,53332153114644),(1226,1148557008569901247),(1227,999917329071923353),(1228,4649007398023202455628),(1229,118211795779737),(1230,1067415241476603952),(1231,9002984003701568995476),(1232,633902378470293669817414828225),(1233,9445818464106941358256),(1234,4058752127208035762198),(1235,1153061705292710033),(1237,572024230469492830),(1238,68725181661204),(1239,74357239914028594649227462),(1240,972895730301067411),(1241,348491518001453015310236189038201998417945),(1242,9408965501208202059959),(1243,79167588868105),(1244,495453140528439334),(1245,2761029),(1246,134155720941736),(1247,9335079445721695920296),(1249,1144046262788087982),(1250,38387490413869084560539692),(1251,436871705521192977),(1252,8781695141208258961583),(1253,972869339471618183),(1254,4685981958661636407358),(1255,140753663172768),(1256,9445746394417134698656),(1257,77380144799408473029337248),(1258,4612194982366663966756),(1260,972865490711134341),(1261,17181450385),(1263,1153054008711504032),(1265,5132068673496292207999954059411588),(1266,1139534413736370321),(1267,1148524020133937318),(1268,9076811516241478590614),(1269,1122437),(1270,15435898921),(1271,1153060609606951141),(1272,9076843046387410083975),(1273,118761551298713),(1274,572025879736934494),(1275,633899657538392573542959300776),(1276,1859748),(1277,15235055764),(1279,131956697014313),(1280,1040432131183132807),(1281,125906027970693),(1282,1108016912255041711),(1283,135252212572310),(1284,1139548706716352662),(1285,127006345191574),(1286,9408852906269715611798),(1287,55313890842610679671480414),(1288,77380144799411771899838671),(1289,4685981960860727042096),(1290,1080943079768596521),(1292,56631627399206),(1293,1139544861982818427),(1295,140200686051478),(1296,9408947495607329104049),(1297,131951059410985),(1299,1139534415213011092),(1300,9076870068535266418886),(1301,391835709717291015),(1302,8855301925678172479529),(1303,138550679445558),(1304,77380661402831873436532908),(1305,138553900974145),(1306,2064449),(1307,3689754181594427990020),(1308,16106987561),(1309,9335137996365948010660),(1310,14942254526617756942340),(1311,16107503721),(1312,9261364533069014925476),(1313,8560158547195238596744),(1314,1153061709319733461),(1315,140204712927445),(1316,4169432557562009690129),(1317,1139537712271253673),(1318,77380587498746590157144165),(1319,8892375605650314944687),(1320,7047444454062500708488),(1321,16376021125),(1322,9445872501802294116512),(1323,1747442840008957956),(1324,4612172464368527310884),(1325,3136320334185749331972),(1326,508960090381459488),(1327,1080994217999442085),(1328,1004420927289540672),(1330,31131979875570177766735876),(1332,1153060608130384040),(1333,9003002018649834406021),(1334,106115355779217),(1335,1787959290313760772),(1336,106114684551231),(1338,34156250045217882449068076),(1339,139103322153086),(1340,1837530776884428881),(1341,3837386691973973729321),(1342,563012082607079492),(1343,563003285440167968),(1344,9261373529272213880982),(1345,69827176046639),(1346,108312969494662),(1347,1139516821416108201),(1349,125358822826131),(1350,3173083187703512612868),(1351,4648863265240792809516),(1352,1148550411030372535),(1353,572019281996046430),(1354,609134207365628273693404889238),(1355,999917878962077719),(1356,3837386693623241170985),(1357,968371786755506323),(1358,74357498236005668105797767),(1360,9408947493957323702462),(1361,53332018855953),(1362,222652782518278),(1363,37480722248671019093557292),(1364,4648867771589467684908),(1367,13221855373),(1369,34088551653395),(1370,1153054010859069623),(1371,53332421550148),(1372,69825498669088),(1373,572010485097603104),(1374,117110270664837),(1375,1153061709319692478),(1376,633902378470248625024578281678),(1377,106115690905654),(1378,125906363555973),(1379,391851654649405465),(1380,1153060609002873059),(1382,508960089911697440),(1383,1148557009375445175),(1384,140204712845505),(1385,1026918033095172228),(1386,1139534415213011077),(1387,9445881516150925017278),(1388,9076798001594171441302),(1389,69822679752751),(1390,391843407506776071),(1393,1067415241476603984),(1394,567488741649006636),(1395,140204713058519),(1396,14429986870),(1397,463901001410486280),(1398,468430989786751023),(1399,572019280922157135),(1400,309515236103133249538357248004),(1401,972895730905170070),(1402,9408965508355497582782),(1403,1148557009576886465),(1404,468396903785209861),(1405,50583642480708),(1406,4132476041012858945552),(1407,3689691127350883926025),(1408,12819292332),(1409,1139544861982818491),(1410,9445881516148374560937),(1411,1139543211977121918),(1412,1148550411231699120),(1414,167679415926828),(1415,4169428057811008667684),(1416,631425591586592153365460287678),(1417,77380661434359821083910369),(1419,9408947495606255362220),(1420,463926292258414633),(1421,3099395315889445421062),(1422,9408979023553701462238),(1423,14967038078),(1425,73752887684684622807072900),(1426,563007134804648013),(1427,1153060609002873019),(1428,38388006931716396070641746),(1429,38387232159441056772317225),(1430,9408979020803647135934),(1431,118209782145156),(1432,1130507972356915350),(1433,468430992672219143),(1435,53332488609824),(1436,563007134804615245),(1437,468430992873758767),(1438,37783064221886989923090448),(1439,508967238012108845),(1440,140203907358865),(1441,1148557009711145153),(1442,9445872513900143394990),(1443,9408974517205159870566),(1444,382828510462550021),(1446,30528771529027799841030148),(1447,4095641094161963606038),(1448,3837386691975785865248),(1449,68725987065921),(1450,16980041876),(1451,77379185420048368298098742),(1452,9408924972111030116527),(1453,1459212464192790532),(1454,1824027674583752780),(1455,1783495277937418316),(1456,1135029716073300092),(1457,105007051849766),(1458,1783455692431409196),(1459,77380661380308928101482672),(1460,486445941273698372),(1461,16980041892),(1462,1343509),(1463,122610177990860),(1464,14967038156),(1465,17114521783),(1466,77380587534781987266298009),(1467,1819489987276906528),(1468,468429892825489444),(1470,563003284902903825),(1471,436895898266763281),(1472,9076798001593969074199),(1473,9297978721614351212598),(1474,17181450256),(1475,68726725247067),(1476,633902378359595187678180262094),(1477,67103352950434537419497510),(1478,8523395679932774531204),(1479,3209981184398831304711),(1480,68725181661209),(1481,2398355982998862823446),(1482,31435871794158843363450912),(1483,1148557009576796373),(1484,130307430326404),(1485,1468220762757849127),(1486,33853944789819434383802372),(1487,277331515718272872864790708293),(1488,68726255427661),(1489,463901001544548359),(1490,2089231806845254059076751080964100),(1491,468430992672694351),(1492,1035911484024725525),(1493,454914145603756037),(1494,131407076188294),(1495,1013431426489106636),(1496,123709890928846),(1497,53332622876737),(1498,122604070322238),(1499,15302197353),(1500,77380144848951916751347888),(1501,1148550411634352305),(1502,8892375604549394137252),(1503,74357129233564152391721113),(1504,139100503253161),(1505,9408979023553499766974),(1506,972865490711093381),(1507,508960090381033489),(1508,118757524643975),(1509,8855513613009849483408),(1510,1035951070872674400),(1511,140203907358880),(1512,122606351818844),(1513,972865490711117959),(1515,3689691126247949647876),(1516,1040433780786299047),(1520,9335178535359664062637),(1521,572019282331623472),(1522,27112513582),(1523,14295646361),(1524,9003096603039176081581),(1525,571992889958408224),(1526,12282159236),(1527,9076770979996407218326),(1528,14295408774),(1529,1157564208629399648),(1531,572019281391935567),(1532,106115624288401),(1533,1035925232349929606),(1534,1153060608667295957),(1535,563003285842878496),(1536,69827377872958),(1537,1035953268822188056),(1538,68725181661252),(1539,75566940623003906559590578),(1540,9076870068535266394247),(1541,990909030103941254),(1542,53332018757657),(1544,8191286718314249896081),(1545,9445881516150320775343),(1546,16980279383),(1547,76473450434700800018350225),(1548,9335083949870810767524),(1549,9445881521099398504670),(1550,76472860084831300852383889),(1551,8302034753247350358097),(1552,9445881514501254799550),(1553,9445881516150522241214),(1554,8523368657784919343254),(1555,1148550409084018841),(1556,972883632652992660),(1558,1153061708313141438),(1559,1153060609002799278),(1560,1153061699789250623),(1562,9335065929974743187604),(1563,8560329707623531487365),(1565,9408879927867479834831),(1566,572025878461554743),(1567,9076798002144061571207),(1568,1080994217999245484),(1569,999917878962151559),(1570,9076838537839242788999),(1571,5132068673496107380244853864013857),(1572,1139543212782297220),(1573,391843406298685448),(1574,4686035998007800373303),(1575,70126220505415531538866201),(1576,74357129229057803783684231),(1578,106114684649625),(1579,35738289045521),(1580,1130525566757953671),(1581,572025879736934462),(1582,1031444175731146949),(1583,184665178586120209),(1585,1139548159779504321),(1586,9076798003793396162695),(1587,4169459613797343305769),(1588,609136020754362200886062203014),(1589,563003285440184388),(1590,83016819294246),(1591,9076798003793396162710),(1593,1139543212245655772),(1594,7932955736241568268438),(1595,1139534415213011140),(1597,117109935079572),(1598,117109935079577),(1599,972885831676248197),(1601,125906363646100),(1602,69825095983126),(1604,423386197419933718),(1605,10268876934),(1606,15369461929),(1607,77681785922458677255782542),(1608,1040435979809603750),(1609,9408911461862038323398),(1610,9408924972660920205478),(1611,38386715538020300621275180),(1612,1040457421293019305),(1613,17114603713),(1614,119859586490514),(1615,9335137998565105508516),(1616,67707742059733873673289876),(1617,8302034750497363517593),(1618,73752924623204367514050724),(1619,75566940623001157109457074),(1621,689133216091668501),(1623,9408852905718818726041),(1624,77075773310486788989911072),(1625,35735805804564),(1626,77380661420846272550281435),(1627,631424986976139899957829845014),(1628,134154579902612),(1631,1148557009375518910),(1632,1044931882184417446),(1634,17593863946245),(1635,631423777755100336306609701014),(1636,572025879535558743),(1637,68725986951193),(1638,6235720156976914792583),(1639,88520685461526),(1641,121510263562405),(1643,60480052568102),(1644,990910679573217413),(1645,15436415081),(1646,83572547723273),(1647,968379483134885942),(1648,9408979023553500029150),(1649,75566940623003356736667826),(1650,140754468577477),(1651,47833453633555),(1655,761192459464155268),(1657,391843405828882440),(1659,77078356151936474907336882),(1660,1153060609002799277),(1661,970583076095590595141503926313),(1662,139103322218702),(1664,8560113501852780404871),(1668,47832447107091),(1671,1747451633954234372),(1672,972895727750684819),(1673,423386197419933721),(1675,11342610565),(1677,117110941753497),(1680,9408852905719624155286),(1681,508963937866604583),(1683,84023517582450822507331602),(1684,999917878961578119),(1686,69826371084375),(1688,38386900045993434027507756),(1689,140204712927415),(1691,1071983720276615337),(1694,1475820599486753849348),(1695,17531416839961858464342022),(1697,12013584516),(1699,4058752127205888016406),(1700,4058752127205888040982),(1701,999917878961954963),(1702,1044931881915957381),(1704,67103352950438941372235908),(1706,4686022496006420889679),(1707,74357498236005668642668679),(1708,8560329705974398263431),(1709,1783478785128718412),(1710,8523595835),(1712,990909030104334469),(1713,563003285440184340),(1714,572025878663061566),(1716,1148550411634647206),(1717,81922005573714),(1723,3837138962656239230993),(1725,9445881521099197178046),(1727,13745371881480),(1729,3210048751038498021398),(1732,14295687321),(1733,28715308994614063085436932),(1735,53330676531248),(1736,572008833883758630),(1737,105009870544944),(1739,135252682399910),(1740,38387232159450402621153321),(1743,968361891083747464),(1745,1044928033423827077),(1747,436884902143983641),(1748,68726725238869),(1749,999917878962077849),(1750,35738289045529),(1751,2023588),(1752,1004372540053184550),(1753,463904850170945558),(1755,34156176249234388490338350),(1756,247715573369307155),(1757,88255422209552704338198532),(1758,572024229798355023),(1759,3837377684775725506565),(1762,69826370871355),(1764,32947065962167475334619174),(1767,143617668984422448746939432964),(1768,423386199433338905),(1770,15053106176229332729888),(1773,13429788191944442781740),(1774,3320765255823988760622),(1775,508967238012370989),(1778,391843405828792327),(1780,62128917159968),(1781,30829748429675369062522886),(1782,1013431976379195575),(1783,1819524072808636460),(1784,67103426606785558249357454),(1785,563017029469773901),(1786,468412297619251205),(1787,74357498236005667501957255),(1788,554003234286264358),(1789,4685981958661636603942),(1791,468430992672546863),(1792,9003096605238333579460),(1794,391835709247488007),(1799,508963938873499696),(1800,9445881521098123124919),(1801,508942496181723153),(1805,35738289045525),(1809,9408979023552627589310),(1812,572025878461669447),(1813,572025877991931983),(1817,31435797989182994966487072),(1820,4058752127206894788649),(1822,9335079445721897246888),(1823,1139527266239447186),(1824,76473561164703732423573598),(1826,184661330094096391),(1829,98530332310453589293457414),(1830,468400752277233669),(1831,633902377325937933076073472041),(1832,508966138500735047),(1833,1148550411634647238),(1834,88255422205017766615908356),(1844,139103321440310),(1847,1837538475210555468),(1850,84122639843460),(1860,76473561133181838197891236),(1861,7305658333200229924999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcdc42e8bed02a1 0xb0c55e80670996 0x47403280010c9a 0x21ec032c06502e2) (w 0x476359833a80cf 0x536644855308a9 0xd6c156878f0c91 0x192119c6710cae)) (q (w 0xb0c000876d0e52 0x15dc207882a848b 0xb0c122814b00ca 0x542032c0670002) (w 0x32641f0838b00a2 0xb0c12280651a6e 0x202a000c44b0002 0x42fd80e900b2))) (q (q (w 0x196000882080b3 0x19435f84bb14d1 0x17ec6cc8bf280cf 0x843f58bcd0ffe) (w 0x2ff2010c0011092 0x19c2d780e98d7e 0x150c22440218042 0x11bc63e84410b6a)) (q (w 0xaac35f84bb01b6 0x8603280210fa2 0x30bc0b7823b01c9 0x8458388251046) (w 0x1afc02c84bb0fce 0x19425d8c7300ca 0xc240c88c1c8043 0x171c5f1869b1446)))) (q (q (q (w 0x226441387e71056 0x318c5fe85990cc6 0x209401080650976 0x3960c4851e80b3) (w 0x19410980591015 0x16645f1882a80b3 0x209c13c8bfd1136 0x12ec010864d0fce)) (q (w 0x11fa0a5c05900ca 0x15e42ae8d2d1b8a 0x171c0f3859f0b3a 0x209c411882b0a4e) (w 0x1640108a3f0fce 0x79e032814b0d6a 0xe94577822b154d 0x9e46968be318ce))) (q (q (w 0x1f9c413882b0b8e 0x52c35a81e70a5e 0x1940108a3f0cfe 0x2a945f2402180b2) (w 0x86010882480b3 0x37bc3b88e1307f1 0x167c2ce87630e72 0x1f420a5c6030c0a)) (q (w 0x1920f3c0650f16 0x82109c7d11292 0x27e4058065013e 0x3ac2058ccf1499) (w 0x3a122c6c30976 0x2f0463180d70086 0x1fe45aa8a87157a 0x208c03284bb048a))))) (q (q (q (q (w 0x27c30982130042 0x348c2ce85308087 0x10c405409f8c02 0x84e226887c8087) (w 0x2442122c3111055 0x209c2e385790426 0x1e2c52382451056 0x156a109c0650086)) (q (w 0x1a6c34f861d089a 0x215c2e3831110fa 0x84c3c58a4710a6 0x84e3e8804300ca) (w 0x276409b80d519dd 0x3560c280ff0c52 0x291c404824588de 0xa5e10980650042))) (q (q (w 0x193414b889b0fc1 0x4ca14bc0650976 0x3fc3b289d90276 0xc2423787f9030a) (w 0x130c60f809e8277 0x6144dc8d2d06f6 0x171c2bc8911074e 0x79409d8245100a)) (q (w 0x200204fc4bb08de 0x27e237809f01aa 0x34fc6db827517c5 0xe9c4dc8d2d06f6) (w 0xc4c18685c70af2 0xa5c04f87d081ab 0x194010821303ce 0x184c3c58c02813f)))) (q (q (q (w 0x1b7204fc065013e 0x2fcc4278a451366 0x2d3c43e413b8002 0x79e0758311158e) (w 0x1934109c4ab0515 0x4ec0f382458ffe 0x8453b813b8002 0x1352145c09f0086)) (q (w 0x2c043fc8abd0a66 0x12ec35f8cf90ff2 0x10c09d828b03ce 0x32ca09dc021013e) (w 0x3ac0e2828b80b2 0x9142938787038b 0x184c53b80011096 0x27c01080430276))) (q (q (w 0x211c5cb8856848b 0x916000864d048a 0x79c0f280d5104d 0x1934056880481ab) (w 0x52c59d8922815b 0x34b44dc824b06f6 0x2b42e383a70af2 0x79c0f2800101aa)) (q (w 0x354109880081ab 0x4ec309824503ce 0x843268043013e 0x12ec16487008087) (w 0x16945f1409f8d7e 0x34fc38c82750e72 0x32e444840d5838e 0x193407a88cd034e)))))) (q (q (q (q (q (w 0x8402180650976 0x52e36183868277 0x115209dc13b0fa1 0x3ac56389a50d2e) (w 0x19340a5880a838f 0x8402180650976 0x9ac48b80f08427 0xc4c06a40f1841e)) (q (w 0x351c0e181c4848b 0x172c0e2429781d6 0x19404f8827052e 0x32ca0e2c0651cd2) (w 0xbac06a42978182 0xde422680f11bf6 0x91206ac5c71a5a 0x2a4c43a84d1061a))) (q (q (w 0x3542b0855b0c3a 0x2424696842d052e 0x7140f380ad0b8e 0x27c29781e50cfe) (w 0x84c010804300ca 0x19404f862f0276 0x8641280210086 0x2a92021cb8f0515)) (q (w 0x5bc6598b7712f2 0xc4462740ad81d6 0x36c01982c081ab 0x1a32078c8910c8e) (w 0x110432680f11732 0x224431f846f01b6 0x1f42078c0650976 0x3c43e8413b82de)))) (q (q (q (w 0x17046728446838b 0x318c34582350c7e 0x12ec32686c30166 0x12ec71e880a8167) (w 0x35453b41e780ca 0x165c0328021038a 0x39a4109c1e700ce 0x72c0fa423580ca)) (q (w 0x9e417f82f917d6 0xae40ca882702de 0x84c0e282350fce 0x79c03380210aa2) (w 0x25c43d48a3c838b 0xaac0ee816f1966 0x1fe4413800f0cbe 0x1f443f38e051176))) (q (q (w 0x71406080d701ba 0x3c4010806703ce 0x3c0c28bd280cf 0x1eb4545844106da) (w 0x194078c46f01b6 0xeb420541c580ce 0x19400081c50f9e 0x86c61741c580ce)) (q (w 0x353402480768397 0xa6c52184f90322 0x72c4ae880b0816 0x842c886bf19f2) (w 0x45c03380650976 0x1dbc4bd41cb838a 0x292c20580b302d6 0x19401080011016))))) (q (q (q (q (w 0x60e581c500ce 0x12ec67c8591117d 0x194010844b0d7e 0x1f420e2c0670167) (w 0x3c6033806501e2 0x10a0e2c1c5104d 0xc3c021c0eb02de 0x32cc1358e1a8397)) (q (w 0x40e280430396 0x365a021c0f101d6 0x10c00241c58cbe 0x7540e240058c9a) (w 0x3840a887f88087 0x1406088bb1966 0x4033802101e2 0x2edc059887a8003))) (q (q (w 0x150c16040018002 0x193411940058d1a 0x2ce1b8854c80cf 0x3c1ce81db09a9) (w 0x35c06e85bb0b7a 0x94c34586350ce6 0x14ac40586c318c6 0x19425d80210002)) (q (w 0x18fc323800481e3 0x11bc06d88910882 0x2ca002c4bb0c9a 0x9e447a40b38362) (w 0x31cc44d88271056 0x1f9c25d864d02de 0x93a0e2c0050fa2 0xaac0ca81ad0362)))) (q (q (q (w 0xd3407083308397 0x3740b78cb3001e 0x72c15c80c101ae 0x31cc51f882704f2) (w 0x7143fc865f0556 0x3c400287e70fa2 0x19425d80010042 0x31740eb8a9c800b)) (q (w 0x18e42118421001e 0x30dc2958c350882 0x3c623780db0b1e 0x20ac3b680d50ff1) (w 0x3c43e8880b00ce 0x69c388814b0a8e 0x142c7809f0dae 0x14ac32680650976))) (q (q (w 0x9fa000c0210002 0xf842f84005961a 0x2cc423382590ad2 0x196c35586ad0c7e) (w 0x15ac49c821c8043 0x18f433b8679149e 0x1aec2ee8bbb1af6 0x3745014065865e)) (q (w 0x107c234845c80cf 0x3c62ef8a28813f 0x373a0a5c38d08cd 0xeac2d441c5836e) (w 0x166c2c386028397 0x15ac02981de83b7 0x1ad456041e78ada 0x8ce000881c8427))))))) (q (q (q (q (q (q (w 0x118440f423581ea 0x18ac318848f02b2 0x147433982351266 0x44074159896a) (w 0xdc0924235901a 0x12d433988da848b 0x94e02982e2849f 0x3842127c6c3049d)) (q (w 0x120c52a425989b6 0x6b419583568517 0x2e44f1429796d6 0x251c16d82d90c6a) (w 0xcac1aa81190542 0xbc15586c3035a 0xbe4f28b5516d6 0x20b4161cd4b1c7d))) (q (q (w 0x38f44df84bb0a1e 0x19fc0aa802f0516 0xa2e05d82330d86 0x185a164cdf90d35) (w 0x3d440f42ed87c2 0x26fc16143318516 0xcc405d828b0852 0x12f41ce833109be)) (q (w 0x93e05d8e3d049e 0xa2e2958bd90ae9 0x2ec127864b005d 0x120c14b8b74805f) (w 0xbe017818f0d86 0xe7205dc65919c1 0x13640ac424f87b2 0xa5e31a8a8082b3)))) (q (q (q (w 0xb0e181830515c9 0xcc626685cd0d3d 0xcde2f483831925 0x5440ea8da301f1) (w 0x2b14680800e8677 0xcec394856f034e 0xbec393433b8aee 0x1384711433f8602)) (q (w 0xdc5a643498cb2 0xd6e5d5811f024a 0x1a2c34686710d95 0xdee0c880a886f3) (w 0x35a21c3c32d1151 0x10fa1d3ce5300a6 0x19441ce8c5d0972 0x198c5da8460875b))) (q (q (w 0x26121fac6350c7e 0x296a201c1b113f6 0x10d421880370032 0x157a205c11f024a) (w 0x1e4409180390076 0x9a41358afc881f 0xa9401c892484d3 0xb4416a8cc50246)) (q (w 0x1fea135cab31726 0x203a216c7fd01ea 0x16b211ac2350006 0xa22220c72d0f2a) (w 0x441744498562 0x13ac1ce444d81ea 0x6760ce8722889f 0x11d61be8a5b0eb2))))) (q (q (q (q (w 0x65c3d7822503e9 0xb4c1528722832f 0x11d42ec8b330f32 0x16bc64f42258006) (w 0x11f644984d288eb 0x21f205dc4e10175 0x16ec2a6447f8622 0xf8c1f48cc68907)) (q (w 0x10c21f4c1670cb2 0xf8c0b144a7882e 0xe320b1c45f04b6 0xc54125425b87b2) (w 0x14341e4840a8957 0x2e6c2ad44b592da 0x12545c344d58aba 0x13f6250896489f3))) (q (q (w 0x1472282c4e113d1 0x40448145098766 0x13d4233450f88da 0xaac3278cf68a53) (w 0x31406686da8a63 0x128433289868a67 0x14062c085008a73 0xd761ab88f106b9)) (q (w 0xbf4182875711a9 0x24224ec4b1093a 0x30fa29ec4e7030a 0x24c4649455389b2) (w 0x164431e86770cf2 0x15be35c8c1b0bba 0xe0c324848d0739 0xaac50145878a56)))) (q (q (q (w 0x1b8421182f28b2f 0x167e33b8ca68b3b 0x169670785cd1159 0xaac50f804f13cd) (w 0x24d46aa849c8b53 0x2e5224ec59b0cca 0x218a2d5c5271bfe 0x14322dac0f50942)) (q (w 0xe0c07845c1894a 0x15162d8854481e3 0x3a2e7c279161d 0x93a2ebc10b0222) (w 0x147429084b30972 0xf841f2845e8bcf 0x135e26b85028bdf 0x17ee32e8383135d))) (q (q (w 0x2c6a25cc4b91191 0xf241fd460d8186 0xb421fdc50d0a0e 0xa24363460f917a) (w 0x18e626c8c6e8c33 0x195421180d70885 0x19162718d508847 0x1432368c6b916cd)) (q (w 0x118a36bc4a10856 0x19ac4d5446381f6 0x1d643ad873916be 0x1ba6085800e8dcb) (w 0x23b22ebc5d71719 0x147628e852309b2 0x2eba026c3e30099 0x11a428e89d30972)))))) (q (q (q (q (q (w 0x12e6362818b07c7 0xd5228ec2a50389 0x9ec6bb44498892 0x1924246867c8a47) (w 0x197407846eb85e6 0x31742d88e0081e3 0x110c535876a8ddf 0xeb425986390aa6)) (q (w 0x1974328841f0bf6 0x44c33084668967 0x1be63308bbe8de7 0x1c0672983a70715) (w 0x189c20b81c505a5 0x1c2635d8c1a8e0f 0xf741ec88790d1d 0x1c66188869a87bb))) (q (q (w 0x46238dcb331745 0x265435441198d82 0x19644d046a98cb2 0x1c84218473b8d6e) (w 0x1adc3544721885e 0x191c16b84668d53 0x84e270821285af 0x13c43a6c6591639)) (q (w 0x163407847578bc6 0x346068869c81e3 0x1d960668a5b085d 0x185430d86bb0be9) (w 0x1dbe32c8b168beb 0xb7a3bbc3891849 0xace33082b3021a 0x2a6a3bec36b16e1)))) (q (q (q (w 0x89c29f41418282 0x235418083188a7f 0x1a7445682491aba 0x1a763b187470cca) (w 0x9ac3c0c2230699 0x2e223c3c17d0622 0xdc44c0478b8cee 0x1aec56b478f8ca2)) (q (w 0x1e6e35988808f23 0xb223d6c11118a1 0x1ec618887af8b8e 0xdca3d9c25d0be5) (w 0xd9a1dec02d077a 0x6b438f43678032 0xb8a38fc6530a56 0x7644e4825d84ba))) (q (q (w 0x2f449747b78cbe 0x2e450540bd8ca6 0x2f432482f1125e 0x194c155852b0cbe) (w 0xb0406b871e817b 0xaac0ec821d035a 0x2e05e800b0ca6 0x2c15580b905bd)) (q (w 0x6b4160400b8cbe 0x4243db471f8ca6 0x2f4005871f043a 0x1da4501400b8556) (w 0x3a05ec6530362 0x2f4453857103ba 0x2c155852b0cbe 0x42636b88d4817b))))) (q (q (q (q (w 0xe723e0c65317d1 0x19242108c5d0a8a 0xe2c02882e305e2 0x87432982ab0ad2) (w 0x2f42958a4f0f82 0x3a1c5c5df0cbe 0x15160ee84218362 0x15142b4c985001d)) (q (w 0xe2c2b8854583ba 0x197c05e852b0016 0x3c0d885688717 0x14ac2a2856c8ad3) (w 0x151632f80bd0016 0x6b438f84370a95 0x270c35183390c92 0x1e7402887b705c6))) (q (q (w 0xaac295856903ba 0x197c05e800b0ca6 0x2f62a2838b0a8a 0xe2e32f83891bed) (w 0x3c0188a850581 0x10842a540318ca6 0x2c32982ab0062 0x2e29580bd0716)) (q (w 0x16fc2dd83390cf9 0x24da018c39905e2 0xdbc24140bd884a 0xbc632981b1073a) (w 0x197c1598a53114d 0x2c2b286530556 0xaac1968c908717 0x1086001881e8733)))) (q (q (q (w 0x20741c5800b0aee 0xb8c02887168717 0xaac0d881ad1602 0x120e0008a34886f) (w 0x15322a2c81f0716 0x15144054437886e 0xe6600585650732 0x2cc24583bf0739)) (q (w 0x10da245c6530f1e 0x31d42c3836b0062 0x122c007810d0dc2 0xe0c20f8bf10c92) (w 0x15941c583990712 0x194c155852b0cbe 0x13d433e40318016 0x107c1b58447097e))) (q (q (w 0x119c2468b6f091a 0xc408686e10b3a 0x14ac155841f0c92 0x1eca1c5c6530cbe) (w 0x15d463a83e50d42 0x197c08a81dd08ce 0x3c06b838a8733 0x107c324839900ce)) (q (w 0x194c155852b0cbe 0xe2e018800b0b1a 0x87414581d904b9 0x97601882ab0cbe) (w 0xe6632980d7125d 0x197c10e8a050515 0x3292145c0310556 0xa1a1f2c653035a)))))))) (q (q (q (q (q (q (q (w 0x15d421bc5f30672 0x1634155865f03ba 0x86c1cb80310016 0x14ac1b583e50516) (w 0xa2c501800e8517 0x10da145c3990556 0x97221bc2ab0436 0x7742ba8437021e)) (q (w 0x197c14580dd001e 0xe64018800b0b1a 0x14ac1b583e5072e 0xcac0d6895a821f) (w 0x329c1ce428b8ca6 0x300440d85e90d46 0xc242e282351032 0xe742cf87b2846b))) (q (q (w 0x41818862886f 0x30044144447908a 0x440f4447888e 0x10dc2f484470917) (w 0xaac184828b046a 0x43c2c685770ca6 0x197c0ee85750b8a 0x2c1c580310a56)) (q (w 0x2802087c2ab050e 0x3742cb41038206 0x43e1cc810f001e 0x8d6155828b050d) (w 0x3a143c28b1415 0xa1c05c838b94a6 0x194c1558557046a 0x2b14081800e8173)))) (q (q (q (w 0x207a081c0d30556 0x2e440542358226 0x40c4974287946a 0x8d660a82348207) (w 0xe663e980f50fa9 0x8d6143810f0469 0x40a21bc4211039 0x33941f241038ca6)) (q (w 0x144426f825d073a 0x192423384770cea 0x10dc05e84271362 0xc408782350206) (w 0x194c143800b0aee 0x97632f852b0556 0x7742ba87b305c5 0x10dc05e82f1001e))) (q (q (w 0x1634018810f046a 0x194c143800b0aee 0x97432f852b0556 0x194c0d68e88888f) (w 0x1a1c28a868c891b 0x12fc2de8b00897f 0x18fc155856305c6 0x137c22f865f08ce)) (q (w 0xa1c11a8437088e 0x15dc0188653021e 0x285451645118016 0x29228accdd03f2) (w 0x1f9a200c08d0802 0xa401184010a2a 0x6c42de82c1053e 0x7640ee800f097e))))) (q (q (q (q (w 0x18fc2888575036a 0x10dc26f846708be 0x43c05c82350206 0x15dc2c6858f0062) (w 0xaac32982870016 0x111c12e865f0a56 0xa5c26088da8047 0xe5c01186cb08ee)) (q (w 0x40c21b80bd088e 0xc408780b9046a 0xa1c00585770b1a 0x197c29582ab0ca6) (w 0x15d435282e28047 0x13c4178800f03ba 0x43c11a8437017a 0xa1c00585770062))) (q (q (w 0x197c29582ab0ca6 0x1c7a014c02304ba 0x1f1c19c82f101be 0xa422f84770692) (w 0x10dc05e825d0046 0x43c14382350206 0x194c00585770062 0x2e295865f0556)) (q (w 0x8e01d80391305 0xa60c586c30e95 0x2512018c18306a5 0x11d201cc7a91456) (w 0xee2d78e0119a6 0xaf205cc6211239 0xae432981b11a86 0x37e3288c06817b)))) (q (q (q (w 0x10d2081c6590a09 0x924456410f8eca 0x1aec37641d990ce 0x97632a88d6846b) (w 0x502143c4e31bd9 0x194c0594141856a 0xa7e06e84028167 0xe1a12cc67704b1)) (q (w 0x10942a942b58226 0xe1e213846285c7 0x1b9a1eec4f107b9 0x1adc58244018d66) (w 0x19632d80648807 0x38e21f4c4f707d1 0x1b144e744478b06 0x65e2be819688c7))) (q (q (w 0x2e4a23ac64f1625 0x160411744bf861e 0x12762c2849c845f 0x103a134c26904e5) (w 0x5dc14042738af6 0xcac4618cc08503 0x10e0ea8043064a 0x315a192c4131809)) (q (w 0x2e7c57d440f84ee 0x104c1c884991b52 0x15b412681e68723 0x19dc65a41e78c2a) (w 0x37cc39044f78d72 0xe4429a8afa8a0b 0xe4600184991b52 0x15b224ccb290e41)))))) (q (q (q (q (q (w 0x195c31e893d049a 0x13dc476893a8a23 0x145635c85770bba 0x10141b980270419) (w 0x16cc11f81a30c36 0x145466d87290522 0x7da0d1c6b90aee 0xc0d186b909d2)) (q (w 0x2d6449e423f8852 0x15bc60d86ad176e 0x1ab228ac6b90bba 0x68c27486b910ca) (w 0x219229ac0030852 0x151600184290346 0x145439481a719b5 0xc27484290346))) (q (q (w 0x182400482068aa7 0x222c2a38373004e 0x28c431586370aa6 0x8fc35c85770a8a) (w 0x13a428a872919b6 0x179400184290346 0x61423942078a6a 0x1014225851f0a32)) (q (w 0x10a427482070d72 0xee40d38548847f 0x1ca410385b1047e 0x68c274851519b6) (w 0x68e00185770852 0x28fc43d87110c5d 0x20a20d1c0030346 0x68c1af80f5064a)))) (q (q (q (w 0x28fc4bb87108347 0x20a4257862f10f6 0x81e209800301ea 0x1fe211fc0f51051) (w 0x133c1ca43258016 0x1262068c7a101a2 0x81c2fb8391095e 0x20ac71586651be6)) (q (w 0x3d400188290346 0x39bc06841a38826 0x34086814a81a3 0xf2c378400d8cc2) (w 0x140c4e282490bf2 0x1ee20a5c867115a 0x414007420782ea 0x126606c82b888e7))) (q (q (w 0x133e32c84e1187d 0x6c40d383b103cd 0x3804434852b0cba 0x4820f3c6530b1a) (w 0x2742090c061019a 0x19121d8c4e30a12 0x6144ec81370092 0x1426080850f08da)) (q (w 0x145607a80011065 0x20fa28cc48108f9 0xf3471445158a2a 0xf2c1e488ac8a6b) (w 0x14861ee85208797 0x1ec22a2c5eb1279 0x284a2a9c581037e 0x6fc43745578b02))))) (q (q (q (q (w 0x22c22b2c5830ac7 0x3ac0e384cb0ab2 0x8e01b8022838f 0x251436f8d5b014d) (w 0x2cac1bb8b8a814f 0x36406988a68ad3 0x138c694456f8556 0x246a2b8c46d026e)) (q (w 0x128c41b457d8556 0x3ec2138a0c8b0f 0x2a946dc459788da 0x5bc3d48b770db6) (w 0x9fc19882808b3b 0x2a94397812500be 0x2b6c5f286d90db6 0x39c07188f5120a))) (q (q (w 0x5f43c382f905fe 0x1e1c073859d0622 0xcc62bd8b688503 0xe5464b87051a4d) (w 0x16763138415082e 0x167e08f87030249 0x13141ca8a790b81 0x141a262cdd50992)) (q (w 0x132c24a8487028a 0x76626581d8828b 0x295a243c3350f21 0x5f453f45b38e6e) (w 0x16f60a481228b77 0x9622e0c64b17c1 0x44c01042598d7a 0x177e33886cc8043)))) (q (q (q (w 0x1a022f9c4cb16a5 0x186e2528503074a 0x188c1698b810abd 0x1b62322c6270822) (w 0x741b4467d861e 0x29e457d84810d43 0xc0419f872d0ea2 0x9bc56685070a1a)) (q (w 0x8d611a8700867f 0x5360a681c71911 0x1e8a0e3c5b10c29 0x8dc1e146a3898e) (w 0x6fc2c18568846f 0x11c0f143c38622 0x15a61cd878a83c7 0x32820f4c0eb03d1))) (q (q (w 0x2f145e488891cea 0x5d43ea87bd08e2 0x10a4283816b02e2 0x2420bac83b0946) (w 0x2841db840907b6 0x24604480690152 0xb82054c8cf14d1 0xd6a07ccac501f2)) (q (w 0x32fc41f42e182de 0xf6e1e6855a876f 0xc440df80b90d35 0x1a9600088288173) (w 0x1b0e19381ad0571 0x1f022d9c01d0b65 0xd62365c52b0b1a 0x19dc35542938526))))))) (q (q (q (q (q (q (w 0x1afc48546df8cae 0x1b9e318892e8dc3 0xf4c46a82e90ba9 0x204a174c8670d36) (w 0x4143bb46ed8016 0x1476153851c8e03 0x10d22b4c4eb0ad1 0x29bc5af41cb8396)) (q (w 0x407a88348e07 0x119c2088d628e23 0x1c8629a84548e2f 0x1cd239bc3ab1739) (w 0x39c6c547358186 0x105c20a80190742 0x25b408f850d024a 0x128c065896b181a))) (q (q (w 0xf24286474b82e2 0xd6e59b835a8ea3 0xae23b2c6d707f5 0x1dde57b889914be) (w 0x15dc3f680430c25 0x184e27986f28087 0x27da0fbc4e103ed 0x68c41c44498892)) (q (w 0xa741bd4787908a 0x209c3628ab4853b 0xc1928bb686f7 0x23ec162881f0392) (w 0xc19d8cda8393 0x3fc0e488fb103e 0x362440e41c9904e 0x23ec40f41c98392)))) (q (q (q (w 0x5c428384cb0677 0x11223c5c8210fa2 0x20ac32d8cbf0806 0x100e360832d0f16) (w 0x124436083c70151 0x19444c040a98806 0x100e4ba8a90878f 0x23ec4b784cb103d)) (q (w 0x5c425484031056 0x7243e880a91052 0x2a61bd88271042 0x51449a861b0295) (w 0x12a4332830505fa 0x52e0d58498828b 0x2fea0d5ca7110cd 0x7261aa88d91776))) (q (q (w 0xd6a201c44d1075 0xeac1b3435b8946 0xe721b3c91311fe 0x136c36f444986de) (w 0x1b7e180872c89b7 0xfa396c59f0989 0x35c160403f865a 0x166c38e42c1855e)) (q (w 0xb4428e82d48e3b 0x1e2e2f48c208a3b 0x2e32239c4731719 0x2bca239c47301f6) (w 0x12dc346478f8202 0xc0c40746738ce6 0x17a427889208f3b 0x1ec6313891c8f43))))) (q (q (q (q (w 0xb4428e85a307a1 0x43e5eb810e85a3 0x223a1adc17106b5 0x6d464a47b38dba) (w 0x1f0e2ff81f88f6f 0x173a3e5c41318d5 0xc2c33e45cf837e 0x10fe62e843e8cfb)) (q (w 0x13c434783e11241 0x404614468f8cb2 0x1f9629b84348fc7 0x1fa64338c970d39) (w 0x1fae1e584cd0a05 0x1eaa370c4050dc1 0x60409847ab89ea 0x125624a85068263))) (q (q (w 0x1bba3f7c62d1481 0x127441846ef8ca2 0x1fd60738e448fe3 0x484030801f0e65) (w 0xb945418ddc8243 0x30046aa86030cce 0x199e33283a3115a 0x195c35885df0d59)) (q (w 0x19e415686488bbf 0x107c328843e8c93 0x196456c473388d2 0x1b7e17d86de905b) (w 0x23d2428c4f51b55 0x7a46a3486384ee 0x12c449a41e9837e 0xb3c3128a7a8963)))) (q (q (q (w 0x1a9c1a886b090df 0x21c60c68bce86a3 0x196433b84eb0d4d 0x2b546248c768d4f) (w 0xbc3fc40e981d2 0xc5c40588291042 0x18e462e402f8626 0x107c2348c7707be)) (q (w 0x21fe005803c90eb 0xafa373c6e70df1 0x220631586f98c76 0x2302290c4e10a41) (w 0x189c20b82d30e36 0x21be0df886e8e37 0x119a445c3d913a1 0x1b044e748918202))) (q (q (w 0x227615182be9127 0x118a453c1ad0a99 0xcd446c44638316 0x14412948a98d76) (w 0x3ac2c181e880a3 0x94e31b8aa083d3 0xb6231bc61b0d39 0x2cbc191469d8516)) (q (w 0x22c606180a68647 0xe601c80c30b3d 0x199a0a2c4cb0289 0x1ae4611459f8f46) (w 0x114407583188f47 0x247c06884190e92 0xc66263849481a3 0x2cfa20cc6e506f9)))))) (q (q (q (q (q (w 0x101c072427584ea 0x1ae4308839c81cb 0x12562c685dd09ee 0x18460348105025d) (w 0x1c8c30e875909a9 0x59a125c24b0d36 0x33451b46e5809a 0x33621784310742)) (q (w 0xe8621a83a10815 0x141611f84130a09 0x14fa3a4c0c1057d 0x12f4479453f8456) (w 0x22d60c08090897b 0xe8c6e283131a61 0xc042e38c5b13ea 0x1db43f343138cca))) (q (q (w 0x38c07386ce8edb 0x22ee5c187fa916f 0x21122c3c4a90b0d 0x2ef245ec83901ea) (w 0x1302224c39d0892 0x2da1cdc3970736 0x2a0c4bf40b78922 0x2df418c83950dbe)) (q (w 0x1f8a0bfc66502fe 0x2fba18cc0db08d6 0x41409a804909fe 0x1f8a09ac46b01b6) (w 0x2d0c3bb46df81b2 0x8343f348bf8c9e 0x207c45186de841b 0x234632782bc9193)))) (q (q (q (w 0x232400788a31a21 0xc8a464c183103e 0xefc57b428b8516 0x1f9a1dfc64f1132) (w 0x63c2b841a7834e 0x207c46481051042 0x6ac04c87c8831f 0x1a425485070a06)) (q (w 0x322c3f1409984c2 0x1b7c00740998132 0x344404c84c31a52 0x1b1c2fb8b3c8133) (w 0x20ac56d8223170a 0x13ec1a28079012e 0xaf204bc9eb0cfe 0x13fc23386310c8e))) (q (q (w 0x12441581ab0986 0x2640968129012e 0x208a04bc18304c2 0x3c06981b9017a) (w 0x288c413806900de 0x25c0c18bcf0952 0x1be0c7881f0fce 0x25e0ca80d30571)) (q (w 0xf2c4b483050de1 0x20ac28188ad013a 0x4b422f88510986 0x1e402484a90572) (w 0x3a04cc9eb0202 0x27ac04c8069012e 0x7e45758195036e 0x63c40f806f03f6))))) (q (q (q (q (w 0xdca037c7e700ae 0x152c2d880270632 0x27b4329852b10d2 0x162c41385770f2e) (w 0x34c15782be812f 0x25e04b87e68133 0xabc21386eb017d 0x27c403c800f10e2)) (q (w 0x27b4329852b0cba 0x209c04b80250f2e 0x207c03785770b16 0x1fe2012c67f0fce) (w 0x94574406f8152 0x1fa458f4025903e 0x10543408ba70456 0x10c4215861f0c46))) (q (q (w 0x207426185030182 0x12a440f8cdb104a 0x167203cc18f01b6 0x8ac2188b1f0796) (w 0x130c2818965074a 0x7742be40978182 0x36400787f9020a 0x1e4466809701a6)) (q (w 0x63c254881f022e 0x19842b7871680f3 0x322c3fc81050182 0x167204bc18f103e) (w 0x29ec41240bd8fd6 0x196423383770712 0x188c20881051056 0x45c05e800f0862)))) (q (q (q (w 0x8ac21a83ab103e 0x2f60c789650862 0x28e44f686531c01 0x10d41af80bd0f2e) (w 0x30404b89650b32 0x63c25480d301b2 0x2441a78166812f 0x25c46640bd8112)) (q (w 0x13ba03cc7e700f2 0x60c6cf409792d2 0x207c0128079017f 0x25c55187b8804b) (w 0x9441481831126 0x63405e4079831e 0x34c15788d0817b 0x6ae0d884988253))) (q (q (w 0x2f404083b30fe5 0x10a427d81010112 0x6ac007861100d2 0x276c0c688930252) (w 0x63c012882900f2 0x15043464081903e 0xab417a82f30576 0x29b40b0845708b6)) (q (w 0x24404480bd069e 0x41403481370c9e 0x224c09481ab001e 0x13ec4ed8081031a) (w 0x207c0128829031e 0x634048408180f2 0xac528821c817b 0x3c4f5814b0932))))))))) (q (q (q (q (q (q (q (q (w 0x25445368353017a 0x4a40c784fb0102 0x20a403c818d1126 0x27ac05f402b804a) (w 0xac09a881c80f3 0x1e4007402b903e 0x4a440f802b1916 0x31ba012c0251052)) (q (w 0x49c1cd839d0fe6 0xcf442f8899077e 0xae32c8d1b05ce 0x1e607d810502a5) (w 0x6840ff832906a5 0x1e603c812f0572 0x196432485670a59 0x152040c679055a))) (q (q (w 0x190c22c8d5904be 0x19e432c86b10102 0xab415d81fd0402 0xe141c485f080ab) (w 0x1ac402a863108ce 0xa0c646867909ea 0xcd432c83531186 0x3c082806d026e)) (q (w 0x15603c80d901a6 0x5ac03cc0970a19 0x12a402a8081831a 0x309c27d802b1052) (w 0xae40f8025031e 0x296a02ac0d91a2d 0x2c946de803512c2 0x3c21884350cca)))) (q (q (q (w 0x23344158823104a 0x164c15c80c101a6 0xac02a88fd0b22 0x1560c780250952) (w 0x15405ec1a118a9 0x315202ac0250536 0xa6c02a8577122a 0x193c0cc4055804a)) (q (w 0x15601280551052 0x34c14d80bd0571 0x154039806d001e 0x4146664055804a) (w 0x2f60948d17001e 0x346c05fc4a31039 0x242040c08101f7 0x81c03c40918532))) (q (q (w 0x2f406c800f0122 0x3ec27d81290102 0x1e4363846480f3 0x94015805509f6) (w 0x281a012c18f103e 0x6c0f9402b820e 0x1563e5823e8037 0x3c03cc47117a5)) (q (w 0x359444f40818896 0x20421489f31056 0xc240a58025055e 0x20a462a818306a6) (w 0x2b4c0408be70002 0x20615c80250306 0x942258d1b0379 0x3c00080788123))))) (q (q (q (q (w 0xd5c15682890d8e 0x6b436182bd18aa 0x112c0c180810ca6 0x1e604882b9004a) (w 0x1e412e80f71941 0x1e6012844b0306 0x195400089bd0c31 0x315409c835708e2)) (q (w 0x52c0d589eb064e 0x94225818300f2 0x161c0dc40798122 0x2064178831106a) (w 0x209c05ec8a90fcd 0x2f3a07bc0030b12 0x3dc41a80fb8306 0x3ec42940f7804a))) (q (q (w 0x2443f640f781ee 0x3dc2fb80810006 0x20a45f381eb004a 0x3de15e865311a2) (w 0x49e3bb89951785 0x187c248894d0d01 0xc0408cb71816 0x3f400781ab13fe)) (q (w 0x940a1889501c2 0x49c41482af0c8e 0x256427f89730c66 0x8b415082510fce) (w 0x2fe407d81eb0122 0xc407b82ad0572 0x8b45e54081866a 0x24419a803117f2)))) (q (q (q (w 0x3dc15682b903d6 0x20d2018c08101f6 0x112c0d187870fe2 0x20a403c86530103) (w 0x944688be7057a 0x20441440918062 0x60c01880250782 0x3de23789f28103)) (q (w 0x3f40478c8f17a5 0x6b4361800f043a 0xab41ae82af0356 0x2040c182b90122) (w 0xc403c818301ee 0x118c01880788103 0x68c40e40318102 0x2062c5800280f3))) (q (q (w 0x8a4165408f8152 0xc5c2cf40918d7a 0x3bc62d84ab09a2 0x171c2bf86651356) (w 0x3ee2c1800281ef 0xc207ec57f0005 0x35ac0184127919a 0x960128413047e)) (q (w 0x49a018c06d0fcd 0x8243f34025804a 0x49e04b850a80db 0x13c419b863d0e11) (w 0x4d627a84868253 0x15b41bb81b51b05 0x1eda0a5c0eb0ad6 0x2b1c16a815386ee)))))) (q (q (q (q (q (w 0x3ac0a582530612 0x34f20a5c6570bba 0x47c09280e301ce 0x58614a823881c7) (w 0x11020c6c3d30de1 0x193c529418f874a 0x5bc3eb41998556 0x68c3dd41ab82ee)) (q (w 0xaf406d81730f7a 0x1a402382df0c56 0x14f428480ff0556 0x13ec0d188a280d3) (w 0x4bc09b88cd02e7 0x1a607f816b00d2 0x18a423781731039 0x5dc41080691916))) (q (q (w 0x2cbc0a840698276 0x112c43f87e70332 0x3c56a88208277 0x12f20a8c41f187e) (w 0x19c439e41738d7e 0x1ff4000842c8333 0x7763f7868c837b 0x7ae32c81010a51)) (q (w 0xb020fdc0250fa1 0x13cc62141fd8caa 0x80631d82d683ff 0xa72103c6590ad1) (w 0xe5c3774209880e 0x8b632b87a08453 0x99211ccdf3047d 0x192c01d4251804a)))) (q (q (q (w 0x94e338873a8077 0x24a2006c4270019 0x1ae40fb425f8b02 0x99629c823e83ef) (w 0x11d2144c6590f55 0xe4411f429d8d6a 0xb2e32786728543 0x1f9a139c52704e5)) (q (w 0xa3c3f3428d851a 0xa4614887e6851f 0x1f9a0d0c1a10fcd 0xa643f342838506) (w 0xa6e14d87e68533 0x1f9a16bc5930fcd 0x16443f342e78b1e 0xa1614287e685e7))) (q (q (w 0x1f9a03ac0750fcd 0x1c43f3407380e6 0x1ae03587e680e3 0x1f9a0d2c1a50fcd) (w 0x73c3f341cd839a 0x7460e887e6839f 0x1f9a0ebc1d70fcd 0x6a43f341d583aa)) (q (w 0x74e0e987e68353 0x1f9a102c2050fcd 0x82c3f342038406 0x77e0f281de8417) (w 0x6ca0f0c1e503c1 0x79403d41b383ca 0x796065835a80f7 0xf4217ac1950e91))))) (q (q (q (q (w 0x69c2a543198b32 0x9540ef43298ca6 0xcf616b832884ab 0x121a7c6510a99) (w 0x24d44cc40059506 0xf3c068435789f2 0x332449f861b013a 0x132c6268d6503b2)) (q (w 0x169c258409d8cca 0xa3c03880aa81a3 0x77c17940ab80fe 0x177431e856b0aea) (w 0x17ac2ef41d99836 0x129c36d43438686 0xa1410e435b8a66 0x134448435d8522))) (q (q (w 0x13d444181670c7e 0xe460ea89e6870b 0xe5e2d8836b0a91 0x1aaa044c08903c1) (w 0x3a1d9c6ad0a8a 0xc2458843bf8062 0x18945b18af48783 0x6fc71c8a7b0b8a)) (q (w 0x1aec14d88de8797 0x14ac0d48984880f 0xcbc19141a985ce 0x10561b8899e8647) (w 0x2732216c6e508bd 0x266a22bc9110daa 0x36c41e1445986e2 0x69415c43c3837e)))) (q (q (q (w 0x2fba232c0d908b7 0x24ba022c0450092 0x69c15f40498caa 0x11c632a8a8b055e) (w 0x1b2226c44d1099 0x87223ac20d1156 0xce415882d9039a 0xa4410641cd8f4e)) (q (w 0x121e0d38c828563 0x82e0ea82f30415 0x114622983cd08a1 0x213c40881351091) (w 0x2b4420141359096 0xbb61ec82ec8933 0x1b4a1eccbb908cd 0x1e640b58cc512f2))) (q (q (w 0xc2451085d906b2 0x17141e78249054e 0x15946a482d305aa 0xb6a124c1bf0bee) (w 0xcbc15585a90392 0x213457384028393 0x12ae3278198879f 0xe34416847708bd)) (q (w 0x12f61628b56871b 0x11c10e81a10419 0x1141014047839e 0x1a245a281cf0876) (w 0x37432082ad001e 0x7f46d782b90576 0xf62022c29b0c9a 0x74437f43d985da))))))) (q (q (q (q (q (q (w 0x193c34341d185e6 0x193411687b289df 0x13c60df8962845b 0x1b9a27fc4df1421) (w 0xa440645298ade 0x14f65648a3a8a73 0x15062d7800b03cd 0x151616b81a70a91)) (q (w 0x196427084cf18d1 0x1b4449d85108a93 0xee428f45118bba 0x147e0c889a68773) (w 0x1fba149c1910525 0x6be2df81af06de 0x2fc42f3895906a1 0x27c2a484cf07c2))) (q (q (w 0x138432c841f08d2 0x1ab41f0854886a3 0x138420f8469013e 0x15362228bae86df) (w 0xe722b2cbf10886 0x348226dc78b09b6 0xddc2e280e110f2 0x6fc72784f105aa)) (q (w 0x73c03b456789c2 0x11e02382048ad3 0x7642ba804f1a41 0x18f42ee88790cae) (w 0x185a027c4e11836 0xe0c1ce84050b72 0x144690404f809e 0x16540d7800f022a)))) (q (q (q (w 0x19040fb85b90bea 0x26d4609800d0c7e 0xe74202865b09c2 0x3612c832f0f46) (w 0xcaa044c08b0111 0xa6c1aa895b0342 0x19bc62f87b4835f 0x256a0ecc7cd0ff6)) (q (w 0x34c49741f78342 0x13d41a0888284b3 0x1441c6432b8cb6 0x262422f864707c2) (w 0x196c27a834108c2 0x74c08a857c880b 0x15ae32781f6822b 0x74c529876b0579))) (q (q (w 0x15ac0e6833905b6 0x1fe432d82ab0c9e 0x18bc21b41cd8d9a 0x13d41a08020886f) (w 0x10dc3fc81cd0043 0xa3c45a800e839b 0x4bc43280d901a6 0x2c7c08081811106)) (q (w 0x193c13e87b900ea 0x196441386910ce2 0x28d43178003103e 0x34e410880b103a) (w 0x34c21bc74b0fa1 0xf3444640d3839a 0x377c1d7844111aa 0xc3c35885c50c02))))) (q (q (q (q (w 0x11ec26183090616 0x34e069881c839b 0x18fc62c8bad08b9 0xebe32c86ab0d5a) (w 0x207a069c0d31041 0x28d4001845d95ce 0x69c15c457181a6 0x16641af85448aeb)) (q (w 0x117607a845c8a8b 0x30427e85450869 0x117441484a10aea 0x207406985710e52) (w 0x1d2c3fb40d39016 0x34e069882088bb 0x1ad410983dd121d 0x1516699882887bb))) (q (q (w 0xc6a1eec46d07b9 0xf744144215842a 0x18fc0268d208637 0x1964270888302ce) (w 0x202c181831a87bb 0x208c11e82e08637 0x226c14e83c50922 0x1f4432c82130c9e)) (q (w 0x202c40f831b146a 0xa7640e80d30346 0x21644b808519f9 0x1d5c2db8cfd0d15) (w 0xbbc48342e18d72 0xb842f2839d043a 0xd2405d875702e6 0x5ce57388288177)))) (q (q (q (w 0x28d214ec303053a 0xa7440f42e18cfe 0x225a069c0d30346 0x1ae4042429d99fa) (w 0x34c40e40858cb2 0x4041c240d39016 0x34c32c8183066a 0xbbe56887de8307)) (q (w 0xad408986410809 0x60c23b80d30ff2 0xe1621b88208637 0x101c0c1c1830636) (w 0x13d41d7431b81a6 0x1aec18d8477066a 0x34a0c1c0d30306 0x60e40e81831936))) (q (q (w 0xc6e0c1862f0841 0x1fe203cc079103d 0x6bc0b580571896 0x69c3298bcf041a) (w 0xc2bb87290fa2 0xc6c14d86bb103e 0x207406980250306 0x1a4439884bc81a7)) (q (w 0x1b3401041838bee 0x1e9c5298b2e8043 0x6be32782ab0ad6 0x1f6a158c1a10561) (w 0xbec19f431b8e96 0x2b8c1bc433f8942 0x1244249899907a6 0x19642948cae875f)))))) (q (q (q (q (q (w 0x1d2c40343c589c2 0x4c0ab43d3909a 0x2e92009c12501c6 0x30c06482bf0546) (w 0xbfc17c80130182 0x11d2009c17704de 0xe72029c06d00a6 0x1aa432582070332)) (q (w 0x1bf41c9406d8d6e 0x55e2528a5c81c7 0x1432103c1711bd1 0xa8e566850b075e) (w 0xcdc1c1864303d5 0xe4e11f881e83d7 0x18f4288833711cd 0x13dc35c84e11836))) (q (q (w 0x66427584c0875f 0x1adc3258253111e 0x1a9c094839c8333 0x1fe2094c5dd0d76) (w 0x1da415c4405835e 0x10144144407834e 0x10de181880a880b 0x1012249c3031021)) (q (w 0xd7c4364405886e 0x194c2a3854b0b32 0x12f629581a7094b 0x1acc25586a70739) (w 0xab415f44c18eae 0x194c0e88769043a 0xbcc29586cb034e 0x14ac17384068a53)))) (q (q (q (w 0x40465544078c9e 0x2b341e481650902 0x5dc5d980750a1a 0x209c13e80bf0f72) (w 0x101c43d864f0ce2 0x20a4410880b01a6 0xe162028385080a 0x128c5d9875102c9)) (q (w 0xb9c25e4405959a 0xe1621b8384880f 0x12f62ee84c11051 0x195c0e8863d0d09) (w 0x354409682b88ae3 0x684158804700e6 0x263c2b8835d043a 0xbcc08084f503d6))) (q (q (w 0xf02023c6570bba 0xa441428da7127a 0x36a42cc861504c2 0xfb426183c91332) (w 0x5f42dd85070dae 0x128417985dd0d22 0x4b402387d0825b 0x12f42ee84c10896)) (q (w 0x208406983851016 0x11e40583030726 0x7ea096c2ab0721 0x11c09687f90e96) (w 0x268c094404781a6 0xa6c35d85dd05e6 0x11e0238820825b 0x1c920f5c6b50539))))) (q (q (q (q (w 0xa1627086b50c9e 0x75c03581111d15 0xa14414406b8712 0xa4621b80d3008e) (w 0x34c32787c703d5 0x1e7441440d3808e 0x11c0d1829101a6 0x7ae0d1879c81a7)) (q (w 0x20740238c9b01a5 0x2cc404486ae808f 0x44c19583e902ce 0x18fc1bb83ca8113) (w 0x34e32c846108be 0xe32148c4991021 0x191c02886b10bde 0x1964442845f0c7e))) (q (q (w 0x2261a08088853b 0x84a12bc25703c1 0x7d2109c6b50a42 0xac645c8ae504ce) (w 0x1e346338ddb0c05 0x364c441432b8b8a 0x1ed44a081010302 0x196434887ff04fa)) (q (w 0x9e4414864f0ce2 0x32c21c2c0470b16 0xe261558069020e 0xc2444181810f71) (w 0x13d40808d8f0ce2 0x162c13e82790cb2 0x20a4338864f008e 0x40445180d2871b)))) (q (q (q (w 0xe141c6884909ea 0x162c13c83890896 0xe243fc4385808e 0x1a821c4c04704f2) (w 0x37a455b84810ea6 0x5dc5d9840516ee 0x180a1c6c0470a5e 0x31c2ed81c51b92)) (q (w 0x2adc24082f912c2 0xbfc13782a30792 0x208c0bb8bb3080a 0x942258691071a) (w 0x11c2c582790c9e 0x20a41c283890aa2 0x19f41958af4838b 0x9e41a682ff0612))) (q (q (w 0x202c0e288208547 0x192410e41c5804a 0x14dc2e78ba88657 0x110455b8481151e) (w 0xe6c2f8823b11aa 0x171430185990d1a 0xf2417c830915ea 0x37a428682ff069a)) (q (w 0x1a4425181771766 0x11c2c58279038a 0x2a321c2c64f0ce2 0x129c2188a650c8a) (w 0x180c2cc868d0922 0xc2402e8af50b8a 0xbfc1a6812505f2 0x5bc0658cb30f52)))))))) (q (q (q (q (q (q (q (w 0x112c1c288490fae 0x162c13c81c50cb2 0x13d43278671008e 0x16b43c98ab6870b) (w 0x180c1f7822b154e 0x2d8435643899142 0x2b3418483890b8a 0x5f46d38b490a5e)) (q (w 0x1f7c42d86cd007a 0xd1413c8385109a 0x11c2c5844b0d22 0x32c25a4385838a) (w 0x1f4425181711bd2 0xa461c28291038a 0xa4440c88fb07a5 0xa460e283850fa2))) (q (q (w 0x141c4cc823d0901 0x180c2cc868d0922 0x232c2ef83ef0b8a 0x1a44566834d0612) (w 0xd1414881c50896 0x193c023858b04f2 0x6ae0e281ab0ce2 0x21fc01e819908b9)) (q (w 0x112c02381ab0fa2 0x208427a8291038a 0x1f7c43f83d28333 0x7141488199109a) (w 0x12020ccc0470896 0x2a3c12181f505ea 0x198c4c3833f1332 0xf24355862d0c82)))) (q (q (q (w 0x141c28683090986 0x1a4418086d7069a 0xbec13c86590896 0x5dc0d5c4a10b16) (w 0x66433f83450d9a 0x9440541c5808e 0x1f320e2c1c50523 0x1743e142f596e6)) (q (w 0x26645788da90382 0x102c5a4852f018a 0x112c34882f5007a 0x141c28683f307de) (w 0x200a0e0c4a10b16 0x29d20e0c1c116e6 0x261c66b81970cd2 0x46c371433f946e))) (q (q (w 0x38e457580af0082 0x36a42fc85ff1a92 0x358c2178af9067e 0x12842c581bf0c8a) (w 0x43a020c3f707e6 0x2d244bc80c50a5e 0x1043ed803d0816 0x141c28683c907e6)) (q (w 0x128432c844b0382 0x1040b882f48083 0x43e0238199038a 0x6fc32281491ac5) (w 0x5c42c586590fb6 0x11c0e28041021e 0x202a020c4f50332 0x11c01286cd0356))))) (q (q (q (q (w 0x43e3e881990cfe 0x31457889790ff1 0xfbc1f98b490816 0x21fc01e850d0a5e) (w 0x1284023844b021e 0x1f42020c0410332 0x5c402040c5838a 0x84a020c821018a)) (q (w 0x20a41428349118e 0x11b41e280250fee 0x31433f8a2e818b 0x9402387f704f2) (w 0x316020846d078a 0x34a087c2850425 0x34c51941998202 0x162c236810109c2))) (q (q (w 0x34c0cc881481a7 0x34e2c5846d09c2 0x109464e86850129 0x4c40b183830c7e) (w 0x36428788af0202 0x11c06984730012 0x165c01284e10cb2 0x104236810f018a)) (q (w 0xeca004c041030a 0x27e43b44095866a 0x13840448046818b 0x202a044c7f90082) (w 0xa143fc8a3511f6 0x2092044c0410112 0x1ad41a483090ace 0x28d440540d38b16)))) (q (q (q (w 0xf72069c0d3021f 0xc2435685c50a9e 0x1af441284e10ace 0x1042c5808901a6) (w 0xab433d4089808e 0x666142810e82c7 0x229a0d5c0410112 0x25341af852b0ca6)) (q (w 0x12bc4b284350b32 0x1af404a8829047a 0x2427086590356 0x260208089050a) (w 0x1a440698e69021d 0x1040cc80470082 0x209c00480410316 0x10623683c48013))) (q (q (w 0x207a044c1010261 0x34e02380090102 0x1324228866d0ea9 0x741cf8a3706d2) (w 0x10bc1af8993124e 0x14ac00588050542 0x27fc25088590ca6 0x212c2bb85830b12)) (q (w 0xc11f841301ea 0x2406988410346 0x11dc14e4009808e 0x26004881c81a7) (w 0x22dc08d870b1ca9 0xa9455440f595f2 0x95a098c2d505a6 0x393467941998096)))))) (q (q (q (q (q (w 0x2ce41fc41ab80c2 0x7161b484328383 0x6f2109c3b71051 0x95e0048acf165a) (w 0x193c12b8855060d 0xc2400488290d66 0x207c0c187f684af 0x2c4234183847e)) (q (w 0xa162c185891092 0x202a14ec30304ad 0x943e642f580ca 0x9440943078fee) (w 0x2f444ef40f981f2 0xcfe00486bb1522 0x1fe405482f51029 0xe162bb858305eb))) (q (q (w 0x940b88b4103b1 0x2402387f7060e 0x89c030819e8713 0x14bc0da81f503f2) (w 0xb1c66f803d121a 0x11c3488389067e 0x1d0438683850896 0x17dc0238691063a)) (q (w 0x95c250829d0012 0x2a4376881484af 0xc2c185890ff2 0x17dc0238257103e) (w 0x95e410829d0012 0x2cb43ab84ab089d 0xa7600488290d66 0xeac1f8431d8612)))) (q (q (q (w 0xe3633e8d0e870b 0x28640cb8dbf0449 0x6fc2b98b190a4e 0xc76181831c844b) (w 0xc2c3918cfb0719 0x7d400b8227061e 0x84c2c18aeb037e 0x242fb8691047e)) (q (w 0xc7412b80470612 0xf4c17740178606 0xa2440c829511be 0x1a4439882c5157e) (w 0x242fb823f103e 0x95c00b82138612 0x12840e584fc8513 0x1b5c02d83fa8397))) (q (q (w 0x72c06381490d9e 0x1c4c38a87750f2a 0x7d40fc819f0e16 0x10d202dc4a11172) (w 0x13f2177cdf51c9a 0xb4a185c4a10fca 0x2ada057c2a7015e 0xf241ab89990a6e)) (q (w 0xc2c0a4896d0a1a 0x16c59288b903ea 0x135a02dc4a105de 0xc2e1b4838f0856) (w 0x1d9202dc30500b5 0x72c0a781490136 0x1c4c38a87750f2a 0x162425081f1033e))))) (q (q (q (q (w 0x13f439b84348137 0x46c460414f8942 0x1cdc1e84037806e 0xdc38382d3085e) (w 0x26c0f9814f015e 0x128445c8aa9048e 0xde02d858905ca 0x1b643c680cf0395)) (q (w 0x7c00c81f28137 0x10d400a801a8033 0xdc04d81b70032 0x16c2c484a105ca) (w 0x1d3c3bf830a802b 0x21b418f87410e8e 0x1284348822b1b52 0x84402385890896))) (q (q (w 0x744364019841e 0x5400c822b09fa 0x17dc348844b00b6 0x5c12b80470012) (w 0x1b5a00ac2890942 0xf4456e8bd70292 0x1a4445c87371a12 0x162425080090bee)) (q (w 0x264c02a801d0006 0x188456e4019808e 0x1144229823906fe 0x1d3c3ae80ed06d2) (w 0xc7c3a087450e86 0x7400c8211041e 0x264c02a85830b12 0x5440f80030826)))) (q (q (q (w 0x11c34880170512 0x20a200ac82104ae 0x5e00a83090692 0x68c00b85450ff9) (w 0xf540fa4017802a 0x1a4417d8a8f0486 0x19043168017008e 0x1ae427086590d56)) (q (w 0x6e00480150612 0x6c1a281eb0029 0xa540064017802e 0x1ae402388071032) (w 0xef40b0400d8012 0x20043fb87ef0037 0x9443e740378b72 0xdec405405b8012))) (q (q (w 0x7d40ca80370137 0x1a4417282150486 0x1e8c3558677073a 0x1ae432c84e11462) (w 0x242fb881f0612 0x11c00a80170346 0x200c0e48814806f 0xb9410a824319ae)) (q (w 0x17742e28691006e 0x1ae432c84e10d5a 0x68c004881f0612 0x28d200bc015002e) (w 0xde184881f0692 0x2be40981ad0575 0x16541f281ad0035 0xa541aa401b8b72))))))) (q (q (q (q (q (w 0x1aac320862d015e 0x207c27086591462 0x2be00486b90346 0x15cc40a82951611) (w 0x17742e28a31008e 0x207c27086590d5a 0x2bc00486b90346 0x68c00b8037015f)) (q (w 0x27b200bc309002a 0x240238037875e 0x28c2067c81f0aee 0x3b635c865909c2) (w 0x33c00b821f103e 0x2418480150346 0x546c78820802b 0x1cc455f8828802f))) (q (q (w 0x46e00485f70d22 0xe220a4c0171015 0x52441084a1067e 0x331a0a4c0170236) (w 0xb542e2837701c2 0x19640df84f110de 0x586181829c829f 0x2cb40a78b470d59)) (q (w 0x17dc348873109ea 0x1f020e4c0470012 0x19dc01e839d0036 0x1aac3ed85e30c7a) (w 0x1aec3b780250d5a 0x19640048047102a 0x6c3c8880a8037 0x17dc348814f026a)))) (q (q (q (w 0x58402380030012 0x4d627a80150292 0x526403832f1031 0x1a4456181830011) (w 0x58609a8017029f 0x2b0c0c1c3410fed 0x58418186910397 0xe9c12a4161826a)) (q (w 0x171427841eb9ad2 0x7ec41488150e9a 0x4f419a881883e3 0x2402381f1007a) (w 0x13d40018009097a 0x10bc29b8afe83e3 0x31c31083d112aa 0xb3c0fa8645135a))) (q (q (w 0x128457581bf10de 0x7ce19a8814818f 0x1aec01288791529 0x7cc2ee880b0cb2) (w 0x7c432c8009018e 0x31e0708047002a 0x1474063833514c1 0x1a440f884a105de)) (q (w 0x5840238135002a 0xc40f8821002e 0x46a09ac2ff018f 0xc40f811b829e) (w 0x6d411381f4829f 0xe2419f8cdf121a 0x53c25080470d22 0x4d4001881f1042))))) (q (q (w 0x7c40e4414f818e 0x1a020b0c003103e 0x2c4400d41c98456 0x19fc004881f0ede) (w 0x219440f84f50037 0x188433182cf037e 0x540b084a10392 0xc09a80c7043e)) (w 0x31e410814f008e 0x31c00480bb1051 0x9ac4210606 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980287575),(1,6980034645),(2,314473646348316744244521140240),(3,69825632911422),(4,17114726612),(5,15504023735),(6,42374254102384741751438744030621990966),(9,2720914158230870927738677743364875992191672336),(10,1148534458916790320),(11,9408848400462339645488),(12,42373442545994497085525760328365170732),(13,2843685332402462490862929546186710671996665920),(16,77078319240432829802741943),(17,47832446869511),(18,1581209),(20,16980385985),(21,1108003718115483801),(23,572025328839942191),(24,84121834545192),(27,77077913376034960928743465),(28,15091224629177986842649),(29,9335137995816192155860),(30,1026874047126118425),(31,106115154362503),(32,1148541614467506329),(33,1080989267847995497),(34,633901773564504360602482016296),(35,17114497064),(36,14295687316),(38,15436669071),(39,2854842513474000277851872620734457832185118893),(40,9076694405056833142919),(41,70126183936238790938525736),(42,53332153114692),(44,292759266224414726),(45,77077212309648025110102040),(50,9408924972660920164535),(51,125908377026693),(52,12281454625),(53,1040449721154461736),(54,77078356133924276696441025),(55,12952928310),(56,79723788017704),(57,84121834528808),(58,84122371432488),(60,15101247700),(61,684622468900487209),(62,8892267504412428337297),(64,62128246136873),(66,9408979022454189727959),(67,77075773310452154306338839),(68,7969961797884983779461),(71,869295339235614761),(72,9408875429214178173088),(74,77380661402826375878418604),(75,131951059804241),(76,134151425695891),(77,123707339964480),(78,314474553042879639991171342361),(79,9076811516241478590662),(81,7674566190327542120583),(83,279803768539697356875224891396),(84,12953510000),(85,7674624745369370665000),(86,391848905400459289),(87,77077322990133359497707575),(88,1157557610485874752),(89,1062975421309165701),(91,995342248570970131),(92,4685968447310448222249),(93,1148557009375469783),(94,140203907358760),(95,14227873885),(98,9003056068992120946837),(99,9408848400463614877744),(102,247615816471723975772302065689),(103,1148541614265540694),(104,69827377799245),(105,42373807874517274248900152270232158358),(106,70126220505415531740192793),(111,75566940564456010818404530),(113,5608458778882962325528),(114,9445818456959444811921),(116,1139543211977138389),(118,9408924968811555700908),(119,572019281995980887),(120,1085494519158989007),(122,257521753346175979493557198869),(123,4686036006804967317559),(124,9076653868809882206272),(125,56630687997993),(126,62129319895125),(129,1148541614467752086),(132,2535541388028047405901083754987552),(135,2064576),(138,118209782013992),(140,1139543212245393585),(141,77076954055215601422958646),(142,140204713058517),(144,257517220390960347236744241157),(147,1080943081916448800),(148,77077913376038259464437953),(150,9408924972110090608680),(152,38083524748825525051768854),(154,9408794297893183299632),(157,9335092951020737404953),(158,140204713058533),(159,1819516376227176480),(160,118210050556051),(162,69827377766487),(163,1085494518219399313),(164,9408974489709651165238),(165,631422266376505425373113540633),(166,314467903397433403022699077654),(168,626472017007635983251549601888),(169,9408924972660919164967),(170,16442687572),(171,563012082338471968),(172,9445872500154771898583),(176,5172539372988370727059839703826487),(177,9076897086833690337467),(178,34155475169369098644021280),(185,140203907539068),(186,1008923970584100949),(191,4686035998007196393489),(193,1148523470914060342),(198,33854018585813373099032620),(199,37480722248666069948809260),(203,463926289976598566),(204,126455045546025),(206,118780577708301172588511270),(208,11611185192),(209,15100207189),(210,11074052136),(211,15369281576),(212,1040457422299242536),(213,31435281291173554540453893),(215,1148557007630295080),(217,1026915284114505769),(220,666601471911698524),(222,139102583701558),(224,831933489169016185569866792976),(226,97926681120450758465191940),(227,72846562326921515114274992),(228,68727664771117),(229,1148522916796170294),(230,23295470272969535963071841104345736725923587678263),(231,96218475716648),(232,9076883578784056729640),(233,100616522227752),(234,127005875298344),(235,127004801294376),(236,64079783739044488357945376),(237,4612194985665198686249),(238,76473561164708686467727524),(239,819750800901324841),(240,1035923583015108649),(241,1035927981531652233),(242,55531847458841),(243,596759038729724023150615363766),(244,4685936913316292403225),(245,77077913371533558714646569),(249,1148544361635299392),(251,134152700928040),(253,1581080),(254,14295531667),(255,118761685901447),(256,8191322751510859112615),(257,792724804889280552),(258,1044931881714614312),(259,62128917159961),(260,8892344059556766269576),(261,8892371075659052679208),(262,1044931881580167208),(265,631417127703420339772520390711),(272,106115624075313),(274,20937612821010695723161767814615121961),(276,8892371100950639321293),(278,77380661434351572800413889),(279,4685981958108659130390),(281,16979255380),(282,9408924972111030304961),(283,15905955972),(286,10201243669),(287,8322211925),(290,144128933514870791),(292,2854842514304828528332887890224124330114228246),(293,2576138397908276654113774499119148),(295,119860794851527),(297,9408979014206577369281),(300,134152700764307),(301,126457864577158),(302,1745043),(303,508963389318750249),(306,4685981957011966451797),(308,277325772619590373231521382449),(309,19647332212725034982252566),(311,508942495712141344),(313,463926289104052231),(314,508967238012248109),(318,626473226744648405331644784657),(320,572010483352526873),(321,106114751782952),(322,1008906928892149801),(323,123709488275639),(325,1031442525121339524),(326,106114751766568),(327,97318390079528),(328,1253440),(329,9445746381771072970897),(331,1130522268155822230),(332,106114751537192),(333,132504104607784),(334,1148536116708098172),(335,127558718496901),(336,61578758774869),(337,2843685332070013297148753771143476923341283360),(340,106115624206481),(344,311995045891530974894072602660),(345,118209782268051),(346,118210453495986),(348,1343636),(352,134154714120339),(353,69277621674030),(355,864760401983094808),(356,4685968447862754230310),(357,139104060399829),(358,896276805966422054),(360,309519165370229344977742381060),(363,132506789388328),(364,104465886920854),(368,1024065),(369,9076811514592278274183),(371,128108608659496),(372,21104030036376312445122396702735024172),(373,69825297129531),(374,9445818463005751959728),(375,3837337145229770563589),(376,9335083949871146320005),(377,132506789404712),(378,77077913375972830938136630),(379,1842018978516606982),(387,100059853537304),(393,38388006967746843095261249),(396,130300517253171),(397,8486186877131357331511),(400,4501460462632102674469),(401,1148536115432972420),(402,15504023606),(403,12953575596),(404,1044961022799544360),(405,77078097897519442973540524),(408,59380540940356),(409,69825297276990),(411,9408884439714182652111),(412,140200551833772),(413,12953509974),(414,1085493419445878824),(415,9408794346828027666524),(417,77077876478042664596930735),(423,8707894651364685938852),(424,77380661330765482836009153),(429,14942277077601376845828),(430,132503634845736),(433,382851053470777349),(435,97926828775478587331739657),(439,633902378211949169247122006206),(444,76473561182726933536538816),(448,6612337908430164117279736797970438),(450,33853944789815585354924076),(451,9076770979995400216723),(452,9408794340774942081078),(453,134152365162630),(458,224306412503116),(459,8892375604549931081892),(460,1139528367697231896),(464,27808430162463454560198676),(465,4612235519711716900941),(470,69219305189674169868632270),(471,9408924972660920426711),(472,9445746394417134674080),(474,9408979020803043082444),(476,77379554490082916723892384),(479,689131016531509288),(481,534855081420025466296696496169),(483,8449599695888791928980),(487,1148550411164024928),(488,68726725247027),(491,572024229395554336),(492,42540285934638239735802494555430191254),(493,4058752127208774164559),(495,9076770979996205965462),(497,9445818456958974992544),(498,1031448573240705197),(499,436896996301938708),(500,9408807865323961450646),(504,33853944789819433645621292),(506,9261238420729274294334),(512,9408979020803848446135),(513,139103255052384),(514,34155733477834273908514848),(515,8523427155094132138024),(518,131956429430928),(519,35738288988177),(522,73752924578173869939130501),(524,2576145825246059550562883025297414),(526,968378385771675814),(529,120960776315027),(534,69521425955105634350530710),(539,1572989),(543,604183958291987807583545737422),(544,37480722248663321169739820),(546,9002984002601856114836),(547,495452588557656105),(548,72846340952475784269037701),(550,123153624596567),(552,47834259382294),(555,534855082268683806469490794558),(556,1031442526463271045),(557,9933201448),(559,999917878962077846),(561,16175079617),(562,10268745768),(568,972894627433701416),(569,8523395679932774555780),(570,70126183859667699789512744),(574,3542202753600629358668),(575,572017630178107414),(576,52232909922324),(577,14294900801),(579,125906363514920),(581,16980295893),(582,1139536614974324909),(585,123158188236896),(586,9408924972111030395086),(590,69827377897573),(594,70126147164337935236169813),(595,50583239294995),(600,69827377856589),(601,8523427210078036091093),(604,1085491219684565185),(607,292764215503224854),(610,15053106176229332672544),(615,9408852906269715611783),(618,98531513050719486512644174),(621,9445881510652964077758),(630,1108005919353659542),(631,140754468946156),(635,1148550411634614491),(636,68726725288027),(639,77380144799410672119767247),(640,4685981958111276490793),(642,36875927261441581319364686),(644,123709488218265),(647,123709488152729),(648,633902378396466153429483135184),(649,9335178535359395651745),(650,139103657705574),(652,29017724939481407440912404),(654,2287643987311497232388),(655,1153061707440464017),(657,4169432557562143907857),(660,9076883578784258359336),(664,1148557008368713911),(665,1824004580007124998),(666,69827377619015),(668,1139534415010627648),(670,9445872508951737442468),(671,57181383196717),(672,76473450493252543580922068),(676,77077507516135194125549774),(678,604182749403052672253066592404),(681,4685981958109330333737),(683,4685981960860659482665),(689,3837386676579804192790),(690,73752777004220180550238342),(691,5192928275964873094176271323553833),(692,52896666505286962776145960),(693,139100503253032),(695,1107994922022281365),(697,495452590638030889),(700,572019281996062790),(702,118209782268054),(707,138552692973661),(722,4686036006805034360880),(724,140200686051463),(725,3837386693622905561120),(729,3320792278522472734741),(730,9371513496330056687701),(734,13745371914248),(736,1139548160047939757),(746,33853944789827131569438764),(747,1040453574210543748),(749,38085258954455229361668140),(751,631421964366411451708906930366),(761,572025878663061569),(765,8523409190731657134287),(774,3099395315889713881094),(775,4648867767190884286486),(777,968389382498730167),(791,16108011625),(795,314474553411792001818159595574),(796,9076811514592278274198),(819,4686036006805437251688),(839,77380661434343326463181007),(846,1031430429822206102),(849,2576175538829759720132764454305838),(850,14295203927),(854,1153061708313116862),(869,132506655170733),(873,216055242866692),(876,213858904293420),(877,222652312633348),(878,139103053717710),(880,9335137992517187469517),(884,118207634522244),(886,1040437079320592448),(888,33854018585804027250196524),(889,999917328870719671),(890,4612172457768839995430),(891,3318031),(892,135806061936788),(893,37480832969660160073408558),(896,8523368657784918974599),(897,314466089934835922396606816260),(898,3350807),(903,3252517),(904,139104327958615),(906,3350821),(908,572024230267854903),(909,17282053276055325211179728296827092996),(910,4612194982366664163396),(911,125906028175508),(912,4686035996358533046294),(913,216057927548972),(915,217707194990636),(916,15436906601),(917,222105241501740),(918,309519165554809368008336810004),(921,69219305198682468769243342),(922,240189082819655376915776192516),(923,4132561619850535206916),(924,216060075294796),(927,37781330200920812314214404),(933,53332018651161),(937,3318085),(939,1148557009375387855),(941,3252551),(943,3318087),(945,222657145061452),(946,831933489464146074151954939920),(947,217709342736460),(948,73753035317191154599231637),(950,15369429032),(951,9408924967162288283820),(953,9076798002144061317270),(954,3318097),(956,1112516666679001252),(958,1031446924644491461),(960,35738289020960),(962,463924093772226582),(964,2231322579063310783879495375011844),(967,972895730905170073),(968,9408924972110560370878),(971,15301681193),(973,1148557009375371469),(974,117660630098006),(975,73751042703972542934491174),(978,508966138500735024),(980,22542136057861),(982,9076798001593970188423),(983,4685981958661636341798),(984,572002786771132454),(1018,247720521171632135),(1046,9408839394920943370390),(1073,4685765758937326682129),(1074,17114325164),(1075,69827377741886),(1076,9003096605238333579428),(1077,67626139820100),(1081,391843406298685460),(1082,76473634920157584555679894),(1083,292756517445337105),(1085,16107995241),(1086,572017629976780822),(1088,16577233044),(1090,9408839395470833500310),(1091,140202162692249),(1092,10268893316),(1093,77379554463065167384600736),(1094,495453140528439366),(1099,1153061709319930076),(1102,134151425654835),(1104,508967237945262128),(1105,119307280056406),(1106,1819489987478298665),(1110,69827377872990),(1112,2292152471877200747525691607662596),(1113,53332018757652),(1117,9298113876332685008950),(1118,1144053407936053374),(1119,9408979023552828678292),(1122,46734747738132),(1127,1153060609002873052),(1129,3579060193706555678737),(1130,3320765255823988736044),(1137,120960709206169),(1146,571992890495336480),(1148,9297843613625530097688),(1154,69825498669118),(1160,572019281996005438),(1166,571992890495352870),(1168,9445881522749001547998),(1174,468429892288651341),(1175,16376062100),(1178,69827377856604),(1186,218254266122244),(1189,1153027619224346784),(1190,131956697178221),(1194,563017029335531597),(1195,9076653868811292082326),(1196,2056340),(1197,16376062116),(1199,58336574326533675205632049),(1204,79172421296209),(1207,68725987065881),(1210,122602056810528),(1212,247720521641435143),(1214,140204713058535),(1216,9003002018100078477460),(1221,9076770979996205498463),(1222,75566940623001156706558099),(1225,53332153114644),(1227,999917329071923353),(1228,4649007398023202455628),(1229,118211795779737),(1230,1067415241476603952),(1243,79167588868105),(1245,2761029),(1251,436871705521192977),(1253,972869339471618183),(1256,9445746394417134698656),(1258,4612194982366663966756),(1260,972865490711134341),(1261,17181450385),(1270,15435898921),(1271,1153060609606951141),(1272,9076843046387410083975),(1274,572025879736934494),(1276,1859748),(1284,1139548706716352662),(1287,55313890842610679671480414),(1293,1139544861982818427),(1299,1139534415213011092),(1301,391835709717291015),(1305,138553900974145),(1306,2064449),(1308,16106987561),(1309,9335137996365948010660),(1316,4169432557562009690129),(1321,16376021125),(1324,4612172464368527310884),(1328,1004420927289540672),(1333,9003002018649834406021),(1335,1787959290313760772),(1342,563012082607079492),(1350,3173083187703512612868),(1351,4648863265240792809516),(1352,1148550411030372535),(1355,999917878962077719),(1356,3837386693623241170985),(1362,222652782518278),(1364,4648867771589467684908),(1367,13221855373),(1369,34088551653395),(1372,69825498669088),(1373,572010485097603104),(1376,633902378470248625024578281678),(1377,106115690905654),(1379,391851654649405465),(1383,1148557009375445175),(1386,1139534415213011077),(1389,69822679752751),(1394,567488741649006636),(1396,14429986870),(1398,468430989786751023),(1402,9408965508355497582782),(1408,12819292332),(1409,1139544861982818491),(1419,9408947495606255362220),(1420,463926292258414633),(1423,14967038078),(1425,73752887684684622807072900),(1427,1153060609002873019),(1429,38387232159441056772317225),(1430,9408979020803647135934),(1431,118209782145156),(1433,468430992672219143),(1436,563007134804615245),(1439,508967238012108845),(1440,140203907358865),(1444,382828510462550021),(1448,3837386691975785865248),(1450,16980041876),(1453,1459212464192790532),(1454,1824027674583752780),(1458,1783455692431409196),(1462,1343509),(1468,468429892825489444),(1470,563003284902903825),(1471,436895898266763281),(1472,9076798001593969074199),(1474,17181450256),(1480,68725181661209),(1488,68726255427661),(1496,123709890928846),(1497,53332622876737),(1507,508960090381033489),(1511,140203907358880),(1515,3689691126247949647876),(1522,27112513582),(1525,571992889958408224),(1526,12282159236),(1528,14295408774),(1529,1157564208629399648),(1531,572019281391935567),(1532,106115624288401),(1535,563003285842878496),(1536,69827377872958),(1540,9076870068535266394247),(1544,8191286718314249896081),(1547,76473450434700800018350225),(1548,9335083949870810767524),(1549,9445881521099398504670),(1558,1153061708313141438),(1560,1153061699789250623),(1565,9408879927867479834831),(1566,572025878461554743),(1567,9076798002144061571207),(1568,1080994217999245484),(1570,9076838537839242788999),(1571,5132068673496107380244853864013857),(1574,4686035998007800373303),(1575,70126220505415531538866201),(1581,572025879736934462),(1582,1031444175731146949),(1586,9076798003793396162695),(1587,4169459613797343305769),(1590,83016819294246),(1593,1139543212245655772),(1594,7932955736241568268438),(1597,117109935079572),(1599,972885831676248197),(1602,69825095983126),(1605,10268876934),(1608,1040435979809603750),(1611,38386715538020300621275180),(1617,8302034750497363517593),(1625,35735805804564),(1634,17593863946245),(1637,68725986951193),(1643,60480052568102),(1644,990910679573217413),(1647,968379483134885942),(1648,9408979023553500029150),(1649,75566940623003356736667826),(1651,47833453633555),(1657,391843405828882440),(1662,139103322218702),(1668,47832447107091),(1672,972895727750684819),(1673,423386197419933721),(1700,4058752127205888040982),(1706,4686022496006420889679),(1707,74357498236005668642668679),(1712,990909030104334469),(1716,1148550411634647206),(1727,13745371881480),(1732,14295687321),(1735,53330676531248),(1736,572008833883758630),(1747,436884902143983641),(1750,35738289045529),(1751,2023588),(1753,463904850170945558),(1757,88255422209552704338198532),(1758,572024229798355023),(1759,3837377684775725506565),(1762,69826370871355),(1768,423386199433338905),(1778,391843405828792327),(1780,62128917159968),(1781,30829748429675369062522886),(1783,1819524072808636460),(1784,67103426606785558249357454),(1792,9003096605238333579460),(1813,572025877991931983),(1817,31435797989182994966487072),(1824,76473561164703732423573598),(1829,98530332310453589293457414),(1831,633902377325937933076073472041),(1832,508966138500735047),(1834,88255422205017766615908356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b435685dd0019 0x138400486b9165a 0x3600480bb0292 0x10608b8041060d) (w 0xbbc25386230f11 0x12bc5c882fd0196 0x3b410f800d102a 0x1774020805b0b8a)) (q (w 0x207c27086b90d5a 0x4d402380090006 0x5ac0ec400d818e 0x2a4414a829306b2) (w 0x3b40238041001a 0x4d440f84e10d72 0x3600480c70006 0x1a4456181350306))) (q (q (w 0x4d4405400d801a 0x4d400680af066a 0x17dc17a400d818e 0x11c2c185770012) (w 0x16e03286ec8083 0x19600680170081 0x31e1e8895507e1 0x32076c0250635)) (q (w 0x4a209ac04713da 0x79c40581298b62 0x943ec41498bba 0x524409803d029f) (w 0x16242bb80090896 0xc641674149808e 0x35a432981b51c02 0x154250835f0f2e)))) (q (q (q (w 0x4d40a4881f047e 0x1941628821002e 0x11c00680150012 0x340d180ce802b) (w 0x27b4023400d802a 0xd0409e8806802b 0x1d9200bc009053a 0xbec39587750696)) (q (w 0xd1424940658942 0x98c1368065019f 0x11c13b80090bee 0x34a00bc017001a) (w 0x3e419f8a6119be 0x14bc32c86910712 0x72c00b811b0942 0x5e41080170d22))) (q (q (w 0x192069c1730011 0x196136826304ee 0x17dc02380d3019e 0xb1a067c00d0012) (w 0xc1c2508691067e 0xc02380f9807a 0x5c067811b1042 0x11c4f68003103e)) (q (w 0x33e09e8008802f 0x36fc3cc871b0339 0x15cc293803d0bb2 0x6fc067883d1632) (w 0xf3c069883f1052 0x17dc348826304da 0x11c00b800d0012 0x84c00b40cf8006))))) (q (q (q (q (w 0x2084067801702c2 0x17dc032800c819f 0x31a069c0470012 0x31e3108627054a) (w 0x2bb40638ae5059d 0x31e2508223037e 0x892076c0ed1029 0x3b457680c71742)) (q (w 0x242fb869101a6 0x33c4108047001a 0x1cdc37a4017802e 0x264c02a8019003a) (w 0x5400b4019903e 0x244be8828802b 0xfb40e34017802a 0x130c2758503073a))) (q (q (w 0x79c09487f6803b 0x1774297858d00b6 0x5c032881f002a 0x242fb8047001a) (w 0x11c03280f90006 0xc00680090bee 0x198c3404055802e 0x79c00e85990036)) (q (w 0x163407881eb0d96 0x542ee855104c2 0x19440f82c50942 0x11c006801700aa) (w 0x6e00180090bee 0x202a00ec14f1025 0x6c01e805583f6 0x242fb804700ca)))) (q (q (q (w 0x208400b8003001a 0x17dc03280408037 0x11c006801b0012 0x52400c4041802e) (w 0x104162822300ca 0x242fb80170942 0x6c0f68589002a 0x564108047001a)) (q (w 0x20a400a80bb0011 0x5e00a81a3103e 0x1ae42ee84f7009d 0xb8400b4019842e) (w 0x6e04d87f8802f 0x5400485f7002e 0x159c18480ae8083 0x2400b881f0d72))) (q (q (w 0x13e02380150346 0x5c02781f3015d 0x1dba020c041002a 0x1774356832f0032) (w 0x98440586b909c2 0x2400b881f001a 0x102004c0150346 0x2074023800913da)) (q (w 0x3619a8c2c8013 0x143200ac8870011 0x4a00bc50b039a 0x141c4118485034e) (w 0x59426a84970a4e 0x2f943af801707de 0xc3c35885c51bd2 0x19fc32c844b0612)))))) (q (q (q (q (q (w 0x1934338827d02fa 0x208a009c8270012 0x21941d485c10662 0x17142e48af51332) (w 0x11ec1bc85990c02 0x1a44285850d0922 0x2432686710896 0x11e40b24017904e)) (q (w 0x6641383e1073a 0x21942e084390919 0x69c60c801915ea 0x22342ad88230a4a) (w 0x5c1f783f30bfa 0x384442846706ee 0x4c6d3878104d6 0x209c41287d102fa))) (q (q (w 0x24338841f0cb2 0x18bc00a86cd0ff2 0x5e405882109ea 0x1e0441680e104d5) (w 0x2b04490801307c2 0x5f441286590012 0x1a4431787f9163e 0x5400b87d1146a)) (q (w 0x6bc009c80b1042 0xed2009c0130042 0x1f4200bc79b0eae 0x5cc0094019802a) (w 0x1adc56040218606 0x11e35e83508083 0x27c1f08ce1021d 0x196400984690a92)))) (q (q (q (w 0x1a3a009c009083e 0x10444b88bf0876 0x107c32c806d0d6e 0xa6415440418caa) (w 0x12a45e387b9009f 0x209c4108829066a 0x6400980470082 0x1b7453540138012)) (q (w 0x107c23584731876 0x1adc11640198c9a 0x11e02b82028083 0x2400980190fa1) (w 0x2444387cf146a 0x68410e401983f6 0x16e06b814103fa 0x196055815b0149))) (q (q (w 0x209c410827d0f71 0x1024118848f00ca 0xb40138c41073a 0x3c0d48d6106da) (w 0xd0c622837900b6 0x1954009841f0cb2 0x202c00486dd0ce2 0xa3c0504027821e)) (q (w 0x3c206807100fe 0x57c432810b07d6 0x119c2f487ad02ba 0x17a42ef86590706) (w 0x24009841f004e 0xb619a804e804f 0x1044b48ccb1051 0x2084009802d0012))))) (q (q (q (q (w 0x6641380270032 0x11a426785fb0ac9 0x355a013c655083e 0x37c157800f03ae) (w 0xcdc2a58c5d0cee 0x21ec0d481a70a56 0x195401380190aee 0x2420f86590026)) (q (w 0x2f4010880a8027 0x4b408740198026 0x2400980170032 0x860ae836e8033) (w 0xf8c01082f3075d 0x4c00c86b90206 0x1052009c0090cb2 0x14bc15140198ca2))) (q (q (w 0x221c3e8803d02fa 0x19c400b8a39104e 0x112c3fc88291016 0x2a3a00bc0130012) (w 0x369c12f82e505fe 0x209c292882504f2 0x1f4456785310276 0xb144cb88291016)) (q (w 0x2420f8691002e 0x94c41440178026 0x4c0fd844b007a 0x8621b8017802e) (w 0xe7429583e50655 0xfa4026808b18ba 0x107c32c846702ce 0x1c4c0cf40278caa)))) (q (q (q (w 0x47c1688aa50562 0x61c23c802701c2 0xc141f780971332 0x12a4665896f0f52) (w 0x1a440ab8979066a 0x209c1a28a390012 0x112c3e8803d0a5e 0x1f440b88013004a)) (q (w 0x5c01080250ff2 0x9245c08e4e804f 0x2c5c36589ed104a 0x1f4401e80210d76) (w 0x112c01387f9002a 0x2420f86590d22 0x19c19140158026 0x1f4401e83031016))) (q (q (w 0x5c00a89970556 0x208400980090896 0x15dc01b8a38802b 0x209200bc0150026) (w 0x110c5d885fb0ac6 0x4c3fc865517e2 0x384234841f099e 0x196404f83770206)) (q (w 0xa1c00b8009002a 0x4e27a80150012 0x107c23580db0889 0x88430240158caa) (w 0x20aa00bc3090d2e 0x90437840218026 0xde1738546804f 0xe72020cb0112ad))))))) (q (q (q (q (q (q (w 0x1afc370815909fe 0x16e47c87d2809f 0x1cca032c65d1889 0x1f4a036c4d909be) (w 0x66463a4071895e 0x1fe02686f30c8e 0x11a425d806d009d 0x13b436e843e809f)) (q (w 0x59a045c41f07be 0xf7a04bc11300fe 0x93a04dc00f020a 0x61428789d10762) (w 0x286073837c813f 0x2ae10281e30419 0xde2958651006d 0x151c057c28d0b85))) (q (q (w 0x132c0a640bb841a 0x31e1118b3e817b 0x33e2e684cd0d31 0x130c0da82cd0401) (w 0xad40898a0f05b2 0x216a069c5c7065a 0xa440740ed8a2a 0x40e29c883681f3)) (q (w 0x3207cc0f91085 0x194007400d8d7a 0x2b545978874821f 0x4c41f411b8cc2) (w 0x4c404412990ba 0x8a41ce412d8ffa 0x206c009880e826b 0x20ec009884e8277)))) (q (q (q (w 0x52616b853c8283 0x25a0a6c1bd100d 0x91408f414f89c6 0x3e607c883a82b7) (w 0x39020aec103105d 0x57e34f8347133a 0x58642b80131079 0x21820b2c021103d)) (q (w 0x10720b3c8410026 0x13cc60841739602 0x66611f82328307 0x20720cec06f1015) (w 0x71e40f81af847e 0x20820e5c0091179 0x40a0e6c80b0052 0x100c07c81a30002))) (q (q (w 0x6ec01782c88207 0xf6a017c5830ba6 0x1c64125869f0c3a 0x46c41141bb8622) (w 0x207a08dc81d0ff2 0x2441c41d78466 0x202c25c881c83b3 0x6e00d882083c7)) (q (w 0x7ae2688bf71c55 0x27a0f6c5111835 0x13940f6409f82b2 0x56635c849507fe) (w 0x20aa0f6cc4d1015 0x12b428c41f18012 0xe0c3c741f38862 0x80e0e688288403))))) (q (q (q (q (w 0x20a2107c48b1051 0xc441e141038206 0x2cac1bb878e8423 0x1b7423587f9104a) (w 0x20ac4f6882911c6 0x26a109c80b0026 0x36c0d384711102 0x26e22c841f08d6)) (q (w 0x1c041c18387001d 0x9410942158cba 0x238c36e82150136 0x11ac20f84591052) (w 0x12610780db0092 0xcf462e81630439 0x14ac36580f103a2 0x3a0e8c6530cba))) (q (q (w 0xeec05d825d13e2 0xb9c01b81a90652 0x69c329865d0a56 0x11636080448177) (w 0xc4423f80e108ad 0x1243e841a98b8e 0x4545f884868427 0xa04022880a842b)) (q (w 0x84c0d3804f1042 0x85e414800102ca 0x40b282811041 0x8860d48824843f) (w 0x1b40a8865d0c5e 0x289c25d846901ae 0x40b2821f09f6 0x73c023421f904e)))) (q (q (q (w 0x123410e81250506 0x3c088808b087a 0xab406080dd02e2 0x27e415d8daf0572) (w 0x87c40581cd03fa 0x69c4148653042e 0x8543fc40478426 0x11e414848b008e)) (q (w 0x13cc3d686e908cd 0x18f436e80b305da 0x46427788cf0c6a 0x2084140880b0d82) (w 0x107c02785af1056 0xa040b2404f8026 0x1c0c280408b8002 0x1df408740b3845e))) (q (q (w 0xfaa087c41f06e2 0x13cc04985ed07da 0x1b7410e850d0706 0x31ec15689810922) (w 0x28c27984088127 0x1ee402b8065030e 0x271c092800f046e 0x123404980c101ba)) (q (w 0x14ac60c810f069e 0x81c3d480b3104a 0x107c32981fd02e2 0x24e000816509f6) (w 0xb2c08581830739 0x28e1b58543021e 0x13cc0c180650dd1 0x37c33a8bf88217)))))) (q (q (q (q (q (w 0x42c36e83c7056e 0x2cc412865d0146 0x61c0b882070f52 0x6c452483270f72) (w 0x202c0498195035a 0x4045882702ca 0x22e0278a39083e 0x1b4412865d02a1)) (q (w 0x12ec23481a901ae 0x209c41081cd144e 0x13c51c808b0042 0x13e02388290426) (w 0x93455780a50325 0x14412d807b03c2 0x1df4379809700fe 0x44c330841f06e2))) (q (q (w 0x14615581731602 0x50c1ec86831319 0x5a410d824d0a4a 0xddc02681e10abe) (w 0x184c27987ad07da 0x124425b86dd0a1a 0x5cc0da80511302 0x107c329871f1602)) (q (w 0x16bc4f682ab0cc2 0x1df461f404d8226 0x374007841f087a 0x10ec0ff405181ae) (w 0x35c06e800f0dba 0x1a340d68a0880db 0x134028806d03ba 0x67405480690226)))) (q (q (q (w 0x208432985f70b5e 0x46c3fc8661104a 0x12419284290a5e 0x1264148047009e) (w 0x155c1f980c70881 0x9e46e28c6717d6 0xa2a026c5c700d2 0x1344058b5501ba)) (q (w 0x27b44128049104e 0x46c19287f91042 0x10a4297804f02ca 0x83c02388290002) (w 0x6606e8018808f 0xe74007848918c9 0x238c22c88810132 0x12606d809b08d6))) (q (q (w 0x122026c303008d 0x12600a81a70ca6 0x2ac10681910ad1 0x1b141f1829f040a) (w 0x69c0e882d70536 0x27e42a340498092 0x134405404f8b32 0x139c26e813480a3)) (q (w 0x1ee0fd805080db 0x38a03fcdaf187d 0x12016c4a9005a 0x369c180817f05f6) (w 0x61c03e40058622 0x73c665807707da 0xa7c10280ab041a 0xe5c08b80470536))))) (q (q (q (q (w 0x202a03bc1a705ae 0x20946de8077000a 0x59441081d10cca 0x209c02382c5103e) (w 0x199c06786a2800b 0xc5418b86651042 0x11c62d85c713ea 0xa0405d880a80fb)) (q (w 0x11c33f8821104a 0x142fb807d103e 0xca40fe810e80fb 0x15fc40f88250a56) (w 0x140d3807d0aee 0x272002c07b02ca 0x208403ec0eb017a 0x8d403b408b808e))) (q (q (w 0xb1402888271056 0x1ec002808b0896 0xb4c060889c80a3 0x81402b81b519e6) (w 0x194c16b829b041a 0x208203bc0eb034e 0x3794053405180a2 0xf9c06481230186)) (q (w 0x22e0758171040e 0x2084028807b000a 0x207c024880a800b 0x141628827009a) (w 0x30c6f2873e8093 0x48c66282fb097e 0x1dc405816f1966 0x124413804701d6)))) (q (q (q (w 0x1fc374404980f6 0xc240c584e3085a 0x202c05d882518b6 0x107c23480190606) (w 0x69c33f881f02ca 0xd4a028c5f7008e 0xca41dd8309015e 0x14ac1738037189e)) (q (w 0x202c0c580f7104a 0x1342fb81a70cfe 0x21ca01bc051008e 0x147c3dc816d16da) (w 0x1de415880b0d7a 0x124028804d006e 0x160d3807b000a 0xde0b285531049))) (q (q (w 0x342467384511c95 0x3ac3ad89450836 0x28ac18087270093 0x14625f82fb198a) (w 0x72403fc3a50ba9 0x12a46658ab9126a 0x14bc0f1882107ae 0x11c41386650852)) (q (w 0x2082049c81f02ca 0x24c21481e302e2 0x12ca049c827103e 0x325c174409788d2) (w 0x2ae449a81c905fa 0x14bc1eb81570952 0x26e04980470cca 0x1574216862518d9)))))))) (q (q (q (q (q (q (q (w 0x138c0c580a38612 0x20940df8c5b0b8e 0x202c04d882108d2 0x29602380930b16) (w 0x1c8c16987590141 0x15742d185350c4a 0xc5418b86670ac2 0x20fc0df8c5b0b8e)) (q (w 0x138c05140a18b16 0x20940df8c5b0b8e 0x5ac0b8882108d2 0x24c2c580a1014a) (w 0x3a049c165008e 0x2ec41d6842305c6 0x208423485fb0032 0x24c20f865d0136))) (q (q (w 0x26e0b8807a8033 0x6404d80971041 0x140268093103e 0x33ca00cc16500f6) (w 0x25e07580938b7a 0x824072808d1761 0x24c3628057136e 0x209404e882100da)) (q (w 0x11c07588271016 0x1684258406d83d2 0x1840248767011b 0x3ac642809700ba) (w 0x14023806d03d6 0x1b603d8019009a 0x36cc6a48c311a25 0x1aec4f68825037e)))) (q (q (q (w 0x209c415880b046a 0x13400280eb0896 0x24e036807b0032 0x24c03d808b0031) (w 0xb542e582c28137 0x162c07581bf1a92 0x2541b583e4813b 0x1af419a84e909b6)) (q (w 0x2084405882b0cae 0x26c04e88250a56 0x11c03d8019009a 0x16002809300da) (w 0x1f4200cc6bd0a3d 0x143fc406d9b12 0x28ac39a872c800b 0x5c44b782070f52))) (q (q (w 0x74c01f84368127 0x194c160800f008e 0xfe0d382ab00ce 0x17dc04ac0a9086d) (w 0x34c405409b808e 0x2c40f882502ca 0x1404d804d104e 0x17dc054880a8137)) (q (w 0x11c049803e8143 0x28e02680a1104e 0x1a743df81b50a45 0x1b1c0338bed13b6) (w 0xfc155867f1022 0x1340508827008e 0x1ec002809b0146 0xfe400b40678d22))))) (q (q (q (q (w 0x1dc40c5803902da 0x27d439c8767072a 0x209440580ef18b6 0x2c0f5808d00ce) (w 0x28441380a3007e 0x26c03d8047009a 0x26dc0914017800a 0x24400c808702d6)) (q (w 0x5c40588211056 0xaac005804d0146 0x26c03d8005007e 0x14005803f13da) (w 0x69c4fc8a3a800b 0x25d4233401785ae 0xab415f87690c86 0x834029835d02ee))) (q (q (w 0x12a43298031020a 0xb5c0d387790a52 0x1cc23a4031800a 0x1de42948031001e) (w 0x69c00286530132 0x13c49a403185ae 0x194c01887e100b6 0x20a416b81a7000a)) (q (w 0x14004881f002e 0xe60bb84048063 0x209a01fc311120a 0xc4448280398072) (w 0x594002881d0ff2 0x1c143b040318062 0xa9c599837d01e6 0x247416a85d10aaa)))) (q (q (q (w 0xc440df80b91656 0x136581821c808f 0x11e4f6804702c9 0x20942d7865310d2) (w 0x13e2d7865310d2 0x132023c0471049 0x11c01d85410bc2 0x28d42d7804f035a)) (q (w 0xc43fc80050ca6 0x9e46c74031903e 0x136002881c808f 0xc418889050072) (w 0x1f4414887f902ca 0x1462681c68063 0x38ac28240398896 0x22ec20986650542))) (q (q (w 0xe43fd814d037a 0x17dc22580050a5e 0xe40e58a348073 0xe601880050896) (w 0x13e2f98005035d 0x20a407e840710b9 0x72c41c88610b6a 0x14004844b009e)) (q (w 0x20a40238710809f 0x2012023cc4d0622 0x2182029c7fb0102 0x14c02388390102) (w 0x240188039009e 0x7b411f4039800a 0x24012880d1036 0xc1c01887d1000a)))))) (q (q (q (q (q (w 0x131c03f40318072 0xe61eb85070a1a 0x1fe4018874b0099 0x194c06282b88063) (w 0x5c4134047800a 0x11b410840179052 0x13411f881f1042 0x27a027c0170062)) (q (w 0x2044058805388da 0xc4012881f009e 0x1f44026823f1052 0x11b41088816809f) (w 0x212c3ee88410052 0x20a40188017009e 0x213a00bc04d047e 0x8fc40f813d00a6))) (q (q (w 0x1f82027c03117e6 0x13c3eb8399010a 0x20a401880050ca6 0x5c0b38017009a) (w 0x208200bc04d047e 0x9421b404f8062 0x1a6a00bc7d1002e 0x150401d85c51436)) (q (w 0xee00286530b5e 0x20a4029c6bf00a5 0x79c2f0821c80b7 0x1f6a033c0050d96) (w 0x207c593806700b6 0x20a411f85af0d7e 0x69c16b804680b7 0xbec180818c80cf)))) (q (q (q (w 0x28ca03dc8671802 0x8ec0ef407f8cfe 0x17142b68c0900f6 0x6c422440859802) (w 0x40427184ed0bae 0x1974078858d08da 0x163432e80848123 0x19c188807f0a56)) (q (w 0x13400b804f00b6 0x1fc048812880ff 0x13c02681a3002e 0x1fc048881480ff) (w 0x1fe0278025002e 0x1ec13181b70f3d 0x1e7402d407b8622 0x1340d1807f004a))) (q (q (w 0x77a03fc017009e 0x2162b68c091296 0xe7c600831707e1 0x38040f383730b8a) (w 0x12940e485990362 0x199403882fd126a 0x5640d187e10faa 0x1fc3ed852b0b1a)) (q (w 0x14329852f00b6 0x16e0278017009a 0x11e0d382e7008d 0x138c31c82f108e5) (w 0x1974236852b0202 0x210423680718402 0x1343ee804f0346 0x1fe02d801710b2))))) (q (q (q (q (w 0x147403d80e10ee5 0x4406c80471472 0x30f418084c308e6 0x11b432e807f1052) (w 0x68c0b383111082 0x21643ee8025102e 0x13400b804f00b6 0x1afc0a440118ca6)) (q (w 0xc0c02781a71052 0x189c0f9881c802f 0x364416a891d01ea 0x14bc05c85830ba2) (w 0xc442258031000a 0xec414405b837e 0x59402d8311104a 0x4400b83030896))) (q (q (w 0xee0028078802f 0x13a02dc9550a31 0x5e00b80798076 0x1ee21a81c90709) (w 0x1fe40580291051 0x26600b8091809e 0x174407a862700b5 0x300443382d5059e)) (q (w 0x16e0df85830cca 0x8f4257807b1269 0x13402d8315062e 0x45c22580310a5e) (w 0x264332801100ce 0x163429580848023 0xee4700405b8cba 0x58c304860b073a)))) (q (q (q (w 0x16c2f0821d06b2 0x1974271818b064e 0x209429586cb01e2 0x194c008880b0d8a) (w 0x5940338017009e 0x209c027803b0896 0x1ec421940118ff2 0x188c462847c802f)) (q (w 0x111c2ae8481079a 0x3d42c585c70a02 0xcca01dc1bf045e 0x6a202dc4111316) (w 0x112c3e8880b1146 0x20a4317804f0052 0x209401880110bee 0x142203dc04700cf))) (q (q (w 0x1b2428781851116 0x13c348802508da 0x1f4400885f70cfe 0x70c0dd407b80f6) (w 0x171c18887af04ea 0xbdc1b140858022 0x134c3bd87830da6 0x19ac2ad83cd08fa)) (q (w 0x2444073861d0c3e 0x171c43e869b1566 0x18bc04280908133 0x24622580110bee) (w 0x8f428c895f0b49 0x45c333880b0316 0x171c33283a3115a 0xc40428091009a))))))) (q (q (q (q (q (q (w 0x17dc317844b009e 0x11c412807b0022 0x442258036808f 0xa440a4037808e) (w 0xdc0ae803b10b6 0x14297858b00ce 0x11c22580110062 0x228c0384029809e)) (q (w 0x13c22580310fa2 0x36b2014c8290052 0xa400882790622 0x99c3954029808e) (w 0xa4101403784e2 0xee18180298062 0x300443385cd0a31 0x10d40908bd6809f))) (q (q (w 0x2340274067894e 0x942258031047a 0x1440e803b1016 0x19a027c0110052) (w 0x32c257808d0fea 0x202c01287d1009e 0xec002852f103a 0x4402380290b16)) (q (w 0xa60b2801180f2 0xa400481a3109d 0x1400881d90062 0xa606c80888023) (w 0x11ca008c0110ff1 0x1db400840298052 0x256c0d680408063 0x31c0c7402b8056)))) (q (q (q (w 0x2fac6e288a10aae 0x160413c80690a5e 0xee2e380310022 0xaa01cc0391269) (w 0x1f4400886610ca6 0x712015c0110226 0xd6c36d849f082e 0x3952020c7530a66)) (q (w 0x1c9c020870f00ba 0xc4297826d114a 0x1046f74047809a 0x7e40fa805d044e) (w 0xc3420e81b5008e 0x2fac155852f0612 0x44034804d1692 0x332020c0310b06))) (q (q (w 0x12442868507099a 0x14bc02d83f50d1a 0x1a455d86610ca6 0x1042d7804d0022) (w 0x45c0028477104e 0x20a4008802b0226 0x4400588251042 0x145c1ef402b8042)) (q (w 0x27bc0a78cfd0c7e 0x1061a6830918e6 0x33f431f83ff07b1 0x443308c7313de) (w 0x44c13085af0d7e 0x1afc08980410022 0xc433080691052 0xac41380110016))))) (q (q (q (q (w 0x2c01d88248057 0x86010802b0022 0xae33284a10071 0x2172010c3030041) (w 0xc4008800b01f6 0xe6004800503b2 0xa12010c021103d 0x14bc00183010056)) (q (w 0x8fc018801100d2 0x1340d18021009a 0x8400280390042 0x1604189803a8057) (w 0x20cc0ec80310056 0x84008800b000a 0xac01880210102 0x4419d80059016))) (q (q (w 0x44047804c8017 0x16002800b0062 0xdd41ef80330df1 0x5423581010dba) (w 0x195406d88e31336 0x28d43e88005083e 0x40463f8b228017 0x195406d899b08d6)) (q (w 0x2072008c005083e 0x1f3a005c81f0016 0x2c406880f0022 0x9fc02f81248017) (w 0x39c537872f00b2 0xbe413587270db2 0xc4447a8adb0446 0x2c14087f88023)))) (q (q (q (w 0xe2a005c8211016 0x24ba00ac65504ba 0xf4010c11517e2 0x2074002865500da) (w 0x3740d282be8057 0xac00540318caa 0x1954010400b903e 0x2e00588208043)) (q (w 0x9a2015c0051045 0x14341a684cd125a 0x2fc0bb82f91766 0xce18889050852) (w 0xe63fc800b0056 0x9a434d836110d5 0xbfc17c84cd004e 0x2ecc2bd834d0a1a))) (q (q (w 0x241401584a302ee 0x1fe400580390622 0x1fe4005803f1042 0x127c71940279042) (w 0x37ac1b280168073 0x22ca00bc2f90db6 0x1d40c0812f0182 0x9e013880a8077)) (q (w 0x20a416e856b1601 0x198415583030226 0xc0417d8108807f 0x4ac2128df08083) (w 0x117c233804b0432 0x15bc4ad800f0366 0x15f412c892f01b2 0x11e002864f0cc2)))))) (q (q (q (q (q (w 0x133402088290fa2 0x2fac55d8bb30986 0xfe034803f0226 0x141c28684cd0741) (w 0x15ac15c85870182 0x44c16e8b010342 0xaac214803f007a 0x9c034800b0cc2)) (q (w 0xc842194027800a 0x251408f8417016a 0x7e40fa805d0a66 0xd1c003853a807f) (w 0xbac13c86fb03de 0x335c1fe8380800f 0x6d401f869302be 0x1c1a6830918ea))) (q (q (w 0x124424d84ad0ec6 0x1d7c3ba835b0106 0xbac39587270dee 0xbfc5f58b490556) (w 0x56c09288770606 0x193c034811f01c2 0x202c0138820800f 0x222401d87bc804f)) (q (w 0x9a4232836116fe 0x13341a6850d05f2 0x5d42518177080a 0x20ec1888905107a) (w 0x1014019403b800a 0x1f5401d858902ee 0x203c1888905107a 0x14013883b0016)))) (q (q (q (w 0x9c005883b0e96 0x74c64582bc8067 0x193c2b58b0105b2 0x3fc15583031052) (w 0x2d745f2403b8faa 0x16245f5803902ea 0x20ec034883d0076 0xcc3fe81e5000a)) (q (w 0x9c407883d1076 0xd52005c0050016 0xc9a013c29b0d82 0x9e02280270342) (w 0xce5f8845b001d 0x149c2bc8b510831 0x1ac26181268073 0xd401c882500ca))) (q (q (w 0x14411882710f6 0x97441382070066 0x107c0b88829004e 0x9e40e800b03f6) (w 0x174c30a82f31049 0x235414d869b0b8a 0xfb41d2894d192e 0xc1417e85991996)) (q (w 0x141c49a84c7099a 0x1425481710cca 0x9c40e80210ff2 0x86410800b03f6) (w 0x14005803d03f5 0x2a010c8210042 0x2ba4010874b03f6 0x2e40f88210016))))) (q (q (q (q (w 0x2c010c1991051 0x9c2f9880a804f 0x1a9400540278016 0xd600088188067) (w 0xce00581450065 0xe601981af0015 0xe40fd807d00dd 0x18da01dc0270016)) (q (w 0x132c2c28d5509f2 0x1f4a020c59b0cca 0x941a2801d04ca 0x3744418401d800a) (w 0x99440e4045800a 0xa022c4cb008a 0x1441888010086 0x742fb80450082))) (q (q (w 0xec01380330072 0x14c001c8210016 0x460b780108017 0x4cc09c80731111) (w 0x4dc4ec83be803b 0x11b40c281011a22 0xce3e88003004f 0x103c3e284e30051)) (q (w 0x11b4108805310b2 0x305a014c3110006 0xe60c4814719fa 0x20a401980290fa1) (w 0x272c0074029903e 0x15f414b80d90a26 0x24bc12c856f008e 0x2c4028661020e)))) (q (q (q (w 0x1f44327800308da 0x20a440f80290066 0x2e3e882910606 0x3a441440118022) (w 0x29bc5b240298006 0x36fc48e82d5032e 0x13ec29381bf005e 0xbe2c483110006)) (q (w 0xe2019c17910c5 0xcc41487b909c6 0xa440e802f104a 0xac00580030022) (w 0x75467140118606 0x109c08682b31412 0x4542b58a53001e 0x1432782ab0cc2))) (q (q (w 0xbe07487fa8053 0x4441480290ff1 0xbc143881c8067 0x2dc072402f9052) (w 0x47c0ad87b9151a 0x2d2408b823d10ee 0xbc3fc806909c6 0xc01988290d7e)) (q (w 0x2e18180110016 0xc008c4631015 0x2e40f800b005f 0xd3402b82610415) (w 0xb7c07080690246 0x197c0ea82db0612 0x2c41340338556 0x2fc42a68cd88017))))))))) (q (q (q (q (q (q (w 0x138c03285d70bf6 0xe6234841f0caa 0x61423780db0039 0x1f4400181a3103a) (w 0xbcc06a401d8016 0xb54563855901da 0x534075831110fa 0x6541b3403b8896)) (q (w 0x1644ad8753024a 0x68c2bd806917ca 0x1a42d582730006 0x3b4015800b0af6) (w 0x112c0aa803b0066 0xc0c00580030346 0x112c27d81028067 0x74019802e8077))) (q (q (w 0xbe010800a803b 0x10602a80338606 0x1243b384d10e41 0x25c068805d00c2) (w 0x2c01580eb190a 0x10400184fb0036 0x209c00e8033005e 0x311a00ec5530017)) (q (w 0x80467e851b07da 0x193c1a683f5104a 0x11b40c284e30622 0x7400582790202) (w 0x162c001881f004e 0xc40f800b004e 0xc0c3fc88290fa2 0xa5c28989ca803b)))) (q (q (q (w 0x3642b7800f1946 0x41c49782590afa 0x193c001846d0cc2 0x28d43e8801d103e) (w 0xc2348220803b 0x26441240278016 0xc27d8027103a 0x9e00e800b0622)) (q (w 0x5a017c0390005 0x4fc0ad826f0f02 0xc4408b823d02de 0x1544017881d0016) (w 0x16141888ab3004e 0x1fe4005801d0056 0x9e46d6801c802f 0x1fe4188800b002e))) (q (q (w 0x9e0148828802f 0x2a9401f8695000d 0x1c2c0cf8829103a 0x89c6f786d90e4e) (w 0x7e40fa805d00c2 0xc34143841d036a 0x9e45f5834d0612 0xc27d80270b16)) (q (w 0x1a4155801d0016 0x1fc40f8303002e 0x127400540038006 0x8400180078056) (w 0x1e0b28003800e 0xc0f888290002 0x25644c6400b8606 0x20aa007cbf1001e))))) (q (q (q (q (w 0x195400740178006 0x7dc19c400f8cb6 0xc400781d305b6 0x3e32d82ab0caa) (w 0x115200ec483000d 0x52c2618d1302a6 0xaea010c0eb05e6 0x36ea013c2ab0caa)) (q (w 0x33143b385b30e1e 0x5ec5be878510e6 0x202a014c52701d6 0xa4412402f8016) (w 0x2ffc0108b850e52 0x5ac0fd88230ff2 0xbc35d8bcf1052 0x5c009881f0002))) (q (q (w 0xc002882703b2 0x36c25481b88043 0x1f3a014c0051026 0x1fdc01a80290116) (w 0x840ec800b101e 0xa600180170026 0x441480250059 0x140458800804b)) (q (w 0x1c5400f819a805b 0x131438e830514b2 0x16142cd81710952 0x44148025005a) (w 0x76400b8029000e 0x208200fc0030042 0x2c00f88270022 0x8600f88208023)))) (q (q (q (w 0x1832012c03b01f1 0x29644ea8b790046 0x5b40ca8123023e 0x7ec07587b900ee) (w 0x1c015859b0b0a 0x1fe4001800b0032 0x2c0178021004a 0x5c0098011003e)) (q (w 0x14fc312860e8017 0x9a008c00314fa 0x75464883390342 0x14b4007401f8556) (w 0x5c0ec800b003e 0x22005c003000a 0x2e00b800b0852 0x4c000811d1081))) (q (q (w 0x762000c0171052 0x10dc000400f8006 0x142000c1fb001e 0x2c01e80eb02fa) (w 0x2d043dc400f800a 0x59400788d31016 0x1fe2007c0030016 0x75c414800f012a)) (q (w 0x209c00b80010026 0x2b40b2400f9042 0x4001800b0ff2 0x17142b988248003) (w 0x13a400683350f22 0x202c002800b1046 0x3c00b87f90002 0xc0c00d4001904e)))))) (q (q (q (q (q (w 0x416284011052 0x5c00784fb104e 0x2a000c00303b2 0x740ec400f8b16) (w 0xf40a040138006 0xc00580050037 0xc0028160803b 0x1dd40e08600803f)) (q (w 0x99c13d80370bb6 0x2c001859b001e 0x8e00980548043 0x1ea41038a2b1161) (w 0x4226817107ce 0x8c00e844b029a 0x6c01140258016 0x6e00580050006))) (q (q (w 0x20ac00ac5a90029 0x94155801b006a 0x9600181d90026 0x740008093108d) (w 0x1600580050046 0x9e00580631afd 0x845548e51158d 0x4c007827104ce)) (q (w 0x2c00180010b36 0xfe44dd8b5a8043 0x1e9430381ab1672 0x4601380110042) (w 0x166c045809d05fa 0x40078013000a 0x8c00e80eb004a 0x1ffa002c0030016)))) (q (q (q (w 0x9400080050126 0x160058023003a 0x2c00080930045 0x213c00a8810803b) (w 0x940ec8013003a 0xc00d80050556 0x13ec0098202800b 0x2a5c0984015800a)) (q (w 0x2a642e5819706ee 0xe442e81bf0ae6 0x3c422846909c6 0x140ec80130002) (w 0x6e0058003003e 0x17140ed826106b1 0x6c35e800d066a 0x4ec00f812d0316))) (q (q (w 0x5400280130002 0x202a00dc0030016 0x274008401d8026 0x13ec009880901d6) (w 0x3c01182fd000a 0x4015859b0036 0x3e001800b002a 0x8400685c503b5)) (q (w 0x7400787f9013a 0x1427d802b05fa 0x6c00a80010046 0x1ee2000c0030016) (w 0x5c00c8087004e 0x8c0098007003a 0x10a400082ab000a 0x400480168003))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h26 h28 h30 h36 h44 h58 h59 h60 h64 h79 h92 h100 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u90 := (R (R (R Z4038 u26 26) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4057,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1028,Z2046,(R (R Z2880 u64 64) u184 184)⟩,⟨(R (R Z298 u69 69) u78 78),Z1206,(R u37 Z2287 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z545 79),(R u30 Z1515 30),Z2444,Z3427⟩,⟨(R u79 Z808 79),(R (R Z1789 u33 33) u36 36),Z2654,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4105 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨Z400,Z1231,Z2341,Z3251⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1578 u15 15),Z2486,Z3506⟩,⟨(R u90 Z920 90),(R u37 Z1906 37),Z2767,Z3825⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4129,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1133 21),Z2165,(R u121 Z2941 121)⟩,⟨Z459,(R (R u90 Z1339 90) u94 94),(R Z2377 u78 78),Z3305⟩,⟨(R u79 Z656 79),(R u79 Z1598 79),Z2574,Z3608⟩,⟨Z946,(R u101 Z1940 101),(R Z2802 u117 117),Z3910⟩⟩,⟨⟨⟨Z155,Z4164,Z155,Z155⟩,Z1182,Z2219,(R u121 Z3041 121)⟩,⟨Z512,(R Z1392 u92 92),Z2414,Z3328⟩,⟨(R u79 Z771 79),Z1729,(R (R Z2619 u59 59) u179 179),Z3651⟩,⟨(R Z985 u81 81),(R u101 Z1996 101),Z2839,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1039 u92 92),(R Z2058 u100 100),Z2889⟩,⟨(R u79 Z331 79),Z1217,(R u101 Z2304 101),(R Z3207 u94 94)⟩,⟨(R u79 Z550 79),Z1553,(R (R Z2459 u64 64) u176 176),Z3449⟩,⟨(R u79 Z812 79),Z1811,(R u60 Z2662 60),Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4112 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1083 21),Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z404,(R (R Z1256 u17 17) u26 26),(R u14 Z2345 14),Z3259⟩,⟨Z600,Z1583,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3522⟩,⟨Z925,(R u37 Z1910 37),(R Z2776 u53 53),Z3867⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1144 21),Z2169,(R u121 Z2945 121)⟩,⟨(R u14 Z470 14),Z1353,Z2387,(R Z3312 u124 124)⟩,⟨(R u30 (R u14 Z683 14) 30),Z1614,Z2590,Z3612⟩,⟨(R Z959 u17 17),(R u37 Z1960 37),Z2812,Z3917⟩⟩,⟨⟨Z172,Z1190,Z2250,(R u57 Z3112 57)⟩,⟨Z521,(R u30 (R u21 Z1456 21) 30),(R u79 Z2418 79),Z3359⟩,⟨(R u79 Z776 79),(R (R Z1735 u33 33) u36 36),Z2639,Z3666⟩,⟨Z992,(R u101 Z2000 101),Z2849,Z4024⟩⟩⟩,⟨⟨⟨⟨Z35,Z4070,Z35,Z35⟩,(R u21 Z1046 21),Z2064,Z2906⟩,⟨(R u79 Z344 79),Z1221,Z2329,Z3211⟩,⟨(R u79 Z556 79),Z1560,Z2467,Z3493⟩,⟨Z823,(R u37 Z1875 37),Z2680,Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨(R u1 Z414 1),(R u121 Z1274 121),(R u14 Z2349 14),Z3263⟩,⟨Z613,(R u79 Z1587 79),Z2547,Z3546⟩,⟨(R u90 Z929 90),(R u101 Z1932 101),Z2791,Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4141,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1158 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨(R Z483 u26 26),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2399,Z3318⟩,⟨(R u14 Z689 14),Z1642,Z2594,Z3635⟩,⟨Z969,(R u37 Z1971 37),Z2823,(R (R Z3928 u36 36) u100 100)⟩⟩,⟨⟨Z179,Z1195,(R (R Z2270 u100 100) u124 124),(R u121 Z3132 121)⟩,⟨(R Z533 u15 15),(R u85 Z1488 85),Z2425,Z3382⟩,⟨(R u14 Z790 14),Z1758,Z2644,Z3690⟩,⟨Z1005,Z2020,(R Z2855 u117 117),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4077,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R u57 Z2076 57),Z2910⟩,⟨Z373,Z1225,Z2335,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z566,(R Z1574 u15 15),Z2482,Z3500⟩,⟨Z899,(R u101 Z1891 101),Z2753,Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1128 u94 94),Z2154,(R u121 Z2937 121)⟩,⟨(R u65 Z434 65),(R (R (R u90 Z1335 90) u92 92) u94 94),Z2366,Z3298⟩,⟨(R Z617 u92 92),Z1592,(R (R Z2562 u58 58) u178 178),Z3560⟩,⟨Z942,(R u101 Z1936 101),Z2795,(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨⟨Z146,Z4150,Z146,Z146⟩,(R u85 Z1168 85),Z2198,(R u121 Z3037 121)⟩,⟨(R u90 Z499 90),(R Z1388 u92 92),Z2409,Z3323⟩,⟨(R u79 Z751 79),(R Z1656 u94 94),Z2613,Z3644⟩,⟨Z980,(R u101 Z1985 101),(R Z2830 u53 53),Z3932⟩⟩,⟨⟨(R Z190 u100 100),Z1200,Z2276,(R u121 Z3144 121)⟩,⟨Z541,(R u30 (R u14 Z1503 14) 30),Z2429,Z3420⟩,⟨Z794,Z1782,Z2648,Z3697⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2033 u36 36),Z2862,(R (R Z4053 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4058,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1036 u92 92),Z2047,(R (R Z2881 u64 64) u184 184)⟩,⟨(R (R Z321 u5 5) u15 15),Z1213,(R u37 Z2290 37),Z3187⟩,⟨Z546,(R u30 (R u14 Z1516 14) 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3428⟩,⟨(R u79 Z809 79),Z1808,(R u60 Z2656 60),Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4106 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u30 (R u21 Z1078 21) 30),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨Z401,Z1235,(R u14 Z2342 14),Z3252⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1579 u15 15),Z2487,Z3517⟩,⟨Z922,(R u37 Z1907 37),Z2768,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4131,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1140 21),Z2166,(R u121 Z2942 121)⟩,⟨(R u14 Z460 14),(R (R (R u90 Z1340 90) u92 92) u94 94),Z2382,Z3306⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1599 79),Z2586,Z3609⟩,⟨Z954,(R u101 Z1941 101),(R Z2803 u117 117),Z3911⟩⟩,⟨⟨⟨Z158,Z4167,Z158,Z158⟩,Z1187,Z2220,Z3105⟩,⟨Z515,Z1393,(R u79 Z2415 79),Z3351⟩,⟨(R u79 Z772 79),Z1730,Z2627,Z3661⟩,⟨(R Z988 u81 81),(R u101 Z1997 101),Z2840,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4067 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1040 u92 92),(R Z2060 u100 100),Z2895⟩,⟨(R u79 Z334 79),Z1218,(R u101 Z2310 101),(R Z3208 u94 94)⟩,⟨(R u79 Z551 79),Z1554,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u79 Z813 79),(R (R Z1813 u97 97) u100 100),(R u60 Z2665 60),Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4113 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u30 (R u21 Z1085 21) 30),Z2124,(R u121 Z2930 121)⟩,⟨Z405,(R u121 (R u90 Z1265 90) 121),Z2346,Z3260⟩,⟨Z604,Z1584,(R u121 Z2516 121),Z3524⟩,⟨(R u90 Z926 90),(R u37 Z1911 37),(R Z2777 u53 53),Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4137,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1154 u151 151),Z2170,(R u121 Z2977 121)⟩,⟨(R u14 Z472 14),Z1355,Z2388,(R Z3315 u124 124)⟩,⟨(R u14 Z684 14),(R u30 Z1620 30),Z2591,Z3613⟩,⟨(R Z962 u17 17),(R u37 Z1961 37),Z2813,Z3922⟩⟩,⟨⟨Z173,Z1191,Z2253,(R u57 Z3117 57)⟩,⟨Z522,(R u21 Z1458 21),Z2420,Z3373⟩,⟨Z777,Z1755,Z2641,Z3668⟩,⟨Z995,Z2009,Z2850,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4071,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1050 21),(R u57 Z2067 57),Z2907⟩,⟨(R u79 Z346 79),Z1222,Z2330,Z3226⟩,⟨(R u79 Z557 79),Z1562,Z2471,Z3495⟩,⟨(R Z829 u78 78),(R u37 Z1879 37),Z2686,Z3816⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2934 121)⟩,⟨(R u1 Z415 1),(R u121 Z1277 121),Z2356,Z3292⟩,⟨(R Z614 u92 92),Z1588,Z2551,Z3551⟩,⟨(R Z932 u81 81),(R u101 Z1933 101),Z2792,Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1159 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 (R u90 Z2981 90) 121)⟩,⟨(R u90 Z488 90),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3319⟩,⟨(R u30 (R u14 Z690 14) 30),(R (R Z1653 u92 92) u94 94),Z2604,Z3639⟩,⟨Z970,(R u37 Z1972 37),Z2824,Z3929⟩⟩,⟨⟨Z181,Z1196,(R (R Z2273 u100 100) u124 124),(R u121 Z3137 121)⟩,⟨(R Z534 u15 15),(R u85 Z1490 85),(R u79 Z2426 79),Z3384⟩,⟨(R u14 Z791 14),(R (R Z1760 u97 97) u100 100),Z2645,Z3691⟩,⟨(R (R Z1010 u28 28) u148 148),Z2025,(R Z2856 u117 117),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4078,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u57 Z2080 57),Z2911⟩,⟨(R Z374 u136 136),Z1226,(R u14 Z2336 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z567,Z1575,Z2483,Z3501⟩,⟨(R (R Z904 u17 17) u26 26),(R u101 Z1895 101),Z2764,Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,Z2156,(R u121 Z2938 121)⟩,⟨(R u65 Z437 65),(R (R (R u90 Z1336 90) u92 92) u94 94),Z2367,Z3299⟩,⟨Z618,(R u79 Z1595 79),(R (R Z2563 u58 58) u178 178),Z3561⟩,⟨Z943,(R u101 Z1937 101),Z2796,Z3907⟩⟩,⟨⟨⟨Z147,Z4152,Z147,Z147⟩,(R u85 Z1169 85),Z2202,(R u121 Z3038 121)⟩,⟨(R u90 Z501 90),(R Z1389 u92 92),Z2411,Z3325⟩,⟨(R u79 Z752 79),(R Z1657 u92 92),(R (R Z2615 u59 59) u179 179),Z3645⟩,⟨Z981,(R u101 Z1986 101),(R Z2832 u53 53),Z3933⟩⟩,⟨⟨(R Z191 u100 100),Z1201,(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨Z542,(R u30 Z1504 30),Z2435,Z3422⟩,⟨Z795,Z1785,(R u60 Z2649 60),Z3752⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2034 u36 36),Z2863,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4061,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1037 u92 92),Z2051,(R (R Z2884 u64 64) u184 184)⟩,⟨(R (R Z322 u5 5) u15 15),Z1215,(R u37 Z2291 37),Z3205⟩,⟨Z547,(R u30 (R u14 Z1520 14) 30),(R (R Z2457 u44 44) u176 176),Z3430⟩,⟨(R u79 Z810 79),Z1809,(R u60 Z2658 60),Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4107 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨Z402,(R u57 Z1248 57),Z2343,Z3257⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1580,Z2488,Z3519⟩,⟨(R u90 Z923 90),(R u37 Z1908 37),Z2769,Z3865⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1142 21),Z2167,(R u121 Z2943 121)⟩,⟨Z463,Z1341,Z2383,Z3310⟩,⟨(R u30 (R u14 Z674 14) 30),Z1606,Z2588,Z3610⟩,⟨Z956,Z1958,Z2806,Z3914⟩⟩,⟨⟨(R Z163 u36 36),Z1188,Z2221,(R u57 Z3106 57)⟩,⟨Z516,(R u30 (R u21 Z1449 21) 30),Z2416,Z3352⟩,⟨(R u79 Z773 79),Z1732,Z2630,Z3663⟩,⟨Z989,(R u101 Z1998 101),Z2841,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1041 u92 92),(R Z2062 u100 100),Z2896⟩,⟨(R u79 Z335 79),Z1219,(R u101 Z2322 101),(R Z3209 u94 94)⟩,⟨Z554,Z1557,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3489⟩,⟨Z820,(R (R Z1814 u97 97) u100 100),Z2674,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),Z2135,(R u121 Z2931 121)⟩,⟨Z406,(R u121 (R u90 Z1268 90) 121),(R u14 Z2347 14),Z3261⟩,⟨Z606,(R u79 Z1585 79),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3525⟩,⟨(R u90 Z927 90),(R u37 Z1912 37),(R Z2778 u53 53),Z3871⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4139,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1156 85),Z2188,(R u121 Z2978 121)⟩,⟨Z474,Z1358,Z2390,(R Z3316 u124 124)⟩,⟨(R u30 (R u14 Z687 14) 30),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2592,Z3632⟩,⟨Z967,(R u37 Z1969 37),Z2814,Z3924⟩⟩,⟨⟨Z175,Z1193,Z2256,(R u57 Z3118 57)⟩,⟨Z528,(R u21 Z1462 21),(R u79 Z2421 79),Z3378⟩,⟨(R u14 Z788 14),Z1756,Z2642,Z3670⟩,⟨Z996,Z2011,Z2851,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4072,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2070 57),Z2908⟩,⟨(R Z349 u69 69),Z1223,Z2332,Z3227⟩,⟨Z558,Z1566,Z2473,Z3496⟩,⟨Z883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2697 u100 100) u124 124),Z3817⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,(R u85 Z1109 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨(R u1 Z420 1),(R u121 Z1280 121),Z2358,Z3293⟩,⟨(R Z615 u92 92),(R u79 Z1589 79),Z2553,Z3557⟩,⟨Z936,(R u101 Z1934 101),Z2793,Z3902⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,(R u85 Z1166 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 (R u90 Z2982 90) 121)⟩,⟨Z489,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2406 u15 15),Z3321⟩,⟨(R u30 (R u14 Z691 14) 30),(R (R Z1654 u92 92) u94 94),Z2606,Z3641⟩,⟨Z971,(R u37 Z1973 37),(R Z2827 u53 53),Z3930⟩⟩,⟨⟨Z184,Z1197,(R (R Z2274 u100 100) u124 124),(R u121 Z3138 121)⟩,⟨(R Z538 u15 15),(R u85 Z1493 85),(R u79 Z2427 79),Z3385⟩,⟨(R u14 Z792 14),(R (R Z1761 u97 97) u100 100),Z2646,Z3694⟩,⟨(R (R Z1011 u28 28) u148 148),Z2026,(R Z2858 u117 117),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4103 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2086 u33 33),(R u57 Z2923 57)⟩,⟨(R Z375 u136 136),Z1228,(R u14 Z2339 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z587 u44 44) u140 140),(R Z1576 u15 15),Z2484,Z3503⟩,⟨(R Z906 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2765,Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4125,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1130 21),Z2158,(R u121 Z2939 121)⟩,⟨(R u65 Z441 65),(R (R (R u90 Z1337 90) u92 92) u94 94),Z2369,Z3300⟩,⟨(R u14 Z625 14),(R u79 Z1596 79),(R (R Z2565 u58 58) u178 178),Z3604⟩,⟨Z944,(R u101 Z1938 101),Z2797,Z3908⟩⟩,⟨⟨⟨Z149,Z4153,Z149,Z149⟩,(R u85 Z1170 85),Z2217,(R u121 Z3039 121)⟩,⟨(R u90 Z505 90),(R Z1390 u92 92),(R u79 Z2412 79),Z3326⟩,⟨(R u79 Z756 79),(R (R Z1658 u92 92) u94 94),(R (R Z2616 u59 59) u179 179),Z3647⟩,⟨Z982,(R u101 Z1987 101),Z2837,Z3936⟩⟩,⟨⟨(R Z270 u5 5),Z1202,(R u37 Z2281 37),(R Z3155 u117 117)⟩,⟨(R u79 Z543 79),(R u30 (R u14 Z1510 14) 30),Z2437,Z3424⟩,⟨Z796,(R (R Z1787 u33 33) u36 36),Z2651,Z3754⟩,⟨Z1016,(R Z2037 u36 36),Z2869,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4063,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1038,Z2057,(R (R Z2885 u64 64) u184 184)⟩,⟨(R (R Z326 u5 5) u15 15),Z1216,(R Z2299 u173 173),(R Z3206 u94 94)⟩,⟨Z548,(R u30 (R Z1522 u26 26) 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3447⟩,⟨(R u79 Z811 79),Z1810,Z2660,Z3767⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4110 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 (R u21 Z1081 21) 30),(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨Z403,(R u57 Z1251 57),(R u14 Z2344 14),Z3258⟩,⟨Z592,(R u79 Z1582 79),(R u57 Z2490 57),Z3521⟩,⟨(R u90 Z924 90),(R u37 Z1909 37),Z2770,Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4133,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1143 21),Z2168,(R u121 Z2944 121)⟩,⟨(R u14 Z466 14),Z1352,Z2385,(R Z3311 u124 124)⟩,⟨(R u30 (R u14 Z681 14) 30),(R u30 Z1608 30),Z2589,Z3611⟩,⟨(R Z957 u17 17),(R u37 Z1959 37),Z2811,Z3916⟩⟩,⟨⟨(R Z164 u36 36),Z1189,Z2222,(R u57 Z3111 57)⟩,⟨Z520,(R u30 (R u21 Z1452 21) 30),(R u79 Z2417 79),Z3353⟩,⟨(R u79 Z775 79),(R (R Z1734 u33 33) u36 36),Z2632,Z3665⟩,⟨Z990,(R u101 Z1999 101),Z2842,(R (R Z4022 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4069,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1044 21),(R Z2063 u100 100),Z2900⟩,⟨(R u79 Z343 79),Z1220,Z2325,(R Z3210 u94 94)⟩,⟨(R u79 Z555 79),Z1558,Z2465,Z3491⟩,⟨Z822,(R u37 Z1873 37),Z2677,Z3811⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1105 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨(R u1 Z408 1),(R u121 (R u90 Z1271 90) 121),(R u14 Z2348 14),Z3262⟩,⟨(R Z612 u92 92),Z1586,Z2541,Z3545⟩,⟨Z928,(R u37 Z1913 37),Z2790,Z3872⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4140,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 (R u90 Z2979 90) 121)⟩,⟨(R u14 Z477 14),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2394,Z3317⟩,⟨(R u30 (R u14 Z688 14) 30),Z1641,Z2593,Z3633⟩,⟨Z968,(R u37 Z1970 37),Z2815,Z3925⟩⟩,⟨⟨Z178,Z1194,Z2262,(R Z3129 u53 53)⟩,⟨Z532,(R u85 Z1487 85),(R u79 Z2424 79),Z3380⟩,⟨(R u14 Z789 14),Z1757,Z2643,Z3689⟩,⟨Z1001,Z2019,Z2852,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4075,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1060 85),(R u57 Z2074 57),Z2909⟩,⟨Z353,Z1224,(R u14 Z2333 14),Z3231⟩,⟨Z565,Z1571,Z2474,Z3498⟩,⟨Z896,(R u101 Z1889 101),(R (R Z2699 u100 100) u124 124),Z3818⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),Z2152,(R u121 Z2936 121)⟩,⟨(R u1 Z421 1),(R u90 Z1322 90),Z2361,Z3294⟩,⟨(R Z616 u92 92),(R u79 Z1591 79),Z2560,Z3559⟩,⟨Z941,(R u101 Z1935 101),Z2794,Z3903⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,(R u85 Z1167 85),Z2197,(R u121 Z3036 121)⟩,⟨(R u90 Z495 90),Z1381,(R Z2408 u15 15),Z3322⟩,⟨(R (R u14 Z693 14) u142 142),(R (R Z1655 u92 92) u94 94),Z2610,Z3642⟩,⟨Z972,(R Z1983 u167 167),(R Z2829 u53 53),Z3931⟩⟩,⟨⟨(R Z189 u100 100),Z1199,(R (R Z2275 u100 100) u124 124),(R u121 Z3143 121)⟩,⟨(R u79 Z539 79),(R Z1496 u94 94),(R u79 Z2428 79),Z3388⟩,⟨(R u14 Z793 14),Z1765,Z2647,Z3696⟩,⟨(R (R Z1013 u28 28) u148 148),Z2031,Z2859,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4104 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨(R Z377 u136 136),Z1230,Z2340,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1577 u15 15),Z2485,Z3505⟩,⟨(R (R Z908 u17 17) u26 26),Z1905,Z2766,Z3824⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4126,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1131 21),Z2164,(R u121 Z2940 121)⟩,⟨Z455,(R (R u90 Z1338 90) u92 92),Z2372,Z3304⟩,⟨(R (R Z644 u5 5) u15 15),Z1597,(R (R Z2567 u58 58) u178 178),Z3606⟩,⟨Z945,(R u101 Z1939 101),Z2798,Z3909⟩⟩,⟨⟨⟨Z152,Z4163,Z152,Z152⟩,(R u85 Z1171 85),Z2218,(R u121 Z3040 121)⟩,⟨(R Z507 u78 78),(R Z1391 u92 92),Z2413,Z3327⟩,⟨(R u79 Z767 79),Z1712,(R (R Z2618 u59 59) u179 179),Z3649⟩,⟨(R Z983 u81 81),(R u101 Z1995 101),Z2838,Z3938⟩⟩,⟨⟨Z285,Z1205,(R u37 Z2284 37),Z3158⟩,⟨(R u79 Z544 79),(R u30 (R u14 Z1514 14) 30),Z2439,Z3425⟩,⟨Z797,(R (R Z1788 u33 33) u36 36),(R u60 Z2652 60),Z3755⟩,⟨Z1027,Z2045,Z2875,Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
