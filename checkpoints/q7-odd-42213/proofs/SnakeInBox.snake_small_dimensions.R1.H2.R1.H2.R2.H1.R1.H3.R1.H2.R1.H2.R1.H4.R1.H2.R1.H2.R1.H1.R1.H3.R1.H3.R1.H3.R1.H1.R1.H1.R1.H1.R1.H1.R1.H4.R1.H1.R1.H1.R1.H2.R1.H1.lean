import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (lf 57349) (lf 11611185293) (lf 5704933395) (lf 3326221)) (node (lf 5167521805) (lf 1499191) (lf 1135030266232520908) (lf 3342661)) (node (lf 47832447000599) (lf 140200686117039) (lf 61029808136231) (lf 3391859)) (node (lf 53330676293649) (lf 1794255) (lf 1666398938913718322) (lf 53330676293649))) (node (node (lf 4630814725) (lf 11879702695) (lf 52232641470535) (lf 3375389)) (node (lf 44531361882121) (lf 104466222637210) (lf 15101321431) (lf 3473749)) (node (lf 14429642887) (lf 141300197744817) (lf 13429734148748914294828) (lf 3441023)) (node (lf 12148121765) (lf 15906611405) (lf 1711436586065559612) (lf 12148121765))) (node (node (lf 4764917767) (lf 12953460911) (lf 104576584825608357357961242) (lf 3260715)) (node (lf 84672462880915) (lf 8389107765) (lf 1585320401457348640) (lf 3440993)) (node (lf 12550627475) (lf 15369609413) (lf 69826438291503) (lf 1835104)) (node (lf 11745419399) (lf 16040714439) (lf 141304359002305) (lf 11745419399))) (node (node (lf 84122371432583) (lf 3557187603) (lf 6510321741) (lf 3506487)) (node (lf 5704687637) (lf 69823350956091) (lf 59930430971973) (lf 3457383)) (node (lf 855771900466610318) (lf 15503777927) (lf 13577312605488510992432) (lf 855771900466610318)) (node (lf 1532077) (lf 16174948559) (lf 3252619) (lf 1532077)))) (node (node (node (lf 1106053) (lf 15906218125) (lf 51132995510293) (lf 3522833)) (node (lf 112709673787525) (lf 1396146124410372118) (lf 69825498701915) (lf 3162443)) (node (lf 10256777044238822162438) (lf 12819292335) (lf 130857387475110) (lf 3187075)) (node (lf 12953329809) (lf 6241787981) (lf 1892567) (lf 12953329809))) (node (node (lf 13221568645) (lf 12819226791) (lf 1540278906820018198) (lf 3522845)) (node (lf 82209907429036952849055752) (lf 68723839311931) (lf 14967070935) (lf 3408215)) (node (lf 1261021641035644936) (lf 1153027620231151792) (lf 139104396091565) (lf 123154966773776)) (node (lf 15369412773) (lf 5436465223) (lf 140754468700348) (lf 15369412773))) (node (node (lf 13355786375) (lf 132504104607919) (lf 122060556427418) (lf 3522863)) (node (lf 46730922074131) (lf 139100906021045) (lf 141302345474257) (lf 3539297)) (node (lf 4093911061) (lf 125908377247941) (lf 140203907735759) (lf 1966192)) (node (lf 1035927981531652230) (lf 8781650092566125265038) (lf 141304224686305) (lf 1035927981531652230))) (node (node (lf 1122439) (lf 33538661834789) (lf 8389369941) (lf 3277119)) (node (lf 117110136283283) (lf 69823216705591) (lf 13134568226422340206628) (lf 3228009)) (node (lf 999903581619536014) (lf 13960265924) (lf 1153054011731837136) (lf 999903581619536014)) (node (lf 4094042157) (lf 16174948557) (lf 3350935) (lf 4094042157)))) (node (node (node (lf 872488965) (lf 4228259887) (lf 12544200348022960848916) (lf 3424537)) (node (lf 9731956871) (lf 1531963) (lf 69825364451415) (lf 3293515)) (node (lf 12282175639) (lf 35738356260897) (lf 1941613) (lf 3416479)) (node (lf 123708011454617) (lf 5167947789) (lf 8389615707) (lf 123708011454617))) (node (node (lf 13221666949) (lf 1450033) (lf 1794139) (lf 3309861)) (node (lf 7674638247921714299016) (lf 35738221977645) (lf 17114587343) (lf 3539287)) (node (lf 720660063086346376) (lf 1153027620096835744) (lf 1135037413527748780) (lf 1474612)) (node (lf 1368103) (lf 7449731143) (lf 1720444884832075870) (lf 1368103))) (node (node (lf 13355901063) (lf 106114751766673) (lf 6510321755) (lf 3391797)) (node (lf 1677893637) (lf 139100905971885) (lf 9445746397716005126304) (lf 3391845)) (node (lf 10478164998020239933460) (lf 56630687883271) (lf 1080995317645164718) (lf 10478164998020239933460)) (node (lf 11141415048) (lf 62127843434513) (lf 1157564759124345056) (lf 11141415048))) (node (node (lf 1122437) (lf 1387137825643986964) (lf 139103322218715) (lf 3408193)) (node (lf 117110136283269) (lf 11732696719070832541742) (lf 15839568036) (lf 3342703)) (node (lf 4362346521) (lf 13960265864) (lf 1153054011731607728) (lf 4362346521)) (node (lf 7315234853) (lf 132505178579089) (lf 3547567) (lf 7315234853)))) (node (node (node (lf 2483134469) (lf 7449468967) (lf 14765695124) (lf 3244315)) (node (lf 13892706439) (lf 8254873627) (lf 123710025195735) (lf 3342673)) (node (lf 118209782161559) (lf 11806208975238779502624) (lf 68727060930637) (lf 3539325)) (node (lf 55528894341157) (lf 14832771277) (lf 2072701) (lf 55528894341157))) (node (node (lf 2617319431) (lf 35737416605713) (lf 6241869851) (lf 3309863)) (node (lf 1543675923) (lf 68723839311917) (lf 53332690051105) (lf 3277151)) (node (lf 87971199107208) (lf 55531042021381) (lf 62129856897071) (lf 1736788)) (node (lf 1324087980348203014) (lf 14027448519) (lf 14093884496544365527102) (lf 1324087980348203014))) (node (node (lf 13745036271623) (lf 16174686353) (lf 53332555767885) (lf 3522869)) (node (lf 46730922074117) (lf 1135011022429913260) (lf 194620404039779) (lf 3539301)) (node (lf 10805764239) (lf 15503843527) (lf 62129856913489) (lf 10805764239)) (node (lf 483373) (lf 62128917192721) (lf 3162371) (lf 483373))) (node (node (lf 1253513) (lf 103366241058964) (lf 139103322218701) (lf 3522881)) (node (lf 30238247673875) (lf 106115691372719) (lf 1892455) (lf 3482023)) (node (lf 6510092321) (lf 745551) (lf 1007667) (lf 6510092321)) (node (lf 12685025453) (lf 132506252353681) (lf 3326217) (lf 12685025453))))) (node (node (node (node (lf 155653) (lf 15906218149) (lf 6107619411) (lf 3293455)) (node (lf 5167489029) (lf 34638307680295) (lf 1135030266232471756) (lf 3211591)) (node (lf 47832446984211) (lf 17114341567) (lf 13208364209916567371846) (lf 3424627)) (node (lf 10805780625) (lf 14631420108) (lf 2089191) (lf 10805780625))) (node (node (lf 9463472261) (lf 12819243183) (lf 52232641372183) (lf 3391773)) (node (lf 44533509398537) (lf 1548349) (lf 140202833862863) (lf 3490133)) (node (lf 1253401) (lf 141300197728433) (lf 139104396091621) (lf 3473791)) (node (lf 11611185285) (lf 14832738445) (lf 1711436585126035516) (lf 11611185285))) (node (node (lf 4765048839) (lf 11879702673) (lf 14967087323) (lf 3309867)) (node (lf 1220629) (lf 8389107757) (lf 12986944728738600452128) (lf 3473761)) (node (lf 14698111123) (lf 15369674949) (lf 69826438094895) (lf 139653010145376)) (node (lf 15503581351) (lf 13893165199) (lf 141304358904033) (lf 15503581351))) (node (node (lf 9731907719) (lf 3959873587) (lf 8389402717) (lf 3522871)) (node (lf 46732801122309) (lf 35738356211759) (lf 57731139018789) (lf 3506535)) (node (lf 999887088542466190) (lf 1035945575865442438) (lf 13577312605488510795824) (lf 999887088542466190)) (node (lf 1532079) (lf 14027448465) (lf 3260675) (lf 1532079)))) (node (node (node (lf 1204359) (lf 8707709976289488437388) (lf 1531274456545771588) (lf 3277079)) (node (lf 112161729937549) (lf 1396149973036613654) (lf 53332690001999) (lf 3195211)) (node (lf 10268893331) (lf 17114325167) (lf 62129454243941) (lf 3219847)) (node (lf 15100813457) (lf 7315529805) (lf 1892535) (lf 15100813457))) (node (node (lf 10000375941) (lf 16040583343) (lf 1540282755446259734) (lf 3178789)) (node (lf 114910844690577) (lf 4094124085) (lf 17114587355) (lf 3424599)) (node (lf 1261025489527685128) (lf 1153027620231151776) (lf 139104127590573) (lf 1179664)) (node (lf 15369281669) (lf 6376005711) (lf 139104060407996) (lf 15369281669))) (node (node (lf 11208351879) (lf 12953460909) (lf 1810525) (lf 3178801)) (node (lf 3556941843) (lf 106115557138605) (lf 1153045214564942032) (lf 3195235)) (node (lf 6241624097) (lf 1026937276964839556) (lf 140203907735727) (lf 2064508)) (node (lf 11879620745) (lf 1712209) (lf 141304224686273) (lf 11879620745))) (node (node (lf 9731907717) (lf 11363464594523139899412) (lf 8389369933) (lf 3309887)) (node (lf 99516071190661) (lf 69823216672815) (lf 13134550210374361710628) (lf 3309933)) (node (lf 999903581216882830) (lf 114362498449544) (lf 1153054011731837104) (lf 999903581216882830)) (node (lf 7315267629) (lf 14027432081) (lf 3416479) (lf 7315267629)))) (node (node (node (lf 1409359877) (lf 7449485359) (lf 1531274456545656852) (lf 3473689)) (node (lf 11745239183) (lf 4228358203) (lf 69825364418639) (lf 3342667)) (node (lf 14429659287) (lf 11806208975238779502624) (lf 68727060930661) (lf 3441021)) (node (lf 123708011454609) (lf 7315628109) (lf 8389615675) (lf 123708011454609))) (node (node (lf 7231862348606289805445) (lf 35737416622097) (lf 6376104027) (lf 3326245)) (node (lf 7674638256168252850316) (lf 4362575925) (lf 9371954918371161194702) (lf 3359067)) (node (lf 720660063086346376) (lf 1613893) (lf 1957999) (lf 1490998)) (node (lf 30239724199943) (lf 5302181903) (lf 1720444884832075838) (lf 30239724199943))) (node (node (lf 13356032135) (lf 132504104607917) (lf 68725718605909) (lf 3424565)) (node (lf 3556974613) (lf 864795044787683500) (lf 1153045214564843680) (lf 3424613)) (node (lf 10478164998020239933452) (lf 1468220762757849094) (lf 1144046262788145326) (lf 10478164998020239933452)) (node (lf 11812520072) (lf 62128917192781) (lf 1157564759124345024) (lf 11812520072))) (node (node (lf 10268844169) (lf 11363464594523139899412) (lf 139103053766869) (lf 3440961)) (node (lf 810731505810817156) (lf 106115691405495) (lf 129757741613220) (lf 3375473)) (node (lf 6509830169) (lf 13960249480) (lf 1153054011597390000) (lf 6509830169)) (node (lf 7315365933) (lf 16175079633) (lf 3383707) (lf 7315365933)))) (node (node (node (lf 4630618117) (lf 4228243471) (lf 14295793812) (lf 3277083)) (node (lf 13892968591) (lf 12819341499) (lf 140202833862875) (lf 3375445)) (node (lf 12282159251) (lf 1441187619047604256) (lf 68727060930605) (lf 3359103)) (node (lf 55528894275589) (lf 15906513101) (lf 68726792364093) (lf 55528894275589))) (node (node (lf 4764803079) (lf 62126769446957) (lf 6376087635) (lf 3162411)) (node (lf 1812127763) (lf 8389140541) (lf 53332555735073) (lf 3318163)) (node (lf 87971199090824) (lf 1459212463857246212) (lf 69826572574799) (lf 123159664394326)) (node (lf 1324114368627269638) (lf 14966989007) (lf 1153061708313116862) (lf 1324114368627269638))) (node (node (lf 13745036271621) (lf 8855301943827497320592) (lf 68725987057749) (lf 3359031)) (node (lf 46732801155093) (lf 1135012671898681516) (lf 1876069) (lf 3359079)) (node (lf 14966841505) (lf 13893165191) (lf 62129856913457) (lf 14966841505)) (node (lf 483375) (lf 12396644407632502292496) (lf 3187075) (lf 483375))) (node (node (lf 1155085) (lf 12617949348) (lf 139103053717709) (lf 3547567)) (node (lf 47830433718291) (lf 12953575607) (lf 61029942616103) (lf 3506545)) (node (lf 35736342700049) (lf 181425459019852) (lf 811091) (lf 35736342700049)) (node (lf 11879686285) (lf 8855446076609906966672) (lf 3178765) (lf 11879686285))))) (node (node (node (node (lf 155655) (lf 12684992653) (lf 5839151123) (lf 3326223)) (node (lf 9887797121270329483268) (lf 1396149973036711974) (lf 1826911) (lf 3227975)) (node (lf 47832446984199) (lf 12819325111) (lf 13208364209916567371814) (lf 3252619)) (node (lf 12953329817) (lf 1679437) (lf 2089175) (lf 12953329817))) (node (node (lf 10000343173) (lf 11879702671) (lf 1540282755446358086) (lf 3440925)) (node (lf 82209907429036952849072140) (lf 35738222026805) (lf 15101321423) (lf 3539285)) (node (lf 10330320810210796666888) (lf 141300197728417) (lf 132507057823949) (lf 3506559)) (node (lf 15369347237) (lf 15906480269) (lf 140754468831452) (lf 15369347237))) (node (node (lf 10134560903) (lf 16174686383) (lf 14832853147) (lf 3326251)) (node (lf 1677893651) (lf 106115557187765) (lf 1585320401457250336) (lf 3490145)) (node (lf 14698373275) (lf 14295801989) (lf 13503521126143398363182) (lf 1867876)) (node (lf 12282290311) (lf 16040845519) (lf 141304358904001) (lf 12282290311))) (node (node (lf 10268778631) (lf 3691405331) (lf 68725718556749) (lf 3211583)) (node (lf 99516071190675) (lf 69823350956087) (lf 59930162274341) (lf 3539303)) (node (lf 999903581619568790) (lf 13356277897) (lf 13577312605488242360368) (lf 999903581619568790)) (node (lf 12483674284) (lf 132506252353743) (lf 3293443) (lf 12483674284)))) (node (node (node (lf 9798992004) (lf 1433647) (lf 1531274456545771540) (lf 3375385)) (node (lf 112161729912964) (lf 11437260579116744491030) (lf 69825498701911) (lf 3244363)) (node (lf 118207768879251) (lf 1581121) (lf 197919140266084) (lf 3375485)) (node (lf 15101075617) (lf 5436448781) (lf 1761463) (lf 15101075617))) (node (node (lf 13221601413) (lf 16040452239) (lf 12617996332616565440534) (lf 3195173)) (node (lf 6493974569610265067656) (lf 68723570860085) (lf 14967038159) (lf 3473751)) (node (lf 1261025489527668744) (lf 9445602264933595480224) (lf 1080994217999302828) (lf 131951596797976)) (node (lf 125906229436549) (lf 7449747535) (lf 1153060608667254972) (lf 125906229436549))) (node (node (lf 13355835527) (lf 11879686289) (lf 53332555817045) (lf 3326257)) (node (lf 5704425491) (lf 139101174472885) (lf 1013431976714698912) (lf 3228003)) (node (lf 10478020867438598586380) (lf 1630279) (lf 132507191861423) (lf 2080894)) (node (lf 96768164659336) (lf 62128917192783) (lf 141304224555201) (lf 96768164659336))) (node (node (lf 10268778629) (lf 1387141674136125476) (lf 105181121531399715726983244) (lf 3350935)) (node (lf 117108257235077) (lf 11732417495893935570990) (lf 13134568224772871192612) (lf 3211631)) (node (lf 1318945) (lf 114362498449544) (lf 1085498367919390896) (lf 1318945)) (node (lf 4094009381) (lf 132506252353741) (lf 3449251) (lf 4094009381)))) (node (node (node (lf 2483101701) (lf 4228243495) (lf 121510330671253) (lf 3490073)) (node (lf 13892722831) (lf 4228341787) (lf 12913153249393756520526) (lf 3178833)) (node (lf 100615582834823) (lf 1441187619047702576) (lf 62129722662989) (lf 3473789)) (node (lf 1351717) (lf 7315496973) (lf 8523833435) (lf 1351717))) (node (node (lf 1105927) (lf 62126769446959) (lf 6241869907) (lf 3211559)) (node (lf 7674638256168252850312) (lf 68723839311925) (lf 1843297) (lf 3277149)) (node (lf 87971199107220) (lf 55531042086981) (lf 69826572574823) (lf 1572928)) (node (lf 56628540203047) (lf 7449862223) (lf 1720444884831944766) (lf 56628540203047))) (node (node (lf 7305658333200028598407) (lf 12953460881) (lf 6241869909) (lf 3473717)) (node (lf 5704458261) (lf 1135012671898730676) (lf 1153045214430625952) (lf 3457381)) (node (lf 10478164998020239884300) (lf 1468229558850871302) (lf 1144045712428351662) (lf 10478164998020239884300)) (node (lf 11812503688) (lf 53331750395921) (lf 1157564758318907584) (lf 11812503688))) (node (node (lf 10268844169) (lf 1387141674136010772) (lf 123709890928845) (lf 3473729)) (node (lf 954846693886673028) (lf 12953575611) (lf 15369535652) (lf 3408241)) (node (lf 4362346513) (lf 647245) (lf 1007715) (lf 4362346513)) (node (lf 7315234829) (lf 15101206673) (lf 3178761) (lf 7315234829)))) (node (node (node (lf 2483200005) (lf 7449600047) (lf 120960574849172) (lf 3293467)) (node (lf 1187857) (lf 12685107355) (lf 15101321435) (lf 3391829)) (node (lf 14429642899) (lf 1441187618913386528) (lf 68726792429645) (lf 3383707)) (node (lf 1315079681447600132) (lf 14832738501) (lf 1711436586065690716) (lf 1315079681447600132))) (node (node (lf 4764852231) (lf 62126769446929) (lf 6376087579) (lf 3195179)) (node (lf 10134659219) (lf 4094074925) (lf 1585320401457348688) (lf 3375457)) (node (lf 1269787) (lf 1459221259950268420) (lf 69826572574767) (lf 1753174)) (node (lf 1324114369164140550) (lf 16040730831) (lf 141304359002353) (lf 1324114369164140550))) (node (node (lf 1188959098322862084) (lf 3691421747) (lf 6510321749) (lf 3408183)) (node (lf 3556941829) (lf 1564735) (lf 59930162520133) (lf 3408231)) (node (lf 10403111055) (lf 15503909063) (lf 62129856716849) (lf 10403111055)) (node (lf 163831125229612) (lf 12396716465226540220432) (lf 3195139) (lf 163831125229612))) (node (node (lf 1140957189) (lf 12617949332) (lf 1008927827197329612) (lf 3178821)) (node (lf 30238247673863) (lf 140200686117047) (lf 57731273252903) (lf 3539313)) (node (lf 53328528744465) (lf 1695949) (lf 811059) (lf 53328528744465)) (node (lf 15906250925) (lf 5839167571) (lf 3244301) (lf 15906250925))))) (node (node (node (node (lf 141838207991812) (lf 15906349229) (lf 1744981) (lf 3457297)) (node (lf 95117487743109) (lf 1396149973036711958) (lf 53332690034775) (lf 3342663)) (node (lf 10256777027746147745798) (lf 17114325179) (lf 13208337187768711561254) (lf 3449251)) (node (lf 15100813465) (lf 5436448837) (lf 2089143) (lf 15100813465))) (node (node (lf 11074084997) (lf 16040468655) (lf 1540282755446358038) (lf 3490077)) (node (lf 82209907429036952849072136) (lf 4362575931) (lf 17114603743) (lf 3359063)) (node (lf 1261025489527685140) (lf 869299194305052832) (lf 139104396091597) (lf 3539327)) (node (lf 12148056197) (lf 1695823) (lf 140754468831420) (lf 12148056197))) (node (node (lf 11208302727) (lf 106114751783057) (lf 14967070875) (lf 3457327)) (node (lf 29138736029715) (lf 139101174472891) (lf 1585320401323032608) (lf 3514795)) (node (lf 119859250946194) (lf 15369543813) (lf 132507192058031) (lf 1884262)) (node (lf 15503515783) (lf 16040714383) (lf 141304358772929) (lf 15503515783))) (node (node (lf 10268778631) (lf 1482805) (lf 6241820749) (lf 3244351)) (node (lf 117108257235091) (lf 69823350956079) (lf 13134568226422340206660) (lf 3211625)) (node (lf 999903581619568782) (lf 14027382921) (lf 13577312604388730732592) (lf 999903581619568782)) (node (lf 3288703013) (lf 15101206733) (lf 3326211) (lf 3288703013)))) (node (node (node (lf 1089541) (lf 3288719399) (lf 1531270608053633044) (lf 3408153)) (node (lf 1216014783430647814) (lf 104465886920854) (lf 69825498701903) (lf 3260747)) (node (lf 10268893319) (lf 35738356260913) (lf 197919610052710) (lf 3391869)) (node (lf 123705863905425) (lf 6241755205) (lf 8523849851) (lf 123705863905425))) (node (node (lf 11074183301) (lf 8781505959783715618958) (lf 122060220711062) (lf 3227941)) (node (lf 7674566190327676371080) (lf 8389107771) (lf 17114587351) (lf 3490135)) (node (lf 88520954912905) (lf 1153027620231053472) (lf 1135039063399170220) (lf 1245208)) (node (lf 1026919682631049348) (lf 6375989319) (lf 2089087) (lf 1026919682631049348))) (node (node (lf 11208417415) (lf 16174686381) (lf 68725987057755) (lf 3375413)) (node (lf 46732801122323) (lf 139101174472877) (lf 1153045214564941984) (lf 3375461)) (node (lf 10478164982626674442252) (lf 56630687948871) (lf 131407143362735) (lf 10478164982626674442252)) (node (lf 11812520100) (lf 53331750412305) (lf 141303419248833) (lf 11812520100))) (node (node (lf 10268778629) (lf 1387141674136125460) (lf 123709890978005) (lf 3375425)) (node (lf 117110136316053) (lf 11732696719620923932718) (lf 15839568068) (lf 3285391)) (node (lf 2214797329) (lf 13289160840) (lf 9445818464107209818288) (lf 2214797329)) (node (lf 3020201997) (lf 123709085556881) (lf 3514795) (lf 3020201997)))) (node (node (node (lf 4630585349) (lf 3154436111) (lf 14765695172) (lf 3522841)) (node (lf 11745222791) (lf 8254906427) (lf 12913288357932669026382) (lf 3211601)) (node (lf 118207768879239) (lf 1441187619047702560) (lf 62129722662957) (lf 3506557)) (node (lf 29140078338053) (lf 14027432133) (lf 8523833403) (lf 29140078338053))) (node (node (lf 1543577607) (lf 62125695688721) (lf 8255152219) (lf 3227943)) (node (lf 7674638256168252833928) (lf 4362575917) (lf 53332690051153) (lf 3211615)) (node (lf 84122707067016) (lf 46734412128261) (lf 62129856897103) (lf 123159530176596)) (node (lf 56628540137479) (lf 6375989263) (lf 1720444884026638398) (lf 56628540137479))) (node (node (lf 1122313) (lf 16174817457) (lf 8389369947) (lf 3506485)) (node (lf 29138736029701) (lf 1135012671898730668) (lf 6913040483) (lf 3506533)) (node (lf 12819112091) (lf 14430101703) (lf 1974385) (lf 12819112091)) (node (lf 385069) (lf 62127843418129) (lf 1157563658807279808) (lf 385069))) (node (node (lf 1187977) (lf 103915996881045) (lf 139103322218709) (lf 3506497)) (node (lf 1237015) (lf 140200686117051) (lf 129757741613220) (lf 3457393)) (node (lf 6509830161) (lf 745549) (lf 1007699) (lf 6509830161)) (node (lf 11879686309) (lf 16174948497) (lf 3211529) (lf 11879686309)))) (node (node (node (lf 4630683653) (lf 91277957943850287122137102) (lf 1761367) (lf 3326235)) (node (lf 26939175837705) (lf 12819325083) (lf 123710025162959) (lf 3424597)) (node (lf 12282159239) (lf 106115691421857) (lf 68726792429613) (lf 3408255)) (node (lf 1315106069726666756) (lf 15906480325) (lf 1711436586065690684) (lf 1315106069726666756))) (node (node (lf 2617434119) (lf 11216124826914795126800) (lf 8255135771) (lf 3244331)) (node (lf 10403094675) (lf 68723570810925) (lf 12986944728738600452128) (lf 3408225)) (node (lf 1270064576834265106) (lf 14295867589) (lf 69826438291535) (lf 131956428636256)) (node (lf 12282355879) (lf 14966972615) (lf 141304359002337) (lf 12282355879))) (node (node (lf 1188963496369373188) (lf 3959857203) (lf 68725987057741) (lf 3424567)) (node (lf 5704425477) (lf 35738356244535) (lf 55531981545509) (lf 3424615)) (node (lf 14966513807) (lf 14430036103) (lf 13577312605488510992464) (lf 14966513807)) (node (lf 1433773) (lf 15101206735) (lf 3227907) (lf 1433773))) (node (node (lf 3020038157) (lf 12148048020) (lf 1135030266232520916) (lf 3227973)) (node (lf 47830433718279) (lf 12953575599) (lf 61029808365639) (lf 3359091)) (node (lf 53330676293657) (lf 1794253) (lf 679987) (lf 53330676293657)) (node (lf 12684992677) (lf 6107603027) (lf 3293453) (lf 12684992677))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3e1a7848b0849 0x1b0630887070d81 0x109a3a8c58f0b69 0x15dc205475387fa) (w 0xc040f247558b3a 0x15dc2da42f785ee 0x1d6638886d08eaf 0x36c137475b8dea)) (q (w 0x1a9a3afc25d0ebb 0x1c7432d47618e3a 0x49c143860d0cb7 0x1d9606d876384ba) (w 0x1afc3b3c7110e1d 0x1dae260859d0ed3 0x67a3b6c51d08be 0x1c2ec85db0c56))) (q (q (w 0x1dc608081268edf 0x18323b9c5350b65 0x15e414347758ec2 0x19843bcc5b50eef) (w 0x1abc2f685ef0e42 0x15fc213477b8d56 0x1dfe12e82868efb 0x1c6a3c0c3fd0819)) (q (w 0x1e1638687838e3a 0x1e1e24f8357085d 0x1e2607883450835 0x16743c5c7670de9) (w 0x34c137478d8abe 0x1e462bf82b30f1f 0x7923c9c1870271 0x4e217fc2f505fe)))) (q (q (q (w 0x1c443114795830a 0x17042d446238d7e 0x1a9c38e869a8f2f 0x1d040c687348f33) (w 0x194c38386248f37 0x9ae13581550f3b 0x1bfe2f986ff0b01 0x1c44338479f8d36)) (q (w 0x1e8e385868a8f43 0x1af23d2c2cd0f2d 0x1ea638d87a78e3a 0x1c1c32947ab898a) (w 0x17bc36284c48f5b 0x1ec618986770f5f 0x1d2c3a685c10e69 0x1b8437c86ac8f67))) (q (q (w 0x186c377868e8f6b 0x1c4434e47b786f6 0x1a9a3ddc6bf0f73 0x1afc26346a78f4e) (w 0x10923d3c69d0bd6 0x1b1c36247bd8d4e 0x19423dfc6770d8b 0xa6409f47c18f42)) (q (w 0x163c2d84299887e 0x1f0e383869e887f 0x1f160aa84110c4a 0x105a3e3c5770b61) (w 0x6840ea47c9867e 0x163c2d947cb8496 0x1f3e1af842e8f9b 0x163c3e8c2e50b69))))) (q (q (q (q (w 0x1f5638e866e8fa7 0x17cc3ebc66f0635 0x1f662d985f38e36 0x19ba3edc71d0e19) (w 0x92c0f247dd8cb6 0x86c10b82848fbf 0x1f8619f841c842f 0x13523f1c2570661)) (q (w 0x97413847e587e6 0x1fa638e86f28fcf 0x3bc39c47eb8db6 0x17bc31347ed8e62) (w 0x1fbe38886f48c4f 0xdec32186bb0d21 0x3a413e47f183ba 0x1fd612b83288fe7))) (q (q (w 0x16a23fbc35f0019 0xc0c19747f9859a 0x17a432247fb830a 0x714147464583ba) (w 0x16da3ffc2fb0ffb 0xe5c1b848018a6a 0x7dc0f2439786de 0x200e388865083ef)) (q (w 0x1a8c402c6c70cad 0x1b5437c86a0900f 0x202e275840f1013 0x1c6a406c1bf051d) (w 0x17cc2db47d58faa 0x203e3e0831c8be7 0x144c29a850b0f19 0x1e9c20948118b1e)))) (q (q (q (w 0x205636386a29027 0x1f3a40bc25703a9 0x128421748198932 0x207638e86da9037) (w 0x132a40fc5950b69 0x15fc207482188f2 0x190e32181dc9047 0x20960c384a709a5)) (q (w 0x133a38dc7e90e35 0x71c0e947e9888a 0x110c1ce8382904f 0xefe26984d5077e) (w 0x20a6294824f0ae5 0x74a415c46302a9 0x1f7418b482d84ae 0x20c63d68712905f))) (q (q (w 0x118c16085a104de 0x1c1c389483381a6 0x20de41885a0906b 0x9ba41cc4630b41) (w 0x1d4099483b8f82 0x20f633783168267 0x20be172882f0509 0xc5c41fc7a10e1d)) (q (w 0x210e1a184f49083 0xb04231883704d9 0x211e2bf826e908b 0x15141bd87a30dd9) (w 0x1aae38386aa8ddb 0x197a424c4250e42 0x212e390865f8e0e 0x18fc426c7050bbd)))))) (q (q (q (q (q (w 0x80c297484f800e 0x752428c4ef09ea 0x792429c1fd0406 0x1a3242ac2c905a2) (w 0x21361bd8007109a 0x215e2f5870f0b41 0x131c42cc7690b41 0x217612e826c90b7)) (q (w 0x13a242fc7050d19 0x123421248618aea 0x2196172831a90c7 0xa12433c57d0509) (w 0x1ea42da486984ba 0x179e2f485e690d7 0x1b44205857b09cd 0x12f22f4c5eb0d3a))) (q (q (w 0x1b1c35746d18d8a 0x21a2436c6610d5f 0x384206486f85ca 0x163c2d0487188ba) (w 0x1da63b484c690e7 0xa2a3dec7bd0981 0x1eec26048758cc2 0xcb6151832c90ef)) (q (w 0xc5a420c8410b41 0x21ee13788798f82 0x130243ec0db0f01 0x7f42b4485990b2) (w 0x1a9c260487f8ae2 0x15a443f85309103 0x220e41f859e8a63 0xa22442c2b5063a)))) (q (q (q (w 0x146c2cf486d90da 0x185e2f88616910f 0x1c4a444c3d90989 0x1674209888b8f86) (w 0x13c427a85110666 0x16842bb840c911b 0x17bc38986a3111f 0x17be32986570bda)) (q (w 0x177e2f085df000d 0x10322f0c2a30ebd 0x1c4c2bf85ed0d3e 0x17b62f785a104de) (w 0xff4206879910c5 0x36c15a85ec8ca7 0x1a8e288856c8d3f 0x792331c5f10cc5))) (q (q (w 0x36c3f348918386 0x19662f886588fcf 0x1672427c84f03b9 0x17bc13748938a22) (w 0x36c44bc579112b 0x77234fc69f056a 0x222c206463f8c7e 0x167244dc59d1133)) (q (w 0x1a6c386840d0aee 0x227e2ba84e6913b 0x792346c68d06f5 0x20fc2d148a1858a) (w 0x228e2bb85a0907f 0x17ac34e870f0816 0x1bde37c86f6914b 0x131c2b388a78d86))))) (q (q (q (q (w 0x1944388860e9153 0x159c2f886fc9157 0xbc13e45678cf2 0x22b60ff827c8be3) (w 0x1f42457c0db04e1 0x19cc18d48b18af2 0x22d629584f09167 0x183a45bc5790b69)) (q (w 0x176400348b98f72 0x1dd421445d98bb6 0x176e1fe81010ee2 0x1dd611882a3064d) (w 0x130245dc45d0981 0x21b421448bd82e6 0x22fe45c812690db 0x22e420648c1881a))) (q (q (w 0x2316199840a9187 0x1842463c189064d 0x232633986118e0e 0x220443148cb824e) (w 0x1e8434e48cd891a 0x15762ae84c48d3b 0x1e862f5865104dd 0x4aa467c57f0851)) (q (w 0x2102468c31d1192 0x4b2469c58f05ca 0x15e42d048d581ae 0x194438788d784de) (w 0x194635f85eb8bd6 0x201630a880504dd 0x1a9c26248d9824e 0x195c46b46a78856)))) (q (q (q (w 0x1efc26348db8e2e 0x38422e86528f7f 0x11743d3887091bb 0x60c09c47a787fa) (w 0xb04070889491bf 0x238605f8162912b 0x167243cc87904d9 0xafc2cf48e38a26)) (q (w 0x1e8c35b48e58a36 0x1e409d47a386f6 0x228616588a091cf 0xb6a0ffc1ff05ad) (w 0x13320f0c2d503c2 0x222c20542d58942 0x232e465831c85b7 0x23a615d81710639))) (q (q (w 0x168244ac4691129 0x38423487811116 0xe6c2b548eb8582 0x15ec281456b8ae2) (w 0x91c45048ed8852 0xbda477c32f0656 0x23c6195833104a2 0x2d20fec1fd0b4d)) (q (w 0x14d42d848f38126 0x23de234840c91eb 0x1c8247cc71b0ac9 0x20d436948fb8e0e) (w 0x17c62f8827a906b 0x1e663a987990819 0x1b6a461c8c30249 0x144c282859f0fb6))))))) (q (q (q (q (q (q (w 0x22642d046db89ae 0x163c44cc4690fb7 0x3247fc0d511fb 0x9f413d80bd005e) (w 0x14fc2a087f09203 0x163c29a86da9207 0x24163ad85608db7 0x140a483c249065d)) (q (w 0xf9c26a49098aea 0x1b4a486c4791217 0x23ec36f46d38e0e 0x1b8637c86e091f7) (w 0x167a487c4a109a5 0x1be436a49118a26 0x4e401281348dab 0x9f414d81fe9227))) (q (q (w 0x88419741ff84fe 0x245616588a105fe 0xcac198825105fd 0x91c049822e922f) (w 0xb2c450891505fe 0xccc1b5422f922e 0x246629185a6922b 0x23da0fbc22303ed)) (q (w 0x3bc20d491b8186 0x247e19188f2923b 0x15c2445c88b0b39 0xe94046492187e6) (w 0x179e2f38006874b 0x1682491c0910169 0x6b413f492588d2 0x24a626b8504924f)))) (q (q (q (w 0xa3a456c8ad04fd 0x1582495c1b105ba 0x19e2387c70f0fde 0xfcc1b846798cf6) (w 0x23fe1fe88fe8fdf 0x24b60c682ff065d 0x1b7a497c8fb0b6d 0x11dc20c46df8e0e)) (q (w 0xb3c16381e49263 0x24d607088f69267 0x19fa3ccc3fd0f31 0x217e19e837b10be) (w 0x94e16582530661 0x209a3ffc11f0ffd 0xb440fe482780d2 0x245e0c4891683fb))) (q (q (w 0x8ba36dc50b0db5 0x1794003422f8312 0x17762ee80068bcb 0x772003c5e3000d) (w 0x18f40ee45e38c76 0x77632081dc8c77 0x87a31ec647043d 0x1a241bd421f8c92)) (q (w 0x191e345837a8c83 0xdea324c68f06f5 0x1a4c1bd46898d22 0x1106359844086f7) (w 0x1362345c6cd09b1 0x1c042c044d98d96 0x160638185808d1f 0x1a3a220c71d0881))))) (q (q (q (q (w 0x1be4303468f8e22 0x18f637c863c8c0f 0x18522c0c7070b01 0x19ec31446158d8e) (w 0x182633d86088c53 0x178a10fc67b043d 0x1c2432045e38e12 0x18b6385862c8c83)) (q (w 0x18ea2eec70b0bb9 0x1c2c323463b8e16 0x136638584d88c8f 0x18da317c7050c5d) (w 0x1c1433f46378e0a 0x19fe38286848cf7 0x1a2a342c7050dd1 0x1bbc003468b8e0a))) (q (q (w 0x77637781dc800f 0x17fa324c6ef0c91 0x1aec30145ff8d76 0x187635d861c8c07) (w 0x1a222f2c6bb0bc9 0x19b430246898d76 0x18ce33686328c0b 0x17e230fc66d0c3d)) (q (w 0x19b430045f98cda 0x1936336864c8c03 0x19b6130825f109d 0x11a418e85eb0ce1) (w 0xa1a348c0e10566 0x1ace39386938cc6 0x16a235dc1a904fd 0x1b2e29686c7840e)))) (q (q (q (w 0x1692366c1a704fd 0xf9426546cb8d96 0x105c1cf86ca8dd3 0x1be623b86ef8b4a) (w 0x1c0619c807d0f89 0x1c0e32a86d509d1 0xcba382c80f04d9 0x19f419d470785f2)) (q (w 0x13a42ba859c8e13 0x2132385c7590ece 0x204a388c40107fe 0x104a38ec45d01aa) (w 0x654275480f9172 0x102c061857b04f2 0x80c29648138826 0x1ee43ac88128407))) (q (q (w 0x9ec1d082029027 0x9ba101c5a70b52 0x208e40187b91046 0x7922f6c8970bd9) (w 0x177a123c251048e 0xb74193425181f2 0x207e244881e912f 0x24de1e683d306f5)) (q (w 0x182a49cc5150abd 0x426084860b800e 0x207c49dc7a90981 0xa1a40fc44d0912) (w 0x24fe07c893d84ca 0x13024a0c58d0e65 0x1d5c20649438912 0x1afc35e87b90f06)))))) (q (q (q (q (q (w 0x11444a147578982 0x25161ad836a9287 0xe0a4a3c47b0f91 0x17924a4c4ad0952) (w 0x14d4281494b818a 0x15e4142494d89ae 0x254603580b6929f 0x9424a9c3d3098d)) (q (w 0x4843e7425181fa 0x198c3c187788f9f 0x131a3bcc6c90d7a 0x163c488495588b6) (w 0xbbc0ee866892af 0x16824acc29305df 0x2576157895b8b26 0x48608e81210019))) (q (q (w 0x257e10882130b65 0x258610882130b6d 0x257a4b1c5c10b4d 0x253e108820f129e) (w 0x1a561ee86410d29 0x7c19d85e70d01 0x1936326837a8d03 0x17a24b2c1e90b45)) (q (w 0x256a2f4c51d066a 0x83c494495b8552 0xcd438849678426 0x9f24b4c40d0826) (w 0x135c273496b859a 0x25be166827a92db 0x1a0217ec2fd0651 0xe4c27346818812)))) (q (q (q (w 0x13141d685b092e3 0x227c2cf4973891e 0x25960f5896492eb 0x25de1a68485085d) (w 0x12024bcc5970b65 0x169a4bdc41b073a 0x25f616885298a52 0x14824bfc5bd0b51)) (q (w 0x1512290c6890dd6 0x16f44be45458de2 0xbc633482f08dd7 0x1bc63088673062d) (w 0x10ba464c8c90259 0xa1a4c0c1211292 0x22c632d87831162 0x16d24c1c3030b75))) (q (q (w 0x20d427349858f06 0x20d628e83870b3a 0x56605b81590161 0x261e1f083e90705) (w 0x16724c4c3810901 0x24ec3a844e189c2 0x24ee1d584c08b3b 0x14a60f288550a51)) (q (w 0x1b924c5c58f10b1 0xaec420498d8cc6 0x220c18b484188c6 0x123c244868c9107) (w 0x117406a8756931f 0x23bc11588a08eaf 0x8ae0c48917045e 0x131a117c45b0981))))) (q (q (q (q (w 0x264622c891787aa 0xbda4c9c4630981 0x1b04262497d92fa 0xa8c4524995825a) (w 0xd5c1c148139026 0x19bc32d8286914b 0x146c41f831c932f 0xd2c1b749998572)) (q (w 0xb94458499b872e 0x22ce30888b29163 0x267603183f706e1 0x267e1b8802906d1) (w 0x1f5a4d0c34b06d1 0x106a3ebc2e51162 0x1eec20649a381d2 0x16c24d3c4c1134b))) (q (q (w 0x14c23d4c4c10f52 0x11ec2d245318a92 0xef42a949a98a4e 0x26b606a88f69357) (w 0xc6a4d7c19d09d5 0x10c1a9496792ce 0x1b5c40a840a86a7 0x147441a84e70aee)) (q (w 0xcd43aa46d7870e 0x1d563b387b90a3a 0xa1249dc93b098d 0xa224d8c2e3036a) (w 0xea428149b3836e 0x8c05949b5875a 0x8e418e4023816a 0x26de0d381d48167)))) (q (q (q (w 0x26e619c80d90825 0x11fa4ddc2b50b3d 0x1daa23fc48306fe 0x22ea241c17308c6) (w 0xf7c26948bb82f2 0x24424dfc4a5137b 0x2324e0c71f0ece 0x2d40fd802b0746)) (q (w 0x3ac09d402b815e 0x148c2d243a380de 0x271614e81469387 0x130435e8761084d) (w 0x272628884e6938f 0x1d442c788570e3d 0x21624e5c4630582 0x1ee449a82c10aee))) (q (q (w 0x273622d84c10d7e 0x24da4e7c7610ea5 0xf6445446018c02 0x43c09c49d1847a) (w 0x186030818313a7 0x275612982f70655 0x21644ebc577138d 0x276e2e287fa93b3)) (q (w 0xcf24eec3cb06d9 0x168a33ec5d90cfa 0xf2c05a47698ed2 0x21ac26049df8126) (w 0x278606d840c90d7 0x141a4f1c53b0b61 0x1c6c2af47b58f6a 0x62412383268e37)))))))) (q (q (q (q (q (q (q (w 0x279609e8150848f 0x23b24f3c343082d 0x1832476c761103a 0x23ec2d949cf939e) (w 0x135c28584e893d3 0x27b620189c693d7 0xc724f7c44f090e 0x10324b2c2b912ca)) (q (w 0x10a221dc4330876 0x97413749f18202 0x105c018841893e7 0x203e407812693eb) (w 0x27de06a817308ba 0x49a4fcc173098d 0x5fc09349fb81a6 0x27fe06a85da93fb))) (q (q (w 0x280606a845d0825 0x280e24682e50ef5 0x11a415d82db10e5 0x22ee24688ba85b7) (w 0x16ea502c80704dd 0x8b40b44a078a96 0xfcc2654a098b76 0x28360c584cc9417)) (q (w 0x2092507c3f50999 0xd0c20d48258b86 0x284e070826e9423 0x16ea50ac079026d) (w 0x268250bc5490962 0xb3c2d349a1933e 0x1a4c3584a198a56 0x286e0c2832a8d27)))) (q (q (q (w 0x9ba50ec1830265 0x280250fc6ff0c9e 0x1062510c6710f72 0x265c18b497b92f6) (w 0x288e29184f0932f 0x1d6e273875b0abd 0x1f4a512c4a50995 0x5f44444a27891a)) (q (w 0x28a617f83269113 0x1f3a515c2c104dd 0x5c418b4a2d895a 0x12843e74a2f8576) (w 0x28ce08781309463 0x1fa2515c25d1455 0xd041b54447888e 0xd0c20e47e987ce))) (q (q (w 0x1e1c40c8382946b 0x45c1af87e91033 0x126422447e980ce 0x28e6502840e946f) (w 0xef61dd83bd0b75 0xa1a443c2b9110d 0x28f612e8a3b85ca 0x81c2974a3f8202)) (q (w 0x29063d585b68a5f 0xda2521c3e10ae1 0xd5c1f08a458686 0x29261ac8370948f) (w 0xdaa525c179062d 0xfcc1b94a4d8776 0x29460738a10949f 0x454529c0670271))))) (q (q (q (q (w 0x295e03c879294ab 0x1e41b94a598222 0x11dc20b4a5b87e6 0x297e0c3813494bb) (w 0x29860d480e504fd 0xc5a531c1410541 0xe7c1a54a65856a 0x1dc21cfc369133e)) (q (w 0xf942984a6781b6 0xa22298c5c306fa 0x89c2a94a698efa 0x29ae0d4827a8aa7) (w 0x74a120c2410fbd 0xd8a3efc1c3048a 0xda41b983c10092 0xc420a834a94db))) (q (q (w 0xba417587f094df 0x116c2c7876a94e3 0x116c2c787a894e7 0x30607480c094eb) (w 0x28da470c0bd11c1 0xa7c0a34a3788e2 0xf7c1f38382853f 0x4043be828694ef)) (q (w 0x79253cc7610cb6 0x16a42d282070536 0x19b6336826e840f 0x20e214fc29f02c5) (w 0x1f2241cc58f0582 0x7c42d147c988ea 0x8b41e3855083e3 0xafc0f8826c845b)))) (q (q (q (w 0x16d20f8c7671006 0x21622a8c5810e42 0x49a53dc4630576 0x7e40e646f18de2) (w 0x69c01281d094fb 0x2a06184828e94ff 0x2a0e1fc818f0169 0x169a3e3c7c7084d)) (q (w 0x1412542c4790a5a 0x116c3c0492f925e 0x28a60c28a288f03 0x4b2543c2c514d5) (w 0xbdc4834a8982de 0x241e4ea82531142 0x4c24eac5491485 0x11644a94a4380f2))) (q (q (w 0xd341e5836892a7 0x23ce12188f29517 0x218a546c3bb09a9 0x218e4b983a90aee) (w 0x17b2547c8070819 0xfb42b945ed88b6 0x23ec47a4a918a4e 0x29be1ce8a6e91f7)) (q (w 0x253250cc5c11431 0x11943aa494d8a16 0x1be62df86f88eab 0x20d2420c1791081) (w 0x171448348358712 0x25f62e2897c920f 0x1c72380c0df0e01 0xdf44c4471d82e6)))))) (q (q (q (q (q (w 0x266611d89989313 0x1d5a36bc4650dad 0x11942f4475782e6 0xdbc018899a8bd3) (w 0x2a4e03b872a9337 0x25ba54ac0690019 0x11641bd4a978342 0x3444a54459889a)) (q (w 0x252e0cd827081a3 0x29a632d876114d1 0x49a54cc3f309a1 0x15fc3ed49cf939e) (w 0x219c28247db8af2 0x26aa433c2130422 0x3ec2134a9b844e 0x2a7e1a7884c953b))) (q (q (w 0x2a863a9842501f6 0x1ade32386b7092d 0x2a8e08182650511 0x43608680e50269) (w 0x2442552c1c10399 0x2a34267486190c2 0x83c10c8564951b 0x278e2bb89e2954f)) (q (w 0x16823d5c7ab11e9 0x5ec0594aa98572 0xa1401f81068167 0x14c2174107850e) (w 0x124217404f809e 0x23e42db4045808a 0x165424885b08093 0x58e0c5816291f3)))) (q (q (q (w 0x1fc2555c68706a9 0x1d72556c4910926 0x14ac2d2475d84be 0xe24260452b8d96) (w 0x18e40dd4aaf898a 0x192435a41bb8bca 0x1a5411c87f08c73 0x1c9c33c83168d6b)) (q (w 0x14d4285892e9563 0x17642fa492f89ae 0x18dc0dc45f580ba 0x124c2db4ab38c7e) (w 0x121c22689a6956b 0x2ade24685b6889b 0x35455cc101139d 0x149c1f485689577))) (q (q (w 0x1041d4884c957b 0x12f400f83350172 0x103420584250ea6 0x1c943dc86ab0d8a) (w 0x12341fe871f0e42 0x264e0bc8992957f 0xfcc560c5230ae5 0x74c01381ce9587)) (q (w 0x9bc00e876e804f 0x78c1694ac584da 0x121c34641e383be 0x38446b4ac78916) (w 0x235e3b3880308d2 0x284a493c0eb124d 0x3b420e4a138566 0x4041434ac9868a))))) (q (q (q (q (w 0x19fc1aa4acb84ba 0x2f409d4acd8d1a 0x163c3b94acf8272 0x2b4e30b812895a3) (w 0x2772368c6d10df5 0x10c2ef46fb869a 0x2b5e076813a95ab 0x10aa56cc10114d1)) (q (w 0x179c5554adb8202 0x2b7605f800c9557 0x4043eb40318062 0x6723ebc48d02fe) (w 0x7cc2744adf803a 0x5ec1ed41f383da 0x2b8e10e87f095c3 0x1e7a3e0c7c10629))) (q (q (w 0xaec47b84690fb6 0x2b9622d869e8f3f 0x2b9e0ce862f0c7d 0x16da574c5390fe1) (w 0xb94501877d0d66 0x2b12359c48d0202 0x97413782870172 0x21bc4438911036e)) (q (w 0x1964331858f056a 0x2b4438f87670e4e 0x27042d940b985ca 0x23d2443c5350b1e) (w 0x1f5418a48499092 0x123456d49c195a2 0x123c29f85b0958b 0xea44f184248a7f)))) (q (q (q (w 0x131422789368753 0x3fc2f349e38982 0xab42cf4adb81f6 0x163c47a4aeb8b26) (w 0x15940f5855e95db 0x2bbe23188bc83d7 0x190a578c3f509a1 0x1dca579c2e705c2)) (q (w 0x15d42824af59212 0x245a57bc53511ea 0x4142ef491788be 0x85410e850495f3) (w 0x2bf6076813695f7 0x2772083c60b020d 0x614521460b8666 0x179c1a8842893bb))) (q (q (w 0x25c42054aff95b6 0x5ec02e4971866a 0x2c0e1fa836c9603 0x2d41e1809106c5) (w 0xbc07a4b0586da 0x16ca017c96b12de 0xe3c33e4b0785ca 0x2c2e00b867c9613)) (q (w 0x4a41d7801710bd 0x5c0964b0d8852 0x1d4c21d8b0c961f 0xff4206840f071e) (w 0x2c461598274961b 0x2c4e07f80fb0cf9 0x2c56158819904e9 0x1bfa580c03b1601))))))) (q (q (q (q (q (q (w 0x10dc47c835509fe 0xcc21aac78306f2 0x200221bc2cd0b9a 0xdea27fcaf71256) (w 0x16dc2da83b10b2a 0x165c14985b49257 0x1194229868c962f 0x1034584840e9633)) (q (w 0x23e10d808e9613 0x24f210dc2690dfd 0x98c37f493d8206 0xdec1c384c69637) (w 0x2c7600f85e702f2 0x2c6a58fc10b0019 0x47c1474b1b8b26 0x2c8e17186429643))) (q (q (w 0x902592c54b1141 0x171c197832b058a 0x94c4964b278606 0xca2129c5cf04ae) (w 0xb2c17b4b25964a 0xcc412582f69653 0x25f43fa4b2b8656 0x25f6120832e8feb)) (q (w 0x2cac16782c705ee 0x17043fa4b2d8b82 0x1f2c29647f5859a 0x2cac1d0812f0fea) (w 0xb343d2896b12c6 0xbdc194412f8b82 0x4bc5438a190482 0x752097c5c1059a)))) (q (q (q (w 0x2a123d2ca29034a 0x7f412085a9150e 0x10de16684370fc6 0xcc419582f30481) (w 0x24cc120870692c7 0x281a383c963058e 0x2a1642a89638616 0xc2c0f24b2b84fa)) (q (w 0x26414f8168965f 0xad42d1429f821e 0xee01d84289663 0x239a599c57904d9) (w 0xac43214b35830e 0x1e43f74b37854a 0x2cee26b84ea9673 0xc1c2dd822d02d1))) (q (q (w 0x282259ec1e50b06 0x25fa504cb3d0616 0x1ff2542c5bd150a 0x93c0f247fd822a) (w 0x8ec0cf4b3d848a 0xc2418281e4967f 0x2d0611883128613 0x169c2b9822710a9)) (q (w 0x2d0e29383e9157a 0x215459e854b0add 0x16942d383990592 0xc1c150456f8a4e) (w 0x70404b8054968b 0x2d1e3578424812f 0x9b25a4c0211611 0xc525a5c2b10332))))) (q (q (q (q (w 0x8cc0534b4d846a 0x84158876e969f 0xbce17981e496a3 0x10da5a9c3391099) (w 0x29b449044378b9a 0x714590492184ae 0x202640484e894db 0x20325aac2a103c9)) (q (w 0xb445abc8550612 0x17340c6870696b3 0x2a1c12081d496b7 0x1945194b5d8352) (w 0xcc412582fe9467 0x9044964a1b9436 0xbca496c2cf058e 0x5c458742f385f2))) (q (q (w 0x2c3e29e85b285f3 0x1d643dc84d712e1 0x2d860888a1496bf 0x2d8e2e483e509a1) (w 0x15825b2c95f0629 0x19941764b678a7a 0xc140fb4b698c76 0xc162e5832883ef)) (q (w 0x19f20f6c1ed033d 0x9c41c7802109be 0x44452f44df881e 0x47c08d800c94bf) (w 0x47e06a872e8237 0x1d325b5c8a70ac9 0x2d8408f4b6d8b0e 0x11744d24b618186)))) (q (q (q (w 0x1e7a4d2c3fd1176 0x22b45ab479f8b1e 0x135c3cf874b04fa 0x1d1408d858b0e8e) (w 0x1b361fe86cd0d76 0xc240d08a7d04f5 0x3403287fd038a 0x22623cfc0eb01ca)) (q (w 0x1f123fec58f0576 0x226623383350102 0x17c442a81bf14fd 0xff43fe874b0236) (w 0xc244068b5494fb 0x9ec07a81a1017e 0x101c53e8b590be2 0xff43fe874b0f3e))) (q (q (w 0x1b365b68b610d9a 0x2f4004811501e9 0x16842c78b6c8f3f 0x1c5c13e8a7d8546) (w 0x1d2c23488f7102a 0x238c3a2496b92d6 0x29f41298a6b0e92 0x123438b87410f36)) (q (w 0x11a447b8799102a 0xbc3a6874b0b1e 0x1e7c00680eb0b0e 0x25ac20380f7017a) (w 0x2032017c3fd0e6a 0x1e7e16588a105e6 0x7940e28add0541 0x684179880d051e)))))) (q (q (q (q (q (w 0xbc3cf85f104f6 0x1b341fe873512d6 0x8b40b3402f96c2 0x1b843928af68d9b) (w 0x131a3cfc6ad0d5e 0x1d8435f84290df6 0xbe01787308df7 0x88c54a80bd051d)) (q (w 0x1aec53f81cf03a2 0x29ac42a81bf0352 0x69445a496b8e8a 0x1e2e3c5891094fb) (w 0x1ff40618b35023d 0x42c087800c94ff 0x30c473811e8217 0x168256ec4691136))) (q (q (w 0x271c35487670292 0x123422d87990ea6 0x29fa0a4c58f07fa 0x144c56e4a7f87fa) (w 0x1cd43cd82530e92 0x3dc0a4874114fe 0x47a53fc58f07fa 0x1ff450ac0c3142a)) (q (w 0x226a56eca7f07fa 0x94c3a48513142a 0x225a50ac469031a 0x1d243a888a104ae) (w 0xd342898783012e 0x194c44d800d0d36 0x30c07280eb1236 0x1cbc0c280791486)))) (q (q (q (w 0x1d0424681490202 0x2b7439a8469142a 0x1ccc1fe858f14fe 0x22e43b84653805e) (w 0x22e61fe840f112f 0x74a3dac7b513e1 0x42a50ac2450382 0x1cbc53fc1870746)) (q (w 0x5c445f88f695bb 0xff407b8add01aa 0x23dc0b88896917f 0x225e1fe811f0e5e) (w 0x22fe44b88bf14ad 0x22fc39a879b164d 0x1d340178733096a 0xd3448a4b578ca6))) (q (q (w 0x1d843e184290816 0x1da438687130796 0x11a41fe82bb0b46 0x15d44d7491582f2) (w 0x1c5c34a85a10e02 0x1a8440a84c70daa 0x11a4409840b0d7e 0xc624d7c2bb02f2)) (q (w 0x1fc41718b618466 0x1b2435e86791636 0xf2c1fb84c70e56 0x141c0da87f09637) (w 0x1ab43b386e112ba 0x1d1c1a684290d52 0x137458d858306da 0x2b1c31789af0666))))) (q (q (q (q (w 0x144c28f851d0e92 0x271c4f7848b122a 0xaec0bc846907fa 0x1d345ab874100f2) (w 0xbc39988970ca6 0x177c19c89ae89bb 0x147c28e8ac70c5e 0x1ab6245848707fa)) (q (w 0x1b1447b8b1d0815 0x168c38987170f86 0xff4243848b0d5a 0x2d3a356c2bb08d2) (w 0x17dc32183b300be 0x179439583cb1636 0x287428f836d0bba 0x246c2d183330672))) (q (q (w 0x1ee43b385e91026 0x16442c9834d0c12 0x1ef436486bf0aea 0x155c356822f10b2) (w 0xaec0bc846907fa 0x2d5c3a080790246 0x41408180f7112e 0x17e017873309ba)) (q (w 0x1f0c395891b1439 0x168c3b4871307b2 0x3dc02f87490a26 0x5e423483fd09ba) (w 0x225c15d8b570e82 0x23202fc02f0e66 0x2b405a83eb136e 0xc9c45082cb0126)))) (q (q (q (w 0x5dc3958a9304aa 0x16ea117c30302da 0x13762e28257164a 0xc9c05a80931141) (w 0xf2c1ec872b04aa 0x1da43ba88a88bd3 0x1ab60c280790bd2 0x139c263834d0c15)) (q (w 0x15c36a86bf0852 0x1a843dc85750ec2 0x23dc44d889d1186 0x144c356811f0e5e) (w 0x271c24284dd0e92 0x1d0423483fd045e 0x8bc26344dd8606 0x1ee403286bf0bd2))) (q (q (w 0x394075891b001a 0x6144838a430e92 0x137407b81010e5e 0x1d0423483fd0606) (w 0x1d345ab805f0e6a 0x17e01787330ca6 0x1cbc117cadd14ad 0xe0a26ec74102e2)) (q (w 0x12945b144e7894a 0x9e40d3810a8c17 0x8ba356ca1d0ca7 0x1dd63a0822f8246) (w 0xb9449e8ad50515 0x183435b868d0cb6 0x22e409383af0672 0x47c39789ff1576))))))))) (q (q (q (q (q (q (q (q (w 0x137423384550eea 0x9dc552800c89bb 0x204e09880e501d6 0x3dc0808a570e5d) (w 0x13763a0873309ba 0x1cbc08f81711181 0x1dd43978101113b 0x137639983fd09ba)) (q (w 0x1a6c3dc80650df5 0x3ac537840d001a 0x2a1459580c301ca 0x12343a684850b7a) (w 0x1bee22e83fd138e 0x19e43f882df0631 0x22a436485170a2a 0xc661ec823d098e))) (q (q (w 0x90c0b489b70215 0xc2c18c872b0126 0x1d241518855041a 0x93405a477580f2) (w 0xc2c18383cb03ca 0x24435f8169098e 0x1034006810b0f72 0x1ab406180e501d6)) (q (w 0x16ac28889d10e56 0x1ab63a480790eea 0xa8c42a820d0631 0x1cac4e885110b56) (w 0x1ab63a486ad0306 0x8340c183190e55 0x1d2415188550eea 0x194e3298a428633)))) (q (q (q (w 0xf6439580910055 0x1ee435f84c70796 0x394075840d001a 0x1dd61fe86530186) (w 0x1ee420680c304f9 0x1cac1ec84c70d7e 0xc643ba89078306 0x1bec3a480790d5a)) (q (w 0x1234243848b0e9a 0x136c1fe89c7090a 0x3218cc17908ba 0x39407586fb80ca) (w 0x24aa48aca431026 0x2afc46686bf16be 0xb9445d881f091a 0x26be0bc845d07fa))) (q (q (w 0x27544dbc4ab0705 0x1d342de8a850ade 0x1e43ef8747135e 0x60c39587010bce) (w 0xa8c42a8245122a 0x1f7e0bc845d07fa 0x1ee43ac89711255 0x37c35f85750bce)) (q (w 0x123455f88cd0b6a 0xb944d288bb103e 0x25c60bc845d07fa 0x152c23e84ab0b75) (w 0x15bc42a87df0616 0x12d44b8874d0b7a 0x135c404447d880e 0x30c3a38195081a))))) (q (q (q (q (w 0x144413e858304f6 0xff42de847d0b4e 0x25c43a680f708ba 0x11f618c8103020a) (w 0x5a40b084ab028d 0x290c40980e5044a 0xb7c3d841478616 0x17942ef8643158e)) (q (w 0x274438085170a2a 0x60c39583d9047a 0x2154164820d028e 0x11740bc80790546) (w 0x122c356414787fa 0x1ee435f84c1090a 0x1dd4061840d089a 0x5e43a480790ca6))) (q (q (w 0x51c48383fd08ba 0x25c43a6847d0e92 0xc6407b8103020a 0x51e1fe845d02f2) (w 0x5862468a030ea5 0xff4112c45d1139 0x1cbc08082248633 0x1ccc1fe84dd028e)) (q (w 0x47c37841478e96 0x1caa23ec72f0546 0x1e6c21b44dd847a 0x271a21bc7350e82) (w 0x1f8c246816d08ba 0xff43fa85cb0e9a 0x5b432945a7859a 0xff43cc89c70186)))) (q (q (q (w 0x1234097874c8d5b 0x1e62097c2cd0d5a 0x1ecc10146ad823e 0x117409786ad091a) (w 0x1cd416684db0b4e 0x248a097c74b086e 0xf2c2f4872b0642 0x1afc26084bd02ee)) (q (w 0x343a487b900ca 0x172c22e848d081a 0x1d3406180e501d6 0x61459686531436) (w 0x10dc09781010e5e 0x1d2c0a38735059a 0xbc39983fd00be 0x18543578b0c80bf))) (q (q (w 0x51e32e86610f72 0xc863a088bf0e65 0x28cc098806d0019 0x7541718b40886f) (w 0x168c1ca81f50fe2 0x18a438b882b12ba 0x1a9440a80650cf2 0x30c075891b001a)) (q (w 0x27bc4e3848b0d76 0x6a453082bb02f2 0x7d644b83fd08b6 0xe5414c848b0f6d) (w 0x5444c985a10b46 0x18a435f87171056 0x113435287b9102a 0x5e435d80c31236)))))) (q (q (q (q (q (w 0x116c0fa81030576 0xbc39983fd0642 0x42a0fac05f0e8a 0xc9c4508915124e) (w 0x5243a681850606 0x2a1c120822f0e82 0x1684151827a8293 0x230c02b8b5c8643)) (q (w 0x1d34593816d089b 0x205438b83210b1e 0xff408f846911ee 0xc8639787450352) (w 0x116c08f81730899 0x52439783210e82 0x1cd402f874507fa 0x1945ae414983ea))) (q (q (w 0x298421b80eb001a 0x3dc080872f030a 0x1ccc0fa87350292 0x52602f8745005e) (w 0x24220fac5c91385 0x11f413d43218a6a 0x10dc1728496886f 0x119c22a86490d72)) (q (w 0x27fc44e8abb075e 0x10de39783fd02e2 0x10dc226c96f0e69 0x6a439984b5045e) (w 0x29aa21bc74b0e8a 0xd3404b847d90aa 0x1a6c03287610852 0x3ac206800d0216)))) (q (q (q (w 0x1aec53083fd0186 0xc64226409788ba 0x6a421b8741012e 0x231204bc74b0e8a) (w 0x144435f84f70f72 0x1d241ec89d1098e 0x117450e8a230e56 0x11f218cc1a902f2)) (q (w 0x3403281d10382 0x29841fe831901d6 0x6a407b8a570e82 0x90445a8a288633) (w 0xc6439a82cd150e 0x1d2c04b81010e5e 0x17c3a281a90292 0x10b2017c02f0e66))) (q (q (w 0xd844cd405f8ec2 0x754110847c812f 0x5260d4807903a2 0x1bf218cc89f11c5) (w 0x6c40e8442d8cf2 0x4a458089f0886f 0x40430a86af024e 0x11f656986b0889b)) (q (w 0x125e06a81711171 0x1dc227bc1e70ac1 0x15e42d945a79166 0xdb22f4c783050e) (w 0x154c4d5837d0696 0x209c1b08509044e 0x24fa1a5c069038e 0x194e2f3844d0cc2))))) (q (q (q (q (w 0x1a9a356c6a915fd 0x122c1e686a7869e 0x13c41a0852e8d73 0x6d4282452f89ea) (w 0x147c55645398a72 0x10de0ca84368eeb 0x21d2017c02f0e61 0x27fc22686530086)) (q (w 0x10241bd85f902e2 0x4041fe83350672 0x113611a831a8813 0x125c22a84930811) (w 0xb9439781711576 0x1cbc08083fd113a 0x14941a084f28813 0x126c2518382892f))) (q (q (w 0x17e625889b68a4b 0x152c0e982290b75 0x9f41648855167a 0x15bc06185f90453) (w 0x266a329c74900f2 0x8a43b08429069a 0x1e6420684850d36 0x11741fe84070ca6)) (q (w 0x2cf2329c74900f2 0x5bc46047b1860e 0x1f7e1738b648f6f 0x9d458a819b0cda) (w 0x19c438f86a50cb2 0x2d9a3f1c40f1046 0xd342124809846a 0xdcc1dc83629027)))) (q (q (q (w 0x14cc284482786de 0x202c10d869a9057 0x163c475421b881e 0x13ca405c74b005e) (w 0x1a7a279c1ab068e 0x2db234fc72f08d2 0x1df4137480b9016 0x67e318819e90eb)) (q (w 0x1d8430a88151619 0x2252318c64f0cae 0x1d2c405873304ba 0x183c094480b805e) (w 0x225e01080151046 0xb9c559489f909a 0x22fe1a384f4916b 0x2692461c9e91251))) (q (q (w 0x201c50948c581c2 0x9ba475c25d10e2 0x8840e448f78c62 0xa2421b87e6920f) (w 0x97406d81470c62 0x10de2c18746828f 0xa24484c21512b1 0x131a491cacb122b)) (q (w 0x21da0bec17d07b2 0x21de438845d02e6 0xfcc59c83bf14b5 0x25be1f2838292b3) (w 0x25c64398785144d 0x1b324d5c8eb0e65 0x5dc3d346cd8b06 0x1e9e12a872b07b2))))))) (q (q (q (q (q (q (w 0x1cca4d7c3ed09a9 0x111c36649c38b0e 0x134c1cc83bd0706 0x129c2dd818d099e) (w 0x126c1c143bd8606 0x126e08088c0888f 0x2422366c8031425 0xd4454f49d1857e)) (q (w 0x20ae1a6882a93d3 0x27c614386cd0cb9 0x9741728a5701ee 0x173439a8a590e66) (w 0xba513c80b005e 0x289c3a08a57918a 0x298610081d494b7 0x2dc47989331452))) (q (q (w 0x5dc1e5872b04aa 0x1ee435f84c1097a 0xff40c2887108ba 0x123403c880b005e) (w 0x289c52d87350e82 0x2c24010840e91e7 0x289e40187b904e2 0xc6a52dc8f316d9)) (q (w 0x26aa537c181047a 0x1ecc01783fd14b6 0x1d342df87410b32 0x23ce397880b11e6) (w 0x2d4a4d5c0950169 0xacc51c8a5b866a 0x21bc143893d007e 0x9741fe86cd0cba)))) (q (q (q (w 0x21be248849305ca 0x79249ec2b31471 0x1d4a121c24d0486 0x12343a046938d26) (w 0x166439a87b30b9a 0x2a960b88126953f 0x2aee06d86cd0c1e 0x15f42bc821b0fc5)) (q (w 0x1f8e1308a5b0437 0xdec31f85151011 0x19644a585e70bbe 0x28e435282b1054a) (w 0x3ec404ca5b081e 0x1f8c3668abb0dea 0x28e601780db07fa 0x183c354803b0251))) (q (q (w 0x2bcc378403b81fe 0xcd434482b302e2 0x200c3dc8b15081e 0xff451c80ff0076) (w 0xbc4798a9f01b6 0x124424985c90e92 0x202c3a085bf0e9a 0x984233889e8253)) (q (w 0xacc509889d04ea 0x17da44fc0db0246 0x18c444f45f78c5a 0x23cc54f80db07fa) (w 0x1d342488493005e 0x4a440587410b7e 0x227e2f28af28c5b 0x22ba49ec0db1279))))) (q (q (q (q (w 0x22be06d826f16a2 0x195c40a82f91611 0x289c307893d115e 0xbc54f80db07fa) (w 0x18b407d81291016 0x8458842f991e6 0x19643dc840f1612 0x14d428186e50dba)) (q (w 0xbe42be858b0e8e 0x40407d84230e66 0x2a7c06d83fd0c5a 0x17243a4802f11e6) (w 0x202c3a085bf0e9a 0x2cfc46542f98252 0xacc0b8863304ea 0x103c206838f06f6))) (q (q (w 0x3fc01d86310f72 0x124409482f90002 0x17243a687490926 0x36c1fe87410b7e) (w 0xbc479880b153e 0xee09182248003 0xec094c1011385 0x1d3454f88f307fa)) (q (w 0x64058001091a 0xee06d8171139d 0x1bd440442f9805e 0xc72211c7e30d9a) (w 0x200c57986710476 0xacc0b88a1310f6 0xff420783390bca 0x18b607f80fb01b6)))) (q (q (q (w 0xea455a830f0ac9 0x1d843c186f704de 0x1a9434d86a10cb2 0x3fc211853b0c5a) (w 0xbc06d82f901f6 0x8d410f456587fa 0x190c57983b3037a 0x18d458a84251542)) (q (w 0x17742f286590d56 0x16c419c87270e42 0x15942bc825f0436 0xff421183750a76) (w 0x3ec080802f01b6 0x15420dec2f901fe 0x103458a84df15e6 0x87e20783390bca))) (q (q (w 0x193c3b083550849 0xce456d8687043e 0x36c1fe840f081a 0x87e2ca80ff01f6) (w 0x2c544a5889f0b69 0x1a9434d86590f06 0x3fc07d80db043e 0x2b84024421f8b2a)) (q (w 0x2bcc11a853d0be6 0x145c38140498c86 0x1a640248b150332 0x86c19c8adb0bca) (w 0xddc10f857d04be 0x3ec07f81bd06f2 0xbc06d83fd05f2 0x200445a8af68093)))))) (q (q (q (q (q (w 0x20743c1858b0e8e 0x103c15882a50d36 0x36c1fe88af04de 0x17243a48049005e) (w 0x16fc3a685cd0e6a 0x3ec000880b0e82 0x23cc080873301fe 0x217c0b888d4837b)) (q (w 0xd3c3a3421b871e 0xe3c2c58b0b0436 0x2054212840f081a 0x193c32b87610c2a) (w 0x86a10fc0db07fa 0x103c2068b09002e 0x1c9c38f86170f72 0x1d1c42488f5069e))) (q (q (w 0x87c0de85790b16 0x40407d80ff0e66 0xbc06d83fd0076 0x1cd42e487490092) (w 0x1d042df874d0b9a 0x6f647980011016 0x1d1c10dc58b0e65 0xbe62ca88f50fa2)) (q (w 0x5ec3958a931605 0x3fc1a68b0b025a 0x2c34212833301f6 0x185c3dc86ab081e) (w 0xbe4393871f0e42 0x1d2402481bd06ee 0x17342e4874d0e6a 0x202c1fe87410b7e)))) (q (q (q (w 0x401788f301b6 0x36c0bf89ce837b 0xece1fe887686ab 0x15c1e5881306e1) (w 0x1d8435f812d098a 0x1a9434d87b90c2e 0x2c2a211c0db07fa 0x131226fc0ff01f6)) (q (w 0x1d8436484251516 0x137c096860d0c2e 0x10341c7833307fa 0x36c0bf8423081e) (w 0x21dc0de442387fa 0xbc1fe88f30002 0x97417289f08003 0x11c423c8382837b))) (q (q (w 0x26fc238838289bf 0x15460c3890d099e 0x15960db835110d9 0xe0a2d8c90d0e81) (w 0x2c8a2f9c9bf093a 0xbfc4be462d85be 0x286c16782c70c6b 0x1a6639a8687830a)) (q (w 0x15463a085510e5d 0x61c2a885b10be5 0x42a8c7410e5e 0x2a3c50945f39016) (w 0x17ca350c44b01c2 0x23ac3998b6d14ae 0x1a642f9802f07fa 0x17ce000880b0e5e))))) (q (q (q (q (w 0x1d745798b610c89 0x18544018677162a 0x5c415980db0c1e 0x4b402d8ada8d33) (w 0xdec3448699024e 0xacc06d83fd1132 0x1b36248849302e2 0x25431489e502c5)) (q (w 0x10341c180f70d4a 0x112c2388479113a 0x1b34395818b15e2 0x36c09183fd090a) (w 0x15520b1c1710566 0x78c55e85558b16 0x12741c185270b5a 0x78e2c38a990c16))) (q (q (w 0x4f40b288290611 0x12941f2862902a2 0x11e420683830d4a 0xff40f1844b08e2) (w 0x1a6402d88d483c7 0x22641bd868915b6 0xff406d81710566 0x149e14e844887cb)) (q (w 0x15522d6c5a905a6 0x155655e8a91048a 0x15541c1849d0b59 0x15561f988290b0e) (w 0x55404f8af30625 0x1964314812d162a 0x1a942f286790c2e 0xacc06d840d0e02)))) (q (q (q (w 0xe9c1f2409f82e2 0x27c22584550aaa 0x1d240f1818b0e56 0x12407b80fb01fe) (w 0x161c3a68163139e 0x4405826707fa 0xacc3a0830d01b6 0x1262f98171005e)) (q (w 0xbc189c8c516d9 0xcf2024c7330092 0x1a3441188970cf6 0x18c4233860f04ea) (w 0x48c1fe889d024e 0xcf60b882b301b6 0xf9c1c1852b0b59 0x9d22aac4d107be))) (q (q (w 0x200c3dc88231692 0x182e18e86710b5b 0x15540c5872b047a 0x99c1fe81f50e92) (w 0x1d1418680db0002 0x3ec24281710566 0x124c248833d01fe 0x1d0440585870e9a)) (q (w 0xbc2f987330092 0x4fc2ef86188aab 0x4b40aa81510022 0x97c35286170c52) (w 0x155422586a1081a 0x124419e80fb01fe 0x12406d83fd0926 0x17cc0b8802f0566)))))))) (q (q (q (q (q (q (q (w 0x155639985870e9a 0x87c336801504e9 0x4b417c82e70476 0x183c38f8317063a) (w 0x7d43a485ad0ce2 0x1d34159874507fa 0x161c4e780ff01f6 0x18c606d81710e82)) (q (w 0x55400a81ef0edd 0x1964314812d04ea 0x112c20686a50c2e 0x273c07d80ff0c62) (w 0x36c40583fd0aaa 0xbc15980490e66 0x2db22aac5f302e2 0x108c1aa4631891a))) (q (q (w 0x1ccc02485550c62 0x1d7a024c02f0be6 0x1a4c18886b10cb2 0x97406d8ab90ea6) (w 0x22ac53343118202 0xd5612e81711426 0x200c32282b10ebd 0x183c22c82df05c6)) (q (w 0x27f424587651182 0xd54024442382fe 0x202a024c02f0be6 0x1556024873516b6) (w 0x1adc53882bd0ebd 0x183c1c783af1006 0x22e42ed87651182 0xe0c218816f14ce)))) (q (q (q (w 0x134439583e707be 0x40406d83fd15e2 0xf9e3a0818d090a 0x1d7c12a82dd0659) (w 0x198c32c872b1596 0x230420686a502de 0xff40c683e70896 0xcb6080874101b6)) (q (w 0x1ac432c814b0ebd 0xcb455c87530f32 0x1d042aa87330202 0xbc2f980db0002) (w 0xd8a1f3c0490e6a 0x24cc1cf854d0a8e 0x15cc19485710a46 0xf2c1ec874904ae))) (q (q (w 0x11743dc86bf097e 0xbec0c4872b10e2 0xff420f84070ffe 0xe7e318870702da) (w 0x134622e81731181 0xf9c1cf87330202 0x17cc06d80490e6a 0x202c01783fd0002)) (q (w 0xf9e2bc87728003 0x151e2af88a70989 0xc4406d83fd0845 0x19642f043118202) (w 0x109c22586b10b52 0x108e06d83fd0f32 0x13fa2a6c1050ac9 0x20743c1842701ee))))) (q (q (q (q (w 0x286417b44ff8ec2 0x7f60fe82fe8aab 0x103a23ec47d0ea5 0x1ee43f3840f89c6) (w 0x1d4c35886a90cb2 0x159606d83fd0202 0xb3419581fd0661 0x156447c8acc83fb)) (q (w 0xcc625e83d30752 0xcc21d4c6870e5d 0x1043b087830d7e 0x23743cc869b0f72) (w 0x12341fe80e110e2 0xea42e5874908ba 0x17342a843318002 0xea2198c3310e82))) (q (q (w 0xcc62cc83310f66 0x7f6397818503f9 0x13d22acc0790f95 0x320d6c347035a) (w 0xd1e07580e50696 0xd1c52180f7025d 0x17040c281490e8a 0x166420381fd0b96)) (q (w 0x1cbc19887310e8e 0x90444881ce83fb 0xcc654381a914fa 0xd1e40e878315ed) (w 0x172c3a487a70f49 0x52439885cd0e82 0x4285874500f2 0x1cbc1d485cb0e92)))) (q (q (q (w 0x1d44ef41fd83fa 0x5dc35f872b097a 0x117443889a70f72 0x2a7c19183250e82) (w 0x24cc07083a90b9a 0xb341fe872f0e62 0x123419641fd83fa 0x11f402b81468647)) (q (w 0x36c08083230aca 0x1e6c38341478002 0x51c1a5c733073e 0x134419643a983fa) (w 0x11f62c1874c865b 0x1e6a1d4c7470752 0x12f60b68ab9091a 0x1664268c101025d))) (q (q (w 0x1ccc535874503fa 0x1d1c1d487310b16 0x1d340a3821a8753 0xea416687310b06) (w 0x1d020a3c74703fa 0x86a1d4c5cd0766 0x4bc3a243b38202 0xecc1d487310662)) (q (w 0x51c2cc8a9f03fa 0x112c2d4412f8e8e 0xd2c06d81010f32 0x2d6c399414783fa) (w 0x51c24683230e82 0x2a5c179414783fa 0xbcc268873285e7 0x142c3a482570652)))))) (q (q (q (q (q (w 0x51c3988a6b0e8a 0x51e00081fd0b32 0x36c19681010845 0x1d22179c10107fa) (w 0x29ac3fa87450a16 0x161c39982f30e62 0x7f400081470e9a 0x7f41d48730828f)) (q (w 0xc8e0978147153e 0x29ac196c50b0e89 0x172c3a483230002 0x1cca097c12f028e) (w 0x1d04197839f097a 0x354167892d05fe 0x904166873103fa 0xbcc4e14147858e))) (q (q (w 0x1cc40fe81470e9a 0x1d020a3c12f059a 0x51c2e68a9f10ee 0xff409782cd0e62) (w 0x7b43af412f83fa 0x138c13a41478fce 0x1ac435486591046 0x7f60df81d283db)) (q (w 0x1cd204bc069012d 0xc1c0f2412f825e 0xbce3ea88b6859f 0xc8e172882f062e) (w 0x2cba198c1b11055 0x24144f54307860e 0xe7e1ef8a248697 0x23da1d4c0fb0075)))) (q (q (q (w 0x20021d9c26101f6 0xea409744239096 0x16941cd86ca8753 0x12f611a8b368737) (w 0x1cca268c53715d1 0x4bc2a8858706aa 0x133a271c7410b7e 0xbcc43d4447888e)) (q (w 0xb943e0826e85e7 0xe3c340456584ba 0x63e0c78a0e8ae3 0x15ba2b9c5c91585) (w 0x11a43ed456f8b7a 0xa7e005829e8bc3 0x219a1dec5c70779 0x142c1a545f3836a))) (q (q (w 0x18c616088d68697 0x230214fc381053d 0x26fa1c0c1710896 0x196c2f44681830e) (w 0x1a1e08081bc8bd3 0x1ee4513840f04e1 0x103e35886a90cb2 0x270a030c06107f5)) (q (w 0x4ba188c12f0622 0xc46188874d118a 0x1d0234cc2b3025d 0x86a188c72f0622) (w 0x1b36397812f06aa 0x1cac04f845507c9 0x3fc1a781e30316 0x273c21280f701f6))))) (q (q (q (q (w 0xc341fe816303da 0x1d1c1aa87330092 0x4bc2e482b302e2 0x5aa04fc7310e5e) (w 0xf1c1e28919053a 0x15a459e83830236 0x15cc238847909e6 0x27c3a281f50a46)) (q (w 0x1ccc1f988290612 0xc4409785c906aa 0x1d3204fc7310e5e 0x1b3404f816389c6) (w 0x27e3988311096a 0x4bc3a686870435 0x12d4271872f0e62 0x139a0f1c7310622))) (q (q (w 0x87c13741ed893a 0x1c7c47a82f90af2 0xea407f82b30b5a 0x12428583fd0076) (w 0xee09786870e66 0x119c19b80830f89 0xb845798aad0bca 0x182c18b823b046a)) (q (w 0x3fc2d6867102e2 0xecc19e812f07fa 0xec24884930d32 0x4bc024850b0e9a) (w 0x78c3a384e30e92 0x1cc43978311096a 0xc4c3a0403b813e 0xec52c812f0e62)))) (q (q (q (w 0x27543d885ba8107 0x23ac3a0409f8a92 0x20c3998731025e 0x204c4cd41e387fa) (w 0x4140818a43081e 0x1e4437869301ee 0xec0c38049080e 0xff4398825d03c6)) (q (w 0x1ccc09782e509b6 0x12d439881630106 0x8d431d416383c6 0x287c2b285970476) (w 0x143437384d90566 0x1d343a4825d09f2 0x63c26e8564843f 0x1c7c40084850566))) (q (q (w 0x87c3a3854d144e 0x6f408182e50092 0x58c3a281f50e92 0xec1fe825d0d42) (w 0x1cc409781e30e9a 0x12d427180830e66 0x4ba01dc73103c6 0x20e3a68741134a)) (q (w 0x46a0b1c1710e5d 0x2d640df8245004e 0xa84294402790aa 0x240407a880d017e) (w 0x29b4013827d0be2 0x1ccc20388290612 0x20c1f985c90076 0x9c0918550804f))))))) (q (q (q (q (q (q (w 0x9e04185c9096a 0x20e29d85351555 0x142c0f1c58b0e8d 0x1d24399812f0092) (w 0x25ac01d4027804e 0x4ba013c0270e66 0x7d63a680270812 0x15a411388551231)) (q (w 0x17241f985730a46 0x4040b087410076 0x9c097872f0e9a 0x17a20b0c1f50e8a) (w 0x1dc42d3860d0ab6 0x1240b8810105ca 0x9c39781610e92 0x1d02013c74d025e))) (q (q (w 0xec097822f134a 0x141a013c0270e9a 0x11743cc4161931a 0x21545a2852883eb) (w 0x21542fc8962843f 0x89e2de89191686 0x16f42a883811509 0x111450a821e848b)) (q (w 0x3940758383001a 0x1e4114809f150a 0x16f4080872f0bf2 0x27e2b785870e66) (w 0xff42fc81f50489 0x9c3a4809f0ade 0x89210fc12f0076 0xff411382450ca6)))) (q (q (q (w 0x9c3a4809f0b7a 0x87c242812f0076 0x10ec1c786b6843f 0x48c1fe88b9113a) (w 0x1ee40b889ff075e 0x10da112caa50c1e 0x5260a487450a16 0x161c39981010e5e)) (q (w 0xec013812f0092 0x7d610f81f5044f 0x29bc053803d011d 0x181402b8a93047a) (w 0x1164303867706de 0x18541a68333096e 0x176c45c88c10c26 0xff4397817f13fa))) (q (q (w 0x161c39981490916 0x89c01d80270092 0xee0fa812f043e 0x1ac430b8aa50aa1) (w 0x89c09783fd084e 0xec3a085bf043e 0x8942a8403d804e 0x4bc2c387330b5e)) (q (w 0x1d042df821f044e 0x9e01e80270076 0x26f201dca8d088d 0x16c401d84df0946) (w 0xc5a01dc7410b7e 0x15f4436403d85e6 0x29ba024c1010f6a 0x5260c083d90f7e))))) (q (q (q (q (w 0x7d601380e10e61 0x27c2de8653023d 0x7d435d85570e82 0x9a04fc0270186) (w 0x2cf40fe421f823e 0x7f613e82c910aa 0x102c2f383351255 0x271c3dc8783020a)) (q (w 0x117435f86bd119a 0x37c06688bb02f2 0x1e40fe873305ca 0x27c3a6848d043e) (w 0x30c1fe86bb0e8a 0x7d43a0812f004e 0x8ec11a8644813f 0x1ccc17285b683fb))) (q (q (w 0x1043c1858b0106 0x22ec46689c70d7a 0x5e41fe874d091a 0x37c066858308ba) (w 0x1aec3a2850b0e8e 0x30c0fa809f0e92 0x1d04000812f004e 0x7d4013811f045e)) (q (w 0x9e14e81668003 0x16a2041c1450891 0x3dc51e409f90aa 0x4be49b87ae81bf) (w 0x2c5413a819b0cd9 0x87e579803c83eb 0x49a112cb6b0989 0x17fc32142278d82)))) (q (q (q (w 0x24340f684ce8453 0x1cd43a085cd0f36 0x1b1c2d2422f88ee 0xa7643184c4848b) (w 0xc6a150c3b115c5 0xb265798317097a 0xbc2179c09502d1 0x11ec1c141dd83ba)) (q (w 0x88c0f242f188e6 0xbe602b88c88447 0x7d2188c23b15e5 0xadc3214313966e) (w 0xc4418e4337854e 0xaf43214311862e 0x5c275433d8556 0xc440eb8b3686ab))) (q (q (w 0x97c13741d78592 0xe061fa83728593 0x1f1a0ddc4050375 0xea65628a690662) (w 0x29a421382eb0375 0x6ee080876114f2 0xac413a81e70639 0x86c0808aa48563)) (q (w 0x196c51e847c8763 0x86c08083b10c1a 0x1d843c183a88763 0x1cd21d4c48d0202) (w 0x8bc39c43b18762 0x8be1868001096a 0xece0808173024d 0x18321e2c22f0e82)))))) (q (q (q (q (q (w 0x8bc3a083c50752 0x1cc410d83b108fa 0xea6021842a845f 0x8be069822f0e5d) (w 0x1cc21a4c3490705 0xea40dd422f845e 0x6ee3b0810114d2 0xa60168029015d)) (q (w 0x12441d4c403084d 0xf16117872e8763 0x61c2e484770fc9 0xf963228544878f) (w 0x105a204c0dd1295 0xaf4484440b88e6 0x11241c1440f8512 0x49c45589f28877))) (q (q (w 0x115603c882c888f 0x4040b980d311b1 0x1d8443a445984ba 0x49c307860d1006) (w 0x27f2251c0d308cf 0x97415980d3100a 0xa242bd8160897b 0x126024857f10da)) (q (w 0x111a0b0c4b112c5 0x11dc1cf44d98202 0x1260808048873f 0x297226ec0bd01e5) (w 0x6444ac44e38692 0x285c0b082ce8323 0xb3e23084c682c3 0xdca275c0950055)))) (q (q (q (w 0xa5c176407580ea 0x13fa14bc80111ea 0x18b2279c8f50aee 0x13fe18e83170476) (w 0xa72167c3d3059d 0x2b3214ec7830ec2 0x141e21284270082 0x24da286c33d04dd)) (q (w 0x14a626284c108a2 0x11322a2c53511f1 0x113627f833705c6 0x40c57c45518d12) (w 0x15a601c85de8ab7 0x29222b7c5c11305 0xb3c2a8457387c6 0x169608089fa8afb))) (q (q (w 0x169e06b80c70bcd 0xdb21f1c3e31355 0x9a44f545ad8686 0x15ec210850284d3) (w 0x13ce3c184f28843 0xd5646a819b06a9 0x1d8453484fd0855 0x16c6068833689fb)) (q (w 0x26ca2e0c18d0fc9 0x18b431f85e50ab6 0xd4421545db85be 0x101454e45e981fe) (w 0x3fc1a888ec880b 0x182e12a88c68bff 0x21e231dc5cb0e69 0x192a329c2b302f2))))) (q (q (q (q (w 0x1542336c23f0bc6 0x1bc57e46878cee 0x1a4e423840c80df 0x216234cc0db024d) (w 0x1a32350c4630582 0x230a358c5df08ae 0x24d235bc2eb036a 0x32360c0e1140a)) (q (w 0xfcc518839b035a 0xfcc4f3839a835b 0x6b4169439b88e2 0x50c0a285a90a56) (w 0x133c0c6837f146e 0x6b623884cb07e6 0x1cf2169c39b0e71 0x132c1698001035a))) (q (q (w 0x10b42b141ad88e2 0x6f60de873285a7 0x2bc2114c2290109 0x1d644b6439b8316) (w 0xc7c4068932885b 0x6b624c81ac863f 0x36409680170825 0x1afc3dc86c90c2e)) (q (w 0x14ae16084588997 0x4e0958013024d 0x1260db83510091 0x1af409580a30989) (w 0x16a60808a790c1a 0xa2c00985690255 0x1b243318617127e 0x16a4245837b122e)))) (q (q (q (w 0xaa4119863f0c8a 0x27bc18b831b0572 0xe442645698202 0x122c009812b122e) (w 0x1844362893f0516 0x19cc33b865b14f2 0x4044f785690cde 0x4b401b89688073)) (q (w 0x298a2b4c9b9024e 0x50416b42c7858e 0x16a6227837a8283 0x103401b80170e21) (w 0x1b1e093812d0826 0x8ce11982350d29 0x19ba366c3d31271 0x13442af46dd930a))) (q (q (w 0x1c0e15a83148dcf 0x168a24ac7a30929 0xccc272841d0896 0x33c0718106883b) (w 0x100420644e584ba 0x1dc623a890a8e0f 0x140a3d1c2e912f1 0x243a1a9c50506a6)) (w 0x1e2c2b04503831a 0x144c28585350b1e 0x1e9623784ce8f17 0x1e9e11e817b0639)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(3,220453289377796),(9,1261025489527685125),(17,7674638256168252850309),(19,8191210156572640805006),(20,7674732831760427630725),(21,66800826099900788803485832),(23,57180443811892),(24,108312298430598),(28,2535541387120615099367919246843921),(29,140204712394848),(30,314465182133603519358027694100),(34,122060220211335),(36,3837386685925652897799),(39,122060220457095),(47,15237433991083321770006),(48,72543814259588357871050887),(55,117108257243269),(58,114362363879569),(65,122060556427451),(71,1216014784571498502),(75,1040456872476450951),(79,1153060607593193646),(89,11806208974138261053457),(92,38388006967746290789048373),(96,959366236768223379),(104,222652782518278),(111,11437661439067005837365),(131,6287759921559154487898967522721796),(132,3173083187703512612868),(133,10268893316),(134,968373436425642131),(141,12282159236),(143,10201243669),(144,14429642884),(148,140193571217431),(151,129672347205793216497139744),(153,720660063086346385),(160,9298023808193461969043),(163,762659319474357768217977626628),(164,4169401060404111065105),(172,7674638251220450508936),(176,1153061708514320556),(177,10201079841),(190,12987016787981905371153),(199,1013431976714248337),(200,1153054010859069593),(207,1819509227992162308),(214,1153060607929049303),(221,1022576859608056048777141886980),(222,6715186846716559532054),(235,122113314269304000203890720),(238,4648863265240792809516),(240,138551351550132),(241,1499238),(245,13577312605488242360365),(246,15101321420),(248,15385147558008279416877),(249,13134550210374361653293),(250,762601591975086493424551100422),(251,105015642824869),(254,1842034374364053553),(255,1135012672032907412),(257,9445872508401712857269),(259,1153060607593275566),(267,1396146124410445839),(269,1892406),(271,8194407945057408445782999397826580),(273,105015844151468),(274,279807698175895012607363776544),(275,1589788262325731348),(276,22971730602180277816107012),(277,140750441848977),(278,131957436235919),(279,9335092931777203462169),(281,27203819665191654117482543),(288,12953534641),(289,12483698833),(290,140754468700333),(291,869299194305134737),(296,1787959290313760772),(297,1085491218207908000),(308,881447464110555515214675484723),(309,227799103071384261606997393420),(331,7748667836847487804650263450927150),(332,155039394127890),(334,1022644862607760090003017424928),(335,999912927468396679),(336,33551012250551835888664620),(344,96725429056282854917668884),(355,1139516821349032083),(356,1387141674538803220),(359,1585329197751574560),(361,11843318662559812943920),(362,1013430876867526816),(365,4686035991410395086913),(375,4648867771589467684908),(376,139103053717710),(377,8191286718314249896081),(379,140200686117036),(380,1445730799080120340),(382,9445881489759759950000),(383,12953575596),(386,9335137974922853712048),(387,17114325164),(388,12819292332),(392,122113314269304000203948064),(393,1000348642757232654570198564870),(396,7708197100478707265419444872773700),(399,9334921799941246689430),(400,108203546882508916916019270),(401,38386863053417298511839264),(406,125351909728359),(408,127001042673703),(411,222105711386670),(414,222105442885678),(419,124826276857169123925016614),(420,1031444175731146949),(421,34156213174254881670037540),(425,886463599641382996314285588558),(426,7221231096757792477544315527307269),(445,224306412503116),(448,123708212650120),(459,13758939272),(461,1153045214564941969),(463,1153060607929000143),(465,99516540985477),(466,130303671771268),(468,1540282755714834454),(472,1540300897656692758),(473,10330613578273650843668),(478,140203840512193),(479,9445746390018014355616),(482,1139537711398584407),(483,1139543211977121945),(497,932341890627543176),(498,33854018585804027250196524),(499,14093884491596093177907),(514,1540282755445891091),(516,1387164214124494853),(517,139102919499972),(519,6287858957367055425590094073315350),(526,940898810617582739228304310309),(528,108202919607636519708975187),(529,11474446833129337110590),(534,15385071003415039746116),(539,2089062),(541,999920077381402778),(543,1720444885033402462),(544,124826092304153396034289690),(547,18135916674775919785852948),(550,14906410425564845760544),(554,132504104517785),(556,3579060196456274501657),(563,232759023736076107084845989908),(574,1892478),(575,138553499295956),(577,4612235516962065334297),(586,3542202753600629358668),(587,132506520756388),(589,227807264501402406704774324244),(593,28412966764657727915630614),(606,3578961114515558834198),(613,13023815693936053395461),(616,34156250045217882449068076),(620,26296350433634148407255060),(622,810731505945059460),(623,139103322218702),(624,114852565098905084663398469),(625,9335083949321390563534),(626,6287759928510736227634058669236230),(627,123710025187532),(629,66800826311576018872311944),(633,1022593785491953435013056020567),(635,111225344864161882049978405),(638,124825465155388385798840342),(639,122113314206227216806109216),(641,1153045214095081665),(643,846781817947993538733074399308),(646,14906356349382961774612),(656,33853944789827131569438764),(658,140202833862860),(659,999920078253695163),(660,15054128493344745832480),(661,4612122915423690072089),(663,1135039062862176420),(664,9408974517204422500559),(668,108203030288100962167349295),(671,14093884496543895789647),(674,14093884491596093415511),(675,279807698323500492044639010848),(678,3800421137435417001991),(680,792315780617812745034083524640),(681,1144046262788145329),(682,1148557008569901247),(684,106115020202137),(685,1787976884513071108),(686,106389641590200916993515552),(690,38385793119740276307787796),(691,11843318661460032880688),(692,6896712542192339286123809593303060),(693,1153054011731583152),(695,1148557009174118593),(696,418872699906048006),(697,127007485730952),(702,7140200496266264110435793509998624),(704,1896082519909613618),(718,38388006895683750760792096),(722,10330568524685056933913),(723,1842001386330562566),(724,15053106167432971141196),(726,1031441426616467592),(728,2398351474449956642822),(736,1153054010859290817),(748,213856219611140),(749,421967250557140012251861602034232080875524),(750,216055242866692),(751,218254266122244),(752,562996686692442132),(753,213858904293420),(754,222652312633348),(755,224851335888900),(756,12618036868861837647879),(757,15385147558008749203476),(758,4612122914324513988628),(759,11400650838089163833364),(760,12617949317),(761,108210298305266000844955695),(762,81073589989720068),(763,2400521),(764,17114587340),(767,124825649627337670323806215),(768,1211530428679929937),(769,3318031),(770,3350799),(771,3481873),(772,3547409),(773,106115624304785),(776,3449113),(778,3514649),(779,3547417),(782,3318043),(783,3350811),(785,2892061),(787,3514653),(788,3547421),(790,1819489987813892140),(791,3252517),(792,229256563695669),(793,3350821),(794,1153027619962585248),(795,3252519),(796,191870819483724),(797,141304224686144),(798,128452426897000134244352014),(799,217707194990636),(800,213861052039244),(801,222105241501740),(802,224854020571180),(803,216060075294796),(804,220458121805900),(806,167681563672652),(808,13023964316573926596628),(809,3578961118363849736228),(812,3547445),(813,3383607),(815,3449143),(817,3547447),(822,4132331908230449299472),(828,3547457),(829,3252549),(830,3689691126247949647876),(831,3252551),(832,140752589545625),(834,3252585),(835,1059710829103454884412294357024),(836,222657145061452),(837,218259904036963),(838,217709342736460),(839,1878068121400131634),(840,4612068860133399461920),(841,102770058275970783923052564),(842,4132476041012858945552),(844,10330559516384881221654),(846,2793793),(847,684615868541837365),(848,4612235510914549719072),(849,1085498366040080493),(851,255044968012293734397450125334),(853,3449175),(854,1030089729150913121982588534788),(855,3514711),(856,37782363308677425270931460),(857,38387453493357689371549721),(858,2271852729299684337512623165022254),(859,314473646274736963223181254703),(860,34155954870289456265691158),(861,15369412756),(864,4612068869479718101042),(866,3514721),(867,6896712539471997906047565113270292),(869,9445872508401713119436),(870,111225344864159682825822285),(872,1661881595122647120),(873,3449189),(874,3481957),(875,37782769240641937435402317),(877,38388006967746293205008422),(878,1445725307562344510),(879,3449191),(880,3481959),(883,61146779985817827149719797685241200684),(884,9445818456959444811983),(885,1148557009375109293),(886,33854018585810625662386222),(887,9445872508401713119445),(888,19647332235236435579551764),(891,3481969),(892,9408979020254294057173),(893,84122438541444),(895,1860053722890649650),(896,250091696365813772688205946885),(897,11806479192865823432752),(898,19647258416744840498020384),(899,1531274456545263635),(900,1747442840008957956),(901,126035128867289459990429732),(903,14056927951404959334448),(904,3136320334185749331972),(909,14130714927699797540944),(910,436895898468384793),(935,12618036870511105556559),(936,1720444885033271358),(937,1540282755446382614),(938,1878069770868924493),(939,4685909895568832315417),(940,3416421),(941,279807698323500494243930701892),(942,11363577188362718978073),(943,11363577188362450542617),(944,3383639),(945,18740379584583234373206036),(946,25691961310803128658108438),(947,3416445),(948,37782916796576829731733536),(949,37783433354953239219109920),(950,37783433323428041827393568),(951,3689546993467687747588),(952,1153045213960839328),(953,14093884496544566927422),(954,2576175537620538743601358491303982),(955,1396183508611162134),(956,13023973324872827199510),(957,12655038443398636167190),(958,1540282755446104086),(959,1396149973036736534),(960,12544348973408069525524),(961,3383679),(962,3137917),(963,123709488226454),(964,14295670917),(965,38388006967746293205008432),(966,309521886228302930912586989648),(967,1387141674136125465),(968,1387154319325175833),(969,123705327009928),(970,106113140965512),(971,1148557007965921468),(972,3468402264857574031380),(973,10805313600),(974,2531613),(975,103670075013913113367658534),(976,1878034033519509524),(977,1720444884026351671),(978,9445746397715938058400),(979,11806425149670160539665),(980,38387896273767753061204000),(981,314473646385412920766806753312),(982,3449141),(985,141295700901952),(987,27808430166937916458303505),(988,3416405),(989,2892117),(990,29319919527919614859722784),(993,3449173),(994,227806659927749087301925502988),(995,115465033918161135642271766),(996,15101239501),(998,1720444885033402430),(999,14899929223),(1001,14093884498192558989367),(1002,3137857),(1003,38386973832963681350451225),(1004,38387896273750158727315488),(1005,4612100396326377119764),(1006,2629943),(1007,115464222261428487545389103),(1008,120960574922900),(1012,1031448024155627655),(1013,3023207),(1014,84122639433780),(1015,132506252263560),(1016,3320765255823988736044),(1017,117110606307475),(1019,118210855846020),(1020,1153060607593291957),(1021,1153061705292841113),(1022,4686035991410395062292),(1024,14093884491596093440062),(1025,3416373),(1027,2793781),(1031,27808430103891370167156756),(1032,38388006967746293205270608),(1034,3514709),(1035,132504104501384),(1036,1013428127349784711),(1037,123709488152726),(1038,3383655),(1039,4685909893919564873760),(1040,9445872500154973159629),(1041,15384967400829514850324),(1042,1148550411231821977),(1043,1035945575193837702),(1046,132504104517768),(1047,38385793119740276106379296),(1048,3121461),(1049,4612235510911798231065),(1050,37783433336941040001228877),(1051,1391681012522254396),(1052,1711437685778554933),(1053,1445688469291941908),(1054,1855518784765788192),(1055,1445724207111176252),(1056,563017030140698686),(1057,15369674916),(1058,4612235510911798231076),(1059,1387154318989631508),(1061,3137847),(1063,2140029502323630850052),(1064,1135039062862299332),(1065,15906218120),(1066,139100905971886),(1067,1878069772278267964),(1068,37783433305411993916112928),(1069,37783433305410893599178784),(1070,1387141674270367780),(1071,3689754181594427990020),(1072,7708197100478707265419444872511524),(1074,11806488200064608370720),(1076,1396149973036736550),(1077,38387896215219308503482400),(1080,1531277205324841013),(1081,1711437685778513980),(1084,19647332235247982129479712),(1085,19647332235247982129446932),(1086,12544200349122673680409),(1087,1153054011731607725),(1088,1544788004811014176),(1089,37783433354935644885319712),(1090,37783433354935644281241632),(1091,38388006967746293205024828),(1092,12987016787982039588881),(1093,1535796200598241372),(1094,69217054268010726790176788),(1095,114860497212360430753120276),(1097,1711498158918287452),(1098,68725181423666),(1101,37783433354950489835978772),(1104,106115557138606),(1105,1711436584052219964),(1106,119861197504711),(1108,279807093712985204193264795680),(1109,2531609),(1110,12148121748),(1112,15237582613718174720022),(1113,1265547233580154912),(1118,1585320401457348633),(1119,15369273477),(1120,27808430166941764950343700),(1123,869299194305052817),(1125,19647258394216945212899348),(1126,38386973855493775927328800),(1127,1540278906014556182),(1128,19647258394216945212899336),(1129,38388006873149807557795872),(1132,18135842874288826065534996),(1133,15790975927630359339028),(1135,84122707042440),(1136,999887088206897294),(1137,14020088513050473963612),(1138,14020088513050473570349),(1139,10738671764),(1140,1441220604597764121),(1143,9445602264933125587089),(1144,9445881489759759761553),(1146,14093884496544566927454),(1148,1720444884026613847),(1149,13245334269153927553118),(1150,4686035991410395021332),(1151,4686035992510107975705),(1153,38387490413869084560539692),(1155,1035927981732978822),(1160,14020088513050473963580),(1161,87971199107205),(1162,6287858957367055425590093871939606),(1163,12987070831176427241489),(1164,1153060609002873020),(1165,1531305795311542354),(1166,117111143178393),(1167,636364051456599911014700556424),(1168,633898146381262183640384176321),(1169,421971072087625417400454733424663906689046),(1170,1711436586065502268),(1171,125906229338245),(1172,13208364209916567396390),(1175,38387564200851427920691238),(1176,139103322153108),(1177,139101174472878),(1179,1837530776884428881),(1181,1585320401323024416),(1183,1396149973036507155),(1184,1761334),(1185,1585336894333083680),(1186,936862535100989575),(1187,16980287693),(1188,14967038156),(1189,11363649242107861958661),(1190,13208440776058035019846),(1191,14094708658021262041135),(1192,7674638256168252833925),(1193,12987016787981436035104),(1194,12987070831176964505632),(1195,14020097521898996146236),(1197,1711436584052072507),(1198,208915598639163),(1199,1720444884831576111),(1200,1720444882952527919),(1201,1153061708514443439),(1202,114859759342597481028755488),(1203,7261894951168312449307894763348000),(1204,841829755485587614731245502468),(1206,13134568226422474448964),(1207,1085491219885859020),(1208,314474552489432276284576596023),(1209,115465402853049207104331808),(1210,940942028867007175288410374204),(1211,118207567093831),(1213,1135030266031153300),(1215,1148557009375428796),(1216,118211191816324),(1219,16175022289),(1220,138553499295951),(1221,38388006895683750760775712),(1223,1783495277937418316),(1224,12986944723789791100945),(1225,1585335794821480513),(1226,29319919473846178935898120),(1227,19647332235249081641074710),(1228,4612194975767178092576),(1229,1026937276561793160),(1230,132504439890055),(1231,13960265861),(1232,1026937277233332422),(1233,117111143178387),(1235,29319919527918515347783700),(1236,1153060609002741965),(1238,1531292598487629849),(1239,9445818456959310471328),(1240,11437445232199360462895),(1242,13208337187768711651407),(1243,140202699505868),(1244,12544240884268098854917),(1245,14020088513050138124341),(1248,314474553079777614144354091056),(1249,2089014),(1250,119859452272786),(1251,29319919527919614859411478),(1252,13135149190774271000644),(1253,4686035998008270110773),(1254,4612122919273994035232),(1256,38085775292144261253210151),(1257,87971198992519),(1258,1153061708514320560),(1259,37178048044889095121666070),(1260,309514329740872988338164072470),(1261,1148550409084076185),(1262,106113140965524),(1264,12544200348022960726041),(1265,123323420671532149682978848),(1267,15369732309),(1268,31133160660864922755940356),(1269,13134590746619634556964),(1270,29319919527921814218211350),(1271,4612122917624860639254),(1273,1387141674270367764),(1274,14765695109),(1275,436895897662726166),(1276,1585320401323032601),(1280,1531277205324726297),(1281,103670074941846170930438166),(1283,9445881516150320775343),(1284,77380661375799826956157078),(1285,1153054010859307228),(1286,1013431976714698897),(1288,15369674900),(1289,1387155418836803634),(1291,1153061708514320574),(1294,84122707067025),(1295,36875853429412795251048468),(1296,1445708812404686873),(1297,139104396026020),(1300,869298093988085913),(1301,1387177408398270484),(1302,14430101639),(1303,1441220604597878809),(1304,15101255815),(1305,87971199090823),(1306,125908847075476),(1309,11437553318590417354774),(1311,93696436884977388666396697),(1312,38387453493361538668937248),(1313,87971199107220),(1314,125908377272518),(1315,1085493418707820751),(1317,1441205211435089980),(1318,1004416529646256264),(1319,132506252247176),(1320,125908376821907),(1321,87971199107207),(1322,100616052613255),(1324,15100993689),(1326,139103322153156),(1327,123707340300436),(1328,96768634232968),(1330,11806479192865823432736),(1333,15369470133),(1334,12752183431),(1336,38386715538020300621275180),(1337,38388006945224996063715360),(1338,38388006954232195318456352),(1339,15101280465),(1340,15237433991081979469849),(1341,4612235510914549817376),(1343,123707206082711),(1344,100617059352726),(1345,72846082459332233862955144),(1346,9408979020803647176885),(1348,1261021640901402632),(1353,1122320),(1354,9799016580),(1357,1144046262788169905),(1361,1396163716931960851),(1362,1261043631469543444),(1363,13577312602188096593959),(1364,14020088513049064382509),(1366,38386900045993434027507756),(1367,1585320401457225760),(1368,1724914395572043808),(1369,2140065532221906542598),(1371,14093884489946423287870),(1376,9445872508951535943856),(1378,103367843486942513972305945),(1379,1783478785128718412),(1380,120960574496901),(1381,11437373172956055117849),(1382,3763541157889266212870),(1383,87971199082632),(1384,14093884498193834369086),(1387,959354691828908165),(1388,15237433991081509568537),(1389,1842020078028251140),(1391,1315079681447600149),(1394,4612122914324849532953),(1395,2140056525022651785220),(1397,1711436585125765173),(1398,14093884498193834369118),(1399,1585335794821480473),(1401,1819524072808636460),(1402,7748766872050630666602952947974206),(1405,13208337187768711503919),(1410,569517103277352646072343863432),(1411,14093884496544365289527),(1412,841829452995864751357164568580),(1415,14093884496544566591535),(1417,30226355566146061338861572),(1418,11363649248705133256724),(1419,1720444882952626235),(1420,1783494178157273166),(1423,84122774061188),(1424,104465886920839),(1428,1148524020670898357),(1432,14020088505352482988085),(1433,1387176309222187044),(1434,15100747924),(1437,13134550211474074664996),(1438,16174760113),(1443,1932095923027591238),(1445,11363649248705133297709),(1446,11806425149670295044143),(1450,855787294971756698),(1454,125907034873992),(1460,2361467000100808409132),(1462,1499262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206a16ac3f505a9 0x3642f247af8226 0x19fc1a940c98192 0xafc0cc8b3281b3) (w 0x61c14f47b191ca 0x15dc214429f894a 0x77c18082d6894b 0xfac1b641df8536)) (q (w 0xfae29d843e85af 0x259a3dac0ed0835 0x1723dfc4d715f6 0x14001819d0bee) (w 0x17bc3ed8272800b 0x9ce16086c080bb 0x131a2f7c46b0fe1 0x22ac09545f788be))) (q (q (w 0x21e2360c10110ba 0x8e431647c1856a 0x9b42bc89108f97 0x1b6436a86590e2a) (w 0x10ba36ac51313d6 0x11d44d746d9949a 0x34c16082748fa3 0xb0c28d85a28fb7)) (q (w 0x13041d583dc8fc7 0x5d418e43ab898e 0xd143da43dd8576 0x1f9607484188f6b) (w 0x1f9e0f481e704e9 0x1ac43e983b50b65 0x74065803f0f06 0x21ec4cb846b0cde)))) (q (q (q (w 0x20bc46983170f82 0xaec172858f04ba 0x1f4e246898a8d63 0xfea3fac9d70f51) (w 0x20fc1ee47ff8776 0x20262bc8996900b 0x191c4c7859511e9 0x18fa341c6830cfe)) (q (w 0x2407940d981b2 0x1af43c188f49017 0x204e2468798901b 0x144c40dc50b12d9) (w 0x116c1fe89a69053 0x1a0e34183529057 0x1f4a424c81d0f06 0x89c263484d8546))) (q (q (w 0xe60bf8038844f 0x14d440e878315e9 0x219e089879490c7 0x2aca3bbc777160d) (w 0x81404640438086 0x10b621686f4840b 0x190a3f5c7eb0abd 0xae4176486d8432)) (q (w 0x10fc10e8b170fe2 0x1a24335858f0b6a 0x21be2e787d08b6b 0x1122405c00b1015) (w 0x26a2018c4170062 0x163c35044498b7a 0x211e42388708d43 0x1ee4364865901c2))))) (q (q (q (q (w 0x1d9c4ba48758d7e 0x10b42b048778eb2 0x1a22216c5350a16 0x16842498af30726) (w 0x23e421f85b30b3e 0x193c32c87830e32 0x123414e45618b1e 0xa6c0fc8222853b)) (q (w 0x88e0bc8a7a83f3 0x178214dc0170675 0x13ba19dc89501c2 0x22543a543498692) (w 0x1cf22f0c7390e62 0xdca43cc7390002 0x1fc219fc33f07d2 0xc5c2d182110716))) (q (q (w 0xe2e4b2895b063a 0x12ca1f4c0d31511 0x10fa259c37d06fe 0xe0a448c751043a) (w 0x28ca44ac46f08ea 0x173c0c84897830a 0xb1e17a82c68323 0x246216ac18b05a9)) (q (w 0xb0419d42f58b96 0x201615d88048677 0x15f2119c2330d69 0xae4059457d82f2) (w 0x1ad62c788e28167 0x2c1a3c7c2c10f1d 0x22660b882e51562 0x1dda24ec49d0f49)))) (q (q (q (w 0x1b9437086630e46 0x8f443246e185ca 0xe744d0477782f6 0xefc527439d86d2) (w 0x1e9623789e6877f 0x176a280c5010f8d 0xd0416b45db9362 0x179c563852885af)) (q (w 0x50c4bd43418bbe 0x227608b8a528287 0x121c1bd89370bed 0x282a2fbc9e30916) (w 0x8f41ee489f8b86 0x22ae1fa8a0c914f 0x2552320c6410e11 0x98c4cb470982fe))) (q (q (w 0x233c14348af8552 0x234a45ac65b0ec2 0x173c2e048b788d2 0x22e623189f88b83) (w 0xe8627783a110a1 0x118c15d838b098d 0x13be17185e28717 0xe921c5c1790715)) (q (w 0x11c0e442098412 0xe9648f88a0808f 0x1cc2428c0e11455 0xfcc49048a19142) (w 0xb3616687309177 0x208200fc01f0c81 0x1df44cb48218b92 0x1df60bf8a03091a)))))) (q (q (q (q (q (w 0xed43f88b0f0a41 0x22ca290c7510b66 0x23d2459caa502e2 0x15dc42d43218642) (w 0x1afc3dc82c110e2 0x274a461c45b098e 0x116c20648c580ce 0x17b606d85ec9193)) (q (w 0x2b2c15f88131229 0x116c12e89f30202 0x1e0435286590cc6 0x9444c7481381b6) (w 0x1e6606d8798919f 0x20aa1f2c90307c9 0xc0c19448d5891a 0x874020884e91af))) (q (q (w 0x38c43582bf055a 0x1f4c53a89c7019e 0x123446a88cd0b1e 0x32020c45b07fa) (w 0x17cc31e40cf9462 0xbac10b8541036a 0xb04234883681c7 0x85e23a87e0836b)) (q (w 0xe8c086889d0019 0x17ce08e8786843b 0x69c4ee8897163d 0x24ec2b4463d84f2) (w 0x20de03c8b5c8fc3 0x213e1f985cf0a05 0x32435caeb0fe1 0x9241944897804a)))) (q (q (q (w 0xb4e169831c8493 0x1e82152c2a50eb9 0x1d7644286710af2 0x1cea3d0c5791375) (w 0x220421548858002 0x1644243876a8857 0x191615c86448ed7 0x2c823d0c7a104dd)) (q (w 0x5dc350488185f6 0x1d643b38860913b 0x215c35448618a26 0xefe1f983be90af) (w 0x43a58ae51025 0x43c0874a9027 0xea624383a88f03 0x144c3ac87670631))) (q (q (w 0xa244e8826e8633 0x40433086571596 0xb7c457466184ba 0x23361188562915f) (w 0x18b4082801d0bc9 0x2a8c136826f1696 0x198c32c88690512 0x2394435401d84ba)) (q (w 0xa1401f84e484db 0x1cda142c25d050e 0x2ca44774287910a 0x1074430428991e2) (w 0x10763b3851310ee 0x157213ec27d0e61 0xc2c0b344e58ef2 0x35444d41678126))))) (q (q (q (q (w 0xaec47f430b88d2 0x2bc0fd808c8abb 0x14ec520408d816a 0x7ee4c7868d015f) (w 0x27b2435c4570fe1 0x2102442c48708a2 0x11743f048d58b1e 0x20c44f947e182e6)) (q (w 0x34c16088dd8b3e 0x2bb43c2895691d7 0x11dc4f386ee91db 0xb942118a3e8ddf) (w 0x1cc453f87928847 0x974172887a8f27 0x1c341e9884891df 0x144c28588e30f1a))) (q (q (w 0x1e362c784d70a6a 0x117c25b87eb0d05 0x135c576853f0f1a 0x14fe289858f0a16) (w 0x14fa341c07910cd 0xccc40d453f8a6a 0x145c0cc834a8f1b 0xb7c27747eb8476)) (q (w 0x11cc018841889df 0x20e25480829037 0x12a61fe80d50f6d 0x1ad21bfc37f0d95) (w 0xdfa29fc53f0f0a 0x15dc3d4437f88e6 0x4040b987f48d97 0x1b345384785891a)))) (q (q (q (w 0x17c62f887308f6f 0x16d2258c4b105e5 0x10ba2dac75114e2 0x13dc274411d823a) (w 0x36c36344f78a2e 0xfb61f688208feb 0x20861e985190ed1 0x21262c8844f10b1)) (q (w 0x216628e83d50ed1 0x21040bc857910f5 0x34c15848678566 0x442f242b182e2) (w 0x4b40aa80fd01f2 0x185c31484ff024e 0x223a478c1710cf2 0x772447c6a50e32))) (q (q (w 0x23a418b8235052a 0x54433c899911e2 0x77615d81710c52 0x11a4447862902a9) (w 0x6860d0873091e3 0x1cc213dc27b0e61 0xb14398427f84fe 0xb2e1658730858b)) (q (w 0x1cc2077c0ef0e61 0x99c079427984f2 0x396072873081e7 0x1cc2074c0e90e61) (w 0x3c439840eb81d6 0x69e0d3873081e3 0x1cc216cc26705b1 0x99c0d741a98352))))))) (q (q (q (q (q (q (w 0x78613381e0835f 0x1cc213bc2770e61 0x247439842d185a2 0x22b6456873091e7) (w 0x1cc20ffc1ff0e61 0x80c398485590aa 0x1bae37587308407 0x1cc23c4c7890e61)) (q (w 0xe8c398422b8456 0x1fe63fc87308747 0x1cc2060c0c10e61 0x43439846bb8d76) (w 0x23de4938730821b 0x1cc2480ca850e61 0x99c117490394d6 0x27e04f8730845f))) (q (q (w 0xf12129c2530e61 0x99c26e43c584ce 0x1f963f2873089bb 0x1cc2482c9a30e61) (w 0x99c2f047f38fe6 0x99e133880a8bc3 0x1cc231ec63d0e61 0xe94398421d843a)) (q (w 0x15662ac8730874b 0x1cc2405c8370e61 0xfc405b42898512 0x67e344819e87e3) (w 0xd4e26b853506a5 0x20ca1dac3b50929 0x1dc2b947318b1e 0x20ce23784188ae7)))) (q (q (q (w 0x1d2c498858510f1 0x2340148372906f 0x1d1c3c6836a8053 0x1d2401485730786) (w 0x229c39540298e8a 0x1c4c33c86d30052 0x112c44a85a30e32 0x1d142898217099a)) (q (w 0xa639a82bb0e92 0xaec20e8671114d 0x20cc1c143c38e6a 0x142c1b8874706b2) (w 0x62c10b872b0786 0x85c29287490052 0xa641b8a110e8a 0x1f9204ec09d1525))) (q (q (w 0x167c22585790f1e 0x19c440187670b46 0x1c4034800d114e 0x1d14289809d0e56) (w 0x106204ec7350576 0x27401483df112a 0x20dc3a48a110e5e 0x19c41ee4029877a)) (q (w 0x8f43ae87a6813b 0x19121dec2b502f6 0x66436a43c38552 0x117c41043dd857e) (w 0x107612e873087bf 0x1c6441c84af0e99 0x1cf412e878f0cb2 0xd7c54a836a895f))))) (q (q (q (q (w 0x12bc0748789001a 0x1cf44a383990e96 0x12be39e8949082a 0x1e822b9c5770445) (w 0xe0a2cfc8030ece 0x27d426e87870062 0x1e1c1c184990f92 0x1f2400587e5017a)) (q (w 0x28c44fa800c8017 0x45c40c400b8016 0x1f2456480e7001a 0xe0a005c4190016) (w 0x2c23a846f0be6 0xdac02288968063 0xd140674045882a 0x229424f80450836))) (q (q (w 0x11d4237838314ee 0x2292005c0310016 0x2b9a018c47108f2 0x1c2c18c895d0042) (w 0xbd2022c5130ece 0x43a540cf859a 0x45e16089248003 0xbd640187b90d25)) (q (w 0x105612e82b3132d 0xb944cb85791131 0x9262e2824888e3 0x17aa129c18d04a5) (w 0xe0a23cc2c108c6 0x1e9423a8a77128a 0x3403389e70686 0x18224cc7b514a2)))) (q (q (q (w 0x294400684990772 0xdbc4f383990f6a 0x1ed4528800d00ce 0x3403383730686) (w 0x1863da834314a2 0x321dcc6fb06e5 0x5aa2f9c7b514a2 0x115439a886705ba)) (q (w 0x14c02687410e96 0x110c222847300a2 0x17cc033838306de 0xe6450880c311e6) (w 0xee41f083f313ce 0x1841a18a510f6a 0x1204291834880a3 0x1f4c5b6873280c3))) (q (q (w 0x1cf40b982c10d82 0x654397874b0e82 0xfcc02b80511086 0x284401284dd085e) (w 0xf84030844308e6 0xdbc1b4839907e6 0x19e22580510686 0xd0c4a3840b00c1)) (q (w 0x173c45d4061948e 0x10743a643498686 0x1cbc3a587410e66 0x2c028858d0b0a) (w 0x2cc2030c00b00c2 0x19642b687190a22 0xd2439a87db0396 0xd8c1b389890782)))))) (q (q (q (q (q (w 0x19c2258343104e 0x654028872f00c2 0x1f4c23e43498e96 0xd6444a874102e6) (w 0x112c3a582c10692 0x1cf4028872f00ce 0x72c2b6434980c2 0x8bc4c383c1104e)) (q (w 0xd24205852305e2 0x14439780670686 0xd0c27a80610e7a 0x1841338a1080c3) (w 0x1861a1841700a2 0x210a033c48d1329 0x18603081cb8352 0x2b6456285010375))) (q (q (w 0x1e0c3b0848d0202 0x1e24074800c8377 0x8cc18e42678d76 0xd2616084d88467) (w 0x5b4035802b1421 0x225404a87a514ee 0x5bc395874113ce 0x2842015c0510e5e)) (q (w 0x234031800d11c2 0x22540f680950056 0x5bc39589e708ea 0x1cbc3a087a514ee) (w 0x1f1a015c16d00a2 0xaa031c7610f06 0xae028872f02e6 0x15bc2aa822d02d5)))) (q (q (q (w 0x222403384850e9a 0x137405f8a9307b2 0x185c364802501e6 0x183c23c874b045e) (w 0x34c02b802b025a 0x14439780610e92 0x5f42258a3480cf 0x1d24028872f1526)) (q (w 0x185c364806700c2 0x34c02b802b025a 0x2a4a033c0510e5e 0x19c39a82b30f4e) (w 0x34c09686150cee 0x14439780570056 0x99a033c0610e92 0x1d2a033c06700d2))) (q (q (w 0xd5c3a682f10e62 0x974257842f0b0a 0x241405e89410e7a 0x1443978343152a) (w 0x1cf4508802513ce 0x9454a406780ce 0x18541f440259422 0x15c16080d311b6)) (q (w 0x105c22580510e5e 0x944828a5d0e96 0x2a4c03387410686 0x19dc364857c804b) (w 0x1e9453b837280cf 0x1ae01283430e82 0xdba05ec5850e79 0xd0c1d040bf86ae))))) (q (q (q (q (w 0x1d32079c9e700c2 0x23d439a82a30f2e 0x15fc2bb879104de 0xf2c2d6834d084a) (w 0x1b2426084c50896 0x185c40187610f06 0x94015860f0c1a 0x1d1c030874900d6)) (q (w 0x1cbc07981cb045e 0xbec463416f80a2 0xa8c159873504aa 0x1cd418f82fc84cf) (w 0x292c3a687b3160a 0xa4414a88f50486 0x187c1e5813f0532 0x55429484c50872))) (q (q (w 0x189c3628671029a 0x193c32b88030f06 0x16c395826704ea 0x3dc39980150022) (w 0x5bc09385a5025a 0xc2cc80250686 0x8bc3a3841f01ae 0x72c035872f01e6)) (q (w 0x14403087490056 0x196c20782748007 0x183c30681951006 0x4041d9876309ea) (w 0xc342c3873304ba 0x185c033414d8e9a 0x1cd44e183b30c2a 0x5343a480d700cf)))) (q (q (q (w 0x35c01580610686 0x122c028872f0396 0xc246874d090e 0x137436c400380d6) (w 0x28444f382f106ae 0xd0c00780030e7a 0x3cc0e5802500a2 0x279c05f82f08007)) (q (w 0x3e07980250686 0x12343a6856f00cd 0x34c1a683c10856 0x112c1788885148a) (w 0x1cf411787470d72 0x72c03580f3001e 0x1d24028872f0056 0xf2c113406780c2))) (q (q (w 0xac22580d300ce 0x14439781cb00d6 0x14a456d812680cf 0x161c3a6848d017f) (w 0xac06985a50e66 0x14439780030396 0x1d24035800f0e7a 0x35e35e860d00c2)) (q (w 0x158c2308395029d 0x1d3c31486f70d1a 0xa6436486c312c2 0x14a414b89370aee) (w 0x123429a88f911ea 0x19ac30d85870e9a 0x179400385df0e66 0x3fc07d810115b6)))))))) (q (q (q (q (q (q (q (w 0x14d4031414d861a 0x1164399416f891a 0x1d343cb85870546 0x34c0a6806702de) (w 0x1d2403580030056 0x72c117874700c2 0x1cf4028872f01e6 0x35c3c18761001e)) (q (w 0x9d4167819e80cf 0x185c11d88030d92 0xacc55288cb0c1e 0x1d841d4814d81a6) (w 0x8bc3a386b901ae 0x1cf4033873501e6 0x72c0358003001e 0x1d24028872f0056))) (q (q (w 0x4a40cfc4db00c2 0x144397800f0e7a 0x23e409786768477 0x1234097c53503ae) (w 0x2b6c2f2823b0e9a 0x1cd40cf80ff01f6 0xac06b878300ce 0x1843a4806b0006)) (q (w 0x3c39e822f0e8e 0x14439780f30396 0x144094872e80cf 0x53206bc00f0e7a) (w 0xac26d80d70d72 0x1d1c00180610e92 0x3c39e80f3045e 0x1cbc0e5873500d6)))) (q (q (q (w 0x4a41d440d780a2 0x1cd4097874d01ae 0x1e0c03087490056 0xc20285e50bce) (w 0x8bc3a387610bd2 0x19c24280f30396 0x1cbc035800f0e7a 0x182c1fd40d780a2)) (q (w 0x834499836d0776 0x40421282ed069a 0x18c2bb859705ba 0x12cc29a88f5156e) (w 0x1d2439e84b50e9a 0xc343c18761090a 0x185c2d289c280c7 0x35c03185290d92))) (q (q (w 0x10142f385df0cce 0xac1a187610bd2 0x1d240358003004a 0x72c117874700c2) (w 0x1cf4028872f01e6 0x960338485001e 0xc0e580d3017d 0x1d2401286bd0c1a)) (q (w 0x1cbc007873d00c2 0x1ac033848500a2 0x1c6447240038056 0x3e2c786590ac2) (w 0x282a012c0db0509 0x774447402b8b92 0x18e15988ee80a3 0x152033c2e51495))))) (q (q (q (q (w 0x288403340558132 0x104c1c386c680d7 0x15d44e485aa8133 0x3540b8849a817f) (w 0x35e000846907fa 0x284a094c7b90ad1 0x10442bf8577036a 0x1eba097c8db102a)) (q (w 0x29dc281414d86ba 0x5c643c85cd035a 0x138a0cfc5cd073e 0x63426a41b58f4a) (w 0x11dc2e6837f14ee 0x11dc0cf81b50b82 0x8242d5417182e2 0x2d405683ef040a))) (q (q (w 0x6d647d894c833f 0x72e07c80fd0bb1 0x131a0ebc25d0bc1 0xf220bbc3d902ee) (w 0xce4467409b8136 0x269a0eec6f1066a 0x1c6c2d942058d96 0x8be36687f08413)) (q (w 0x4ba11dc0db11b1 0x60c179412f81c2 0x99e166827c8487 0x1cf213ec0e504fd) (w 0x244006427f8d06 0xb141658634850b 0x1d12148c1850c7a 0xc9447342978006)))) (q (q (q (w 0x28a2148c63d0522 0x156412b881704ee 0x9de03c82910e92 0x202c196802f04fd) (w 0xbe14887ed04ee 0x34077880b012d 0x1d1c14880e501d6 0xff447e402f805e)) (q (w 0x163c08b40978582 0xb0423185a2822f 0x251c40d88a484ef 0x5cc42d427f86be) (w 0xff43fe429188c6 0xb2e0b68a54858b 0x297c07580e50019 0x287439442cb8596))) (q (q (w 0xbce165811102ea 0xa1c39d82c50e95 0x30c077858d0e6e 0xb2c2c3874305e6) (w 0x68413d428782f2 0xa1e1438162858b 0x2124c3010491 0x20ac00042cb91fe)) (q (w 0xbf62ae800085e7 0x1df2180c5410d6d 0xad42cf431f85ca 0xce648d87ec865b) (w 0x1daa020c0410001 0x163c3ef4343889e 0xc9619283a486bf 0x4ba1a9c50b06a5)))))) (q (q (q (q (q (w 0x3543f0412f8582 0xd9e0d484f486c7 0xcba1b4c2bb12e1 0x257c336432f84ae) (w 0x21c126895086db 0xdbe12c83f0849b 0x1cbc0b180d3088d 0xaec028437f856a)) (q (w 0x32438385e480a3 0xde44b4867c8193 0xdc003861b027e 0xf3c04240078176) (w 0x1c4c781d9097e 0x280443883910e22 0x1d7c2fd8657102a 0xdc08485d90bbe))) (q (q (w 0x21d417a860f025a 0x1d7a003c0bb01b6 0x1c08481550f3a 0xbd4307812d006e) (w 0x1f12003c0bb01b6 0x5c008826b0afe 0x1eb44234011802a 0x1c0a886250f86)) (q (w 0xbd4307812d0022 0x123c2dc400781b6 0x21a40a382190ad2 0x196c3c187c30f5a) (w 0xbac06d86210c4a 0x95c0d881cc8023 0xbac32f801590d2 0xacc39a85e5067a)))) (q (q (q (w 0x150c2dc4037832a 0x28041c887f5131e 0x1a9433180148177 0x65401b87210176) (w 0x177c06d812d00ae 0x1cd42f2833d05d6 0x205405d40158566 0xde32786570f06)) (q (w 0x24dc38e839103f5 0x9c42f380150e92 0x179419e82eb006e 0x97440f80db0bbe) (w 0xaac15e863f05d6 0x21a410c85b8802b 0x1a9434d86630f06 0xde41bb843d0fea))) (q (q (w 0x4400a814f027e 0x18fc175861901b6 0x12fa008c2ab057a 0x17f44c780850142) (w 0x541c684c6802b 0x1ee431486bf029e 0x15dc14c840d0d4a 0xaf406d812d0022)) (q (w 0x263c2dc40118c32 0x1dbc19a85770432 0x9c4500887110d2 0x200c3dc865b0f06) (w 0xbac008860f0c1a 0x9440e5863f0c56 0x36c07c80fd04ba 0x26e2008c2bd0556))))) (q (q (q (q (w 0x5612e8409100e 0x1e0b98011000d 0x15dc3c186c912e5 0x183430b82bd14e2) (w 0x8ec3b288c1066a 0x54003880f0d32 0x460b980d504ba 0xc8201bc113085d)) (q (w 0x13fa050c7250dc6 0x1e41b840bb9076 0x71408d828e81ab 0x4e408a800c8213) (w 0x71c2844115959e 0x25dc431414786c2 0x22da0a7c7831002 0x2b5c08a41cb8576))) (q (q (w 0x76607b8a3a822b 0x7ee07581a704f1 0x6c60d881950399 0x8040d742198462) (w 0x13402981cd0162 0x241fb899d04b2 0x75448381d08013 0x2c612781d4809b)) (q (w 0xbba0d7c535001d 0x80628987b115d6 0x109a11dc2ad0591 0x17a2135c429075e) (w 0x7144164271891a 0x127c374429980d2 0xbbe0d48a228593 0x139a0c9c1930511)))) (q (q (q (w 0x11bc53b4289893a 0x149417ac4d3099e 0xa2426943218ee2 0xb44162433d90de) (w 0x7f60fe837a858b 0x113c22f859b0dcd 0x2c60d080b085a3 0x1ee43b388a31191)) (q (w 0x14c026437788b6 0x1dc0ea405383a2 0x5cc167437984aa 0x281c2b589b6871b) (w 0x275445081df0a96 0x22fa0efc2cd0b8a 0x92c0e943958356 0x99420086fe8733))) (q (q (w 0x12c44db8a08873f 0xb4637b82d08743 0xcfa1d2c0ed0019 0x6fc49943a980f2) (w 0x2be24780ae875f 0x921dcc02110bd 0x9617283170fba 0x208c13a8b150771)) (q (w 0x9447743b99006 0x252413f8980804b 0x1ce41ddc94713ea 0x1d1c28582968783) (w 0x112c22e83c08793 0xfbe231874a87d3 0x37c0a743f187d2 0xc5a06fc2e50cb6))))))) (q (q (q (q (q (q (w 0x1b7418b42f985f2 0x1006005873887f7 0xfb40d682c90705 0x11a420041ad8b92) (w 0x163403187328593 0x1cbc069816307db 0x3dc08c81bc8803 0x6f625081ac8233)) (q (w 0x30c07089310e71 0x13341fa872a8817 0x12841f6816d02ea 0xfc43a0844b0816) (w 0xfc4250874087db 0x13341fc872a8817 0x1ccc358816d02ea 0x1d04225840b0b1a))) (q (q (w 0x102e1f6874b07e2 0x133c399816d0d61 0x102c2e984a10b1a 0x112c2d783ed0e96) (w 0xfb61f88741061a 0xfb41f8c5850e99 0x82629a820887db 0x10e1a380430141)) (q (w 0x146c47287e70e1d 0xab41688612868f 0x10a168c447024e 0x1b142cb85170422) (w 0x151c1128a410d7a 0x142c29a84c50f56 0xfbc1f487408087 0xb243a542118e82)))) (q (q (q (w 0x8441f6873502e2 0x89623487388423 0x132c30b8007024d 0xffc46042c98d92) (w 0x5cc00a8011000e 0x5cc164400781a6 0x279c3a2401181a6 0x1c6413b8513002b)) (q (w 0xb262f686590e72 0xfa60f282c70019 0x7240e681a50356 0x95405a80930122) (w 0x1cac54983cb0312 0x1c0be84c70e8a 0x5cc108841f0022 0xf0405ac3f10502))) (q (q (w 0x1d0439789410e92 0xb244f941a58b12 0x520d5c2c101a6 0x2db4108841f0a7e) (w 0x6ac39987470e72 0x10f430040158e92 0x7bc00c8151010a 0x17431483d307b2)) (q (w 0x223c46188f1139a 0x6943a582c1002a 0x5cc3a482110b12 0x5639780d30e82) (w 0x14e43d181eb045d 0x195440e87830dee 0x6626b85350c9e 0x1dfa042c53901b1))))) (q (q (q (q (w 0x207433186f30f6e 0xaf415580850dca 0x974069801904de 0x130a00cc4d70a6a) (w 0x642448595101a 0xd1407b836b0796 0x26043a2842f00e2 0x1d342568003114a)) (q (w 0x5cc108841f0b0a 0xe9c3a483c90e8e 0x11cc178847b1282 0x1ce405a89408033) (w 0x1d243a0872f0032 0x270a00cc589002a 0x9dc38c865913e6 0x1d1429f85130e9a))) (q (q (w 0x84420f87470006 0xa5a05ac2c101a6 0x196438c82770a26 0x36616080d313e6) (w 0x11fc3a580b50436 0x1d0439780150032 0x38c28640158e92 0x184c401865b103a)) (q (w 0x6612e860f0c1a 0x9fc4c3899f1301 0x251c1dd894908e6 0x1d141e58ac0816b) (w 0x440b98007098e 0x2d439c841f0422 0xfc4186863b04ae 0x1d2c39883f0800f)))) (q (q (q (w 0xca2003c25d000e 0x2502008c28f075e 0x543978741000e 0x1614031874c800f) (w 0x1cbc0bf872f01a6 0x25043a080070e6a 0x2c19d8738800f 0x1cd400ac1710e96)) (q (w 0xfc42008007016b 0xc6018839c800f 0xa5400d83910451 0x189c18b815102aa) (w 0x236c11e82350ce2 0x2664348812f0c62 0x6e3a582b30e92 0x38e00386830e69))) (q (q (w 0xacc06f866f00cd 0x1d1c3a483c907e2 0x1ce401283f081bf 0xacc0bc841f01be) (w 0x963a080e31282 0x1e41cb8949006d 0x96012835d000e 0x128426f818f0e55)) (q (w 0x23bc3a5878702ea 0x1d2400380b90232 0xacc005873901c2 0xde01283f1016a) (w 0x1c01b814d0e8d 0x18a012c941004a 0x374083403782f2 0x196c01b825d0196)))))) (q (q (q (q (q (w 0x19c417866f036e 0x107c2c2874d05ca 0x97415980070246 0x137c0de403782f2) (w 0x1d1c01b8940816b 0xde2c4874101c6 0x2d40124015802a 0x1ce400381190f0e)) (q (w 0x4ba05ac0370016 0x84403c8a4f0666 0x2c39c8007004a 0x1cd405a874b006e) (w 0x1e2c2874d002a 0x561f0835701a9 0x2142012c2b300cd 0xe0201bc1171062))) (q (q (w 0xe7c34d406780ee 0x75203bc0c90bbe 0x1692023c1cf008e 0x2b6a00cc0d30032) (w 0x1834367812706aa 0xdec00c873309e6 0x34c23084510d12 0x1c39e848d02e6)) (q (w 0x1d2c0b8874109ae 0x15dc357874e8033 0x12341a781b50142 0x5c43a08019016b) (w 0x1c39e874d0e96 0x1d2c43c80030e8a 0x21e43a383c9000e 0x1cf4397874b078a)))) (q (q (q (w 0x141200cc735000e 0x1c3440e85ff0372 0x2e6346863704da 0x196411d83470fe1) (w 0x892064c26d0e32 0x1e2a06fc59901e6 0xb0406486db041e 0x144c29a858f01a6)) (q (w 0xe243ad40c98a16 0x135c06480e3871e 0x1d3429a85130a16 0xd3c24981b48193) (w 0x9a434741078b1e 0x1514476871f0eb2 0x41c0648491086a 0x37c3a2851309ae))) (q (q (w 0x1d342c780070e7a 0x163c475821a8193 0x1f3208bc7450a26 0x45a08ccacb1096) (w 0x3243a3874d01be 0x6639787490032 0x38a064c63908d9 0x123406440df8726)) (q (w 0x87a071c0010866 0x3240bc82b301a6 0xc52064c0df0d12 0xb9c11a87bf0296) (w 0x1b7c12f89291566 0x1c841a886790d1e 0x15140da87270e3e 0x108c0648595086a))))) (q (q (q (q (w 0x37c3f5800101c6 0x2d1a064c53509ae 0x124c0da80a10aee 0x1d1406480a1869e) (w 0x21e43a383c90006 0x1c39e874b078a 0x2e2064c74d0e5e 0x14d426b854501be)) (q (w 0x1c39e87470792 0x1c343c185130b1e 0x1ccc2c5874d12ae 0x198c3c18a3f06be) (w 0x255c38c870d0cf2 0xad42cc80f30e8a 0x2e6003873d0e9a 0x2bcc1dc81970d59))) (q (q (w 0x9d40fe82611382 0xad40d782a504de 0xdec34483fd01b6 0xe6c242850681bf) (w 0xef4196872b0d52 0x1c39e83fd01b6 0x1cbc39c8ae50e82 0x14843ea870281c7)) (q (w 0x2bcc50f825f03fa 0x38c289851b0d16 0x114c58c868901be 0x1ce406d83fd08ca) (w 0x174c2c7844b0172 0x1d3415a830d0b32 0x32439780070e7a 0x2c4a05cc7490032)))) (q (q (q (w 0x1d4c41182750042 0x1d14079873901b6 0x1c843b386ab1222 0x124c007843f0e3e) (w 0x163c05c83750a76 0x640648599056a 0x1cf43a687490e5e 0x169c137400f800e)) (q (w 0x13cc3cf864f04e2 0x116439982ed042a 0x23d440085790b2e 0x1cd40b88741091a) (w 0x66003873d0e96 0x169c2ef819b04e9 0x19643558271080a 0x2e624687270e42))) (q (q (w 0x1cd40b887410032 0x66003873d0e96 0x29c40b786cf03e5 0x22f2064c4d70202) (w 0x32439984f30d7a 0x1d0405a848d1002 0x3263a5873502e2 0x32439286c51179)) (q (w 0x1cd40b88741091a 0xdec33480190e96 0x1d1405a868d0c92 0x5c43a088790006) (w 0x1c39e874b0e6a 0xf4c36886cc8033 0x16540b987a88193 0x1d0424687490a6a))))))))) (q (q (q (q (q (q (q (q (w 0x1d14064801902e2 0x5c43a0848d0006 0xf24007872f0e6a 0xf143a3853510f2) (w 0x1d24003873d0e96 0x169c43d40198e9a 0x1f6433785790bfe 0x14d40bd823d0f4e)) (q (w 0x1d0423b88aa81bf 0xc4a071c485091a 0xf6c2f48aa70b4e 0x2e432c86ab0dee) (w 0x24bc39387210e46 0x37c39580e31002 0x1a241bd869715e6 0x1d143f5868d0c8e))) (q (q (w 0x1d3429a88790006 0x28415980070e7a 0x1d3443c80030e8a 0xb4a050c0070e7a) (w 0x58c05cc23d07ae 0x1d1428a80e30e56 0x5ec05c40df8006 0x52e0f68a0c8173)) (q (w 0x11dc05c872b07ea 0x1cbc06f80c90e82 0xc3a28515070a 0x1cbc1e480a10566) (w 0x1d1c3a6853510f2 0x3c003873d078a 0x28600c87490e96 0xacc55982e71699)))) (q (q (q (w 0x24a4347835104be 0x1d1426b87eb036a 0x1c8433c86df0006 0x151421187270e3e) (w 0x2842ca84910806 0x1d1c1e485350032 0x1cbc3a583c510f2 0x1c39e874d0e92)) (q (w 0x28643e87388033 0x2ab4538853d0231 0x2e615f82ad0926 0x3cc064c1170e5d) (w 0x16d206fc74d0b32 0x86c15f80b907d6 0x20543c187170b42 0x36c1fe840d0d36))) (q (q (w 0x1cf439780df0e72 0x163c3a4800f000e 0x2e63a3874d0032 0x3cc3a480c90e99) (w 0x3263a380190b32 0x1ce406d83fd1135 0x1cf405c85190192 0x1d24007872f000e)) (q (w 0x2e63a680190b1e 0x19942ee81970fb5 0x40407f82ed16d2 0x10143a88891052a) (w 0x1d843c184410762 0x163c38c870d0cb2 0x1c39e84030922 0x1d444488b688193))))) (q (q (q (q (w 0x168206fc4910f06 0x1d342c7872f0192 0x1d1406488e2822f 0x3262c7859901e6) (w 0x103408080df0d35 0x32439c80db0f32 0x100c08b82ad057e 0x1cf439780b90922)) (q (w 0x1d3400c800f000e 0x8432040b98e92 0x20a44f588350193 0x1d1428984d71022) (w 0x166420380f30792 0x124c05084f90b1e 0x1e0c3e186d315da 0x1c39e870d0e26))) (q (q (w 0x28416085a08143 0x6405c858f0e5e 0x37e3a4874d001e 0x1d1407989e10e71) (w 0x1c7c3dc87670d6a 0x2e406f84030a8a 0x3c003873d0e5e 0x1d243a680190b32)) (q (w 0x1d1c2a280a08173 0x1e0c51f87330b16 0x21cc38c870d0cc6 0x3c00c80b9056a) (w 0x1cbc003873d0e9a 0x974491400f8e92 0x85410040198202 0x19643b38ad914f2)))) (q (q (q (w 0x28637e86f50de6 0x9ca05cc583001d 0x45e39c80df87fa 0x6205cc0b90e8d) (w 0x236430682bd0cb6 0x1d0406981730766 0x1cd42d7874b02e2 0x1c39e810104ba)) (q (w 0xdec2d382d08033 0x40424584b9096e 0x466024845f089e 0x157c46e82ad09a1) (w 0x49c21384bb0aee 0x28433086150d5e 0x117c22785130202 0x1d6a050c3dd0232))) (q (q (w 0x15c449b837b0a6e 0x12405080c70b4e 0x135c289844f08be 0x171c3cd83208143) (w 0xf243a280a10e82 0x1cd42d7874901e6 0x2e400c859909f2 0x1cbc00780070e7a)) (q (w 0x1cf400c825d022e 0x286397800f000e 0xd2205cc0d90031 0xc84014816d0186) (w 0x1d2405c87410b8e 0x1c39e80190e6a 0x198205cc72f001e 0x36c1fe840d102a)))))) (q (q (q (q (q (w 0x6405080b90e72 0x1cf400785af0e5e 0x28600789c3000e 0x28439981010979) (w 0x161c003873d0e5e 0xacc25140b9801e 0x16fc37740c782fe 0x1d2c080837e81b3)) (q (w 0x284399872f01b2 0x1d0400780070e7a 0x3e00785870172 0x62c26684eb1129) (w 0x3662b3831c8173 0x28205cc4a70171 0x3c39c80010d3e 0xcba007c0070e7a))) (q (q (w 0x2863a0879b0b9e 0x4612b863b0021 0x1d34401894b0375 0xecc00c860f0c1a) (w 0x1ccc12e80d30a56 0x1843a280070e7a 0x204c39c800f0e5e 0x1c39e872f0e66)) (q (w 0x173c1f9833c8033 0x1ce412e80de81b7 0x1c39e800f01b6 0x1e6c39981710e96) (w 0x6639a80190e82 0x46c0df80711059 0x1cd417d80111266 0x118c3e98b6c8023)))) (q (q (q (w 0xca415180110e96 0x95c17d80070e7a 0x123435040118e6a 0x17142e5874d0e96) (w 0x1cd400781730022 0x1c39e872f0032 0x3c00c82fb0142 0xac42f740118e6a)) (q (w 0x1244249887306be 0x18343c18767056a 0x34c11d86150cee 0x55200cc60f1006) (w 0x1a3423588db0c4e 0x28615a84910926 0xae43c84770055 0x177c1bd80810141))) (q (q (w 0x124c248805b15b6 0x3fc0698019025a 0x25444a40a181f6 0x1cac0c5814b011a) (w 0x293c19f83450142 0xfcc19d8aa50e72 0x1d2c00c812d00ae 0x121424687410056)) (q (w 0x440b180d3001e 0x66003873d0e5e 0x1c39e84d91385 0x1cbc06980110566) (w 0x58c00c874d011b 0x117c42c40198022 0xa744a182328143 0x1b1433884c5155e))))) (q (q (q (q (w 0x7d432786571006 0xacc01e82e705c2 0x21e4030874516da 0x34c0b1800f0aae) (w 0xacc22c873301fe 0x1cf40088019018e 0x264a063c72f000e 0x31c3a584630ca2)) (q (w 0x34c00882b30032 0x251c0f640c78e5e 0x1c015c8790056 0x36e0638741001e) (w 0x26ec29982310d45 0x19c438c843f11d2 0x193c40186590f06 0x1ce4030874503ea))) (q (q (w 0x163c01e82e70676 0x31c3a083f30e9a 0x3fc06d874b001e 0x640b180d308ce) (w 0x1c39e80110566 0x440b1808d0e5e 0x461ad8054801f 0x1e5409d80ed0215)) (q (w 0x1cd403c8019830a 0x1d2c43c803d801e 0x9c16c4055800e 0x1fec195822d0496) (w 0x9e18181850b76 0x1caa046c019001d 0x1afc0ca817706f2 0x116c070837700ba)))) (q (q (q (w 0x3c03c808d0e72 0x1cd402a8749011b 0x6600c8738818f 0x6422d88570ea5) (w 0x276c3a6848d0b1e 0x1cf4063825700f2 0x15439a800f000e 0x1cf40008018818f)) (q (w 0x34e0078079000e 0x30c02e408d811a 0x61400c84630262 0x95c0ea8195001e) (w 0x1e4069808d0e92 0x31c07b8735001e 0x39c07682848033 0x23650e816900bb))) (q (q (w 0x6600c82c100a9 0x1e0c2f2886d0b6d 0x664065803f0b2e 0x10541fd866f0336) (w 0x9432980630646 0xb9412e81790566 0x1d2c43c80030e8a 0x1cf43a6848d0032)) (q (w 0x6417289cb000e 0x1c39e874d091a 0xfe07383a4804b 0x56c0ab89470875) (w 0x71400882f1051e 0x39c44e800d0e96 0x1ce40378115026e 0x123400c81810082))))))) (q (q (q (q (q (q (w 0x1e4003873d0e9a 0x94399800f0222 0x4446f872a8023 0x1e401287330222) (w 0x149c1c14011801e 0x81c1228a1703ca 0x16f44b1844912fe 0x10545a5862c804b)) (q (w 0x1a24338855b1006 0x9740bc8551158e 0xdba020c48b090e 0x14443b440558112) (w 0x21c0d183cb0416 0x5140f24063849a 0x5a40b283830126 0x54a037c1830486))) (q (q (w 0xf2c03d84c70c46 0x4f40ae8023015a 0x8c0b38b548047 0x154031830700de) (w 0x1d2c23180730306 0x15cc3de402384b2 0xc7202ac17908c6 0x18e15a8a650f96)) (q (w 0x66c36282cf0081 0x97418e87050cee 0x37405d406f8566 0xacc12e80410d12) (w 0x2172020c48b090e 0x1b2432c801d0362 0x1bc1188041059e 0x1e439980070e7a)))) (q (q (q (w 0x10600c82b3001e 0x106434480c30175 0x13142258451079a 0xacc12e84c1059e) (w 0xc7410c885c80df 0x1b2433c8659003a 0x3c03c80070e7a 0x10403780190566)) (q (w 0x6400187450e66 0x21fc0b0401d8e92 0x94178854907c2 0x164c42040258b7a) (w 0x10634487f10c5a 0x1024316855b0829 0x18c338880303e2 0x97442c8ac70d12))) (q (q (w 0x122c24384630566 0x42c01f813480c7 0x1cac01181830012 0x1c399873d00c6) (w 0x6415980030e8a 0x17e4012874b00f2 0x4400e800f0752 0x54c065813e8013)) (q (w 0x1c6432c862904de 0x1474040861d04ee 0xacc12e80410c5a 0x272011c2e308c6) (w 0x8c031c1f10472 0x42a011c46304ba 0x2340ac8075005a 0x1cac0c1825907ee))))) (q (q (q (q (w 0x190c4d88746805b 0x164c2f2865b0b06 0x41433781990336 0x292c3e088410206) (w 0x974003873d082a 0xacc00187450e66 0x17e4012874b0032 0x4400e800f0752)) (q (w 0xd342ad805e80df 0x168406a819b0e1a 0x16442018987108a 0x974003873d0862) (w 0xc3a2800f0e66 0x17e23180190566 0x1d1c20480cb0bb5 0x160c33186590bd6))) (q (q (w 0xf3c26186c90d7e 0x4431f805f0046 0x1d1412e80070e7a 0x118c00e82b30006) (w 0x1ccc16f82e30e96 0x1ccc12e80630032 0xb43a584630032 0x784004806f05ba)) (q (w 0x1e41d485f9004a 0x3c0088019061a 0xd141b94009803a 0x640bc8008803b) (w 0x2443c81d68013 0x42004c0070e66 0x1cf2004c0090b0e 0x1d2c0708007012e)))) (q (q (q (w 0x243a0873502e2 0x160c25380268023 0x1ce4008874d0b8e 0x1cd40b8800f007a) (w 0x74a008c0090e82 0x4200cc3711536 0x243a0800f0322 0x1dc41c140118e6a)) (q (w 0x8e0c3849d0d02 0x8f43958091033d 0x30c01f85650462 0x174c23b84191592) (w 0x61c15987490046 0x243a0800f061a 0xdc00040238e9a 0x1d3403c80230e72))) (q (q (w 0x44003800f0e7a 0xcb433840078e66 0x1cac52188a70186 0x61c564818f0216) (w 0x1d0424c87450a26 0x8e3a4800f0012 0xfc521801d0215 0x8c44a84c9053e)) (q (w 0x1d2c03c84a70642 0x1d0400881870076 0x760078009000e 0xccc0ba80670e55) (w 0x384234812f0036 0xec3a5801d0e72 0x1d040078187000e 0x4d2003c0110012)))))) (q (q (q (q (q (w 0x9640398a8300ba 0x12744b7401b830e 0x61c2e188250fa2 0x25444a84cc803b) (w 0x1cc541801b02be 0x5d439583f904b2 0x1d2c00e874d0d62 0x443998187078e)) (q (w 0x3c0048741000e 0x1ce4234812e8037 0xefc2e4874b0036 0xccc06a8011030e) (w 0x1c03c83f306e6 0x29640048741001e 0x1e0048741001e 0x263a581710e69))) (q (q (w 0x2cf2007c4871091 0x6b2008c3830106 0x1dc4144401b88ee 0x117c2d4401d85ea) (w 0x960c6801c8047 0x18444f85311129 0x28b408e800c804f 0xbc41a288a5095a)) (q (w 0xb620c841b08e6 0xa3c0e881f703a5 0xb64a3802c806f 0x1a1a01dc3370621) (w 0xecc113861508c2 0x94a01ec17f0202 0x22d441e403f800e 0x1c2e3819280bb)))) (q (q (q (w 0x18600382ee80bf 0x1e424b801103a9 0x4600381a9002a 0x56006806d0099) (w 0x12d4001847f0021 0x4639e80610e5e 0x9ea031c0ab0ffd 0x1940e881c110aa)) (q (w 0x70c42a4067800e 0x5403681fb03a2 0x1c13e8067001a 0xdc41cb806280cf) (w 0x7540e88053009e 0x162403c821d002a 0x12d400381a904fa 0x46397873d0022))) (q (q (w 0x13e397802f0e69 0x18e000845b06d1 0x5ac13d81451389 0x43c1838b3d0096) (w 0x2c40ea81d10bf2 0x160c03c8497002a 0x1cbc00381a904fa 0x1ce439980630e9a)) (q (w 0xe2a025c0110006 0x71c006406d8e2e 0x214c278406f872a 0xe82039c0070352) (w 0xc1c12d818305ae 0x54029810f00e6 0x7540e8822100de 0x1c0d4827d00f2))))) (q (q (q (q (w 0x1ce439980630e9a 0xc20f88790bae 0x1cbc02584b5061a 0x46003804f0022) (w 0x12e3b3889309e1 0x253c1b683d507c9 0x1c7c4328709160e 0x12c338865d0d7e)) (q (w 0xae42ce881f091e 0x5fc46982e50552 0x13e003858f0352 0x6a40278a230e95) (w 0x1c3a480030e72 0x13e001873908ba 0xc39c80d70179 0x33a027c04f0e9a))) (q (q (w 0x6a44464063800e 0x18c3a580030e72 0x18c3a5858f000e 0x13c39a845d0e92) (w 0x44091811f0e66 0x922031c0030e72 0x160c12b804703be 0x13c39a80070352)) (q (w 0x18c3a680110e66 0x1a742a840478e92 0x132c00b89531402 0x4b407c80fd0bea) (w 0x5e22e817f154a 0x19dc36489530aa1 0x5fc00b86150c2e 0x5c1e680ae802f)))) (q (q (q (w 0x207c08f845d0292 0x48c39a817f05ca 0xd9a027c0030e72 0x1afc3dc8a010666) (w 0xde422e872b02fa 0x1c0d480030e72 0x1ce400080bc80c7 0x47c22e80510006)) (q (w 0x18c39a804f0e9a 0xc39c80110246 0x1ce2008c0470e66 0x1c13d40478006) (w 0x1460038278809f 0x3a2031c00701c9 0x1c075406f800e 0x1d600380f080e7))) (q (q (w 0xb3203dc0070339 0x1c3f64083800e 0x22600388a0810f 0x7fa046c0071159) (w 0x1c42a4091800e 0x25600383388127 0x1baa04bc0070405 0x1c1d1409d800e)) (q (w 0x2b600385f08157 0x302057c0070ff1 0x1c3c440bb800e 0x31e003810c8183) (w 0x2402065c00711ed 0x1c04f40cf800e 0x34e00387f2813f 0xc92002c0070009)))))))) (q (q (q (q (q (q (w 0x1c11540d5800e 0x37600380ee81b7 0xd9a022c0070089 0x1c0d440df800e) (w 0xbe003802e81c3 0x69a072c00704cd 0x1c14340e7800e 0x3ae00381a081d3)) (q (w 0x240a076c00704f9 0x1c0ef40ef800e 0x3ce00382c481e3 0x1e4a058c0070161) (w 0x1c56f40f9800e 0x3b43f48014800f 0x1cfc39680fb81c2 0x13e4008873d00c2))) (q (q (w 0x3fe02380010e96 0x1d02030c0610e95 0x5403280530fde 0x38427c801101da) (w 0x14bc02740158e5e 0x3fc029c59901c2 0x18c09a4015802a 0x2314055810b001a)) (q (w 0x3fe00887408157 0xb6a081c5890e8d 0x1d341fe80df0666 0x184081873d0b06) (w 0x1cd400a8747008e 0x563a4872f005e 0x1ce406fc1630395 0x540918003020b)))) (q (q (q (w 0x1cf2030c3f100c2 0x184001873901ae 0xfc39a4015802a 0x1d2407f8015007f) (w 0x3ec39740158e66 0x53a030c58901fe 0x3ee172865b03b2 0xb540c583e309bd)) (q (w 0x2194549872b0462 0x5c439a81630eee 0xedc053410d8246 0xf5c05440a787a2) (w 0x20605384950102 0x8f4040805b1611 0x1e1c26f82d50e56 0x165451d80f701fa))) (q (q (w 0x1dcc40085790aee 0x1e0c3dc8607127e 0x19bc33886750cb6 0xb94086811f02c6) (w 0x107c3a581710e6a 0xd9427a405b8246 0x1340388121085e 0x16c57684851462)) (q (w 0x1d1c26d801101c2 0x5403080030e72 0x12c38f407181fe 0x16c2c7846900e2) (w 0xc26d87390e8e 0x3fc07080150022 0x3e2025c58900c2 0x1d2a02dc72f00f2))))) (q (q (q (q (w 0x11a4254406190f2 0x1c607083790e56 0x155c001805300c1 0x1cf41f8804b002a) (w 0x1c406b8734802b 0x43a0805b0202 0xc39c8011002a 0x462c680038e66)) (q (w 0x38406580ed0019 0x12e2c38002802b 0x71408481f90399 0x384065801500ca) (w 0x11a00ac00301de 0x1cbc008873d05fa 0xe0018b6d002a 0x1cf43a682cb0e5d))) (q (q (w 0xa8c0258735005e 0x11c008800301de 0x1af404c84c68007 0x1ff2008c60d0d36) (w 0x1f3c0064015823e 0xd1401940478182 0x60c085808b01ce 0xea405581370162)) (q (w 0x11a019c0dd00f2 0xb44a3806f1292 0xb446a874a805b 0x1cf439c873305ca) (w 0x32025c7410e6a 0x32029c0d3015a 0x12a032c06f00ea 0x24c029404b8b1a)))) (q (q (q (w 0xa3c038c1bf038a 0x1cf203ac0f30612 0x1fdc4cd404b8096 0x1e409b806300e6) (w 0x18e08984070006 0x2a40528059011d 0x12c031872e80e7 0xc6c051812a80c7)) (q (w 0x1de4337860d098a 0x2060bf82e51162 0x1fc42f284cb1321 0x11740bf82a7066e) (w 0x5fc0ee806a8117 0x27da035c2e50eae 0x22c3f880fd066a 0xd8a045c2b7054e))) (q (q (w 0x19dc3dc86110d8a 0x8fa047c6710ce6 0x178c045864b002e 0xadc047831b129e) (w 0x1e0c49f806b054e 0x1d5c24780110cb6 0x5fc40f811f08ba 0x1d0417280630246)) (q (w 0xc02587330e8a 0x4639e858d0e6a 0x2bc2d585cb0a59 0xc1200bc0030106) (w 0x104a025c08304ae 0x18e3dc876709c2 0x1ae161807f11e1 0x12c17f80eb009d)))))) (q (q (q (q (q (w 0x70c1f4404b8106 0x74c07580e7038e 0x2b407a404f83aa 0x20c01782c701ca) (w 0x1fdc1cb894880ff 0x11e0608a95008e 0x11c03781430175 0x492023c0c10242)) (q (w 0x1dc128872b00b2 0x190c31f89b907ee 0xbac30b87b90ada 0x147c299857b05d2) (w 0x167436486bf0a22 0x2bbc5398a75134e 0x118c0b987450b1e 0x15ec18540598006))) (q (q (w 0x40a037c51d0dae 0x29c43f887cd0a82 0x144403d84e880ef 0x15b426b807d0da6) (w 0x14cc37688f10e26 0x1f340ed82af12ba 0x18bc0358a7100ee 0xf2c037898f0d2a)) (q (w 0x118c0b987450b1e 0x47c02c848f0912 0x1cbc3a482570e72 0x1da037c003005e) (w 0xa4419a82c3055e 0x1d142c7806f0e3a 0x47c02c848f0912 0x1cbc3a482570e72)))) (q (q (q (w 0xa32037c003005e 0x15fc3f88a710366 0x25744c782c304a2 0xddc4dc89ad12d2) (w 0x198c3dc87670eaa 0x122423187270e3e 0x222c500408b891e 0x23e23183350a3a)) (q (w 0x23c4146807d04a1 0x1f3413182af09f6 0xeac0358a7100ee 0x18c287865d0d7e) (w 0x22c231817300de 0x191c34b898f0d0a 0x12243a2858f011e 0x1ce408f8059091e))) (q (q (w 0xbc397874904ae 0x1d043a580470006 0x1c5c362817c808f 0x118c06d88e30e56) (w 0x16bc02385570ba2 0x163c017872f0e8a 0x250400187410e96 0x4a2023c0110e7a)) (q (w 0x1b2435f853b0c2e 0x1cbc0b984c1040a 0xc22e8745005e 0x13e027874680b3) (w 0x263c549867f06a6 0x207435f838d02fa 0x1cbc3a2869b0f72 0x18e001848f005e))))) (q (q (w 0x4941a98057009d 0x1b2435e8617103a 0xc017872f0e8a 0x2dc53082fe809f) (w 0x1cac5498189048e 0x13c263817d0796 0xcd407e898f0cfe 0x18c50089b912d2)) (q (w 0x1d14017872f02e6 0x164247824108ba 0xc041873d1282 0xb439c807f023e) (w 0x1cf43a0804b0e92 0x460088047005e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8322211925),(1,229),(2,198178725844615177),(3,160531650748437),(4,15100510272),(5,15101255893),(7,4612122917624860868640),(8,15033426006),(9,1261025489527685125),(10,5608382224285561405505),(11,1139531665695580332),(12,9372026984759949574280),(13,9335137992517187461333),(14,140752589594784),(15,3320792278522472734741),(17,1837537373954220110),(18,140752589594817),(19,9408974517204221149397),(20,9408920465211793801364),(21,139104395993302),(23,1581209),(24,76472970819354333479076048),(25,16174981273),(27,100616455241864),(28,309514329482496960372060397585),(29,122113314269304000203833376),(30,18777313057048995076572833578509082644),(31,16175079488),(32,2535541388027789142480701461217324),(33,2576145825246207174063864964104224),(34,1032479775865302696978695962668),(36,3837386685925652897799),(37,16980517057),(38,1035927980860309638),(40,12617810068),(41,14295728262),(42,4612122919274128392257),(45,1843224),(46,215422725435855409591183736854),(47,140202833617041),(48,14363033724),(50,14295408774),(51,139100436070553),(53,4612068849136873668625),(54,1059783070906890813140913209409),(56,139102516600999),(57,45199228305374108293393178723526778892),(58,139102516600982),(61,160531650748420),(64,314466089897892894653286629393),(65,16980123837),(66,487303127007546920679568114115996318883884),(67,10268876884),(68,12953559214),(70,1417364),(72,138551351566484),(74,1531307995945738322),(75,1153060608935755964),(77,8781650092566125265071),(78,140204713058477),(79,140754468700334),(80,37782658542151550118395921),(85,1310873),(88,16174653576),(89,11806479192864682352657),(90,314470925970277396723616374863),(92,77077322994646859025358984),(93,117108324352147),(94,2089046),(95,881489780646695517812570234948),(96,1745029),(99,118208238657683),(100,3320792278522472734757),(103,1148557009375445212),(104,222652782518278),(106,9482563308724759437448),(107,391859901187940377),(108,279807093712908628154850344992),(109,17181450385),(110,14295441557),(111,5608382224285561266231),(113,9335011847740779651159),(115,1351813),(116,12281454625),(117,1417381),(120,1148550409084182704),(125,8377167518912596803964546518016050),(129,1761382),(130,7822104104223587704887),(131,38388006967746293205229647),(133,10268893316),(134,792358098002737178146494668825),(141,12282159236),(143,10201243669),(153,720660063086346385),(160,9298023808193461969043),(163,15973802119),(176,1153061708514320556),(177,10201079841),(183,124826276857168573766492182),(187,1585329197751697425),(216,96766150369317),(241,1499238),(246,15101321420),(260,314473646385435442613838282814),(267,123709353992340),(273,563017030140936257),(274,14228103261),(275,29319845686869884097708052),(309,1540278906820091926),(332,132504104657031),(333,1459212463857246217),(336,33551012250551835888664620),(359,1585329197751574560),(376,139103053717710),(377,3579091736499086163988),(379,140200686117036),(380,41408107677786795868889108),(384,38387896246749454301323311),(388,12819292332),(389,4612235516961259929625),(396,126035128889807458127282244),(399,314466089639638480372145266710),(408,127001042673703),(416,7139687984253927686586307677569028),(417,4612172460519565484064),(421,34156213174254881670037540),(436,38388006895682650913644599),(443,15385147560759206051860),(460,106114483273864),(472,1540300897656692758),(474,4095609582160590848076),(481,1842040971433844782),(484,126458132308073),(495,4612194978516762591264),(499,14093884491596093177907),(504,1761406),(509,38387896201692564689485856),(528,108202919607636519708975187),(533,29319919527919614054105110),(534,38387564223370526038982704),(539,2089062),(548,1148557009375371469),(550,14906410425564845760544),(568,314470017836872967925283364886),(577,4612235516962065334297),(594,1540298698364862486),(596,3394592769461060812817),(626,21103786620222760761853058180589027350),(631,1751935993403334700),(633,1022593785491953435013056020567),(635,911231467481445198121057140781),(638,124825465155388385798840342),(668,108203030288100962167349295),(678,3800421137435417001991),(680,792315780617812745034083524640),(681,1144046262788145329),(685,1787976884513071108),(704,1896082519909613618),(718,38388006895683750760792096),(728,2398351474449956642822),(748,213856219611140),(751,218254266122244),(753,213858904293420),(763,123323420671532149682921504),(769,3318031),(770,3350799),(771,3481873),(772,3547409),(776,3449113),(779,3547417),(790,1819489987813892140),(793,3350821),(806,167681563672652),(813,3383607),(822,4132331908230449299472),(828,3547457),(829,3252549),(836,222657145061452),(838,217709342736460),(842,4132476041012858945552),(851,255044968012293734397450125334),(857,38387453493357689371549721),(858,14020097521898996146268),(860,34155954870289456265691158),(866,3514721),(873,3449189),(877,38388006967746293205008422),(879,3449191),(880,13245334262553636167702),(891,3481969),(892,9408979020254294057173),(893,84122438541444),(896,250091696365813772688205946885),(901,126035128867289459990429732),(940,3416421),(944,3383639),(947,3416445),(948,37782916796576829731733536),(950,37783433323428041827393568),(954,2576175537620538743601358491303982),(956,13023973324872827199510),(957,12655038443398636167190),(960,1531277205459083284),(961,3383679),(962,38387453493360439627014169),(973,10805313600),(977,1720444884026351671),(979,11806425149670160539665),(980,38387896273767753061204000),(985,141295700901952),(989,2892117),(998,1720444885033402430),(1003,38386973832963681350451225),(1009,1711436585461579821),(1016,3320765255823988736044),(1026,4612172457769041264657),(1028,37176867309135595300978710),(1032,38388006967746293205270608),(1034,3514709),(1038,3383655),(1050,37783433336941040001228877),(1055,1445724207111176252),(1056,563017030140698686),(1062,57126431012789236640964640),(1063,132506252402881),(1068,309515538777373061912037949457),(1072,126035128889807458127020068),(1077,37782363308677427955613740),(1083,126035128867289459990233148),(1084,16980295892),(1088,106115154362503),(1089,37783433354935644885319712),(1090,436899197472735254),(1091,38388006967746293205024828),(1092,12987016787982039588881),(1095,15938549880221713530900),(1098,123709890928846),(1100,38387896273750158593155097),(1108,279807093712985204193264795680),(1111,4611978784842451255318),(1112,15237582613718174720022),(1113,2398355979149095649300),(1114,15237402456538739040278),(1116,1585335794821365785),(1126,13577600837514064396368),(1128,19647258394216945212899336),(1129,38388006873149807557795872),(1131,1153061705292939440),(1137,14020088513050473963612),(1142,38388006967746293205286972),(1146,14093884496544566927454),(1161,87971199107205),(1163,12987070831176427241489),(1172,13208364209916567396390),(1176,139103322153108),(1179,1837530776884428881),(1184,1761334),(1185,1585336894333083680),(1195,14020097521898996146236),(1198,208915598639163),(1227,19647332235249081641074710),(1228,4612194975767178092576),(1235,29319919527918515347783700),(1242,13208337187768711651407),(1260,309514329740872988338164072470),(1268,31133160660864922755940356),(1271,4612122917624860639254),(1285,1153054010859307228),(1303,1441220604597878809),(1334,12752183431),(1344,100617059352726),(1353,1122320),(1362,1261043631469543444),(1364,14020088513049064382509),(1367,1585320401457225760),(1382,3763541157889266212870),(1384,14093884498193834369086),(1434,15100747924),(1437,13134550211474074664996),(1462,1499262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1cba016c0030e89 0x4400087390066 0x4423183688067 0xce3a480330e6a) (w 0x2abc1d883ad0c99 0x1de43bd84c5047e 0xc7c04081e90426 0x1f5c35982e502fe)) (q (w 0xcc080848d0e6a 0x6fc54040338022 0x107c03a8878808f 0x21e4060811b0022) (w 0x1d2c3998011083e 0x88c39a40338066 0x1234019858f009f 0x12c3a440338022))) (q (q (w 0x1cba025c0330e96 0xb0c1504057805e 0x16743d4842b0526 0x118c44289d90eda) (w 0x1d142c7848d02e6 0x12c00880570202 0x14a02cc0030066 0xa640b98463109a)) (q (w 0x16402b87490e66 0x12e02580110066 0x1ce408f817305e5 0x44246804b00ae) (w 0x42a019c033005e 0x1e409b806701ce 0x1d2c39780dd0502 0x1f5c27286b28097)))) (q (q (q (w 0x44246817f0202 0x1cd402582e50066 0x12e00880010e72 0x112c04f820d0075) (w 0x1af44a184c10d12 0x13cc05a83d30cde 0x3a424680430a16 0x155c2ea874b03c6)) (q (w 0x1cd401685af0066 0xee008804b0e66 0x442c7848d009d 0x6c459d403b8076) (w 0x23d439086df1252 0x142c29a848d017e 0x492021c16f0d9e 0x954021801f0536))) (q (q (w 0x2224346872b0cf6 0x1af4034844b08c2 0x2d40b787850c1a 0x101c24685350a16) (w 0x404442808300a6 0x112c00b401f82e6 0x14cc2a9878506fa 0x1a40a381d30732)) (q (w 0x7c3a381c70b5e 0x5e04180530aae 0x5c39980711101 0xb43a5808300a6) (w 0xbc01980110e5e 0x144c24140178076 0x123402b801f805a 0x163c01d80330022))))) (q (q (q (q (w 0x439c4017802e 0x7a00bc0170022 0x5c02b858f091a 0x4600880330076) (w 0x1dd200bc083012d 0x443a0401f88d6 0xfcc0188a0a8023 0x6e001801b0b92)) (q (w 0x42017c00b0021 0x1bea018c0dd166a 0x44c06381391226 0x6a019c011030e) (w 0xcc397401b8942 0x22402940338e7a 0x10e03289308077 0x1cf4008801b0e95))) (q (q (w 0x4400581048037 0x213c39a400b8246 0x6c01980110016 0x115c1da400b9282) (w 0x234c44c83fb08d6 0x12d40b182bb05ca 0x1ccc2c781230022 0x1d24005873c8037)) (q (w 0xc6018872e8017 0x440c380ab0e5d 0x7c1fd40338e5e 0xaec45788d31106) (w 0x163c172800b02c6 0xcc43e6401f805a 0x196c3c188b50516 0x12c3378a2e8097)))) (q (q (q (w 0x150444c404b8e8e 0x404091801f0576 0x404025858f0016 0x46c03a401f85ca) (w 0xac3a5404b8182 0x7c015c41f0022 0xda00fc00b0066 0x2ea01bc1c500d2)) (q (w 0x194006808d0282 0x732006c0c100a6 0x3ac12780c305f2 0x29b416e83090122) (w 0xaec08d800d038a 0x7c39980e90182 0xcc015830d0b32 0xff400a401f8016))) (q (q (w 0xac091801f0e72 0x4401f800b0066 0x46c01b800c8017 0x15c39a400d8182) (w 0x2e0058748802b 0x443a5810d0065 0xf9c07d401f8016 0x2c00f866f0f06)) (q (w 0x7e399810305ca 0x2c00f850b0205 0xca00fc0030e8a 0x1cf42c6801f0036) (w 0x178c315807a8037 0xae0048010803f 0x1e8c042401b8036 0xbc112403789ee)))))) (q (q (q (q (q (w 0x1bdc4da8036805f 0x1c5440e87830da6 0x1ad4408870d0e26 0x142c26b8535005e) (w 0x1ccc081800b005a 0xa044a0401b8036 0x7a00dc73d0036 0x38c395402f8042)) (q (w 0x22cc306823d1162 0x1b8429c85b1024e 0xb94016853509ae 0x48c00581630202) (w 0x6c3998043006a 0x2c29a84710022 0xde00d87330202 0x71c1b08019028d))) (q (q (w 0x1a400585570b5e 0x1d1c1e480368033 0x48c0b180430032 0xde00580110062) (w 0xb940b182bb1105 0x1d2c289858f0e66 0x48c016800b006e 0x37c3a540318062)) (q (w 0x107c43c87330e72 0xcc09180310036 0x10b4017834a8063 0x112017c00b0a6a) (w 0x82438f883510d6 0x8c419382dd15a2 0xabc161879b005e 0x1cd400884b50546)))) (q (q (q (w 0x135c00d81070a26 0x2c3a2850b0602 0x1ccc018802b0b1e 0x10842c0402f8006) (w 0x1c343898283103a 0x255c44388ed0db6 0x14d428584d7005e 0x1ccc2c7801b0016)) (q (w 0xc018802b0e8a 0xce0328418805f 0x22541ac854f0135 0x85c01981ed0992) (w 0x14c04480650022 0x1d1c3cd801d0032 0x1cd400884b5005e 0xff418540198062))) (q (q (w 0x1d1428980190e72 0xac2c7801b002a 0x66001800b0062 0x439c874b0096) (w 0xc3400640018036 0x3600c80010b32 0x46c53680470075 0x304006873505f6)) (q (w 0xc2c02d400d8032 0x4289858f0022 0x1ce41fe87450016 0x6001801b001a) (w 0x1e409b80c10215 0x2e3978407010e 0x400583f100c1 0xe0c25580ce801b))))) (q (q (q (q (w 0x16f404e816105e2 0x2f43a640118892 0x443a640198002 0x46000841f10f2) (w 0x154406883d30079 0xd0200dc17f089a 0x2a9400982cf018a 0x19cc33b86110d8a)) (q (w 0x1ae402488850036 0x1d24285810102fe 0x34399874b0022 0x1d02006c02d0032) (w 0x1d34008800d0df2 0x1d2c00c841f10f2 0x132006c0010006 0x1cbc087810b01ce))) (q (q (w 0x122c35f806c8023 0x269c1bb88150cf2 0xff40618095111e 0xaec0bc800f08b6) (w 0x122c1a780548027 0x265c035862c8037 0x7615d8265019a 0x18b42bc87671551)) (q (w 0x10a402e854d0d52 0x156c00e89e90bbe 0x1c0442c86890d1a 0x5e4007845b07fa) (w 0x4ca007c01b0576 0x3c39581830022 0xb400687410026 0x1cbc03c873309f2)))) (q (q (q (w 0x16c00c800b0e72 0x26d422b80c88017 0x2074430887707ae 0x19bc33880d9100a) (w 0xaec26b87a7047a 0x2e2007c5130a16 0x1a4007872b07ea 0x9c3a4802900ca)) (q (w 0x1c385400f894e 0x245c1ea86bf044e 0x1fc4011862b0a3a 0x5fc15c83c309de) (w 0xf3c353401185c6 0xa6c43b40138916 0x8e433d867111a2 0x1fc4346851f0166))) (q (q (w 0xb8c0bf80110142 0x1cc1c884ec8023 0x89c3048759000e 0x245c1ea86c90d7e) (w 0x8c301862b0a3a 0xf0c31684ef0fe2 0xb8c0bf82b9061e 0x1cc0f784ec800f)) (q (w 0x1d64303829b096e 0x19c433a88d109fa 0x2cc11c867b0cde 0x1fc434686050a3e) (w 0xb8c26b845f0046 0x4040bf80130072 0x147c41f80b2803b 0x1c00e88590fe2))))))) (q (q (q (q (q (w 0xe417180130022 0x1e0bf810109ae 0x4615d88091081 0x10434a851f0ed1) (w 0x19b2009c4630576 0x1b4c18e84ed03ce 0xe1c38c87130cf2 0x4c28e87690b46)) (q (w 0x102009c4630576 0xb8c00983df1332 0x27bc45780070022 0x40426b84630036) (w 0x3c3a040078576 0xb42038163000e 0x48c3a6800d0b32 0x400c87330016))) (q (q (w 0x1c06b8738800f 0x2db400c87330016 0x43a684370002 0x2e000874c800f) (w 0x95c2e280f111ad 0x1a405882f6801b 0x95c07880530652 0x1c3a487350b8a)) (q (w 0x2a007c7390016 0x5c3a540118b0a 0xc00387350f66 0x1409240018002) (w 0x22a42ec8617046e 0x24dc01a80c30d92 0x18cc02980510bee 0x1ec00f82a30c56)))) (q (q (q (w 0x1f8c2d18021032a 0x1d9c18c870b12ba 0x144c0b9834308c6 0xc0c06a8326800b) (w 0x2a4c12a818901b6 0x22e40bb83cb0e56 0x1c00a87350016 0xf4c466401388c6)) (q (w 0x71c566853303a6 0x14c01a8069028e 0x15dc25282a304d6 0x238c2d1850b0792) (w 0x1d9c00287610dee 0x4c35f86bd0d86 0x144c0b984630686 0x4439e81010002))) (q (q (w 0x155c3a280150e66 0xc39c8007001e 0x171c01287388003 0x1c39a80010e82) (w 0x600585870016 0x2c003800d0e69 0x1e043dd80128007 0x1840018749023e)) (q (w 0x48c3a080110e7a 0x42038007002a 0x1cf408084a88007 0x17c39587330022) (w 0x2439a8469002a 0x1c00580010006 0xb0b0e 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h78 h79 h92 h100 h108 h116 h123 h124 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3958 u60 60) u78 78) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u84 := (R (R (R Z4031 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1108 85),(R u57 Z2074 57),Z3380⟩,⟨(R u14 Z262 14),Z1341,(R Z2379 u78 78),Z3641⟩,⟨Z522,Z1588,Z2613,Z3835⟩,⟨Z797,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z797⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1156 85),Z2181,Z3451⟩,⟨Z366,(R (R Z1496 u89 89) u125 125),(R u79 Z2415 79),Z3712⟩,⟨(R u79 Z556 79),Z1641,(R Z2776 u53 53),Z3883⟩,⟨(R u84 Z920 84),(R u101 Z1939 101),(R (R Z3181 u58 58) u64 64),(R u84 Z920 84)⟩⟩,⟨⟨(R u1 Z103 1),(R u84 Z1213 84),Z2299,Z3522⟩,⟨(R (R Z455 u89 89) u105 105),(R u14 Z1519 14),(R (R Z2458 u44 44) u64 64),Z3760⟩,⟨(R u79 Z656 79),(R u100 Z1750 100),Z2824,(R (R Z4138 u60 60) u124 124)⟩,⟨(R u84 Z968 84),(R u101 Z1996 101),Z3294,(R u84 Z968 84)⟩⟩,⟨⟨Z172,(R u57 Z1245 57),(R u14 Z2344 14),Z3578⟩,⟨(R u14 Z478 14),Z1557,Z2553,Z3789⟩,⟨(R u79 Z771 79),(R u100 Z1801 100),(R Z2881 u64 64),(R u79 Z771 79)⟩,⟨(R u85 Z1062 85),(R u100 Z2043 100),Z3322,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),Z2135,Z3399⟩,⟨Z286,(R (R Z1365 u28 28) u59 59),Z2385,Z3661⟩,⟨(R Z538 u15 15),(R u79 Z1596 79),(R (R Z2643 u113 113) u116 116),Z3866⟩,⟨(R u79 Z811 79),(R u37 Z1907 37),(R u123 (R u121 Z3039 121) 123),(R u79 Z811 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),Z3458⟩,⟨Z379,Z1504,(R u79 Z2421 79),Z3718⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1654 u92 92),Z2794,Z3909⟩,⟨(R u84 Z924 84),(R u37 Z1959 37),(R (R Z3207 u122 122) u125 125),(R u84 Z924 84)⟩⟩,⟨⟨(R u65 Z118 65),Z1217,(R (R Z2325 u105 105) u125 125),Z3543⟩,⟨Z463,Z1533,Z2475,Z3764⟩,⟨(R u14 Z683 14),Z1755,Z2840,(R (R Z4162 u60 60) u124 124)⟩,⟨(R Z988 u81 81),Z2009,Z3304,(R Z988 u81 81)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z1293,(R u14 Z2348 14),Z3610⟩,⟨Z495,Z1566,(R Z2563 u58 58),Z3795⟩,⟨(R u79 Z775 79),(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2906 u116 116),(R u79 Z775 79)⟩,⟨(R u21 Z1078 21),(R u100 Z2049 100),Z3328,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1131 21),(R Z2142 u58 58),Z3434⟩,⟨(R u79 Z331 79),Z1447,Z2394,Z3668⟩,⟨(R u79 Z544 79),Z1609,Z2753,Z3875⟩,⟨Z822,(R u37 Z1912 37),(R u57 Z3111 57),Z822⟩⟩,⟨⟨(R u65 Z70 65),Z1182,Z2276,Z3495⟩,⟨Z402,Z1511,(R u79 Z2428 79),Z3724⟩,⟨(R Z612 u92 92),(R Z1658 u92 92),(R Z2804 u117 117),(R (R Z4047 u60 60) u124 124)⟩,⟨Z936,(R u37 Z1970 37),(R (R Z3232 u59 59) u64 64),Z936⟩⟩,⟨⟨(R u65 Z129 65),Z1222,(R u14 Z2333 14),Z3564⟩,⟨(R u14 Z470 14),Z1544,Z2485,Z3776⟩,⟨(R u14 Z694 14),Z1785,(R Z2855 u117 117),(R u14 Z694 14)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z2021,(R Z3311 u124 124),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z1312 u28 28) u58 58),Z2358,Z3615⟩,⟨Z505,(R Z1579 u15 15),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3825⟩,⟨(R u14 Z789 14),(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2910 u116 116),(R u14 Z789 14)⟩,⟨(R u21 Z1083 21),Z2053,Z3339,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u21 Z1142 21),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3445⟩,⟨(R u79 Z344 79),(R u21 Z1467 21),Z2409,Z3696⟩,⟨Z548,(R Z1630 u64 64),Z2767,Z3879⟩,⟨Z901,(R u101 Z1933 101),Z3158,Z901⟩⟩,⟨⟨(R u1 Z91 1),Z1196,(R u37 Z2285 37),Z3505⟩,⟨(R u1 Z408 1),Z1515,Z2439,Z3754⟩,⟨(R (R Z616 u92 92) u108 108),Z1732,Z2813,(R (R Z4121 u60 60) u124 124)⟩,⟨(R (R Z957 u17 17) u20 20),(R u101 Z1985 101),(R Z3237 u59 59),(R (R Z957 u17 17) u20 20)⟩⟩,⟨⟨Z146,(R u84 Z1227 84),Z2340,Z3570⟩,⟨Z474,(R Z1551 u78 78),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3783⟩,⟨(R u79 Z755 79),(R u100 Z1797 100),Z2865,(R u79 Z755 79)⟩,⟨(R u21 Z1046 21),Z2031,Z3317,(R u21 Z1046 21)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z1335 u89 89) u92 92),Z2369,Z3619⟩,⟨Z515,Z1584,Z2594,Z3830⟩,⟨(R u14 Z793 14),(R u37 Z1879 37),(R u57 Z2925 57),(R u14 Z793 14)⟩,⟨(R u85 Z1104 85),Z2057,Z3359,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1109 85),(R u57 Z2076 57),Z3388⟩,⟨(R u14 Z265 14),Z1352,(R Z2381 u78 78),Z3644⟩,⟨Z528,(R u79 Z1589 79),(R Z2615 u59 59),Z3837⟩,⟨(R u79 Z808 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u123 (R u121 Z3036 121) 123),(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1157 85),Z2188,Z3452⟩,⟨Z372,Z1500,Z2416,Z3713⟩,⟨Z565,Z1647,Z2790,Z3884⟩,⟨(R u84 Z921 84),(R u101 Z1940 101),(R (R Z3184 u58 58) u64 64),(R u84 Z921 84)⟩⟩,⟨⟨(R u1 Z104 1),(R u84 Z1214 84),(R u101 Z2304 101),Z3524⟩,⟨Z459,(R u14 Z1520 14),(R Z2459 u64 64),Z3761⟩,⟨(R u79 Z657 79),(R u100 Z1752 100),Z2826,Z4140⟩,⟨(R u84 Z969 84),(R u101 Z1997 101),Z3298,(R u84 Z969 84)⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1248 57),(R u14 Z2345 14),Z3579⟩,⟨Z479,Z1558,Z2557,Z3791⟩,⟨(R u79 Z772 79),(R Z1817 u97 97),(R Z2883 u64 64),(R u79 Z772 79)⟩,⟨(R u85 Z1066 85),(R u100 Z2044 100),Z3323,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1128,(R (R Z2138 u44 44) u58 58),Z3427⟩,⟨(R (R Z297 u69 69) u78 78),(R (R Z1366 u28 28) u59 59),Z2387,Z3663⟩,⟨(R u79 Z539 79),(R u79 Z1599 79),Z2648,Z3868⟩,⟨(R u79 Z812 79),(R u37 Z1908 37),(R u123 (R u121 Z3040 121) 123),(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1170 85),(R (R Z2195 u44 44) u59 59),Z3488⟩,⟨Z399,(R u14 Z1506 14),(R u79 Z2424 79),Z3719⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1655 u92 92),Z2797,(R (R Z3915 u60 60) u124 124)⟩,⟨(R u84 Z925 84),(R u37 Z1960 37),(R (R Z3209 u122 122) u125 125),(R u84 Z925 84)⟩⟩,⟨⟨(R u65 Z126 65),(R u84 Z1219 84),Z2329,Z3545⟩,⟨(R u14 Z465 14),Z1537,(R Z2482 u108 108),Z3767⟩,⟨(R u14 Z687 14),(R Z1763 u97 97),Z2841,(R (R Z4165 u60 60) u124 124)⟩,⟨(R u84 Z1027 84),Z2011,Z3305,(R u84 Z1027 84)⟩⟩,⟨⟨(R u100 Z180 100),(R Z1309 u28 28),(R u14 Z2349 14),Z3611⟩,⟨Z499,Z1571,(R Z2565 u58 58),Z3816⟩,⟨(R u79 Z776 79),(R (R u100 Z1866 100) u108 108),(R Z2907 u116 116),(R u79 Z776 79)⟩,⟨(R u21 Z1080 21),(R u100 Z2050 100),Z3331,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1133 21),(R (R Z2143 u44 44) u58 58),Z3436⟩,⟨(R u79 Z334 79),(R u21 Z1449 21),Z2399,Z3670⟩,⟨(R u79 Z545 79),(R Z1627 u28 28),Z2764,Z3876⟩,⟨Z823,(R u37 Z1913 37),(R u57 Z3112 57),Z823⟩⟩,⟨⟨Z87,Z1190,(R u37 Z2278 37),Z3496⟩,⟨Z403,(R u14 Z1512 14),Z2429,Z3733⟩,⟨(R Z613 u108 108),Z1712,Z2806,(R (R Z4062 u60 60) u124 124)⟩,⟨Z953,(R u37 Z1971 37),(R (R Z3233 u59 59) u64 64),Z953⟩⟩,⟨⟨(R u65 Z130 65),Z1223,Z2335,Z3566⟩,⟨(R u14 Z471 14),(R Z1547 u78 78),(R Z2486 u108 108),Z3778⟩,⟨(R u14 Z695 14),(R (R Z1787 u33 33) u36 36),(R Z2856 u117 117),(R u14 Z695 14)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z2025,(R Z3312 u124 124),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩⟩,⟨⟨(R u84 Z184 84),(R Z1313 u58 58),Z2361,Z3616⟩,⟨(R Z506 u78 78),Z1580,(R (R Z2590 u113 113) u116 116),Z3826⟩,⟨(R u14 Z790 14),(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z2911 u116 116),(R u14 Z790 14)⟩,⟨(R u21 Z1085 21),(R u100 Z2054 100),Z3341,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1143 21),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3446⟩,⟨(R u79 Z346 79),(R u85 Z1475 85),Z2411,Z3707⟩,⟨(R u79 Z550 79),(R (R Z1631 u28 28) u64 64),Z2768,Z3880⟩,⟨Z903,(R u101 Z1934 101),Z3178,Z903⟩⟩,⟨⟨(R u1 Z92 1),Z1197,(R u37 Z2287 37),Z3517⟩,⟨(R u1 Z417 1),(R u14 Z1516 14),Z2450,Z3756⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z1734 u33 33) u36 36),Z2814,Z4124⟩,⟨(R (R Z959 u17 17) u20 20),(R u101 Z1986 101),(R Z3261 u125 125),(R (R Z959 u17 17) u20 20)⟩⟩,⟨⟨Z152,Z1232,Z2341,Z3572⟩,⟨Z475,(R Z1552 u78 78),Z2541,Z3784⟩,⟨(R u79 Z760 79),(R u100 Z1798 100),Z2866,(R u79 Z760 79)⟩,⟨(R u21 Z1050 21),(R Z2033 u36 36),Z3318,(R u21 Z1050 21)⟩⟩,⟨⟨Z247,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2372,Z3620⟩,⟨Z516,(R u79 Z1585 79),Z2601,Z3831⟩,⟨Z794,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2926 57),Z794⟩,⟨(R u85 Z1105 85),Z2061,Z3372,(R u85 Z1105 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1110 85),(R u57 Z2080 57),Z3390⟩,⟨(R Z270 u5 5),(R (R Z1363 u28 28) u59 59),Z2382,Z3645⟩,⟨Z532,(R u79 Z1591 79),(R Z2616 u59 59),Z3854⟩,⟨(R u79 Z809 79),Z1905,(R u123 (R u121 Z3037 121) 123),(R u79 Z809 79)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1158 85),(R (R Z2191 u44 44) u59 59),Z3454⟩,⟨Z377,Z1501,(R u79 Z2417 79),Z3715⟩,⟨(R Z587 u44 44),Z1648,Z2791,Z3885⟩,⟨(R u84 Z922 84),(R u101 Z1941 101),(R (R Z3205 u122 122) u125 125),(R u84 Z922 84)⟩⟩,⟨⟨(R u65 Z116 65),(R u84 Z1215 84),(R u101 Z2311 101),Z3525⟩,⟨(R u14 Z460 14),Z1527,(R (R Z2460 u44 44) u64 64),Z3762⟩,⟨(R u79 Z660 79),(R u100 Z1753 100),(R Z2829 u53 53),(R (R Z4145 u60 60) u124 124)⟩,⟨(R u84 Z970 84),(R u101 Z1998 101),Z3299,(R u84 Z970 84)⟩⟩,⟨⟨(R u84 Z175 84),(R u57 Z1251 57),Z2346,Z3608⟩,⟨Z488,Z1560,Z2560,Z3792⟩,⟨(R u79 Z773 79),(R u100 Z1848 100),(R Z2884 u64 64),(R u79 Z773 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2045,Z3325,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1129,(R (R Z2140 u44 44) u58 58),Z3432⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1367 u59 59),Z2388,Z3665⟩,⟨Z542,Z1606,(R (R (R Z2671 u20 20) u36 36) u60 60),Z3873⟩,⟨(R u79 Z813 79),(R u37 Z1909 37),(R u123 (R u121 Z3041 121) 123),(R u79 Z813 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1171 85),(R Z2196 u59 59),Z3489⟩,⟨Z400,Z1507,(R u79 Z2426 79),Z3721⟩,⟨(R (R Z591 u28 28) u44 44),Z1656,(R Z2802 u117 117),Z3936⟩,⟨Z929,(R u37 Z1961 37),(R Z3210 u122 122),Z929⟩⟩,⟨⟨(R u65 Z127 65),(R u84 Z1220 84),Z2330,Z3551⟩,⟨(R u14 Z466 14),Z1539,(R Z2483 u108 108),Z3769⟩,⟨(R u14 Z692 14),Z1765,Z2842,(R (R Z4166 u60 60) u124 124)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2019,Z3306,(R (R u84 Z1036 84) u92 92)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1310 u28 28) u58 58),Z2350,Z3613⟩,⟨Z500,(R Z1574 u15 15),(R Z2566 u58 58),Z3820⟩,⟨Z777,(R (R u100 Z1867 100) u116 116),(R Z2908 u116 116),Z777⟩,⟨(R u21 Z1081 21),Z2051,Z3333,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1140 21),Z2161,Z3437⟩,⟨(R u79 Z335 79),(R u21 Z1461 21),(R Z2404 u15 15),Z3689⟩,⟨Z546,(R (R Z1628 u28 28) u64 64),Z2765,Z3877⟩,⟨Z883,(R u37 Z1915 37),(R u57 Z3117 57),Z883⟩⟩,⟨⟨Z88,Z1191,(R u37 Z2281 37),Z3500⟩,⟨Z404,Z1513,Z2435,Z3746⟩,⟨(R (R Z614 u92 92) u108 108),Z1729,Z2811,(R (R Z4076 u60 60) u124 124)⟩,⟨Z954,(R u37 Z1972 37),(R (R Z3234 u59 59) u64 64),Z954⟩⟩,⟨⟨Z139,(R u84 Z1225 84),(R u14 Z2336 14),Z3568⟩,⟨(R u14 Z472 14),(R Z1549 u78 78),(R Z2487 u108 108),Z3780⟩,⟨(R u14 Z697 14),(R (R Z1788 u33 33) u36 36),(R Z2858 u117 117),(R u14 Z697 14)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z2026,(R Z3315 u124 124),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z1314 u28 28) u58 58),Z2366,Z3617⟩,⟨(R Z507 u78 78),(R u79 Z1582 79),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3827⟩,⟨(R u14 Z791 14),(R u37 Z1873 37),(R u57 Z2923 57),(R u14 Z791 14)⟩,⟨(R u21 Z1086 21),(R u100 Z2055 100),Z3351,(R u21 Z1086 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1144 21),(R (R Z2169 u108 108) u122 122),Z3447⟩,⟨Z353,(R u85 Z1481 85),(R u79 Z2412 79),Z3708⟩,⟨(R u79 Z551 79),(R (R Z1632 u28 28) u64 64),Z2770,Z3881⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1936 101),(R (R Z3179 u58 58) u64 64),(R (R Z904 u17 17) u20 20)⟩⟩,⟨⟨(R u1 Z101 1),Z1202,(R u37 Z2291 37),Z3519⟩,⟨(R u65 Z434 65),(R u14 Z1517 14),(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨Z618,(R (R Z1735 u33 33) u36 36),Z2815,(R (R Z4130 u60 60) u124 124)⟩,⟨(R (R Z960 u17 17) u20 20),(R u101 Z1987 101),Z3292,(R (R Z960 u17 17) u20 20)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u57 Z1239 57),(R u14 Z2342 14),Z3574⟩,⟨(R u14 Z476 14),Z1553,Z2547,Z3786⟩,⟨(R u79 Z761 79),(R u100 Z1799 100),Z2869,(R u79 Z761 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2034 u36 36),Z3319,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u14 Z258 14),(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2377 u78 78),Z3632⟩,⟨Z520,Z1586,Z2604,Z3832⟩,⟨Z795,(R u101 Z1889 101),(R u57 Z2927 57),Z795⟩,⟨(R u85 Z1106 85),(R u57 Z2067 57),Z3375,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1111 85),Z2117,Z3395⟩,⟨Z285,(R (R Z1364 u28 28) u59 59),Z2383,Z3651⟩,⟨(R Z534 u15 15),(R u79 Z1595 79),(R Z2618 u59 59),Z3861⟩,⟨(R u79 Z810 79),(R u37 Z1906 37),(R u123 (R u121 Z3038 121) 123),(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1159 85),(R (R Z2193 u44 44) u59 59),Z3456⟩,⟨Z378,(R u14 Z1503 14),(R u79 Z2418 79),Z3716⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1653 u92 92),Z2793,Z3886⟩,⟨(R u84 Z923 84),Z1958,(R (R Z3206 u122 122) u125 125),(R u84 Z923 84)⟩⟩,⟨⟨(R u65 Z117 65),Z1216,(R u101 Z2317 101),Z3540⟩,⟨Z462,Z1530,(R (R Z2461 u44 44) u64 64),Z3763⟩,⟨(R (R Z669 u69 69) u78 78),(R u100 Z1754 100),Z2839,(R (R Z4151 u60 60) u124 124)⟩,⟨(R u84 Z972 84),(R u101 Z2000 101),Z3300,(R u84 Z972 84)⟩⟩,⟨⟨(R u100 Z176 100),Z1288,(R u14 Z2347 14),Z3609⟩,⟨Z489,Z1562,(R Z2562 u58 58),Z3794⟩,⟨(R u79 Z774 79),(R u100 Z1851 100),(R Z2885 u64 64),(R u79 Z774 79)⟩,⟨(R u21 Z1077 21),(R u100 Z2048 100),Z3327,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1130 21),(R (R Z2141 u44 44) u58 58),Z3433⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1388 u89 89) u92 92),Z2390,Z3666⟩,⟨(R u79 Z543 79),Z1608,(R (R (R Z2672 u20 20) u36 36) u60 60),Z3874⟩,⟨Z821,(R u37 Z1910 37),(R u57 Z3106 57),Z821⟩⟩,⟨⟨(R u65 Z69 65),Z1180,(R (R Z2218 u105 105) u108 108),Z3491⟩,⟨Z401,(R u14 Z1510 14),(R u79 Z2427 79),Z3722⟩,⟨Z602,(R Z1657 u92 92),(R Z2803 u117 117),(R (R Z3937 u60 60) u124 124)⟩,⟨(R Z934 u81 81),(R u37 Z1969 37),Z3211,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u84 Z1221 84),Z2332,Z3563⟩,⟨Z469,Z1541,(R Z2484 u108 108),Z3775⟩,⟨(R u14 Z693 14),Z1782,Z2851,(R u14 Z693 14)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z2020,Z3310,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1311 u28 28) u58 58),Z2356,Z3614⟩,⟨Z501,(R Z1577 u15 15),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3823⟩,⟨(R u14 Z788 14),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2909,(R u14 Z788 14)⟩,⟨(R u21 Z1082 21),Z2052,Z3337,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1141 21),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3439⟩,⟨(R u79 Z343 79),(R u21 Z1462 21),(R Z2406 u15 15),Z3690⟩,⟨Z547,(R (R Z1629 u28 28) u64 64),Z2766,Z3878⟩,⟨Z900,(R u101 Z1932 101),(R u57 Z3118 57),Z900⟩⟩,⟨⟨(R u1 Z90 1),Z1192,(R u37 Z2284 37),Z3501⟩,⟨Z405,(R u14 Z1514 14),Z2437,Z3752⟩,⟨(R (R Z615 u92 92) u108 108),Z1730,Z2812,Z4115⟩,⟨Z956,(R u37 Z1973 37),(R (R Z3236 u59 59) u64 64),Z956⟩⟩,⟨⟨Z141,(R u84 Z1226 84),(R u14 Z2339 14),Z3569⟩,⟨Z473,(R Z1550 u78 78),(R u57 Z2490 57),Z3782⟩,⟨(R u79 Z753 79),(R u100 Z1796 100),Z2859,(R u79 Z753 79)⟩,⟨(R u21 Z1044 21),Z2027,(R Z3316 u124 124),(R u21 Z1044 21)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z1331,Z2367,Z3618⟩,⟨Z512,Z1583,(R (R Z2592 u113 113) u122 122),Z3829⟩,⟨(R u14 Z792 14),(R u37 Z1875 37),(R u57 Z2924 57),(R u14 Z792 14)⟩,⟨(R u85 Z1103 85),(R u100 Z2056 100),Z3352,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1154,Z2170,Z3449⟩,⟨Z365,(R u85 Z1487 85),Z2413,Z3710⟩,⟨(R u79 Z555 79),Z1635,Z2771,Z3882⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1937 101),(R (R Z3180 u58 58) u64 64),(R (R Z906 u17 17) u20 20)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1205 u20 20),(R u37 Z2296 37),Z3521⟩,⟨(R u65 Z437 65),Z1518,(R Z2457 u44 44),Z3759⟩,⟨(R (R Z644 u5 5) u15 15),(R u100 Z1749 100),Z2823,Z4137⟩,⟨(R u84 Z967 84),(R u101 Z1995 101),Z3293,(R u84 Z967 84)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R u57 Z1242 57),Z2343,Z3575⟩,⟨(R u14 Z477 14),Z1554,Z2551,Z3787⟩,⟨(R u79 Z768 79),(R u100 Z1800 100),(R Z2880 u64 64),(R u79 Z768 79)⟩,⟨(R u85 Z1060 85),(R u100 Z2042 100),Z3321,(R u85 Z1060 85)⟩⟩,⟨⟨(R u14 Z261 14),(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2378 u78 78),Z3635⟩,⟨Z521,(R u79 Z1587 79),Z2606,Z3833⟩,⟨Z796,(R u101 Z1891 101),(R u57 Z2928 57),Z796⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),Z3378,(R u85 Z1107 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
