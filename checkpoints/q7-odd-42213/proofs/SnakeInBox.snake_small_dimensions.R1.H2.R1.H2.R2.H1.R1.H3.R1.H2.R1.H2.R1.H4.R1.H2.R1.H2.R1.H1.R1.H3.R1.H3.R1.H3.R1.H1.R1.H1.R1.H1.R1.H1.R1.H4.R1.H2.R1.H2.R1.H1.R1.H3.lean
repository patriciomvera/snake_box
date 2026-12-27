import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2719986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874400) (lf 57349) (lf 57349)) (lf 97318390276241) (lf 69825364418639) (lf 3522869)) (node (lf 13758472325) (lf 106115557187765) (lf 1958123) (lf 3375457)) (node (lf 10403111055) (lf 55531042086981) (lf 1728691) (lf 9663963152)) (node (lf 483373) (lf 7449862223) (lf 3195139) (lf 12080283700))) (node (node (node (lf 4630618117) (lf 15435956326) (lf 4630618117) (lf 4630618117)) (lf 33538661720085) (lf 106993846205060452603936802) (lf 3506497)) (node (lf 792713258540826760) (lf 9298023808194401697964) (lf 139104127590605) (lf 3457383)) (node (lf 811043) (lf 15503777927) (lf 8523833435) (lf 1376419)) (node (lf 4094009381) (lf 12396644407632502292496) (lf 3178765) (lf 125357211287616))) (node (node (node (lf 4765048839) (lf 17046683768) (lf 4765048839) (lf 4765048839)) (lf 170428463464486) (lf 1062975421309026468) (lf 3293515)) (node (lf 1220755) (lf 17114325167) (lf 140203773255855) (lf 3391859)) (node (lf 125906229469349) (lf 1794253) (lf 1711436585126035516) (lf 15435874339)) (node (lf 1433647) (lf 52232641372183) (lf 3162395) (lf 876611))) (node (node (lf 92918464454789) (lf 12819341499) (lf 1108016365720846534) (lf 3424599)) (node (lf 1515669) (lf 869299194305118384) (lf 811059) (lf 3277179)) (node (lf 8486285992611741450374) (lf 100344827939109294114897932) (lf 1720444884026638398) (lf 1376323)) (node (lf 16040452263) (lf 68725718605909) (lf 3309863) (lf 876628)))) (node (node (node (node (lf 548883) (lf 983136) (lf 548883) (lf 548883)) (lf 1466419) (lf 17114587343) (lf 3473719)) (node (lf 1216014783430647814) (lf 139100906021045) (lf 68727060930661) (lf 3490145)) (node (lf 104463940632718) (lf 11953940561512599404548) (lf 16443547829) (lf 9664225296)) (node (lf 10994736881380318609442) (lf 14027448463) (lf 3293443) (lf 126455917625396))) (node (node (node (lf 9463472261) (lf 917611) (lf 9463472261) (lf 9463472261)) (lf 11363464594523139899412) (lf 59930162520101) (lf 3227973)) (node (lf 1543675923) (lf 4362592303) (lf 1957999) (lf 3309933)) (node (lf 1859747) (lf 1712325) (lf 17114833147) (lf 12886237248)) (node (lf 7315365933) (lf 5839167571) (lf 3522833) (lf 12885819456))) (node (node (lf 13355835527) (lf 1396149972701069334) (lf 1892455) (lf 3359055)) (node (lf 1482901) (lf 35738356260897) (lf 62129856946257) (lf 3539315)) (node (lf 125906229436549) (lf 1794243) (lf 141304224653501) (lf 1335403)) (node (lf 4228243495) (lf 1540282755446259734) (lf 3326235) (lf 917571))) (node (node (lf 11342520453) (lf 9224227824150620029082) (lf 1108016365720617126) (lf 3359067)) (node (lf 1269907) (lf 1153027620231119024) (lf 2056437) (lf 3391869)) (node (lf 101716705222823) (lf 13758931085) (lf 9445881521099734106334) (lf 1376352)) (node (lf 1450033) (lf 68725718556749) (lf 3244331) (lf 16912449620)))) (node (node (node (node (lf 1597573) (lf 15301697636) (lf 1597573) (lf 1597573)) (lf 483379) (lf 53332689952801) (lf 3277117)) (node (lf 11745222791) (lf 139101174472885) (lf 68727060930605) (lf 3309923)) (node (lf 122058542596238) (lf 1630279) (lf 25233924200) (lf 9664462864)) (node (lf 1532079) (lf 14966972559) (lf 3416479) (lf 12080578612))) (node (node (node (lf 13221601413) (lf 16912449643) (lf 13221601413) (lf 13221601413)) (lf 9002857885867424759972) (lf 59930162274341) (lf 3211591)) (node (lf 10403094675) (lf 8523341871) (lf 69826572574799) (lf 3342703)) (node (lf 55528894275589) (lf 876621) (lf 17114816699) (lf 688163)) (node (lf 11879686285) (lf 5839151123) (lf 3178773) (lf 688195))) (node (node (lf 7305658333200028598407) (lf 12953526441) (lf 61029808365607) (lf 3375445)) (node (lf 5838659603) (lf 1441187619047702560) (lf 13577312605488510992432) (lf 3424633)) (node (lf 1368103) (lf 5436448837) (lf 9445872513899808129212) (lf 983075)) (node (lf 7449600047) (lf 8255168603) (lf 3326241) (lf 16912449603))) (node (node (lf 1384585) (lf 68723570860085) (lf 66528037642341) (lf 3277149)) (node (lf 12684845205) (lf 581699) (lf 2056439) (lf 3539325)) (node (lf 101716705222793) (lf 8707854109071898083468) (lf 9445881518900173848766) (lf 1925288)) (node (lf 35737416605713) (lf 138553297944780) (lf 3391789) (lf 15435874390)))) (node (node (node (node (lf 1597587) (lf 138553766936676) (lf 1597587) (lf 1597587)) (lf 12550824083) (lf 1585320401457250336) (lf 3350935)) (node (lf 1187857) (lf 12685058221) (lf 68726792233005) (lf 3424613)) (node (lf 1335331) (lf 12027664488512300269574) (lf 2056315) (lf 9664659472)) (node (lf 1417261) (lf 62128917192783) (lf 3547567) (lf 13087801408))) (node (node (node (lf 1105927) (lf 983152) (lf 1105927) (lf 1105927)) (lf 9002857885867424645268) (lf 13134568224772871192612) (lf 3162443)) (node (lf 46732801122323) (lf 12953575599) (lf 110620845065368920025317422) (lf 3482023)) (node (lf 99517413531813) (lf 876635) (lf 68727731888189) (lf 786467)) (node (lf 12684992653) (lf 1531274456545771588) (lf 3326229) (lf 786499))) (node (node (lf 11342520455) (lf 4094124083) (lf 13208364209916567371814) (lf 3490133)) (node (lf 1237127) (lf 141300197744829) (lf 1007715) (lf 3539321)) (node (lf 96218610196615) (lf 7315497029) (lf 69827243532351) (lf 17046683683)) (node (lf 11879702671) (lf 9224371956933029675162) (lf 3309861) (lf 704596))) (node (node (lf 9731940485) (lf 68723570810925) (lf 909419) (lf 3244383)) (node (lf 120956615032972) (lf 1630403) (lf 2056419) (lf 3441023)) (node (lf 828755251310133384) (lf 7449747535) (lf 17249059008) (lf 17047027838)) (node (lf 106114751783081) (lf 53332690001999) (lf 3391797) (lf 983126))))) (node (node (node (node (node (lf 155653) (lf 876640) (lf 155653) (lf 155653)) (lf 106114751766673) (lf 12913153249393756520526) (lf 3359031)) (node (lf 13758734477) (lf 12953559227) (lf 1925347) (lf 3408225)) (node (lf 12819062935) (lf 46734412128261) (lf 9224480056518695862450) (lf 10939924496)) (node (lf 483375) (lf 7449731087) (lf 3227907) (lf 12080300084))) (node (node (node (lf 2483200005) (lf 15436021862) (lf 2483200005) (lf 2483200005)) (lf 1387141674136125476) (lf 15504023779) (lf 3522881)) (node (lf 936828446616682632) (lf 1564735) (lf 139104127590573) (lf 3506535)) (node (lf 1351843) (lf 1035941177349128326) (lf 8523833403) (lf 12080021539)) (node (lf 3020201997) (lf 12396716465226540220432) (lf 3244301) (lf 126456722931776))) (node (node (node (lf 11208302727) (lf 139654889193596) (lf 11208302727) (lf 11208302727)) (lf 170428463464470) (lf 1099004218327990436) (lf 3342667)) (node (lf 12147925139) (lf 1144019871287689390) (lf 1076488969238724782) (lf 3424627)) (node (lf 125905424130181) (lf 1925325) (lf 141304224719069) (lf 15436374118)) (node (lf 3288719399) (lf 1540282755446358086) (lf 3244315) (lf 1925187))) (node (node (lf 9731907717) (lf 12685107355) (lf 1108016365720846502) (lf 3473751)) (node (lf 101165137297544) (lf 9445602264933595545776) (lf 679987) (lf 3309947)) (node (lf 1035923583015338118) (lf 14832771277) (lf 14093884496544365527102) (lf 1597608)) (node (lf 12819226767) (lf 53332555767885) (lf 3326247) (lf 1925204)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449632) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 434227) (lf 139652943790286) (lf 3506487)) (node (lf 9731956871) (lf 16980091067) (lf 62129722662989) (lf 3514795)) (node (lf 122056126677134) (lf 15369609413) (lf 138554908639412) (lf 13087408144)) (node (lf 1433773) (lf 14966972615) (lf 3318163) (lf 12080472116))) (node (node (node (lf 10000343173) (lf 1925232) (lf 10000343173) (lf 10000343173)) (lf 1387141674136010772) (lf 55531981545509) (lf 3260741)) (node (lf 3422724115) (lf 8523358271) (lf 69826572574823) (lf 3342701)) (node (lf 1351717) (lf 114362498449544) (lf 16980599003) (lf 548899)) (node (lf 90673421238059478307602444) (lf 6107603027) (lf 3391763) (lf 12885884992))) (node (node (lf 11208417415) (lf 106115288703145) (lf 61029942616135) (lf 3457359)) (node (lf 12147925125) (lf 35738356162593) (lf 62129856946225) (lf 3252619)) (node (lf 6641602578041397330052) (lf 1925339) (lf 9445872513900345131228) (lf 1925283)) (node (lf 3154436111) (lf 1794139) (lf 3178785) (lf 1597552))) (node (node (lf 11342585993) (lf 1548349) (lf 62129454243941) (lf 3391835)) (node (lf 1532059) (lf 1153027620096901296) (lf 2007267) (lf 3416479)) (node (lf 97318121824393) (lf 15906611405) (lf 9445881521099734106302) (lf 15302197348)) (node (lf 35737416622097) (lf 12839492374438441861196) (lf 3260715) (lf 17046683732)))) (node (node (node (node (lf 1335431) (lf 15772450916) (lf 1335431) (lf 1335431)) (lf 417811) (lf 53332555735073) (lf 3326269)) (node (lf 13892706439) (lf 12953559213) (lf 62129722466349) (lf 3342691)) (node (lf 53330676293649) (lf 56630687948871) (lf 3080313) (lf 125353990062096)) (node (lf 1925295) (lf 16040714383) (lf 3449251) (lf 138550545711156))) (node (node (node (lf 11074183301) (lf 16913358972) (lf 11074183301) (lf 11074183301)) (lf 9002857885867424759956) (lf 13134568226422340206660) (lf 3227975)) (node (lf 10403111059) (lf 11732696719620923932718) (lf 69826572574767) (lf 3375473)) (node (lf 10773132750418740527108) (lf 745551) (lf 2072701) (lf 1335380)) (node (lf 15906250925) (lf 14698569875) (lf 3227925) (lf 1597524))) (node (node (lf 145136138895364) (lf 105565532881064) (lf 56631493189671) (lf 3391829)) (node (lf 5838659591) (lf 1441187619047604256) (lf 13577312605488510795824) (lf 3449251)) (node (lf 6912598055) (lf 6241787981) (lf 9335178535360133824700) (lf 1335416)) (node (lf 91277957943850287122137102) (lf 104576584825608357357961242) (lf 3178789) (lf 16913031292))) (node (node (lf 1155085) (lf 35738221977645) (lf 1621361843598311524) (lf 3342685)) (node (lf 14832328853) (lf 680003) (lf 2023651) (lf 3359103)) (node (lf 6789194545579406164104) (lf 1695823) (lf 9408965512754617893054) (lf 1376368)) (node (lf 62126769446957) (lf 1826911) (lf 3457325) (lf 876630)))) (node (node (node (node (lf 873787397950718084) (lf 139653278580836) (lf 873787397950718084) (lf 873787397950718084)) (lf 837768498751226002) (lf 1585320401323032608) (lf 3375425)) (node (lf 82209907429028706310520840) (lf 139100905971885) (lf 110016382146554406048989228) (lf 3457381)) (node (lf 303139) (lf 12027736546106338197510) (lf 8523849851) (lf 138548129792016)) (node (lf 3288703013) (lf 62128917192781) (lf 3383707) (lf 12885590080))) (node (node (node (lf 2617368583) (lf 16912449648) (lf 2617368583) (lf 2617368583)) (lf 4228276247) (lf 13134568226422339960868) (lf 3195211)) (node (lf 46732801122309) (lf 140200686117039) (lf 110621361574202983892762670) (lf 3506545)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 1711436586065690716) (lf 1335392)) (node (lf 15906349229) (lf 1531274456545771540) (lf 3211543) (lf 1597536))) (node (node (lf 1122439) (lf 8254890043) (lf 13208337187768711561254) (lf 3539285)) (node (lf 1237141) (lf 106115691389105) (lf 1007699) (lf 3162491)) (node (lf 127005338443943) (lf 5167947789) (lf 1720444884832075870) (lf 17046986878)) (node (lf 16040468655) (lf 1810525) (lf 3326245) (lf 786516))) (node (node (lf 11611021453) (lf 11658630518499585720364) (lf 876643) (lf 3293535)) (node (lf 120958896783508) (lf 1728707) (lf 2056371) (lf 3473791)) (node (lf 828759099802173576) (lf 6375989319) (lf 17249042624) (lf 105565196386356)) (node (lf 97318524493969) (lf 69825498701911) (lf 3424565) (lf 16912449622))))) (node (node (node (node (node (lf 548869) (lf 1925216) (lf 548869) (lf 548869)) (lf 106114751733905) (lf 12913288357932669026382) (lf 3408183)) (node (lf 918828891648401540) (lf 139101174472891) (lf 2056427) (lf 3440993)) (node (lf 12819062927) (lf 55531042021381) (lf 16980549861) (lf 11275468816)) (node (lf 876591) (lf 100949364644900102929432590) (lf 3252619) (lf 12080382004))) (node (node (node (lf 4630683653) (lf 138553901154406) (lf 4630683653) (lf 4630683653)) (lf 1387141674136125460) (lf 1876069) (lf 3547567)) (node (lf 936845489248256136) (lf 4362592315) (lf 1067481769849749676) (lf 3342697)) (node (lf 1368227) (lf 1630405) (lf 8255135803) (lf 12080930868)) (node (lf 7315234853) (lf 14027448465) (lf 3211535) (lf 12885778496))) (node (node (lf 10134610055) (lf 170427658059798) (lf 9003074083391570215076) (lf 3391821)) (node (lf 12147925139) (lf 1581121) (lf 1144045712696787118) (lf 3473779)) (node (lf 99517413499013) (lf 1695939) (lf 141304224719037) (lf 876579)) (node (lf 4228259887) (lf 1540282755446358038) (lf 3277083) (lf 1597547))) (node (node (lf 11342520453) (lf 12819325083) (lf 1071983720075411622) (lf 3490135)) (node (lf 155035032051730) (lf 1153027620231151800) (lf 1666398938913718322) (lf 3342715)) (node (lf 97318121824421) (lf 15906513101) (lf 141304358887647) (lf 1376340)) (node (lf 16040452239) (lf 68725987057749) (lf 3162411) (lf 917588)))) (node (node (node (node (lf 1106053) (lf 17046683744) (lf 1106053) (lf 1106053)) (lf 3959857203) (lf 53332690051153) (lf 3522871)) (node (lf 11745239183) (lf 106115557138605) (lf 62129722662957) (lf 3539297)) (node (lf 122058542629014) (lf 15369543813) (lf 17114783975) (lf 9664364560)) (node (lf 1532077) (lf 13893165199) (lf 3326211) (lf 15772057652))) (node (node (node (lf 11074084997) (lf 983147) (lf 11074084997) (lf 11074084997)) (lf 99517816152213) (lf 59930430971973) (lf 3293509)) (node (lf 5570207763) (lf 69823350956079) (lf 62129856897103) (lf 3211631)) (node (lf 29140078338053) (lf 647245) (lf 16980598971) (lf 1597475)) (node (lf 11879686309) (lf 5704933395) (lf 3490067) (lf 138551351017536))) (node (node (lf 13355901063) (lf 12953526453) (lf 57731273252903) (lf 3178833)) (node (lf 12147925125) (lf 35738221944865) (lf 62129722695761) (lf 3375481)) (node (lf 8412490009117514285188) (lf 1053962173398220994) (lf 9445872513900345131196) (lf 917539)) (node (lf 7449468967) (lf 6376104027) (lf 3211553) (lf 983107))) (node (node (lf 1187977) (lf 35738222026805) (lf 66527500755045) (lf 3440987)) (node (lf 1794203) (lf 1597507) (lf 2007251) (lf 3441021)) (node (lf 101716705222821) (lf 14832738445) (lf 9445881521099733975230) (lf 15436415078)) (node (lf 62126769446959) (lf 16980353243) (lf 3309867) (lf 786518)))) (node (node (node (node (lf 1597575) (lf 15301738596) (lf 1597575) (lf 1597575)) (lf 12550840499) (lf 1585320401457348688) (lf 3211583)) (node (lf 13892968591) (lf 139101174472877) (lf 68726792429645) (lf 3375461)) (node (lf 158333969637392) (lf 47834057990151) (lf 25233924200) (lf 15771762704)) (node (lf 1925307) (lf 8781650092566125265038) (lf 3482023) (lf 139650057355316))) (node (node (node (lf 13221798021) (lf 17046683755) (lf 13221798021) (lf 13221798021)) (lf 9002839869819446395028) (lf 13134568226422340206628) (lf 3293511)) (node (lf 12013756563) (lf 12953575611) (lf 69826438291535) (lf 3408241)) (node (lf 10773348923200854310916) (lf 876623) (lf 68727732019293) (lf 704547)) (node (lf 12684992677) (lf 119860928987282) (lf 3277077) (lf 704579))) (node (node (lf 9731907719) (lf 1531963) (lf 61029808136231) (lf 3424597)) (node (lf 1252047976952643590) (lf 1441187618913386528) (lf 13577312605488242360368) (lf 3473785)) (node (lf 6912532487) (lf 7315529805) (lf 9445872510601273245884) (lf 16912449571)) (node (lf 11879702695) (lf 14967087323) (lf 3227941) (lf 17046683715))) (node (node (lf 1206988890464952324) (lf 68723839311925) (lf 1925227) (lf 3162463)) (node (lf 12684845197) (lf 811075) (lf 2023635) (lf 3383707)) (node (lf 828759099802173604) (lf 5436465223) (lf 141304359002305) (lf 1376376)) (node (lf 62125695672337) (lf 53332690034775) (lf 3457327) (lf 1925206)))) (node (node (node (node (lf 1089541) (lf 15435915366) (lf 1089541) (lf 1089541)) (lf 1482805) (lf 1859683) (lf 3408193)) (node (lf 82209907429036952849072140) (lf 16980091061) (lf 110016824881924623630434348) (lf 3359079)) (node (lf 319523) (lf 15503843527) (lf 8389615707) (lf 139647641436176)) (node (lf 4094042157) (lf 53331750395921) (lf 3178761) (lf 12885606464))) (node (node (node (lf 2617434119) (lf 17046683760) (lf 2617434119) (lf 2617434119)) (lf 3422871575) (lf 1099008066820260036) (lf 3244363)) (node (lf 1243022085866012676) (lf 17114341567) (lf 140203773452495) (lf 3539313)) (node (lf 125905692598437) (lf 1695949) (lf 1711436586065690684) (lf 15301640227)) (node (lf 15906218125) (lf 1531270608053633044) (lf 3277079) (lf 15302418532))) (node (node (lf 11342520455) (lf 4228341787) (lf 13208364209916567142438) (lf 3359063)) (node (lf 12416376969) (lf 141300197744817) (lf 1007667) (lf 3187075)) (node (lf 127004935774343) (lf 7315628109) (lf 1720444884832075838) (lf 12080971828)) (node (lf 12819226791) (lf 53332555817045) (lf 3211559) (lf 15301640276))) (node (node (lf 13758505101) (lf 11658900736126696767532) (lf 1007723) (lf 3318163)) (node (lf 120958896783500) (lf 1859779) (lf 1859795) (lf 3506559)) (node (lf 828759099802157192) (lf 7449731143) (lf 3162371) (lf 12080144436)) (node (lf 106114751783057) (lf 69825498701903) (lf 3473717) (lf 17046683734))))) (node (node (node (node (node (lf 155655) (lf 917600) (lf 155655) (lf 155655)) (lf 864788446912544912) (lf 17114587355) (lf 3424567)) (node (lf 1171471) (lf 12685107381) (lf 1941613) (lf 3473761)) (node (lf 14966546575) (lf 11953868503918561476612) (lf 16980549813) (lf 98965710602256)) (node (lf 483363) (lf 16040730831) (lf 3260675) (lf 125356405981236))) (node (node (node (lf 4630814725) (lf 139653412798566) (lf 4630814725) (lf 4630814725)) (lf 1387137825643986964) (lf 59930162520133) (lf 3178821)) (node (lf 936845489248239752) (lf 69823350956091) (lf 1135037413930401964) (lf 3178861)) (node (lf 1466531) (lf 1712327) (lf 114248139091603012690067514) (lf 12885426211)) (node (lf 4094009357) (lf 14027432081) (lf 3408145) (lf 15772155968))) (node (node (lf 11208351879) (lf 170428463366166) (lf 1099008066820014244) (lf 3457357)) (node (lf 1220741) (lf 35738356260913) (lf 62129856946281) (lf 3506547)) (node (lf 125906229502117) (lf 1925327) (lf 141304224653533) (lf 1925155)) (node (lf 7449485359) (lf 1540278906820018198) (lf 3293467) (lf 1925315))) (node (node (lf 1122437) (lf 12550824091) (lf 1108012517094375590) (lf 3539287)) (node (lf 155037179789339) (lf 1153027620231151792) (lf 2023669) (lf 3375485)) (node (lf 101716168335525) (lf 14832738501) (lf 141304358756543) (lf 1376342)) (node (lf 8781505959783715618958) (lf 68725987057741) (lf 3195179) (lf 983124)))) (node (node (node (node (lf 1335429) (lf 126459138850916) (lf 1335429) (lf 1335429)) (lf 3557187603) (lf 53332690051105) (lf 3178813)) (node (lf 13892722831) (lf 12953559221) (lf 68727060930637) (lf 3162467)) (node (lf 122058542629006) (lf 1026932878448541828) (lf 25233924200) (lf 9664380944)) (node (lf 1925293) (lf 16040845519) (lf 3350935) (lf 12080513076))) (node (node (node (lf 11074117765) (lf 1925240) (lf 11074117765) (lf 11074117765)) (lf 6936804533563976614036) (lf 57731139018789) (lf 3342661)) (node (lf 82814444134824463330082835) (lf 8523341883) (lf 62129856897071) (lf 3285391)) (node (lf 55528894341157) (lf 745549) (lf 17114816731) (lf 1335363)) (node (lf 12685025453) (lf 6107619411) (lf 3522835) (lf 139650862661696))) (node (node (lf 13356032135) (lf 12416622761) (lf 61029808365639) (lf 3342673)) (node (lf 1237015) (lf 1441187619047702576) (lf 13577312605488510992464) (lf 3408249)) (node (lf 8412526040113556504708) (lf 1679437) (lf 9445872513900345000124) (lf 1335408)) (node (lf 4228243471) (lf 8255152219) (lf 3244321) (lf 1597560))) (node (node (lf 11342585993) (lf 68723839311931) (lf 66528037642343) (lf 3244381)) (node (lf 10403094669) (lf 565315) (lf 2007219) (lf 3506557)) (node (lf 97318121808009) (lf 15906480269) (lf 9445881521099197104318) (lf 1376363)) (node (lf 62125695688721) (lf 16980353229) (lf 3326251) (lf 15301640278)))) (node (node (node (node (lf 1335443) (lf 15301804132) (lf 1335443) (lf 1335443)) (lf 12148170899) (lf 1585320401457348640) (lf 3277119)) (node (lf 927837190414786694) (lf 16980123837) (lf 68726792429613) (lf 3391845)) (node (lf 158336117121040) (lf 56630687883271) (lf 25233924200) (lf 9664593936)) (node (lf 1053944579064430754) (lf 1712209) (lf 3514795) (lf 12885450816))) (node (node (node (lf 7231862348606289805445) (lf 17047576702) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 9002857884217955877012) (lf 13134550210374361710628) (lf 3342663)) (node (lf 1220629) (lf 140200686117051) (lf 69826438291503) (lf 3457393)) (node (lf 10773348927598900822020) (lf 745539) (lf 68727732019261) (lf 1335382)) (node (lf 15906218149) (lf 51132995510293) (lf 3293461) (lf 1597526))) (node (node (lf 9731907719) (lf 4228358203) (lf 13208364209916567371846) (lf 3473749)) (node (lf 1237139) (lf 106115691421873) (lf 13577312604388730732592) (lf 3506553)) (node (lf 10847144907794593103878) (lf 6241755205) (lf 2089087) (lf 16912769148)) (node (lf 12819243183) (lf 14832853147) (lf 3260709) (lf 17047249022))) (node (node (lf 1207006482650996740) (lf 68723839311917) (lf 893035) (lf 3211615)) (node (lf 103364428988556) (lf 1614019) (lf 2023603) (lf 3408255)) (node (lf 792726454291169416) (lf 6376005711) (lf 17249059068) (lf 16912810108)) (node (lf 62126769446929) (lf 69825498701915) (lf 3375413) (lf 917590)))) (node (node (node (node (lf 4630585349) (lf 15772467302) (lf 4630585349) (lf 4630585349)) (lf 33538661834773) (lf 6913040483) (lf 3440961)) (node (lf 114910844559501) (lf 16980091053) (lf 110016824868412175078228012) (lf 3424615)) (node (lf 417827) (lf 13893165191) (lf 8389615675) (lf 1376291)) (node (lf 7315267629) (lf 62128917192721) (lf 3211529) (lf 12885688384))) (node (node (node (lf 4764917767) (lf 16912449656) (lf 4764917767) (lf 4764917767)) (lf 4228177943) (lf 1099008066820260004) (lf 3260747)) (node (lf 1243039678052057092) (lf 17114325179) (lf 140203773452463) (lf 3359091)) (node (lf 99517145063557) (lf 1679555) (lf 1711436586065559612) (lf 15302156388)) (node (lf 8707709976289488437388) (lf 1531274456545656852) (lf 3293463) (lf 15436636262))) (node (node (lf 9731907717) (lf 8254906427) (lf 135805189808295) (lf 3408215)) (node (lf 1515671) (lf 141300197728433) (lf 811091) (lf 3219847)) (node (lf 783718705347707014) (lf 6241755149) (lf 1720444884831944766) (lf 12886278208)) (node (lf 11745419407) (lf 68725987057755) (lf 3227943) (lf 15435874388))) (node (node (lf 11610988677) (lf 11658900734477227950124) (lf 1941739) (lf 3342687)) (node (lf 120958896734348) (lf 1613893) (lf 1859763) (lf 3539327)) (node (lf 385069) (lf 5302181903) (lf 3187075) (lf 13087703092)) (node (lf 106114751766697) (lf 69825364451415) (lf 3506485) (lf 15301640288))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0a293c47d0a4d 0x8e2422c31307f2 0x4fc117c22f09de 0x146c2af44ef819a) (w 0x21261d483c4908f 0x212e29d84db0771 0xade15b82bb032d 0x1a5a15dc4db0abd)) (q (w 0xda4042484d8dd6 0x15542748550909f 0xa3c12682328aa3 0x214637a865c8aab) (w 0x1ba2429c6f50c05 0x215e34188558dd6 0x110622084eb088d 0x15f42bf85d30269))) (q (q (w 0x79404b44478016 0x13dc27f846290b3 0x2176255855c90b7 0x182c2af84dd0485) (w 0x19942c985970df2 0x138c1e2485f8cc2 0x218e105824290c3 0x1bca432c3a90775)) (q (w 0x21a637388678dea 0x21ae07480c501ed 0x21b606b80d90035 0x133c29d88550d69) (w 0x7760ee816290df 0x21c6127824d0ebd 0xad615a82b9032d 0x1b3215cc41f08ad)))) (q (q (q (w 0x144c439c6f30dea 0x14a42ba854e90eb 0x21e637a865090ef 0x1afc272487b8cba) (w 0x1bac30e46bf8b36 0x21fe36f863a90fb 0x22063d582510ee9 0x21da441c2bd0211)) (q (w 0x1a02442c2910a0e 0x222637988878dea 0x65a445c24f0ee9 0x11bc26a488d8582) (w 0x165c3448418911f 0xaf42b648918c42 0x21042ba87aa9127 0x1ae43314895907e))) (q (q (w 0x1bac32948978d42 0x144a44dc6831133 0x1a1444ec5930da2 0x221e443865c913f) (w 0x194c2c886830835 0x1a2634586889143 0x146c2ad46218c42 0x2296377853e9147)) (q (w 0x89a453c6d30ca9 0x22a632c85970bfe 0xf0c455c4db0ab5 0x22be3678512915b) (w 0x22ce32988b18b22 0x5f245ac3a9077a 0x1e4245bc1ff0272 0x14a42a648b99116))))) (q (q (q (q (w 0x22f644882d49177 0x4e40a08813032d 0xaac2af48bf8246 0x187a461c51b1183) (w 0x231e16988c5913a 0x186a464c46d0ffd 0x13dc11948cb90a6 0x233e0ff8196919b)) (q (w 0x89c458c8b10bf1 0x72c12048d18416 0x82c11341cb839e 0xf6c243855291a7) (w 0x162e2c585be91ab 0x1d722dfc1510481 0x235e438877b04a2 0xcec2f6867d0c81))) (q (q (w 0x85c11948d98312 0xdfc1c188ac91b7 0x22b609c822e8707 0x17ba46ec2bd05d1) (w 0x1b3a2f7c1890b1e 0xb8a46fc5f90dd6 0xb8e1488139056e 0x1582470c0c90f01)) (q (w 0x6b40cb48e38956 0x239e37585f891cb 0x1f3e3a987cf0035 0x23a632c868b0bfd) (w 0x23ae10588a90779 0x23b634d86b90cad 0x1962450c8a1077d 0x4940bc48ef8d16)))) (q (q (q (w 0x1b4c36848f18246 0x187e288861f11e7 0x226436748f585a6 0x23e615588c691ef) (w 0x157a34ec6f50d39 0x138c1de48fb8a42 0x17b62f6818891fb 0x1b5247fc15d02f5)) (q (w 0x223c35b85110b2a 0x240647b850e8b2b 0x21b2481c2bb0789 0x21b2482c7370f6e) (w 0xb42436c7b30e66 0x1b4c37648cb9196 0x90442986e6920f 0x242628d82ab0a7e))) (q (q (w 0x902485c2ab0481 0x1ba2465c2ab1196 0x21fc356487d90fa 0x1982486c4b90676) (w 0x14a42b4490f8da6 0x1be436986069223 0x244e2af82410c0f 0x17a448ac6cb0b05)) (q (w 0x6dc25349178016 0x65a48cc43d0886 0x18f2144c2890536 0x245619d800b122a) (w 0x88a48dc8570a7d 0x1b2c31e491d8416 0x24861fd83c2923f 0x10f2030c06102f9)))))) (q (q (q (q (q (w 0x82c12049238942 0xa2c14f8196924b 0x24a60a0843e924f 0x44408582650585) (w 0x16362c7858c84cb 0x1a5c1dc84df0865 0x10522c7c5910ca6 0xbfc21e46978d12)) (q (w 0x1a2c332492b8772 0x236a497c60b125b 0x146c29d48db818a 0x24ce15589249263) (w 0x106a49ac51b0a7d 0xea41e1485790ae 0x166c3018924926f 0x180e48d84168b37))) (q (q (w 0x65a2cdc59b0c35 0x24bc122491b8a62 0x24ee265853c9273 0xbac17482930569) (w 0x24fe45386ec927b 0x196429f84db0775 0x17fc2c985970dda 0x160c00545978bf6)) (q (w 0x19541dd45838b0a 0x89437684e30b26 0x24822c2c5970a7e 0x164e1d483bb10f6) (w 0x1ac22fdc0eb0219 0xd6429d45ff8bde 0x196605b83be8cab 0x65a306c5990c19)))) (q (q (q (w 0x1664300494182b6 0x245e48b81888c03 0x250e26e85970449 0xeea2f4c5e90311) (w 0x251629d893f927e 0x251e1dd84db0a75 0x10ca4a4c6510dce 0x18f419d494b89b2)) (q (w 0x253614081968c7b 0xa1e14c8287032d 0x14fa14cc87d0a81 0x194c37483b909b6) (w 0x1ae435b46538b22 0x106c26b86870d6f 0x101c07683d88d0f 0x166435e43d98a5e))) (q (q (w 0x86a297c62309ae 0x137446040b5816a 0x166603c80fe8437 0x10fa35ec0eb04d1) (w 0x13742af494f8946 0x254e1f183b892a3 0x15f62bf857d0015 0x7a42bfc26b05c1)) (q (w 0x24e649c83c692ab 0x15ca48dc4851235 0xbfc1dc4957880e 0x256e294856a92b3) (w 0x9124aec3a91241 0x138c1e3495f8416 0x89426e853e92c3 0x16462c885f90dd2))))) (q (q (q (q (w 0x10622e0c6dd0b81 0x4422fcc3c9110e 0xfec3bc46e9819e 0xafc2b949638ece) (w 0x259e310841a92cb 0x38a02fc05f0145 0x2dc1dd4969819e 0x25b6244853a92d7)) (q (w 0x139425c81210bfd 0x9c410f837903a2 0x211c23b81a90992 0x14ec29f84150ab6) (w 0x1b9c34086f90d8e 0x199437a86d30d16 0x25742c9865d0cc2 0xfec1f2851b0752))) (q (q (w 0x124413c853c843f 0xcec43f86768b27 0x17e03c805e8bff 0x2592131c2630541) (w 0x77c04b42a18a62 0x92449783c683bf 0x1bd432e89368493 0x1986377896c8cbb)) (q (w 0x158a363c28d1299 0x115a2b1c45709b2 0x6b4118487f89be 0x25360d9854d09f6) (w 0x2924b2c095021d 0x12ac2ad496f811a 0x25ce03d80fe92e3 0x21ee424887b0775)))) (q (q (q (w 0x25d614888330d8d 0x65a4bbc0b70465 0x14fa4bcc2830526 0x4ac117493f927e) (w 0x12d425b88d892f7 0x25fe26f845a92fb 0x138434586a308b5 0x136422b46658cca)) (q (w 0xf1c33282488d47 0x1a6636986988ccb 0x1bca476c8ed0865 0x1ae435046f390f2) (w 0x21e6244853c8d43 0x8ba34dc6b90d35 0x241c36849818192 0xf1a483c53f0da3))) (q (q (w 0x2144366497f92fe 0x21ce439850e9307 0x261628789830789 0x21cc42349878752) (w 0xac016822e9313 0xb607580fa8057 0x23de28788f70775 0x262e3ef83a90fe1)) (q (w 0x8e410a81d711c9 0x8c20ebc2eb0466 0x119a11cc4eb09fe 0x8e421f48e58a1a) (w 0x13ac27f8234931b 0x16362c6800a931f 0x4424c8c50d08c5 0x22c0524993811a))))))) (q (q (q (q (q (q (w 0x265e20f8458932b 0x25ea4ccc4ab09a1 0x12a42b9497b84d6 0x188e31286229337) (w 0xe524cec41f08b5 0xad41744395811e 0x1a7e369869e933f 0x268614a8285032d)) (q (w 0x15b243dc3a910f5 0x137428c82430546 0xcec48f86289347 0x122424786298612) (w 0x65c15f856c923f 0x11fc2a649a59236 0xb9411981d709f6 0x13c42b841d78522))) (q (q (w 0xe4c42c456f8ade 0xc6018884e8ae3 0xc8a0efc04703bd 0x1204261432385f2) (w 0xbee17d83b48987 0x57a187c2f7061d 0x4940b1415f824a 0x586092816082c7)) (q (w 0x12921dac4810989 0x11fc25344a588fe 0x536091814c894f 0x53a0a5c1230295) (w 0x4940ee414f8246 0x2d613380b483bb 0x127a133c0c90aa9 0x11dc24e449f88ee)))) (q (q (q (w 0x126e23b849a893b 0xc220abc11d02ad 0xbc418c430985de 0xc6e178831a8633) (w 0xc1a099c11b0265 0x11e425d430785de 0x12e623c84b88977 0x4d2210c47b0841)) (q (w 0x46c09b41358236 0x131602e88fe826f 0x253a2aac24b116d 0xa6c4a6484f8a0a) (w 0xe0e20083828537 0x25f242cc477123d 0x48c17148b788f2 0x111e08d844685c7))) (q (q (w 0x2a2c4c5890015 0x161c00545818b02 0x161e2d580ae8017 0x2ba2d5c5ad015d) (w 0x17940c440af8b5e 0x16be2f381888b5b 0x6aa0c4c5eb0311 0x17cc0d545e58be2)) (q (w 0x74e2fa81d28357 0xcea2f3c6390675 0x18fc19d45eb8c76 0x17ce320833a8be3) (w 0xd8219dc6430675 0x191c1b045f58c8a 0x18e6324838486c3 0xf4a1c2c64b0709))))) (q (q (q (q (w 0x19ac1e9463b8cd2 0xf4e33683d28c7f 0x1082320c6930841 0x1a3c21046438d22) (w 0x191636084e48843 0x1392323c6c309c9 0x1b1427246498d92 0x192e370852689cb)) (q (w 0x149a334c6e50a4d 0x1b6c293466b8dc6 0x18e637a86388a4f 0x161a31dc6f50c75) (w 0x1bac2f245878dd6 0x17d637585f48bcb 0x191231fc6eb0c7d 0x1ae40d546458dd6))) (q (q (w 0x74e35c81d28357 0xe121b0c6b906c1 0x1b4c32343858d72 0x16ae34585aa8c8f) (w 0x2ba2d4c6250b51 0x1b7433a40af8c4a 0x16b636e85ac8c4b 0x10822f3c6dd0bcd)) (q (w 0x1b7429344218dba 0x160636f85808a4f 0x17aa2d7c6df0b5d 0x1b2c2d945eb8dbe) (w 0x175636585d48b67 0x18ca2efc6cb0bbd 0x1abc2eb46338d96 0x18ae357862a8baf)))) (q (q (q (w 0x622005c6af0015 0x1abc2f841898d5e 0x16de33e85b68be3 0x18b22e3c67d0b8d) (w 0x19f431a462d8cfa 0x19b633e867a8c6b 0x17ca2c4c67d0b11 0x18642ed45f38cfa)) (q (w 0x172630c85c88bb7 0x16e22f1c6190bc5 0x186430945b98c32 0x174630c85d08c27) (w 0x6a30cc7c70035 0xbdc00d4345868a 0x19d6396801a85ef 0x6a33dc7c50035))) (q (q (w 0xbe400d42ed85da 0xbf617e801a85f3 0x6a19fc33f0035 0x1d8c00d43498692) (w 0x1a2e3de801a8cfb 0x6a347c7b30035 0x1f4c00d46918f32 0x1abe3eb801a8d27)) (q (w 0x6a35cc7cb0035 0x1efc00d46c18f6e 0x1b163dd801a8d87 0x6a364c77f0035) (w 0x641a6401b8e16 0x46008834c8033 0x186200ac0150699 0x49c05a434d8e96)))))) (q (q (q (q (q (w 0x186608c8674816b 0xbb233ac7490cf5 0x4a417e42ed8e5e 0x1906090864085fb) (w 0x1082321c1210c85 0x1c8433e44218242 0x19f639f868a8cf7 0x1a42345c7330d1d)) (q (w 0x1d5c349468f8e52 0x1a4e3ad86ae8d23 0x1b02357c74f0d71 0x1d0c36146b98e6e) (w 0x1b0e39d86c48d83 0x6a362c7250d91 0x141c14d401b8e06 0x1b2617788588537))) (q (q (w 0x1112171c24b05c5 0xb52365c541090e 0x643e7461f8c3e 0x1b4e4178011002a) (w 0x53a36dc60d0485 0x5742628179035a 0x144446f8224835b 0x85c11a46dd8416)) (q (w 0x7dc47a46df8282 0x1e3c23887868dc3 0x206c238883c8dc7 0x1bae238883a8dcb) (w 0x11c43f246f59032 0x11c441047038fba 0x217c424470b88da 0x1d2e01982308e5b)))) (q (q (q (w 0x14ea3b1c627060d 0x213442a843509b2 0xeb41d589148eff 0xdac0db84a48f33) (w 0x13dc2a6854f0462 0x23f411247b389e2 0x16123dbc8e71132 0x14a42b645859286)) (q (w 0x1ef625484d08f77 0x7f610181fd032d 0xcea101c3f711f5 0x135a3dfc3990736) (w 0x1af23e2c41b11aa 0x1f2e29687c7842a 0x1f4e23b847909a1 0x1f5e2f986a9093d))) (q (q (w 0xfdc1018889082d 0x84c12143f787ba 0x216621386449043 0x1912444c3dd0771) (w 0xdac25248d58856 0x5400c868e91bf 0x137412048f58022 0x4400a869291f7)) (q (w 0x18c05348fd906e 0x15c4ca48ff80f2 0x441d280a6922b 0x106a031c07900c6) (w 0xe04267491f8736 0x11f429e88309287 0x183c13d494d88ee 0x183e12d85ad04f7))))) (q (q (q (q (w 0x253e24483e50efd 0x9ea4bec51d0f7d 0x62430b49958bce 0x183a30bc2570566) (w 0x183e2a0853b08fa 0x14fa4d3c47d0a75 0x24543e749a98a3e 0x71c2ae491591fe)) (q (w 0xbbc1dc49ab838a 0x1a9c24e49ad85e6 0x26aa353c4770bce 0x23ee0e281c311f6) (w 0x26be1d185e70c99 0xa224d8c47b0869 0x26ce092848103c2 0x26d60e281c3048d))) (q (q (w 0x19124d3c477134d 0x6742a049b7883e 0x26ee180858e9373 0x9bc4d449bd892a) (w 0x26fe01f845a9353 0x10d44e0c69b0da9 0x1e624e1c41f0a2a 0x26b41dd83bf0602)) (q (w 0xdec1c08456938b 0x26fe01e89be938f 0x2726199832f0745 0x272e23e84790ab5) (w 0xa9e15385230abd 0x20c43d288851069 0x20f42ba87a8939b 0xd7421949cf9076)))) (q (q (q (w 0x274e20f89be93a3 0x1afa4d8c4771361 0x14f229ac5350852 0xd417b494b9296) (w 0x6400a867c93ab 0x67c4dc49d78022 0x276628387e89373 0x25d6148875712e9)) (q (w 0x23d24eac12313a9 0xd542c748f58f4e 0x11ec21949db86a2 0x148c2ae49dd88ee) (w 0x27861b3803693bf 0x212e1a883551095 0x278e2f986a90935 0x245a4f2c6b10971))) (q (q (w 0x5435c49e784ee 0x27a63fa80190022 0xee24f5c4f90ae5 0xfb436949ed8756) (w 0x14b42a949ef87de 0x219c10d824293e3 0xd3c369421b90a6 0xee4216853a93e7)) (q (w 0x27524fac89910aa 0x13e423149f7802a 0xeae1d5888893f3 0x222641b801911f9) (w 0x105a47ec6ff0ac1 0x122426b46218c42 0x27f61f2841693f7 0x20da1cec39d0835)))))))) (q (q (q (q (q (q (q (w 0x8c22b4c4850ad2 0x15a24ffc1270246 0x13ec11a45698902 0x280e147822e9403) (w 0x20ac00c80150d5d 0x186c4298242940b 0x124414c82d4940f 0xaac10d429984ee)) (q (w 0x105c44d83ba8437 0x1d2e3a582329413 0x282505c89912a5 0xe1c1da4a0d8116) (w 0x227e44f841a870f 0x1ec2507c08f0da5 0x4ac0bb4a11935a 0x271e4e384189427))) (q (q (w 0x126c184862d0d51 0xeec0d480250937 0xaa40a982408d53 0x285e0aa8244942b) (w 0xc6622b81550631 0x28661bc837508ad 0x5440bd49c7938e 0x287609f817c9437)) (q (w 0x143a50fc8b31359 0x14f2342c68511e6 0x11b42884a2184ea 0x289614882329447) (w 0x25a513c0c90465 0x28a6086810b03c6 0x75a47bc3a911ed 0xbec28141d78a0e)))) (q (q (q (w 0x28b6244894a9457 0x28be34088510789 0x105a516c2751459 0x11c43b94a2f945e) (w 0x15d44ad476b8ed6 0x28ce1cf84d69463 0x1a1e0fb839f0d0d 0x28ba51ac2170cf5)) (q (w 0x1a1420d4a3787b6 0x180c26d8a2e9473 0x27d628d89f49477 0xcaa51ec98f0885) (w 0x189c1844a3f872e 0x215c2a04a418afa 0x290e237877290af 0x148c46c4a458eda))) (q (q (w 0x15842af837d0966 0x291e42888670786 0x15b2524c0970221 0x11c43424a4b8582) (w 0x18e61c186388d0b 0xf2444bc89708ad 0x15bc0ed8978949b 0x293e49e82bd05ca)) (q (w 0xef2368c6d10a75 0x11ac21a4a5191da 0x26e416a4a53883e 0x21d42ae4a5584ee) (w 0x47c1204a578a36 0x260c2894a59823a 0x296e45983b89307 0x144c52ec8530d99))))) (q (q (q (q (w 0x82c530c24314bf 0x2996105822494c7 0x2752533c3e51359 0x27561178233042e) (w 0x217e1fd82ab10bd 0xbc44908a4b0fa9 0x24ec2ae4a4b85e6 0x23a4112493b859e)) (q (w 0x15bc0f2811091d3 0x29ae428892094d3 0x144a459c8b314cd 0x6243254a6d8d9a) (w 0x14444e0843294df 0x29c64c183c69383 0x143425e831d08c1 0x7cc13982d494e7))) (q (q (w 0x16c40c480bd0f92 0x8ec32285270c96 0x284449b83c7081e 0x1b34311889910a2) (w 0x22d428986d90d9e 0xaac15287b11166 0x1cac17982f10552 0xbbc00480050f82)) (q (w 0x442002c33705ea 0x65c00882c1012a 0xbb407f807f0102 0xb4407580e904d6) (w 0x103c3ea83f3019e 0x248449b83c707b6 0x188c44c88511422 0x2dc36c86cf0d9a)))) (q (q (q (w 0xbc43d888b50a26 0xbbc17987c30e5e 0x5041174005800a 0x260c4904009849e) (w 0x1219bc2f305e2 0x144a002c79701da 0x143da45278db2 0xbc41e340058f72)) (q (w 0x5942314a7585e6 0x1ec41ed8a1e94ef 0x1b7e28486de943f 0x293a53cc2970aa1) (w 0x1f443ea83f30aea 0x1ed453389210786 0x1f0c39782f10f72 0x2144367889905e6))) (q (q (w 0x1d8412887b10d9a 0x16289800514cf 0x29ee0a0824b045d 0x141429482950a99) (w 0x175409a4a7d8946 0x1b6e36d866694ff 0x892002c0050f99 0x38a540c6bf0bee)) (q (w 0x3640884a8380d6 0x2a1e1fd88c2950b 0x1f44544c8b30f61 0x1e5c19b87d50aea) (w 0x44404587089517 0xb4416a82a303ee 0x1ec4468110951b 0x22363e1872f0116)))))) (q (q (q (q (q (w 0x27415180870221 0x223438481f7118e 0x2a3413580ff00e6 0x103c05b80eb0f92) (w 0x28441de83db081a 0xf0c06783f30f62 0x16a444c885114ea 0x1b6436786cd0c46)) (q (w 0xbbc17982f10a26 0x1454583370faa 0x137453040738f9a 0x1c2615a82e0813b) (w 0x1f22039c0730f69 0x33c1f9840f151a 0x21444d68a750786 0x1b3c36686231132))) (q (q (w 0xbcc17885130db2 0x299c28947c984d6 0x65a3e4c7c90f2e 0x3ac52580ff037a) (w 0x153c1e184e707e6 0x2dc366852910a2 0xcdc45a85130faa 0x1cbc17887c90aa2)) (q (w 0x287c17782f30f86 0xcdc45987d0866f 0x143d887cd0f6a 0x574472400580e6) (w 0x1912039c3210846 0x22d43d843378416 0x143dc47c9816e 0x223606c80e2800b)))) (q (q (q (w 0x8d2459c0cf0219 0x21d44604a118282 0x231416a4a4b8a36 0x29860de84a6918b) (w 0xef2533c4230885 0xaac1674a8b91d2 0x82c1558242951b 0x2a460dd84a6951f)) (q (w 0x23f2549c2750445 0x4ac22048fd8c1a 0x287e50f87cc952b 0x1ee254bc15d02f1) (w 0x2a263e887cd1512 0x2a661f289010771 0xb0449387c901f5 0xbbc3e1872f021a))) (q (q (w 0x1f545448a1f000a 0xfcc53a80cf1242 0x1f343dc82f10786 0x144c366885105e6) (w 0x116a002c7b50f9a 0xf6c2a9445b82a2 0x287e28482348f93 0x14240a080c30469)) (q (w 0x2a26034817894eb 0x91254dc27505a1 0x64345486190c2 0x2a763f180150022) (w 0x1a2a3e3c2bf0f8d 0x245a54fc0c1018e 0x285412282a50152 0x103c48949178482))))) (q (q (q (q (w 0xaac28d88cb1212 0x24260ed83b49197 0x2a860a082150461 0x29c2467c1f9119d) (w 0x14342304a718752 0xd741e6833a9547 0xabc15888d8954b 0xd601a814a954f)) (q (w 0xe524e0c4891381 0x249c4f84395874a 0x2ec2c649f1832e 0xf943294aa98172) (w 0x98613081969557 0x281641580111409 0x14f4011858d1549 0x2ab6111853f044a))) (q (q (w 0xa6017802902e5 0x2992557c06d01c5 0x29fc2f44ab1876e 0x2ace1e8866894ff) (w 0x214411288491552 0x1b3c36686010c8a 0x113422985150db2 0x6942a04ab58752)) (q (w 0xcec2f683e9156f 0x2ec05c8aa90b12 0x180455a82250446 0xf441bd88550db2) (w 0xea453884530c8a 0x1b3442888490d9e 0x9d45374ab58a26 0x19141e88ab504e6)))) (q (q (q (w 0x1b3c53883a908a6 0x144c36688511092 0x7941c984c294df 0x9e455b822283cb) (w 0xf1a1c9c85511ce 0x183442882450082 0x130e06986d90d9a 0x2a4a55ac3750635)) (q (w 0x19aa549c11b023e 0x147435f4ab78be6 0x2aee05b88649573 0x186255ec2a3118d) (w 0x261230cc0c30196 0x1424c2c57307e6 0x1f241dc4abf8622 0x22ac1e247c98752))) (q (q (w 0x2b06127871e9157 0x912561c5010469 0x47c08e851514ba 0xa2430c89d4958b) (w 0x5e4221815b02ba 0x56c0ba46198846 0x5045508197119e 0x11bc38f87410496)) (q (w 0x1d1c08c84a30e9a 0x213a4eac2910a0e 0xa6c15a4ac7828e 0x1d1c08c82eb05ca) (w 0x92c38f4ac98522 0x297c1224acb8e4e 0x47c08e890a94bf 0x2b3e2898750959b))))))) (q (q (q (q (q (q (w 0x1cf403881410c31 0x11bc238871f0e82 0x1d4428387470232 0x1c9a30cc74d1582) (w 0x2b065608acd1592 0x10d4243829d1175 0x213428381210236 0x2b043ac86190d9e)) (q (w 0x186656786d90c1a 0x2dc1ed88650e61 0x1cd414e80090a9e 0x1c7c36788990a0e) (w 0x183456087590a52 0x186439e8acf0db2 0x121c13585528c33 0x106c26b861f07b6))) (q (q (w 0x2b060fb839f0226 0x2a0a4c6c1411319 0x1c7c56280cf0192 0x1b5435b8ac10e02) (w 0x1d4428786d70d12 0x14a42ba87270e9a 0x93c28387390c32 0x145c3a847018e3e)) (q (w 0x2b2a562c8530d9a 0x47408f8ac51216 0x233a562c7010eb2 0x1d1c08c82e10f96) (w 0x2964151871f0522 0x1b643068acd0e4e 0x1d6456287510a1e 0x1b3456747018e02)))) (q (q (q (w 0x47448587cb90a6 0x26323acc759023e 0x1c7c39e824b13aa 0xa443a6875108e2) (w 0x56c42d498d8a0e 0x2a841188197097e 0x93c0a087470232 0x50421f884f0a92)) (q (w 0x1c7c3a0873d0846 0x1d343a8846f08e2 0x1c044c687270eb2 0x156a08cc6190a0e) (w 0x219230cc51b07f6 0x2dc398870187ca 0x1d061278a828e7b 0x33c3a3c07101c5))) (q (q (w 0x47408f82450eb3 0x183438f824f10cb 0x1cf43a885130db2 0x1d5428986cf1132) (w 0x1cd439c87510232 0x14241408aa08233 0x12a426742818496 0x46454987228e7b)) (q (w 0x1d5412887268eab 0x2dc038860101c6 0x144c468871f0db2 0x1d4412280cf0236) (w 0x47c08e81190e46 0xf6c4ac47558f96 0x1c8c08d88d08f97 0x6f425249598232))))) (q (q (q (q (w 0x219438f498d86de 0xf8c1cc8ab690cb 0x61c20b8419079e 0x247a4eac7450e56) (w 0x192c2f88a9387c6 0x61c4ea83f907ea 0xb243a687450e56 0x9443938a591266)) (q (w 0x180434482230e3e 0x219428986d90dae 0x214c3aa811b023a 0x1ce4090811f0d7e) (w 0xea408c87230ea2 0x46405b89588233 0x4663a88a6d0ea2 0x88a08dc25105c9))) (q (q (w 0x7ec4b7411d9162 0x46608c8730823f 0x1cd2090c5210c89 0xbd432141198232) (w 0x190617a8640830f 0x298217ac2f50841 0x15d453e442186de 0x1c7e236899c8c87)) (q (w 0x2a92391c46d13a5 0x1424550472788ee 0x1cc61278a748e57 0xb8a39ac46d1385) (w 0x340d642e38aea 0x6b627387b2801b 0x270239cc4770fad 0x7cc14c474588e2)))) (q (q (q (w 0x119427984688533 0x11a610b873088cb 0x26f2006c05d0019 0xd4c4ed473187d2) (w 0x1d461f4884a8e9b 0x1d563ba805d0f9d 0xda61b3836901f9 0x1ece1ee83e30675)) (q (w 0x3fa3ebc01913ed 0x21962a8884b931a 0x2902458c131044d 0x214443049598232) (w 0x964120486190a6 0x204c4eb496f84ae 0x26762ba8a78931b 0x10124dec24f144d))) (q (q (w 0x10ca4e0c5eb0cee 0xf841dc44338916 0x4642c689590676 0x34410982449387) (w 0xfa432a83b893ab 0x279a4ebc8551132 0xeec1dc853f004a 0x276e08c88551132)) (q (w 0x2f24f3c1cd0975 0x27de08c857d0b62 0x1192520c24f0e8d 0x12fc2b94a59897e) (w 0x36406b86c294c3 0x82c13a88ca94eb 0x4400c801a9197 0x212200dc715002a)))))) (q (q (q (q (q (w 0xf9420a8887910e 0x34406989f694f3 0x70c0e684d494fb 0x13540cf87389543) (w 0x241c2894739899e 0x2a9613b853e920f 0xb3a4b2c2c112c9 0x6e41304a07940e)) (q (w 0x42c07c80fb03c6 0xf406a41b9821a 0x23620f1c2430482 0x10dc21a8359091a) (w 0xffc2ad42618232 0x2742ae4ac58a42 0x2b2e31b831a9593 0x4641ff840111b1))) (q (q (w 0x10641a98416959b 0x11b42c786ce959f 0x46445b4ad18a26 0x15f608c857c916f) (w 0x1602005c1190015 0x4643cc45818232 0x163608c858c8f33 0x16222c1c1190b05)) (q (w 0x4642f645898232 0x17be08c85ee8bdb 0x16b22f4c1190bd1 0x4642d745ad8232) (w 0x62608c81888b5f 0x183a4e2c1191389 0x46446c460f8232 0x185e08c861691b3)))) (q (q (q (w 0x29ba523c119148d 0x46448b4a6f8232 0x2a9e08c8aa6922f 0x2aa2556c1191559) (w 0x46453f4aa98232 0x29fe06087ce8233 0x2b4e2c485e102ad 0x4d256ac5890bd9)) (q (w 0x7c446c4ad78ba6 0x2aa419d4ad9935e 0x2b761ac849c95b7 0x2ada56fc4010ac1) (w 0x226432289c5079e 0xfd41ee8a08956f 0x4400a86c29413 0xcea570c8050032))) (q (q (w 0xfc1ba8ae38b1a 0x105401283010152 0xeec1dc83c31092 0x1bf444c890f0d12) (w 0xfec1d486f70df2 0x147424a88d895cb 0x2b9e48385410a3e 0x6f60de81bb01fd)) (q (w 0x11944a0c1251281 0x894011844695d3 0x73449244478446 0xf8455388d914ae) (w 0x2bae13c827107d2 0x27da576c2210875 0xfd431e4aef8152 0x23dc3fa4af187f2))))) (q (q (q (q (w 0x11c44154af3905e 0x2bde15e883695eb 0x11fc24285050a99 0xf942a8883295f3) (w 0x211a57dc47f07b6 0x219c15e883707f6 0x2bf6151850f0d9a 0x11840b283250881)) (q (w 0x120c23f848108c6 0x594192846495ff 0x2bfc273843f087a 0x2bfe241847f0902) (w 0x2bd657a88130ee2 0x38c10580cf0491 0x2dc0a8816b0622 0x2bcc23184610752))) (q (q (w 0x15341ed84e70fc6 0x1fd423f84850aa2 0x2012579c4810906 0x1fd4579883315fa) (w 0xb5c16d82a30ee2 0x2bce16e882f15ea 0x29da57ac31108c9 0x118253bc4830902)) (q (w 0x1204580c463009e 0x2c1627b8b038906 0x2c1e241848108c5 0x2c1c0af81651301) (w 0xb6c16b8b030326 0xc6a583caf30f1a 0x289a319c63d0c66 0xb5c16d8b0709ce)))) (q (q (q (w 0x2c14513caf30f1a 0x2c1e0e68156960b 0x8bc53b815f08c5 0x85c582834d0196) (w 0x2bcc3c68a2709ee 0xb6c24181930902 0xfec2b44a2785ae 0xd0c570898707e6)) (q (w 0x15a6417834b068e 0x2bce27384f70e95 0x32c117813f0ee1 0x1214283854c960b) (w 0x22fc3b84b0988fe 0x6540c9846d1617 0x2c3e27b8266961b 0x11b4586843f1025))) (q (q (w 0x2c36241847f105e 0x146c35f841f1615 0x1b3457b81950326 0x82411783a90a1e) (w 0xb6c58680c90466 0x20cc3fa8a27103e 0x1f8c16b82dd1612 0x5bc4b44b0b905e)) (q (w 0x324117814d0ad2 0x1f8c4c6882f08da 0x1fd458584e70a12 0xd2c1a38343031e) (w 0xb6c513881f160a 0xd320a6c2dd05ae 0xc5c56d416f81b2 0xc0457b895d0406))))))))) (q (q (q (q (q (q (q (q (w 0x2be41dc8845131a 0x20cc44c885110ce 0x2bf447b86cf0d9a 0xa8c3e184750a1e) (w 0xd1c5708afb0752 0x27a43f1834b0686 0xb741a583470686 0x1e34513881f05ae)) (q (w 0x11bc415414d829a 0x207c417814d05af 0x1a5c35d414d944e 0x15a61888a3e85b7) (w 0x153235dc2510ee1 0x15d451884e7052e 0x1214240814d08fe 0x28fe1cf8804944f))) (q (q (w 0x144436a86b709ae 0x7a451388330912 0xd2c1a382050036 0xb5c3b8882b0686) (w 0x139c5874a27905e 0x25d42ba8b0895ef 0x24a24bac1931066 0x1f8a494c48308fe)) (q (w 0x124426b4afb930e 0x9ac5708447073e 0x2bec06880d30236 0x1b6436a86010d6e) (w 0x24a43c6820b0a22 0x15bc27383f30fea 0xd2c1a383430ad6 0x120441788130f86)))) (q (q (q (w 0xf943f14929890a 0x143c36b8689082a 0xd2c1a1834715c2 0x1e3413886dc95fb) (w 0x16407189bd016e 0xd1c0c98111012e 0x1e341388222960b 0xd3400e8af3026a)) (q (w 0x84458280d701b2 0x23642ea84e709ee 0xfcc1fa8af10ae6 0x124425784ad15fa) (w 0x1adc26b888f091e 0x143c36c86d50c02 0x120441787c308ea 0x6c570839f090a))) (q (q (w 0x1fd41a1834b068e 0x6c0f4892905be 0xd0c1a58347040a 0xb5c35d87711056) (w 0x1aee513814d105e 0x20cc2ba829715f1 0x1aee51388130d76 0x6c0f48a3f0b29)) (q (w 0xd0c1a58347040a 0x1dc441582d70956 0x6e41786bb106e 0x2b2a2cac50d0ad5) (w 0x2bfc40f46bb8b1a 0x144c417488f8036 0x10fc01a843c9253 0x289e1d487e2806b))))) (q (q (q (q (w 0x38c0678a710fc5 0x5e4188814f0066 0x94410e818f08ca 0x120441787f500e2) (w 0x2c4063834c8067 0x914067810901c6 0x25c01981510416 0x9444478071001a)) (q (w 0x18340a68193040a 0x6c40f89290db2 0xce3b8821d068e 0x38a447c3b10c89) (w 0x3441e24a3f818e 0x2bce2868a309597 0xfcc18889370fc5 0x121428685731546))) (q (q (w 0xf1a57cc4830902 0x24dc1d483f30dd2 0x57c10281df0fc6 0x118c2308b030622) (w 0x12041a384830326 0x207c49486cd10a2 0x442374c14d0036 0x44257ec04d0092)) (q (w 0x8c257fc04b008e 0x2bfc0af8165051e 0x1e34126814d0326 0x57e27b84e70066) (w 0xc44570895d0fc5 0xd1c1a5815f08ca 0x2be441b84810686 0x207c49486cd10a2)))) (q (q (q (w 0x102c374814d0036 0x1204231850d0fea 0x207c241834b068e 0x1ba43fa414d8036) (w 0x6c40f814d08be 0x1e3457b8460829b 0x207c24184810066 0x29f200dc14d0036)) (q (w 0x992019c3b9004a 0x20ca0a6c04d0092 0xfec41b415f853a 0x20bc0f488f88687) (w 0x15ca1a5c01b0f4e 0xd2c41b850d157a 0x120441781e9090a 0x1d021a5c01b0f4e))) (q (q (w 0x91c3c680cf0192 0x144c36c860d124a 0x15cc23182a302a2 0x120c24084850a1a) (w 0x20dc1fd87f488bf 0xd2c089871508be 0x1dc400d87a7105e 0x22fc21f434b900a)) (q (w 0x11fc0ca81931026 0x197436641958906 0x1fd432ec5130fc6 0x20bc1a584650622) (w 0x254412046e98902 0x1b64366860d10ce 0x54447cc513117f 0xd2c41b82ab0dd2)))))) (q (q (q (q (q (w 0xd2e00d87a7105e 0x249413589810f19 0x1b64311860d059e 0xa8c0a881690a26) (w 0x14342b98a7708c6 0x1204242882f0696 0x6c3d381e90906 0x14342b9434b8ee2)) (q (w 0x121415182ab106e 0xaac47c46e98902 0x24a6240846491f3 0x2a8c41b88f9105d) (w 0x120c240892902a2 0xd2c1f9801b0f4e 0xc441f9865c91f3 0x23e41a5882f0fea))) (q (q (w 0x286450a88d88697 0x136429083550352 0x266426a89df09ba 0x11d423784ab10ba) (w 0xd2c40f81e90f86 0xaac433869d10a6 0x2a34415801b0f4e 0x188c00d87a703d2)) (q (w 0x197636a86b70db2 0x98247cc26b1379 0x2014415812b07ea 0x29c4189807102f2) (w 0x21343e18475130e 0x93c15482a5083e 0xd2c40f846d0fc6 0x6c3d386cf032a)))) (q (q (q (w 0x24a627385130fea 0x266603880c901c5 0x24a61278929019e 0x7a449488f9059d) (w 0x144c36c862309ee 0x24a600d87a709ce 0x192c202840f15cd 0xf14322831307a2)) (q (w 0x5542c183b1078e 0x107c42a87c3048a 0x16bc33b81890bd2 0x8fc48b4a7788ea) (w 0x4bc0988a7701a6 0xb541118225054a 0x7a43e18475059e 0xd2c40f820b142a))) (q (q (w 0x160a53bc01b0f4e 0x23dc1dc80250172 0x154c1d483db0986 0x9b42f488330fc6) (w 0x29dc135827304ea 0x11fc23a848508da 0x226430086230f86 0x285436688510d9e)) (q (w 0x1e9c1a5881f0416 0x2af636c860d0036 0x9d441987c90fc5 0x4ac17f822304d6) (w 0x2af4409843f087a 0x1fd4494878d0416 0x1b3432e86011132 0x139c28986d90d9e))))) (q (q (q (q (w 0x1e9c241847f090a 0x1f2c2a9465d8036 0x1f8c28283a9087a 0x121413582751066) (w 0x24723e4c48308fe 0x2aac40247cb8256 0x141417f87e31066 0x1f243e5843f0882)) (q (w 0x1b64300848308fe 0x1e9c28986cf1132 0x20aa3e5c7f50036 0xaac3d3492989ae) (w 0x2ec4584abd8036 0x28542f48af78b06 0x261439180d10416 0x1f0c23a8481090a))) (q (q (w 0x207c236801b0f4e 0x2bda57cc3a90696 0x90c26185e901a2 0x1f8c1d4820b142a) (w 0x11d4167827304da 0x183431181e90f86 0x207c28986d90c02 0x2bde00d87a70696)) (q (w 0x9cc1368af90fc5 0x1a7436c86010c1a 0x6c3d385130d9a 0x2bdc1518abd106e) (w 0x19743e588130fea 0x1fd457b8abd14ee 0x180442887cb1026 0x1b3c36686230c1a)))) (q (q (q (w 0xd323e5c5130db2 0x36406b8abd827e 0x324035874102f2 0x93c16a81130e2a) (w 0x201400d87a703d2 0x1b6431187cb0f1a 0xd2c40f846d0a1e 0x204c284819495ef)) (q (w 0x295c25b8acc832b 0x11d428d82ab1182 0x207c00d87a70f86 0xf041234a578696) (w 0xf842024af98e3e 0xf1c4ed831307ca 0x11d43228213047a 0x54c00d87a70f86))) (q (q (w 0x276e1a5881f02aa 0x2b4421a83050265 0x19dc4ed85370a72 0x54c2f485af0baa) (w 0x183420f847515f2 0x2144367884d0db2 0x11b428786cd0d3a 0x9bc13b834b103e)) (q (w 0x266229bc01b0f4e 0x276e0678677849e 0x21443c68537078a 0x207c236850f0d9a) (w 0x27f440245378696 0xa8c164857307e6 0x1e9c24084850a6e 0x143c36b86890036))))))) (q (q (q (q (q (q (w 0x20dc1a5881f08da 0x9dc137873114ae 0x141c51388330fc6 0x1b3c3c6801b0f4e) (w 0x11b428786cd10ce 0x5e229bc34b103e 0x289e3c6812b049e 0x15cc1f984191009)) (q (w 0xa8c15582c9106e 0x5e252bc481090a 0x33c12780e3045a 0x82436c860d0486) (w 0x207c236850f11f2 0x65457b85370696 0x19743e5878d0fea 0xc441d783c2845b))) (q (q (w 0x15cc19585f307e6 0x17b441b83971432 0xa8c15282ab14ae 0xbfc1ac81a9045a) (w 0x12145138437086a 0x107c3e184750902 0x1a2434e86cf109a 0x23e41048a150dae)) (q (w 0x2bdc29b86d90c1a 0x11b428786cd10a2 0x1e341a5881f032a 0x6c3d3865d0f96) (w 0x1741a6422d8fea 0x85c11681710056 0x2bdc29b826b11f2 0x1e3432e87f5032a)))) (q (q (q (w 0x6a421a402b8f96 0x103426b41718342 0x9b413985ee845b 0xae015882e8a6f) (w 0x236232ec0c90469 0x25fa3e5c26f04ee 0x1dc247cc31701a6 0xfd43fa402b8056)) (q (w 0x289e060834c92ff 0x295e06080d71505 0x3bc08485670215 0x22c06c80a301c6) (w 0x14741f0853a95a3 0x2be60f488c695ef 0x10e021816b02c1 0x120c23f8165087d))) (q (q (w 0x17bc35841618056 0x2c160b2844082d7 0xbfc41982751555 0x584582878d0a0a) (w 0x144c3678771032a 0x1f8c015847f084a 0x58600d87a7100a 0x8840cac8b50fe9)) (q (w 0x213420f87e3086e 0x204c236850f0d9e 0x2c161a5881f02c2 0x1b5435b81e91251) (w 0x584409846d0a1e 0x24a61cb834b103e 0x1a9c584c4af11b1 0x1052353c7c308ea))))) (q (q (q (q (w 0x24a435383dd12fe 0xbfc180832b072e 0x10c0b8826d160a 0x213420f87e30326) (w 0xdf436b86890d9e 0x1a7438f8311132e 0x2014236850f0d9a 0x207c409801b0f4e)) (q (w 0x14cc01581510696 0x25fe0b0821d0a16 0x20ac3fa84ab14ed 0x188c367897f14ef) (w 0x214436c86010c1a 0x143c366869d132e 0xd2c40f815108da 0x25fe01581611026))) (q (q (w 0x18343118a770d9d 0x265c42886d90c02 0x11b428786cd0d3a 0x204c1a5881f02a2) (w 0x105253bc02b02c2 0x160c1cb8b0595e2 0xc1418080b90656 0xf6c1dc83bb05fe)) (q (w 0x1fd42a983a9062e 0x29dc13582751066 0x11fc23a848512fe 0x1f8c0c980430f86) (w 0x1b5c34486cf1132 0x1b3434e871f0622 0x1e9c402846d0a1e 0x207c0b088130036)))) (q (q (q (w 0x11fe01581510696 0xdc520804b0699 0x1c5404f8a570192 0x59419581690226) (w 0x1b3434e871f0622 0x1e9c402846d0a1e 0x207c0b088130036 0xd2c015804302a2)) (q (w 0x1a9a04fc2ff0326 0x5c412b83dd07ca 0x27c30f82d31472 0xd6417f832b072e) (w 0x10c0f48735086e 0x188c20f87e30326 0xdf4367884d0db2 0x1a7438f8311132e))) (q (q (w 0x2014236850f0d9a 0x584409801b0f4e 0x1e340a8834b103e 0xcaa0b8c02b08fe) (w 0x10c17f84311252 0x1a7438f83110326 0x204c236850f0d9a 0x5441a5881f02c2)) (q (w 0x5c43f181950056 0x11fc3c6822f016e 0xae015816902ca 0x231404f8aab02bd) (w 0x1f8c0f4802b04d6 0x204c236850f0d9e 0x20141a5881f02c2 0x11fc3c6801b0f4e)))))) (q (q (q (q (q (w 0x14f200dc82f0ee2 0xf7c45b402b8a36 0x27e1fd84148087 0x23620afc62105a9) (w 0x156a0b0c48d0916 0x16220b8c3fd096a 0x1d3426b41958e46 0xf3429d434b8916)) (q (w 0x9c429e447f8a3a 0x1efc20c46218a3e 0x13540cf84ce8d4f 0x1c8e17f88b48e3f) (w 0x1d362f8867107d5 0x7b446c48b786ae 0x974073492984da 0x55c2d785dc84bb))) (q (q (w 0x1efc24784ce92ff 0x1a8e351885c94ef 0x91242ec3a913ad 0x261a4ebc2430392) (w 0x1dc43f18b0b93b6 0x20bc402883707f6 0x25c426c8458961b 0x4b411149718956)) (q (w 0x17742d7858104e6 0x24840e6845502ae 0x34406982bb0ac2 0x82c10d89330556) (w 0xa9c42887c308ea 0x4b640283fb10ce 0x1b3436c86010c1a 0x1e3441788370a2e)))) (q (q (q (w 0xa5c2bb421b961a 0x94400d82e105d2 0xa8c50d8924854f 0x1c4128801b054e) (w 0x20bc28b86d90c1a 0x1e9c3b88b0d0f1a 0x19451f421b8436 0x295c277816e854f)) (q (w 0x93c0648741053a 0x141c56087710e2a 0x1b5c344878d090a 0x20bc28b86d50d6e) (w 0x28741a6416f900a 0x1ac3a08a1b81b2 0x6c089871514ae 0x197250ec24f100a))) (q (q (w 0x13dc06b80d9157a 0x1c542b5874109ce 0x187c16881f70546 0x188c10d8481090a) (w 0x1e9c06485170db2 0x1f8a32ec24f105e 0x8bc409812b129e 0x287432e826b0012)) (q (w 0x15ec0648771049e 0x1e34415816f1066 0x20bc3d385170d9e 0x35c50d416f900a) (w 0xe761f3839c8a2f 0x1b2232ec1d109a9 0x15041e2851d07f2 0x9ac067882b0a7e))))) (q (q (q (q (w 0x6c15e82e11482 0xf941d483b9049a 0x9440289750fc6 0xea41f288f70772) (w 0x215442887710fc6 0x143c36786cd1132 0x1e340b789750192 0x5be10d882f100a)) (q (w 0x21843a0c0d30b05 0xf9405f497593aa 0x25f429f4a1b900a 0x16342d88a1b082a) (w 0x275443080d30afa 0x25f640287c308ea 0x2bea50dc2a50bd1 0xeaa50ec82f047e))) (q (q (w 0x295e1cd87bf12b2 0x4bc2d884d7017e 0x15f42c681f3034a 0x21844ba80d30bd2) (w 0xa941548a1d13aa 0x183436687c308ea 0x1b5435b86cf1132 0x180411282230046)) (q (w 0x82c40285150db2 0x17d24bac82f02de 0x1ecc3df848b0602 0x191442285250c7a) (w 0x1d405f841f0752 0x16842d885ed02ae 0x16342c485830bba 0x34422385810afa)))) (q (q (q (w 0x7cc0fb81ed01a6 0x25d416789250486 0x188c36787c308ea 0x8c36688510c1a) (w 0x1b6430082250446 0x5bc10588050a2a 0xeea2fac82b105e 0x17b43d985890176)) (q (w 0x11d450a88450bde 0xea410588050f86 0x25d4551881e92eb 0x261c261831101a2) (w 0x9b43f183a9126e 0x120c24085f504e6 0x1b64306820b0436 0x1b3442886cf1132))) (q (q (w 0x17d6417816f0a2a 0x25f4419857511b9 0x1c40b9497d8036 0x86c00d897d02a2) (w 0x1b3c42a860d0d9a 0x1e9c12886d70d12 0x8c09587710bea 0x1b6430082250446)) (q (w 0x20bc0b7820b0a2a 0xaf4128882b0afe 0x86c00d85f50f4e 0x26dc09a45f58ee2) (w 0x16242ea864b0762 0x11d42f685e90312 0x104426b497d8f86 0x26de0f981a505aa)))))))) (q (q (q (q (q (q (q (w 0x25f447cc15511f1 0x15bc40f857b0a66 0xa8c15282a90dd2 0x1b3c10d85570902) (w 0xfcc366869d10a2 0x26dc112802307ea 0x180410582231056 0x1b5435b85f50f4e)) (q (w 0x5bc28a86d90c46 0x2fa374c805105e 0x2bc42d8848b1376 0x3442c1857d088e) (w 0xb44121840f01a6 0x11d441589b70dd2 0x183431186cf0f86 0x1e9c2fa86d50d6e))) (q (q (w 0x180411282230046 0x82c40285150db2 0x4d2374c82f02de 0x17a41f385d515ce) (w 0x20bc3e1847511b2 0x2a4c46c497d900a 0x11d44dbc2a90592 0x207a4ddc8050f86)) (q (w 0x54406889751322 0x12044dd89250486 0xfd41fc820b0906 0x1f8c1368273100a) (w 0x1f8c1d484c31056 0x82c10d87a70dd2 0x1b3c44c86d90c1a 0x1b5c34486cd10a2)))) (q (q (q (w 0x17d4417816f0a2a 0x4d42ed87268dd3 0x1f0c43c853d120e 0x74422c45db905e) (w 0x136428f897d0392 0x1a7436788550bb6 0x20ac1fa83f90d9a 0x207c2b785751066)) (q (w 0x12141f985730a1a 0x89411180230902 0x6c2fa82e104d6 0x1ba4128821b057a) (w 0x145436c86010ee2 0x20bc0b7820b100a 0x66c116839290f3 0x54c4be422d834a))) (q (q (w 0x176c43c851f0482 0x8941118023045a 0x9ac4158833103e 0x15cc17085750a1a) (w 0x1ba415e82510ade 0x17d41f983f907ea 0x180442a86b70ee2 0x1b6436786d50c1a)) (q (w 0x86c0b7820b0a2a 0x20bc00d8481090a 0x2c2de416f900a 0x194071421b83c6) (w 0x12160638a26845b 0x204a0b7c16f0fe9 0x2344112842f0f92 0x3241de878d0416))))) (q (q (q (q (w 0x1b64300816f016e 0x20bc28986cf1132 0x11bc40f45bd8752 0xf0c188882b1546) (w 0x5bc41784830902 0x53c3e482228bb7 0x117c0ee81770256 0xd340748a29021a)) (q (w 0x226400d8347031e 0x4b441b820b0d9e 0x18343b886010f1a 0x20bc28986cd0db2) (w 0x63e16b881e829f 0x1dc4417816f08be 0x70c1368ad483bb 0xb4c16880d103e2))) (q (q (w 0x4441518a630482 0x77438a80970226 0xd1c0c9814f003a 0x130c31187c308ea) (w 0x4b441b83a90416 0x1b6430686010f1a 0x20bc40285130d9a 0x176c1f9877100e2)) (q (w 0x4b441b83a910a2 0x1b6430686010f1a 0x290441785130d9a 0x53e3b887f50b7a) (w 0x53c0c7850d1605 0x29043c6812d106e 0x18043b8816f0b7a 0x1b3436c860d0fea)))) (q (q (q (w 0x160a096c82f0a26 0x4ac468414f8176 0x2dc242805902fa 0x1d1c128882f0036) (w 0x1dc412886770f1a 0x145a096c12d0f4e 0x1dc4096801b049e 0xaa4537881e82df)) (q (w 0x2a8c2618245054a 0xfec41b820b14c6 0xc443068851078a 0x144c53886d90d9a) (w 0x1f0c24184750902 0x20bc1d4812d019e 0x1c40b7418f900a 0x5be3b8818f0f1a))) (q (q (w 0x5bc3d382510a2d 0x63e096801b0ee2 0x24b455183430789 0x91449c860b0622) (w 0x63c3c681630416 0x12040bd81510096 0x201400d84830326 0x9441d4812d019e)) (q (w 0x1c43b8816f0f4e 0x6e3f187f50ee2 0x12e1c0837709a9 0x1632096c03f15dd) (w 0x25641dc416f81a6 0x1d4424784d6831f 0xc044e883b88327 0x7c61be88a283bb)))))) (q (q (q (q (q (w 0xc8a16bc4010786 0xcac052838d0116 0xd0e19983ea8647 0x241a1a3cab50785) (w 0x18f21a6c3e10a3a 0x2b3c20b837507ba 0xe361d484190786 0x1aea22fc4970a79)) (q (w 0x18541594475800a 0x120e28f853c8903 0x15ca242c2ab0ab9 0xd5c4ac45178e7a) (w 0x9f40c486108b7b 0x176e180895284fb 0x17d6139812f0455 0x61a22fc27708bd))) (q (q (w 0x9bc24146118c6a 0x1ba621188e48907 0x1afa38ac25b0d7d 0x264a39ec47d08f6) (w 0xdf426747718582 0x148419d478d86ea 0x1e9e2b0855f06fa 0x1f0e29182570abd)) (q (w 0xfac338862b0611 0x17cc0c3462b86ae 0x189c18982f48ce3 0x14e435f83090c52) (w 0x127a17ac3570c56 0xf8431e462786ba 0xcb41a1462b87d2 0x17a429286be8687)))) (q (q (q (w 0x1f8e22a84ce8f93 0x16f61dd85bd0779 0x63e1968343031d 0x1fd61e7825b0cd1) (w 0x63e2c68673031d 0x1afa044c1cf0111 0x1e2a0e7c24104be 0x137429d4805939a)) (q (w 0xf0c012812c9027 0x1b3444c88510772 0xea428789870d9e 0x934117412d800a) (w 0x20ae04180fe903f 0x1efc19d835909ad 0x16ae06885aa905f 0x1aea410c0d11041))) (q (q (w 0x128c0a54833804a 0xade00d82b68297 0xad20cbc01b032d 0x6c17142b58036) (w 0x20de00d893c85c7 0xa1a43cc01b124d 0x6c48c42878036 0x1b1e00d86c691cb)) (q (w 0x267a48cc01b12f1 0x6c4d049278036 0xa2600d8288927b 0x424a9c01b1349) (w 0x6c0fe40118036 0x5600d801483fb 0x18a00cc01b0031 0x6c52740638036))))) (q (q (q (q (w 0x233e00d88ce92eb 0x6e24bcc01b13e1 0x6c38441b98036 0x1f5e00d87d68e13) (w 0x25024bec01b15d1 0x84435f401b8036 0x73e10881ce9283 0x2646012800513ed)) (q (w 0x1a4238ac2110e29 0x147c4a0499381ae 0x267e00286289283 0xf9447b49a1804a) (w 0x26ee08b861e934b 0x15024e6c2a90bd9 0x1dfe3bf897b92f6 0x129213dc5ad04f5))) (q (q (w 0x3fc2a9836f037a 0x9fe0d4827e93a3 0x27424f8c0190d21 0x287614e85290a0e) (w 0x6840994a278192 0x2154244894f0a82 0x1dfe42a877e8267 0x4ca514c2210a81)) (q (w 0x130c56d4a4f8baa 0x2bc45278772957b 0x2a6436783050602 0x141d487770a2a) (w 0x147c2f74a4f843a 0x150429f81c1092e 0x4fc117826b0d8e 0x290406b80d90d5e)))) (q (q (q (w 0x1b3c19d88550e9e 0xea454c850f0602 0x2b3e438883b000a 0x364348813f1405) (w 0x17540998a4101ae 0xee4182830115e2 0x2b3c28786cf1132 0x87400283a9016e)) (q (w 0x21c452783f507f2 0x1dfc3674a0391ee 0x202c3bfc4890a1e 0x2dc47b4a4f900e) (w 0x21c45018a4f159f 0x293e10584c29407 0x2b9e5788adb8b06 0x1e3c18283010172))) (q (q (w 0xea44e7850f1532 0x1d3c4ba4ae9800a 0x4ca4bac3f315d2 0x2154244894f1452) (w 0x28a65278aa88267 0xcec2ea81330f26 0xee4182830115e2 0x25d428786cf1132)) (q (w 0xfe450180050752 0x1cc455e497587ea 0x14543bb820b0d9e 0xea44ba825111ae) (w 0x23dc1fa83f9000a 0x27041bb894292eb 0x202c4a1c48908fe 0x215435b83b90602))))))) (q (q (q (q (q (q (w 0x1436786d51132 0x25d41d488070a1e 0x175409987a892eb 0xc1418086cf15e2) (w 0xea454c89a50a1e 0x1ea2501c7ad000a 0x215439886b71286 0x1428a86cf0daa)) (q (w 0x1cc64ba87ad1406 0x2bc42ea81331079 0x143c18283010d9e 0x141d48a99134a) (w 0x4ce3988843101a 0xba4175828d056d 0x1b1c15b82e48e63 0x1cc639881f903fe))) (q (q (w 0x1a241778a930c51 0x183a4a1c50f0dae 0x64c26789b9038e 0x9417786290d92) (w 0x25d64a184110c1f 0x280e0a085091479 0x9c408a81ef0bd9 0x7fc15b4abd8b9e)) (q (w 0x1dca574c2e505d6 0x1da41fc83f512ea 0x1b5435b8855043a 0x22641dd83b9004a) (w 0x25d61d485150d9e 0x9400281930c51 0x162455e84468327 0x26e41058a4f0b06)))) (q (q (q (w 0xfe41fa89430326 0x215436c8601000a 0xee401286d50d6e 0x1b3c44c83bb0172) (w 0x1dcc3b483a90a2a 0x4cc3bb89750eba 0x36403286ae92eb 0x15cc0f08a4102e6)) (q (w 0x1b1c27b84fb056e 0x29ec4678235051a 0x11a414081410a12 0x9441f988150e9e) (w 0x48c50f873e851b 0x183c40c46c7824e 0xee436a86b710aa 0xea428786cf1132))) (q (q (w 0x13ec2438516943f 0x8d422282d909ee 0x5042848a7b131e 0x250c2088731143e) (w 0x1adc1dc82ff004a 0x143c36786d51132 0xfcc1d483f907ea 0x94405b86c7043a)) (q (w 0x215417f86ca85b3 0x143c48086cf0772 0x142453d898f04d6 0xb643ff880b0282) (w 0xa3412880b70752 0x15c44c2428d816e 0x9a406780d909ee 0x246c075810d021e))))) (q (q (q (q (w 0x7e410281ff119e 0xb6615e825105c2 0x9ac2a083590c51 0x143c367885505b2) (w 0xea41fc83f51532 0x20ec3a7800507e6 0x11163c780bb100e 0x111228bc393088d)) (q (w 0x11160998975051a 0xb62307c60f0f25 0x7bc08a46c78752 0xcec46c85d10e63) (w 0x15044dc851f06b2 0x215400281930a7e 0x944a186d50d6e 0x143c36788990772))) (q (q (w 0x66c41749018752 0x293c1118aa9088e 0x1b6430083a90416 0x2e428786d50d6e) (w 0x14363826b143f 0x143c36788990772 0xaf44aa46c78752 0x4c34881931202)) (q (w 0x183c3638017001e 0xee401289430822 0x1b5444c88550d6e 0xfe41fa850f0d9e) (w 0xa3412883f30752 0xa36222813312ea 0x27041bd8759078d 0x14fc2a083d106b2)))) (q (q (q (w 0x226442a88510772 0x1428786cf0d9a 0xfcc16c826b04a2 0x2dc146880b0752) (w 0xaf4172444592ea 0xa3439d84448c1f 0x64c0f48836851b 0x9441fc83f50aee)) (q (w 0x1b5435b88550eb6 0x143c36788990772 0x4cc4ba8843107a 0x1b2a222c3a9051a) (w 0x2032363c98f04d6 0xa3647b828d088a 0x50428486c7045d 0x22cc4da444590e2))) (q (q (w 0x65c04d80eb057e 0x14c0e081cb022a 0xd441ad85e90836 0xcec2e7859d04e2) (w 0x2aa42c1857d088e 0xea41058a4f0726 0x183401287290f2e 0x1a2436c85a90c02)) (q (w 0x11143bd80b90dae 0x2dc17f86cf10aa 0x17a2363c75f0f42 0x2b6c365c5cf0e62) (w 0x250c0c9890104e2 0x2e436381990f52 0x215435b84450ef6 0x9436786d51132)))))) (q (q (q (w 0xfd454c850f05fe 0x1e5c1f983a907f2 0x2dc3d087ad0ebe 0xcb419784048327) (w 0x2e401289590d8f 0x143c5278aa90cfe 0xbfc222877b0752 0x1b3c44c88550772)) (q (w 0xea405b81930a1e 0x1e843d6875f0f2e 0x23dc14687af0266 0x64e46782e08267) (w 0x854467428d856a 0x27fc117823305c6 0x233a171c5070522 0x111646e8ae9050a))) (q (q (w 0x1cc612885750e4a 0x22ce00880190cf5 0xba615b88cf05d1 0x1cec222c5750889) (w 0x75a46ec76904a2 0xd6426741d790e2 0x16343b98af10f7e 0x1d7405c8a4f0b06)) (q (w 0xee405b802503ae 0x226435b84a90776 0xaf436786d50ade 0x141d487210a2a) (w 0x75e1fa83f30aea 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1031427680908943508),(5,1805979735667294212),(6,8523422683936004055175),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,1040433780048076967),(20,6789194545579405975685),(21,1711437685778645052),(22,120958897053844),(24,108313439240333),(25,6896247072506069346554818867683349),(26,73753182891143742128226472),(33,21104030009139818081447655068085469228),(37,13577312602189103489072),(47,114358941237381),(48,6789194545579271790725),(49,981896880765149317),(57,1148544913941799047),(68,1216014784571498502),(78,67628085788694),(79,12987079838376689066064),(87,130869245464505973024653331),(90,12081062043),(140,32040223829836485148057604),(141,1153027620231151785),(142,544968543817842724),(143,936844941103079560),(144,15385156568508619440178),(150,299612925046774271741704699925),(153,41873237750448439985575813830771646528),(154,1315106069726666756),(155,1315106070263537668),(165,76473302878739515617616004),(166,9371945897976021762183),(167,119989023840511190087385094),(171,1324114368627269638),(175,29319919527907518755242016),(176,2292182188181463838263381710028846),(177,126455515504774),(181,1652879341253935148),(183,15089828501747421822980),(184,14093884496543895789647),(195,222108194734179),(196,1806001728584532012),(199,462804624074889647051628599183758856339460),(201,58337681405932864185639074),(202,8215262291120861381497029038063620),(203,102266259734690),(213,128452353101016640017170444),(214,77380587620352029118365877),(220,8191345249715840270484),(222,130306893258900),(229,170427658133519),(231,15238406774650147659814),(233,128452426897000134244352014),(235,23295503651954782888008645082664455668190067466304),(238,881516070503235683983752314957),(239,113260906021007),(241,11438233373679492153362),(242,16040902799),(248,14093884498192559104071),(254,869296994543485073),(257,1720444883154198590),(269,767548818697306953360269688836),(271,314474552673922235021151223861),(278,828755250236260485),(279,846777897163456660),(284,1022420481855627428),(292,26297162157932335048474646),(302,155037179830299),(304,3969686470582679748221268326546125840978395172),(305,9298023808193998979227),(306,9371945894126522908814),(307,134153372082354),(317,32038895677780574549164076),(318,37480611406061045989883948),(319,11658900760865708392500),(320,1031430430090764457),(323,103915996954786),(324,1139514621721690274),(326,58337607609948269775757474),(332,4612194975767178092576),(333,9445872477612233072813),(336,1148553160883421371),(339,101166412382341),(346,106115691282594),(347,1148524020670759074),(348,13208364209916567396422),(349,1720444882952806462),(363,115465033918169381509677135),(364,42373645538477885033050786599390601298),(365,1661881595122647120),(369,77078355922229802220986516),(372,633902376256396116507430822050),(374,80273342496835),(378,309052973786958668513041360135955044612665154579349508),(379,887298196832829572),(380,896305396087570564),(381,14631461010),(382,124804368744580),(387,1459212463857246212),(388,1459221259950268420),(391,125358017388676),(396,7261909808262209505806627541467175),(397,1468229558850871302),(401,8486439130392838676616),(411,1878068121400131637),(413,15053020595190753755202),(415,923326993851793540),(417,1567320846489067599),(418,932334193106534532),(419,846849518089057877544720277510),(420,986377388634980484),(421,1032553218108844285700589854768),(422,563016479982395452),(432,128452353245149422426816524),(436,112713163833498),(449,14094852773211485626383),(450,128452427041132916653998094),(451,139654017458350),(454,65803926046316848081239311119546859552),(457,15385147558008279416877),(458,1071978770998018193),(462,12987070831176427241489),(469,1531277205727518788),(474,139654017433774),(489,126941712488478997090025498),(492,140202498285778),(507,4685909893919564873760),(528,16913375373),(537,107598567378292548068548676),(544,129757741613220),(546,9408978994412817555618),(547,6247229765882061438279230744051718),(557,13208620915095327490118),(559,14020088513049668362285),(562,130857387475110),(564,125906229469331),(570,3763487110841554223108),(575,1711436585126060123),(576,14462814842529937571886),(577,1711436585125814331),(578,1720444884832075841),(589,33853944789819434383802372),(590,13429788193594314162220),(591,13429788191944442740780),(594,130307430383788),(595,138554371571884),(604,13503521126143398363182),(605,13503584176538181550126),(609,1697904893777821703),(610,1040432680804884615),(626,1909593318791725106),(631,846777897163497605),(651,567642165837511892590060612415715140583430),(659,3539065),(663,11843318661460032880688),(666,1022576255403432186992226877477),(667,15089914069593136472110),(680,1153060608667254972),(682,869294245496037512),(689,7748766872050519959116362566647870),(692,107761266991175),(695,1153061708313116862),(696,131401304367238),(702,1751936540138848260),(703,869299194036617277),(704,1769950938648330244),(705,1787965337157812228),(706,4612100396326377136148),(707,126033542186047456325828627),(708,1823994134176776196),(709,3318039),(710,1842008532686258180),(711,126034501659974905484714052),(712,15385147558008749203476),(713,14020088513050473570349),(714,9445881521099197178046),(715,11400650838089163833364),(716,990895282047819909),(717,176475777441830),(724,3547409),(725,129660504256460463429287955),(726,1751958533056086060),(727,1769972931565568044),(729,3252501),(731,3318037),(732,3350805),(734,6896266878942124250284575321800708),(735,170435509993522),(736,3186971),(739,3318043),(740,3350811),(744,3350817),(746,3252517),(747,3285285),(749,12544240887016878391373),(751,3252519),(753,3350823),(754,126034501461787381667758092),(755,14352044320389790793794),(756,1783483730447679532),(757,14499618272979467206722),(758,1819512527466643500),(759,1842030525603495980),(760,14794766178158820032578),(761,14942340130748496445506),(762,11363649248705133256724),(764,29319919505397767626555414),(765,122058542899350),(767,12950091770787864870978),(768,3547445),(769,37783433305411993916112928),(771,3137847),(774,3547447),(775,1153061705292939448),(776,179776997064803),(777,3350845),(779,38085074315869460290191404),(780,14093884498193632993367),(783,4464580475937112850464),(784,1711436585125765173),(785,3547457),(786,3187039),(787,13429788191944442880044),(788,262473514794756239832709087236),(789,119688268305299409180672066),(790,3318085),(793,262474119257666047147430658054),(794,3318087),(796,68629144009654251201440942259461283910),(797,124826092304153396034289690),(798,14610298737421724516418),(799,126035018123768025208995866),(800,224307217989731),(801,1148557008569901229),(802,1878068121400131634),(803,1896082519909613618),(804,1945622115810689074),(805,14757962780698666025018),(809,15385147558010427047996),(810,14020088513049064480837),(812,1531305793096949828),(814,111225344837124888371527727),(816,15790975944126590918748),(818,257522661221316976362240917526),(820,15053110685878018850874),(821,14905536733288342437946),(822,3318111),(824,262474119626695511910847709250),(826,80273342496875),(827,12148088982),(829,92368775725188),(830,1026900988382969956),(834,194071923400805),(835,279807093712985204192258031633),(836,3514721),(837,80273342496852),(839,864771401797632064),(840,1134987379439861884),(841,1143994578694602878),(843,1932097572764876880),(844,3449189),(845,3481957),(846,3383655),(847,3449191),(848,3481959),(849,7748766872050630666602952947974206),(851,8276094662233603991441755060322336),(852,56494461720635688689786308427396980797),(855,80273342496880),(859,3481969),(860,80273342496854),(861,30830486412040401280090116),(862,1126004373065261234),(863,1860053722890649650),(864,1035908187637710950),(865,80273342496864),(866,810728206269186100),(867,1576329145255452749),(868,37783101318059662709923844),(869,980482667179423296885994389537),(872,1697925787183579228),(873,119860593524856),(877,188570405322774),(878,544992733543440404),(879,8449437547607555735699),(880,36574175475913290428973073),(881,1026919679208005684),(882,1144039658134380649),(884,1148544913942036646),(885,1134975283939319909),(889,3137877),(890,1135032458745421929),(896,12544348973408069525524),(897,125352446599252),(900,7121289990348714901666),(901,126451958227045),(906,1860040527677202491),(911,13577312605488242360365),(913,887275652884635668),(915,15053034108739421585474),(917,8449455565305607004329),(918,4685896380921659506710),(920,9408978994412549120052),(922,544994935452770340),(924,500916249433740747871160036878566971506754),(926,227056332455986),(928,14647106643978392584196),(930,4612231016111485501508),(931,101166412382356),(933,9002857885867424759941),(934,307041169819187842248950251586),(936,14021056788617746849869),(938,80273543823480),(940,101166412365847),(945,1747442840008957956),(949,125355600846953),(952,1148539962515439761),(959,3732411546100996222423198870577244),(966,13577312604388730724423),(972,262468981064678267941168398340),(979,8276168942867201469388755357417534),(985,123314344747336099095494722),(987,15384967400829514850324),(989,9445881522749001416894),(990,13577880060690827116592),(991,123314603042287727034376258),(993,1720444882952626235),(994,4103816276144165912669568846023497614201585696),(995,1148555356550946997),(996,8377615646859404097766704512614444),(997,2535563670948496279326200072478766),(999,80273342496888),(1001,1657386792460812336),(1003,981897982156251301),(1009,911158025053409146512668680231),(1018,15053110685878018875453),(1026,8117134914162153488436),(1033,1711436585126035507),(1039,869298094323564692),(1040,170430141284371),(1045,990904630581239956),(1047,555401969594952438438998576675246869856304),(1049,252563344687448504474666156038),(1051,1153027619828400290),(1058,12618036870511105556559),(1059,1720444885033271358),(1060,1540282755446382614),(1061,1067478470777864340),(1062,3416421),(1063,1139536614974136484),(1064,3383639),(1065,3383607),(1066,3416445),(1067,37782916796576829731733536),(1068,126035018191326966817792050),(1069,130857387319462),(1070,15385147574503235821645),(1071,12655038445049581412374),(1072,1860038328989302806),(1073,170428463489046),(1074,9445872501804106219668),(1075,3383679),(1076,3137917),(1077,103366240919692),(1078,10134519892),(1079,309521886228302930912586989648),(1080,12416622656),(1081,25703686248),(1082,3137657),(1083,9408979022452780179644),(1084,139100905914530),(1085,3468402264857574031380),(1086,3121473),(1087,13208364209916567248966),(1088,12416122944),(1089,1148524018187550862),(1090,1148557007965921461),(1091,1589822351347458070),(1092,1144034165945630846),(1093,12416622712),(1094,101165002981511),(1095,15385134050510213890067),(1096,1445708813008764960),(1097,9445881521099733975233),(1098,1157494381789249600),(1099,12654961887705280823366),(1100,3416405),(1101,2892117),(1102,3448953),(1103,544988887400448032),(1104,29319845709414273399390228),(1105,1720444885033402462),(1106,1927609368179343420),(1107,3449173),(1108,1535756613347213332),(1109,115465033918161135642271766),(1110,6936804533563641110676),(1111,3407993),(1112,11363649242107861958661),(1113,981897982156013702),(1114,544983389372448788),(1115,307041169819187842248950194242),(1116,12416122932),(1117,9445881522748867313852),(1118,29319919473864323226796064),(1119,1697926884815781926),(1120,1720444884831944769),(1121,1720444885033271361),(1122,544971293066657824),(1123,544971293200875552),(1124,1026887242541228128),(1125,4686035998006323879974),(1126,9113790554088039424148),(1127,869296994543542434),(1128,66524010545172),(1129,169328347742228),(1130,126035018155287723565793317),(1131,12415664180),(1132,262470492037476332793191841836),(1133,1098981675520925843),(1134,140204712665184),(1135,130307430523052),(1136,9999908916),(1137,14093884491596093440062),(1138,9298258017367942070468),(1139,3416373),(1140,1535760461839351828),(1141,3136315825087020564500),(1142,12581165904211053658180),(1143,3514709),(1144,101166412488840),(1145,3449209),(1146,981897982156210240),(1147,4464580490782332067860),(1148,13209409045030117236743),(1149,1720545490481061935),(1150,1400689310483333182),(1151,114361021636741),(1153,115465033918152339079282710),(1154,10134519894),(1155,563017031751532604),(1156,139654017433777),(1157,1396185707835703334),(1158,2271904730338006202848682145497134),(1159,3449175),(1160,9445881522749001547998),(1161,4686022485557972975654),(1162,936845489315389560),(1163,421967749342159461738097653846165642330116),(1164,106115557081250),(1165,1148555905367113890),(1166,169328817643556),(1167,12987016787981905797152),(1168,12618144956902162448454),(1169,9335151505515361181892),(1170,170428463489062),(1171,9445602261634255257762),(1172,153825243944818341567565991144043246395436),(1173,841872979896949730667626405970),(1174,3514711),(1175,2810167),(1176,1711437685778645084),(1177,1396185707835727910),(1178,1711437685778513980),(1179,1540282755446382662),(1180,3210102802481169088534),(1181,63478344906699133715569547204308222012),(1182,1139516821281816738),(1183,37783433282889047305846804),(1184,1860055372158091323),(1185,1349348909755331526614639119515810952133214212),(1186,37783433354950489835978772),(1187,114860497212369227316109332),(1188,15200680126069894455316),(1189,940942028867007175288410374204),(1190,208924121587772),(1191,1032479775865302696979031826468),(1192,1720444882952634419),(1193,77380661402821424854696098),(1195,9408965512754617868478),(1196,30225949706249592599789572),(1197,9445881522749001547966),(1198,12618144956902162473030),(1199,170427859386390),(1200,1540278906014556182),(1201,139649251811423),(1202,1148539964663128218),(1203,1445708812874547232),(1204,101165002981399),(1205,1531305793096949842),(1206,14020088513050473963612),(1207,170428396429350),(1208,945894393560867997995703713830),(1209,990895283725566097),(1211,9002857885867424759829),(1212,76473561164703735578198178),(1213,940890047122979238019804659749),(1214,8781690619463803961513),(1215,32040297616812779986280454),(1216,103366442524836),(1217,2809977),(1218,42374213577183543791396743290506854422),(1219,4464580491881843695638),(1220,4686036011203080994878),(1221,15435874387),(1222,1026940575633997924),(1223,1022418282630906004),(1224,310776963000320006),(1225,1134990128218931324),(1226,17614096554156082120664081284723015724),(1227,13208364209916567396390),(1228,101167217844374),(1229,9408965512753543889007),(1230,1148557009039884481),(1231,32040223973969267557703684),(1232,32040223973969267557703701),(1233,93701196901652660139024406),(1234,37783396443450692820705300),(1235,208915598762076),(1236,1711436584052072507),(1237,1720444884831576111),(1238,186923151433795),(1239,277330608654923736974124138512),(1240,1603340298196131876),(1241,1139542110049312935),(1242,170427591024662),(1243,32154296157679423470242701413088021550129748590636),(1244,1711436584051941421),(1245,713090036471777529508399546384),(1246,1098981675319574697),(1247,13208337187768711176199),(1248,311992929976338370547801489474),(1249,3791296842547965798877896812522907600360095748),(1250,6896281739058667973788143892611076),(1251,886471457437845056170932953120),(1252,1513271053555212304),(1253,210015244607582),(1254,14905446628856175214636),(1255,1157494381789184064),(1256,76473782561665818245431444),(1257,13208337187768912502791),(1258,170430141087763),(1259,170427658133526),(1260,134702322122836),(1261,12148088855),(1262,1603340298196131908),(1263,1720444884026376251),(1264,66800715437450194964250757),(1265,2271899778577775274351287710793772),(1266,15053047628335000698926),(1267,13503584176538181550119),(1268,119860593524822),(1269,9408947493957323702462),(1270,1531274456948449348),(1271,139103053660280),(1272,76170370343991457789018236),(1273,119860592836685),(1274,1032480380770938865661940244562),(1275,2435204416456364179460),(1276,1130538762374013094),(1277,111225787599528250737033264),(1278,12987070831177568526368),(1279,1098981675520925859),(1280,9261364504478491115668),(1281,8449491592453157101716),(1282,119860593524848),(1283,2398355985747843350550),(1284,29319808824936074953621524),(1285,15385021453372368724036),(1286,792713258406576263),(1287,981896878684758136),(1288,73752924434039987816964244),(1289,792726454290939941),(1290,1396172513696170031),(1291,1396172512689307655),(1292,13208337187768711651407),(1293,14610298723676822290476),(1294,9408979013656687059092),(1295,741812408101427746361296462489772230583873296218032873493),(1296,14020088513050138124341),(1297,206716307038309),(1298,76473560971029160861778068),(1299,1148557008503013557),(1300,1012748896604056063545394503701),(1301,75566940623001157042061458),(1302,7708197100478707247403394881036341),(1303,29319919527919614859411478),(1304,9408979023553499766974),(1305,111225344855152483302244369),(1306,815249950120132740),(1307,66796730625444760787353622),(1308,4464580493531446640672),(1309,309514329740872988338164072470),(1310,73752924488084832814137492),(1311,101165137199237),(1312,99517144940692),(1313,92367097765991),(1314,126455112474729),(1315,4605276765716465124106420426129301742576713772),(1316,67102983902949884310978694),(1317,572025880273731649),(1318,272378244514564324466885181462),(1319,1697904893777846279),(1320,267426484283635822124312592404),(1321,13134590746619634556964),(1322,114859759342597481028755488),(1323,4549814823296755220680847943430616209927749636),(1324,1148544911861473446),(1325,544986138151632964),(1326,3088695),(1327,66523809234966),(1328,77078245480481981489201327),(1329,66524614664214),(1330,169328817643540),(1331,1099005318040944804),(1332,9445881505702812704918),(1333,15237582615368918777926),(1334,3375225),(1335,772468305229440862837539691299496967847172879486835408902),(1336,544983389372465174),(1337,140203236540623),(1338,10134519904),(1339,555401969838358686657089450962574560043074),(1340,37782510954693660796125206),(1342,3210030734989714432004),(1343,81922609938552),(1344,36875853429412795251048468),(1345,828755250236260497),(1346,122058542530695),(1347,14093884498192760496193),(1348,828755251310133381),(1349,25692699239116721896177684),(1350,1441221704109490224),(1351,1396185707835727894),(1352,138554371571901),(1353,12987016787981436035104),(1354,129757741613093),(1355,8523224517304988532871),(1357,11806479192865823432736),(1358,119860593524820),(1359,10000318548),(1360,13577312602188096593959),(1361,1148548762367180998),(1362,14020088513049064382509),(1363,314468809833471633322033012780),(1364,15089819494550180372486),(1365,15385147560759206117436),(1366,34714098371530974360876913147404806476809793323014),(1367,101165137297553),(1368,11363613230904304435253),(1369,15053110685878018891834),(1370,1468229559052197894),(1371,20941183859800062961673525163811383460534279850194700551110660),(1372,15237573608719688286258),(1373,1531305793096966229),(1375,6124994650490130194503),(1376,500954135271504628008950114568475656069137),(1377,9002961468658854166676),(1378,1720444884026613847),(1379,1139536614974202029),(1380,14093884495994609451030),(1381,1540282755446358035),(1382,2576128491667288936085707345477676),(1383,5497674726701137584213),(1384,77682892686567403640914055),(1385,30830043577577798159613956),(1386,262463237744553761983627837444),(1387,1747451633954234372),(1388,152464114477142015958780054190553332850734),(1390,13429788193594314104876),(1391,14093884489945752133694),(1392,119860593524832),(1393,262470492037476332790507159556),(1394,63639366426696328461942222926344003650),(1395,513163423555348319496923321781901422903300),(1396,77380661164111953577451682),(1397,421971239011997594219998423206643347464245),(1398,881445952805698018997334089749),(1399,2435204417556077133828),(1400,119687567288493311217205314),(1401,9408979019154983493822),(1402,130857387212871),(1403,1711436585126027349),(1404,797203658860642336),(1406,122059146903687),(1407,122058542735495),(1408,1108016365720846471),(1410,8032705744873831698113613118668866),(1411,1324119320187691014),(1412,18777597050402363529304283675741339692),(1413,54710128882051619809321045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719986,get4 s2719986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d414b82bd0235 0x237409981d71203 0x4fc34941d78266 0x2904117821701b2) (w 0xa4456788dd8466 0x25563bc82510a0e 0x22641dc830115cd 0x2ec00283a90d9e)) (q (w 0x4f40be49758172 0x26a384c2510e12 0x814121871d0112 0x1c241a880cf03d2) (w 0xd6c029807101c6 0x160419d859d0b4a 0x82c5278aa90afa 0x16a444c881b0772))) (q (q (w 0x1b6436789750c1a 0x2ec05c82970a1e 0x1d6c00283a9016e 0xfd41fc877904a2) (w 0x203447b89550f2a 0x2bc2044c13303ae 0x26cc0b941d78602 0x13dc160898503b6)) (q (w 0x4fc11782350512 0x35c06c868f00ca 0x1ca42838a41019e 0x5e22d2c7af0a52) (w 0x91434781510286 0x38c06780d701b2 0xcec18087a100e2 0x183444c8aa90772)))) (q (q (q (w 0x82c36c86cf149e 0x2dc2d2877b0a2a 0x23dc3af87970752 0x25bc22887148b4b) (w 0x6740f784bb0d96 0x287c41784cf022a 0x183436689cf0836 0x1adc36b86890db2)) (q (w 0x172c35885830daa 0xc0405d80b90afa 0x2aa419d835906a2 0x22641dc8a4f0776) (w 0x11461d485150d9e 0x9542e5c2c1032d 0x22ec365856f0946 0x133c135819d0952))) (q (q (w 0x1ea450f882f1286 0xd643d0850508a2 0x160c19d830106a2 0xee405d80b91552) (w 0x293c44c86b70776 0x235c28a86cf0daa 0xea41fc83f50b4a 0x1e5c099853307e6)) (q (w 0x1e7c04487af0e52 0x139c46640898112 0x11461d48a288267 0x231c2c180d31369) (w 0x17b22d2c2a91042 0x169438ac9a914aa 0x2f24aac777119b 0xcac18883c70152))))) (q (q (q (q (w 0x9417f83a900e2 0x16cc10e802512aa 0x19ac24b854092eb 0x114c2f689a10c8a) (w 0xaa415282c902ae 0x1c109882113aa 0x17cc2d985df017a 0x21541fa83f915e2)) (q (w 0x1e401b4985804a 0x175421881349367 0x137457882230726 0x9d42a0853f06b2) (w 0x273e42a87770eba 0x11442d287150f25 0x215436c860d0c46 0x22641dc8025135a))) (q (q (w 0x23dc1d4850f0d9e 0x2bc419d85f30b4b 0xfd41fc83510822 0xea444c83b9135a) (w 0xf1a38ac50f0d9e 0x1144514ca7d130a 0xfd41fc833b14f7 0x1b3442886d90c1a)) (q (w 0x22641dc8025135a 0x150254cc3a90d9e 0xb2404e4abd84ea 0x29f4567c85d0a82) (w 0x944d688550f26 0xea444c83b906b2 0x17cc514895495b7 0x21541fa83f915e2)))) (q (q (q (w 0x29f404e4955804a 0x217420d85410592 0x1ddc4aa835106b2 0x215410e824f12ab) (w 0x22641dc8025135a 0x29ec2d24ae78752 0xfe4578833b0be6 0x1b5c3448ae707ea)) (q (w 0x188c30686cd10a2 0xee44d688f7004a 0x1b3c36c83a91132 0x25522d2c0890a1e) (w 0x215436c860d0c46 0x1b5c34486cd10a2 0x22641dc8025135a 0x23dc1d4850f0d9e))) (q (q (w 0xe5c4ba49558112 0x1b6430686231472 0x26b4366885110aa 0x143c36788990772) (w 0x17cc51488f70752 0x18341fa83f915e2 0x26b436688510db2 0x1b3c44c83b9004a)) (q (w 0x22447b83a90a1e 0x21545674975843a 0xea444c83b906b2 0x28a450188189453) (w 0xd4420d8a41019e 0x23dc05b89750602 0xee417f86d70d12 0x22428786cf1132)))))) (q (q (q (q (q (w 0x255610e89550752 0x29ba4bac4dd0445 0x91441982a9054a 0x33c419c3c714c6) (w 0x82c55e871b1506 0xd6456d80b9149e 0x1c5420d81131532 0x215430680b707f2)) (q (w 0x1b5c34486cd10a2 0x23dc0128955139e 0xea444c83b9135a 0x143c36786d90c02) (w 0x188c57347158112 0x1b3442886d90c1a 0x143c36786d70d12 0x20ca4aac08911ee))) (q (q (w 0x20ce10580b90752 0x1adc41782cd143d 0x273e28784510daa 0x106c56d8abd1076) (w 0x1694180835106b2 0x21541fa83f912aa 0xee44d686d70d12 0xea428786cf1132)) (q (w 0x169638a808911ee 0x1c561bd8a7d078d 0x1042d682a9048d 0x255605e89f70b62) (w 0x114c4d6c5ef0c81 0x275432282a9084e 0xf1c4aa80ab1042 0xf4423f8aa514fa)))) (q (q (q (w 0x19b4466447f9382 0x29f42028a290cf2 0xcbc196802510aa 0x19b61d488990772) (w 0x19e6008801513e1 0xe4c1118431088d 0x293c1058abd04ea 0x215436c86010172)) (q (w 0x1b3c44c83b90776 0xea438a48cd8752 0x142d288cd08fe 0x1b3442886d90c1a) (w 0x22641dd83b9004a 0x1b3c42a89a90752 0x19b223fc0890a1e 0x169423f8359157a))) (q (q (w 0x1b643068623000a 0x22641dc83bb10aa 0xea4044850f0d9e 0x111c0cd82ce88ff) (w 0x114c0ab466d8446 0x90c12282a90e2b 0x9cc2f649f18782 0x11fc4054a1f84da)) (q (w 0x25d429f447f8b4a 0xa9433586448b4b 0x2ac41083c713e2 0x1405e8a7d000e) (w 0x87423f85330157 0x1b3442886d90c1a 0xfe42f988f7004a 0x2bc42ef85b307ea))))) (q (q (q (q (w 0x1b3c44c83b90602 0x141d480890a1e 0x91c020899093e3 0xd6426b82cb1042) (w 0x1dcc4a18411130a 0x1410e8a7d078e 0x1b6430683f507f2 0x1b5435b86cd10a2)) (q (w 0x1b3c44c83b9004a 0x22447b83a90a1e 0xa74004494393e2 0xb2c26b8815130b) (w 0x18a41a883590836 0x1b6430680b71042 0x1b5435b86d70d12 0x22641dc8025000a))) (q (q (w 0xea428788f70d9e 0x9ac16581aa9453 0x4dc11989550836 0x91c1a8835906b6) (w 0x18a42eb82090422 0x26442da84c30082 0x29f41e38a29017a 0x1b540028507043a)) (q (w 0x214436c860d016e 0x9436b86890d9a 0x143c36788990772 0x250c12788f70752) (w 0x2241fc83f513e2 0x4de3b480bd88fe 0x290410b80d90d85 0x141c14e89bd09de)))) (q (q (q (w 0x6c52c45b5849e 0x16d605b85b48baf 0x49e09381230469 0x4dc05e85b508fd) (w 0x107c21b40bd91ee 0x15bc0f28110826f 0x254c0cb850d057e 0x250e1608a688b6b)) (q (w 0x12924aac1411479 0x3fc2a9807b00fa 0xe9418e832a9323 0x14341608a6093e3) (w 0x15cc15085ca9453 0x11042798129027a 0x11440554a39887a 0x17cc19d85b30bbe))) (q (q (w 0x183436783a915e2 0xfe436688510db2 0x273c40a4a3d87ea 0xc041a887870836) (w 0x1a240028533147a 0xeec1dc80250dae 0xea428a86cf1132 0x11fc05e83f507f2)) (q (w 0x33c4194a598112 0x1d743828aaf149e 0x1416283a904a6 0x1b3442886d90c1a) (w 0x27da530c113016e 0xb2c41082470082 0x29f41e3878f09ae 0x17c18f82f894d3))))))) (q (q (q (q (q (q (w 0x28141d2808f0656 0x17e3a780e901da 0x42c1f6808f1409 0x1c5c038805f0372) (w 0x273c41980cf0e9e 0x44c5308a69149e 0xd3c1a883590836 0x1429983f3147a)) (q (w 0x1b3442886d90c1a 0x1b5435b86d70d12 0xee401282ff016e 0x145436788990776) (w 0x2f41fa83f90752 0x2964212808908fe 0x55c0e785e880bf 0xae40f681f3084e))) (q (q (w 0xddc1c0804b099e 0x134215cc69d06f6 0xaa40f68925039a 0x88c13682730bd2) (w 0xf4432284270856 0x201c10582b91382 0x1b5435b86cd0c02 0x114433f86c70b06)) (q (w 0x9452785890bc2 0xeec05c80050772 0x18341d486cf1132 0x17c04485150db2) (w 0x18bc33f86c70612 0x94002878508a2 0x1b3c44c83bb0772 0x17c1d480bd0a2a)))) (q (q (q (w 0x2264a185b480bf 0x5f205ec27311b1 0x2ac3d642b983d2 0x1a4400e84ef051e) (w 0x93c52080d701b2 0x289a18fc0b70eee 0x221414e875f0012 0x19ec1608a8487a3)) (q (w 0x1c1400e8197011a 0x2b0405580eb01d2 0x2425187730e42 0xa7450e855301f6) (w 0x2dc1e885070a52 0xf6c1d4831f07e6 0x1b6430686cf07ca 0x1b5c34486cd10a2))) (q (q (w 0x17cc28786d50d6e 0x16e42f183e3079a 0xfe402f80050f66 0x7640ef80288157) (w 0x1e41608965021e 0x13bc01b828701ea 0x1a440078065027e 0x32452080d701b2)) (q (w 0xf4207ac777049e 0x16fc0f341d98192 0xb040468211054a 0x7b438285ef0952) (w 0x7cc267819703d2 0x1dcc07587c51582 0x121c0de80090e42 0x3242a980fb143a))))) (q (q (q (q (w 0x7642838529053a 0x2ac1de82ff01ea 0xfcc1d480050f66 0x10341f283f907b6) (w 0x226436c860d081e 0x1adc36b86890d9e 0x2ae02f850f0daa 0x202c3b489851439)) (q (w 0x1b3c44c83bd016e 0x27041f483570a2a 0x17c1e683db0752 0x1da207ac0ab000a) (w 0x33c064831f9482 0x3d41bd8a7107a3 0x50453340ab8156 0x11fe0678a7081eb))) (q (q (w 0x2ba4141829305d1 0x17c1f287848507 0xa9413f42938156 0x7dc370861f09ae) (w 0x9fe28786d50d6e 0x40443c81fb0141 0xba603c80f901fe 0xba4383827f0f1d)) (q (w 0x36436280650b6b 0x103439283db01ae 0xfe43d98613081e 0x1d74398877b0efa) (w 0x2ac3c282930f26 0x2ac3ae874700be 0xa8c57c80a08b73 0x22c085811101de)))) (q (q (q (w 0x3643c7827f0e0e 0x30406386c500b2 0x184c207840d07e6 0x1dec3be83f90f66) (w 0xa4c3c9875d0e62 0x1b12077c05f0156 0x37406b80d90b6a 0x103c206872507b6)) (q (w 0x1df41fc87b30c26 0x1e4c3ae87310ef6 0x3bc2dc805f0526 0x28206ec0ab0f0a) (w 0xdc43c816d011a 0x9fc383807901fe 0x28f41de82ff0f1e 0xf6c1d4801d00ca))) (q (q (w 0xf8c207840d0e4a 0x1df41fc87b30c26 0x1e4c3ae87310ef6 0x143c36788990526) (w 0x1e1407785b900be 0x2ac3c740a18156 0x21e44b9819682db 0x1c1c04581110582)) (q (w 0x284362816d04fe 0x3740dc80eb01d2 0x1cc4309877b01de 0xfe4206840f0f66) (w 0x17c1ed83f30f0a 0x1e4c392875d0efa 0x1b0a050c0ab0526 0x2702055c0c1018e)))))) (q (q (q (q (q (w 0xf941e683e90f72 0x8b436140dd80be 0x246407480f10122 0x33c15e810d0222) (w 0x3741bd83c705b2 0x94428786cd10a2 0x1cec3b483f30752 0x4d2077c05f07ca)) (q (w 0x201c516804b03e6 0x88c05d857d0ba6 0x82c06886dd1562 0x180413a87b9149e) (w 0x1b3c42a884d0db2 0xf1c1f286d50d6e 0x143c366885106f6 0x3bc3cf80dd0752))) (q (q (w 0x12e050805f07ca 0x160c410825d0b55 0x114411383bd004e 0x1b5c1d48a4f0416) (w 0x226436c86010c1a 0x1ecc06ec5c90d9e 0xf8c287800515e2 0x28402f83cd07f2)) (q (w 0x8941368ab681df 0xc1420f8583041e 0x65a0b6c899077a 0x3fc07d807b01d6) (w 0x2aa41de422d90f2 0x270420283570cfe 0x374337425d879a 0xf3412e83430ce6)))) (q (q (q (w 0x1b3c44c83a9149e 0x3bc28a800504bb 0x12e050805f0096 0x26a050c5351295) (w 0x1afa077c1a30336 0xf94406427f8e2a 0x64a149c04b00be 0x32446e419381d6)) (q (w 0x1e541278507053a 0x1ecc2878af101ba 0x17c1e683f907c6 0xa4c42187d50ef2) (w 0xdbc04240dd8096 0x13ec09c89910aa6 0x26f400480ff045e 0xa7406484ef05b3))) (q (q (w 0x17c1ed8507049e 0x12c3bc82931086 0x1e5412e851486df 0x1f5414980dd06de) (w 0xeea025c05f0096 0xcaa02fc3a9025a 0xe5c17f831100e2 0x97605b874681bb)) (q (w 0xe7c3b9429391ee 0x173c20b8415022a 0xeec1dc80250b06 0x1dca1b7c0050752) (w 0x28c4254853589a2 0x21dc24381e909ce 0x15d414b899d05ce 0xdbc1ed83e50eee))))) (q (q (q (q (w 0x226434486b7057a 0x1b5c36a80d101a6 0x1d7c28a89870d9e 0x33c149436f8096) (w 0x16d61288293930e 0x163421587f50d7d 0x16fe01385bd0b73 0x2dc46986dd077a)) (q (w 0x1b34002807101c6 0x1b3c44c86d90c02 0x19dc3c9820b0a1e 0x33c06880d31202) (w 0xf9412883a9130e 0x16d6025836f0b6a 0xee41e180dd0829 0x1b5c44c88510d12))) (q (q (w 0xea428786cf0d9a 0x172607681b881bb 0x3761b7804b01b9 0x25bc0e784290445) (w 0x7bc365862702ae 0x1354267811503ea 0xdf420c85cf0bba 0x1efc2c18581108a)) (q (w 0x114405d86ab0f66 0x293c1f283dd000a 0x1b64300860d0416 0x1b5435b86d70d12) (w 0x21441e1898701a2 0x73e1d485150d9a 0x1b741de85bf11a1 0x1b3c44c86cd0416)))) (q (q (q (w 0x73c3d441ef8a2a 0x293c4c380d103de 0x7643bd83a90a2a 0x12c1ed83e50f5a) (w 0x3762da800501ba 0x89c11288b10b71 0x7cc2f241cf877a 0x17a4139848d025e)) (q (w 0x107c03b86bf0a4a 0x82c2d183a3142a 0x256432786bb0676 0x2aa41a883750b06) (w 0x17c08980a9004a 0x105c47b84150772 0x226436c860d000a 0xfc36b86890d9e))) (q (q (w 0x143c36688510786 0x1e4a02fc9870752 0x76606787770cee 0x19ec08884090029) (w 0xb043828079011a 0x3a407681971582 0x12840de877301d6 0x289c2a980fb01fe)) (q (w 0x1d74283829d0192 0x18f20fac5290e42 0x342c18789108a 0xdbe1d48425060a) (w 0x5420380ed0215 0x1c1c1d283a70116 0x1e1c2828ac10656 0xbfc02c878f06de)))))))) (q (q (q (q (q (q (q (w 0x31c06083bd0d8a 0xc440028747016e 0xf741d483c3007e 0x19dc29480d107c6) (w 0x1b5435b81d903ea 0x17c1ed83e5019e 0x1b3442886d70d12 0x261c28786cf1132)) (q (w 0x1e3a085c04b01ba 0xf940ec81f50cee 0x1b5435b805f07b6 0x33c28786d70d12) (w 0xe8e06e804b130e 0x13540a882cb0481 0xdd41be84670832 0x107c3c486330a1a))) (q (q (w 0xc4421b84e1083a 0x10a60468108882f 0x3ec0dc88790ace 0x5640488050886f) (w 0x65c0de855289c3 0x3a436284e110f2 0x10a22b3c72501d6 0x159c07d88790582)) (q (w 0x1e1c2828ac10e0e 0x8c00e8071082e 0x1405b83b713ee 0xc4442686d90c1a) (w 0xf741d483c3007e 0x1c9429480d107c6 0x1adc0ec81f50cee 0xf6c1f280cf0daa)))) (q (q (q (w 0x214436b868900be 0x261c28786cf0d9a 0x18c00a86c4882f 0x7a407480ed074e) (w 0x1c1c26a84370656 0x1efc089837306fa 0x160c2c6838d0c7a 0x1c941f1803f0622)) (q (w 0x105c1de807105fe 0xea41e183dd01a2 0x7640fa8677000a 0x2264366885107ca) (w 0x1adc02f83db0d9e 0x143c36b86890daa 0x1c1a214c987019e 0x14145608567086e))) (q (q (w 0x10a400e83050f0e 0x1c439285290622 0xea41e18417077a 0xf940ec81f50cee) (w 0x1b3c44c86cd10a2 0x1b5435b805f07b6 0x33c28786d70d12 0x175c3c44429930e)) (q (w 0xa7c43c863d108a 0xc1443285830516 0xa7e39283a9084a 0xb04084801d0acd) (w 0x153c3838879011a 0x1e1c2de85051582 0x1c40708429053e 0x42c1d18417077a))))) (q (q (q (q (w 0xc4400286770e4a 0xf741d483c3007e 0x7d429480d107c6 0x1b3442883e503b2) (w 0x17c1ed86cf1132 0x1b5c34486d50d6e 0x12c4c380cf0a1e 0x55c492410b81ba)) (q (w 0x76626a81ed0596 0x21141ba837d1076 0x16043d9838d0bba 0x7bc05d8aa90b06) (w 0x1b5c344860d01a2 0x1b641f286d50d6e 0x21441e18987007e 0x42c1d4850f0d9a))) (q (q (w 0x1402580dd00be 0x1c14089838c83eb 0x2dc05d8aaf0b06 0xb1406881ef04a6) (w 0xf9436b8689019e 0xf0c4c3803f043a 0xea428786cd10a2 0x12c06e805f0216)) (q (w 0x7ec43c429f800a 0xe9c03e80a701fe 0x281420385c88747 0x33c3a787170746) (w 0xe341b9811300e2 0x2ec55485830f66 0x1a2406881ef016e 0xfc1f283db0dae)))) (q (q (q (w 0x1b3442883c3130e 0x17c08583a90a1e 0x7d4002804b01ba 0xdf40ec41f5853e) (w 0x1efc1c685dd108a 0x2aa42c185810f66 0x7d406881ef0176 0x1adc36b86890c1a)) (q (w 0x1b641f283dd0daa 0x21441e18987007e 0x42c1d4850f0d9a 0x1402580dd00be) (w 0x42e025898681bb 0x261a0ecc12b0869 0x3a40dc41ef819e 0xcfc02e832a83eb))) (q (q (w 0x3e425380e906ca 0xa7e2208421037a 0xd963c283d1130d 0xf46203840915c1) (w 0xd9602580dd06c9 0x89c0e780270b79 0x1afc21582f4839f 0xf0c013853907c2)) (q (w 0x234c11283bb077a 0x2264428880b016e 0x1b3422287470c02 0x82c28a86d90d9e) (w 0xea43cf825103de 0xbd639d87690f72 0x9c29e84310b79 0x8ac1de84dd041e)))))) (q (q (q (q (q (w 0x26ea20bc3a9044a 0x14c0d1819b0136 0x2841ba837f088e 0x23341118ab10c56) (w 0x160c2cf85cd0416 0x105c05480bb0b02 0x1b343dc83a904ea 0x226436c85a90c02)) (q (w 0x14543678855109a 0x73c1dd40a1807e 0x14942f641a3877a 0x107c50a833b0c8a) (w 0x96c2f641cf8626 0x10c40f686450446 0xdf43c684d5084e 0x82c0e786bb156a))) (q (q (w 0x88a12dc6370b12 0x201a1bfc273025e 0xea4180837f04b6 0x1b64300860d0d9e) (w 0x82c28a86d50d6e 0x96e3dc80bb1552 0x245a20bc40715c1 0x133c26b845503e6)) (q (w 0xd441ac86bb100e 0xea412d8959031e 0x1b3c44c860d0f72 0x1b6410586d50d6e) (w 0x73a0c7c0bb0a2a 0xea41bf841f03ba 0x226436c86010c1a 0x82c28a86cf109a)))) (q (q (q (w 0x111c13685ec839f 0xfac1e7864484b7 0x135c2688353089e 0x9cc0f98223034a) (w 0x28540e7880704b6 0x63c1dc83430d76 0x1b3c44c860d0752 0x180410586d50d6e)) (q (w 0x2ec2c485150db2 0x68c3dc8aa90ce6 0xfc050820b01a2 0x180444c88510786) (w 0x261c36c86cf0d9a 0xea43dc82f50a2a 0x2861b280dd0096 0x34430088990345))) (q (q (w 0x37636c86cf0d9a 0x24920c7c09b022d 0x73e25d89e70552 0xa4a17ac0151165) (w 0x276c085434387ca 0x2843ca810b8ef2 0x145452780dc86cb 0x33c3a380b70416)) (q (w 0xea44068343130e 0x1de412887d50096 0x3761b280a10f5e 0x42a1a1c3730769) (w 0x7ec509410b8142 0x9ac43c822302b6 0xe8c44480ed01f6 0x211408988270e3a))))) (q (q (q (q (w 0xe341ed884306e6 0x203402f83e50f66 0x18043ad877900e2 0x2dc36b86890db2) (w 0xfc05d85831552 0x145436688510786 0x82c3ea80b90752 0x1e5402580dd130e)) (q (w 0x231a02fc0a10216 0x65a1b2c2a903da 0x68a1c6c879005a 0x82c068822504ea) (w 0x226436c86010faa 0x21441e1803f0d9e 0x261c1d485150d9a 0x374050810b0f2a))) (q (q (w 0x4b2025c05f0096 0x141c512405f87ca 0x19ec10b805f0eee 0x33c071806700b6) (w 0x2dc3ae83fb130e 0x16c51a405f8ed2 0x324071826700ce 0x261c3bb80cf0a0e)) (q (w 0x17c3b483fb134a 0x7240ab405f8eba 0x3764ea88210143 0x12c3af88d700bd) (w 0x13bc28382d880bf 0x4b60c980fa8217 0x11608780450219 0x1120d1c0eb0519)))) (q (q (q (w 0x3ea022c1a3056a 0x81404242678346 0x99c07b82e106da 0x432133c1a3056a) (w 0xac413f428d8162 0x9fe12182450ab2 0x8ec35f844f0c65 0x156c177803f06fa)) (q (w 0x214443383bd0786 0x1b341f483e11132 0x143c47b89870d9e 0x12c1d4851b1312) (w 0x4fc53a831e85b3 0x12c1fd828f045e 0x233c0be431f8192 0x17a1dac1410502))) (q (q (w 0x223218fc8d7063e 0x35c0fa43cf80b2 0x12c1fd879e83eb 0x7fc15a431f863e) (w 0x249a08dc11b05d6 0x46c14a8285119e 0xfec18f8784850b 0x2c2c02f431f8096)) (q (w 0x7bc3a343eb863e 0x7be02f831f11ae 0x7fc26b848712f1 0xcac384839703d2) (w 0x13843c385050f1e 0xbfc18880d106de 0xef4490803900b2 0x226442886b70d8a))))))) (q (q (q (q (q (q (w 0x33c06382970182 0xf7436786cd0daa 0x143c4c383db07c6 0x235c1d487850526) (w 0x17c3bd8725000a 0x2dc16c87930096 0x17e1f5831f03de 0x55c2f086350635)) (q (w 0x11540e6804103df 0xea41e38ac9048e 0x1004366886710a2 0x143c36c860d0556) (w 0xfec3b442938096 0x7340f742d98096 0x158445f837d08aa 0xf0c01f88670556))) (q (q (w 0x143c36688510752 0xb640f7c04b130e 0x12cc2ae431f80be 0xfae00b81f486df) (w 0xc7c213c0cf1481 0x116a214c05f0526 0x110c0bc8801083a 0x1ffc2848141152e)) (q (w 0xbfc12786c300b2 0xd5c19d858d060a 0x30c06588f7077a 0xf040698429016e) (w 0x1415582931042 0xea41fd83ff0802 0x1b3c44c86d90c1a 0x17c28786cd0d3a)))) (q (q (q (w 0x772149c31f0096 0x7764268899083e 0xa4e02f829303dd 0xa4c0f783fb0f09) (w 0x38a02fc04b00be 0x26ac1674293816e 0x10041ff88b6863f 0x10a602583fb05de)) (q (w 0x18aa22dc87901fd 0xee405c80bb0b06 0x114c18d44a7877a 0x17842ac86350c8a) (w 0xf0413f82450486 0x63c463427f8802 0x63e15588fb0396 0x1496336827304b5))) (q (q (w 0x14c0c7815703ba 0xd7c2e7859d0bba 0x15f42c0858906a6 0x129c05d874d0b06) (w 0x16a43118005077a 0x1b3443386cf1132 0x1804155860d1266 0xd7e10585150db2)) (q (w 0xd7c2148aeb1561 0x10041ff8601000a 0x183413f83c701a2 0x82c52786cf0db2) (w 0x145436688510096 0x2b8a1afc3a900be 0xef41138357004e 0x249458385608853))))) (q (q (q (q (w 0x17a415887a6894f 0x9c0d0858d0b06 0xa4c21445678f86 0x3443cf807104a2) (w 0x9fc1e3835f019e 0x82c1fd83ff0802 0x180400283a9149e 0x1b3442886cf1132)) (q (w 0x12c28a86d90c1a 0xd5c2b3429380be 0x82c1de8227044a 0x9443a3435f800a) (w 0x26a2b3c79f0853 0x88a0cec1a7033a 0x17a408a819d01de 0xe0c15882af0832))) (q (q (w 0xf8c3d987a706ea 0x173c49b80050416 0x1674029856701df 0x2ec22885830afa) (w 0x33c068835f016e 0xa4c49b81ef130e 0x180400283a9149e 0x214436788990b52)) (q (w 0x1b5c34486cd10ce 0x17c02585150db2 0xaac0c78524833b 0x33c2b380050416) (w 0xc041ad8351078e 0x100419d827f00a6 0x188c10583fb07fe 0x219c42885a90c02)))) (q (q (q (w 0x12c36c860d0d9a 0x162422880b70772 0x15f42ce85830b9e 0x2e40028a4f0176) (w 0x22641d4819d0776 0x63e02f85150d9e 0x4820d3c0b70acd 0x2ad4184833b083e)) (q (w 0x9fe20a837506a2 0x7bc4c380cf034e 0x18bc31b818f126e 0xee41dd80bb08a2) (w 0xea4527820b033a 0x21443678899000a 0x145436b86890d9a 0xb640c7c05f0096))) (q (q (w 0x14c0778768833b 0x11442c1857d0b3a 0xea4527835f0176 0x1b3c44c85a90c02) (w 0x24dc36b868910ce 0x261c06886cd10a2 0x1b64002819d03de 0x63c02f804b0a2a)) (q (w 0x18dc13f876883df 0xeec05d84510c5e 0x67449b81ef0772 0xea4527820b031e) (w 0x21443678899000a 0x145436b86890d9a 0x200a025c05f0096 0x1b34433855b07f6)))))) (q (q (q (q (q (w 0x12c23c847d0a1e 0x14ec1f2880280bf 0x1b3c42a818f88ee 0x676025847d0a1e) (w 0xef440880b71421 0x7644ac41ef93ba 0x76605b8025046a 0xe8420286250c99)) (q (w 0x1f4c26781f7081a 0xcc419a84771052 0x23dc13fc4790672 0x20c428381ef03b2) (w 0x1f041988477033a 0x226402f878b0ede 0x82436a86b7109a 0x11f436786450426))) (q (q (w 0xea4287804b08f6 0x7bc2848810833b 0x11f40c741d993ba 0xb1c3e98828831f) (w 0x12c23e84770a7a 0x1b5435b86cf10aa 0xa244bb41ef8a1e 0x141c13f8a290776)) (q (w 0x91c0f788310a52 0xf1c18b8041103a 0x20d43a4819d01a6 0x1b6430683f300be) (w 0x82436a86b710a2 0x226423d847d0c8a 0x143c36683a90d9e 0xb8a0cec04b0f16)))) (q (q (q (w 0x201441883db12d6 0x21540ce87a5031e 0xea428786cf1132 0x17c41a878b0ede) (w 0x93c3c5405f8096 0x17e025805f0ede 0x20c4408850701e9 0x207435d818f060a)) (q (w 0xf0c0ec845905fe 0x214434e8209047a 0x226442688550c8a 0x1b3c36680d101a6) (w 0x11f41d4850f130e 0x1f0423d8479066a 0x1dbc3c5805f049e 0xcdc367405f8096))) (q (q (w 0x11ec23e83a90a1e 0xda025c05f0096 0x50c02fc4410842 0x6a413d40f5861a) (w 0x14fc29d825703a2 0x146c1f288471146 0x6761f9899a831f 0x213a0ecc19911b1)) (q (w 0x3643e741ef827a 0x230c0c7423d81ae 0x197c49688550dfa 0x99a0c7c3fb1092) (w 0x9ee14784ef115a 0x12c067818f1011 0x246c3e3427f9332 0x12fc4fc4293832e))))) (q (q (q (q (w 0xb660ad850d1452 0xdc0f081db0051 0xee41f982ff0ade 0x1bb442888a71092) (w 0x15ec24485410dce 0x9ac14382c11072 0x1c411e813f09de 0x14cc3a983a90192)) (q (w 0x12c067880907ca 0x7e41494029858a 0xa3c15e82e103fe 0x12c3a980290f56) (w 0x12c13f88410cee 0x9fe02588088053 0xa7433b84ef0479 0xcc610080a485c7))) (q (q (w 0x101c3694335832e 0xfec42f88488673 0xe860fb87188707 0xf6c14880c90215) (w 0x21ec05b827a8217 0x6b444944058ea6 0xfec42088950a52 0x1094085840507e6)) (q (w 0x20fc40487ab0522 0xa4171883e8217 0x76c0b940298096 0x1f3c2b9806503c2) (w 0x10fa0d6c3cf0582 0xc2c4aa44058376 0x6b420484070da6 0x1d4c117828708d2)))) (q (q (q (w 0x32411a84fb09ee 0x63c42081410a12 0xa440b827f13b6 0x32413d418f8096) (w 0x9ee14e8980835b 0x20fc40b840d8282 0x128c0cb45258096 0x168e42781968acf)) (q (w 0xa6014818f0a49 0xa2439582390b45 0x63e0bc817d03aa 0x230a292c14100e2) (w 0xa1c14945a390d2 0xcec47c858c8527 0x16434845b5908a 0xa1c11745b980ca))) (q (q (w 0x242423045bf8192 0x504478818e8b9b 0x175e02086ba831f 0x19922f1c6050485) (w 0xcaa2f2c31702aa 0x24241c3833d061e 0x1314190846503b6 0x65a187c05d02ba)) (q (w 0x8cc11782150272 0x17b2309c287070f 0x1a742da462583e6 0x54c22c462790a2) (w 0x35c36244af895e 0x193647683b88c57 0x193447784d90cc1 0x1e42330c4890772))))))))) (q (q (q (q (q (q (q (w 0x1572014c0290096 0x3b43694665839a 0x1364377853a8cdf 0xc041dc864d11de) (w 0xf643694673892a 0x19fe23288228cef 0x1b1e2548af51045 0xa2370c4c10ae5)) (q (w 0x158a014c04b1172 0x198c49686a10dfa 0xc4c20084b50786 0xce620483388ac7) (w 0xc7a382c13111d5 0xc441e142ad855a 0x1c5606c8992863f 0x293238ec4a908c9))) (q (q (w 0x15ca398c4010626 0x11023a6c11103ca 0xcaa3adc143061a 0x12404980150616) (w 0x145a024c7cf0eaa 0xaa408c475591ce 0xe4c12182231352 0x197c306860110aa)) (q (w 0x1e1e10582750cce 0x1e3631186010cd9 0x199c32f86010a2d 0x1f0601387b68a2f) (w 0x1f0e27384f30885 0x2af23e2c143061a 0x215455582230862 0x82c1f2827511ce)))) (q (q (q (w 0x9141bd85d68f8f 0x175e1d483c71092 0x175a3e9c2c50af5 0x168c49a47d58416) (w 0x44c34345a387f6 0x20163df8b048d0f 0x5e40b1c1d502c5 0x123c3f1483382fa)) (q (w 0x1ad43df833b048a 0xc5c3aa8aa90c0a 0xa405c820b07ca 0x2aac3648abc8fc7) (w 0x2e43ea860510aa 0xf9413a85850176 0x213e42483f507f2 0x1f8a434c1510489))) (q (q (w 0x1e1c1e3884907ea 0x9d42c280bb0752 0x22923f1c02907ca 0x270c3df88ef0a3a) (w 0xe643f180d31552 0x2ec05c83a90736 0xa41f282750b0a 0x29e41fc87e2910b)) (q (w 0x1bc4165878c8fc7 0x2bc42478abd09ae 0x1a0c35a841b082a 0x1f8c06987550b06) (w 0x161405d80b90416 0x221401483e504ea 0x22163d983b88fc7 0x40e096810301f5))))) (q (q (q (q (w 0x1160ff82df0089 0x7fc16f81a301f9 0xfa41f088d881fb 0xb7e2ab8576825b) (w 0x2a8c1cb84a910dd 0x107c18888230656 0x214435f83c7083a 0x1afe244896d0dce)) (q (w 0x1b9c30688510bad 0x21be05c820b0de2 0x253c302865f0bad 0xf9443785410442) (w 0x21be05c84890416 0x1a542a082210869 0x2e443786270dce 0xea41f286730912))) (q (q (w 0x4bc4eb88d88d2b 0xfe4429869b086a 0xeec43d89490cae 0x136428e851f0d2a) (w 0x198433982ff0d7e 0xf943e683a90912 0x1a5602580290416 0x1a5440b80db01e9)) (q (w 0x20e4067883f003a 0x210411e804b00e2 0x1afe025827f05be 0xea433083050d29) (w 0x11c17b469587ca 0x121c0bc84410eb6 0x21be11485410256 0x64e437826b0325)))) (q (q (q (w 0x2c40388695102e 0x18043778111021a 0x21ec32d88ef07e6 0xaf43a380b70776) (w 0xf9402587530752 0x210441c80290416 0x9fc41f87ab05be 0x12c3e988810d7e)) (q (w 0x160c2c6880485bf 0x19cc4b683050a3a 0x20161f283a90cc2 0x44408680b10325) (w 0x15a2058c0b70ea6 0xce41e184150616 0x201440b80b107e6 0x82c06880d300e2))) (q (q (w 0x180442886830dde 0x196c328889911de 0xaf43a380b70776 0x20fc1f287cd0752) (w 0x22042bb883905be 0x1eac014827f0d7e 0x2512058c04b0fa6 0xea428d86190992)) (q (w 0x219c341841507ca 0xea41dd86511132 0x17ea0c9c3fb07ca 0x168c42042df857e) (w 0x2ae2264c3e504ea 0x105411187bf0856 0x1bc43738af10c02 0x34c55e8aa90b06)))))) (q (q (q (q (q (w 0x19cc24486610d06 0x1f341d487c70d2a 0x2ec05c820b0096 0xa413a83e50b0a) (w 0x2ec3c3884e8ad3 0x17ee13a83e50b0a 0x29da1a3c3470829 0xfe41fa8af1039e)) (q (w 0x1ad431b86b1068e 0x2aa42c186050d06 0x17ec06985170eaa 0x2e405d85690fc6) (w 0x155c41c820b0b0a 0x9fc1f280710992 0x1eac13a87cd0752 0x1326014804b107e))) (q (q (w 0xb144408753106d 0xeec44d84148a2f 0x1d1c0678a788ad3 0x2dc1028719073e) (w 0x21041fd81930a2e 0xa0a28bc2c51102 0x20e440485170ea6 0x12c41f80b11102)) (q (w 0x2b8a058c4c9058a 0x2b52141c3170626 0xc4438e44c982aa 0x155c16285788a2f) (w 0x1c6410289148bf7 0xf6c20a8397073e 0x8f406b80c70206 0x1a0414b81038ea6)))) (q (q (q (w 0x2c4067884910a2 0x982330c3fb0096 0x148c25785ed025e 0x213432286a10be6) (w 0x197c33183e307ba 0xea4424887b0e62 0x12ac20f820b07f6 0x22c429085b48ce7)) (q (w 0x774322890f0d3e 0x1bfc37b86f90c02 0x82c1fd83a911c6 0x16d633980d1083e) (w 0x1acc34ac39f09a9 0x7a4102869d0e32 0xa8c11f82e1132e 0x208c25586730b6a))) (q (q (w 0xa9c06087cf001a 0x2c4014821d052e 0x1984212804b0f9a 0x20243308747016e) (w 0x17ec3d588390096 0xe0c3d545fb8096 0x20e2330c0cf1012 0x1a0433082970206)) (q (w 0xfec067884910a2 0xef2330c04b1012 0x226411385bd004e 0x115433f45bd91ce) (w 0x15840a883110952 0x1bdc120895d0ce7 0x2dc2de86050cbe 0xe0c06980d10e8e))))) (q (q (q (q (w 0xea43d5820b0556 0x19fe40483fb0f9a 0x1a7e3a382a714fd 0xd041f6808501f9) (w 0x68c08483910816 0x7fc10282dd008a 0x11615382970e12 0x3f62ab87530d3e)) (q (w 0x17ec40b86610cfe 0x1c402580b10052 0x179455482248213 0x17c432582a504da) (w 0x239c0ee86450676 0x82c05885330752 0x1c620d1c41f0052 0xb760f481f711fe))) (q (q (w 0xa9422a816109a1 0x90c50a8245078e 0x68c302865f0d6a 0x82c1d483f907ea) (w 0x19ac42c43418052 0x9b42f984d70772 0xb3c1a58411081e 0x18a1a5c89905a6)) (q (w 0x1c641d382e907da 0x1d4c0f481f705ba 0x1adc30d834a85bb 0x82c121860910a6) (w 0xaa42ed88d885d3 0x22641bf82e9054a 0x1ef2174c20b11ce 0xa94154857302c2)))) (q (q (q (w 0x181435a82430546 0xd04411850d05d2 0xea41f983f907ea 0x210429487cd0a66) (w 0xa410580b10096 0xb2451b80fe85d3 0x4ac017822304d6 0x90c122815102f2)) (q (w 0x2124333860d0c02 0x8f406382dd05d2 0xea401480cf0416 0xd0602580b100e2) (w 0xd2e22184231065 0x205c282830d0286 0x2c411e80d90682 0x178a1a0c04b00e2))) (q (q (w 0x68e014820b0346 0x239c0ee816d15e1 0x2c429980290752 0x7dc169416d87f2) (w 0xc9c02843918226 0xe4438c8ad10116 0x762028c92502a2 0x24452881970602)) (q (w 0xa8c152811102c2 0x18743028a1500a2 0x34411841f02da 0x2dc06087cf0072) (w 0xfd4153874705be 0x1f3410e83f307f2 0x20e41a080710ea6 0x2104404820b084a))))))) (q (q (q (q (q (q (w 0x2c42998109112a 0x5b602583a90052 0x34415481530491 0x2adc2c685ef0626) (w 0x22c41dd826d0fea 0x19140ee837f044a 0x14cc1d488e71132 0x107c014820b0162)) (q (w 0xc04182828283b3 0x107c1d4816114a2 0xeec16488e882c3 0xa940b083dd1412) (w 0x24dc42280d100a2 0x181432f8a151092 0x3441181d90c3a 0x2dc06087cf0072))) (q (q (w 0x1f3410e8747054e 0x109441c834100e2 0x225442088090416 0xa405885330212) (w 0x5860b6804b0752 0xc0b6c3e30c51 0x22642de83bd0776 0x154c25086d28493)) (q (w 0x3b407980f10126 0x144151810d0222 0xfd4124861d0c0a 0x14a43e683f307f2) (w 0x82c40b85051072 0xe405b83a91012 0x39c2e085d281e7 0x9cc136813507ba)))) (q (q (q (w 0xeec00180d10b0e 0x22642de8225044e 0x9261d4820b11ce 0x19ac268844f1501) (w 0x17cc243827303e6 0xf6c1f1855311b2 0x2b4438c440b8a66 0x102a227c397073e)) (q (w 0x21e4227841507ba 0x2114152831109c2 0x1ad40288a15126e 0x1874302865f0d06) (w 0x1d4c3e680f30492 0x2dc10585050a52 0x1f3c03988230072 0x1c415387470182))) (q (q (w 0x20e41a083a90052 0x2c429988951012 0x4244208161102e 0x14bc16740518096) (w 0x42638e882281e7 0x2b4c37d86b71541 0x17741558933094e 0xb1c12141618b02)) (q (w 0xa410583c105d2 0x89c13981348683 0x48437b440b844a 0x107c2b188e30676) (w 0x113e18889368243 0x238c2b081510d8d 0x197c37b8933126e 0x25ca297c5bd0c0a))))) (q (q (q (q (w 0xee443c819707b6 0x1814411889905b2 0x2c41d482430346 0xa410587530f9a) (w 0x27ca2c3c04b1082 0x44446c80ed011e 0x1f3415182a5021a 0x4ac2a381be8b83)) (q (w 0x9b403d822301fe 0xb6446c8879032e 0x1814411830111ce 0x170412181a30b0e) (w 0x82c3a987cd05be 0xfd41fc83f30052 0x1c640f681f303d2 0x14444082e903ee))) (q (q (w 0x9fc1fd88411072 0x8f22c3c04b0162 0xba4038858705ba 0x14444080b11072) (w 0x38413f83fb0096 0x73c26742dd80a2 0x163c20f86050d6a 0xcec24583010c9a)) (q (w 0x161e35887b30f7e 0x16342c7c3050e09 0x3442c385db9552 0xa41d482dd01a6) (w 0xfe402888810f9a 0x9fc1fd883907ea 0x18c3e742dd8096 0xb4c01c80ed03d2)))) (q (q (q (w 0x1c640fa81b90746 0xf8c20782830d76 0xee41e3839107b6 0x214c44c892d0c36) (w 0xea412186050c16 0xfcc03887530f9a 0x135a031c3f507f2 0x7cc32b81b98d6e)) (q (w 0xcec2f483b90926 0x2aa42c187b30f7e 0x792249c0bb0172 0x1f1428185730846) (w 0xbec24980390f9e 0x44405a80ed01d2 0xa8c15282a9021a 0x82c3e6821d00c6))) (q (q (w 0xfd41fc83f30752 0x20e41fd88410a52 0x2dc05885050096 0x18e01480bb0172) (w 0xe542a385c90da5 0xf1c25483111472 0x182c35b892d099e 0x20e429487530c12)) (q (w 0x3b450742fb8a0a 0x90c151810d0222 0xd64343871905f6 0xedc314834f0736) (w 0x2ec06f806305fe 0x220410587cd016e 0xfcc1d4802900a2 0x210441c83f507f2)))))) (q (q (q (q (q (w 0x205c058827f07f6 0x90a031c04b05ba 0x9b43068683136e 0x2a2c32d889904e6) (w 0x5b217dc20b077a 0x226412483bb0002 0x12a451c416d8752 0x1b4c1a784a10e72)) (q (w 0xcac07683970712 0xa8c188810d0222 0x1ad412183c701be 0xbfc0b686050cbe) (w 0x1f34299806305f6 0x144440820b00e2 0xfe41f983a90052 0x210441c852907ea))) (q (q (w 0x2c4282827f07f6 0x18e02582dd102e 0x1e34550826d0925 0x18343df820b0482) (w 0xee432b86b70cb6 0x124a0b6caa90f66 0x5b60b682a50552 0x19040c186690c89)) (q (w 0x7cc079438995a6 0x54c12d40f384e6 0x162410588e70712 0xc9c27087ce84b7) (w 0x151c191819703ea 0x28e4224813d0286 0x7a425481cf02ee 0x96c35a882f099e)))) (q (q (q (w 0x1d4c299824102a2 0x205c28285290416 0xbfc358807105be 0x1efc19d835901e6) (w 0x7d642088390f9a 0x111c41782cd0835 0x182c47386b70d12 0x3cc0fa86050c12)) (q (w 0x1a1c38c87bf0416 0x20e43e6833b06b2 0x664046819681e7 0xa8c15485c10222) (w 0xd64343871901e6 0x2aa43d9833b02da 0x1d4c3e680b70176 0x2c441c83f507f2))) (q (q (w 0xb7c06880d305ba 0x21041f98063019e 0xa413f83a907f6 0x3ce02580511102) (w 0x7d610081fb032d 0x90438c815102ee 0x26dc12dc7530722 0x23ac139826d0256)) (q (w 0xb3610587cd1516 0x1c6409e8771032d 0xc8e3a9839104b6 0x22c0f9809b0e31) (w 0x1243e788d9072e 0x74181801f0042 0x17a200fc0870f9a 0x16342c1882f03e6))))) (q (q (q (q (w 0x44407680e9003e 0xa8c15282a9021a 0x1a0c35a82cd0646 0x92430e86050b4e) (w 0x34c06882df01e6 0xb7440b8063019e 0xfe41fa88411072 0x1c43e683f307f6)) (q (w 0x144440827f0416 0x7e02583a90052 0x129c328845514d5 0xea457283b90ac2) (w 0x127457682ce8043 0x5fc0e18623109a 0x129c56986ff0dee 0x841f187b30ac6))) (q (q (w 0x2c429983a91266 0x177455486ab0556 0x2ec1c180d30b02 0x1e9a024c0290172) (w 0x1bfc1dc895d07c6 0x182c3068899125a 0xeaa031c3a90c0a 0x18c02482030de6)) (q (w 0xe0c0698aa90556 0x24bc49040498052 0x2b942b187a7094e 0x21e01483a90676) (w 0x2122079c04b1071 0x22441c8417f8db6 0xe8c33742cd8226 0x27bc0388753086e)))) (q (q (q (w 0x107c0a987c885bb 0x1a0c120837f068e 0x2264306860110a2 0xc0e105865b0ca2) (w 0xcd2166c39f0599 0xe9404782df023e 0xb3438c82dd0812 0x1c43a9817f019e)) (q (w 0x12a420e8462866b 0x161c32583850c8a 0x13421c2c20b0f7e 0xb2416582230862) (w 0xf741d584bb145e 0x208c28683850666 0x160c0aa80410076 0x6242f785e90d5a))) (q (w 0x9141bf81510b5e 0x183430088990d6e 0x2124333865f0cc6 0x1f3405885330752) (w 0x2ec05c820b0096 0xaa415285570052 0x77 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,1031427680908943508),(5,1805979735667294212),(6,8523422683936004055175),(8,119860593524869),(10,119860593524871),(12,119860593524883),(13,1040433780048076967),(15,77679719387175579785289813),(16,127541367714262160343710215989046404982976317010691841951468412934),(20,6235476935654773530676),(21,1711437685778645052),(22,120958897053844),(24,108313439240333),(25,6896247072506069346554818867683349),(26,73753182891143742128226472),(29,190829092141103393385314012348415784727195267612459029),(33,21104030009139818081447655068085469228),(34,349852481315607576118639073160970326048903),(36,126472415593200709871543765550798671426456117773344789),(37,66527433515093),(40,77680273073225667711787093),(47,76170776127303093832450181),(48,6789194545579271790725),(49,555392499129436203248796644688209918836798),(57,1148544913941799047),(67,167856229626106673764378194836919460480935415532408529842793332742),(68,9445881505701604638870),(78,67628085788694),(79,12987079838376689066064),(80,1324114369768120326),(85,10000318560),(87,130869245464505973024653331),(88,9297920179767735935061),(90,12081062043),(94,17614096554156082120668584884350394414),(110,11438305440071300571142),(119,167861353046977336661663371577769518933709517962175186405077458952),(121,61579631190101),(122,9298190430382947631237),(126,42706581381255021742315642162200436856),(129,58489946785110874774844195211783708766),(132,891803993738436710),(133,30575915437652540435674372346367967254),(140,32040223829836485148057604),(141,9445602263833815359650),(142,544968543817842724),(143,936844941103079560),(144,305313447961259010765598157454120268722421144805163058),(147,1098979476296196244),(150,2535563671855448907461402672087084),(153,1112492474403037332),(154,1315106069726666756),(155,13134550211474074664996),(165,76473302878739515617616004),(166,9371945897976021762183),(167,119989023840511190087385094),(171,1324114368627269638),(175,29319919527907518755242016),(176,28318010474431262616013807024589058735460065525764),(177,126455716831366),(181,1652879341253935148),(182,5675149824730061198921392215005391326691539042282322494898182),(183,15089828501747421822980),(184,14093884496543895789647),(191,3468379745758382276630),(195,222108194734179),(199,9335083926778918805640),(201,38388006967742993730805780),(202,8215262291120861381497029038063620),(203,102266259734690),(206,9408965512751395758175),(209,126472324182443418669430624081791036732834926626848790),(211,761190806840672277),(213,128452353101016640017170444),(214,869295895300350114),(220,15680241428791619616816),(222,130306893258900),(229,170427658133519),(231,906265805156997957200971833397),(233,128452426897000134244352014),(235,8032096676863346030010875498766402),(236,38092271007425860452061776398172516583101939482630),(238,126034354081518715711144013),(239,113260906021007),(241,11438233373679492153362),(242,16040902799),(247,1139536614974136489),(248,14093884498192559104071),(250,837766848812695697),(254,869296994543485073),(257,1720444883154198590),(269,767548818697306953360269688836),(271,314474552673922235021151223861),(278,9335043388883439091857),(279,846777897163456660),(284,1022420481855627428),(286,10134519928),(292,69288037761435769936337495100936585222),(301,3568541212807860701648161476651279808238960690),(302,101166412382229),(304,3969686470582679748221268326546125840978395172),(305,9298023808193998979227),(306,9371945894126522908814),(307,477901681466855204862901256324),(317,139100570427556),(318,37480611406061045989883948),(319,57181047808085),(320,1031430430090764457),(321,2150190460839210870385628521054212),(322,9445872482560236658850),(323,103915996954786),(324,1139514621721690274),(326,999903580948439187),(329,1148517422460141730),(332,4612194975767178092576),(333,9445872477612233072813),(335,41875327083777552574520126821134139524),(336,1148553160883421371),(339,101166412382341),(342,115464222261428487545389103),(346,106115691282594),(347,1148524020670759074),(348,828755251175686193),(349,1720444882952806462),(358,4169401061503622692881),(363,115465033918169381509677135),(364,1148544913472086185),(365,1661881595122647120),(366,5213210694030673753269116100288632),(367,140202632241302),(369,1139511872942579832),(372,15438516145080413731613365404243984039305856548886),(374,80273342496835),(378,119860593524904),(379,887298196832829572),(380,896305396087570564),(381,10323037385189537887324591704884040055640373248020),(382,124804368744580),(385,2427728133004710766244780822457325768720096343973048000518),(387,1459212463857246212),(388,1459221259950268420),(391,76775312968212887859421316),(396,7261909808262209505806627541467175),(397,1468229558850871302),(399,1540340480276619346),(401,1961826285143450982098008303623978330976019807454787780658),(408,7674624750317173063816),(410,192333526950168813941487009037881050516320528590422066),(411,1878068121400131637),(412,140202699489400),(413,15053020595190753755202),(415,923326993851793540),(416,231984978393305991591020470014132684863828919480492093),(417,139654017171535),(418,932334193106534532),(419,58492969205788484080612352138458841094),(420,986377388634980484),(421,604183957406390943816344469638),(422,563016479982395452),(431,285877396580008239671250844096035306747626001069654022),(432,128452353245149422426816524),(434,544997681681260576),(436,112713163833498),(439,14093884496544566591535),(447,11363649248705133297709),(449,4685909891720541642774),(451,604171565474004528048507207828),(454,9335043388884110295188),(456,11806425167262682431505),(457,15385147558008279416877),(458,1071978770998018193),(462,12987070831176427241489),(464,648584324622852145),(465,626464158362407491331882623112),(469,1531277205727518788),(474,69218124444911820720062600),(487,101166412365959),(488,140202699489376),(489,126941712488478997090025498),(492,140202498285778),(501,122060555845779),(507,4685909893919564873760),(514,9003042556542427963556),(517,762659319474267695125717221380),(518,1139536612155629737),(523,1148540514352070752),(528,16913375373),(531,99517144924183),(532,106114214707348),(537,107598567378292548068548676),(544,129757741613220),(546,9408978994412817555618),(547,6247229765882061438279230744051718),(551,1540340480276619349),(552,123626574292487311370657813),(557,9335043388883439091852),(559,14020088513049668362285),(562,130857387475110),(564,125906229469331),(570,3763487110841554223108),(575,680110070025592902),(576,14462814842529937571886),(577,1711436585125814331),(578,1720444884832075841),(585,5675149824729787089304978329970975553977778729748644059324422),(589,33853944789819434383802372),(591,13429788191944442740780),(594,130307430383788),(595,7748648080280028711807097214771206),(599,13208377720715449483311),(604,13503521126143398363182),(605,13503584176538181550126),(609,1697904893777821703),(610,1040432680804884615),(612,2150190453584585906418744278794244),(626,1909593318791725106),(631,846777897163497605),(651,127004733988935),(658,9335083926778918805666),(659,3539065),(663,6378271045578257445612668158721734406432994909930946323169286),(666,13577560303468016369712),(667,15089914069593136472110),(680,1153060608667254972),(682,869294245496037512),(691,9335119980315284979874),(692,29319919527918515348176916),(695,1153061708313116862),(696,131401304367238),(702,1751936540138848260),(703,869299194036617277),(704,1769950938648330244),(705,1787965337157812228),(706,4612100396326377136148),(707,305313356617406677584125194999881606724252498112553013),(708,1823994134176776196),(709,3318039),(710,1842008532686258180),(711,3726625153941189591045),(712,15385147558008749203476),(713,14020088513050473570349),(714,9445881521099197178046),(715,11400650838089163833364),(716,990895282047819909),(717,176475777441830),(721,38388006895682650913644604),(722,114859316620739711664037924),(724,3547409),(725,129660504256460463429287955),(726,1751958533056086060),(727,1769972931565568044),(729,3252501),(730,11601929382714764521210639926305426591733244141588),(731,3318037),(732,1135000024628928636),(734,69288037731723697135179020372218626054),(735,828761848916770978),(739,3318043),(741,1148522920823586978),(742,76775866384068990255808689),(744,3350817),(746,3252517),(747,56830784619348350871507127334152060932),(749,1012665480648702158241653735430),(751,3252519),(755,14352044320389790793794),(756,1783483730447679532),(757,14499618272979467206722),(758,1819512527466643500),(759,1842030525603495980),(760,14794766178158820032578),(761,14942340130748496445506),(762,11363649248705133256724),(764,29319919505397767626555414),(767,12950091770787864870978),(768,3547445),(769,37783433305411993916112928),(771,3137847),(774,3547447),(775,1153061705292939448),(776,179776997064803),(777,73751264213558706180472980),(779,38085074315869460290191404),(780,14093884498193632993367),(783,4464580475937112850464),(784,1711436585125765173),(785,3547457),(786,122105677222655503525879854),(787,4605248180502201430216288426346504338872090628),(789,810730955048255540),(790,3318085),(793,262474119257666047147430658054),(794,3318087),(796,68629144009654251201440942259461283910),(797,124826092304153396034289690),(798,14610298737421724516418),(799,126035018123768025208995866),(800,224307217989731),(801,1148557008569901229),(802,1878068121400131634),(803,1896082519909613618),(804,1945622115810689074),(805,14757962780698666025018),(806,267426484283635825972804730948),(809,15385147558010427047996),(810,14020088513049064480837),(812,1531305793096949828),(814,111225344837124888371527727),(818,14093884496541143916583),(820,15053110685878018850874),(821,14905536733288342437946),(822,435612606965043340591911241923478046261254),(824,262474119626695511910847709250),(825,115457101786675445506752551),(826,80273342496875),(827,9408830384972439847032),(828,1135026966690889852),(829,92368775725188),(830,1026900988382969956),(834,194071923400805),(835,34156139369260889183625233),(836,3514721),(837,80273342496852),(839,864771401797632064),(840,1134987379439861884),(841,1143994578694602878),(842,111225344864159682556985361),(843,1932097572764876880),(844,3449189),(845,3481957),(846,3383655),(848,3481959),(849,7748766872050630666602952947974206),(851,8276094662233603991441755060322336),(852,56494461720635688689786308427396980797),(855,80273342496880),(859,3481969),(860,80273342496854),(861,30830486412040401280090116),(862,1126004373065261234),(864,1035908187637710950),(865,80273342496864),(866,810728206269186100),(868,37783101318059662709923844),(869,980482667179423296885994389537),(872,1697925787183579228),(873,119860593524856),(878,544992733543440404),(879,8449437547607555735699),(880,77078245480477032680243375),(881,1026919679208005684),(882,1144039658134380649),(884,1148544913942036646),(885,1134975283939319909),(890,1135032458745421929),(896,12544348973408069525524),(897,125352446599252),(900,69218124462923470450475144),(901,126451958227045),(906,138548599619708),(911,13577312605488242360365),(913,887275652884635668),(915,15053034108739421585474),(917,8449455565305607004329),(918,4685896380921659506710),(922,544994935452770340),(926,227056332455986),(928,14647106643978392584196),(930,4612231016111485501508),(931,101166412382356),(933,9002857885867424759941),(934,77078245480481431733387414),(936,14021056788617746849869),(940,101166412365847),(941,129757741392005),(945,1747442840008957956),(949,125355600846953),(959,3732411546100996222423198870577244),(966,71946493676246669305866396131615981574),(972,262468981064678267941168398340),(979,8276168942867201469388755357417534),(985,123314344747336099095494722),(987,15384967400829514850324),(989,9445881522749001416894),(991,123314603042287727034376258),(992,126033652911562739270451205),(993,135805055565988),(994,135805055344773),(995,126035128835760413234176053),(997,2535563670948496279326200072478766),(999,80273342496888),(1002,56830784619348350871507128983419502596),(1003,981897982156251301),(1018,15053110685878018875453),(1033,1711436585126035507),(1039,869298094323564692),(1040,170430141284371),(1045,990904630581239956),(1047,555401969594952438438998576675246869856304),(1051,1153027619828400290),(1058,12618036870511105556559),(1059,1720444885033271358),(1060,1540282755446382614),(1061,1067478470777864340),(1062,3416421),(1064,3383639),(1065,3383607),(1066,3416445),(1067,37782916796576829731733536),(1069,130857387319462),(1070,15385147574503235821645),(1071,12655038445049581412374),(1072,1860038328989302806),(1073,170428463489046),(1074,9445872501804106219668),(1075,3383679),(1076,170435509895190),(1077,103366240919692),(1078,10134519892),(1080,12416622656),(1081,25703686248),(1082,3137657),(1083,9408979022452780179644),(1084,139100905914530),(1085,3468402264857574031380),(1086,3121473),(1087,13208364209916567248966),(1088,12416122944),(1089,1148524018187550862),(1090,8276064949556708862546436250173506),(1091,1589822351347458070),(1093,12416622712),(1095,15385134050510213890067),(1098,1157494381789249600),(1099,12654961887705280823366),(1100,3416405),(1102,3448953),(1103,544988887400448032),(1104,29319845709414273399390228),(1105,1720444885033402462),(1107,3449173),(1108,1535756613347213332),(1109,115465033918161135642271766),(1111,3407993),(1112,11363649242107861958661),(1114,544983389372448788),(1116,12416122932),(1117,9445881522748867313852),(1118,29319919473864323226796064),(1119,1697926884815781926),(1120,1720444884831944769),(1122,544971293066657824),(1123,544971293200875552),(1124,1026887242541228128),(1125,4686035998006323879974),(1127,869296994543542434),(1128,66524010545172),(1129,169328347742228),(1130,126035018155287723565793317),(1131,12415664180),(1132,262470492037476332793191841836),(1133,1098981675520925843),(1135,130307430523052),(1136,9999908916),(1137,14093884491596093440062),(1138,9298258017367942070468),(1139,3416373),(1141,3136315825087020564500),(1143,3514709),(1144,101166412488840),(1145,3449209),(1146,981897982156210240),(1148,13209409045030117236743),(1149,1720545490481061935),(1150,1400689310483333182),(1153,115465033918152339079282710),(1154,10134519894),(1155,563017031751532604),(1157,1396185707835703334),(1158,2271904730338006202848682145497134),(1159,3449175),(1160,9445881522749001547998),(1161,4686022485557972975654),(1163,421967749342159461738097653846165642330116),(1164,106115557081250),(1165,1148555905367113890),(1166,169328817643556),(1167,12987016787981905797152),(1168,12618144956902162448454),(1169,9335151505515361181892),(1170,170428463489062),(1172,153825243944818341567565991144043246395436),(1173,841872979896949730667626405970),(1176,1711437685778645084),(1177,1396185707835727910),(1178,1711437685778513980),(1179,1540282755446382662),(1180,3210102802481169088534),(1181,63478344906699133715569547204308222012),(1182,1139516821281816738),(1183,37783433282889047305846804),(1184,1860055372158091323),(1185,1153061707238989974),(1187,114860497212369227316109332),(1190,208924121587772),(1191,1032479775865302696979031826468),(1192,1720444882952634419),(1193,77380661402821424854696098),(1195,9408965512754617868478),(1196,30225949706249592599789572),(1197,9445881522749001547966),(1198,12618144956902162473030),(1199,170427859386390),(1200,1540278906014556182),(1201,139649251811423),(1203,1445708812874547232),(1204,101165002981399),(1206,14020088513050473963612),(1208,945894393560867997995703713830),(1209,990895283725566097),(1210,1387176309222187044),(1212,76473561164703735578198178),(1213,940890047122979238019804659749),(1214,8781690619463803961513),(1215,32040297616812779986280454),(1217,2809977),(1221,15435874387),(1222,1026940575633997924),(1223,1022418282630906004),(1226,17614096554156082120664081284723015724),(1231,32040223973969267557703684),(1232,32040223973969267557703701),(1233,93701196901652660139024406),(1235,208915598762076),(1236,1711436584052072507),(1238,32040297805993102333558828),(1239,277330608654923736974124138512),(1240,1603340298196131876),(1241,7231862348606625349765),(1242,170427591024662),(1244,1711436584051941421),(1246,1098981675319574697),(1247,13208337187768711176199),(1249,3791296842547965798877896812522907600360095748),(1250,6896281739058667973788143892611076),(1251,886471457437845056170932953120),(1252,1513271053555212304),(1253,210015244607582),(1254,14905446628856175214636),(1256,76473782561665818245431444),(1257,13208337187768912502791),(1258,170430141087763),(1260,134702322122836),(1263,1720444884026376251),(1264,66800715437450194964250757),(1265,2271899778577775274351287710793772),(1266,15053047628335000698926),(1268,119860593524822),(1269,9408947493957323702462),(1270,1531274456948449348),(1271,139103053660280),(1272,1040445326530584712),(1274,1032480380770938865661940244562),(1277,111225787599528250737033264),(1278,12987070831177568526368),(1279,1098981675520925859),(1280,9261364504478491115668),(1281,8449491592453157101716),(1282,119860593524848),(1283,2398355985747843350550),(1284,29319808824936074953621524),(1285,15385021453372368724036),(1286,792713258406576263),(1290,1396172513696170031),(1291,1396172512689307655),(1292,13208337187768711651407),(1293,14610298723676822290476),(1295,14905446628856040955950),(1296,14020088513050138124341),(1297,206716307038309),(1300,1148555359436914863),(1301,75566940623001157042061458),(1305,111225344855152483302244369),(1309,309514329740872988338164072470),(1311,101165137199237),(1313,92367097765991),(1314,126455112474729),(1315,4605276765716465124106420426129301742576713772),(1316,67102983902949884310978694),(1317,572025880273731649),(1319,1697904893777846279),(1321,13134590746619634556964),(1322,114859759342597481028755488),(1323,4549814823296755220680847943430616209927749636),(1325,544986138151632964),(1326,3088695),(1327,66523809234966),(1329,66524614664214),(1330,169328817643540),(1331,1099005318040944804),(1334,3375225),(1336,544983389372465174),(1337,140203236540623),(1338,10134519904),(1342,3210030734989714432004),(1343,81922609938552),(1347,14093884498192760496193),(1348,828755251310133381),(1349,25692699239116721896177684),(1350,1441221704109490224),(1351,1396185707835727894),(1352,138554371571901),(1353,12987016787981436035104),(1354,129757741613093),(1357,11806479192865823432736),(1358,119860593524820),(1359,10000318548),(1360,13577312602188096593959),(1361,1148548762367180998),(1363,314468809833471633322033012780),(1364,15089819494550180372486),(1365,15385147560759206117436),(1366,34714098371530974360876913147404806476809793323014),(1369,15053110685878018891834),(1370,1468229559052197894),(1373,1531305793096966229),(1374,14020088505352482988085),(1375,6124994650490130194503),(1376,500954135271504628008950114568475656069137),(1377,9002961468658854166676),(1378,1720444884026613847),(1379,1139536614974202029),(1381,1540282755446358035),(1382,2576128491667288936085707345477676),(1385,30830043577577798159613956),(1386,262463237744553761983627837444),(1387,1747451633954234372),(1388,152464114477142015958780054190553332850734),(1390,13429788193594314104876),(1391,14093884489945752133694),(1392,119860593524832),(1397,421971239011997594219998423206643347464245),(1399,2435204417556077133828),(1400,119687567288493311217205314),(1401,9408979019154983493822),(1403,1711436585126027349),(1406,122059146903687),(1407,122058542735495),(1408,1108016365720846471),(1412,18777597050402363529304283675741339692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24dc5298ab509ad 0x17f4428869b0d6e 0x4bc24681f30bee 0x160c31b85e906fe) (w 0xaa401d80d31552 0x3cc2bc8335054a 0x82c12887cd0162 0x12c028888104fe)) (q (w 0x2ec05c80b7003e 0x1154253403b8052 0x2144433895d0ac2 0x15e21c2c9330313) (w 0x2dc1058839066a 0x69452b84d68713 0x17a413981f30446 0x2ec05c8aa90b06))) (q (q (w 0x197c44c86670c02 0x292221bc6630d6e 0xc742b284bf05ba 0x1434211846708c6) (w 0x10dc01c81551046 0x199c306824502a2 0xa9415187cd1092 0x210406f88390552)) (q (w 0x94400f83890556 0x82c01d8817016e 0x14413f80291102 0x139224ec04b0162) (w 0xdf432084d50d6e 0x1efc3258493108a 0x2aa405885330752 0x160c2f481f30016)))) (q (q (q (w 0x2e01480bb0172 0x12a416e84090729 0x136408984590e32 0x188c34e863b05aa) (w 0xeac35d865b0ca2 0x37c005833307ba 0x170c072823f016e 0x17a40f982730752)) (q (w 0xc4405d80b90b06 0x12740698437126e 0xaa415588411072 0x2c41288389054a) (w 0x2204105827f0076 0x14400f80290f9a 0xb6c417400b8096 0x2564196832f0736))) (q (q (w 0x17a40f9800b076e 0x12740698aa90b06 0xe2415282a91072 0xa405c80bb0076) (w 0x220412887cd0162 0x7c13f804b00a2 0x24cc2ee81888017 0x1944098860d0b02)) (q (w 0xea41de88eb0cb6 0xe0c06880d30556 0x62618183ba8077 0x90449b8151157d) (w 0x2c4070833485b7 0x7c44080290416 0x14412885791072 0x25fa199c27f0096))))) (q (q (q (q (w 0x18040ec824506fe 0x2124333865f0c1a 0x2b5221bc0290416 0x2a2c47582730262) (w 0x44c16a44938416 0x239c0d5861d00ee 0x4bc24681f30bfa 0x16842f482730bea)) (q (w 0xc04182857d0b06 0xa421b80d10926 0x1efc2fc40778752 0x89402085ef0592) (w 0x1834300824506fe 0x21ec42483dd0cce 0xa94154807701a6 0x82c44087cd0666))) (q (q (w 0x20e4005801f0052 0x14412885790aae 0xb6a0d5c27f0096 0x1f3c302865f0116) (w 0x1c6406080c70492 0xb3419a80cf01a6 0x82c03887cd02fe 0x17bc50486a685b7)) (q (w 0xcce1d482730592 0x44c38c83a505b9 0xcac07083970832 0xc441998a8b05fe) (w 0x1a0c4248937019e 0xea403887cd0cbe 0xb7615482a50416 0x89c00082730231)))) (q (q (q (w 0xb744738249044a 0x6ac16d82a50552 0x7c00588390af2 0x944440820b04fe) (w 0x1f34058802900a2 0xfec40440018096 0x24e2005c533112a 0x219200fc155062e)) (q (w 0x7c41182d910f2 0xea41ed87b31552 0x2dc10587530f9a 0xa941548ad480a3) (w 0x90c1bf87d511f2 0x183430088510d3a 0x1441dc865b0ca2 0x2c410584250f9a))) (q (q (w 0x2e402583a90002 0x27ba028c0290176 0x21e44888865097a 0x7c41182d90a1a) (w 0x1441808af10b06 0x1f3405b80b90176 0x82c1fc84250ea6 0x405883fb1082)) (q (w 0x12c1d4802907e6 0xf1c1a0883880a3 0x196c328860d10a2 0x82c1d483bd1516) (w 0x6ae025802907f6 0x19ac07380af0c91 0x68c00f82a50b06 0x2c429983a9083e)))))) (q (q (q (q (q (w 0xba2057c0290416 0x181447382251252 0x254c15181990486 0xb6428688390f76) (w 0x17c42e280af1046 0xc041828af10be6 0x1d4c3e680510356 0x210410583f507f2)) (q (w 0xfcc00080b107f6 0x1112028c0290096 0x2be3a987ab1102 0x176c3e685871071) (w 0x2bc02880d301a2 0xfec1fc83f51082 0x2c401483a904fe 0x2a3a028c04b0f9a))) (q (q (w 0x2124057c6670c1a 0x68e014804b1082 0xce443c83ef10c9 0x14342ca87bb097e) (w 0x2ec2c4801f1046 0x1f341d480b70172 0x6ae10585290ea6 0x89c1de87f511a9)) (q (w 0x17bc0d5887b044a 0x180444c837f0bda 0x197c15182a50552 0x82c424817f0cce) (w 0x12c1d481a30aae 0x405885330052 0x1d4c14241a3884a 0x2c40d187ab1102)))) (q (q (q (w 0x68e028804b0002 0x44c37e89c90d2d 0xedc04383f70406 0x193c15580490602) (w 0x2ec2c485e11552 0x1bda024c0290172 0xea4471812103ba 0x1efc03181608243)) (q (w 0x2ec05c83dd076e 0x6ae0148aa90556 0x1b4a0eec3ef0745 0xc044f880870796) (w 0xb6e02587cd05fe 0x18c18180211265 0x6ac0ee82db0772 0x1c6403581211046))) (q (q (w 0x18dc2f08049059a 0x34c55485890b06 0x2e405d820b0556 0x1f3405883a9016e) (w 0x12c01488410ea6 0x2b7c30381608043 0xf743d987bf0962 0x1262c682ab0052)) (q (w 0x1241dd8303010d 0x178431888390b6a 0x16242c185810b1a 0x34c0688301060a) (w 0xa41d4803b0556 0x8402588410f9a 0x10543508a188043 0x189c42286810cc6))))) (q (q (q (q (w 0x225c42240498676 0xf743d98283095a 0xc0a031c3a907c6 0x18343138917047e) (w 0x196c328848d0916 0x82c1d483b90c9a 0x107c03186370b06 0x2e405d80d31552)) (q (w 0x23c1d28330810f 0x77419c86d30112 0xa944e641218ea6 0x1a1c166848d02c3) (w 0x1241e581210e32 0x107c03180870602 0x33c00080b10752 0x2ec05c8589016e))) (q (q (w 0x1f340698aa901e6 0x256a024c04b0052 0x21e28684bf0582 0xce436984bd1221) (w 0x48643283ef07da 0x1434141c08710f2 0x2c403880491046 0x8421280010ea6)) (q (w 0xc0a024c04b016e 0x28543df8077054a 0x181434183bb082a 0x82c20f81d900c6) (w 0x1604318858d0b06 0x18e1d480290b1e 0x1d1c153800d14fd 0x1dc070812080ef)))) (q (q (q (w 0x208c286808710f2 0x34c06880f300c6 0x1f340588029043a 0x1094000804b0ea6) (w 0x1240108557019e 0x1eac44082848043 0x9fc0d180210093 0x43a980b100a2)) (q (w 0x130433b40218096 0xb042b6856f09ea 0x152c2a784a110f2 0x14629485050ea6) (w 0x50c032830d0695 0x8f406c80df00c7 0x2c401088170a0a 0x128c45d40f38096))) (q (q (w 0x250c16f8879032e 0x210407981218a0a 0x1d4c05883f307f6 0x12c01088170002) (w 0x19cc49b40f384fe 0x181432f86f71216 0xea43a380b70b7a 0x68e155820b0f9a)) (q (w 0xe5c47181ab0829 0x1e3408f868d0dfe 0x1f34058826b10f2 0x34c10580210ea6) (w 0x1c64035838301a2 0xa413f80f3059a 0x47a0d5c04b0556 0x128c3698197074a))))))) (q (q (q (q (q (q (w 0x153c2a8852d0a56 0x1d4c05b81dd0356 0xb3438c806b0a0a 0x401088171072) (w 0xaac13f80f30162 0x1f3441c852f0096 0x82c1d480f30042 0x34406982ab0096)) (q (w 0x6ae13f80290706 0x5b437b85210c7d 0x208c17f80e511c6 0x65c232832b04aa) (w 0x1ec0b4838f0716 0x47c05180a504ca 0x2ec2c185c3074a 0x68c2ab82c50f9a))) (q (q (w 0xe0c06780d301a2 0x23c035837307b6 0x8441c82cd0e32 0x1b4c15580f30ea6) (w 0x2c40d583ef07da 0x12c13f80290752 0x10541cd8a46814b 0x219c34182730406)) (q (w 0x196c32888990f1a 0xf6c41c80a50776 0xaac06980d10356 0x3cc01087cd0706) (w 0xea4014827f0416 0x128419c40a58096 0x14a428280510a96 0xa8c3e2856c80a3)))) (q (q (q (w 0x484067823d02fe 0x14a402883ef0672 0x3cc10580a51082 0x43a980b10052) (w 0x1240258021102e 0x402587530162 0x860d0827c8003 0x364347404984ae)) (q (w 0xbfc533405181ae 0x62419d40a58256 0x160c18086310f66 0x163c01d85810b1a) (w 0x34c15583fb0752 0x28aa058c38301a2 0xb9205ac0b501d2 0x34c00f40f3856a))) (q (q (w 0x47e45483ba803f 0x11840a883111271 0x190c15b416988c6 0x15ac1c787ba82db) (w 0xa443ae41898a52 0x6ae14d82b48347 0xef20ecc6bd032d 0xa143b64203885e)) (q (w 0x9fe048819684fb 0x10f4017854701fd 0x6ac17542b78886 0x6ae148875305ca) (w 0xada033c067147d 0xade282830d018e 0x1dd2166c05b01c5 0xba602582db8002))))) (q (q (q (q (w 0x52e21e814b0885 0x22043a982850ee9 0x33c443810285d7 0x1dd410e842500ee) (w 0x20e4411829707f6 0x52e282814a8207 0x1c407e82b70479 0x40c40b84230eea)) (q (w 0xbac14b88231102 0x225417541039012 0x6aa081c5330206 0x52422141ab849a) (w 0xc3c3e74149861a 0x32e06580c30607 0x32c3a380cf0215 0x15d43ba8525102e))) (q (q (w 0x208c3a985330356 0x32e0818791049a 0xeec1a38aa90c6d 0x13ac2e641038752) (w 0x14642a782e709ce 0xdf456f855b0546 0xf8c1ee863306e6 0xc4401f810307b6)) (q (w 0x219c34489211092 0x1b3436b889910a2 0xea41fd85130d9e 0x32c00287690aae) (w 0x23c4142410b852e 0x42c0d5c25100e2 0x23c4467817a8217 0xa161288284862f)))) (q (q (q (w 0x42c198c7430eda 0x4417b814a8217 0x6241ea80150032 0xdac390816d0f76) (w 0x1de428688771176 0x6263b585050846 0x5b449e84bf15e5 0x6243b587790e42)) (q (w 0x201c23887fe82db 0xd0603888f08313 0x5b21a5c4bf08c5 0x42c198821d0356) (w 0x3ca085c0cb05d2 0x1dac1268423158e 0x14143ae824d13fe 0x42c06582e90ed6))) (q (q (w 0x5d2079c10b0346 0x5040f788cf0036 0xd020b6c4230502 0x6ac07941a384a2) (w 0x1e24126827c81e7 0x3ce08580f30e86 0xdcc07d80ed05e9 0x52c31980b70616)) (q (w 0xf6c1f183dd0b7a 0x212408180d1056e 0xfec490820b149e 0x15d43bc83a90ed2) (w 0x226410e876b084a 0x1a2436688510d9e 0x19ea085c5130dae 0x32446d80cf059a)))))) (q (q (q (q (q (w 0xfec36688511092 0x52412687690a26 0x1de4211810b0eba 0x42e3b585050aea) (w 0xa5414885490069 0x14143b684230216 0x32c17480050ed6 0x50c533410b81e6)) (q (w 0x35c3a3427d861a 0x260c42442818182 0xa0435782a7019e 0xa0640383fb04a2) (w 0x33c068825d06bd 0x1a2449088490206 0x180444c885110ce 0x1b6436786cd0dae))) (q (q (w 0xea410585130986 0x11c43ff825d87f6 0xa06128800d0502 0x2ac022c0d90089) (w 0x9442ba825d04ce 0x151c44c892a8523 0x212407d865f07b6 0x3043a380cf0166)) (q (w 0xa4214ac5050752 0x7bc282807104fa 0x1b12140c2810846 0x9442ba8295008a) (w 0x1e141fd842300e2 0xa04371850504fa 0x11406086928503 0x1c4128857504ce)))) (q (q (q (w 0x108c0f7850504fa 0xa062ba82810dca 0x30c35784710cf9 0x30e3a58233061e) (w 0x854148c01b062d 0x5b403885550186 0x1412882810a0e 0x68c07985750196)) (q (w 0x1e22061c2e90216 0x1c440783b504ba 0x1c2c400882704a2 0x30a12ec1a3000a) (w 0xba4085825d052e 0x30e07985750196 0x30c3a482850edd 0x1914105878a8197))) (q (q (w 0x204437b825102da 0x11c41fd89cb0ede 0x15d44148803106a 0x11f43a483a90196) (w 0x20b4025881d08f6 0x1c414840c38186 0x20b416d40cb84a2 0x1a74433897081e7)) (q (w 0x121c1ed89788217 0x1adc34084d3082a 0x5b63a9866310a2 0x5b41e280cf01f9) (w 0x7e40ff8719073e 0xea438481e9040a 0x141440488390ea6 0x1dd4440881700e2))))) (q (q (q (q (w 0x20e425580f308d6 0x14cc17588950016 0x6ac3b9400b8186 0x1abc060826681e7) (w 0x1c24022806303fe 0x1414128874f0aea 0x3cc3b9881500e2 0x2c025846f08da)) (q (w 0x212005c2970186 0x11ac41c404583fa 0x234421788b48187 0x11bc40740f38096) (w 0x14c07740fd902a 0x18dc1fd859f068e 0x11440d385810b06 0xea452780bb0172))) (q (q (w 0x214436c85a90c02 0x1b5c34486cd10ce 0x29446840ef8a26 0x14407780a5916a) (w 0x1e843d1850504fa 0x1e5c3d4847108de 0x12c3af877b0f4a 0x8aa028c00b0f56)) (q (w 0x197c30087b7085e 0x6c1a540ef8cce 0x248a00dc50d032e 0xecc47a816d8616) (w 0x29cc00d82190a06 0x108c13e868f03de 0x1e8c28280730a1a 0x1ea4238846f0f42)))) (q (q (q (w 0x1d7c02887af0a52 0x2c3d5804b0e52 0x1ca4438852480a3 0x1ea423887a10ebe) (w 0x2c3d5804b00a2 0x1463d389208017 0x3fc07680830da5 0x6ae4f781a781f6)) (q (w 0x17dc428886700a1 0xea42c782270b1a 0xaac39680d10416 0xfb42a9405187f6) (w 0x54428b41fd8a56 0xa0615f85ca84bb 0x159a142c3a50145 0xa9405e42918a5a))) (q (q (w 0xb4c16a8a930552 0x21940438878817b 0x153c1488550852b 0x12b4584429190f2) (w 0xe9c03e8370854f 0xb6e250830b07de 0x9ac1cf81131179 0x128416d85530e32)) (q (w 0xfcc204833913de 0x1662174c5050a52 0x14e43fa42eb818e 0xc5e03789f0861f) (w 0x1e620a4c5090291 0xbbc4ac433185e6 0xd2e0028aee868f 0xed2109c2130b55)))))))) (q (q (q (q (q (q (q (w 0x49c309435f8496 0x1a603480f4824f 0xa4207ac9ff070d 0xbc431942918a0a) (w 0x6b612681ac86e3 0x2822126c479054d 0x1c06e42a7875e 0x77603781dc81bb)) (q (w 0x9821bec2f10f4d 0xcc44e142619362 0xa7e034829e870f 0x236a1c5c0050bad) (w 0x84a1c7c507053a 0x3041f542138762 0x46e128811a8747 0x1dfa1bec9cb06f9))) (q (q (w 0x32409943a588e2 0xdf449b4133853a 0x34442888670b1a 0xb3c396861b01a6) (w 0x50c544437d8556 0x10bc19680508767 0xfec00280b10076 0x89a01dc38301a6)) (q (w 0x180444c85bd0406 0x2d2028c6670cbe 0x17d42f640b181da 0xa9416e82a911ce) (w 0xdcc4f78295066a 0x11243a983c30636 0x38401d88411072 0x1dd40008051084a)))) (q (q (q (w 0x18c42c4820b105a 0x1f3406980d10b02 0xea43c8800b0b1e 0x44c03a8360816b) (w 0xeec45081990cae 0x1efc180848b032e 0x2bc416c82df0f66 0x2d41f983f907ea)) (q (w 0x15f42c685830b42 0x1d4c3e680d301a2 0x210441c83a90b1e 0x1dd400087910076) (w 0xcca03ac00b105a 0xaa442880ef0d02 0xea40bf83c5054a 0xf6c4e840b58416))) (q (q (w 0xbec43c842f023e 0xfcc1fc83f505b2 0x38403a80b501df 0x82c3a987cd00ee) (w 0x20e429484250752 0x43c8803b1082 0x2c404882d0eea 0x2d406380ee82ff)) (q (w 0x1f340bf80cf047a 0x10941d4820b0ea6 0xec42088390a52 0x20b43ba80010f22) (w 0x6a077c00b1012 0x15141f981a705be 0x38403a8295016a 0x10943a987cd00ee))))) (q (q (q (q (w 0x13ac53989ef1072 0x401d884101de 0x2c404882d0eea 0x12fc22d40758f22) (w 0x8f40b480c70102 0xf643698075019e 0x13ac2768a7313de 0xec420850d01de)) (q (w 0x20b43ba80010ea6 0x1e4400588090416 0x30c411403b8752 0x20b43ba80010076) (w 0x54422681088077 0x248449985610622 0x92402886050dee 0xaac10587cd0752))) (q (q (w 0xe0c06880d307f6 0x146005882d0002 0x141425083690879 0x31c4f780fa80eb) (w 0xb7c150823d097a 0x6c14580750672 0x108c28681ef0162 0x1d629485050ea6)) (q (w 0xb1c16482a70179 0xb7c300825b044a 0x47c19c865b0256 0x1f341ed83ef0776) (w 0x2c1d4820b105a 0xba416d83a080ef 0x9fc3e740b58672 0x2f627987c503de)))) (q (q (q (w 0xa8c08881e50ae6 0x1dc1d182df0646 0x187403885290ea6 0x197c42286830c0a) (w 0x1f34105801f0492 0x20e405a80751046 0x205c3ba80511082 0x1e4440483a90076)) (q (w 0x11341e340778016 0x197c03b80cf048a 0x7c3e682490c0a 0x14442080751046) (w 0x4404803b102e 0x2c1058775105a 0x11d201dc3a90f22 0xc0a028c4b10956))) (q (q (w 0x141c14e84ef11b6 0x102425e839480ef 0xec44582e28187 0x5ac25d403b8eea) (w 0x13fc10a801a81c3 0xa7413d89bd0272 0x3b408640ef8a0e 0xe7c4b383908213)) (q (w 0xb04370411f8226 0x23c14241698812 0x30a0b5c1ab00f6 0xc0450540c3863a) (w 0xea4167837d0c3a 0x28520bfc2ab07f6 0x79615584b711fa 0xc4423a834308c9)))))) (q (q (q (q (q (w 0x243c492892102a2 0x158437f86f90c1a 0xfec2ab81c10966 0x1bfc50f878c8407) (w 0xbda0f2c8e303ca 0x1b7c0c7830d00ba 0x1d4c141405d9406 0x9ac4e8418f8a1a)) (q (w 0x1064346862305aa 0x1c64089839f03ee 0x20e43a983ef03ba 0x27bc252897883bb) (w 0x15cc43c84bd0356 0xa8c0ee83391452 0x20e43a98775066a 0x82c0c7850d0a52))) (q (q (w 0x77601d80b70016 0x27bc0d5884b12f1 0xe420d5c75310f2 0x1c6415181510b36) (w 0xc741ca857308ca 0xfcc51481ab097a 0xec00580b703ba 0x6ae28685291072)) (q (w 0x3ec0d380eb0035 0x13ac2a1854514e6 0x2dc03a818f0356 0xec3c887750ea6) (w 0x1d4c06f812080eb 0x1ecc08f87188243 0x21e40cb83f902d6 0x2dc15182c10712)))) (q (q (q (w 0xb143a987cd105a 0x2c01d877500e2 0x1d3407480bc823f 0xb7c08f810d0222) (w 0x205c05a812101be 0x208c00f846b1552 0x1f341d4852900ea 0x82c41680010ea6)) (q (w 0x1e4440487750016 0x189200fc8390076 0x287c489817f0a46 0x11241018ad308e6) (w 0xaac1fd820b0752 0x2d61c180d30b12 0x2d4411846b03c9 0x34c55485890d4a))) (q (q (w 0x21041fd83830556 0x1f341058839003e 0x20b43ba80010016 0x1e4405d80b91012) (w 0x2dc3ac401f8076 0x2d405783c4816b 0x8f2057c84107f6 0x1d1c1e7850500c6)) (q (w 0x1d4411846b102e 0x20b43ba8001016e 0x2bc41c803b1012 0xec1d48791003e) (w 0x7e40487750016 0x56c25f885b0465 0x141c093829d00ee 0x3d2031c75300ba))))) (q (q (q (q (w 0x18c41140758512 0x222c02e881708d6 0xec05b801f1072 0x20b43ba80010ea6) (w 0x239c30d866c803f 0x287c499860510a6 0x1624155820b15a6 0x22fc12e85608077)) (q (w 0x219c42883fb1242 0xc7c551405d8d9a 0xa4c51484bf07e6 0x94c56387210752) (w 0x290c3b68423058a 0x12c3bc85290ed6 0x2c28986cd10a2 0x151c4954063803e))) (q (q (w 0x1da203bc50507b6 0x18c155851300ba 0x12c1d48a430eda 0x172031c01f0016) (w 0xf6c08140af8556 0x21c4a9829107e6 0x1db4286876b0e42 0x1b3c44c804b1486)) (q (w 0x1b5c34486cd10a2 0x52a043c01f0a26 0x3ec15b80b70e46 0x128c04380770a92) (w 0x22641d48a4f000a 0x14a405885130d9e 0x1db4211850d0a0a 0x12c3ae876b1486)))) (q (q (q (w 0x6d40fe4077803e 0x10f421f80350fae 0x29cc282816d00ee 0x1dac521876d0846) (w 0xd63b4801f0096 0x144c03bc3a9015d 0xd43bc8769010f 0x12c521876d0016)) (q (w 0xc8417c4035803e 0xe3c14984bf1546 0x52456380630e42 0x1db43bc876b0846) (w 0x7c02580351486 0x290c03b876c806b 0x2c01a85130096 0x200201ac769003e))) (q (q (w 0x1c9c21c40639192 0xcec26c83010772 0x158456f855d0442 0x23ec0e68a8d158a) (w 0x208405d8aa915a6 0xaac49980f3149e 0x11241d480871006 0x1b643068623000a)) (q (w 0x219c367884d1132 0x1e1203bc5130d9a 0x2bc3ff4087815e 0xea4289808700ee) (w 0x2d6187833680ef 0x19b205ec44b0785 0x188c155820b149e 0x3d628986d90c02))))))) (q (q (q (q (q (q (w 0xbf203ac50700e9 0x47e00a80190022 0x92207ec70b01f9 0x144c07986cf149e) (w 0x1b8c0c480f38752 0x7c005804b000a 0x2bc07786e48243 0x2c07e83a90a26)) (q (w 0xd4090824f0682 0x12c0c4801f0096 0x11c439f40ef803e 0x75c08141218e9e) (w 0xe32093c3a90772 0x1c5c09383db12e6 0x70c43c88c70226 0x5844928ad30382))) (q (q (w 0x48405b847106fe 0x1cf436788990c02 0x16242c186d70d12 0x183400283a9149e) (w 0x144c36688510db2 0x2e407e84490312 0x2c10580ef0176 0x49e00f804b0dc6)) (q (w 0xc5c54981130e25 0xee44c682ff068e 0x5261ed83ed07de 0x21e41c689730e25) (w 0xfcc5498a290226 0x11241dc8103068e 0x14a409080b7000a 0x20540a486cd10a2)))) (q (q (q (w 0x1b3c44c86d70d12 0x3bc05c80bb0a26 0x2c01a804b01fa 0x111a081c3a9003e) (w 0xf7418786690302 0x49c32083370206 0x1b3c52784510c02 0x1dc28986e50db2)) (q (w 0x11241d485330312 0x3bc05c800501fa 0x12c371800b0416 0x109c5384077803e) (w 0x5ec0ed897d0622 0x1d40c5819102b6 0x2dc0908077049e 0x12c07e807101de))) (q (q (w 0x1e2203ac035003e 0x201a03bc78f08de 0x40e40080ef88de 0x48636c860111a5) (w 0x1d400f85050149 0x1b1410c8268824f 0x1cc05882bf0516 0x14a4286801b0163)) (q (w 0x50c09380870f2a 0x22d417f8a670246 0x2c28985050752 0x1d401a842303de) (w 0x9b42234127803e 0xc244f641498302 0x52e334832f07ba 0x18bc32083370292))))) (q (q (q (q (w 0x2bc1058a4f08a2 0xea429980b90176 0x18040028075084a 0x144c36788990db2) (w 0x49c224801f0016 0x6c13e80b0815f 0x21c3ca85290a1a 0x144c28283a90e4a)) (q (w 0xd421181ef0016 0x134a043c01f00ea 0x121c19d83b906a2 0x153c2a68adf07b6) (w 0x148413584b303da 0x15e415580f50076 0x226428282c5101a 0x1b5435b86cd10ce))) (q (q (w 0x14645278803100e 0x1d42128641066e 0x7c00585130d9e 0x105c16f403b8752) (w 0x33c01d801b14e6 0x2e405d838b02da 0x1cec052820b08a2 0x108c0f78087015e)) (q (w 0x1d428280350892 0x214436c860d000a 0x6e00f85130d9a 0x110c334841d066d) (w 0xbfc1a3812b065e 0x287c1dc80f50446 0xea44228a150f66 0x109410581491132)))) (q (q (q (w 0x3cc05c80bb0b12 0xaac1fd83848077 0xec32083370296 0x5242c0862f0bba) (w 0x3cc05c80bb08a2 0x1b64300860d084a 0x293c42886cf1132 0x144c366820b0e7a)) (q (w 0x6c03b81030752 0x2c0258533000a 0x2e03a8505003e 0x103200dc0d90c55) (w 0x2c03a8035049e 0x7e04781108017 0xffc1d7852107a5 0xee1068224806b))) (q (q (w 0x134a03ac25d1155 0xfe41fa81cf0f7e 0x172043c6b1000a 0xfec36688670576) (w 0x91402083c880bb 0xbcc1e140a581a6 0x181c48140af85e2 0xfec1558a8f10be)) (q (w 0x3ce1d783c48163 0x142be85b1017d 0x40e1d88aca81eb 0xf3a093c08b0145) (w 0x634042414984a2 0x52e2f789e4810b 0x17b20b5c86908cd 0x40c07a417f855e)))))) (q (q (q (q (q (w 0xb440f981608303 0x40c0b7418d85aa 0x74425c40af815e 0xfc1b8416f8ab6) (w 0x1d020c7c3c3078a 0xa944bf41a781a2 0x6ae53182450552 0x5ae18883c102d5)) (q (w 0x6d62f98a1f0319 0x144a0e7c6350bc1 0xb820e8c2ab00ba 0x15450641d7840a) (w 0x77605480f480ab 0x79629182af0abd 0x4c42d7826d0445 0xdfc0ab8ad30bba))) (q (q (w 0x2494410824301a6 0x55e105860d0c02 0x3dc1b183d707e1 0x241a0f7c0a701fe) (w 0x227437641fd87ca 0x1e2c51087a48407 0x13c427b86bc841b 0x139c27988e48493)) (q (w 0x97623787e484b7 0x9f63c0800b0f05 0x1d9a141c00b0d15 0x2a72142c7650016) (w 0x2492145c9e90016 0x1224223429194ba 0x58450342958922 0x154c29485788543)))) (q (q (q (w 0x7b44d742a78aa2 0x21d447d41eb83d6 0xaee025879c856f 0xafe2f786ab093d) (w 0x47216cc00b0fb5 0x9d4167411d84ea 0xb8e2ff840285bb 0x4c00780170d15)) (q (w 0x7a416e86c485d3 0x1c41a08177049e 0x4c00780170e42 0x1b6431181250246) (w 0x1adc04342f18a26 0x34455482950e76 0x9d41058225149e 0x7a436283c70786))) (q (q (w 0x119c0bb824f0622 0x1d3c28680710682 0xbc415586930e42 0x1b54306860110a2) (w 0xea428986d90d9a 0x494091873705d2 0x1a3c3a4872f0252 0x1d0c009800f002e)) (q (w 0x1d5c14186b8810f 0x4c0078017010e 0x12c23786ae810f 0x3c00b80870e66) (w 0x86a043c7530026 0x48e10580b90176 0x1ae2092c0b9029d 0x4c0078017010e))))) (q (q (q (q (w 0x4a61d683ba810f 0x68c043414f8172 0x4c00780170cf6 0x4e24481b8801f) (w 0x116200bc2af13bd 0x21544a340878632 0x68e28986cf1132 0x6e628d82ab1275)) (q (w 0x14ea10dc3e10a7d 0x119c3604295891e 0x3c17c82fd08de 0xbc643988e285d3) (w 0xbce23888e51319 0x11c417985091319 0x9e4097897485f7 0x59c14f43038b26))) (q (q (w 0x16f405b874707e2 0x183412289d5019e 0x144c26186d90d9e 0x417481510416) (w 0x19d44c6825b0f9e 0x19ec17c82f705da 0xa2c4f4868b0752 0x3c1a2833f0692)) (q (w 0x428582f282cf 0xbdc33a82fd0f9e 0xd24145868b13d2 0x96e0078345067e) (w 0x96a0ebc2bd03ad 0x19ec10e8167084a 0xbec014868a82cf 0x19d417e87cf0506)))) (q (q (q (w 0xd141a489e905ee 0x59c362800f067e 0x136c1e341678cf6 0xa0e1d3832a84b7) (w 0xa2e21187c308cd 0xa7e02c80650d71 0x46502801102cd 0x24fa02bc057024d)) (q (w 0x165c11484dd09c6 0x239c42a85a4824f 0x2c1f288428453 0xbb6300891c85d3) (w 0xbce0d4819f1189 0x3fa08ec20b0239 0x227a131c0f904c6 0xb4a17bc3e50ea2))) (q (q (w 0x182169c561081e 0x3ac07b4061840a 0x9401f834a85f3 0xee417dc3c31092) (w 0x1a0444c88510776 0xea41fd84150d06 0xc3e548844085fb 0x12ac34e88670d45)) (q (w 0xc664df8a16862f 0xc761dc89a10775 0xf3a0b7c16f0abd 0xa43c1431f91c2) (w 0x1e443c580770f02 0x1e0c1cf82fc8053 0x1e3c1f287070f2a 0x343c9820500e6))))))))) (q (q (q (q (q (q (q (q (w 0xa4128827d098a 0x363c28251063e 0xa61d483f50639 0x1ce08d81d70aed) (w 0x15a0ebca230fb9 0x6ec11b4057874e 0x51e2848147087e 0x1d920ddc1670d5d)) (q (w 0x1e0a17ec7670096 0xc763c087910096 0xc7e3f3800b0ff1 0x132c1c083cd1219) (w 0xb3c2af855d038e 0x1b3443386d90c46 0x28841ae8533129a 0x215413a89350a36))) (q (q (w 0x4c36a41c78d9e 0x7141aa88d88027 0x26a416a82d10a82 0x73c050432394aa) (w 0x28412241cf8636 0x67c29e40a18486 0x43a0cfc277059e 0x14140b6427781d6)) (q (w 0xafe23b82be82db 0x52a0e7c041039d 0x3c044414b88f2 0x2b640c281ea8113) (w 0x48e0028122830b 0x20920f5c9a70645 0xd641a3432388de 0x8a42438a948667)))) (q (q (q (w 0x215417f83b7157a 0x6f4131433584ea 0xc413141bd8842 0xc8e191883a8063) (w 0xee41dd89a71341 0x83623b820c8683 0xd3457b86a913d9 0x22641d4832f07c2)) (q (w 0xd0e28986cf10aa 0x27b205ec0bd1145 0xf8457b8343085a 0x1b3c42a88990096) (w 0x75423143438a26 0xd1628684f91236 0x191201ac0e50069 0x892072c73d0ce2))) (q (q (w 0x1834105845115d6 0x219c16b86d90c02 0xea428986cd10a2 0xac0d2891c8693) (w 0x215436c860104f2 0xf3429f402b8d9e 0x2c3ee434b8a3a 0xd7628d896c869b)) (q (w 0x90a1b0c30d0885 0x15a12bc25904ae 0x11341c5425980fa 0xdce00587de86d3) (w 0xa520f8c37b03e1 0xddc451429586ae 0xac289437986f2 0x6a424789948057))))) (q (q (q (q (w 0x95e29f853b04ae 0x1fa21bec4070211 0xe163fd88310002 0xdc18683898dea) (w 0x1d5c0cb807f0276 0x3a42dc883f01d6 0x50c1c4413b821a 0x2041318367006e)) (q (w 0x4ec0c580950cf2 0x93c12881090222 0x3a42dc80e3107e 0xc2c1454037821a) (w 0xe1437a8323027a 0x11c00a81970103 0x1a4457e80930122 0x4443ab883f006e))) (q (q (w 0x43407480eb0212 0x11c57e8080806f 0x65c0848093002a 0x3ac3ab81110122) (w 0x43407480c70d22 0x2aca01bc83f006e 0x5144f0404784be 0x3ac07681970cf2)) (q (w 0x21ac07b80ff0d22 0xda040c757050e 0xe22048c105020e 0x94c1b583670882) (w 0x25607c80e3058a 0x111c091846d0095 0x70c0cd803d15a6 0xa8c1678863124a)))) (q (q (q (w 0xf543f480370172 0x8c09580950cf2 0x3e41358a65123a 0x1834300809101ee) (w 0x82c28986d90c46 0x38c040879304a6 0x22c047808d0fa2 0x1ac3bb4081858a)) (q (w 0x2dc4b440818102 0x21441358a651092 0x1b64366811b0c02 0x9441af87930a26) (w 0x202c42183fb0eae 0x12c3bb80710dea 0x7443d6408b907e 0x12c40583230116))) (q (q (w 0x22e2bb8843107e 0x18342de815113a9 0x1b643678a4f02f2 0x234428980710256) (w 0xea43e8883b08e2 0x246105883f0096 0x2dc04880c90f25 0x15f457881028123)) (q (w 0xeec2e985d507c6 0x180444c88510816 0x1b34527842f004e 0x22d410586d90d9e) (w 0x1eb43c9851311a2 0x2dc0488251049e 0x202c1d487d11062 0x16f2048c83f0096)))))) (q (q (q (q (q (w 0xea446888b5085e 0x28a04ac20b0096 0x1ac040826306c6 0x44c33c871b00fa) (w 0xdf401b82d50812 0x4d415181990336 0x1e4c10587ad0cda 0x8843e8857d0ba6)) (q (w 0x54437440378f26 0x58450a8925104a 0xdc48e8273143e 0x2ec2c486eb1032) (w 0x40c18880cf012a 0x1f4441883c31092 0x1b3c048808b0096 0x183431183a9149e))) (q (q (w 0x1b6430086cd10a2 0x1eb4405883f0a26 0x93c3c9820b04a2 0xcdc50a818680d7) (w 0x19a42f483b90602 0x160c2c487b30676 0x2ec554826d04e6 0x20c4469891d0172)) (q (w 0x20644c820b0fa2 0x1ecc1dd80df006d 0x2443e888310b1a 0xfd404088990c46) (w 0x1834300806b07f2 0x144c3678a4f0db2 0x9443d6824f0f26 0x202c41f808b0aae)))) (q (q (q (w 0x9c45a40378752 0x11340e740958176 0x3444ea882114e2 0x10bc44240a38096) (w 0x25405180370b1a 0x1ac1fc83f50102 0x293c30686011132 0x1e4c28986d90d9e)) (q (w 0x20c4128824f0f5a 0x12c40583a90fa2 0xde0458557107e 0x1ae41f86f50095) (w 0xde01b80910e8d 0x1ac01b80690e29 0xa0a01bc7770122 0xdc3fd406b8616))) (q (q (w 0x13a450040818fd2 0x2462768ac28117 0x1a2420a819d09a9 0x25636a86b70dae) (w 0x1d8a068c0770a1d 0x258412140f98bce 0x3da083c85310a2 0x79a084c0fb06da)) (q (w 0x14a42bd411b897e 0x10541aa853a8277 0xaa42d6414587ce 0x6761fd8a4a830f) (w 0x24c404f84cd0f1d 0x12c1f286e70d02 0x1e1413e87930f02 0x27d4308409f8f22))))) (q (q (q (q (w 0x8ec367831b0c8a 0xb5c423851301a6 0x219c4ae80bd078a 0xea41fd809f10a2) (w 0xf9428d87910096 0x9f43c987850f02 0x29b43c8409f8f06 0xc54012834683a3)) (q (w 0xea449b83bb0772 0x1a0c34288990f02 0x2144081832d082a 0xe641fc879103a2) (w 0x1e020e8c7850f1e 0x1e4c0e8823b87ca 0x1e120e8c78504fa 0x8ee13e87930476))) (q (q (w 0x21443be8a7d1091 0x94e3c885130d9a 0xa414a8a7d1345 0x94286825307e6) (w 0xeec1dc807708e2 0x1e2c3c0804b0752 0x74404f87950efa 0xb142bd878f0476)) (q (w 0x215444c86d90c1a 0x9f43c985130d9e 0x1e02014c7850f22 0x235c11d80e31576) (w 0x1de3ae80710052 0xeec37180b700d1 0x1d743c0831d0752 0x6c11d879104fa)))) (q (q (q (w 0xa34071407780ee 0x44200dc01b0d8a 0xecc03081df01b6 0x29cc00d814300d2) (w 0x1b3c28786e30846 0xfcc15e80771132 0x1e4413e809f0f2a 0xa43bd800d11ae)) (q (w 0x1ca006c75d00e2 0x1334383854104d6 0x1bbc20a850f073e 0x226447786830d9e) (w 0x9f43c9872500ee 0x1e3c11d87850f22 0x1d7401488d70ef6 0x226403b400d801a))) (q (q (w 0x1e4400680d10d9e 0xa4428a400d8f06 0xa61bd84568037 0x2462030c3570ca9) (w 0x17bc02340738e6e 0x286a023c25f0ab2 0x16dc05f88210552 0x8c09a85d90baa)) (q (w 0x27e052818080ef 0x3461a6819d1031 0x278a0e8c2190d79 0x15741c088d906de) (w 0xb5c0c741df908e 0x35c0dd418f87f6 0x94e1f283ba8477 0x12dc0a988fb03a5))))))) (q (q (q (q (q (q (w 0x1f920e9c2b10396 0x110440a425f8016 0x22641df82ff0862 0x68c367812b090e) (w 0x20ec1f2851311a2 0xa0e1388a6484fb 0x2145c3590935 0x1fdc1228a7106d2)) (q (w 0x38c05c80bb019e 0x1dcc128807104fa 0x1b64306820b1052 0x1f9428986cd10a2) (w 0xe41a340019072 0xeb41ac80270862 0x94c0d183bf0376 0x2dc06080c711a2))) (q (q (w 0x144c367889907ca 0x20ec3f280010073 0x72426440019072 0x9f61058863048a) (w 0x1fda02dc05b0375 0x6403800104be 0x4fc21481490475 0x6b43b94149903e)) (q (w 0x6000800d001e 0x65c15e891b04d1 0x9a6038835e835b 0x20ea146ca450095) (w 0x6c4022429184be 0x444204857705ce 0xcf400781bb0126 0x6c6107888e808b)))) (q (q (q (w 0x1fc20f8c1f10295 0xb643f6420f86e6 0x10e1f38042852b 0x1864424803f00a1) (w 0x2a72028c3fb12ba 0x28216cc3ed07de 0x1c0401b40a1819e 0xfd407942e78016)) (q (w 0xc5613a8a6481e7 0x40c1dc802500a1 0x1bb44288867114e 0x70c0ab40518dce) (w 0x34c011858882af 0x88c112837f02c2 0x1804492824513aa 0x70e10580050c1a))) (q (q (w 0x64c1d483e500a1 0xf4091405187f6 0x2a3c49982270247 0x82c155860d0c02) (w 0xe0c01987008637 0x168c37b82751132 0xf941d48005150e 0x18340918a8e8067)) (q (w 0xaac46589350de2 0x48c120431d84ea 0x1834091c20b0486 0xf94028835c8647) (w 0x21544bd894e80a3 0x42196c3e50912 0x1e72008c019002a 0x4200ac79b0016))))) (q (q (q (q (w 0x93200cc3ed07de 0xcf626884d706a6 0xd3642888670179 0xd4e1d483e50771) (w 0x1d920c3c2a5030d 0xa3c006435587ca 0xe641fc8414851f 0xcc618c833086af)) (q (w 0x1b3442888490ec9 0xd663ba87670a26 0xdd41c3846d08e9 0x24dc20a80250ea2) (w 0xf94025835305ce 0x1dbc3b080d30eca 0x1a2436788551132 0x1b3442881030dae))) (q (q (w 0xa143bb83590a26 0x1dca1acc7670eea 0x11341b8425784ae 0x1043b2804b10ba) (w 0x1dbc04e8247020e 0x1b6430686cd0d9e 0x1dd414287770a26 0xd02020c3f507f2)) (q (w 0x226442e853b085a 0x91204ec3a910aa 0x9404e84dd06d2 0xd4c17380a314e2) (w 0x1b6430683e50096 0x1b3442886cf1132 0x26e429a40a38a26 0x17ac2d783e70932)))) (q (q (q (w 0xacc22684550c2a 0x96c12281c9039e 0x183416284dd0a3e 0x214436788550db2) (w 0x144c36a86b70d9a 0xd641fc83f50082 0x1dbc3ba82850eee 0x95a083c7670ec2)) (q (w 0x185c0e482450416 0x1d84483853b0352 0x6a63ba82c50ede 0x6a20e7c9b50cb9) (w 0x215436c860d06aa 0xfd402085130d9e 0x1ddc3b3835907f2 0x1060838775050a))) (q (q (w 0x65c07f807f0089 0x7041f882f51232 0xe4c57885e9069e 0x29f426e851f034e) (w 0xb9c04e80b7004a 0x1d941f2804b06a6 0xdf408682df01d2 0xfe41fa8041019e)) (q (w 0x1dbc3b0835907e6 0x144c36788990e42 0xaf43ba82850eee 0x7a020c7790ece) (w 0x1043b4401f8812 0x11655388468083 0x3204ec34b03d5 0x9d42c240c98192)))))) (q (q (q (q (q (w 0x6a610b800c820f 0xb54510819b12e9 0x320f5c27305e6 0x8c400641398272) (w 0x8c611a800c842f 0x32119c2330019 0x8bc0064235846e 0x336066800c845f)) (q (w 0x32062c0c50019 0x142400642378a0e 0x92e125800c848b 0x32127c24f0019) (w 0x854006413f827e 0x5060a0800c842b 0x3212bc29d0019 0xa6c006425b850e))) (q (q (w 0xa26144800c850f 0x3211cc2390019 0x2764006429b931e 0x26004800c853b) (w 0x32159c72b0019 0xe9400642f388d2 0xa4e149800c85eb 0x321a5c5bf0019)) (q (w 0x4cc006427b84f6 0xd3e1c7800c8267 0x832131c21d04c5 0x874018420d843a) (w 0x51e0a3800c8063 0x320dec21d0379 0x244006408b8116 0x5260a4800c8123)))) (q (q (q (w 0x3210ec2690019 0x108c1b0400d865a 0x211c1c082e284d3 0x8aa171c51b0aba) (w 0x180436780bb0f82 0x4ec2b7422b8db2 0x140a09dc50d0ae6 0x42a196c531042a)) (q (w 0x1d41e4410b87f6 0x1d6433885110c2 0x146c423819f1599 0x4de09b87dc86ab) (w 0x8c201bc00b006d 0x6ea1acc4e709ee 0xcac071804d0166 0x31c060833e809b))) (q (q (w 0xcfe1f287ec8167 0x41a1aec4ab0fed 0x2b5a18ec3e5063a 0xc8c48e835f830e) (w 0x2aaa1b0c0bb0c02 0xf940838275066a 0x95c0648232866b 0x1cdc01c826686c7)) (q (w 0x1d6c3ec87f90ff6 0x28cc24384890fde 0x1fdc28886d50d6e 0x143a133c7f90ff6) (w 0x99c15987ef0026 0x233c3f6870f073e 0xb840f4820503fe 0x1fec15e87f700e6))))) (q (q (q (q (w 0x1fe43fe8737088a 0xe4c28f827c8027 0xcfc0fe80b90176 0x38c30687d9019e) (w 0x144405b86d90d9e 0x1fc4147820b0dba 0x1ed43f980cb00e2 0x1ce3f6826b0ff2)) (q (w 0x150428f84890231 0x32e42a89070726 0x6440fc807305c1 0x11143fd80130316) (w 0x4e3fe82bd0e6e 0xe43a380691209 0x1fbc10e87d90fda 0x1fec3fb801308e2))) (q (q (w 0x1ff43fc8737088a 0x32400440138ece 0xae2004c76704d6 0xe60a082f3053e) (w 0x7d40b9815114bd 0xb5408987ec80d3 0x1a438785270c46 0x243fc8737019e)) (q (w 0x85410482f3053e 0x50412280c90462 0xa7c06480e30072 0x1d9a004c76705e6) (w 0x243ce8737043a 0xe610189308013 0x2bc2034c4f313d5 0x22aa039c419073a)))) (q (q (q (w 0xf0a0b9c85110ce 0xc4c428869d10fe 0x5ca0c8c3f9095a 0x1e320b9c3fb0956) (w 0x69426841f59042 0x7ce13981f30446 0x1d9a01dc26d0075 0x80e3b28449051a)) (q (w 0x247210ec335115d 0x131c2ad42678336 0xf94366803910ce 0x146c17e87690a26) (w 0x1043b982850eee 0x94a142c7650eea 0xcd4428835305f6 0x144c36786cd1132))) (q (q (w 0x1d9c01b83a90ed2 0xa143af87650eea 0x1364318808684a7 0x21e4ef855d0b5e) (w 0x29f4409816b14e1 0x108c286843d090e 0x9412282030eda 0xd4c173833505fe)) (q (w 0x183444c88550ebe 0xf9436c86cf0082 0x1da428983fb12c6 0x1d9c01b82530ec2) (w 0x218a020c7750eca 0xd8201ec925007a 0x82c36c86cf0726 0x5ae13a81070a26)))))))) (q (q (q (q (q (q (w 0x272019c033006d 0x8d204ec37704ea 0x21741a042038cb2 0xdc1d4889910aa) (w 0x21241fc80a2846b 0xb9c366885114fa 0xdc28986cf1132 0x1dd43b582fc8147)) (q (w 0x48428a40418082 0x7e60fc80408243 0x25fa128c2510081 0x2a40d54253807a) (w 0x153a003c20b000e 0x2492054c54d11be 0xac442988670cca 0x12d420086388357))) (q (q (w 0xa16433885106f2 0x86a09ec13d0081 0x246c04a421b8a3a 0x68e1f281a2851b) (w 0x5fa0e3c2ab038d 0x1ff20bfc2b10056 0x1b4214fc7eb0016 0xace52d851309b6)) (q (w 0xae6386800b0e1d 0x255c2b9840913d1 0x4fe09f804085e7 0x1020bec17d0081) (w 0x16402041398272 0x5760ae804080b3 0x8ca0a0c1410081 0x8c217dc4eb09fe)))) (q (q (q (w 0x1020d4c0c50352 0xd4c01b415b82b6 0xb3606c82cc8463 0x8ca0a4c1490081) (w 0x522119c4e909f6 0x11bc0254149851e 0x526064814885fb 0x24920bcc1790081)) (q (w 0x52a0abc60d02ae 0x13744a884850702 0x77601181dc867f 0xb8a1a0ca63007a) (w 0x31407d42e390ce 0x5dc02040c581d2 0xd4e01b87e082ef 0x11a106c47d0419))) (q (q (w 0x8dc1b1404788fa 0x87e10f803686c7 0xda1b3c9fd006d 0x14401b436990ba) (w 0x38623c80e080a3 0x24321a1c343006d 0xbbc07c436b88f2 0xab628d82ac81f3)) (q (w 0xa82142c3130509 0x7fc02042a18416 0x806100804083ff 0x102102c2050081) (w 0x594020424b8496 0x7ee0fd804082cb 0x102037c06f0081 0x194020407180e2))))) (q (q (q (q (w 0x5660ac804080cb 0x1020a1c1430081 0x5d4020424f849e 0x1060bd804082eb) (w 0x77a022c9cb0089 0x50c436417b88ee 0xbb617686d883bf 0xcfa056c0ad01e9)) (q (w 0x90c1238211039a 0x146c155848508be 0xb0425f813a848f 0x174c00181348277) (w 0x9cc2c585ad01aa 0x8941138a1f04da 0x904091824302aa 0xe300860d0416))) (q (q (w 0x17a06ac3e51579 0x8ba02fc143061a 0x641534241849e 0x17cc0d382a0854f) (w 0x150428e848f0c7a 0x91a150c2750a7e 0x1b34306885510ce 0x8ba123c6d90d9e)) (q (w 0x5e2066c0cd027e 0x50c0b1c17d02c6 0x6ea177c0d914ea 0x44407480eb04fe) (w 0x12c3ed4111821a 0x38a189c80904ff 0x8d41a4824f0192 0x1b341b482850676)))) (q (q (q (w 0x1ee428983430d9e 0x11bc236851b1006 0x1f6c14a880b00e2 0xbba142c8090626) (w 0x18c038828501be 0x18e22488090626 0x2ab206fc14302f1 0x79415782711042)) (q (w 0xb2142c20b0a36 0x14ec0cb826b07b6 0x51c0bd81c1055a 0xcec10482110bde) (w 0x67c06483ff01ca 0x5243cf82ab1182 0x188c401873b0f72 0x108c21288550db2))) (q (q (w 0x1b3c1b480631002 0x1f6c1d482d70a36 0x144c366885110ce 0xb640482951016) (w 0x293c19b82851359 0xb5c016802b0356 0x1ee421287db0752 0x1834031851b1006)) (q (w 0x1b3c42a86d90c02 0x144c366886710a2 0xb640482951016 0x12542448acd02dd) (w 0x3962f786b10a36 0x39429d812d0fb5 0x219c36788551006 0x6ac015802d0ffe)))))) (q (q (w 0x1ee4289851b0d9a 0x202414a880b00c6 0xb5c1d487da825b 0x1b344338851025a) (w 0x202414a880b0a26 0x208401e8aac825b 0x79415782710802 0x200c3dc820b025a)) (q (w 0x1b64300860d0a36 0x1b3443386cf10aa 0x202414a880b0a26 0x6e424a836a825b) (w 0x12140c1826f0906 0x1478a36 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581168),(1,71946615462322433109485020289555669038),(2,67),(3,6287846590661822541791999155150867),(4,125906430115892),(5,16979255381),(6,69289741610123846512237058394652581940),(7,163),(8,14631420108),(9,106115221143638),(10,16980115520),(11,210015244632123),(12,16980353230),(13,544992733677658150),(15,1148531717184864401),(16,37480611406061045989883941),(20,108202919607636519910367311),(21,572025880273395757),(22,125902604992599),(24,623988277988792413891719200821),(25,572010484829167681),(26,1039954866955889638193643339794),(27,8322211925),(28,572025880273846364),(29,1387144423317872660),(30,170428463489031),(32,101166882275464),(33,2576175538225075449395465035399212),(34,7748194943147316844747545991725100),(35,4575346525265165926444),(36,37480611406062145702838309),(37,66527433515093),(38,62871374572385164749504644),(40,4685981957011966451797),(42,96766755176583),(43,112709673779335),(44,1122439),(45,9799016580),(46,13909885432916423139390),(47,1135033010111971461),(48,1711436586065436741),(49,69825901363287),(50,1122437),(51,12349259909),(52,1148548762098712766),(53,1031437027898433672),(55,1187977),(56,137),(57,65803925509050871031352742766369308689),(58,15238051006223309529110),(59,6287809450646701934214587122753557),(64,2064508),(66,918837137985609860),(67,4259929638372505564529667108835480893705797676),(68,1153061707238965398),(69,1130504672546816052),(72,950360687451996212),(74,513188183530352371936609594222453981839408),(78,63144820480370397701593152072028954656),(79,846844682090599986999861616644),(80,11438305467010342338566),(81,299610809278993474452049002500),(82,12618969113984703545351),(84,77380587633871626777886892),(85,10000318560),(86,378347999841009668),(87,15090976935049859096580),(88,4685909891719199367190),(89,112710814703750),(90,1032565307846628751912773066805),(94,7748727257969816233773376708730962),(97,140203236384913),(98,120958896726068),(100,1220660),(101,4649875535183961005245089999778648950145589252),(102,103366442131508),(104,68913457736019122187853889),(106,114852565035850290759737397),(110,1396277519539953683),(111,1031425480878784645),(112,38085258954455229361668140),(114,34894767858754710208782252393345500922080336920620),(119,66527500755040),(121,1540284404982276118),(122,378313914779222020),(124,32039855012066195602448388),(126,126459139006569),(129,188022797295635),(131,4612100396326712680468),(132,112712559575188),(133,1022576860013929463193937829926),(136,8191210147225114165380),(140,32040223829836485148057604),(141,77077544251975361669415054),(142,563016478237302820),(143,124809201172684),(144,544992733073539092),(145,11437368682001281228821),(146,14647097636781151133702),(147,37782326446705681499455508),(148,1531274456545263635),(150,69825431527477),(153,139104798310452),(154,1315106069726666756),(155,107602810129430599837450276),(156,11611185204),(157,1148544913472225455),(158,15369347237),(159,11074052148),(160,15369281588),(161,15369281669),(162,114860939934234693262360653),(163,4259959615288764853429926354168168557362815035),(164,1581108),(165,33854018585804027250196524),(166,9371945897976021762183),(167,1531274456545533971),(171,71946615459846855299177083151550160945),(172,11745419399),(173,15503581351),(174,15503515783),(175,29319919527907518755242016),(176,1819512527936544812),(177,1035929080371937414),(178,11879637157),(179,80273342496881),(180,1148555360443424943),(181,2535600813986189848000797461717045),(182,139103590695117),(184,14093884496543895789647),(185,124826276857168573766492182),(186,101166882275492),(187,96768164659336),(188,101166211170440),(190,101166882259080),(191,122106193817088749860282421),(192,103366625956796000312016900),(194,18611342099260499994968268333807779889),(195,1751958533525987372),(196,125352446599264),(198,122113314206249757130063904),(199,520008283728189314039484319294952101789772),(200,124825760307802113252712527),(201,38388006967742993730805780),(202,8215262291120861381497029038063620),(203,102266259734690),(206,4686036011202611175489),(207,114859759342613973703311405),(209,4612231013362437890068),(211,1787976885251268612),(212,1098979475155214388),(213,1860056473280094255),(214,631407757643117854173751951514),(216,15385134050510213914643),(218,435580207154399965940830382033066099327008),(220,945901049773382152848377651260),(221,9798992004),(222,9298226487220465991733),(225,1072088114281993257530836820006),(227,113945944534679554886213685),(229,170427658133519),(231,911217564834492595091093708822),(232,1126004373065261203),(233,128462463042712374295805999),(235,1693478812337889364),(236,75564874335436931207626914),(238,378322711207911430),(239,125905155579988),(241,11438233373679492153362),(242,210015244501051),(245,7708108024104677745792057365340192),(247,76169263404208260807491720),(248,63473212974268260533231497333040332844),(249,7464689339364227666481515552194605),(250,589420569120358466090316920785095409156102),(252,12953460911),(253,11879702673),(254,4612235524108890841148),(255,12953460909),(256,11879686289),(257,6896623436806820511134950149881908),(258,12953460881),(262,1711473419906539573),(263,16980426854),(265,1932092070642745363),(266,12550823988),(267,9002857885867223318580),(269,1711436583985127484),(270,69215615403944834570395701),(271,38387158345452511361024053),(276,15385147558008749203492),(277,1697903792789823493),(278,9335043388883439091857),(279,846777896022474804),(280,1531277205459083332),(281,1130506872912248884),(282,1032478868691268590847188967502),(283,16980549684),(284,1022420481855488052),(285,10134536324),(286,10134519928),(288,103365100077108),(290,16443547700),(291,933445177628139969417761529878),(292,135802438254779),(293,12953526324),(294,279808000370424893023302664236),(295,1515572),(296,1581241),(297,6287809451250242389718028985401383),(299,16980090932),(300,13758505095),(301,103915527094324),(302,66527500755028),(303,16979460183),(304,484580867950477526198262923972349360717860),(305,76170444067899766597582901),(306,9371945894126522908814),(307,1387141674136117293),(308,1099005318040682629),(315,122058542899342),(317,139100570288180),(318,51509735027119074660960467526392889348),(319,66527433588823),(320,140200551743650),(321,1387177408666705940),(323,9445872477611964604468),(324,1139514621251829812),(325,4132561619850535206916),(326,34439476009491634409293380849469212009497193218096),(327,12953559092),(328,8322416727),(329,1148513574035144756),(330,2072672),(332,4612194975767178092576),(333,1022418281489924148),(334,134698496589876),(335,17047724158),(336,34712057837009096456689305059443140879224660131844),(339,9335151509362309595324),(342,115464222261430136812830767),(345,4612231013362102345796),(346,106115691282594),(347,1396185711593791535),(348,16979722256),(349,864757655888633920),(351,37480722248663321169739820),(358,12349243527),(361,7748672788607534238684773337251888),(364,139103053660244),(365,139103590523025),(366,11806479192865823432752),(367,140202632241302),(369,68623971457932995598547970588594946110),(371,1531277205459083284),(372,9371513496330056687701),(373,120958896709765),(374,207261968801828),(376,38387859393794253418905662),(377,77078245480485828571938902),(378,455606669324576698553827295284),(379,940937193163787259717503000608),(380,103366643581068),(381,1022420481855356980),(382,544997684231725141),(385,114859316620751259287593005),(387,1459212463857246212),(388,1459221259950268420),(391,9298190449627622776996),(394,1387177409069359124),(395,124826276857169123924820030),(396,108210298305266003730644999),(397,130870905833634631948607524),(398,38388006895679352244543541),(399,2072696),(401,15975267724133830926357),(406,77078097897519442973646900),(408,3992255358286344075823773156706035394750595076),(409,4021840605965778468868),(410,126038965866614135877804085),(412,140202699489400),(413,15053020595190753755202),(414,500914421643819640010615308132436888911916),(416,93696215510536055867875349),(417,544997133670604885),(418,77078282337941328869294242),(419,3689691126247949647876),(421,828757999954968628),(422,1022576860456655824562393112658),(423,139100570148916),(425,8322375767),(426,34897589168445561679307855981902988335103909249070),(427,12987016787981905879119),(428,1112490274037334068),(430,69826438291542),(431,32040223861371028388487172),(432,71946615454890561596420524548699815957),(433,139100570402868),(434,544997681681260576),(435,12986944728738264948768),(436,1878068120661958733),(446,140202430939286),(447,11363649248705133297709),(454,9335043388884110295188),(456,11806425167262682431505),(457,15385147558008279416877),(462,12987070831176427241489),(469,1531277205727518788),(488,140202699489376),(492,140202498285778),(514,9003042556542427963556),(517,762659319474267695125717221380),(537,107598567378292548068548676),(544,129757741613220),(547,6247229765882061438279230744051718),(551,1540340480276619349),(562,130857387475110),(570,3763487110841554223108),(575,680110070025592902),(576,14462814842529937571886),(578,1720444884832075841),(599,13208377720715449483311),(609,1697904893777821703),(667,15089914069593136472110),(692,29319919527918515348176916),(696,131401304367238),(702,1751936540138848260),(703,869299194036617277),(704,1769950938648330244),(708,1823994134176776196),(709,3318039),(710,1842008532686258180),(712,15385147558008749203476),(724,3547409),(727,1769972931565568044),(729,3252501),(739,3318043),(744,3350817),(746,3252517),(751,3252519),(756,1783483730447679532),(758,1819512527466643500),(768,3547445),(769,37783433305411993916112928),(774,3547447),(775,1153061705292939448),(780,14093884498193632993367),(783,4464580475937112850464),(784,1711436585125765173),(785,3547457),(790,3318085),(803,1896082519909613618),(809,15385147558010427047996),(822,435612606965043340591911241923478046261254),(836,3514721),(842,111225344864159682556985361),(844,3449189),(846,3383655),(859,3481969),(865,80273342496864),(868,37783101318059662709923844),(869,980482667179423296885994389537),(878,544992733543440404),(882,1144039658134380649),(897,125352446599252),(911,13577312605488242360365),(915,15053034108739421585474),(922,544994935452770340),(930,4612231016111485501508),(936,14021056788617746849869),(985,123314344747336099095494722),(991,123314603042287727034376258),(993,135805055565988),(995,126035128835760413234176053),(997,2535563670948496279326200072478766),(1040,170430141284371),(1045,990904630581239956),(1051,1153027619828400290),(1058,12618036870511105556559),(1059,1720444885033271358),(1060,1540282755446382614),(1062,3416421),(1064,3383639),(1066,3416445),(1067,37782916796576829731733536),(1073,170428463489046),(1075,3383679),(1078,10134519892),(1084,139100905914530),(1085,3468402264857574031380),(1086,3121473),(1088,12416122944),(1089,1148524018187550862),(1100,3416405),(1107,3449173),(1112,11363649242107861958661),(1116,12416122932),(1120,1720444884831944769),(1122,544971293066657824),(1123,544971293200875552),(1128,66524010545172),(1129,169328347742228),(1132,262470492037476332793191841836),(1137,14093884491596093440062),(1143,3514709),(1145,3449209),(1148,13209409045030117236743),(1154,10134519894),(1155,563017031751532604),(1157,1396185707835703334),(1164,106115557081250),(1165,1148555905367113890),(1166,169328817643556),(1167,12987016787981905797152),(1170,170428463489062),(1177,1396185707835727910),(1179,1540282755446382662),(1184,1860055372158091323),(1193,77380661402821424854696098),(1199,170427859386390),(1204,101165002981399),(1221,15435874387),(1231,32040223973969267557703684),(1241,7231862348606625349765),(1250,6896281739058667973788143892611076),(1251,886471457437845056170932953120),(1257,13208337187768912502791),(1277,111225787599528250737033264),(1290,1396172513696170031),(1295,14905446628856040955950),(1305,111225344855152483302244369),(1309,309514329740872988338164072470),(1319,1697904893777846279),(1325,544986138151632964),(1330,169328817643540),(1337,140203236540623),(1338,10134519904),(1342,3210030734989714432004),(1347,14093884498192760496193),(1350,1441221704109490224),(1351,1396185707835727894),(1353,12987016787981436035104),(1357,11806479192865823432736),(1359,10000318548),(1360,13577312602188096593959),(1374,14020088505352482988085),(1376,500954135271504628008950114568475656069137),(1390,13429788193594314104876),(1392,119860593524832),(1400,119687567288493311217205314),(1407,122058542735495),(1408,1108016365720846471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719986 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x12140dc82ad0295 0x5be155851b033e 0x11c421d812b0481 0xd540a580e500c2) (w 0x186200851b033e 0x20c0dd809315c1 0x3b4075819700fe 0x1cec06280ff01f6)) (q (w 0x2bfc0a6846480ff 0x99407481050376 0xb0c1b680848107 0x264041810d01ee) (w 0x17442c68117003a 0xf6c01c84950676 0x33c069826500fe 0x12cc15b8247118e))) (q (q (w 0x9ac06480610382 0x1004254814702de 0x121441083f307fe 0x5243cf82ab1182) (w 0x219c01687ff025a 0x188c306884d10aa 0x144c36c86cf0d9a 0x155c28d80631002)) (q (w 0xa5440588030f72 0x4e4149402d9012 0xb4406873b0482 0x1cec064825b0382) (w 0x55c33640618382 0xf41678821142a 0x183431182a90416 0x144c13a86d90c02)))) (q (q (q (w 0x200c3dc879f00c2 0x18640482951016 0x20043ed82fd100d 0x33c44140639012) (w 0x1b6430680eb12be 0x7fc04b81970a26 0x5e40be815d040a 0x7240a481c10e76)) (q (w 0x8640d6407f84a2 0x1b0c055804d809a 0x119c1908327064a 0x143448c82e102ca) (w 0x1cec0cb807104a2 0x29cc03f813d0286 0x12c0c4842300e2 0x18c40482a30382))) (q (q (w 0x1f6c016880d00c2 0x2344095817880c7 0x1fe40480e3016e 0x218c0a880cf00e2) (w 0x144c36c860d124a 0x1840a4806304a2 0x9446940619012 0x33c03f4027804e)) (q (w 0x18e03882510292 0xc0c31085af0901 0x37c3ff40838912 0x200c03f8a750106) (w 0x1b643008807058a 0x202c28986cf10aa 0x9444048149052a 0x82c03080630486))))) (q (q (q (q (w 0xb428986d90c1a 0x18e03888090292 0x257c06780ab01c5 0x1c4031815102ba) (w 0x144c36c860d04a2 0xf12031c8090292 0x202203fc3c706f6 0x9fc031880101de)) (q (w 0x47440540639012 0x2024031879f052a 0x61c01e81f4810b 0xc5401181350ba6) (w 0x200c3dc819b0416 0x1b64300860d04ea 0x1e7c14a880b0a26 0x24e042880900c6))) (q (q (w 0xc604c80310881 0x1f453a83d10111 0x98c018871100f2 0xf6c0de835f0332) (w 0xc5405b80230196 0xb440688030416 0x1b3c13a857b00c2 0x1ffc042812b0c02)) (q (w 0x1b64311880705ba 0xa5440580930a26 0xc6031879f1012 0x8bc14d82450809) (w 0x5d2030c141049e 0x65c2b581db03c2 0xa6c19680610502 0x93c04883590116)))) (q (q (q (w 0xb4406873b0282 0x18c06482950af6 0xb63ff8031048a 0x201c016847104fd) (w 0x4bc21a402d9012 0xbb428a4031892e 0x1ec10081be80c3 0x10fa042c13d00c7)) (q (w 0x22e28284a3027a 0x2460d981b702f9 0x1fb2049c2bb0f35 0x8c1af4097805a) (w 0x1f1c1f2816a8157 0x32e09c834a818b 0x299430f819b06c1 0x144c36c8601123a))) (q (q (w 0x65413e40df8096 0x26127800881cb 0xa4a074c0d90ae1 0x183a065c24f0196) (w 0x3b62ba8251052e 0x7a40ff81f90519 0x7e414940ef85c2 0x92c14782e103fe)) (q (w 0x7dc34a40f7857a 0x271c3d989c481f7 0x82c205841f0632 0x2d409440ff800a) (w 0xc0f1841f075a 0x107c18c8588816b 0x2e410580df031a 0x3941b040df8dba)))))) (q (q (q (q (q (w 0x1a74306800502c2 0xc8c15280b90d9a 0x137c19840e58db2 0xbcc3e182ff0772) (w 0x135c16d84130736 0x69425484ad0fde 0xae407281f306fe 0x14a406f81130596)) (q (w 0xc8c09580810546 0x82c36e8061018a 0x1a743068623000a 0x180436a86b70d9a) (w 0x1fcc36788990db2 0x37e289822b0096 0xafc1d5833d077d 0x234c07f8131004e))) (q (q (w 0x1b3c44c8601000a 0x1b5435b86cd0d3a 0x82c50a85e90baa 0x1a2454986d90c1a) (w 0x932072c5130dae 0xfc184845d0756 0x49413e89d302aa 0xfe00280b90176)) (q (w 0x39409882c70005 0x2a4c01f88d301fe 0x1a7436788990c02 0x12c36b86890d9a) (w 0x287c316853704ea 0x82c50a85e90baa 0x9cc28986d90c1a 0x48c05a403f84da)))) (q (q (q (w 0x14dc2c5803f0592 0x155c1058a15143e 0x1b3c44c86d90c1a 0x37c02585130fe6) (w 0x12c3f687f70fe2 0x1fdc10e8036807f 0x87441240b5900e 0x2d42378801041e)) (q (w 0x1fda01fc03f01fa 0x71404d40b588de 0x54c0e58053124a 0x173c2f4859d022a) (w 0xe4c52781250afa 0x1d441ad84dd0a3e 0x267c05c823505ee 0x8c41738845004a))) (q (q (w 0x16a444c885510a2 0x1b6436786cd0c1a 0x1e9400283430a26 0x11b404083e50752) (w 0x543ce879f08de 0xfe01f87a30126 0x257c1d88455078d 0x1dc0ee80f503e6)) (q (w 0x183436e80610046 0x1b5435b86d90c02 0x214434e88f90416 0x4206fc5110d9a) (w 0x18a072c37d003e 0x21b407282810946 0x234c205812b003a 0x18e10587dd001e))))) (q (q (q (q (w 0x26ca042c4a30109 0x39443681df061a 0x18c05b80850502 0x9cc13685e90baa) (w 0x3c16d80df04d6 0x1f7403886010fc2 0x1b64306820b142a 0x1f94560870d0a22)) (q (w 0x1adc36b86890fbe 0x141429485110daa 0x6c2031c7e90fba 0xd040c080f5008e) (w 0x1b3c36e80610046 0x1b6430686cd10a2 0x3cc07340478a22 0x22c42c481a70426))) (q (q (w 0x214436c86010dae 0x2162e3820b0d9a 0x4dc1978025060d 0x18b4042822104c2) (w 0x11c1368a1f0bd2 0x1b3c42687b10fc2 0x28540c8841f084a 0x214434e88f90c1a)) (q (w 0x1804105837f0d9a 0x37e3ed85110db2 0x88409b8add0e69 0x14dc2f486ab010a) (w 0x1f84023826d143e 0x1094367884d0f62 0x23e43068a15083e 0xdfc36688510d3a)))) (q (q (q (w 0x144436c86010416 0x1f6c3ef806301be 0x7ac2078392808f 0x215436c86010c46) (w 0x125455e40638d9e 0x18c46c807707ce 0x60415280f300fe 0x8c1a081dd015a)) (q (w 0x47418a8a1511f2 0x1ec43f080470416 0x180430687d90fbe 0x214436788550db2) (w 0x1e6c28886cd0d3a 0x27a023c03f0fb6 0x2144306807700c6 0x474011820b0d9a))) (q (q (w 0x144c36c8601062a 0x1f7c12e804680c7 0x5a4153403f807e 0x4e439a8293090e) (w 0x95c11b85290256 0x1de1808432808f 0x93c13d8133008d 0x243f78737008f)) (q (w 0x2dc0d1407f8096 0x2040068489010b 0x93c00487ef00fe 0x143c367804b0fda) (w 0x1fdc02587f1007e 0x19402f400d8096 0xbfc27f820280ff 0x121c1228441087e))))))) (q (q (q (q (q (q (w 0x5e40ac8162815b 0x37e038824f0696 0x2e00580b5041d 0x3f40a0800f01bd) (w 0x28a006c00d007e 0xd0c11882e7004a 0x37e0a080de816b 0xf7c1f3801d01f1)) (q (w 0x38c17a874510da 0x1f8439980470fd2 0x32412787db0fca 0x75c3668191083e) (w 0xfc03880df0fba 0x1f9423787d90e66 0x3600687db0fbe 0xfe0bc804f02c5))) (q (q (w 0x42ab82fd0025 0x8ea023c00d04a2 0x2dc07182cd00be 0x226410787f105ce) (w 0x11c40085130d9e 0x11e006825100e2 0x11c07e804b0025 0x11e00682510aae)) (q (w 0x4ac03082bd0afd 0x814170404f82fa 0x18613580ac80bf 0x13a056c00f01ed) (w 0x32037c20500de 0xf7c04a40df81da 0x123c12a8249049a 0x24640cb84d50922)))) (q (q (q (w 0xe7c51982bd1236 0x1c340f481ff03f2 0x1c4128806f009e 0x1b5435b87b1001e) (w 0x11bc28880df0fd2 0x11c00680010fbe 0x462023c0470fb6 0x1b74468828304f2)) (q (w 0x150413580ee809f 0x3402380ac812b 0x11e2038010801b 0x9a206fc0c10375) (w 0x21e40ec40e58286 0x101c09d82810a02 0x5b400c801107b2 0x29cc04085290116))) (q (q (w 0x340078423043a 0x37c116408b812e 0x3ec43c870f05d6 0x6419084a9097e) (w 0x1434539846708c6 0x8041c640df8fee 0x96405380b303f6 0xf6408f83a700fa)) (q (w 0x2b0438780c30032 0x1fdc03884eb09fa 0x20ac1c640e78a52 0x33c1be80110166) (w 0x6c4af88790546 0x640a8815d02b6 0x2040738a7301be 0x3c02587f3018a))))) (q (q (q (q (w 0x1b5c344860d001a 0x1b6436786d50d6e 0x2ec19940198a26 0x354527801b8172) (w 0xdc1d482e70462 0x1b3c42a88990fde 0x1f1c14887f68167 0x144c36780b308e2)) (q (w 0x6604b808b0032 0x72c08a86cb0135 0x2a4c1cd835b00a6 0x173c2ce82710bda) (w 0x15f42238589068e 0x9c17380b9024a 0x16a444c83930d12 0x1b3c36b860d0c02))) (q (q (w 0x144c5278a5b0db2 0xea43d287970416 0x1e7423887ad07ca 0x1ea43cf8093002a) (w 0x3b404040198032 0x7440dd40538032 0xc8448d81971232 0x119c0ff81f90286)) (q (w 0x108c286804102f2 0x11d423f80e28117 0xd5c01380b70172 0xea4261823105ce) (w 0xf9403880010026 0x18041058251012e 0x1a2436788990db2 0x155c02985130dae)))) (q (q (q (w 0x4e00c800d0892 0x6ec0cb84bf1601 0x33417d82150272 0x3241b1834f04f6) (w 0x66127850d04ae 0x110c24382ff0565 0x108c0a08245087e 0x24e10a821680a7)) (q (w 0x26e03d8201014d 0x202059c15d0375 0x4c006800f0032 0x29f407980a2818b) (w 0x1fbc11882e7004a 0x122404282f4804b 0x2d43fb408587ca 0x21205ac6cf1132))) (q (q (w 0x214401280b5049e 0x144c36786cd1132 0x31400283e500a6 0x4e04b8013001a) (w 0x2fc1a081870b61 0x8c28986d90c1a 0x21b416c82ea804b 0x43c0868879011e)) (q (w 0x65c075800f0276 0x21609d800f0502 0x80403d8055153d 0x3c09d8085045a) (w 0x2a7c0fd838c80ab 0x1f402b809b014e 0x1542038011074e 0x30c038800f05b2)))))) (q (q (q (q (q (w 0x134a008c00d0026 0x14dc1fc80e10e4e 0x106420d82a504e6 0xe7c1c88365118a) (w 0x44386811303ee 0x1f8400684490aae 0x1b6431187e50f62 0x1b5435b86d70d12)) (q (w 0x1e6c3ed87d90a26 0x1c01240118026 0x4745328063025e 0x44040800784ea) (w 0x144c36c860d0c02 0x34224879b0fb2 0x4600987db0fc2 0x1b2c4fd402581da))) (q (q (w 0xa0c2ec81a1026a 0x6042c488d10dba 0x214436c86010206 0x144c36a86b70d9a) (w 0x73c041804e80ab 0x69c06e8863017e 0x180430685b30bbe 0x1adc36788550db2)) (q (w 0x252027c5130daa 0x2154578840f091e 0x29402a40578d9e 0x155c027807300ae) (w 0x1b64306820b058a 0x1b5c34486cd10a2 0x1f72027c39f0a26 0x2a7c458815d0116)))) (q (q (q (w 0x7443680e3016e 0x143422482bd009e 0x82c12887b10fc2 0x3c28986d90c02) (w 0x760098071001a 0x94400e806f0e19 0x2a7c4b4401d8026 0x13e0a8815d12be)) (q (w 0x24640dd8a9f0099 0xc841938325032e 0x119c0ff81f90286 0x108c027804102f2) (w 0x1f64038801d0e06 0x1fa428986d90c1a 0x14340078251004a 0x4c3f287db001a))) (q (q (w 0x3dc3cd40118022 0x440078018803b 0x7ec0f34019801a 0x12fc0ad82c1011a) (w 0x44006800f0196 0xfe41fa87ca804b 0xe741b28419118a 0x1c3408981f7073e)) (q (w 0x144c36b8689004a 0x1f6c3f287b10fc2 0x4c00c87e90fb2 0x44009800f003a) (w 0x4e1f3891e8023 0x6600f80470111 0x761c9828b01a9 0x7e09080210db9))))) (q (q (q (q (w 0x8623e84790909 0x16ec1df80270b01 0x1401e81e30246 0xb82012c14f0416) (w 0x124113402784a2 0xa04088403d844a 0x11e007807900f6 0x1e6c3cf83e50f59)) (q (w 0x20941f287de8093 0x13e0078196809b 0x20da02ac00f0569 0x3c48d4057801e) (w 0x1be007891880c7 0x254a039c00f0511 0x3c1404079801e 0x1f6007834480f7))) (q (q (w 0x32a041c00f0221 0x154172400f801e 0x20c0ff802680ab 0xbe4027408381e2) (w 0x1f1c19a8816810b 0x15c0ff80548117 0x8a405582d080ab 0x1a3434186230b22)) (q (w 0x23613a82990836 0x4ec46c819900f1 0x1e628683f307f2 0x20fa047c06f05c1) (w 0x7e40374095863e 0x46a02ac05700aa 0x13a02bc1f902b6 0x3ac02b808f03fe)))) (q (q (q (w 0x20a02bc2bd0202 0x1c4071810d00ce 0x1dc01888d880df 0x11ac20f8941095e) (w 0x1a423040318d3a 0x215c08a80990ae2 0x1744195810f072e 0x208c19d850d00ae)) (q (w 0xc4401882ff0602 0x229c34c83c70772 0x150437386ed10a2 0x31c03f88170912) (w 0xfe4037823d01b2 0x20b43e683f307ea 0xaf41f287f90752 0x1f9c29980550aee))) (q (q (w 0x254440883900e2 0xd5c36440578f56 0x194c340821b0a82 0x2ec32f885110aa) (w 0x1fe402b887b1092 0x25441c87e707ca 0x1104185833880af 0x122440b82bd00de)) (q (w 0x4ac3778541090e 0xb9c093884111de 0xf9407180b70326 0x1c406787f90fce) (w 0x1eac4408839012a 0x3a413b405780ae 0x13c12482df0ae6 0x8140fc81ff00c6)))))))) (q (q (q (q (q (q (q (w 0xaf4135888105c2 0xfec42080638f56 0x1a602b87f907e6 0x1eac2bb888100a9) (w 0x422037c0950a66 0xe7c2b480eb016e 0x1c641d483e5009e 0x1f9c19c81f903fe)) (q (w 0x2204031802700be 0x1a43fc883904d6 0x1bc15e8057012a 0x34c0ee40578f56) (w 0x180405883150446 0x9d454386ff0066 0x210402b820b012a 0x4c0da40638ff2))) (q (q (w 0xb5443e82a08027 0x18740da406984ea 0x205c046839b066a 0xfe403481ed07ea) (w 0xf9408380bb0532 0x20b43fc87e7006e 0x4a037c0570f9a 0x1bc3e3861d0d06)) (q (w 0xfd41fc806903da 0x41c05d882d0f9a 0x1f9c01b83e50532 0x17a2009c0570ff2) (w 0x28ec28f81ed034e 0x4c14c860302be 0x2ec13a882d0f9a 0xdc1f28057020e)))) (q (q (q (w 0x8c2009c7e70ff2 0x6143768351114e 0xb5420d82a5013a 0xf9430e86831536) (w 0xfe41fa803704ea 0x194c3e3801c80d3 0x41c05d827510aa 0x1a41b3401d87ca)) (q (w 0x1f34009801d0d06 0xdc02b820b105a 0xc3a009c7f90fce 0x4f40f783a70652) (w 0x22402382010136 0x11e036807f047a 0x208c4a08aa100f1 0xc4180842b085e))) (q (q (w 0x229c34c891d0772 0x1b9c37686010386 0x122435a80d50de2 0x18c41687cd0f8e) (w 0xdc1f282750752 0xb142bd88390fce 0xfe41fa831f00ae 0xc600984110ff2)) (q (w 0xfcc0188047102d 0xf9408380b700c6 0x1c643fc87e7006e 0xb142bd80130226) (w 0x113a018c31f00ae 0xce4045806b0cbe 0x41c05b8063008e 0x1fe43f3803707ca))))) (q (q (q (q (w 0x4c089871900da 0xc7c02b82c50af6 0x147432340138062 0x70c23a87bf08a6) (w 0x1bc437680d3015e 0x212449b8357082a 0x122432f868301aa 0x9d41d4820b0f8e)) (q (w 0xf9408380bb0172 0x4c40b4047806e 0x1f3441c8031008e 0x15c3fc87e7105a) (w 0x8fc47140139012 0xc643381730216 0x11e25883fd0ab5 0x2a3202bc20f1049))) (q (q (w 0x24ca031c27304ce 0x1fca034c2ab04a6 0x4414f406d86a6 0x158426c802880df) (w 0xaac0108485010e 0x443f5402186ba 0x12c1d480bc8053 0x18340034077806e)) (q (w 0x25c28986d90c02 0x183404f40078026 0x88c01186cd10a2 0x1b64300820b044a) (w 0xb92011c0130a26 0x8c151826b0aee 0x219c1fd8557108e 0x94400985130d9a)))) (q (q (q (w 0x1fac00e87ae8047 0x144c367820b0022 0xda40c7401d8026 0x1e6c3ce83a90686) (w 0x1400e851b038e 0x834366886710a2 0x4c28986cf10aa 0x12c19a86e4803b)) (q (w 0x443f587af0ffa 0x2ec23a40798026 0x87c173814f149e 0x1e6c024879d0752) (w 0x1e428d81c7008e 0x22640028533003a 0x144c36688670d9e 0x734169401d8026))) (q (q (w 0xec0bb806903d2 0xc6c09180250256 0x242c02e81510fb2 0x5414f82ab00c6) (w 0x1c400e808100da 0x1834300889910ce 0x1b6436786cd0c46 0x4422480970a26)) (q (w 0x24da00ec0130416 0x186401181e503e2 0x219c428809707f6 0x146c0d5802b0a66) (w 0x9600985130d9a 0x160407185dd0141 0x293c0a780b70176 0x1ff41d482e905ce)))))) (q (q (q (q (q (w 0x82c00880050fd6 0x1b64306801d04a2 0x25c28986cf1132 0xee03880130892) (w 0x14cc023c57700a9 0x7400982510022 0x38c05b803c80ab 0x17403a82b1019e)) (q (w 0x944162820b07f6 0x144c36c86010d9a 0x7404b80710076 0xee009805500da) (w 0x59c095815d02f1 0x19c05b80c1044e 0x1804128820b01c6 0x1c400085130db2))) (q (q (w 0x21201ec01d0026 0x5e40fc81ff005e 0x257c1518151004e 0x33c06d890510c6) (w 0x18341288297007a 0x1c400985130db2 0x7402a80810076 0x1e8c40e8006803b)) (q (w 0xd2003c01d104a 0x5c402180450b8e 0xac08181e502fe 0x157c30c8005000e) (w 0x1e1fd851b0026 0x20f2013c34d0d99 0x343f5882705fa 0x1e8a015c013003a)))) (q (q (q (w 0x1a017c005038e 0x8340a2802f00ee 0x215442888670d12 0x1b3c36686d711e6) (w 0x4c00e83fb0a26 0x25c015851b0a66 0xbc41e08316800f 0x1b343068a8f0fca)) (q (w 0x4c15585110db2 0x15c01b825d002a 0x4c00e80070102 0x6c01c40078056) (w 0x1440c98a4f14b6 0x1f7c4c5804d0a26 0x1c015801d004a 0x12a00dc0130a66))) (q (q (w 0x8c28983a9004e 0x6c1fd80130a66 0x1e04b802b000e 0x1b343f2846f0061) (w 0xdc3ed83fb0a26 0x4c015800700ae 0xf841714007803a 0x144c48386cd07d2)) (q (w 0x4c18e851b000a 0x1ff43f982ab04ea 0x1f64009801d001a 0x944023401b800e) (w 0x1c299801b0f3a 0x6e009801d001a 0x188c031869d0041 0x82c366886703a6))))) (q (q (q (q (w 0x1ff430686d50fe2 0x1b64300801d001a 0x8600380130a26 0x74c010846d0005) (w 0x1b3436a860d10ce 0x1fcc3ec85130db2 0x1ff4155820b0fe2 0x4c00e800d000e)) (q (w 0xae41cf871e8007 0xa8c067805f04fa 0x2e405d812301c6 0x1400f8297016e) (w 0x9443f687f30fb2 0x1b6430681d30d6e 0x5c03886d50416 0x20400a87f70956))) (q (q (w 0x343fe87f10036 0x144c3668867003a 0x2c00980070006 0x6c04087d9003a) (w 0x24001c013000e 0x2611c843e800f 0x2e0dd806502c5 0x13a006c003049d)) (q (w 0xa1c0ac80730126 0xc02c817d02f2 0x5e40ad80728027 0x6ec0058065019a) (w 0x4e00181a90026 0x1240fe80610071 0x1b3c44c851b0f36 0x1eaa00bc0030a26)))) (q (q (q (w 0x4c040401b8292 0xc1278141048a 0x14c4134013833a 0x20f4174808105fa) (w 0x44009806f0fd6 0xb1400385790006 0x39405940138022 0x2200ec003048a)) (q (w 0x5f412281af0122 0x62004c0030282 0x2403d820700d6 0x74005803f01b2) (w 0x1c40be817903aa 0xc0a082450352 0x1f9c01988411172 0xc162831f0af6))) (q (q (w 0x5a004c0070026 0x443d780150282 0xc0a4879b006e 0x2400d8009000e) (w 0xc12b40078006 0x4e001829c8013 0xd3a00ac00304f5 0xc06440178006)) (q (w 0x6e00181488033 0x8ca00ec0030145 0xc09f401f8006 0x8e00181388043) (w 0x2b2012c0030199 0xc00740278006 0x1e00380968007 0x1ff2007c0290fcd))))))) (q (q (q (q (w 0x2032014c7f90022 0x16c071402b8022 0x7c01180a8805f 0x2400c800d002a) (w 0x24140174015800e 0x340048017004a 0x241407140098032 0x7f41358071004a)) (q (w 0x6400480810a36 0x1fe43ec87ed001a 0x5e0ce80808013 0x1c40b80d10f41) (w 0x1ea412f8016803f 0x600080091072 0x155c2bc80150101 0x4e00480370026))) (q (q (w 0x563cd819d0fcd 0x4c00a8051003d 0x600d80010012 0x6000802d0011) (w 0x206a004c4710095 0x400388170022 0x5600080288027 0x4c236804b001d)) (q (w 0x2a009c001002a 0x38c11e80d70042 0x1c40068019059a 0x1ff2005c0130892) (w 0x400740138002 0x296c182801c801f 0xac00482e90686 0x1c000881b0752)))) (q (q (w 0x440028013001e 0x10403e856a800b 0x62c25f815b0582 0x1c42bd80030a1a) (w 0x208c162800d063e 0x400288410016 0xc00d87ae8007 0x9c3d540018002)) (w 0x80110006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h27 h28 h44 h58 h59 h64 h76 h78 h79 h91 h100 h108 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2719986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4134 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1220,Z2399,Z3570⟩,⟨(R u78 Z291 78),Z1527,(R u101 (R u85 Z2742 85) 101),Z3758⟩,⟨(R u79 Z761 79),Z1729,(R u121 Z2944 121),Z3898⟩,⟨(R u21 Z1046 21),(R u37 Z1972 37),Z3319,(R Z4039 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4150 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1305,Z2511,Z3618⟩,⟨(R Z400 u80 80),Z1548,Z2796,Z3789⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1801 100),(R u57 Z3117 57),(R Z3982 u20 20)⟩,⟨(R u21 Z1081 21),(R Z2033 u36 36),Z3372,Z4071⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4166 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2590 u116 116),Z3668⟩,⟨(R u78 (R u76 Z486 76) 78),(R u79 Z1599 79),Z2852,Z3835⟩,⟨Z924,(R u101 Z1891 101),(R (R Z3184 u58 58) u64 64),Z4003⟩,⟨Z1129,Z2188,Z3441,Z4091⟩⟩,⟨⟨Z179,(R u85 Z1475 85),(R Z2641 u116 116),Z3719⟩,⟨(R u108 (R u76 Z607 76) 108),(R Z1653 u80 80),(R u57 Z2927 57),Z3870⟩,⟨Z985,Z1931,(R (R Z3236 u59 59) u64 64),(R Z4020 u20 20)⟩,⟨(R u85 Z1168 85),Z2335,Z3505,(R Z4118 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4138 u112 112) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1235,(R u79 Z2428 79),Z3577⟩,⟨(R (R Z326 u5 5) u15 15),Z1533,Z2764,Z3762⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1735 u36 36),(R u121 Z2981 121),Z3904⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),Z3325,Z4043⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4154 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1313 u58 58),Z2548,Z3635⟩,⟨(R u1 Z408 1),(R u27 Z1558 27),Z2806,Z3816⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 (R u100 Z1855 100) 108),(R u121 Z3132 121),Z3988⟩,⟨(R u21 Z1085 21),(R u57 Z2067 57),Z3399,(R Z4075 u120 120)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u27 Z1367 27) u59 59),Z2594,Z3680⟩,⟨(R u78 (R u76 Z497 76) 78),Z1609,Z2862,Z3841⟩,⟨Z929,(R u101 Z1898 101),Z3199,Z4007⟩,⟨(R u21 Z1140 21),(R (R Z2195 u44 44) u59 59),Z3449,(R Z4095 u120 120)⟩⟩,⟨⟨(R u100 Z183 100),Z1496,(R Z2645 u116 116),Z3733⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1657 u80 80),(R u121 Z2931 121),Z3874⟩,⟨Z1020,(R u101 Z1938 101),Z3258,(R (R Z4025 u20 20) u112 112)⟩,⟨Z1182,Z2346,Z3521,(R Z4122 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2444,Z3602⟩,⟨(R u79 Z343 79),Z1539,Z2768,Z3773⟩,⟨(R (R u79 Z775 79) u80 80),Z1765,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z3909 u112 112)⟩,⟨(R u85 Z1066 85),(R u101 Z1999 101),Z3331,(R Z4047 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4158,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1336,Z2560,Z3644⟩,⟨(R u65 Z437 65),(R u27 Z1571 27),Z2814,Z3825⟩,⟨Z903,(R u37 Z1876 37),(R u121 Z3144 121),(R Z3995 u106 106)⟩,⟨(R u85 Z1105 85),(R u57 Z2080 57),Z3412,(R Z4081 u106 106)⟩⟩,⟨⟨Z139,(R u76 Z1437 76),Z2607,Z3707⟩,⟨(R u27 Z528 27),(R (R Z1629 u28 28) u64 64),(R Z2881 u64 64),Z3860⟩,⟨Z936,(R u37 Z1906 37),Z3208,(R Z4011 u124 124)⟩,⟨(R u21 Z1144 21),(R u37 Z2290 37),Z3475,Z4099⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1507,Z2658,Z3746⟩,⟨(R u78 Z703 78),(R u37 (R u1 Z1672 1) 37),(R u121 Z2935 121),Z3879⟩,⟨Z1032,Z1957,Z3262,(R Z4029 u20 20)⟩,⟨Z1196,(R (R Z2376 u106 106) u112 112),Z3528,(R Z4126 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1280 121),(R (R Z2460 u44 44) u64 64),Z3613⟩,⟨Z353,(R u78 Z1543 78),Z2773,Z3778⟩,⟨Z830,(R Z1787 u36 36),Z3105,(R Z3915 u124 124)⟩,⟨Z1076,Z2019,Z3339,Z4066⟩⟩,⟨⟨⟨Z88,(R (R Z4162 u120 120) u124 124),Z88,Z88⟩,Z1340,(R Z2566 u58 58),Z3661⟩,⟨Z469,(R u79 Z1587 79),Z2829,Z3830⟩,⟨Z920,(R u37 Z1885 37),Z3168,(R Z3999 u112 112)⟩,⟨(R u85 Z1110 85),(R (R Z2138 u44 44) u58 58),Z3420,(R Z4085 u112 112)⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1452 21),(R Z2616 u59 59),Z3713⟩,⟨(R u79 (R u76 Z543 76) 79),Z1636,(R u57 Z2923 57),Z3864⟩,⟨Z968,(R u37 Z1911 37),Z3227,Z4015⟩,⟨(R u85 Z1158 85),Z2325,Z3495,(R (R Z4114 u106 106) u107 107)⟩⟩,⟨⟨(R u78 Z284 78),Z1518,(R u37 (R u21 Z2716 21) 37),Z3753⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 (R u65 Z1698 65) 101),(R u121 Z2939 121),Z3883⟩,⟨(R Z1039 u116 116),(R u37 Z1961 37),(R (R (R Z3315 u112 112) u120 120) u124 124),(R Z4033 u20 20)⟩,⟨Z1213,Z2387,Z3564,(R (R Z4130 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4135 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1222,(R Z2404 u15 15),Z3572⟩,⟨(R u78 Z293 78),(R u78 Z1529 78),(R u101 (R u85 Z2745 85) 101),Z3759⟩,⟨(R u79 Z762 79),Z1730,(R u121 Z2945 121),Z3899⟩,⟨(R u21 Z1050 21),(R u37 Z1974 37),Z3321,(R Z4040 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4151 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1310 u28 28) u58 58),(R u121 Z2516 121),Z3619⟩,⟨(R Z401 u80 80),Z1553,Z2797,Z3791⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1817 u107 107),(R u57 Z3118 57),Z3983⟩,⟨(R u21 Z1082 21),(R Z2034 u36 36),Z3375,Z4072⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4167,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2591 u116 116),Z3670⟩,⟨(R u76 Z488 76),(R Z1601 u91 91),(R Z2855 u120 120),Z3837⟩,⟨Z925,(R u101 Z1892 101),Z3196,Z4004⟩,⟨(R u21 Z1130 21),(R (R Z2191 u44 44) u59 59),Z3445,Z4092⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1481 85),(R Z2642 u116 116),Z3721⟩,⟨(R (R u76 Z612 76) u80 80),Z1654,(R u57 Z2928 57),Z3871⟩,⟨(R Z988 u91 91),(R u101 Z1933 101),(R Z3237 u59 59),(R Z4021 u20 20)⟩,⟨(R u85 Z1169 85),Z2340,Z3506,(R Z4119 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4139 u112 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2429 u107 107) u112 112),Z3578⟩,⟨(R u79 Z331 79),(R u78 Z1536 78),Z2765,Z3763⟩,⟨(R (R u79 Z772 79) u80 80),(R u100 Z1750 100),(R (R Z2998 u106 106) u124 124),Z3905⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),Z3326,Z4044⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4155 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1314 u28 28) u58 58),Z2551,Z3637⟩,⟨(R u1 Z414 1),(R u27 Z1560 27),Z2811,Z3817⟩,⟨Z883,(R (R u100 Z1867 100) u116 116),(R u121 Z3137 121),Z3989⟩,⟨Z1102,(R u57 Z2070 57),Z3403,(R Z4076 u124 124)⟩⟩,⟨⟨(R u65 Z128 65),Z1431,Z2600,Z3684⟩,⟨(R u76 Z499 76),Z1614,Z2863,Z3854⟩,⟨Z930,(R u101 Z1901 101),Z3205,Z4008⟩,⟨(R u21 Z1141 21),Z2276,Z3469,(R Z4096 u120 120)⟩⟩,⟨⟨(R u76 Z184 76),Z1500,Z2648,Z3735⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1658 u80 80),(R u121 Z2932 121),Z3875⟩,⟨Z1021,(R u101 Z1939 101),Z3259,(R Z4026 u20 20)⟩,⟨Z1190,(R Z2353 u14 14),Z3522,(R Z4123 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2450,Z3604⟩,⟨(R u79 Z344 79),(R u78 Z1540 78),Z2769,Z3774⟩,⟨Z797,Z1782,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3910⟩,⟨(R u85 Z1068 85),(R u101 Z2000 101),Z3333,Z4048⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4159,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1337,(R Z2562 u58 58),Z3645⟩,⟨(R u65 Z443 65),(R Z1577 u15 15),Z2815,Z3826⟩,⟨(R Z904 u20 20),(R u37 Z1879 37),Z3158,(R Z3996 u106 106)⟩,⟨(R u85 Z1106 85),(R u121 Z2109 121),Z3415,(R Z4082 u106 106)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z1442 u91 91) u124 124),Z2610,Z3708⟩,⟨(R u27 Z532 27),(R (R Z1631 u28 28) u64 64),(R Z2883 u64 64),Z3861⟩,⟨(R u27 Z954 27),(R u37 Z1907 37),Z3209,(R Z4012 u124 124)⟩,⟨Z1154,Z2299,Z3488,Z4100⟩⟩,⟨⟨Z247,Z1511,(R (R Z2671 u20 20) u36 36),Z3749⟩,⟨(R u78 Z704 78),(R u37 (R u1 Z1677 1) 37),(R u121 Z2936 121),Z3880⟩,⟨Z1036,Z1958,Z3263,(R (R Z4030 u20 20) u120 120)⟩,⟨Z1197,Z2382,Z3531,(R Z4127 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4147,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1282 u91 91),(R (R Z2461 u44 44) u64 64),Z3614⟩,⟨Z376,Z1544,Z2776,Z3780⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1788 u36 36),(R u57 Z3106 57),Z3916⟩,⟨(R u21 Z1077 21),Z2025,Z3341,(R Z4068 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4163 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u27 Z1353 27),(R Z2567 u58 58),Z3663⟩,⟨Z479,Z1588,Z2832,Z3831⟩,⟨Z921,(R u37 (R Z1888 u5 5) 37),(R (R Z3179 u58 58) u64 64),(R Z4000 u112 112)⟩,⟨(R u85 Z1111 85),(R (R Z2140 u44 44) u58 58),Z3424,(R Z4086 u112 112)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u21 Z1456 21),(R Z2618 u59 59),Z3715⟩,⟨(R u108 (R u76 Z595 76) 108),Z1637,(R u57 Z2924 57),Z3865⟩,⟨Z969,(R u37 Z1912 37),(R (R Z3232 u59 59) u64 64),Z4016⟩,⟨(R u85 Z1159 85),Z2329,Z3496,(R (R Z4115 u106 106) u112 112)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1521 u14 14),(R u37 (R u21 Z2719 21) 37),Z3755⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 (R u65 Z1703 65) 101),(R u121 Z2941 121),Z3884⟩,⟨(R Z1040 u116 116),(R u37 Z1969 37),(R (R (R Z3316 u112 112) u120 120) u124 124),Z4035⟩,⟨Z1214,Z2388,Z3566,(R Z4131 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4136 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1225,(R Z2406 u15 15),Z3574⟩,⟨(R Z296 u69 69),Z1530,(R u101 (R u85 Z2746 85) 101),Z3760⟩,⟨(R u79 Z764 79),Z1732,(R u121 Z2977 121),(R Z3900 u20 20)⟩,⟨(R u21 Z1052 21),Z1983,Z3322,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1311 u28 28) u58 58),Z2541,Z3620⟩,⟨(R Z404 u80 80),(R u27 Z1554 27),(R Z2802 u120 120),Z3800⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 (R u100 Z1846 100) 108),(R u57 Z3124 57),Z3984⟩,⟨(R u21 Z1083 21),(R u100 Z2044 100),Z3384,Z4073⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2592,Z3672⟩,⟨(R u78 Z491 78),Z1606,(R Z2856 u120 120),Z3839⟩,⟨Z926,(R u101 Z1894 101),Z3197,Z4005⟩,⟨(R u21 Z1131 21),(R (R Z2193 u44 44) u59 59),Z3446,Z4093⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1487 85),(R Z2643 u116 116),Z3722⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1655 u80 80),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3872⟩,⟨Z1016,(R u101 Z1934 101),Z3245,(R (R Z4023 u20 20) u106 106)⟩,⟨(R u85 Z1171 85),Z2341,Z3517,(R (R Z4120 u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4140 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1242 57),Z2437,Z3579⟩,⟨(R u79 Z334 79),Z1537,Z2766,Z3764⟩,⟨(R (R u79 Z773 79) u80 80),(R u100 Z1754 100),(R u121 Z3036 121),(R Z3907 u106 106)⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),Z3327,Z4045⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4156 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1322,Z2553,Z3639⟩,⟨(R u1 Z415 1),Z1562,Z2812,Z3820⟩,⟨Z900,(R u37 Z1873 37),(R u121 Z3138 121),Z3990⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),Z3408,Z4077⟩⟩,⟨⟨(R u65 Z129 65),(R u76 Z1432 76),Z2604,Z3689⟩,⟨(R u78 Z502 78),Z1620,Z2871,Z3858⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),Z3206,(R Z4009 u120 120)⟩,⟨(R u21 Z1142 21),(R u37 Z2278 37),Z3470,(R Z4097 u124 124)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1501,Z2649,Z3737⟩,⟨(R u79 (R u78 Z648 78) 79),Z1659,(R u121 Z2933 121),Z3876⟩,⟨Z1026,(R u101 Z1940 101),Z3260,(R Z4027 u20 20)⟩,⟨Z1191,(R u78 Z2365 78),Z3524,(R (R Z4124 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4144 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1268 121),(R (R Z2456 u44 44) u64 64),Z3608⟩,⟨(R u79 Z346 79),Z1541,Z2770,Z3775⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z1783,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3913⟩,⟨(R u85 Z1073 85),Z2009,Z3335,Z4049⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4160,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1338,(R Z2563 u58 58),Z3649⟩,⟨(R u65 Z449 65),(R u79 Z1582 79),Z2823,Z3827⟩,⟨(R Z906 u20 20),(R u37 Z1880 37),Z3166,(R Z3997 u107 107)⟩,⟨(R u85 Z1107 85),(R (R Z2112 u106 106) u107 107),Z3417,(R Z4083 u107 107)⟩⟩,⟨⟨(R u76 Z172 76),Z1447,Z2613,Z3710⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z1632 u28 28) u64 64),(R Z2884 u64 64),Z3862⟩,⟨(R u27 Z956 27),(R u37 Z1908 37),Z3210,Z4013⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),Z3491,Z4101⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z1513,Z2700,Z3750⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1678 1) 37),(R u121 Z2937 121),Z3881⟩,⟨(R Z1037 u116 116),(R u37 Z1959 37),Z3294,(R (R Z4031 u20 20) u124 124)⟩,⟨Z1198,Z2383,Z3540,(R Z4128 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4148,Z35,Z35⟩,Z1288,Z2488,Z3615⟩,⟨Z377,(R u78 Z1545 78),Z2777,Z3784⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1797 100),(R u57 Z3111 57),Z3917⟩,⟨(R u21 Z1078 21),Z2026,Z3351,(R Z4069 u107 107)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4164 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u27 Z1355 27),(R Z2588 u116 116),Z3665⟩,⟨(R (R Z480 u12 12) u14 14),(R u79 Z1589 79),Z2849,Z3832⟩,⟨Z922,(R u101 Z1889 101),(R (R Z3180 u58 58) u64 64),Z4001⟩,⟨(R u85 Z1112 85),(R (R Z2141 u44 44) u58 58),Z3427,Z4088⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1461 21),(R Z2619 u59 59),Z3716⟩,⟨(R u76 Z599 76),Z1641,(R u57 Z2925 57),Z3866⟩,⟨Z972,(R u37 Z1913 37),(R (R Z3233 u59 59) u64 64),(R Z4017 u20 20)⟩,⟨(R u85 Z1166 85),Z2330,Z3500,(R Z4116 u106 106)⟩⟩,⟨⟨(R u78 Z288 78),(R Z1524 u14 14),(R u37 (R u21 Z2720 21) 37),Z3756⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 (R u65 Z1704 65) 101),(R u121 Z2942 121),Z3885⟩,⟨(R Z1041 u116 116),(R u37 Z1970 37),Z3317,Z4036⟩,⟨Z1216,Z2390,Z3568,(R Z4132 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4137 u112 112) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1232 u120 120),(R u79 Z2424 79),Z3575⟩,⟨Z300,(R u78 Z1532 78),Z2753,Z3761⟩,⟨(R u79 Z765 79),(R Z1734 u36 36),(R u121 Z2979 121),Z3901⟩,⟨(R u21 Z1053 21),(R u101 Z1987 101),Z3323,Z4042⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4153,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1312 u28 28) u58 58),Z2547,Z3632⟩,⟨(R Z405 u80 80),Z1557,(R Z2803 u120 120),Z3810⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 (R u100 Z1849 100) 108),Z3129,Z3987⟩,⟨(R u21 Z1084 21),(R u100 Z2050 100),Z3393,Z4074⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2593 u116 116),Z3675⟩,⟨(R u78 (R u76 Z496 76) 78),Z1608,Z2860,Z3840⟩,⟨Z927,(R u101 Z1896 101),Z3198,Z4006⟩,⟨(R u21 Z1133 21),(R (R Z2194 u44 44) u59 59),Z3447,Z4094⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u85 Z1490 85),(R Z2644 u116 116),Z3724⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1656 u80 80),(R u121 Z2930 121),Z3873⟩,⟨Z1017,(R u101 Z1936 101),Z3247,(R (R Z4024 u20 20) u107 107)⟩,⟨Z1180,Z2343,Z3519,(R (R Z4121 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4141,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1245 57),Z2439,Z3598⟩,⟨(R u79 Z335 79),(R u78 Z1538 78),Z2767,Z3765⟩,⟨(R (R u79 Z774 79) u80 80),(R Z1763 u106 106),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R Z3908 u107 107)⟩,⟨(R u85 Z1064 85),(R u101 Z1998 101),Z3328,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4157 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1335,Z2557,Z3641⟩,⟨Z429,(R u27 Z1566 27),Z2813,Z3823⟩,⟨Z901,(R u37 Z1875 37),(R u121 Z3143 121),Z3991⟩,⟨(R u85 Z1104 85),(R u57 Z2076 57),Z3410,Z4078⟩⟩,⟨⟨(R u65 Z130 65),(R u76 Z1434 76),Z2606,Z3696⟩,⟨Z512,(R (R Z1628 u28 28) u64 64),(R Z2880 u64 64),Z3859⟩,⟨Z934,Z1905,Z3207,(R Z4010 u120 120)⟩,⟨(R u21 Z1143 21),(R u37 Z2284 37),Z3471,(R Z4098 u124 124)⟩⟩,⟨⟨(R u100 Z186 100),Z1504,Z2652,Z3745⟩,⟨(R u78 Z702 78),(R u37 (R u1 Z1666 1) 37),(R u121 Z2934 121),Z3878⟩,⟨Z1027,(R u101 Z1941 101),Z3261,(R Z4028 u20 20)⟩,⟨Z1192,(R u78 Z2375 78),Z3525,(R Z4125 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4145 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1271 121),(R (R Z2458 u44 44) u64 64),Z3610⟩,⟨(R Z349 u69 69),(R u78 Z1542 78),Z2771,Z3776⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1785,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R Z3914 u120 120)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2011,Z3337,Z4065⟩⟩,⟨⟨⟨Z87,Z4161,Z87,Z87⟩,Z1339,(R Z2565 u58 58),Z3651⟩,⟨Z459,Z1583,Z2824,Z3829⟩,⟨(R Z907 u20 20),(R u37 Z1882 37),Z3167,(R Z3998 u107 107)⟩,⟨(R u85 Z1109 85),Z2135,Z3418,(R Z4084 u107 107)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1449 21),(R Z2615 u59 59),Z3712⟩,⟨(R u79 (R u76 Z539 76) 79),Z1634,(R Z2885 u64 64),Z3863⟩,⟨(R Z959 u20 20),(R u37 Z1910 37),Z3211,Z4014⟩,⟨(R u85 Z1157 85),(R u101 Z2311 101),Z3493,Z4102⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1515,(R u37 (R u21 Z2710 21) 37),Z3752⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 (R u65 Z1692 65) 101),(R u121 Z2938 121),Z3882⟩,⟨(R Z1038 u116 116),(R u37 Z1960 37),(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z4032 u20 20)⟩,⟨Z1202,Z2385,Z3563,(R (R Z4129 u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4149,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1294,(R u57 Z2490 57),Z3616⟩,⟨Z395,(R u78 Z1546 78),Z2778,Z3787⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1798 100),(R u57 Z3112 57),(R Z3981 u20 20)⟩,⟨(R u21 Z1080 21),Z2031,Z3352,(R Z4070 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4165 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z1358 27),(R Z2589 u116 116),Z3666⟩,⟨(R (R Z481 u12 12) u14 14),(R u79 Z1595 79),Z2850,Z3833⟩,⟨Z923,(R u101 Z1890 101),(R (R Z3181 u58 58) u64 64),Z4002⟩,⟨Z1128,(R (R Z2143 u44 44) u58 58),Z3428,Z4090⟩⟩,⟨⟨(R u76 Z178 76),(R u21 Z1462 21),Z2640,Z3718⟩,⟨(R u108 (R u76 Z601 76) 108),Z1647,(R u57 Z2926 57),Z3868⟩,⟨(R Z983 u91 91),(R u37 Z1914 37),(R (R Z3234 u59 59) u64 64),(R Z4019 u20 20)⟩,⟨(R u85 Z1167 85),Z2332,Z3501,(R Z4117 u106 106)⟩⟩,⟨⟨(R u78 Z290 78),(R Z1525 u14 14),(R u101 (R u85 Z2736 85) 101),Z3757⟩,⟨(R (R u78 Z723 78) u80 80),Z1712,(R u121 Z2943 121),Z3886⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),Z3318,Z4037⟩,⟨Z1219,Z2394,Z3569,(R Z4133 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
