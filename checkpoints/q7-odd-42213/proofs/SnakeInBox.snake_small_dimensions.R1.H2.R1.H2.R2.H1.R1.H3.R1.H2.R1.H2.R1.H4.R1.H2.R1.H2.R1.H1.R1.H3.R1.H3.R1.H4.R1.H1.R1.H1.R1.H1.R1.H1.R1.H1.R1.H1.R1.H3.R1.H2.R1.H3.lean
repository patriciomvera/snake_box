import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457353) (lf 57349) (lf 57349)) (node (lf 8560081976655523119240) (lf 16644964464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 811075) (lf 139104127590573)) (node (node (lf 756683911430455428) (lf 3375485) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416572945) (lf 14027432077) (lf 2023603)) (node (node (lf 3691192339) (lf 12885426206) (lf 3691192339) (lf 3691192339)) (lf 1107986675685277862) (lf 1843415) (lf 141304358887615)) (node (node (lf 1008911880453062808) (lf 12214689846) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 139100906021045) (lf 130307497435301) (lf 3473689))) (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 5839118407) (lf 110621361578709332567638062)) (node (node (lf 113809185431687) (lf 100065222246416) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766673) (lf 16040730831) (lf 16577781943)) (node (node (lf 10256777044239291924486) (lf 12215148598) (lf 10256777044239291924486) (lf 10256777044239291924486)) (lf 101716973658265) (lf 16846119067) (lf 141304358969569)) (node (node (lf 55528894275589) (lf 139650862661696) (lf 55528894275589) (lf 55528894275589)) (lf 35738356244535) (lf 127008828350631) (lf 3408169))) (node (node (node (lf 2617319431) (lf 3375461) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 5436383241) (lf 62129856946225)) (node (node (lf 221203) (lf 117657945423896) (lf 221203) (lf 221203)) (lf 12550856883) (lf 6510223377) (lf 16980598971)) (node (node (lf 119859250954395) (lf 100066832859176) (lf 119859250954395) (lf 119859250954395)) (lf 12819341499) (lf 14832738461) (lf 9482761497348356702400)) (node (node (lf 30239724216359) (lf 126458199326806) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 136904835899561) (lf 3391797))) (node (node (node (lf 2751537159) (lf 3211631) (lf 2751537159) (lf 2751537159)) (lf 12819226791) (lf 1695939) (lf 9445818464107210014928)) (node (node (lf 86321931657363) (lf 10469531676) (lf 86321931657363) (lf 86321931657363)) (lf 103915996881045) (lf 14698602707) (lf 139104127525053)) (node (node (lf 121508719763613) (lf 12080144436) (lf 121508719763613) (lf 121508719763613)) (lf 35738221977629) (lf 1859683) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 131956697071716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 175926223011888) (lf 62129722662989) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 385069) (lf 17047683198) (lf 385069) (lf 385069)) (lf 1859779) (lf 9298240007368015970476)) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (lf 91880723694654925561987088) (lf 15906480269) (lf 1859795)) (node (node (lf 5838725145) (lf 15033171998) (lf 5838725145) (lf 5838725145)) (lf 101717107974313) (lf 16711868569) (lf 140203773386943)) (node (node (lf 1351843) (lf 138550679928886) (lf 1351843) (lf 1351843)) (lf 139101174472885) (lf 1062975421309026468) (lf 3326235))) (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 6912794631) (lf 132507192058031)) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 13893165199) (lf 141303956185273)) (node (node (lf 12416458905) (lf 14362001443) (lf 12416458905) (lf 12416458905)) (lf 136902151184553) (lf 68725987057741) (lf 141304224751857)) (node (node (lf 95119098552453) (lf 15301640259) (lf 95119098552453) (lf 95119098552453)) (lf 35738356211743) (lf 8781695141208057757862) (lf 3522857))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (lf 7449485359) (lf 180325276221448) (lf 13577312605488510795824)) (node (node (lf 14161191059) (lf 10201423896) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 123709085556881) (lf 9372081034554964132026)) (node (node (lf 51129237069845) (lf 117659019165736) (lf 51129237069845) (lf 51129237069845)) (lf 12819325107) (lf 140202699612375) (lf 3219847)) (node (node (lf 56627600613383) (lf 16644751446) (lf 56627600613383) (lf 56627600613383)) (lf 140200686117039) (lf 1117020816129425576) (lf 3522869))) (node (node (node (lf 22541666230281) (lf 3375473) (lf 22541666230281) (lf 22541666230281)) (lf 16040583343) (lf 1925339) (lf 9445818464106941382832)) (node (node (lf 12147925139) (lf 125354795368476) (lf 12147925139) (lf 12147925139)) (lf 846776247694688404) (lf 1728709) (lf 1139548160517701820)) (node (node (lf 8117414157133615939724) (lf 126455917625396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311901) (lf 1876069) (lf 3211535)) (node (node (lf 1333091880732508196) (lf 15435915366) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 141300197744801) (lf 62129722466349) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 6778560517) (lf 62129856897103)) (node (node (lf 112710479126669) (lf 3408255) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 7449747535) (lf 17114800375)) (node (node (lf 3691241491) (lf 1925150) (lf 3691241491) (lf 3691241491)) (lf 106115288719513) (lf 16711950489) (lf 9445881521099197104318)) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (lf 103915996946589) (lf 1612349146651181126) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (lf 15906250925) (lf 127008023109831) (lf 140203773452495)) (node (node (lf 6493974569610265067656) (lf 10200834072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 1712209) (lf 2056315)) (node (node (lf 50029859676187) (lf 15436374118) (lf 50029859676187) (lf 50029859676187)) (lf 9150449853405433495704) (lf 12839492372788972978204) (lf 141304224686273)) (node (node (lf 125905424130181) (lf 16107044931) (lf 125905424130181) (lf 125905424130181)) (lf 69823350956063) (lf 132506789404901) (lf 3260715))) (node (node (node (lf 13355786375) (lf 3424615) (lf 13355786375) (lf 13355786375)) (lf 4228243471) (lf 647235) (lf 141303419363565)) (node (node (lf 29138736029715) (lf 138548666662936) (lf 29138736029715) (lf 29138736029715)) (lf 1387137825643986964) (lf 1080987069898670224) (lf 1711436586065690684)) (node (node (lf 10478164998020038606868) (lf 11275165736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1548349) (lf 1843297) (lf 3293443)) (node (node (lf 100617059377319) (lf 126458870415456) (lf 100617059377319) (lf 100617059377319)) (lf 1144019871287689390) (lf 876643) (lf 3506487))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737416622121) (lf 6241787981) (lf 1007667)) (node (node (lf 10268876933) (lf 16644276252) (lf 10268876933) (lf 10268876933)) (lf 4228309031) (lf 1810581) (lf 210015244730478)) (node (node (lf 4228112399) (lf 139650057355316) (lf 4228112399) (lf 4228112399)) (lf 68723570745373) (lf 1603340847750594596) (lf 3277077)) (node (node (lf 1333091880732491784) (lf 139653412798566) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 9445602264933595545776) (lf 110016824881924623630434348) (lf 3178821)))) (node (node (node (node (lf 873787397950718084) (lf 3408215) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 125907840311429) (lf 69826438291535)) (node (node (lf 25840603766799) (lf 3539327) (lf 25840603766799) (lf 25840603766799)) (lf 132503030849681) (lf 7449731087) (lf 17114783975)) (node (node (lf 5838725127) (lf 17046683678) (lf 5838725127) (lf 5838725127)) (lf 136901614297241) (lf 12765696388745191374874) (lf 141304359002353)) (node (node (lf 29139809902597) (lf 15772155968) (lf 29139809902597) (lf 29139809902597)) (lf 7084401006900703232156) (lf 131407277777095) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 1035941177349128326) (lf 9372026984762365821102)) (node (node (lf 7674638256168252850312) (lf 100065759117336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959873587) (lf 6510223437) (lf 8523833435)) (node (node (lf 10404369013426366930962) (lf 2031779) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094124059) (lf 15101305037) (lf 141303956119745)) (node (node (lf 8412490009117514285188) (lf 16912449603) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672799) (lf 132506789404841) (lf 3178801))) (node (node (node (lf 891803995215036551) (lf 3178861) (lf 891803995215036551) (lf 891803995215036551)) (lf 11879702695) (lf 1695949) (lf 141303419363505)) (node (node (lf 29138736029701) (lf 92369446043676) (lf 29138736029701) (lf 29138736029701)) (lf 101716973740181) (lf 5839151123) (lf 141304224768237)) (node (node (lf 103914386186381) (lf 138549740404776) (lf 103914386186381) (lf 103914386186381)) (lf 33539064504349) (lf 193520556802128) (lf 3416479)) (node (node (lf 100617059360903) (lf 138553498501216) (lf 100617059360903) (lf 100617059360903)) (lf 1441187619047702576) (lf 1925347) (lf 3277117))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (lf 35737416605737) (lf 7315628109) (lf 1666398938913718322)) (node (node (lf 12147990677) (lf 1335326) (lf 12147990677) (lf 12147990677)) (lf 105015642841255) (lf 188022327492678) (lf 1720444884832075838)) (node (node (lf 106113677893777) (lf 117659958689846) (lf 106113677893777) (lf 106113677893777)) (lf 106115557187765) (lf 130307497681093) (lf 3293463)) (node (node (lf 128105521160359) (lf 2031851) (lf 128105521160359) (lf 128105521160359)) (lf 9445602263833815416992) (lf 139104396091597) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 155653) (lf 155653)) (node (lf 8560118005452542083208) (lf 138554572243056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1614019) (lf 130307497500845)) (node (node (lf 756688309476966532) (lf 3391869) (lf 756688309476966532) (lf 756688309476966532)) (lf 62126769446953) (lf 15906480325) (lf 2056419)) (node (node (lf 5838675987) (lf 548894) (lf 5838675987) (lf 5838675987)) (lf 1107989974287311014) (lf 2040023) (lf 141304358756543)) (node (node (lf 1008911880453030032) (lf 15772074038) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 139100906021021) (lf 1062977070778040516) (lf 3490073))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (lf 4094042157) (lf 6912860231) (lf 110621361574202983892762670)) (node (node (lf 113811198713999) (lf 117657408552976) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607917) (lf 14027448463) (lf 16577650871)) (node (node (lf 1253401) (lf 12886237248) (lf 1253401) (lf 1253401)) (lf 136901614280873) (lf 1810525) (lf 141304358969537)) (node (node (lf 88253503491431971867082756) (lf 14362001475) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356244511) (lf 131407143297191) (lf 3424553))) (node (node (node (lf 4764803079) (lf 3391845) (lf 4764803079) (lf 4764803079)) (lf 3288719399) (lf 180325276237892) (lf 62129722499121)) (node (node (lf 679955) (lf 123155503644696) (lf 679955) (lf 679955)) (lf 12282388627) (lf 7583965201) (lf 17114816731)) (node (node (lf 119859250946194) (lf 105564391079976) (lf 119859250946194) (lf 119859250946194)) (lf 12685107379) (lf 16980353181) (lf 3162371)) (node (node (lf 56628003282983) (lf 14362173526) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117051) (lf 136905372803241) (lf 3424565))) (node (node (node (lf 22541666164741) (lf 3244399) (lf 22541666164741) (lf 22541666164741)) (lf 11745419407) (lf 1794255) (lf 9445818464107210014896)) (node (node (lf 99516071190675) (lf 13087506460) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163571364) (lf 14430134419) (lf 1153060609606910172)) (node (node (lf 103914386137229) (lf 117659824472116) (lf 103914386137229) (lf 103914386137229)) (lf 68723839311925) (lf 6913040483) (lf 3383707)) (node (node (lf 1384489) (lf 16644866148) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 62129722662957) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 10994736881380318609442) (lf 139654889193596) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1613893) (lf 9298226494919463764140)) (node (node (lf 86321394720901) (lf 3539325) (lf 86321394720901) (lf 86321394720901)) (lf 91882494582086001678942224) (lf 8707854109071898083468) (lf 1859763)) (node (node (lf 3691192327) (lf 15301640222) (lf 3691192327) (lf 3691192327)) (lf 101717107974297) (lf 2040033) (lf 9445881521099734106334)) (node (node (lf 1368227) (lf 139650191573046) (lf 1368227) (lf 1368227)) (lf 106115557073053) (lf 1062977070777794724) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3277149) (lf 9463472261) (lf 9463472261)) (lf 11879686309) (lf 56630687948871) (lf 140203907735759)) (node (node (lf 10035389073414974177288) (lf 16644177936) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 132503030800529) (lf 16040845519) (lf 17249018041)) (node (node (lf 828750302635262088) (lf 14362632278) (lf 828750302635262088) (lf 828750302635262088)) (lf 136902151184537) (lf 53332555702301) (lf 141304224751841)) (node (node (lf 125905692598437) (lf 15302418532) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956087) (lf 9076843046387410583718) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3539301) (lf 4765048839) (lf 4765048839)) (lf 4228243495) (lf 647245) (lf 1657386792661942320)) (node (node (lf 945853788618653843) (lf 15771828248) (lf 945853788618653843) (lf 945853788618653843)) (lf 33538661720085) (lf 132505178579089) (lf 2072701)) (node (node (lf 51131384569877) (lf 123156577386536) (lf 51131384569877) (lf 51131384569877)) (lf 16845889723) (lf 140202699579599) (lf 3227907)) (node (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866551) (lf 1117024664621449384) (lf 3359031))) (node (node (node (lf 1677860873) (lf 3408241) (lf 1677860873) (lf 1677860873)) (lf 16040452239) (lf 1053962173398220994) (lf 9445818463007429755056)) (node (node (lf 86321931657349) (lf 126454307012636) (lf 86321931657349) (lf 86321931657349)) (lf 846777897163456660) (lf 1728661) (lf 1153060608667254972)) (node (node (lf 8117414155484147122316) (lf 12080472116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33538661785629) (lf 55531981545509) (lf 3293455)) (node (node (lf 10920688686960707141640) (lf 131956831289446) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 141300197728441) (lf 68726792429645) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 11953940561512599404548) (lf 62129856897071)) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (lf 132503030849705) (lf 5436465167) (lf 16712130791)) (node (node (lf 5838725139) (lf 16107044894) (lf 5838725139) (lf 5838725139)) (lf 136902151184567) (lf 136354475983000) (lf 9445881518900173848766)) (node (node (lf 29140078370853) (lf 125357211287616) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 1612349146651181094) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 127007486173319) (lf 140203773452463)) (node (node (lf 7674566190327676371080) (lf 10939990040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691421747) (lf 6510223439) (lf 8523849851)) (node (node (lf 50029725442067) (lf 1925283) (lf 50029725442067) (lf 50029725442067)) (lf 9150449853405299277976) (lf 16980353243) (lf 141304224555201)) (node (node (lf 125906229502117) (lf 16107724912) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705591) (lf 136904835916005) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3457383) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 745551) (lf 132507192107185)) (node (node (lf 29139004465171) (lf 139648178307096) (lf 29139004465171) (lf 29139004465171)) (lf 11363464594523139899412) (lf 1080987069898653840) (lf 1711436586065559612)) (node (node (lf 10478164998020038557708) (lf 15771959336) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 35738222026805) (lf 193520556802128) (lf 3318163)) (node (node (lf 127005338443943) (lf 15033262176) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 1007723) (lf 3522871))) (node (node (node (lf 84122371432583) (lf 3506545) (lf 84122371432583) (lf 84122371432583)) (lf 26941189333009) (lf 7315529805) (lf 811091)) (node (node (lf 12147957909) (lf 138548935098396) (lf 12147957909) (lf 12147957909)) (lf 1396149973036711974) (lf 1613973) (lf 1720444884832075838)) (node (node (lf 1288063580369010702) (lf 105565330604086) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 95507501207548606221221916) (lf 1603336999258325028) (lf 3293461)) (node (node (lf 101716168335525) (lf 16107044971) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545760) (lf 139104396091621) (lf 3227973)))) (node (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 15369543813) (lf 69826438291503)) (node (node (lf 43433863536647) (lf 83572547584016) (lf 43433863536647) (lf 43433863536647)) (lf 106114751766697) (lf 12322920481182758518798) (lf 17114783959)) (node (node (lf 5838921759) (lf 11274616867) (lf 5838921759) (lf 5838921759)) (lf 106115288703145) (lf 14967087323) (lf 141304359002337)) (node (node (lf 55528894308389) (lf 131954281152576) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 131407277777063) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906349229) (lf 5436399685) (lf 9372022478413690945710)) (node (node (lf 7674638256168252833928) (lf 105563317338136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12282405043) (lf 7583965261) (lf 8523833403)) (node (node (lf 10404369013426501148690) (lf 16912769148) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254890043) (lf 16980386013) (lf 9482770506747171700960)) (node (node (lf 8412526037914533249156) (lf 17046683715) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216607263) (lf 136904835915945) (lf 3211569))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 1679555) (lf 141303419347177)) (node (node (lf 29139004465157) (lf 98966515908636) (lf 29139004465157) (lf 29139004465157)) (lf 103915996995749) (lf 1761491) (lf 139105067180253)) (node (node (lf 103914654638229) (lf 139649252048936) (lf 103914654638229) (lf 103914654638229)) (lf 68723570860085) (lf 23623114832) (lf 3449251)) (node (node (lf 127005875364007) (lf 139653010145376) (lf 127005875364007) (lf 127005875364007)) (lf 175926223028284) (lf 2056427) (lf 3211583))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (lf 26941055115281) (lf 14027432133) (lf 2056439)) (node (node (lf 12147925125) (lf 11274616862) (lf 12147925125) (lf 12147925125)) (lf 855785096552530086) (lf 14430134471) (lf 141304358985951)) (node (node (lf 123708011454621) (lf 123157516910646) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 125909316706469) (lf 3375385)) (node (node (lf 101716168319113) (lf 16912449643) (lf 101716168319113) (lf 101716168319113)) (lf 565315) (lf 139104396091565) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539273) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034123400) (lf 139654083887216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630403) (lf 139104127393965)) (node (node (lf 756688309946753158) (lf 3416479) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695639569) (lf 13758931085) (lf 2056403)) (node (node (lf 2080579591) (lf 1597470) (lf 2080579591) (lf 2080579591)) (lf 1107989974220161190) (lf 1761433) (lf 140204578824415)) (node (node (lf 303139) (lf 131953610063926) (lf 303139) (lf 303139)) (lf 106115557138605) (lf 1062977070778040484) (lf 3522841))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 6912925767) (lf 140203907735783)) (node (node (lf 113261375783055) (lf 123154966773776) (lf 113261375783055) (lf 113261375783055)) (lf 132503030833297) (lf 14966972615) (lf 17249018103)) (node (node (lf 1677893641) (lf 1335363) (lf 1677893641) (lf 1677893641)) (lf 136901614280857) (lf 68725987057755) (lf 141304358904001)) (node (node (lf 88255274378863047984037892) (lf 14362894422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956091) (lf 9076870068535266394310) (lf 3457321))) (node (node (node (lf 122887) (lf 3424613) (lf 122887) (lf 122887)) (lf 4228259887) (lf 180324605132808) (lf 1657386792662171728)) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (lf 12550824083) (lf 62128917192721) (lf 17114816699)) (node (node (lf 1286173) (lf 11274838056) (lf 1286173) (lf 1286173)) (lf 12685107355) (lf 139103053652125) (lf 3187075)) (node (node (lf 30239321546759) (lf 15772336214) (lf 30239321546759) (lf 30239321546759)) (lf 106115691372719) (lf 1117024664621465828) (lf 3473717))) (node (node (node (lf 1677795333) (lf 3285391) (lf 1677795333) (lf 1677795333)) (lf 16040452263) (lf 1925327) (lf 8892402629997261095088)) (node (node (lf 99516339626131) (lf 117658213859356) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571348) (lf 14698569875) (lf 1153060609606910140)) (node (node (lf 8117288054694580748428) (lf 123157382692916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221912093) (lf 15504023779) (lf 3178761)) (node (node (lf 26940786647049) (lf 138553766936676) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421857) (lf 68727060930637) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 6778626117) (lf 1957999)) (node (node (lf 95117487743109) (lf 3359103) (lf 95117487743109) (lf 95117487743109)) (lf 91882494649641645491191824) (lf 1695823) (lf 1728691)) (node (node (lf 5838675975) (lf 15435874334) (lf 5838675975) (lf 5838675975)) (lf 136901614297269) (lf 1843353) (lf 9445881521099734106302)) (node (node (lf 1466531) (lf 12885450816) (lf 1466531) (lf 1466531)) (lf 139101174472877) (lf 1892455) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3293533) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 47834057990151) (lf 140203907735727)) (node (node (lf 10035389090457605750792) (lf 85772107743256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607889) (lf 14966972559) (lf 16712016057)) (node (node (lf 1269787) (lf 15033720928) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 68725987057693) (lf 141304224751809)) (node (node (lf 99517145063557) (lf 15435874371) (lf 99517145063557) (lf 99517145063557)) (lf 35738356146207) (lf 9076870068535266164902) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3359079) (lf 9597689991) (lf 9597689991)) (lf 3154436111) (lf 630851) (lf 1657386792527724592)) (node (node (lf 1220629) (lf 131951596797976) (lf 1220629) (lf 1220629)) (lf 1387141674136125476) (lf 1080987069898670284) (lf 68726792364093)) (node (node (lf 10478020865789331144716) (lf 125355600674856) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12550824091) (lf 1008928926708973774) (lf 3252619)) (node (node (lf 88858040197222780681601030) (lf 139652339056726) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833775) (lf 893035) (lf 3424567))) (node (node (node (lf 2751602697) (lf 3441009) (lf 2751602697) (lf 2751602697)) (lf 8781505959783715618958) (lf 1679437) (lf 1007715)) (node (node (lf 10537345173) (lf 10469859356) (lf 10537345173) (lf 10537345173)) (lf 1499191) (lf 14161584277) (lf 2089087)) (node (node (lf 8117414157133615890572) (lf 131953475846196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570810925) (lf 59930162274341) (lf 3522833)) (node (node (lf 1333088032240467976) (lf 16644882534) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 106115557105825) (lf 68726792429613) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3440975) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 15369609413) (lf 69826572574799)) (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783057) (lf 7449731143) (lf 16712130775)) (node (node (lf 5838921747) (lf 2031646) (lf 5838921747) (lf 5838921747)) (lf 101717107875993) (lf 1794139) (lf 9408965512754617893054)) (node (node (lf 24741763391493) (lf 126456722931776) (lf 24741763391493) (lf 24741763391493)) (lf 139100905971869) (lf 1612345298024710182) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 127008023044231) (lf 131407143362735)) (node (node (lf 7674638247921714299016) (lf 92369177608216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959857203) (lf 7583965263) (lf 8389615707)) (node (node (lf 10404224882845128286226) (lf 16107462768) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1531963) (lf 14832853149) (lf 141303956250849)) (node (node (lf 125906229436549) (lf 2031683) (lf 125906229436549) (lf 125906229436549)) (lf 69823216705567) (lf 128108608659625) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3506535) (lf 13355835527) (lf 13355835527)) (lf 7449468943) (lf 745539) (lf 141303419363561)) (node (node (lf 15944596496389) (lf 10469228572) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136010772) (lf 1728595) (lf 14020088513050138345532)) (node (node (lf 103914654638235) (lf 131952670539816) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026781) (lf 193520556802128) (lf 3326211)) (node (node (lf 100616656707719) (lf 131956428636256) (lf 100616656707719) (lf 100616656707719)) (lf 35738356260913) (lf 1941739) (lf 3359035))) (node (node (node (lf 92918464454791) (lf 3539313) (lf 92918464454791) (lf 92918464454791)) (lf 62125695688745) (lf 6241755205) (lf 811059)) (node (node (lf 99516339626117) (lf 139648446742556) (lf 99516339626117) (lf 99516339626117)) (lf 101717107957927) (lf 120960373522580) (lf 210015244730430)) (node (node (lf 88521223381137) (lf 12214362166) (lf 88521223381137) (lf 88521223381137)) (lf 95509714830349899919622172) (lf 1603340847750348836) (lf 3211543)) (node (node (lf 128104447402149) (lf 16108052592) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595480224) (lf 132507057823949) (lf 3342661)))) (node (node (node (node (lf 1409359877) (lf 3473751) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 1026932878448541828) (lf 69826438094895)) (node (node (lf 9961593105863934074886) (lf 92368640737296) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318390276241) (lf 14027448519) (lf 17114783927)) (node (node (lf 5838921735) (lf 11275624488) (lf 5838921735) (lf 5838921735)) (lf 106115288703129) (lf 16846135515) (lf 141304359002305)) (node (node (lf 55528088969221) (lf 16644571200) (lf 55528088969221) (lf 55528088969221)) (lf 9298010295745849426076) (lf 135805324288167) (lf 3326247))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 4765294601) (lf 1974385)) (node (node (lf 1204243) (lf 10201096216) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 62128917192781) (lf 17114833147)) (node (node (lf 102814874558611) (lf 17046986878) (lf 102814874558611) (lf 102814874558611)) (lf 4228341787) (lf 139103322218653) (lf 9482770506746634698944)) (node (node (lf 8412526040113556504708) (lf 123159664394326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96111964126363120197550110) (lf 136905372803301) (lf 3326257))) (node (node (node (lf 22541666164743) (lf 3309933) (lf 22541666164743) (lf 22541666164743)) (lf 11879702671) (lf 1794253) (lf 132507057856721)) (node (node (lf 10182728842672787832836) (lf 100066027552796) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103916265447589) (lf 1794259) (lf 141304224653501)) (node (node (lf 121506840682645) (lf 100067638165556) (lf 121506840682645) (lf 121506840682645)) (lf 68723570860061) (lf 193520556802128) (lf 3482023)) (node (node (lf 127005875298439) (lf 126459138850916) (lf 127005875298439) (lf 127005875298439)) (lf 1441187619047702576) (lf 1941613) (lf 3277119))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (lf 62125695672361) (lf 14832771277) (lf 2023651)) (node (node (lf 6641530511650192507012) (lf 12080021534) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653869361651925158) (lf 14967038151) (lf 141304358985919)) (node (node (lf 106113677861009) (lf 125356540198966) (lf 106113677861009) (lf 106113677861009)) (lf 139101174472891) (lf 130307766132901) (lf 3408153)) (node (node (lf 6789194545579406164104) (lf 17046683755) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 581699) (lf 132507057627309) (lf 3408201))))) (node (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 8560118009301034107016) (lf 16913465468) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1728707) (lf 8855504637150434525356)) (node (node (lf 756688309946753156) (lf 3441021) (lf 756688309946753156) (lf 756688309946753156)) (lf 62126769446929) (lf 15906611405) (lf 2056371)) (node (node (lf 3691241497) (lf 14362001438) (lf 3691241497) (lf 3691241497)) (lf 106115288719541) (lf 16711950551) (lf 140204578824383)) (node (node (lf 319523) (lf 16644489270) (lf 319523) (lf 319523)) (lf 106115557138589) (lf 1044961022799544484) (lf 3293467))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (lf 3020201997) (lf 5839052807) (lf 132507192058063)) (node (node (lf 113261375774854) (lf 126453501706256) (lf 113261375774854) (lf 113261375774854)) (lf 106114751733905) (lf 16040714439) (lf 17249018089)) (node (node (lf 153933305774088) (lf 1597603) (lf 153933305774088) (lf 153933305774088)) (lf 106115288604825) (lf 53332555816989) (lf 141304358772929)) (node (node (lf 99517413531813) (lf 15033172035) (lf 99517413531813) (lf 99517413531813)) (lf 35738356211759) (lf 9076870068535266394278) (lf 3506473))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (lf 3288719375) (lf 180325276237832) (lf 1657386792662171696)) (node (node (lf 12013707411) (lf 126454038577176) (lf 12013707411) (lf 12013707411)) (lf 6863008549520194945170) (lf 132505178595473) (lf 16846119099)) (node (node (lf 33537051025429) (lf 13087604776) (lf 33537051025429) (lf 33537051025429)) (lf 16845873339) (lf 9298167940976811278492) (lf 3195139)) (node (node (lf 56628540153895) (lf 131955757547606) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117047) (lf 1080992019110461608) (lf 3506485))) (node (node (node (lf 2751537157) (lf 3342703) (lf 2751537157) (lf 2751537157)) (lf 12819226767) (lf 1794243) (lf 9445818464107209818288)) (node (node (lf 10537312403) (lf 123155772080156) (lf 10537312403) (lf 10537312403)) (lf 828761849185206420) (lf 1810643) (lf 1153060609606779068)) (node (node (lf 8117414157133615939732) (lf 125356405981236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311917) (lf 8634112179769926238370) (lf 3211529)) (node (node (lf 10920688686960707141640) (lf 139653278580836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691323553) (lf 68727060930605) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 5167947781) (lf 69826572574823)) (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 5436465223) (lf 1126035161941164210)) (node (node (lf 5838921753) (lf 876574) (lf 5838921753) (lf 5838921753)) (lf 106115288719529) (lf 2039961) (lf 9445881521099733975230)) (node (node (lf 1859747) (lf 117660629778496) (lf 1859747) (lf 1859747)) (lf 139101174472861) (lf 61029808136231) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (lf 11879686285) (lf 98531217821735768159698950) (lf 132507191861423)) (node (node (lf 114909770817679) (lf 10200793112) (lf 114909770817679) (lf 114909770817679)) (lf 8855301943827497320616) (lf 16040714383) (lf 1153058410315186360)) (node (node (lf 32437673631771) (lf 15302156388) (lf 32437673631771) (lf 32437673631771)) (lf 7084382990303170461848) (lf 12839366271999406604316) (lf 141304224686305)) (node (node (lf 125906229469349) (lf 15436636262) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956079) (lf 9076870067985174806694) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3408231) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 745549) (lf 132507192107241)) (node (node (lf 15944596496403) (lf 16644243480) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136125460) (lf 1008921229322190992) (lf 1711436586065690716)) (node (node (lf 10478164980977407000588) (lf 126455112319016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16845856923) (lf 1144037465621479630) (lf 3260675)) (node (node (lf 88859811120685952352403462) (lf 125359358771296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 864796144299327662) (lf 909419) (lf 3473719))) (node (node (node (lf 2751668233) (lf 3457393) (lf 2751668233) (lf 2751668233)) (lf 1450033) (lf 5436448837) (lf 1007699)) (node (node (lf 99516071190661) (lf 131951865233436) (lf 99516071190661) (lf 99516071190661)) (lf 3691405351) (lf 1810629) (lf 69827243663423)) (node (node (lf 4228112411) (lf 16644472884) (lf 4228112411) (lf 4228112411)) (lf 68723570810909) (lf 1603340847750594628) (lf 3178773)) (node (node (lf 1333091880732508168) (lf 138553901154406) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 7121298999747529801888) (lf 110016382146554406048989228) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 13758931077) (lf 69826572574767)) (node (node (lf 918828892453707908) (lf 3506559) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607919) (lf 5302181903) (lf 16712130743)) (node (node (lf 3691241479) (lf 16912449566) (lf 3691241479) (lf 3691241479)) (lf 136901614297257) (lf 6241869851) (lf 141304359002361)) (node (node (lf 55528357437477) (lf 12885778496) (lf 55528357437477) (lf 55528357437477)) (lf 139100905906333) (lf 128108608643239) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3440993) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 963883583311200390) (lf 8855513644349823500462)) (node (node (lf 7674638256168252850316) (lf 98966247473176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187603) (lf 62128917192783) (lf 8389615675)) (node (node (lf 10404368998033204142098) (lf 2031651) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228358203) (lf 139103053766813) (lf 141303956250817)) (node (node (lf 6641602578041397330052) (lf 2031811) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672815) (lf 136905372803303) (lf 3457327))) (node (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (lf 91277957943850287122137102) (lf 12175328519692063703106) (lf 132507192074417)) (node (node (lf 29139004497941) (lf 10940022812) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447603) (lf 6107619411) (lf 1711436585126035516)) (node (node (lf 121506840682651) (lf 16644374568) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311931) (lf 23623114844) (lf 3350935)) (node (node (lf 127005875314855) (lf 16644833376) (lf 127005875314855) (lf 127005875314855)) (lf 1441187619047702576) (lf 1958123) (lf 3178813))) (node (node (node (lf 92919001325703) (lf 3391859) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446959) (lf 7315497029) (lf 679987)) (node (node (lf 10537312389) (lf 286750) (lf 10537312389) (lf 10537312389)) (lf 105015777091751) (lf 1761367) (lf 210015244632126)) (node (node (lf 106113677893785) (lf 13087719478) (lf 106113677893785) (lf 106113677893785)) (lf 95509714816837451367415836) (lf 128108474425541) (lf 3277079)) (node (node (lf 101716705222823) (lf 2031723) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933327044768) (lf 132507057823917) (lf 3227975)))) (node (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 1630279) (lf 110620845065368920025317422)) (node (node (lf 96216999387271) (lf 98965710602256) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833321) (lf 14966989007) (lf 16577781975)) (node (node (lf 10256632915856673882118) (lf 12080930868) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 136902151184565) (lf 14967070875) (lf 141304358969585)) (node (node (lf 55528894341157) (lf 138551351017536) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 128108608413863) (lf 3375401))) (node (node (node (lf 73735) (lf 3539297) (lf 73735) (lf 73735)) (lf 8707709976289488437388) (lf 5436399625) (lf 62129856946257)) (node (node (lf 172051) (lf 13087473688) (lf 172051) (lf 172051)) (lf 12148170899) (lf 7584096337) (lf 16980599003)) (node (node (lf 120407060603027) (lf 98967321215016) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665754) (lf 16980353229) (lf 9482770504547611443392)) (node (node (lf 1368103) (lf 125358687682646) (lf 1368103) (lf 1368103)) (lf 96114251522628260181950494) (lf 132506789388457) (lf 3375413))) (node (node (node (lf 1677795335) (lf 3342701) (lf 1677795335) (lf 1677795335)) (lf 16040468655) (lf 1925325) (lf 141303419314385)) (node (node (lf 10182836931262867980292) (lf 105563585773596) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101716973625493) (lf 1728659) (lf 141304224522429)) (node (node (lf 121506840682637) (lf 105565196386356) (lf 121506840682637) (lf 121506840682637)) (lf 35738221977645) (lf 15101206689) (lf 3514795)) (node (node (lf 6715398561535624495238) (lf 15301697636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 175926223028272) (lf 68727060930661) (lf 3309887))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446957) (lf 15906513101) (lf 2023635)) (node (node (lf 2080579603) (lf 12214255646) (lf 2080579603) (lf 2080579603)) (lf 1107989974287311026) (lf 1108007568553951430) (lf 141304358887647)) (node (node (lf 1008894837687255184) (lf 126456051843126) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 103916399665309) (lf 128108474179749) (lf 3424537)) (node (node (lf 8560118009301034123428) (lf 17047576702) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 680003) (lf 139104127590605) (lf 3424585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13e2506c3a907b5 0x10ac27c4a0f884a 0x45408e80049423 0x28562a188f09427) (w 0x285e1a883610dd2 0xbee17d86810605 0xc0e3bf887b106d 0xaec17f4a198aae)) (q (w 0x3d40d682ea9437 0x287635986f481eb 0xf2410e4a1f8772 0x19bc37a43c38786) (w 0x288e44288429443 0xc741724a2590d6 0x28a64478816944f 0x223c3e54a2b8ff6))) (q (q (w 0x28be4428882945b 0x28ce3678a31906a 0x17ac2948a358aae 0xedc0e082f2946f) (w 0x1e4c3d781a50416 0x1d0c3a587450e9a 0x1a2c2d34793800a 0x183c3794a398d02)) (q (w 0x5b41a281429477 0x1af43714a3d82ca 0x2906447888c947f 0x1b4c37a8a439102) (w 0x28bc4354a458d66 0xb3a523c6450d9e 0x292633b836101ae 0x292e4ce832d1285)))) (q (q (q (w 0x2642526c717147d 0x267a527c72d0e56 0x276652789d90e72 0x1642528c67b0dc5) (w 0x22143c54a538ac6 0x1c74373478b906a 0x22143f24a558d7a 0x29661958a4a94af)) (q (w 0x296e3918717133d 0x296c505872d1341 0x297e43f880894bb 0x292c52c832712ad) (w 0x296635e86e69497 0x20ca530c38914a9 0x29964468a63911e 0xc944ab4a678ab6))) (q (q (w 0x21ec3e143218642 0x282438e899c8f87 0x2072534ca5d140e 0x15ca535c85310e2) (w 0x20cc2aa4a6d8ce6 0x298e531881694df 0x20f441d4a7189f2 0x156c539c7eb1077)) (q (w 0x1f0253bc3dd14eb 0xca44674a7994ae 0x29ee52588b51176 0x29f627c866f0de1) (w 0x25ba53fc8851069 0xc86190893f065a 0x1bd2540c6bd0dc9 0x223c3f14a838756))))) (q (q (q (q (w 0x2a1e38d8a58950b 0x1f8a08fc775023d 0x1f0c16a4775945a 0x8721ebc3d70fce) (w 0x3cc46d47c3834e 0x2a2e14d821c9513 0x936128824d05e5 0x53e0a7878b0ab9)) (q (w 0x94629185dd0dd1 0x19c415a86f1077d 0x2a3644788688f17 0x3cc4b74a8f909a) (w 0x2a4e2f986ea9523 0x1b923bcc7530ef1 0x1dd41ef4a958d0e 0x2a66419855a952f))) (q (q (w 0x115c3d98831101d 0x18b410e4a9b8416 0xafc1724a9d8bae 0x3a400c4a9f81d2) (w 0x125c24c8a7c9543 0x29f61c486e68933 0x1ed2551c3510dcd 0xbfa3dac20b0eae)) (q (w 0x288427c4aa58d3a 0x2aa616182fe954f 0x1b9a555c6750ae5 0x1b0410e4aad872a) (w 0x2ac61cf83de955f 0x872544c0ed1511 0x22143e04ab38456 0x24e44db8018956b)))) (q (q (q (w 0x15142fc86ea936f 0x2ae60e882fa956f 0x223255dc3cb0439 0x2af61ef8a85950a) (w 0x1aba55fca7907c1 0x1baa560c6910e2e 0x223c4264ac38bba 0x1bd2563c841158b)) (q (w 0x1a341804ac98d72 0x1a741804acb8cfe 0x2b3e3d9820a959b 0x2232568c21f0ea6) (w 0x2b4e3258a8d951a 0x129c31d4ad58dee 0x2b66241866095af 0x2b6e2fd829f0cd5))) (q (q (w 0x241647c89050031 0xfe256ec6a30601 0xf6a56fc177071e 0x21ec44347758eea) (w 0x2a8607d8aa095c3 0x66c1418abf05a9 0x2b9629686d295c7 0x1992573ca430da1)) (q (w 0xc3445c4ae98c16 0xc944ae4aeb916e 0xbca192caeb0632 0x1f8c1ed4aeb8756) (w 0xeac3ba82f295db 0x2bc62c288c495df 0x220a579c5dd0bbe 0x2bd61ed8a5794ae)))))) (q (q (q (q (q (w 0x2bde3d1887b0fcd 0x1b1c3474af987c2 0x222a57dc4dd0d8f 0x205c27c4afd8ec2) (w 0x115c52f886095ff 0x2c061d78a5f8c3e 0x2c0e3fd840b0885 0x1d7c449881f154d)) (q (w 0xbcc3e687d10eb6 0x21ec40d4b058756 0x13e4584c893160f 0x19c433b8a831617) (w 0xec41ef4b05960a 0x22ba587c8af161b 0x13e45108b118762 0x1f8c3b18817111a))) (q (q (w 0x2c4e334826f161e 0x6440cd85dd15e1 0x1e8c43781e90c9a 0x1f9c3f4875b0eba) (w 0x2bc643d87fe8ebb 0x2c5e2238b15906e 0x1d745874b198ab6 0x2c4c46684bf0506)) (q (w 0xc9445c8317116a 0x1b423aec1bf160a 0xbcc57987d315fa 0x19a41b182b3119a) (w 0xc8c0fb81f3116e 0x98446888b903be 0x1ac435e839f05ee 0x1d74469870b0e26)))) (q (q (q (w 0x7ce0df818b0d26 0x1f323aec6bd0e15 0x1bd4179889310f6 0x2bce08d88ae8f9b) (w 0x22ec1898afd9172 0x22ba0f9c6ab03e6 0x2a643b1888d143e 0x12fc0ed88b9161f)) (q (w 0xed41dd820a9627 0x2c76036889a9637 0x1ebc58fc8790e95 0x46458d8b21800a) (w 0x223427c86f50186 0x87c54c8763102e 0x22bc00c821d0036 0x101417f82c30582))) (q (q (w 0x232445888cb083e 0x12fc54c4b1b917a 0x1bd41cf8b1a9647 0x77c5918763111a) (w 0x12fc02b818b03c6 0x2c3a58dc8d10d66 0x8dc3044b0f897e 0x22e2592c5830b0e)) (q (w 0x2c6c45a81d7161e 0x22ec39688d11626 0x127425281f30d5e 0x168c2d08405086e) (w 0x167c349841f00ae 0x872587c5031182 0x1b7c27a4b138726 0x2c6e17382eb0d1a))))) (q (q (q (q (w 0x2c9e0eb8b051171 0xb42594c1bf083e 0x205c3e084f90cee 0x1e7c3d087630eb2) (w 0x6da595c19b03d2 0x160c2c38601006e 0x2a8445b8b2b118a 0x22d420f8405019a)) (q (w 0x2cbe43d87a2965b 0x19340f48b3190da 0x160c2c385dd0322 0x2cd629184f49667) (w 0x20dc27c855309aa 0x1e8c3b1875b102e 0x2c6c45b4b378f3e 0x7a446281910336))) (q (q (w 0xe045894b1b9666 0x2c6a599c2e51627 0x62c20f8b2d166e 0x16842cf8057037e) (w 0x18f437683d30e7a 0x2c6e45a82830aa2 0x1ffc3ad88370ab5 0x2c6c2058443165b)) (q (w 0x1abc25f8b0f1652 0x10dc24e84a503e6 0x15c2d185a1080a 0x23042cf8693083e) (w 0x2c4450e4b0f8a06 0x1fec3b1888d1623 0x2ca620f84431637 0x202a588c8931621)))) (q (q (q (w 0x30c22b8005163e 0x13e4030806709ae 0x1d6c3ff881b088a 0x107c59484b91622) (w 0x230445e88c91162 0x1bc41d7861e963f 0x22ba594c6b3143a 0x22f445880050232)) (q (w 0x2cdc01481ec966f 0x115c405874d0e96 0x206c27c84d70186 0x1104588875b0f46) (w 0x22f446481bf0972 0x2c6c223444191a2 0x22043674b1b8042 0x223423a84770ec6))) (q (q (w 0x21844058b2908ae 0x1d1c3a587490e9a 0x232426b80c3166e 0x30e46886b3117a) (w 0x206e40d875b1621 0x2c6c40d80c309f1 0x230420f8b1f0882 0x20ec2ad40c391a2)) (q (w 0x123406188b48883 0x2c9c02b8405086e 0x233439b87291176 0x1abc0df858d161e) (w 0x10dc24e84a503e6 0x168428188c1080a 0x1a4c20f80570b46 0x28cc2a940c38b3e))))))) (q (q (q (q (q (q (w 0x19bc2f285291037 0x1a3c37e82fe9467 0x220c3694b0f8586 0x2c3c57e4b118eb2) (w 0x1d2c59b801b0032 0x28cc22b880b0e9a 0x135446988bd1192 0x1b4a587c4d909ae)) (q (w 0x2c7e2ae8b1b9462 0xb9a593c8810da1 0x106c59247c38f86 0x62c2028b0e9653) (w 0x234446085a100ae 0xb32587c8cd097e 0x2c0c5924b378566 0x1d8c57f4b039196))) (q (q (w 0x107c46684bf1606 0x284a57fc5a10b3e 0x188c43087490e8e 0x21a4326864504ee) (w 0x104427c88170ec6 0x12fc45e88c91162 0x1b441ea82f28e93 0x15bc326866d0cea)) (q (w 0x1f2c421888310da 0x1ffc3b187590eb6 0x1d2422187fb0ffa 0x15c23a4c5df097e) (w 0x1d2445c48438cda 0xaec1734749837e 0x66c45b8aa11427 0x1d6c3d181e90322)))) (q (q (q (w 0x22d4141864d10da 0x23142ef874903ae 0x233425f8b0f15fe 0x1c8c38f88d11176) (w 0x1abc06188d30e2e 0x123424e84a503e6 0x140c460843708b2 0x1a4c2c6841f080a)) (q (w 0x167c02b81bf0316 0x872061c5a10b46 0xeac1ef41f3857a 0x2bfe1a882e48e93) (w 0x872581c2b305e5 0x15ca587c383072e 0x299437a4b398336 0x2cf61d8855b1677))) (q (q (w 0x32a3aac7570ea9 0x39400c4757857e 0x2cfe160868e81cb 0x225c5a0c83b0aa5) (w 0x20d42ab4a1f943e 0x207e41e881e9687 0x2d161cf86b10de9 0x8725a3c19b03d1)) (q (w 0xeac5814b498582 0x1acc1dc87cc9697 0x29fe53f87c0969b 0x15725a7c4bf0ab5) (w 0xf041f94b519462 0x2d5653983da96a7 0x29c42ab4b578aae 0x2bd657a86d294e3))))) (q (q (q (q (w 0xb3c5acca7907b5 0x2d7625f855c96b7 0x198c24e85fd08d5 0x155a5afc4050cd2) (w 0x4244e34b1b9636 0x8c43304b619226 0xca41e74b638cd2 0x1b1413082f703be)) (q (w 0x10dc252870b0e26 0x15c0c584050d5e 0x2d9e27e871296cb 0x167c349850316c9) (w 0x2d8c3054b658b46 0x7dc0ef4b698cc2 0x1b1410e4b6b84b2 0x2dbe52b86d096db))) (q (q (w 0x258c5b8c36307c2 0x77c189830d131e 0x198413781f70bba 0x2bba5b9c18b0cd2) (w 0x258c4c782b306c6 0x25e40ef83230652 0x7ba5bac1bf0316 0x1bc141836315f2)) (q (w 0xc344a4898f12c6 0x271c5ba81d70626 0x2dce35981bf16e6 0xc7c4df819b12c5) (w 0xa0c0c8898f0b0a 0x1d7c3d381ef03da 0x1bc25f84471006 0x19a44a489c70c12)))) (q (q (q (w 0x2dcc106825903a6 0x271421b8459093a 0x6fc20f8405139a 0x1b2c2d085a300ae) (w 0x43c47f4b738b3e 0x43c4c24b758212 0x2de61898b7496ef 0x82c1b185e70da1)) (q (w 0x1d4c3d988f711fa 0xebc2e78457101e 0xffc26b8a33074a 0x220c27c8a1d0de2) (w 0x1d8c3ac8817111a 0x156c2468833106a 0x101425f8437167a 0x24023a9c6b3083e))) (q (q (w 0x1d4e3a987b38212 0x2d82519c10911f9 0x2dee5b885dd0cc2 0x19a45bec1091225) (w 0x28cc5bd826f16ff 0x1d4c3d98437093a 0x10143598b75061a 0x168c5b98b7900ae)) (q (w 0x20f440147538b3e 0x111c5bdc7a716f3 0x2e0614184bf03de 0x1d4c5c1c1091231) (w 0x43c4b9475396e6 0x2e16087898a96e7 0x49c3c2c7610f09 0x1d4e2818752970f)))))) (q (q (q (q (q (w 0x2e2614185df16e1 0x1d4e5b287530185 0x1aba5b2c4c50ab5 0x1d4e2cf86930ea6) (w 0x1d345c5c74b0009 0x2e3e3be8126971b 0x2e46130825907e1 0x32a5c9ca19024d)) (q (w 0x11fc3054b958a42 0x2e025cbc6630cd2 0x264c4f08b9980de 0x1bc2224b9b929a) (w 0x1d6c41b8556973b 0x2e863da8866973f 0x2bfa5d1c4770d9d 0x12c43324ba5819a))) (q (q (w 0x2ea603788d8974f 0x62c0ed8b4905fd 0x2eb615d82e29757 0x2eac160834b0d1d) (w 0x2ebe0ed818b043a 0x1f4a3d4c7610f51 0xafc00c47d38ec2 0x3d617280f51763)) (q (w 0x111a5d9c1d30439 0x2ede0378bb5897e 0x82a3e4c7610f91 0xc345094b219642) (w 0x2eee58a855c9773 0x82a5dec4bf0885 0x19b42b74bbf8f5e 0x2f0e40584569783)))) (q (q (q (w 0x8721bcc3790439 0x3d45e2c39106fe 0x6b45d840f58646 0x1f0a5d8c2eb05ca) (w 0x1f0e2ed8687068e 0x20e4437c87110dd 0x15745e4c64d178f 0x12fc5dd8bb49797)) (q (w 0x1c5c38f8a02979b 0x282c3948a04979f 0x1b0459f4bcf979e 0x9640fb821d03be) (w 0x2f460c5866916c6 0x2f4e3e088850ef9 0x2d1a5eaca230ff9 0x1ea40f64bd78506))) (q (q (w 0x266c0378bb5100a 0x1d8443a4bd99286 0xb923b0c7ed0c9a 0xbc0414bdb806e) (w 0x2f7e11982e497bb 0x2f8639683290d5d 0x2f8e1d58a9715d5 0x1e04400c8711001)) (q (w 0x19c45414be5824e 0x1d8c3e5888d15d6 0x5b25f3c55b1066 0x2e644a04be98116) (w 0xc345d64beb92e6 0x2fbe3f383de97db 0x2f960378be51769 0x16125f8c30d1435))))) (q (q (q (q (w 0x6643c94bf38c02 0x2fd633886f48f27 0x1d0e3a287430009 0xf823a2c19b0f25) (w 0xdc07247938fca 0xc345e28bed05ca 0x21c43d240e58576 0x2fc25fbc7810f4b)) (q (w 0x176c5b64bf9873e 0x62c0ed80e496db 0x62c07a81de81cb 0x79c5cf87a281eb) (w 0x241a3d1c0690502 0x1c8c4e68b9f969a 0x2d445187a3131e 0xafc0c880190066))) (q (q (w 0x62c17282eb0562 0x1e8e12c8263037e 0x6440cd85871325 0x2ff643d877e97f7) (w 0x1af43864bff8fce 0x2dae0c58b6a9803 0x25e2601cb831399 0x23fa602c98f0626)) (q (w 0x2dd44c74c078212 0x10da605c5031813 0x2e644e34c0d880a 0x10c43348c0f9292) (w 0x3032608c41f093a 0x6fc6088c138a06 0x30c2cf85a300ae 0x305e5cc895a982b)))) (q (q (q (w 0x76c6058b751829 0x3056061825903a6 0x94c30f83a51741 0x2dfa5d0c6f10dea) (w 0x13dc2028437093a 0x30c2d1859f00ae 0x49c5e982d096ff 0x306e03281269833)) (q (w 0x143bf8c1d81b2 0x1d3441b874b0eb6 0x82c25f87af0ab6 0x87c5cc891b127e) (w 0x176c36085cf043a 0x1a3c37883a5075e 0x19bc26c8a21021a 0x223427c83ff09aa))) (q (q (w 0x107c5918763102e 0xbd418685a1037e 0x1abc02b818b03be 0x305c061859f0d26) (w 0x6fc20f8b7f0e97 0x77c17b8c010186 0x1abc02b818b182a 0x1d3634985a30b3e)) (q (w 0x1d6e25f8b2d1769 0x10dc24e86691336 0x10143a6894300de 0x15c27b80c3083e) (w 0x2f623a6c5a30b3e 0x250c4af89930336 0x8ac5f9874b0eff 0x6fc20f863d055e)))))))) (q (q (q (q (q (q (q (w 0x300418680c30b42 0x62c60a81df05ee 0x168c2cf86af00ae 0x23ba3a5c74d0d26) (w 0x1bac2a18b2b01ae 0x8ac5f982311736 0x9bc157896d045a 0x235406b8b2a8f5f)) (q (w 0x246e51981091216 0x246a1ebc0d707ad 0x1a1427386e7161e 0x1ebc3308bd10be6) (w 0x1ebe137818b037e 0xd443b187e307c1 0x139c27c86e7102e 0x25545e884d50d0a))) (q (q (w 0x10dc232849d0f5e 0x15c27b841f080a 0xc3406185a104de 0x15c0c58c1503be) (w 0x1a4c2d1859f0d5e 0x30c3d9874b0e9a 0x19a424e84368e97 0x13dc5bb874d880a)) (q (w 0x2dcc5828c068f5f 0x10dc252875d170a 0x75c27b841f080a 0x168c02b81bf0e96) (w 0x27323a5c6930186 0x129425f875d17ce 0x140c4c78c0d12f2 0x1d2c2d18057037e)))) (q (q (q (w 0x271a48dc69303ae 0x246c281874d8e9a 0x1abc2d1805703ee 0x7de3a5859f0d26) (w 0x241c47283b107ad 0x26fc1a88b0f0336 0x1a1427385f30dce 0x9bc4e38bd10cc2)) (q (w 0x273424e8c111732 0x252460689c512c6 0xbdc6008503131e 0x1d2c0fb81df061a) (w 0x6fc0c5841f182a 0x30c2d085a300ae 0x7de2cf86930d5e 0x1d121ebc7af0e99))) (q (q (w 0x40408583b304fa 0x1e9c17981ef03da 0x200c3b1875f0f96 0xacc0378bb50ff6) (w 0x25244bc8963139a 0x2dd44d189291386 0x300420f850307ae 0xc4c5b581df04c2)) (q (w 0x1abc0fb8be1063e 0x15c0df818b0d26 0x7de06185a30b3e 0x223427c8bf91441) (w 0x52c2ab43d7902e 0x1d16607898e89cf 0x2e643a5c10911f5 0x87c5d7474d883e))))) (q (q (q (q (w 0x75c0df874c8ebf 0x87436c8b3e8e9b 0x2fec5f9858509d2 0x257c3bf8bd90322) (w 0x1b66394872d1286 0x1d1436c874d16f9 0x1014281843708ca 0x6fc0c58693083e)) (q (w 0x1cb42d0859f00ae 0x75c06181f70e52 0x2c144e246d983b6 0x25e23a6c9831332) (w 0x12fc4e3477f980e 0x1dfc5828be70f5f 0x1b642818c09083e 0x1ca439680c3037e))) (q (q (w 0x140c4e646d983ee 0x1c5c4c587cb821e 0x200e06181f70db2 0x2f3c40181d7182d) (w 0x6fc20f86d914ba 0x7dc38b86cb0186 0xc8c5898bb08db3 0x305c401c18b03a6)) (q (w 0x107c52e8bcf13fe 0x2a8438b86cb037e 0x246e202818b00ae 0x2cca4c1c1db16e9) (w 0x260c0c581df0576 0x304c21887450d56 0x1ca439681bf083e 0x10140c580571542)))) (q (q (q (w 0x78c06181f70db2 0x26645cc89f49307 0x30c0df841f1306 0x260e0fb87290e5a) (w 0x2fac419888f07ad 0x10c43a28be70ab6 0x250c4aa8c13097e 0x15c0df8693083e)) (q (w 0x200c281874c87af 0x246c4c183d703ae 0x1cb439486d91542 0x62c20f840503ee) (w 0x7de0618057037e 0xafc27a80310031 0x8b417382070d1a 0xf5e5508bb1034e))) (q (q (w 0x1a3c0d684df0031 0xf5c0f98aa105ce 0x118c23280f50a8e 0x1f0c281843708b2) (w 0x75c0e983231762 0x2a842d0859f0d26 0x3d6202818b00ae 0xd1c34784d514e1)) (q (w 0x2364119852d043a 0xaec0728bb905ca 0x1a4c20f840503be 0x254c2d080570316) (w 0x7ce087894081cb 0x140c4a480e503b6 0x62c02b8aa10186 0x154407a8959080a)))))) (q (q (q (q (q (w 0x25643a986ab03ee 0x3962a881f701ea 0x1a4c36486ab0e25 0x129423181f70b46) (w 0xf5e02b8405086e 0x1d1236cc41b0b0d 0x1b64305866516ea 0xf5c34784df0032)) (q (w 0x107c18f82d705ba 0x168c2cf81bf0d26 0x3d40c580c30b42 0x85c106855103ee) (w 0x11640ed825904c2 0x8642028437093a 0x2dd448342d780ae 0x272a1ebcc03169a))) (q (q (w 0x1c541eb874d96ea 0x2a8417382b10d0e 0xf5e2028437094a 0x241c25f852d143d) (w 0x300c08789c711ca 0x199439e83870e9a 0x137c00c81b50c16 0x127422c868f0e2a)) (q (w 0x1abc2028437094a 0x76c16b83d705b6 0x83410c826104b2 0x168406181f70aa2) (w 0x6fc02b859f0b46 0x1d121ebc6930316 0x1b24391871f021e 0x107c16b86af07ae)))) (q (q (q (w 0x30c2cf81bf0d26 0x85c2a881f701ea 0x864202843708c6 0x76c061877f00ae) (w 0x2dd460842d78a06 0x167c0df86ab1816 0x15c20284370b46 0x6d457443d78186)) (q (w 0xafc38a80190e7a 0x1abc17282eb0d0e 0x168c2cf869307ae 0x7dc07a818b1542) (w 0x964130820d0aa2 0x127422c82d703b6 0x10142818437094a 0x25e210cc0570432))) (q (q (w 0x13d42918b750f46 0x2f743a680190072 0xb94175868d057e 0x127410c831f1722) (w 0x76c16b8503086e 0x62c02b8aa10186 0x15440fb80f5080a 0x2bdc0f340e581ca)) (q (w 0x8741a08bf083cf 0x8cc281843708ca 0xc3415d8bb905ca 0x2a8407a80e503be) (w 0x62c2a88693080a 0x49a072c1f700ae 0x66c0f640f581b2 0xb5e3ba8b028433))))) (q (q (q (q (w 0x30321ebc10f1311 0x43c5cf477580ae 0x7dc281874d0566 0x30a3d1c1bf0186) (w 0x1e8e28187a30efe 0x1b4a3e1c08f016d 0x220c16788038ce2 0x20d43e0c7590f82)) (q (w 0x1dfe218877e9237 0x1dd24a9c263014d 0x30c3bf89838a06 0xb5e1b182d68eff) (w 0x157408784310f5d 0x1b4c4418759106a 0x203c5688b6c8eb3 0x270c3a2845703a6))) (q (q (w 0x149408789a31252 0x1c5435887590a52 0xb5c1cf83a70742 0x62c349841f0e3e) (w 0xd8c06185a3037e 0xb5e2528431091a 0xb5c3acc10f1399 0x1dfc3d189830862)) (q (w 0x43c4e542d78186 0x7dc06182d70a06 0x43c06142d78efe 0x220e281898e8f5f) (w 0xb5e3bf82d70f5e 0x30c4c184310eb1 0x1e8c3bf82d70e46 0x1d665968bb685af)))) (q (q (q (w 0x1dfe25f810911f6 0x12fc3bf87591291 0x1cdc2818b61083e 0x1d6616b81d70186) (w 0x1d6406187b3131d 0x42448b47598a06 0x7dc4e580c30eff 0x1bf436447a38a06)) (q (w 0x176c5d782ff0422 0x1a4c35586870d0a 0x140c3ba84630b42 0x23ea3bac1f705ae) (w 0x1d140848b611732 0x28723a2c3d3037e 0x266648387af8762 0x1a3c5d082f50ebd))) (q (q (w 0x42426a890f11ee 0x300c359899909f2 0x163420f8817111a 0x168624684650b42) (w 0x177436886b31805 0x22041f0826f0cca 0x167c2d087630fc6 0x18f424e83630b46)) (q (w 0x1d7e03781268b43 0x10c434987750b41 0xf4c39e82d70186 0x16863d1855103ee) (w 0x1d123b1c06f0431 0x10c420f85a10e3e 0xb0c34745a18186 0x4345c5474589be))))))) (q (q (q (q (q (q (w 0x115c40588790206 0x1e8e51989628eeb 0x10c407280c30b42 0x16843ac87a28b43) (w 0x168621880e50186 0xb5c4b1810f12b9 0x39406185a103ae 0x1dfc4e540e58862)) (q (w 0x10c4072875305af 0x20fa061c1f70186 0x30c60940e5970e 0x1572061c50f00ae) (w 0x120426641f794e6 0x1e7a2d0c0b90162 0x1ca43344753911e 0x1e8e5ac82cc8eb3))) (q (q (w 0x1b3a405c36f1635 0xd3434748178bbe 0xdb4368434d869e 0x298c2a949998bce) (w 0x27fe14383dc93eb 0x237a50fc28107c1 0x129421b4ad186de 0x129625f8912886f)) (q (w 0xe6a1bcc38506f1 0x2a343234ae98466 0x2a3630b82750de2 0x10de5b384370e25) (w 0x14444ed4b2b880a 0xc6419681de9667 0x2ccc59582610d5e 0x26f20efc0570316)))) (q (q (q (w 0x2cae4bd832d821e 0x2d362858b339186 0x2d325acc50b13a9 0x10da5a6c5030186) (w 0x10143498b4d05ee 0x1a4c35785a300ae 0x142c4ed44378b3e 0x30c0ef8437169b)) (q (w 0x77e349859f0b46 0x191a21bc30d0d5d 0x30c5a64b678bba 0x2dae59881ee969b) (w 0x26f45bfc1091211 0x143c4618431170f 0x30c0ef8b4d0e42 0x43c46141df9306))) (q (q (w 0x260e44788408e43 0x15c25a6c3b10de9 0x2e661688b8b8cea 0x2e6e334847f0cc5) (w 0x7bc5cfcbf7024d 0x1bc0f74baf80de 0x2ed633985909763 0x1b94343822b05c5)) (q (w 0x130c2234bd18462 0x2f7630786f097b3 0x4be09781311535 0x1bc2446c9831119) (w 0x21ec449498395a6 0x83410883d095a7 0x16cc2b285aa97c3 0x2b844224beb8d26))))) (q (q (q (q (w 0xd041cd4ae18da2 0xaec5ed8bec97f3 0xdec1c5821c97b7 0x302620585889807) (w 0x84415e81b905c5 0x303e02b83009817 0x1112608c4a70c71 0x186c54d4c1597aa)) (q (w 0x19cc2ca4c178c32 0x2a862028aa0983f 0x21b2610c5650b4d 0x21a43254c2390f6) (w 0x309e5128646984b 0xfdc1fc83c51805 0x8746018b529853 0x2d4e61482a3052e))) (q (q (w 0xb9a615c66d0b21 0x21ec4224c2d81e6 0x30be41e8848908b 0x2142618c5dd0dc9) (w 0x164437c8ad395a6 0x260e35989829867 0x2132429c87110a5 0x177c36847538ea6)) (q (w 0x30d620f85ae909b 0xf1c386859b05f9 0x30e60df8300986f 0x2ba2423c871108d) (w 0x2ba617382e50682 0x1ffa61dc0f305c9 0x1ffe224864d1846 0x872611c06d0986)))) (q (q (q (w 0xfe41e083c50546 0x76c17e4c3d87e6 0x31061e0821c987f 0x310e34e83c705f9) (w 0xbaa622c40b0ae5 0x1b92016c02d005e 0x10944e34c478be6 0x2ace12d8ab29893)) (q (w 0xfe417282eb057a 0x313601885869897 0xb9a627c6830e19 0x97c3864c518d16) (w 0x1d563aa800498a7 0x162262ac6990b4d 0x1b42244c578462 0x316e14b837898b3))) (q (q (w 0xde262ec1dd0601 0x317e1fc83f7078a 0x2aea630c34107a1 0x85c1cd4abb879a) (w 0x31960da82e698c7 0x1c34633c26505f9 0x31a634e86bd079a 0xaec50d82610601)) (q (w 0x31b654286f698d7 0x164a637c60f07ba 0x1a8461f4c718ac6 0x31ce3508a1a987f) (w 0x318650d8c6b18c1 0x31ba5efcbdf05cd 0xe7c17d4c6f8762 0x22a263bc1bf18eb)))))) (q (q (q (q (q (w 0x1fb263cc2830502 0x31ee1ee87ed8fde 0xe7c17e4c7d9132 0x96612c82fa98ff) (w 0x286a640c4c30c99 0x158c2ca4c839576 0x8ac1574c85884a 0xaec63082e4855f)) (q (w 0x320e34e8c82990f 0x322644d82851199 0x322e1e3869d1435 0x323615d8c691625) (w 0x229a647cb6d0e19 0x1e0a648c9eb050a 0x14c0584c2f985e 0x2b4c37b4c93809e))) (q (q (w 0x214643d8850992b 0x87243dc4c31135 0x27b264bc38d06fa 0x85c1ce4c998b5e) (w 0x1a1c386439d841a 0x32762b285a49937 0x9661e2825907ed 0x28723c8c7ef0f21)) (q (w 0x18b45b64ae795ce 0x23aa64fc7130e1e 0x30f2650c9ef06d2 0x162262dcc5f18b6) (w 0x1b9262fc6e30d06 0xb9462586870baa 0x1c4a625c38907e6 0x6e2388c7110cf6)))) (q (q (q (w 0x254a389c033046a 0x624389405380a6 0xb1e0c682c68e27 0x18ea2edc5db0d91) (w 0x175c31b463b8bae 0x10e620284388c6f 0x10722b3c4090acd 0x62c0f0441d8806)) (q (w 0x18e62eb863883c3 0x1822303c5d50c0d 0x175430546098baa 0x6e60c481b88bab) (w 0x6ea0dbc189036d 0x6240de41bb8312 0x182e2eb8ad6837b 0x10da364c69717e1))) (q (q (w 0xc1c64544378d2e 0x2ace0c48ab292a7 0x17c256bc5d71821 0x17342f745f18b9a) (w 0x7360c381cc8bdf 0x104a0e7c187039d 0xff4217441387f6 0x68e0c281a2885f)) (q (w 0x188a310c5cf0c41 0x173c30f46238b9e 0x6960c281a48c3f 0x2f425edc30d17b5) (w 0x1a845d54bd18726 0x84e1098b5e9757 0x202a5afc21b1815 0xa14611480b8a5a))))) (q (q (q (q (w 0x304634e8c369817 0x1e2a60bc5cf182d 0x1d44002478b8566 0x1d1e3a380048ea3) (w 0x82a002c74f0009 0x1eb4105474f8f56 0x82e3d8820a8f57 0xcfa12bc7b704ad)) (q (w 0x201c22b433f8faa 0x1ec640484568f5b 0x115a3dbc80d08ad 0x204422b47d5901e) (w 0x201e409849a88af 0x146224dc8150935 0x209428c48099046 0x14664138518901b))) (q (q (w 0x1e3a33cc8770cf1 0x223c19f478f911e 0x201e4478806867f 0x2032404c88f1011) (w 0x221433c480d910a 0x95e43882568cf3 0x14623c1c83d0f05 0x1fbc3c64519907a)) (q (w 0x1db63f7876c8f1b 0x1eb23a7c87d0e9d 0x21fc3a347ad90fa 0x1eae43f87aa8e8f) (w 0x1e523d8c87f0f61 0x21e43cc479590f2 0x1fbe43c87f28f33 0x123f9c8790fed)))) (q (q (q (w 0x2194105400590ca 0x1ede43287b68417 0x1dca3b5c8310ed5 0x20c43c347739062) (w 0x1fde41887f88f0f 0x1d423fcc8311059 0x20c43ea47519062 0x1e263f087888fab)) (q (w 0x1ef23cec7e10f39 0x118400c47bd8fc2 0x101e203801888c3 0x62201c4030031) (w 0x102400c4405880a 0x116e22d80188813 0x62233c4670031 0x26ac00c47e1928e))) (q (q (w 0x20464d98018901f 0x62409c9a50031 0x26bc00c481592ee 0x209645f80189047) (w 0x11aa00cc8e30031 0x249c2354017802e 0x36006846a904f 0x209a009c01308d5)) (q (w 0x63c2b3446b9266 0x10260c784088acf 0x203a3f0c91d0fc1 0x24d4408480f925e) (w 0x204e49588129023 0x208a40ac9211029 0x22cc41248239262 0x6646b8018904b))))))))) (q (q (q (q (q (q (q (q (w 0x2e62413cbab05f5 0x2aac166482d8336 0xd8c47948318336 0xad4590483d86c2) (w 0x288c4184865856e 0x5c4db4831956a 0x21c64fc800d0026 0x19b43f28a230ae1)) (q (w 0x66c2ef8b8907c2 0x21e65c582cc90ef 0x222c44387c9108a 0x21f60cd85df0da2) (w 0x75c43fc6a10b55 0x223e11d86e6910b 0xe6c17248bf8c0e 0x238e34386c517be))) (q (q (w 0x3202493cabb1549 0x2a6a499c2870bbe 0x15cc2e6822508ee 0x9a41e749478ae2) (w 0x25de35e875d0e1e 0x193245fc8bf0dc5 0x1a426281f11662 0x211c2b849a5850a)) (q (w 0xb3433689ab8f8a 0x26be2ef819b10fa 0x24524d9c5430dd5 0xf241fb4b31820e) (w 0x2e662ee8a169713 0x310255fcabf0599 0xfe41f982950542 0x308e1e283f69757)))) (q (q (q (w 0x13d261bc5430dcd 0xd8c43b4c418816 0x19c44d748778506 0x324c180487d90fa) (w 0xd441f049af8d46 0x96c13380b09903 0x324e01b82e29917 0x8745afcb5f057a)) (q (w 0xfe41f98bd104b6 0x12fc3264bd19896 0x177c1f087e910de 0x19b43674c4b8506) (w 0x328e5118a2f0ae2 0x1122652c4bf0891 0x1ea40f84bbb9776 0x2eec5e5883f0ada))) (q (q (w 0x12fc037828316ba 0x32a611b8606994f 0x1b9c1718cab890e 0x32b633d86810dca) (w 0x1bac3738231155d 0x70c0e48b20955f 0x32c635e870e995f 0x6e25e8c38917a1)) (q (w 0xb8c1728037046e 0x32ce37586e70d0e 0x2d7e15e8b5f05c9 0x115a65ac1011719) (w 0x1bc265bc4b7097a 0x1a1c3744cb98d72 0x32f62f086449977 0x31c265fc0d5024d))))) (q (q (q (q (w 0x9443264cc1838e 0xbc40f742518aba 0x67415c8b209987 0xf82662c1ed05e6) (w 0x173c3234cc78506 0x6140f446478b9a 0x1ea46614185830e 0x330e41f855a830f)) (q (w 0x1dde09080050eed 0x29942ab4cc9808e 0x333661c81e89997 0x19e2667c69b1961) (w 0x7c40f782ef0ad6 0x23fc1e3891885df 0x334e1838bac99a3 0x21c266ac4870c0d))) (q (q (w 0x333c2558cd78a92 0xba2667c69b1802 0x1b9a66cc0cd0322 0x82c3ec4cdb8d82) (w 0x33640f8437786ee 0x33765978bfd024e 0x42c002c0050ee1 0x7c4080802501be)) (q (w 0x1dc63d48785024e 0x332266fc5270aad 0x49c0f780cf01aa 0x3332664c7a90f0a) (w 0xaec1838bad0322 0xe420e4ccd8d46 0x338e037818699c3 0x1b9a672c44110e5)))) (q (q (q (w 0x2a046678ce7890e 0x14cc4384ccf8d7a 0x1af454086e7090e 0x33ae1d8891499d3) (w 0x2c344ce4ced87be 0x20fc3f687a9199a 0x282425f89150ab6 0x33364e48b31130e)) (q (w 0x337441b886d04a1 0x333435e806f097e 0x94659889870576 0x1bc2666c0cf0ea1) (w 0x183c2c84895912a 0x15b43264cef8ac6 0x12fc22481f119e3 0x21bc4f18cf380de))) (q (q (w 0x1f9c3f48b2f15e2 0xd441c4899d07c2 0x19c4179425184a2 0x33de38e8cb099eb) (w 0x1bd267cc30705fd 0x42c65a4cfb876a 0x102c0668b34996b 0x12fc22481270aba)) (q (w 0x13c43754b3580de 0x8dc4d782ff07d2 0x3ec38981b9136e 0xc1c1728bad01d2) (w 0x26be1c486a30576 0x261a67eca410ef5 0x9bc4d78cff9662 0x267414288ab1392)))))) (q (q (q (q (q (w 0x9460f182510506 0x15ba4d7c4a709fd 0x10044d489b90bbe 0x1acc4264d0187f6) (w 0x1d3c3eb8372909b 0x158c0e7433b8676 0x1b3c2e9833a86e7 0xd420e433b8dae)) (q (w 0x5b43ebc4f5090a 0x1adc3694d0381f2 0x1c52683c35d1a0b 0x136c6814d098d36) (w 0x20ec59a4d0b870e 0x221c444878515e2 0x24dc164833b1116 0x9f413a89e30bbe))) (q (q (w 0x261a19dc4db0506 0x33c5c689530216 0x1acc5df81271412 0x1b3c68381e5033a) (w 0x20d43c28a2f1946 0x24dc19d8557107e 0x177c4e489b513ee 0x9d41288a0713c6)) (q (w 0xcee141899d04fa 0x14b447881791a15 0x22ac4ce833b0a46 0x281c4e482850506) (w 0x12fc5e5433b84a2 0x94450389e30bbe 0x12fc3ff4b358676 0x3e427a840b00de)))) (q (q (q (w 0x148c29688f109b6 0x281c2ef833b166a 0x94612889e31392 0xcee12282490de5) (w 0x49a3ffc71d1501 0xaec1984b35819a 0x7b2685c2eb05d2 0x34363d4805d008e)) (q (w 0x21663d688590be1 0x343e2e6822508e6 0x216611285cd10b1 0x9141218cf50675) (w 0xa343a787b899eb 0x344e11285f09a23 0x345615d830705c9 0x49a68bc7190eb9))) (q (q (w 0xfec5ce4d19804e 0x17442b84d1b87fa 0x175c1328b129a3b 0x6740f645d78316) (w 0x348611186d69a3f 0x1b3a691c3571a09 0x34962f5846f1782 0x15ca002c00501bd)) (q (w 0x342a1b9c1ed06e6 0x1242ca4d278322 0x9241218c709a53 0x34ae002875e98e3) (w 0x1d5268cc0631a31 0x7940ce8127017e 0x34b61c48d1483cb 0x15ca694c0471a51))))) (q (q (q (q (w 0x158c2b74d2f804e 0x34ce2598bc29a63 0x34d618383891759 0x14c20f2c10503c9) (w 0x1edc5c6882b019e 0x1a1c37340cf9786 0x1ed442f4d3785d2 0x1bc242fc5cd1a26)) (q (w 0x1bd2689c5d30b9e 0x266a69cc3a50d76 0x281269dc7190e3a 0x34ee69d89a10e62) (w 0x280c4cf87251415 0x11e42b74d3b9a76 0x34fe2b18d289a7b 0x102c6a0c4db09e9))) (q (q (w 0xf6c19c81729a87 0x4145c68bbf0746 0x177437143398eee 0x351e03784469a8b) (w 0x35262ad84910de1 0x1b4268ec5cd1a39 0xf6a6a5c5ed0446 0xaec67c4d4d874a)) (q (w 0x353e259844699f3 0x100a6a8c0bf0009 0xe8c0904d538072 0x1e5c3cd87ab0ef2) (w 0x158c36681cf07b6 0x34640f685730aea 0xe68e800300c6 0x35561ab83a307b5)))) (q (q (q (w 0x352a6abc4c10891 0x6e2421c5ed1086 0x33640934d598bf6 0x33663c2805d1a1a) (w 0x34826adc02503d9 0x18c0f84d21844a 0x11c6a84d5d833a 0x6160c281ef024e)) (q (w 0x7c26afc6a319f1 0x350a5fbc12717ee 0x19b46a44d43819a 0x7c40668d269ac3) (w 0x3e427a4d27824e 0xe7c37a4d6389b6 0x354e0c48d529acb 0x1ea46b3cd5d0309))) (q (q (w 0x1ea46934d698f0a 0x349e0f181230f0a 0x2a026b5c6bb0de5 0x35be1c98d6d8bf6) (w 0xc126b8c71914b1 0x21742f74d73837e 0x219c30f45ef8faa 0x35d63168b1290bb)) (q (w 0x2b3a6a6c3571a99 0x169a6bbc27104f2 0x35ba6bcc62903b6 0x4c4094d7b8e32) (w 0x35f64e28017001a 0xa6bfc3c507e1 0x9c413c80050322 0x48c6938cd91a16))))))) (q (q (q (q (q (q (w 0x1ea43f681e30592 0x49c05f87fd1446 0x2d2001c8050f0a 0x50c0078083014e) (w 0x8ac22c845d1156 0x12c4260820d0422 0x11240b581b9083a 0x342c00187130072)) (q (w 0x26d449b81e30246 0x261c15d899d13c6 0x3e40378d630816 0x2724291852d11e2) (w 0x156c58a84488007 0x35ce6b981ec962b 0x1f9c5fe8b2f03ca 0x9e454d89151aaa))) (q (q (w 0xf3412086a3126e 0x7964da89f708ae 0x1f9c5fe8b2f1acd 0x12cc58a4d8187c2) (w 0xaec4ce8a0903ca 0x102c2928529130e 0x14b4478806f1ac6 0x35320f2c9c90a46)) (q (w 0x290437a4d838fda 0xe946a68d858fc6 0x1acc58a84b31536 0x9046c0827903ca) (w 0x1bc0018351178a 0x14944788d630816 0xb24291852d0a52 0x27e44fb89371272)))) (q (q (q (w 0x26744e489e3136a 0x346405f80de8007 0x5140378bbb024e 0x1dcc41f87850592) (w 0x20d45178d231aee 0x79649b89f70aba 0x35741b4806f0309 0x1f741df418587c2)) (q (w 0x19942cb8304877f 0x1c542a488710996 0x136c34785670c4a 0x17742f58a9b091a) (w 0x1b5c35886b5073e 0x26d44fc8b1b07b6 0x28244c382bb0d46 0x22ac137883f0fda))) (q (q (w 0x28bc69182710502 0x27dc4f18557106a 0x37a2cbc279126e 0x48605f81210002) (w 0x37c0ce8d1906e5 0x49c05f8121020a 0x1e5c2cb836900de 0x35dc3d587730ef2)) (q (w 0x24dc164827104f2 0x94450089c913ee 0x288c41f87a90f0a 0x155c41a8a2f1a46) (w 0x1e143d4818513c6 0xb242ab883f0fda 0x7ba06fc9e3136a 0x2872090c3df15ee))))) (q (q (q (q (w 0x1fb45208ced07aa 0x155c58d883f1066 0x267400180df0d66 0x4ec06a81508007) (w 0x35dc35a87870ea2 0x42c0808d230da6 0x1fb43c68a2f141a 0x37e1b4883f106a)) (q (w 0x24dc2ae81e511e2 0x2e3209dc9b513ee 0x5461788bbf1a3e 0x6160e083a70241) (w 0xcfc0838101026d 0xe8415c83db0fc6 0x2b3a09bc3570d6e 0x35dc0c28d8106ce))) (q (q (w 0x1f5422b8789026e 0x102c0378b150966 0x149447880f91a82 0xb24291852d0a52) (w 0x4de4da89f7126e 0x67468c8a6d1019 0x40435a8b8d026a 0x1e1c25987d5020e)) (q (w 0x35dc06f8bbf1a4a 0x24dc13882790276 0x42c51189b513ee 0x28bc691883f0f0a) (w 0x37e09b8557106a 0x1fb406f8ce307bd 0x278c09b8557107e 0xe001899d1392)))) (q (q (q (w 0x1dc43ea8d4d1aed 0x2c5444c84b30fda 0x2a0a06fc06f1506 0x1fb41ed41359996) (w 0x1fb46408d26826f 0x79626d84fe8277 0x2b3a19fcb170ab9 0xf841d283af06ca)) (q (w 0x35d4667437387be 0x1c646b78abb1802 0x1a8c50389f91272 0x1dc66c283da8b2f) (w 0x1aec298877386aa 0x1eb454d8829074a 0x1e1e0df81ec8ef3 0x20145f087a91ae5))) (q (q (w 0x64401c84450372 0x3e46b182e90816 0x1de429388f1072a 0x107c58c84710966) (w 0x27dc49b81e309fe 0xaec3518a07136a 0x148c50085971412 0x136c4ce827904e2)) (q (w 0x1e1459a8d40901b 0x156c58a883f0816 0xba422c8ce0941b 0xe5407c8d630a9e) (w 0x1de428a852711e2 0x203450684710966 0x26d44fb89370aa2 0x9e429182bb140e)))))) (q (q (q (q (q (w 0x28042cb8a0904e2 0x33a3bcc99d00de 0x49c6ae81ef008e 0xdcc3f38bfd165e) (w 0x1eb43ea88290a62 0xec45f7437380de 0x23c41ca891519ba 0x27dc49b83730a4e)) (q (w 0x1bc4f18a07136a 0x20fc2ad84710966 0xaec03787790276 0x267450085971412) (w 0x1da424b809c8ef3 0x104402487470672 0x1e443f68bbb067e 0x20fc3c28127017e))) (q (q (w 0x2a6a19cc06f0aae 0x4b440444979a72 0xec43898a2102d6 0xe542a1891505d2) (w 0x27b23b4c6b91482 0x11140ed856b0b2a 0x343466c80491626 0xec41828777037e)) (q (w 0x27e449b8939073e 0xaec4e486a3136a 0x1e1409380bf130e 0x51c404456b80de) (w 0x3542b58a2107b6 0x49c5208ac50fda 0x51e35c806f0f0a 0x125c0a3876911e1)))) (q (q (q (w 0x33419c84b30972 0x49c140827104f2 0x1e1409d8a4115e2 0x155c41f8833106e) (w 0xaec2cb8a090ef2 0x27dc49b81e3130e 0x94450089c9136a 0x278c0018a07133a)) (q (w 0x49a001cb3100de 0x290437b413b97fe 0x94663683de828f 0xce62a2853710e1) (w 0x327a2b5c6c10dd1 0x7ba2cbc7250786 0x19b436a47698ea6 0x89411082230ae2))) (q (q (w 0x33fa36aca2f1446 0xf0c647477992a6 0x203639282a3052e 0x2822536c4310b5d) (w 0x11123bcc0030ef2 0x3e468a4b178822 0x14b44788b35870e 0xc040c8878697df)) (q (w 0x1ea409380cd05d6 0x2c6c41f83510f0a 0xaec1838bef0aae 0x5e445547878d46) (w 0x28341c38d030982 0x148c29688f109b6 0x94c1d9815097df 0x1bc450e81010bda))))) (q (q (q (q (w 0x28bc520810b0d9e 0x20fc41a88330f52 0x1e1c4c38bef0aae 0x26d44fb89370d66) (w 0x1bc4f180031392 0x14fc43841518ef2 0x1e9461c81ec8ef3 0x3340c881270f02)) (q (w 0xaec1838d2d1a6a 0x71c0f647878d46 0x281c3c38cfe97df 0xc4e4806f02a2) (w 0x54611285708007 0x8723c3c60d0de1 0x1b042d585a504ca 0x1bac37385fb0d06))) (q (q (w 0x31b604580b697ff 0x2872647c6c10dc9 0x140c0014ccb9996 0x30be6178126999f) (w 0xc345d68bdb0371 0x337631485ac99b3 0x2c4c670c5fb0dc9 0x102c2224ce3843a)) (q (w 0x34363598b1a99db 0x1b246308be119b1 0x34560098d5298c3 0x2bd268cc7d310ad) (w 0xf6a57ac52d06d2 0x9c40c24b6f96de 0x1ea46bb82ee830b 0x226444886770572)))) (q (q (q (w 0x2f0c35c8ac90f9a 0x32d43a88be70966 0x42c0808411081a 0x65c66242b98756) (w 0x1f4c3d48a230ae6 0x1f3444c88910cea 0x88c54d42ef8dea 0x1aec35c8aef17c6)) (q (w 0x12cc25c82ef0ce2 0x40408582b917ce 0x34aa177c1850756 0xf6c080812709ce) (w 0x225c3f687851076 0x12cc58c47cd9132 0x2b2437b8bc3092a 0x10442068cb50f9a))) (q (q (w 0x337c1bb47cd8756 0x225c19a883b1536 0x183431486f7043a 0x9bc33586690bf6) (w 0xdde1ed83df0446 0x155a0a3c1471065 0x1da42ca4aef94e6 0x2a023b4c563038e)) (q (w 0x30e40904be38e2e 0x33162ef864c97cf 0x2cbc578886f19e5 0xf7a679c7e70fd2) (w 0x148c2ab4d1f830e 0x20fc3f68d1e9a47 0x155a68fc2830ab6 0xa5c10e4d278a5a)))))))) (q (q (q (q (q (q (q (w 0x6241714d2b8546 0x35bc1e14d39831a 0x49c181855a9a9b 0x626aec0cd0607) (w 0xbaa6b9c0f901f6 0xab41fc4d75870e 0x4d635981349b03 0x1562625c3691895)) (q (w 0x1ad43674559978e 0x361e52b83e0978f 0x159a6b9c0e91ae5 0x324c17245678bb2) (w 0x324e13486368bb3 0x30c26c4cce717c5 0x29943784c3186a2 0x36363078d8b8aae))) (q (q (w 0x241a6c7c6b30de1 0x2440b64d91820e 0x3656316870c9b27 0x365e2fc853f147d) (w 0x10dc6cccd9112f1 0x366e66780030e3e 0x25e4326818710e9 0x1aac4e58a1b0bbe)) (q (w 0x36761cf86910e2e 0x367421b8d1f12f1 0x12fc1418cf307be 0x263c0018d9b138e) (w 0x366e66789bf00de 0x21d450d818712f1 0x177c1ef864d073e 0x272c25f828319e6)))) (q (q (q (w 0x1c7c38b86a9138e 0x2c6a0c3c69100de 0x14b41b486a98d62 0xaec5ef89269b3b) (w 0x36743474d9f861a 0x367c07c84eb11ca 0x1a444c7892b138a 0xc66782bb1396)) (q (w 0xc2db85671b32 0x33626cecccf1b36 0x36646cfc30d191a 0x27140f18d9d1ade) (w 0x263c6cd81871256 0x35be0018ccf137e 0x312c3268d6910e9 0xa0c25f806f0bbe))) (q (q (w 0x312c52c89ca9897 0x33cc29183e106a2 0x35bc4e38283194e 0xc1648d9b030e) (w 0x333c4df898f1346 0xc3434b8c60830f 0x3e45e282e49897 0x329e0f18c4a98c3)) (q (w 0x37a6b4c1870006 0x14a435983ab15ea 0x1f3206fc1350a4a 0x25e406f82b9038a) (w 0x268c49482c91ad2 0x27344df806f1386 0x37e667898f030e 0x125c2ab827906e5))))) (q (q (q (q (w 0x1fac520883b1592 0x12cc25c83770fc6 0x27043e68b150962 0x271417781c7038a) (w 0x270c4d189291256 0x26fc03781851396 0x1ca421b89790756 0xc16480df1396)) (q (w 0x333c4c78187139a 0x25e40c38ca681bf 0xbba09ac003199e 0x16dc4e08135038e) (w 0x268c494800301be 0x27344df806f1386 0x37e667898f030e 0x1e143d48cc91acd))) (q (q (w 0xf7c1d583b11986 0x271c25f828319e6 0x1bc0c389cd01be 0x26fc4d189290592) (w 0x2fb206fcccf131e 0x32346cf86e5046e 0x4d618687170d7a 0xba20c2c3b104a1)) (q (w 0x332a0c3c7130d1a 0x273450d81c5873e 0x14b418f869712a6 0xc06f8b3511ca) (w 0x356417142b9999e 0x19ec34086e50bb2 0x34b42788cb285df 0xae44e5872d0712)))) (q (q (q (w 0xc06f831f03c6 0x128431c4003999e 0x333c0018d9881bf 0xae60358d568007) (w 0x15ba1b9cc7107bd 0x10721bbc40d0bd6 0xfec22145eb8906 0x18842c847cd87fa)) (q (w 0xe9c0e582f2938b 0x1244247859085e7 0xac05b4a1b8ab6 0x77c2d34c718172) (w 0x77e34886ed0b4a 0x28d2653c3630da1 0x13042ad4cc98a5a 0x33ce2c084f4999f))) (q (q (w 0x2dc05c802b012d 0x355e0df82fa8057 0x291e30786b3148d 0x1b8a6acc69d1801) (w 0x34ac6114d678be6 0x308e61e837d192e 0x291261ec6a118b9 0x18944064a458a46)) (q (w 0x109458c4c5d8d32 0xfc432987fe9ad3 0x35be600862d192e 0x2c6a405c6b31015) (w 0x1c746004d9b8cde 0x308e3988c229b3b 0x16426cfc4c50c99 0x1bda6d0c6110846)))))) (q (q (q (q (q (w 0x15643254da38c1e 0xbbe1778cac9b4b 0x6e25a8cb510dad 0x36a61738da797be) (w 0x13d26d5c6010dd1 0x307c5074dad89ba 0x17dc0d98584983f 0x36c634986ae9b5f)) (q (w 0x1aba6d9c4b10171 0x36de3498db58b6e 0x30e2d280c30b4d 0x1aba6dcc5650b09) (w 0x36f638f8dbb8b7a 0x36fe2d985650b05 0x2faa633c26918cd 0x1ca46dd4dc183ba))) (q (q (w 0x1c5c64686e69b87 0x35346b74dc58d7a 0x18cc64d8c429a9b 0x150c52a4dc783b6) (w 0x2cec2ab4dc9871e 0x148c6e5c6b11677 0x15940614dcd8dca 0x1aba6e7c6930b66)) (q (w 0xfc26e8c6930b66 0x12644034dd38462 0x290451486150842 0x201e53585908933) (w 0x29462f98a511b85 0x99c0dc802d0169 0x37563488cb0805b 0x2aca6ebc7230e1d)))) (q (q (q (w 0x111a6eccbad0782 0x158c2b84ddb8ff6 0x2d7451886d69bbb 0xf826efc5290bca) (w 0x37861b38d219a42 0x354a6f1c5650d1d 0x13d417582e5057e 0x379e28788bc9bcb)) (q (w 0x1c2a53ec72d14f9 0x2ce26f4c6990c4a 0x6da200c40107f6 0xe3c3754deb846e) (w 0x37be1c786e69bdb 0x1b926f8c5430dd1 0x180435e8df3871a 0x6963ca81a49beb))) (q (q (w 0x379a6fbc5031345 0xc7c1724de7821e 0x375638b8dd49bf3 0x2a0a6fdc50f1369) (w 0x147c0a14dfd8d66 0x37fe2f985848a3f 0x1912700c06f1631 0x6da701c56f144a)) (q (w 0x379c4d14e058c06 0x110c5ea8d009bcf 0x379a680c3fb07fa 0x16124bac9750a06) (w 0x324c3874de785ba 0xb3a649c6910e16 0x17746f84e078566 0x25d64ba89b49c13))))) (q (q (q (q (w 0x1982647c5f3191d 0x96c3334e0b8c4a 0x383e2b285869c1b 0x192a708c6850dc5) (w 0x1822709c2870986 0x2bc43f34e158476 0x3866141864a9c2f 0x12fc5078a2b0f99)) (q (w 0x2bc422147cd87fe 0x387653386f69c37 0x2ea582c1c71609 0xc7c3574e1f8122) (w 0x388e0f185c89c43 0xc12712c36115d9 0xb0c1804e27873e 0x161c6f585829c53))) (q (q (w 0x38b63f683e09c57 0x2a4a717cab10609 0x1a8c1824e318e5e 0x17cc38c86e29c67) (w 0x1ca43574e358d7a 0x38e61e382fa9c6f 0x153a71dc1d70601 0xff427c4e3d88ba)) (q (w 0xac41674e3f87fe 0x390e0798d2c9c83 0x38da6e9cdd31501 0x1e640e74e458b6e) (w 0x392611a81b69c8f 0x4fe272813f0195 0x392e18481af1425 0x2a2a726c36307b5)))) (q (q (q (w 0xa4c3314a8b851e 0x393e3758b0f0c52 0x39460e982930409 0x1692729c6a105f9) (w 0x1a8459f4e558d32 0xecc1db8a9a9caf 0x396e01c81b69cb3 0x161472ec5830466)) (q (w 0x2a4c37186831cbf 0x732730c7290be6 0x398e2c88595049e 0xb9a732c5651109) (w 0x399e15d830d01f2 0x39a61c787310dd5 0x15ae10e8b0f0ad5 0x3400980171049))) (q (q (w 0x3a43ab48cb9196 0x2aec6ac475789be 0x8ec1a0821c9ab3 0x23ba735c6e70dc6) (w 0xb1a736c0d70a86 0xb3a16cc0c705b2 0xdbc572486590ca 0x3bc5ef4ae58d66)) (q (w 0x39c630185889cdf 0x18da732c5b51cc9 0x15c2135c26b095e 0xda458d4e738bbe) (w 0x140c4944e758a5a 0x39de62284f49253 0x3002610c1db1841 0x164a73cc6250d32))))))) (q (q (q (q (q (q (w 0x1c7c3574c95992a 0x2f7273ec5c31cf7 0x1c8c7104e7f8d66 0x3a0e25f864a9d03) (w 0x2c62742c52d0ab9 0x74c66e4e878982 0x169c2538c0c99bb 0x3a2e28789369d13)) (q (w 0x3a2c458810911ed 0x23de31281de9163 0x2b0a745c7c90599 0x8f43034ac386a2) (w 0x13bc6df4e8d8912 0x3a4634284f49d1f 0xf6a749c62d192d 0x11c42984e958762))) (q (q (w 0x123c33784f89d2f 0x1a846104e999a92 0x3a6e258855a9843 0x3a7634e83c71b39) (w 0x23da6dac71f1b69 0x22c449448f78b6e 0x24a60be83f89163 0x198c33584a10c75)) (q (w 0x3a7e2fd86ea8c77 0x198a750c38f156d 0x1ac43874ea384de 0x3a9e02d8b189d4b) (w 0x2f725d3c60d174d 0x22c449b4ea995a6 0x22f66fd88bc9163 0x39e249bc71d1be9)))) (q (q (q (w 0x1a447404df58e32 0x36d634c8db49bf7 0x22f273cc7311d41 0x1a4c0614d1b9a36) (w 0x375e3488dd68187 0x3942528c72914a1 0x16e466e4e518b72 0x238e35e88e299bb)) (q (w 0x3622687c6431a1d 0xc1c62d4d898d7a 0x37161868dc498b7 0x210a6e3c6a11b8d) (w 0x1c946a648438442 0x35be38e8d6e9a9b 0x21a727c5b91c9d 0x1342042c085000e))) (q (q (w 0x16b2043c4d308b2 0x36f2268c5a90cfa 0x1c5c6c444d38d22 0x16b61e68dc68b53) (w 0x34926c4c5bd1cc1 0x12d424c4d2588e2 0x36f60d38d348933 0x33326e3c5631671)) (q (w 0x33ca666c8b101aa 0x1b9c3758d370d0a 0x33ce07c83950a86 0x17aa68ac0171a29) (w 0x1bac34284f50072 0x3e41ca8aad1a6e 0x1bc58e4aad8a86 0x34de746816c963b))))) (q (q (q (q (w 0x34a45904e618dd6 0xb341228337017e 0x1f2458181e905a2 0x71c15987d30f52) (w 0x88c1664b219162 0x1ea43e48b2103d2 0xb42590c1c70566 0xacc3e48b21003a)) (q (w 0x15ca590c2ed12ea 0x173c590884b087a 0x71c2ca81ed1982 0x684168443d8ac6) (w 0x72402e81ec9643 0x1a5c18b86ae9983 0x17ec152866a9d03 0x220e3d988829d43))) (q (q (w 0x3aae65984f105c9 0x3ab628788831175 0x2d42757c5c31d01 0x1642758c4bf0bbe) (w 0x3ace2b18591884a 0x3ad635e869d0d1d 0x3ade2fd83930dd5 0x177c5ae8ca31069)) (q (w 0x1a6c27084fe9d73 0x3cc6d38c2c89c3 0x3aee2968d0c9b4f 0x2d4275ec41d09e9) (w 0x3afe25f85df0a5a 0x2722760c50f13f1 0x3b0e48a89870236 0x3b1e2878ec58a0a)))) (q (q (q (w 0x1d72764c3c51571 0x93c3254ecb8e2e 0x288c4164ecd8486 0x3b465338bdc9d9f) (w 0x15c423b85e31535 0x222a769c8b10ae6 0x1a2427a4c7b98f6 0x156c23885568d13)) (q (w 0x2e864588ba09dab 0x305a097c8b1025d 0x22c46574c179162 0x251e4588946995f) (w 0x1d1a3a1c8b10e85 0x22c43aa47479162 0x2e364588b8c8eab 0x2b3a3a8c8b10ea1))) (q (q (w 0x22c43da4acf9162 0x2efe4588bbe8f6b 0x1eaa3a7c8b10e9d 0x22c410547ab9162) (w 0x1dde45887768417 0x2a6a24bc8b1092d 0x22c46bb4a9b9162 0x34464588d109aef)) (q (w 0x12067c8b1019d 0x22c46a840059162 0x217e458885e9aa3 0x1dd265ac8b11969) (w 0x22c472c47759162 0x219645888649cb3 0x2a6a458c51b0a99 0x14144e44ed78966)))))) (q (q (q (q (q (w 0x143c4604ed9919e 0x3b7676c8edb8a06 0x233276fc69312fd 0x1ca47574ee18a1e) (w 0x38407589b69dc7 0xec45fa8b5a81c3 0x1ede3db882a9dcb 0x29e4166482b9d2e)) (q (w 0x5cc02287549dcf 0x52606d814901a6 0x3a5a022c04502e5 0x115c3d688290292) (w 0x155c2ad8ed50922 0x20ec3f1878f0b9e 0xf6c4da81498fd6 0xec45648a1d0dee))) (q (q (w 0x1d4456744919dca 0x187c5c688628f1f 0x283c27c8495084e 0x234434b8e369d2f) (w 0x38fc6fb4ee99172 0xf6c3f181491452 0x28745648ee50922 0xc020a4c3b10dee)) (q (w 0x66c4a444919472 0x10ec2ca4df7937e 0x224451185630ae6 0x22622cac89310a2) (w 0xec40a48137826e 0x15c423b85f08293 0x17c60cd85631b8e 0x3252772c14302d5)))) (q (q (q (w 0x262a64ac5630c1e 0x3bae74086af0d22 0x7365df87990399 0x2b52765c6911d95) (w 0x1a4c4f84ad5897e 0x1d5422b4eed8d22 0xf841d08d769ddf 0x10842214ef187b6)) (q (w 0x5e41fa4ef38966 0x3bde1e38afc9deb 0x367277cc19b05a1 0x1a1c3714e939d26) (w 0x21ee43d88cc9df7 0x3bf611e823b02d9 0x13445d9c18b1765 0x305660a856e9dff))) (q (q (w 0x14ba780c30b18d5 0x47a297c7ad1052 0x85c1cc411f8e8e 0xc245d64f03841a) (w 0x3c1e124861e9e0b 0xbec17f81d11691 0x31925a4c3170d2e 0x1c52784c0ef0616)) (q (w 0x1a8471d4f0b9576 0x3c3607d84f49c77 0x1532787c1bf1869 0x1446064f118a16) (w 0x3c560cd81f09e27 0x2c0a78bc4eb0d1d 0x1acc51d4f19838e 0x4242818d7c9477))))) (q (q (q (q (w 0x11a4232845f1222 0x11942348ec11196 0x302222fc9f908be 0x179c54d44658322) (w 0x3a0c25f855888d3 0x1c8c348870c8ab3 0x27e6076812a9223 0x1c32604c4250885)) (q (w 0x1a841824ec18d32 0x161472d85829e37 0x19e626c86789e3b 0x367278fc41b0b11) (w 0xc2c6164d9d8d32 0xc2c6d34f218576 0x29cc5a74da78576 0xd4c1af87b49e47))) (q (q (w 0x29045108a0e9e4b 0x29e41ec4f279452 0xad415b8cae94f3 0x7c422087a69e53) (w 0x48603781209e57 0x2a6a796c1990599 0x186c5df4f2f86ce 0x307e2128c1e9e63)) (q (w 0x68e0d18795177d 0x7c23cac68105c5 0x2b1460f4f3380de 0x1ed44334f359452) (w 0x3ce602b84389e6f 0x2a6a79dc1910599 0xb2c1f04f3d8c26 0x3d062918b569e7f)))) (q (q (q (w 0x20cc3368ac50b21 0x183c25f855b1da2 0x3d163a8879a9e87 0xb527a3c1031cc6) (w 0x19cc2c84f498322 0x2c1c4288f4b941e 0x1dd27a6cd8f1126 0x16427a7ca0f09ae)) (q (w 0x2f542214f51951e 0x2bbc1f04bd58ade 0x178c2f08a9a95df 0x3d5609d83e09ea7) (w 0x16427abcb0b17b9 0x3d5c449867310a2 0x3d5e212860f17ba 0x7c27acc19b0599))) (q (q (w 0x2d7257bc3e115ee 0x3945ae4f5b9076 0x3d7602a843881cb 0x39ce2b1819b1ce5) (w 0x3bba7afc037036d 0xad41664f6181a2 0x3d9630c86f09ec7 0x1e3a7b3c0271aa1)) (q (w 0x135c27c4f699086 0x35dc1f04f6b884a 0x65c13c81f09edb 0x112423a855c9edf) (w 0x34f42ae4f718972 0x1eea69ec4b9081a 0xa2c032805f0e8e 0x3dce1d28d6a8f77)))))))))) (q (q (q (q (w 0x2e327bac06f0891 0x149465b4f7789b2 0x1d527bcc5570ab6 0x1b427bdc103021a) (w 0x2a6c7bec6b706b6 0x3e0630b8bbe9eff 0x19127c1c27f07b1 0x1e5a7c2c64b044a)) (q (w 0xe945674f878f56 0xd40b64f89875e 0x3e3633685929f17 0x2e327c7c60f17ba) (w 0x1dbc06e4f91823a 0x94c2c94f938e86 0x8a4326424b8496 0x3e56291855c8453))) (q (q (w 0x363a7cbc11d0ea9 0x1b427ccc4f9092a 0x254c46f4f9b8bda 0x33e27cec8f511ba) (w 0x90c0e74f9f8d42 0x1b427d0c1ed03e2 0x19144f94fa38d6e 0x3e9e0bd89089f4b)) (q (w 0xc04350869d13e1 0xdd410587d89f53 0x1f66210845686eb 0x3eae1af819f05a9) (w 0x38e27cdc3671f35 0x391c5df4fad8622 0x3ec61e382fe9f5f 0x31dc6d14fb38622)))) (q (q (q (w 0x32243264c779f1e 0x3ed60ee85aa9913 0x2d163738b4507e5 0x19ec3588d6505fd) (w 0xf140c5821c9f6f 0x117c17f83010782 0x356e00e8d5a9f73 0x3eee00e802503e1)) (q (w 0x19127dec7971f41 0x2efa24ac48f092a 0xd7c16a427384e6 0x1aec67d4fbf8326) (w 0x3f0635c845699f7 0xcde35d83370de9 0xc127d9c69d1f65 0xe3c4b94fc38d3a))) (w 0x9d45df4fc591ba 0x9ec1394fc784fa 0x4e7 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(2,19949194611137382822494212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(21,515044718053547161499015979150),(22,20828717869472982687118714755260691850276870693004),(34,1288063580369010695),(41,13825794191),(66,92369178460297),(67,131956429430928),(97,9187550532977523703905),(103,168797668150216573936684183442075429158916),(111,1144046262788169902),(112,1116979029519540358),(114,4169401060401426366472),(122,1261037034399662085),(143,19949268407122526182883332),(144,2398355979150169522201),(151,2150128559605231334346751075393563),(154,5172640921855320734684142732902562),(155,210560839303228),(157,176473294143496),(159,986386185466314899),(163,194072326029374),(164,4685909879624235917343),(167,29319845686868234897358860),(168,13134536697922923634724),(194,572017630178050079),(195,68916557090809215412502669),(209,262460819671553603842240454660),(210,14647165178680061501444),(219,810742502202318980),(220,1026915284316102788),(221,1026919682362613892),(222,1026919682631049348),(226,860257356205531228),(230,262460819745340580137078677510),(231,10847144912193109417990),(239,9408961004756541432034),(240,1035923583082487942),(242,135254830145734),(243,11843025890646184722440),(249,819747496996962329),(251,176478126571600),(261,1806001728584532012),(265,633898146676441616215547707565),(268,10920927384338228887560),(276,13577312588992682000429),(293,1612345298024652847),(294,1396146124410445839),(296,572017630178164784),(299,128452426897000134244352014),(300,9445602261634725044384),(309,131957436235919),(313,14610298719827592028177),(343,8855301943827497287845),(348,1477234008655077393),(355,837769598330101906),(363,138552827412505),(364,837771247731761301),(375,633901773785923822537653264552),(377,11437445232199360462895),(381,104465954168998),(385,436893145997934600),(400,101715093651496),(402,1121498015665127448),(406,1008923970718064665),(411,210015244230715),(412,1139547059999326365),(413,1720444884831576111),(415,436899746759098376),(422,1108009767241474203),(441,108210667235642776568184879),(442,307041168638452088749129302044),(443,1603350193599430733),(444,8633945525140149616802),(462,1135011022027219100),(479,120897230824728158263427102),(481,9408893426020367302818),(491,1135007169977704473),(512,1603336997177827369),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,124804368744580),(521,1459221259950268420),(526,125358017388676),(535,12027736550504854511622),(539,1153058409375260853),(540,126457663250566),(542,886454532439467932373360123940),(544,28790497360),(555,15053020595190753755202),(557,923326993851793540),(559,235),(560,932334193106534532),(562,1062975421307985957),(563,986377388634980484),(564,20771479616327491572077834781940203566),(565,119860593524899),(584,74357719601440899483492518),(586,1657386792527716423),(587,63473212927219888730776961222961381420),(588,1860056472676393039),(589,15495760461860801396750),(594,131947905556510),(616,1071984270166769830),(617,1148554810352246968),(624,1148539965468762310),(627,1585320399242240021),(652,15827855904980976943130),(655,122608030015634),(663,262472305979671133941301526556),(684,508967237542707248),(691,15436906723),(693,626468995135826796303411855517),(712,1612349146651181143),(714,14130669886753909030948),(715,631423777865834847792350462114),(720,594278926303732231058777817224),(724,1148557009912176828),(726,77380661335251488196714671),(746,1135037413527748780),(747,1139542110049312935),(748,846777897163571333),(749,1144052860663316666),(757,130307430326404),(759,2271899778577775274351287710793772),(760,7383678546518012167724833513504809),(771,1080994217999302828),(772,1135039063399170220),(773,1144045712428294318),(783,13503521126143398363182),(784,13503584177088541343790),(785,13503584176538181550126),(795,1080995317645164718),(796,1144046262788145326),(797,633902075796053850299794063534),(803,202317723689008),(828,15385134050510213890067),(836,124809335308436),(852,1130472232457044028),(867,9076816018191502762162),(868,136901949841589),(874,15385147562958698979373),(876,1044961022799282309),(904,1153061708313116862),(905,125355601207437),(912,1008889885857865783),(929,1751936540138848260),(930,1126035161940942995),(931,1769950938648330244),(932,1441221704109449264),(933,92364815532057),(934,1135024766056366105),(935,1751958533056086060),(936,1823994134176776196),(937,2941225),(938,1842008532686258180),(939,12147966099),(940,76473745654672370307825840),(941,62128917102600),(942,9445881522749001547998),(943,153934379556884),(944,1445717610041311280),(945,10920927384338228887577),(948,31133566412661804285370376),(949,3318031),(950,3547409),(952,572024227247931452),(953,4686022469615054446621),(954,262470492369526738817313349636),(955,25994340335143130677428228),(956,1139547059999424718),(959,138546787311641),(961,3514649),(962,3547417),(963,210022760964218),(964,3350811),(965,945882303675257345175426809886),(966,3547421),(967,262463237744553761983627837444),(968,3547423),(969,228702781145136),(970,1112492474403037348),(972,3252519),(974,3350823),(977,2398355985748044693540),(978,3481897),(980,3547433),(981,1769972931565568044),(982,14352044320389790793794),(983,1720444885033033759),(984,14499618272979467206722),(985,105558955261977),(986,1842030525603495980),(987,12876304794493026664514),(989,18610530701354691351287750754771795977),(990,3350833),(992,15385147558008749203476),(993,62870636653085369849487502),(996,3547445),(997,1144051203005931545),(998,508963389251969091),(1001,3547447),(1002,14942340130748496445506),(1003,1026941675413602445),(1004,123314344715807602564980802),(1008,756685010740740136),(1014,3547457),(1015,3252549),(1017,3252551),(1019,3318087),(1020,3318109),(1023,1148557009039663292),(1024,3481929),(1025,1711436584052031539),(1027,1544795152240623686),(1028,15237560094622271291418),(1029,572025878662783005),(1030,631423777865852868787929751714),(1031,1026900988382969956),(1032,1080944183911415920),(1033,963850593599782998),(1034,819735405523927094),(1035,14020088513050473963612),(1037,4612235516962065317968),(1039,3514711),(1041,1035908187637710950),(1042,684627416702812184),(1043,8634116662475946909868),(1045,2515281262251981717995589676318748),(1046,107605761626495690282967060),(1048,15385039458423552778281),(1053,3514721),(1054,1134992872366907445),(1057,14021128846212858257453),(1058,3449189),(1059,3481957),(1062,14020097521898996146236),(1064,3449191),(1065,3481959),(1068,307042983687519092713074475057),(1070,15053047628335000698926),(1071,307042983687456031321362907180),(1074,51177427936563469212387987540404125700),(1079,3481969),(1080,136354073264332),(1083,4612194980714980483113),(1084,107605761626495690752827428),(1085,1080947483116970008),(1086,4612194980714644938793),(1087,8560329705973257527462),(1089,136902083084313),(1090,8560329705973257527465),(1094,3137893),(1095,9445872513899875238061),(1098,233104988913774),(1112,1008928926910300366),(1118,548888),(1119,77380587633869427754893516),(1125,981897982155882520),(1137,77078282130749907755303060),(1147,1148554810352263394),(1154,80273342496798),(1160,9408965514403885097150),(1165,13023964316573926596628),(1171,77077654905422054654574754),(1172,77378373745326615895941265),(1177,13577366650332836798481),(1179,1148557008569901229),(1187,59152694578462176571797440854736879652),(1193,140200686051509),(1210,1491011),(1211,633902378470275642222282490038),(1217,4686036006805437022256),(1228,14020088513050473570349),(1234,34156139337704901708029969),(1237,1391671665264181284),(1239,9076874566636261753039),(1241,1153060608666992797),(1243,136349240836228),(1250,7424248318089935559899494610419758),(1260,1157562001754161216),(1274,188572754477136),(1276,828750302903738504),(1279,11806425149670295044113),(1286,8117535719683770228744),(1287,188023401275474),(1288,1540287703248683087),(1289,828762948898160788),(1290,139104865722396),(1291,76473782579684604398510133),(1292,18858385500),(1293,13209454080476299665487),(1294,210015244755006),(1295,1441187618913329169),(1296,210015244410942),(1297,3416421),(1298,3023205),(1299,7121289988699581522068),(1300,3383639),(1301,2810185),(1302,3383607),(1303,3416445),(1304,3121505),(1305,98961885397017),(1306,563017030879158364),(1307,563017030409396301),(1308,1071984270166614182),(1309,14093884498193834369086),(1310,66498963579883003948712076),(1311,1153061709319864540),(1312,3383679),(1313,3137917),(1314,995365345026359356),(1315,38388006967749042118557776),(1316,11363568183911840456729),(1317,101715093749800),(1318,1148557009912430812),(1319,1157564209166024768),(1320,9335174030110769250488),(1321,1612349146651205702),(1322,1148557007965921468),(1323,3121473),(1324,1153061709319733436),(1325,1157565308677881920),(1326,1157562001888608320),(1327,2271904730338006202848682145497134),(1328,1148557007965921461),(1329,2892119),(1330,3137889),(1331,25703489616),(1332,141295700901952),(1333,2941271),(1334,74357719596934553157623974),(1335,226505905635408),(1336,436899747228958790),(1337,2892097),(1338,21542740048),(1339,3579028674008131797040),(1340,1391648023146627120),(1341,101709120864280),(1342,9335178538107838931125),(1343,2892085),(1344,1153061709319864508),(1345,1720444884831707191),(1346,3137857),(1347,1148557008301686972),(1348,84122639171612),(1349,8633945523490613698722),(1350,4686022496006420422697),(1351,3023207),(1352,136349710721076),(1353,9445872508951536042172),(1354,1153060608666992819),(1355,170978420703280),(1356,27649646672),(1357,262470492037476332793191841836),(1358,9408924976506190790818),(1359,103366442524819),(1360,896315842521899142),(1361,1153060609606778941),(1362,1148522370933645490),(1363,14094852773211485552702),(1364,1107989974287310995),(1365,1603336997244919844),(1366,1153060608130064541),(1367,633901773306272447823716139170),(1368,175934678769712),(1369,1053947328648847525),(1370,3416373),(1371,9445872508949925167261),(1372,855785096552505513),(1373,9408893424920318804130),(1374,210560839303216),(1375,2398346974700297912356),(1376,1148557009912398008),(1377,1153060607592603709),(1378,3383655),(1379,2941285),(1380,210015244476478),(1381,116010826260646),(1382,1148519072331612326),(1383,1819512527466643500),(1384,7084252354570109820981),(1385,3137895),(1386,4685981961959768571952),(1387,1144046262788087982),(1388,77380144857964063808397509),(1389,77380587593332631719485609),(1390,968375087236792486),(1391,77380587377133459179020441),(1392,1607853794636169276),(1393,34155880939183128199897108),(1394,14020097521897922011165),(1395,4686036011753104982076),(1396,623979815286658158755778363540),(1397,11437553318590417354790),(1398,226503757905980),(1399,436899745752383536),(1400,3449161),(1401,83568722632728),(1402,4612235510912603635741),(1403,2398346971950914764808),(1404,163281839292464),(1405,1108009767845454002),(1406,100065759387672),(1407,828761849185075261),(1408,172882053839387668386208036979474164097087),(1409,1396149973036736550),(1410,38387195193895315315286057),(1411,3449175),(1412,3137879),(1413,210562315862086),(1414,1441221704109391903),(1415,9335106447525364908189),(1416,1878069772278267964),(1417,9335106447525834768546),(1418,53331683213320),(1419,1477236207812411397),(1420,53331683229704),(1421,563017030140919868),(1422,83572547723273),(1423,4612235510914415722556),(1424,11363649242107861958661),(1425,27649777761),(1426,623994323983129723818510745796),(1427,1855551774141546556),(1428,623994323983129723818510745733),(1429,1008923976489762841),(1430,22079610960),(1431,3449129),(1432,16643448857),(1433,1008923976490221664),(1434,106115154485405),(1435,1387141674270367780),(1436,13134536697924198768681),(1437,572024229395660862),(1438,4686022487208448499743),(1439,9224480046622017282231),(1440,235851754471504),(1441,27918082140),(1442,7748514370367727743964420370595967),(1443,10920927384338698674214),(1444,75264266203021708254060706),(1445,11437553318590417379366),(1446,1720444884831707167),(1447,23623245921),(1448,4612172460519632535612),(1449,5192893616363044901254203937390749),(1450,194068164886588),(1451,436899745752399932),(1452,136905304703072),(1453,2398355985748044693524),(1454,193521630584924),(1455,8412562077158187901096),(1456,131955757547545),(1457,9445818464106941382829),(1458,193521630584849),(1459,1657454962584436784),(1460,5192920853161189796119410466488524),(1461,1661854653530554376),(1462,1148555905367113890),(1463,4612235516959917588540),(1464,4612235516959917514800),(1465,864791189852258329),(1466,12214525977),(1467,1080963973643952153),(1468,3514697),(1469,2695465),(1470,131948912238617),(1471,123151745474585),(1472,34155733387751284634075144),(1473,139646433157145),(1474,1144014369366663193),(1475,123159664394265),(1476,77380661164109754017374368),(1477,1603340847750209572),(1478,1787965337157812228),(1479,228700096462856),(1480,9445602263833815408807),(1481,436899743067701256),(1482,9261251928781256556691),(1483,5192920853161189796119410466226348),(1484,76473782579614785410146357),(1485,9445818464106941358256),(1486,1477219165248233497),(1487,163279154610184),(1488,7748194942241286634894015966224428),(1489,14020088513049064480837),(1490,828761849184362517),(1491,8892393620595224207441),(1492,756690501184462857),(1493,5192876272810820787439669213397137),(1494,846777897297813668),(1495,216195324652494868),(1496,1333091880732508185),(1497,8634116660276118233255),(1498,1612349146651058246),(1499,12101573072442370629657),(1500,1121496924677243028),(1501,436899746759081992),(1502,1477242806694625348),(1503,1783483730447679532),(1504,1603349094557589572),(1505,14610298737421724516418),(1506,8633927506343123763357),(1507,1711436585126035547),(1508,1589832798117167152),(1509,4169450602750603296816),(1510,508960090381402120),(1511,1157562001888608368),(1512,42540427894171886084087061399695802528),(1513,2531609),(1514,3984951637365066612804),(1515,89464680070542517336350758),(1516,1477242804882251784),(1517,1121499673590669445),(1518,1720444884832100455),(1519,828761849185280148),(1520,139650863194285),(1521,1148557009912430780),(1522,4169401048307872243732),(1523,4989928379747691525259775898361864),(1524,66497856775238581375606917),(1525,1121523316177813670),(1526,1121499673590669476),(1527,10920936392636995239944),(1528,1121531559897653429),(1529,9335097462319832473764),(1530,210015244238899),(1531,1771072098453726330888),(1532,9298023809294114586780),(1533,574472489769213077312093102117),(1534,3449113),(1535,348491185552477204878943435650418651660450),(1536,9445881522749001547966),(1537,8633945525139679756445),(1538,9187442420738211446838),(1539,100061397041177),(1540,1477237308465479748),(1541,508966136084504593),(1542,117661570228358),(1543,9076694401758298259591),(1544,5192928283521324121560996096958642),(1545,136903023714438),(1546,3984951637364395507720),(1547,314470321470415540720478142508),(1548,1955580071587468181512),(1549,153933305774085),(1550,153935184863237),(1551,1612476689999912998),(1552,8781695141208258961583),(1553,626470506292979722898237571232),(1554,1855545176266244144),(1555,1607847196761096240),(1556,5192876272810673208979631618916509),(1557,1612356293946564678),(1558,828761849185206425),(1559,196264503443464),(1560,1153060609605869629),(1561,38387896273771051864342590),(1562,9076870067985174544455),(1563,1153060609606516893),(1564,1107986675685277735),(1565,846777897163571353),(1566,1040432681274720391),(1567,8523251547150365376687),(1568,120960373129285),(1569,9408708773487305965734),(1570,1603389776018030628),(1571,9445872513900143747260),(1572,1080981565830127687),(1573,76775977051003940389691560),(1574,8560320698771720708229),(1575,9445881518900173889726),(1576,1022418282630906004),(1577,77380661420849018577494191),(1578,9408911461862038323366),(1579,8449626707038779580580),(1580,1477224662806372369),(1581,633898146528692003997742284960),(1582,77077913385045457242562722),(1583,77380587570812985120686244),(1584,70728949664524332602507421),(1585,9298023808193663434908),(1586,8449437547608159715461),(1587,9076874545743393079471),(1588,77380661434325732129390767),(1589,1107986675685302447),(1590,62870636594536924620898437),(1591,38387564200831634429575199),(1592,7674638256168252850309),(1593,1040435979876753589),(1594,101167352037439),(1595,115465624470716807497261159),(1596,1080943079768596521),(1597,1715907196317302832),(1598,1724914395572043824),(1599,9076626847213796245567),(1600,175934544551984),(1601,77077654905422054855901346),(1602,1612345298226176038),(1603,76775866208405513500532884),(1604,7464520991307166015159813932392472),(1605,7047444454062500708488),(1606,5192928284428055190603983178080418),(1607,9445872508951535780027),(1608,8855473062466562695209),(1609,633902378359608698477062373582),(1610,4685981958111746310182),(1611,9335106449725394895010),(1612,74962477686172243348209766),(1613,9445881518900173586611),(1614,9076870068535266418886),(1615,633902378211998707192077582498),(1616,9298194926832661831741),(1617,15385147566807594008612),(1618,1477242806694608904),(1619,14020088513050138124341),(1620,1080994217999302821),(1621,1080994217999442085),(1622,633901773785977887723682726069),(1623,2150190453584585897409895756611588),(1624,9445881522749001416894),(1625,633901773084911518939671339176),(1626,1787965339640995844),(1627,123314603042287727034376258),(1628,210015244632155),(1629,1139540462862303411),(1630,13577312605488041033805),(1631,1261023840260128773),(1632,10920936384940078211079),(1633,28991823952),(1634,13577366650332836921392),(1635,1441214007528095785),(1636,563017030879158301),(1637,572025878663102526),(1638,14942159953224739758086),(1639,23623114769),(1640,869299739899117598),(1641,869298094457921700),(1642,1080994217999442092),(1643,9408956492909435797708),(1644,75264044833085625088704680),(1645,1153060607593251003),(1646,9076883578782177681577),(1647,193520556793885),(1648,9445872513900143411373),(1649,5192923331761462141452026243301538),(1650,24763965520),(1651,9445872513899875115196),(1652,9445881522749135503548),(1653,136347965202495),(1654,180333127974920),(1655,13208440776058035019846),(1656,111225344823614089892069413),(1657,1153060608197173405),(1658,14094708658021262041135),(1659,9408979023552426025150),(1660,1107991623957405877),(1661,210015244214303),(1662,3137817),(1663,16644489241),(1664,1135032458006888515),(1665,68916889231285583149793437),(1666,1711436584052031547),(1667,1711436584052023325),(1668,9408965508355497582782),(1669,614076294861681134167680811156),(1670,572025878663102524),(1671,37480722203630075017445425),(1672,277330607695589446404865884176),(1673,25636626539),(1674,8634058124478226407589),(1675,9408979023553701462238),(1676,2941239),(1677,22012256297),(1678,195720251220004),(1679,34155733432787281847328776),(1680,114859759342597481028878381),(1681,23624130657),(1682,14021128846212858519629),(1683,193522435891229),(1684,196819494387719),(1685,8892384591956164354210),(1686,1139516820879220884),(1687,13134536697922051022853),(1688,1603340847884836932),(1689,119687567288490562035482690),(1690,1139516820879220900),(1691,594282856124500891624589729940),(1692,103366442524835),(1693,1157494381789184064),(1694,13135667103081949831245),(1695,196819494412295),(1696,120960709066900),(1697,120960708026389),(1698,1153060609606778989),(1699,1477224662940590105),(1700,14094897809210108289103),(1701,14020088513049668231213),(1702,5172640920948884651417298309390498),(1703,1477234009393643528),(1704,2435204420304856203268),(1705,108312969494662),(1706,1441220604597854239),(1707,104465954168871),(1708,633902378470239620021729198242),(1709,1333088032240345093),(1710,671089676161064968),(1711,968380035508920501),(1712,14094897809208564785231),(1713,990910128676315293),(1714,210019539738746),(1715,9445872513900143747292),(1716,463924093772234760),(1717,1720444884026376251),(1718,9445881522748665594029),(1719,5172640920948884651417298712068258),(1720,1148557009375428796),(1721,99515802632220),(1722,7121271974300132548756),(1723,14905446628855839596585),(1724,74357830281905344559374511),(1725,1148557009375109293),(1726,981902380337037398),(1727,77378373745326616365891759),(1728,77380144655277889709932689),(1729,1950128466028929083),(1730,176480140083262),(1731,209461327659056),(1732,76473745654667421699965096),(1733,572024230268117084),(1734,4686022496006085288028),(1735,210015244755054),(1736,117653515984921),(1737,66498484090639526938181777),(1738,77380661420849022000152751),(1739,1153061709319905485),(1740,117659958689817),(1741,563003285909954620),(1742,9408979019154983493822),(1743,13577312604388260708369),(1744,1612350795918622799),(1745,1720444884228038718),(1746,4169459609949858037808),(1747,8412539555860442194052),(1748,68915560935102388437680260),(1749,9335178527112722612397),(1750,120960977502356),(1751,8892375604550803300525),(1752,1153058409375654072),(1753,6493974569610265034833),(1754,1148554810352263352),(1755,1153058409979633848),(1756,1062977070912282788),(1757,9445854497302611009720),(1758,9334921796642577686697),(1759,1121526065091354820),(1760,9187519006128649724039),(1761,9335174032860353700024),(1762,631425893781167077472576381090),(1763,13134545706772720951337),(1764,140204712665245),(1765,1130473331968671806),(1766,633901773380063927714825642046),(1767,1121527164602982497),(1768,1153058409308528824),(1769,633902378470036933849577357485),(1770,1148557009912316094),(1771,9408965514402811355326),(1772,579414276103857388564816240817),(1773,226504764604424),(1774,1603340847884836900),(1775,563012082338471996),(1776,14020966716625669070893),(1777,9224480049372071608498),(1778,66498668558093459783843974),(1779,71335183677961894706487477),(1780,9445881521099398504670),(1781,1067452079008948356),(1782,9445872506202152771741),(1783,9445872513898734166173),(1784,1139548160517439645),(1785,9445872513899807908013),(1786,1148557009375518910),(1787,8412679160296561352741),(1788,9187347846801680384148),(1789,1148554809747972277),(1790,1720444885033033783),(1791,9335137996365948010660),(1792,436893149018005529),(1793,34156213174253781957345348),(1794,71637304344289428509073540),(1795,1387141674270367764),(1796,1139548157295960173),(1797,77380661380311127192035536),(1798,77380144857966262831538351),(1799,1044962122512498852),(1800,1153060608667254995),(1801,1657386792661819409),(1802,1135039063399170237),(1803,2695489),(1804,13577312605486631624745),(1805,231452566929476),(1806,572017632325795902),(1807,62871706577752443885592712),(1808,9445854497302006735029),(1809,1117020816129425449),(1810,1855518784765730845),(1811,1107986125593821247),(1812,1107986675685179539),(1813,70126147164355531113824388),(1814,238048629981232),(1815,96723142191511198560165936),(1816,9335137994716412084412),(1817,968378385771675814),(1818,1148557009375502556),(1819,9335174032860353724600),(1820,1148524020201087142),(1821,1040432681274720425),(1822,1144037465621381325),(1823,22951944259),(1824,1387207095547764756),(1825,1139516820879220889),(1826,9335174032860353716408),(1827,14647174191377277050886),(1828,810740302977540228),(1829,1031424932129874068),(1830,1441220604597878837),(1831,42540427911505465998566319173846450333),(1832,8892371076208741654664),(1833,8523251547150365376678),(1834,9408911461862038323398),(1835,9224412492627606724791),(1836,2576128490155799620174094440783916),(1837,887308094182588581),(1838,584377824689863841435209760933),(1839,71335183677961894706446504),(1840,5192923328738667914020240177209492),(1841,886453927976544622506294968326),(1842,1040457421293019305),(1843,1121496924677243037),(1844,9335137998564367016093),(1845,633901773896631326170330546338),(1846,76473413523137769741950997),(1847,6789217068525815013509),(1848,8449626711987856973988),(1849,107599010140683813456879657),(1850,563017030140698653),(1851,107602515458931721138618404),(1852,1139543210634780829),(1853,9408961009155191931064),(1854,9408961009155191537833),(1855,1720444885033427047),(1856,1153058409375260841),(1857,1657386792662081584),(1858,1585335794821365789),(1859,53331011706888),(1860,609136625549358436973200851078),(1861,1950091627557437476),(1862,131957302001805),(1863,1121526065091354845),(1864,138003474841748),(1865,5172640920948884651417298712109218),(1866,1441221704109490207),(1867,6936861416568572807277778818973700),(1868,945892588104301574292467490895),(1869,23624032353),(1870,1148557009173881015),(1871,9445872508950931800237),(1872,77380587593332631719485585),(1873,9445818464107210014769),(1874,9445881518899099844731),(1875,75323056717894),(1876,1616862093402579047),(1877,633901773084767401552370876584),(1878,16711680064),(1879,1153058409979240617),(1880,4612194980717128286268),(1881,1612349146651205719),(1882,9408979012556504359090),(1883,9445872508950931742893),(1884,4612194980717128286244),(1885,572025878662840349),(1886,8412706204991989383300),(1887,4612194980717128024093),(1888,9445881521099197178046),(1889,16644751542),(1890,16644489369),(1891,1491097),(1892,869295895434617001),(1893,1148557009912447198),(1894,1657386790648406055),(1895,126041880375618785197236244),(1896,4686022496006085288016),(1897,484580867991042345405566264820243863289892),(1898,23623114829),(1899,2150175605558518084890695901233196),(1900,16643702808),(1901,16710811672),(1902,704536),(1903,1121532109115932726),(1904,136905304703000),(1905,1139547611097129129),(1906,544759510679549845812714553484),(1907,1445688469291941924),(1908,616566985904869154411413684248),(1909,77380439978821254500040758),(1910,136905774579814),(1911,262470492037476332790507159556),(1912,122113314174702019414515753),(1913,1477234009930588228),(1914,77378373754336014173970577),(1915,9408708777333515542552),(1916,11363649242107862130708),(1917,1153060608667254963),(1918,8744747577974843482260),(1919,589330189420618157237992784041),(1920,1107986125795221657),(1921,864795044384989340),(1922,846777347407683748),(1923,13503521126143398363185),(1924,8449433044008532385925),(1925,5172633493308538258687149508755618),(1926,990907379897245829),(1927,9076870067985173766183),(1928,1121518917393236174),(1929,117661570228361),(1930,10920927384338698674184),(1931,1126035161940902037),(1932,11437445230550093045801),(1933,1040435979809603750),(1934,71335183677961894102401192),(1935,1062975421308764293),(1936,100617461989529),(1937,21542871137),(1938,15089914069593136472110),(1939,1860056472005304382),(1940,2150190453584401461496005454520324),(1941,3579028664660873478152),(1942,11363464594523139940357),(1943,20771337592410081520240230993746149422),(1944,119688342114800850189107244),(1945,1333091880732491801),(1946,227056064061478),(1947,1652879341253935148),(1948,126457663250599),(1949,1387199398966370354),(1950,18777597050402363529304283675741339692),(1951,11806208970290171781141),(1952,995348848325410876),(1953,572019281996030039),(1954,1328598175166021636),(1955,487301465229121174354752488762968268390404),(1956,1387199398966370324),(1957,1612476690469806167),(1958,572025879535607895),(1959,6936846558870249725476322070962180),(1960,1661888742552256599),(1961,2292182188181463838263381710028846),(1962,2398346971949840891912),(1963,572024230469492823),(1964,11363649245956354228265),(1965,235852828254300),(1966,126457663250575),(1967,810742502202318997),(1968,17614096554156082120614521895129235460),(1969,1387141674538803236),(1970,1720444884832018511),(1971,2545947948336506118150),(1972,4237626170582651432904893260144566382616428548),(1973,188023401308247),(1974,122113314174702019414540329),(1975,10920927390935567114248),(1976,1585447395251560456),(1977,1720444884026400827),(1978,1477224662806372377),(1979,14647106653327127003140),(1980,123323420671532150286983234),(1981,1842020080779730948),(1982,1711436585125765173),(1983,517249969098023311461261407400700556984364),(1984,119688342123810798424244268),(1985,11806425149670295044141),(1986,1657386792661942317),(1987,1328620168083259436),(1988,14905541226988472623148),(1989,66498188942734347585355909),(1990,1612356293946564646),(1991,14094924830807268581414),(1992,14647106643980540067844),(1993,19948309149407446254534660),(1994,193528878342224),(1995,15089828501749569306628),(1996,115465033918169381509677135),(1997,14020088513049668362285),(1998,6678423985498255441948),(1999,1040437629546848437),(2000,732949363068065805943653335046),(2001,1711436585125773371),(2002,13577884562641187070032),(2003,869283249305419806),(2004,6789226075724599771238),(2005,11363649248705133256724),(2006,1148524020133839001),(2007,262474118076966323544475885574),(2008,9408947469215426076850),(2009,1148524020133937305),(2010,74357498236005667501957255),(2011,14094442976987919564927),(2012,9076667380160534036652),(2013,1333091880732368901),(2014,970634455073768626038872539142),(2015,11363487112520941248532),(2016,123315119627687931564097602),(2017,1148522370866495654),(2018,9334903781686459678748),(2019,14610330271413866733609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2efa13dc35b1ec5 0x73a7b1c3a3075a 0x108421284570f3a 0x3e767ce88da9f93) (w 0x2a4c1a88f4918bd 0xfc0f64c5f8be6 0x11dc3264f49808e 0x39260198e4888ef)) (q (w 0x11de65b847708ad 0x33de34e83c719ed 0x3f2e0c6818b05f9 0x1c3a7e6c6251d81) (w 0x11127e7c69d078e 0x160a7e8c42700c2 0x16c42c14fd38d06 0x3f5e30081b69fab))) (q (q (w 0xf0a7eac5651fa9 0x117c10e43c388be 0x2ca622f8b28843b 0x2e5a413c45f104d) (w 0x117c5874b9788be 0x2f1622f8bc4961f 0xde2592c45f1649 0x117c601437988be)) (q (w 0x2da622f8b689807 0x316a614c45f1851 0x117c5594c5b88be 0x2aee22f8aba9567) (w 0x2c4a64bc45f192d 0x117c6464b1388be 0x320e22f8c82991b 0x32493c45f124d)))) (q (q (q (w 0x117c5e8400d88be 0x2eae22f8baa97a3 0x4a557c45f155d 0x117c00b401388be) (w 0x2ffe22f8bfe802f 0x338a406c45f1019 0x117c2cb4ce388be 0x318622f8c608b2f)) (q (w 0x35ba6a6c45f1a99 0x117c6954d6f88be 0x4d622f81349a57 0x31726e2c45f1b89) (w 0x117c6114c5d88be 0x2d4e22f8b529847 0x39aa6ecc45f1bb1 0x117c6ac4e6b88be))) (q (q (w 0x2a2e22f8a8a9ab3 0x15aa727c45f1c9d 0x117c68a456b88be 0x2d2622f8b489a2b) (w 0x3bfa785c45f1e15 0x117c5d94eff88be 0x117e22f8e929767 0x3a4e45e80bf023d)) (q (w 0x19327ecc69d1f61 0xe9c5674fdb8506 0x122477e86069fbb 0x161277ec16d0dd2) (w 0x3f7e2df81ab0bee 0x3f8600680170fc1 0xb327f1cd291cc5 0x16d47074fe58ce2))))) (q (q (q (q (w 0xd4c1af8ace9c1f 0x3fa67f286d29fcf 0xb9a7f5c62d1625 0x15ca7f6c18d0312) (w 0x62c1804fef8ac6 0x1c6c5878a589fe3 0xa4c14f821c9fe7 0x3c160d78f049feb)) (q (w 0x32c460084ab0a99 0x5c00980189fef 0x8cc3754019801a 0x3fee58986e69ff3) (w 0x6340c58acd1241 0x3ff608488d4959b 0x3ffe1af819f0599 0x4243d98cd11549))) (q (q (w 0x3f860098fe0a003 0x192a801c3c10439 0xaec71d50058c26 0x38ec3458884a00f) (w 0x400e1e29002a013 0x3c02805c5dd1829 0x38ec4984f018d42 0x16e4804500d831a)) (q (w 0x3f4e2f98fd2a01f 0x110a808c2370439 0x847a2501388e2 0x3a2674485aaa02b) (w 0x2b5c2d350178b76 0x406e1e68e6aa033 0x407600e80271949 0xaec5ef8fb9190d)))) (q (q (q (w 0xb945898ae8a03f 0x296638b8a58a043 0xa7c811cf130409 0x9a456b84a7043a) (w 0xbec2dd8a39110a 0x1a5c18082c10d16 0x409e10f8a9aa04b 0x2fca814c5bb1b61)) (q (w 0x1ac455502b8356 0x40be31485a6a05b 0x376a818c62f0ccd 0x30aa819c4990842) (w 0x180410e50358c1e 0x40e60bc83eea06f 0x18225e0cbc1102d 0x21d2304c5850906))) (q (q (w 0x181c5f1503b8fda 0x29ac759503d8b52 0x12fc2ef8bd494d7 0xaf40d3821ca07f) (w 0x2f14820c2e505d6 0x411601e8750a087 0x1cb453e867b0d5d 0x184c0e5859294fb)) (q (w 0x11a62f284688397 0x3b4a2c9d03b07bd 0x9dc1ef50478cda 0x412e4008446a093) (w 0x408a73ec6911cf9 0xb0451c84a71fea 0x3fd60eb8e3b201e 0x4092807c60d09a1)))))) (q (q (q (q (q (w 0x1094677502383ae 0x413e3188c0ca09b 0x28e2828c4271ddd 0x75c71d82fb0e02) (w 0x157453983e0a0a7 0x415e0c88ddca0ab 0x414a535ca6b141d 0x12a443850538b76)) (q (w 0x12fc4fa8a0ea0b3 0x283c336880693eb 0x201e3078f57084a 0x3d8a0d2c1a51ec5) (w 0x4ec1ed505b971a 0x41762e08e808277 0x262a82fc5c10d5d 0xfe26dac97f1b6a))) (q (q (w 0x7fa830c1771806 0x405a831c1890316 0x107c80750178d26 0x7e00f8444a01f) (w 0x21c2832c28707bd 0xf62833c6e90bfe 0x29d483243d98ec2 0x9fc1f04761898a)) (q (w 0x41a608d8986a0cb 0xa1c6cf506b922a 0x3f761d08fdc9b3f 0xfc27f9c53d1fe5) (w 0xc3c15485fb2006 0x408e18b9022a0db 0x41be24c88690c89 0x2ffe66e8b0f17fd)))) (q (q (q (w 0x1912838cb0f0dcd 0x1e1c061507399ca 0x41d6562843c8f0f 0x31da557c25b155d) (w 0x25fa83bcac51482 0x41e63578db10d2e 0x41ee4bf85b312f9 0x41d262cc4c118b1)) (q (w 0x15c442588410f52 0xf0a83ac5630336 0x41f63878937926e 0x203283fc38f14a9) (w 0x12ac65846578cae 0x1a3a406c6bd0e1a 0x21bc74143498692 0x107c0df8bea9963))) (q (q (w 0x7c43cc8fc6a103 0xd4416a50839f42 0xc7c1c482eea10b 0x99417d42ef8e5a) (w 0x42266b785c6a10f 0x2b0e16a8ac31059 0x872845c2650c6d 0x17ec1e1508d8c6a)) (q (w 0xac463f8bf4a11f 0x42462fd8aba98ff 0x21c2849c233036d 0x185482350958a36) (w 0x33ec37b86f50c2e 0x160c7eb8586a08f 0x425e08d89149faf 0x18946fa908f0cc5))))) (q (q (q (q (w 0x418c7fa508f98ba 0x36763198d9ca133 0x3e3a84dc6330b4d 0x30827c7cac51482) (w 0x40642d5509d84be 0x427e0848914a033 0x325c1c683c31b39 0x36f66de90029b3b)) (q (w 0xb52850c5f91fc1 0x323c69550a397a6 0x8745d9909aa14b 0x17e4335509b8d32) (w 0x42a629b86e6a14f 0x18a4313846b0439 0x1a0c35f86c10186 0x872855c5f90bf6))) (q (q (w 0x35e437590ad8bf6 0x42be37386830d82 0x42c62fd822d0cc5 0xb42248c6a10921) (w 0x18b46ac50b397ea 0x377285acb0f072e 0x18bc33050b7908e 0x42ee5428bf4a173)) (q (w 0x2aec31590950e1d 0x1b9c2fd85f91ab2 0x1c6435e89391502 0x193c6ac50958d3a) (w 0x19f472f8c468c9f 0x16f439485f30cf6 0x3c7411585849cbf 0x1afc29b86e8a17b)))) (q (q (q (w 0x193e2fd864ea17f 0x1bd437883a5182d 0x430e2128b04a183 0x1a0c3608d790439) (w 0x36e62d88db8a18b 0x1e1e34186b10f0d 0x356217bc2f709a1 0x26ac16650c78c66)) (q (w 0x30024d5c3510bba 0x309c6ee50c98c6e 0x344c4468d1c984f 0x432e3d08f48911b) (w 0x3e2281bc6c1206d 0x12474950cd8faa 0x70454b8b4aa19f 0xeac14187511fce))) (q (q (w 0x2d2e0378302952f 0x2c3c37390370dd5 0x432640690c8a06f 0x3f6a868c4bf1695) (w 0x1ac455150d38bba 0x3d560378f549547 0x2fce3008ff917e5 0x17443238f5113d1)) (q (w 0x8cc2c44f518b9e 0x28965128fda9ff3 0x12d424c86151849 0x3f5e2058fd6984b) (w 0x2c3286ac2771fcd 0x2dec65250d794ea 0x7600e8fbb16f7 0x3d8a86cc6331841))))))) (q (q (q (q (q (q (w 0x3cf2723c3ad1c8e 0x1047234f3d8c22 0xf7c5eb81f106be 0xa0c3f687a907c2) (w 0x29d41f04e478336 0x43760c982cca1b7 0x2d6a075c0eb17d1 0x21bc7ed4be9a176)) (q (w 0xeac53c82cea177 0x15242704a798566 0x3c2615d8f0889c3 0x29f2803c309200d) (w 0x1a846bc4a7d863e 0x217e112885e9af3 0x3c2a1f1c3e31bb1 0x22f408f4dd98d3a))) (q (q (w 0x3c2e0c68ff0823f 0x410a7f8c31720a5 0x1c8c74050439fda 0x423e392908ea0a7) (w 0x42aa820cd392081 0x1c6485a50ab8b6e 0x193e32d864ea16b 0x3d4a234c5cd08d1)) (q (w 0x1cc4836465b8b9a 0x3cf62e78f3c9ea7 0x40027dbc6871f6d 0x3fb4810500185da) (w 0x40ce25a9032a043 0x10f27fac5b91fe9 0x109c7e4443d8336 0x2e866898ba09f93)))) (q (q (q (w 0x2ffa23bc3fb08ed 0x34747694bff8b72 0x379400385ea9da7 0x1ba434684f50b02) (w 0xbac2a182e50d0e 0x2ab22c0c39501f2 0xc1c1f14aad99e6 0x33ce376900087c7)) (q (w 0x11da6f2c3fd1f91 0x1a4c72244778c8e 0x39160378bf68c8f 0x3f2650289350269) (w 0x2f8a800c2ed1599 0x4d46468abb0c02 0xc3438b82ff2002 0x156a800c2bb0d2e))) (q (q (w 0x1b048564bc99792 0x2c3c836c6e70dd6 0x42de85b87c4a15b 0x10f656287a50879) (w 0x437e33d86870609 0x38ba3afc75f12ad 0x3fac6ac4e2f837e 0x35ec38c8939212a)) (q (w 0x339e6738a809af7 0xb8c5408b5f2021 0x31a61858c69191a 0x42ca79bcf370c45) (w 0x1f9444c8feb956a 0xec414183df1c8e 0x66416850118336 0x3fae5208feaa167))))) (q (q (q (q (w 0x308a870c7e30fca 0x3fac3cf50e38622 0xaec6344feb8f42 0x2fa65f483da98d3) (w 0x2412872c8310f41 0x18ac00680170026 0x439e38b86910eba 0x7c25afc38116bd)) (q (w 0x2f7c6414b7b96f6 0x43a649c830b0576 0x15942d9863103bd 0x43ae1a083ce83bf) (w 0x1ed2876c61704a1 0x4102877c27f04ee 0x42c437250419626 0x37d43128abb0bf6))) (q (q (w 0xbfa858c6bd0e32 0x36e2878c67d0d16 0x1bda72ec5651cba 0x1a2c3068305073e) (w 0x13e420f85ab09a2 0x43ce3508a291482 0x336e5898cdb0439 0x63c49e862518a9)) (q (w 0x3c4c77f4c558316 0x394610b86291ca2 0x4c00b800d0811 0x43d634186e68813) (w 0x3dc487bc35310bd 0x200441f82d5105a 0x1e141388ab51446 0x49c5fb877d0f02)))) (q (q (q (w 0x25c4416c06f0336 0x1efa87cc95b13ce 0xd440ed82d521e6 0x1a842a190af215a) (w 0x2fa43458e26a1f7 0x42b41a88d7903b6 0x43f62a186a1215e 0x1f240938a491751)) (q (w 0x35245804ba98f0a 0x3b546898a210de2 0x49a580c83f1132 0x76c03790f30ef6) (w 0x150c87e90ad127e 0x13e421f855aa1ff 0x1efc3e38a291076 0xd845f48f891f56))) (q (q (w 0x25444a688d90ea2 0x4340378065128a 0x2e82880c1270206 0xb541f086710442) (w 0x148c8578351059e 0x20fc27c85570842 0x2ad45148a410fd6 0x1df43bd87830f0a)) (q (w 0x1a8431e858d2202 0x337c1388496a203 0x20fc0df8f6f03de 0x1e1452090f30f4a) (w 0x12cc25c877b0f02 0x236c0378b4b024e 0x24fc4b5896712c2 0x227a46dd0ff2202)))))) (q (q (q (q (q (w 0x12c426086690532 0x42b449f86291696 0x2c0244fc54321fa 0x24fa4b0c3ff0cde) (w 0x1e145d4812700de 0x236c26b889f12c2 0x18f485890f90b1a 0x19c45d0489f8d96)) (q (w 0x9e455a8a4105a2 0x12cc5fb877d0ef6 0x1bc5a5819b024e 0x1ca44b7895713c6) (w 0x163436590f9113e 0x3eba44fd0b10c7a 0xb4410c8f49056a 0x9c413c8ab50f4a))) (q (q (w 0x49c5fb877d0f02 0x273c4e9806f0336 0x2ad484248db9296 0x278c3be90af0336) (w 0x142c3af853b12ae 0x236e2c688db0d42 0x25bc4b3c50b12c9 0x142c48a48db91b6)) (q (w 0x2ea60cd8c189603 0x273c4b28c1980de 0x1cbc4eb50859296 0x1cbe44f88db0e52) (w 0x66c55a8a231585 0x1cbc2db909e913f 0x142c416892c8e5f 0x24e448e892f123e)))) (q (q (q (w 0x1cbe31e86cb0e5e 0x6fc2ad843f0431 0x43cc3d2883b09f2 0x1efc3e287c71452) (w 0x43ec456836105aa 0x258246dc19b1166 0x19dc26b82d10f92 0x66c31e858d11b6)) (q (w 0x142c85888c311a6 0x231445985b70e52 0x1cbc46788b7116a 0x261c19786468e5f) (w 0xf7a397c3d30e5e 0x35245d048dba1c2 0x3efc16886711587 0x1e1455a8a41107e))) (q (q (w 0x42be0cd877d0ef6 0xd7c6bb8f8911b5 0x1e4a870c19b06a6 0xb541d28ab51aee) (w 0x18c3a890e117d2 0x27cc8578127021a 0x1e4e0cd81031362 0x115453883610a61)) (q (w 0x1d441fe83ff089a 0x438402e80630ff2 0xa0c571888d17ee 0x1b2c0cd81030f26) (w 0x3e248768ace80bb 0x1fac586890a87ff 0xd7c1ff444d8f06 0x68443243ff86a6))))) (q (q (q (q (w 0x2a6a22acfab05aa 0x43541ff47939972 0x219655a8ece87ff 0x2fda47ec3b111f9) (w 0x279c141806f0336 0x20b44f04ecf940a 0x438636590d1215f 0x1d2a876cf8907b5)) (q (w 0x2d6450050e1a1c2 0x278c28589cea1f3 0x255c285894aa1f7 0x25b4868893ea1fb) (w 0xa0c72250e1a1c2 0x2422722c19b16fa 0x113409350ff8a16 0x1fac6408a86889b))) (q (q (w 0x11343c18ecf150f 0x273c29d806f024e 0x43845be82831c8a 0xf7a226d0e121fa) (w 0x49c3c187eb11fa 0x25c247ec06f0506 0x49c47e8783150e 0x2594141853b00de)) (q (w 0x4384226896d127e 0x1040e7444d8e5e 0xb4431f878a8083 0x2ad44328a411986) (w 0x66c3d0879f0f52 0x2f5c02081f08f17 0x1eac3ee87970f16 0xd7c46d83af0416)))) (q (q (q (w 0x66c571901106a6 0x2964469478b8506 0xd8445685430f16 0x16344648ae306a2) (w 0x236e35f88be8fbb 0x23343ee850b1185 0x233c45b88b5118a 0x3622226c72f089a)) (q (w 0x4332397c5f31d1e 0x2d2c37b8ed50966 0x20fc3bd8a411972 0x1f7603781270f0a) (w 0x3d5419a82711535 0x23bc1a8821d0a4e 0x148c81b86e717e6 0x2d2c2ab8ed50966))) (q (q (w 0x2f3c50286bd21b2 0x2ad441f8fbf0fba 0x1bc093877d0f0a 0x26c44f98935130a) (w 0x18342d985650d96 0x42045d748fd9b9e 0x23f4543c28317ca 0x107c67648fd8e5e)) (q (w 0x20045f585871903 0x2fdc3c081bf0322 0x16cc2b28127175e 0x1cbc87c828300de) (w 0x395a47ec44d11fa 0x2e9c5a54ced89ba 0x42c485e8a090fba 0x27dc2b285b10be6)))))))) (q (q (q (q (q (q (q (w 0x28023eec939136a 0x3efc3ee8ba7a1a2 0x1bc093877d156a 0x397471847dd930e) (w 0xf7a718c5b10be6 0x1e0c0df87eb18ea 0x2804141875f175e 0x1f744eb853b1c62)) (q (w 0xf4c47e8333130e 0x3f9c167475f889a 0x19433883af0ea2 0x49c37886f7021a) (w 0x20cc3c287c91482 0x256c2ad8103107e 0x3f823eec951128a 0x3f8247ec5330a7e))) (q (q (w 0x2fcc2ff821d19da 0x77c38b88fd0dc6 0x12fc3ee86bd21b2 0x30c397860d12aa) (w 0x24744a085b321fa 0x11342b2875f12ae 0x2594543896c8ebf 0x25bc49f850b0e5e)) (q (w 0x192a3afc44d0ebe 0x23f630687dd99ca 0x373c141893f897e 0x142c39788c3119a) (w 0x11343af88cf116a 0x227c41f8d22889b 0x1d7e093877d0f0a 0x266c4c9806f0e52)))) (q (q (q (w 0x25f4037875e950f 0x2a1c3968db10626 0x1cb4357475fa1a2 0x1d7c4ae895f0626) (w 0x90c42f475f8d26 0xb4410c8f71056a 0x21943d28801107e 0x1df43c08785156a)) (q (w 0x66c037812717ee 0x20324aec6cb13c2 0x43444ae495f878e 0x2574868896c92bb) (w 0x1d7e226875f0b6e 0x142c4bd83131321 0x1b2c4ec86930d5e 0x25b6285899092bb))) (q (q (w 0x1e043d28f492105 0x1bc8428127056a 0x142c4e789d30336 0x2a1e44f8b8e93b3) (w 0x27645ac4bf380de 0x1d7c4ae85b712ce 0x26123afc44d0b1a 0x1cb4357831321a2)) (q (w 0x16cc4ae872f0f66 0x1a4c226874b0ebe 0x1b947db88d28ebf 0xb542ee83510ffe) (w 0x20cc3e488651482 0x66c2ad883f106a 0x259e2a18dec90cb 0x23124eccd9d14a9))))) (q (q (q (q (w 0x230c25f85b310ca 0x191c28586af119a 0x22e445d83130e5a 0x1a4c3af88b7116a) (w 0x13dc289444d889a 0x278a432c5510ebf 0x427c4674c75913e 0x28fa226c44d19db)) (q (w 0x235a447c6bd111e 0x3a642ad4ded8a86 0x30de61b88ac9c63 0x232a722c1db0439) (w 0x257c747c5330a7e 0xf6c86a83de9d33 0x3e827aacf891d9f 0x3dc0b64fe18332))) (q (q (w 0x127c05c50118116 0x17fc20a8588a103 0xfcc55783f8a19b 0x43562dd8e80955f) (w 0xc5c7f8900d2049 0xefa806c1d70b1a 0xefe13b820b8416 0x1de2812cb4f1401)) (q (w 0x435484f47798a66 0x440612d821ca1c3 0x13dc870900d213d 0x42ac37350e1889a) (w 0x43868708c06a157 0x1e02881c4bb0c89 0x1cb4814504ba096 0x14fc00c51058652)))) (q (q (q (w 0xf6a00cc5430a66 0x9fc7c451079c4e 0xd847209106a213 0x183451c83049c83) (w 0x19bc51086f1073e 0x43ce52086a121e6 0x1c6c7f9888f218d 0x564058471b8a76)) (q (w 0xd541b28ace82b3 0xf6c88483e09fe7 0x115c2f09102a20f 0xdac56751039972) (w 0x1044555510986b2 0x3f9a555c1a11642 0x3d567aa91070412 0xb04182510b8ea2))) (q (q (w 0xad4167510d9576 0x183461a84f8a21f 0x4352888c6f71442 0x22e4467900da01a) (w 0x113627b844d21c2 0xd7c16a822107c1 0x40a619490288443 0x3f5a870c11b1211)) (q (w 0x129c6068445000e 0x16cc5f585a7083e 0x3f5e34989cf0aca 0x3a3a889c10f0899) (w 0x3a3e77b89d9101a 0x30de1a88361186d 0x1136226911315e5 0x30a77bc1150ea1)))))) (q (q (q (q (q (w 0x41c2889c5710ac2 0x18d42d750718a86 0x35943438f1aa22b 0x21e26b2c6b11482) (w 0x5c20148798336 0x106c20a846b0026 0x445e0ed90ac9e37 0x445a88cc1d721e5)) (q (w 0x16e488c51178316 0x364086910aa237 0x1034828510b81a2 0x100a828c449088e) (w 0x66c7d0511d8836 0x2b241d78e96a23f 0x12cc3ba84d71972 0x5ee0bd8aae9973))) (q (q (w 0x111274bc7471f79 0x185c7f94fbd88de 0x5ea881d103220e 0x23fa0bdc38f0e66) (w 0x427c27b8109201a 0x10740038c128e67 0x17cc3ac8689093a 0x304e149902f0bf2)) (q (w 0x3f5a79fcf3f03e1 0x2ec40f881bf0336 0x1f9c5788b2f1296 0x113427b81252216) (w 0xa0c4e989a7213e 0x142c4ea89911296 0x402a7ebc733213e 0x1a24371841f0816)))) (q (q (q (w 0x35e486284d10ac2 0x43ec88b820d0c52 0x1cbc0378543215a 0xcbc87e88e7125a) (w 0x191c39485b70a16 0x427c34980cd1fae 0x3f5e399844d01ae 0x250c4aa8f232215)) (q (w 0x1fb48854f23928a 0x2c542ad83fb107e 0x29046898125097e 0x3dc465c855aa017) (w 0x40be6898b791076 0x3e84165819321d9 0x344c81787eb0f4e 0x3443a387970ea2))) (q (q (w 0x402c4d890c581b2 0x4345208a290b1a 0x16cc4c9500b824a 0x1a247d0819b17f6) (w 0x2c5441f840b0f52 0x150c25f87970ab6 0x263446f899b0e8e 0x3342c68f232016)) (q (w 0x344c06880d901ae 0x2fee092810d1482 0x20cc08484a50ab5 0x1ccc84f844d17f6) (w 0x4348624bfb9fae 0x41c446f88d900de 0x38fc3c3818b03b6 0x16345148a4121e6))))) (q (q (q (q (w 0x3d1488f4f2381ae 0x163447d890b1a36 0x1fec084810d024a 0xcbc3978f230f3e) (w 0x18f432387290b6e 0x36484f8fd717f6 0x2fee399844d01a2 0x13d4452840b1815)) (q (w 0x2abc2ee868502f2 0xe3c2a189670dce 0x239c496894b0626 0x142c3968b5912f6) (w 0x1a341c68fb896b3 0x23a2605c4f50dce 0x302c2a188d9223e 0x3edc2d98b150816))) (q (q (w 0x1a4c2c683131b62 0x156c41f87a90e5a 0x1b9c83d87869817 0x25047e28543223e) (w 0x20fc3d48c0b11ba 0xf4c2c684bf0ab6 0x1d1c3cb89130e5a 0x38fc084810d024a)) (q (w 0x34406c8a291482 0x1e1e06680d716b2 0xc4c1c781791755 0x261449a88ef1152) (w 0x20cc3968ccf1646 0x35c0668b590f0e 0x2d668558e688f0f 0x257446e8fc50a86)))) (q (q (q (w 0x1e1c32385b70626 0x427c5fd83d30e5a 0x1cce399844d01ae 0x393c5ff81d31825) (w 0x42b431485b70d26 0x2d620e9c7290a86 0x1e1e3948543071e 0x1cce519810f0e65)) (q (w 0xf841ed83a51aed 0x24e438d8a0892bb 0x35c39988f113ae 0x1c6e0878987089a) (w 0x41c25acc25316cd 0x1af42a1888f218e 0x2ade85a8ab696cf 0x3cfa38dc8650e35))) (q (q (w 0x330c432c7ed0f52 0x2fee03784bf0506 0xcba5ffc7331705 0x74e323878703a6) (w 0x24744918bfb1269 0x2d9a3c3cdc916ce 0x3ff2605c8e7125a 0x42c23c3c0d70f0e)) (q (w 0x302c3c385b718aa 0x1c5c28580d721aa 0x302e087897a8f0f 0x304e22c845d0a99) (w 0x41c45d98011202d 0x373c6d88633065e 0x223c6e485650b66 0x1c5c2a186e70706))))))) (q (q (q (q (q (q (w 0x1e1c5ba4bb38d7a 0x1c6c226873317fe 0x1cce30690728e37 0x2ca3c3c71b1465) (w 0x2ce20e80350062 0x13e25ffce1109e9 0x384651484d7219e 0x3e02727c8bd1f25)) (q (w 0x12ec326864b0bd2 0x2e322f4cbc31f8e 0x337c699464b8232 0x233a699ced50ab6) (w 0x446454c4f238f0e 0x142c46184bf0b76 0x1840238b809e7f 0x9c00e4b81884e))) (q (q (w 0x435c5c08e92803b 0x9e141801d097e 0x5e46444f45919a 0xe3c4b38b450bba) (w 0x73a5a2c8cd0a86 0x1f745a387970c2e 0x192c08c8fc70e8e 0x2d1445680db01a6)) (q (w 0x290443788af19f6 0x20fc41988390f52 0x1abc2d9855b118a 0x3d1445d872d0626) (w 0x22f42c68f3f116a 0x230c25f86931192 0x22dc17688cd0a16 0x1e1c2268f2311a6)))) (q (q (q (w 0x6fc80784f8839f 0x29045758a210dee 0x28861d58a2d1452 0x47405f8a9714ed) (w 0x22f414183ab003a 0x73c57e4aeb897e 0x210462241cf8f0e 0x35e487985610d12)) (q (w 0x2d162a190ad222e 0x13e40f687a912c1 0x6fc08f842700c2 0x163451490f31c22) (w 0x9e476b4c4585da 0x156c76a83af074a 0x20cc1ed83e119be 0xd840a48c450fc6))) (q (q (w 0x2d1445680db01a6 0x1cbc45d88c50336 0x22f47718313116a 0x230c46488b3116e) (w 0x234c22680cd0a16 0x1e1c2db87290c7a 0x2d1679181cf0c8e 0xacc1d58a211c49)) (q (w 0xedc0e08b02988b 0x1f247ac91090383 0x1d445c68d33107e 0x36c1598a2d023a) (w 0x139c7ac4a2d81a6 0x231451687bf1066 0x22ec53d91050e5e 0x74c15988ad188a))))) (q (q (q (q (w 0x191c2db8b451172 0x22cc45b88bd039e 0x3c8c28588c31192 0x1e1c469844d019a) (w 0x1c7474c89d8839f 0x3a3a273c6991166 0x1cbe34c88b30e3a 0x28b625f828321b5)) (q (w 0x28b446685b72161 0x139c45a88bb186e 0x1c5c35e88b321aa 0x22fc609897689cf) (w 0x150c8388bb3042e 0x29ee38b86990d7a 0xe9c13f8f91177d 0x1fb41ed83e10742))) (q (q (w 0x36c069855b107e 0xf4c61b8a7b115a 0x232445988bd09ee 0x22dc27388b90d7a) (w 0x142c46188cd097e 0x3c8c0e78717089a 0x1cbc45d43a18f0e 0xe863c381cf0742)) (q (w 0x148c3738f031cd5 0x22b445d836116ae 0x37d40e9908f073e 0x1af445983a10b6e) (w 0x142c46184e70e2e 0x73c791844d019a 0x275a0e7c787116e 0xa1c44e43a18a1a)))) (q (q (q (w 0x12bc02c444d8506 0x3d62273c4330b5e 0x334620472f9716 0x21723c3c89f1062) (w 0xaa484c485d8f6a 0x209a53dc3110b72 0x36c3a84b03a006 0x1b9a069d10901a6)) (q (w 0x28561a88361142a 0x17740cd90b71eb1 0x2d1671a8a3f13c6 0x1a7418883c71add) (w 0xfe41308c969767 0xfb48184c4187ee 0x257a1f6cc970dc2 0x14cc45f4c458d3a))) (q (q (w 0x33dc1e38c131fee 0x41aa644c6bd0d3a 0x1a646ce8ce912be 0x127c333495f9272) (w 0x8b43bc862b0eba 0x1af455d8e6b0bf6 0x33de84a869d1272 0x29526cec987079a)) (q (w 0x18ac64b88cb0a66 0x233a708c8b30c5a 0x355c79a4e258212 0x224c4288eb29d1f) (w 0x18342df86f913c6 0x3cd256dc66715b6 0x12c42aa88331872 0x1ac41cf900315b6)))))) (q (q (q (q (q (w 0xfc4291867b0d0e 0x3d4c18786eb0dca 0x29ba56dc9390552 0x3a662608a6f9e6a) (w 0x1d1a72ec5b11cb9 0x104421388610226 0x1be462c84471e0e 0x1ea45208af103d6)) (q (w 0x20cc41b81bf0336 0x15542d789e3107e 0x12c424e85b100da 0x123431386670cc6) (w 0x148c3bc86830d62 0x400c2fd86eb0dca 0x1a8449c83f1073e 0x26d42c6811b130e))) (q (q (w 0x1a3417e46f98c7a 0x13044534c598cfe 0x400c1f28e9e914f 0x6fc2aa82fb0a46) (w 0x1fec4008f351072 0x22ac260806d088e 0x41a4871831102fa 0x255c2898939084a)) (q (w 0x3b222aac55109ee 0x24e464b9069064e 0x3b2456d90689d93 0x154427b85130aaa) (w 0xf144134555922a 0x325c08d89870622 0x2b6e4f68939071a 0x1be415183e7104d)))) (q (q (q (w 0x438c188817d1156 0x27b449c811b130e 0xf9e48a855515b6 0xf9c4ab8a7b20d1) (w 0x15544f6891509ee 0x154427b85131412 0x13543398e7687cf 0x1be61a18eb48aab)) (q (w 0x38d444785670732 0x29aa53dc53309ba 0x38d45a289e30cee 0x3fdc60085330c1a) (w 0x1a7485a8f0319ee 0x154427b895720d2 0x267450a89390592 0x2b6e4f689150d7a))) (q (q (w 0x223c2b386f90439 0x3fdc29984dd1c6a 0x1a7485a8f0319ee 0xb2427b811b130e) (w 0x367237cc9151272 0x1be637c8df5212e 0x245437c909520d1 0xc6c1f846f98aa2)) (q (w 0x35ec8344b458552 0x390c8344cf7922a 0x117a6cec9151c4a 0x1a3a22fc38d0786) (w 0x63c2358e2589ba 0x153464f4e77831a 0x29542fd85330786 0x1af473b845f17c6))))) (q (q (q (q (w 0x2f8a764cd970d22 0x1a4422f83c30bf6 0x25dc203834888bf 0x153400b800d0026) (w 0xd267fb86bd1cee 0x13d2791c11b11f5 0xe6400480e70bd6 0x28fc3478343058e)) (q (w 0xd2429984dd111e 0xcbc32384d30ace 0xd266cb86910d7a 0x29ee6fa8a7b1fed) (w 0x232c482c1091209 0x14cc00b800d0026 0x42d47818a7b1cd6 0x143c2a884f70692))) (q (q (w 0x1af43488d971cee 0xe641a1868e8693 0x137471a888f0ace 0x1af46fa8ff70a66) (w 0x3c0e78190eb14f7 0x13d42f5c0090bd5 0x2c216cc2d9058e 0x74c789816302b6)) (q (w 0xb6434785671dfe 0x153413384cf09ba 0xa4c4bb8c010cd2 0xe0c71a8a3f0c5a) (w 0x3c0c2a190ad072e 0xd242e18eaf1cfa 0x39dc287855109ee 0x58e35e86911b2e)))) (q (q (q (w 0x2aec873811b1029 0x153400b800d0026 0x1b9c2fd85331fee 0x13dc73b816317c6) (w 0x365c34886bd0aa2 0x17ec116866682c7 0x214c40f8c1e83a7 0x71c78c87cf0fa2)) (q (w 0x46c48642d99e46 0x16dc2e182d90693 0x23fc08488b885b3 0x96c33482d90707) (w 0x22ca12dc39f079e 0x96c85a88f90212 0x143c1a081d30732 0x3b2c24f8691101a))) (q (q (w 0x237212dc1630c56 0x29ea16cc97306c2 0x14cc31686e720e2 0xf3e35e8ff71802) (w 0x22d20e9c49f03a5 0x43c45744cf821e 0x23fe08788c68f9f 0xe0c3e7c11b0f9d)) (q (w 0x29ec18982fa94f7 0x39dc4ec90c904ca 0x3fdc4068c130a66 0x154427b8dd51222) (w 0x996348850f0d7a 0xe0c60fc50f0f9d 0x996132850f078e 0x1a3c27a80c7058d))))))))) (q (q (q (q (q (q (q (q (w 0xb1e34b8a7a818f 0x39de47d81091169 0x3d64757c67709f1 0x212c42087c91452) (w 0x232c26383ec9dff 0xbfc77d85330a7e 0xf9477f8ddd0bba 0x22cc611819b06a2)) (q (w 0x183461943ed884a 0x1ac446584c70cce 0x1bac37285330a7e 0xfc41cf90030bf6) (w 0x5fc156842507da 0x22e42b183131846 0x154445988d3118a 0x28a47578ef887db))) (q (q (w 0x49c3be877b156a 0x235406b842500de 0x4244854c338212 0x39dc1f68c331e07) (w 0x191a1f6c2c70f9e 0x30ce45c88c70626 0x191c789c1091219 0xfb46198c070626)) (q (w 0xc4c17f43ed8f9e 0x30ce45988b92006 0x30cc60383131f71 0x39a437385fb0d0e) (w 0x1f3c1f68543071e 0xc4c53d42c7858e 0x143c1638e5f1b86 0xfb68258126858f)))) (q (q (q (w 0x344253dc6971dbd 0x30c47ac4c338486 0x234a618c2b320ea 0x1b9a72fc9190212) (w 0x437c1588efb1356 0x1d4c10c49ab860a 0x428c0934edf990a 0x3c8e1b080d71df7)) (q (w 0x160a6f7c5431bdd 0x3cfe2f98a5109de 0x13bc78d86bf1acd 0x17cc6e78dbf0c4e) (w 0x3d4e28788b49e8b 0x22e27c0c50f15e5 0x234c2878f812002 0x3f160878f938a1e))) (q (q (w 0x301a7ebc4ef0b15 0x3f167c98fc52002 0x5fa654cca90dc9 0x338c2fd865d005a) (w 0xbac34387130dca 0x34ac27883f11bf2 0xbbc5af8cb31c42 0x34e42878aad17a2)) (q (w 0x3cfa016c389063e 0x19766e182ef8cfa 0x3ab418f802d0b7a 0xbac3438ca88cfb) (w 0x14fc2788df90e27 0x2f461c4831f1966 0x199a654c11d01a5 0x3d7c27a4ce38956))))) (q (q (q (q (w 0x34ac8184df98b12 0xf3a79fc37d192e 0x3d7e496869d1576 0x223c7af90e112f5) (w 0x74c3ae4f5f89ee 0x74e315869d1ab2 0x6e27fbc1c71909 0xaec69a83070bb2)) (q (w 0x3cc5134d358712 0x6742088572944f 0x402e64b906ca003 0x403e5628c391909) (w 0x6341c4831b05c5 0x18347a550318312 0x41a626b8eeea097 0x2a1a836c5b52135))) (q (q (w 0xe3c03788e701ae 0x400c28783f11186 0x402c14b820d0626 0x3d7a543c94b125a) (w 0x1c827afc92d1b8a 0x288c39747218a1e 0x66c0f887a1156a 0x3714461896500de)) (q (w 0xa0c390897b0a1e 0x27544e7892d1296 0x16a41a88a3f0bba 0x1cbe0cd8f228e43) (w 0x379a4b2c1351815 0x29445498d890d06 0x37162de85f31ace 0x22ea6f3c0d7024d)))) (q (q (q (w 0x11ac20350718a1e 0x215c3e48c3088d7 0x423e75b8cdaa0f7 0xb6284cc297192d) (w 0x1b9c2fd85431ab2 0xb6635e83511502 0x35da540c17d21c5 0x17e4015509b8faa)) (q (w 0x3bc41208ff2a147 0x149c3ea8eb719b6 0x155c76a84b30a46 0x3fcc77850ab8ab6) (w 0x12e4295855c9de3 0x431613883dea16f 0x7c2778cef1074e 0x19c2ba84491a1e))) (q (q (w 0x10347e88751033a 0x17746ee45758faa 0x1b8c0668e909a1f 0xebc8624fd1913e) (w 0x431e14c821ca18b 0x433e0be831107ed 0x201e7ab866f100d 0x13d269ccd39123d)) (q (w 0xec44844f5781e6 0x21e43428d44a1b7 0x1e4a3c3ca230f0e 0x3d642f08641056a) (w 0x9f613e827510f2 0x289a2f0c3111251 0x1906079831d0e26 0x5b46f886850fad)))))) (q (q (q (q (q (w 0x150c07681771a6e 0x9fc7ee4793871e 0x192a3ebc3e107b6 0x61c0b6464b8226) (w 0x1edc29841879a06 0x19c2088ca48f6f 0x24a62a18efc90f3 0x3e5a681c0631ef5)) (q (w 0x149c22b8e3f022a 0x2d7424c88790a56 0x29046898a291c7e 0x32fe0318cbe9a6f) (w 0x294a6a2c06301e9 0x38c277ec6110856 0x2c2a718ca411452 0x123e2ad8d49091e))) (q (q (w 0x2c2e1b2827907c1 0x1bc637882530c3d 0x17a667d864b0bd1 0x3f8a3f8c7430fe1) (w 0x283c21286738ce6 0x149c29580ce9f2f 0x155c2938cb6819f 0x36c5554cb78ab6)) (q (w 0x3f7625c84569557 0x32264c28c891409 0x2f0a7f1c3bb0ded 0x19bc26b87991eca) (w 0x2b145148a0f1f2e 0x3a4a7cbca411a26 0x3eac0cf86751a5e 0x13e45d080491ffe)))) (q (q (q (w 0x4122697c4d70d72 0xe9e3eb8ff3074e 0x407472747d78faa 0x1b2c69d8c889f57) (w 0x34ee08a8f909913 0x3e462e78eb313d1 0x3e962e685cf1f49 0x111c22180210825)) (q (w 0x1d9c08a87469fff 0x110c223802100e2 0x1d9e45e8425023a 0x407606c80d10ea9) (w 0x2d12824c0f50ea1 0x2d161c48dbd0e62 0x3a6a6dec1cf118d 0x11ec2c14e9b9076))) (q (q (w 0x390223fc4cd08fe 0x3fdc4624e4181ae 0x438645a88b9118e 0x283a5cec4251739) (w 0x29045148b4d0cde 0x439e26c811ea1c7 0x37e2875c7511fe5 0x33347f94df99ff2)) (q (w 0x43b61b083da9ff3 0x3d1a87dc065162d 0x2b4c2c84f47884a 0x1d1c6668c1a95a7) (w 0x1d4287ec7970f36 0x423a60dcccd1836 0x3c7a882c21b042e 0x41d44b74f1f836a))))) (q (q (q (q (w 0x41d628789e313da 0x2672885c50f12ad 0x442a88cc7290e62 0x201c4cd5075a0ea) (w 0x3d6412280d2a217 0x18478c8b471df2 0x23c43e987a90f92 0xacc4b388571dbe)) (q (w 0x25bc4ce8ff7038e 0x44864f1895713da 0x448283dd07b1fed 0x448609188bd0a1e) (w 0x29a44f688071401 0x2652891d1190d96 0x448c396910ba216 0x448e88c86cb14d2))) (q (q (w 0x41d42e685dd2241 0x17ec6445075a246 0xe7c8018fab1e4e 0x3be47ac82fb01a6) (w 0x7240e1867709b2 0x3cd45bc8a0f037e 0x210442487c91452 0x66c6ee83111096)) (q (w 0x27b44b7899d130e 0x27dc49c89e312ae 0x48c45e84f713ae 0x2ecc1f340d38bba) (w 0x31143bc4bb39272 0x28044038a09147e 0x26744c380d31766 0x143c4eb89ed12de)))) (q (q (q (w 0x1e8a069d12320ea 0x430c4b84bb386c2 0x1f2435e8c3092e3 0x3fdc86188571412) (w 0x278c4ab89ed12de 0x2802618c0d30a1e 0x215c38c87a917ae 0x430c7fb81c71412)) (q (w 0x278c4ab89ed12de 0x2554403895a9913 0x1d4c5eb4fab929e 0x71c4f38bcf1fee) (w 0x19c54b4bd7a186 0x47408a8a7903e2 0xeac57582831fd6 0x27744f889eb0336))) (q (q (w 0x22f45eb89d113d2 0x29e44b8896894f3 0x322438b87291f56 0x34c09186cb1862) (w 0x25c656d909492d3 0x28544b88a2d1401 0x29e64ab83d30d7a 0x28540df839f21bd)) (q (w 0x210477f8f351e4e 0x34fc8734a97884a 0x213c4488b4d141e 0x1b8c7e886b11032) (w 0xe941d7885e95b7 0x23c41b08b5715de 0x177456d85230a86 0x40046ee840b081a))))))) (q (q (q (q (q (q (w 0x28244038a970ae6 0x261c09186cb14f2 0x255c4f6819b0ac6 0x28965128ddc90bf) (w 0x28942ee8a171459 0x1af438c8a01097e 0x278c4ab89ed0336 0x19c8734a7992de)) (q (w 0xf540f88a0f1a7e 0x28a456290e31e4e 0x212c4208eff0f52 0x38b254bc4250336) (w 0x149c410861910b2 0x109453884f914d6 0x52448a4aeb900e 0x393a5ebc361169b))) (q (q (w 0xb5464282b70392 0x285c3e488531eb2 0x13e43428821103a 0x150c076855509ea) (w 0x102c2ee8bd711e2 0x2a5c2b990011bba 0x109442f8a791412 0x27b44b785630336)) (q (w 0x48c4eb89e312ae 0x34e06989690a1e 0x123457784d710b1 0x34c267485995d6) (w 0x43c83d88c4899f 0x233242fc6bd11fe 0x22ec4698807058e 0xd2408788cf1186)))) (q (q (q (w 0x448c06984cf10be 0x133c08788b6899f 0x117c6b744cf81a6 0x1a5c35785c7058e) (w 0x24744a189410626 0x217e891894b12ae 0x22cc708845f1801 0x3b2222fcd970d22)) (q (w 0x117c0848cd1101a 0x117e34886ed09ee 0x117c4b4c7b31175 0x117c132896888bf) (w 0x133c89180d30ebe 0xc4c84486ae84cb 0x26444bd8691078e 0x448c132892d13ae))) (q (q (w 0xb1c4b44265899e 0x26147a1898a88bf 0x26847a1899a92d3 0x25a434b86af0626) (w 0x34c676845f0b8e 0x117e13284cf2246 0x42143bd82b1201d 0x150c47380d71bce)) (q (w 0x1bc35785c7150e 0x25ec46183130d2e 0x117c4e789d71322 0x133c42f912301a6) (w 0xc4c2e3907888bf 0x27444ca897f058e 0x448c132845f13da 0x28cc45b4265899e))))) (q (q (q (q (w 0x9960698265058f 0x2f8a22fc0d30f9d 0x13dc12d83cf2122 0x2b147a343cf8d22) (w 0x17c0328833099f 0x217e2128b190ab6 0x158c1e78955097e 0x251448e88b51282)) (q (w 0xf3e1e98957129a 0xb6245bc971130d 0x148c5ab83611bda 0x20343158d71073e) (w 0x22dc348816304b6 0x28b4466416387a6 0x2c6212dc6bd186e 0x4240378425094a))) (q (q (w 0x12965fd8be485b3 0x96e1e782d904b5 0x231c16ccbfb21a1 0x58c12d89eb129e) (w 0x58e22f80d304ca 0x150c7af8721117d 0x230c037872f11ce 0x273c4a589d712f6)) (q (w 0xf4c06986bd02c6 0x1ee20b1c45f04ca 0xebc12dc28b0e9e 0xf6c1f0819f074a) (w 0x1b9c2ee83510ae2 0x18bc85043cf8dc6 0x87414c87590cd6 0x3daa390c91d1d42)))) (q (q (q (w 0xd8444987b7160e 0xbfc1cf83db0dea 0x1b0435f87210d5a 0x148c1e786870d62) (w 0x1f8c41988410aae 0x12e42608f97113a 0x1a5c42f84b10966 0x22d44a0895b0ac6)) (q (w 0x253c4a8894d128a 0xf3e31e86cb12ae 0x22b4465836110b1 0x148c2a185330a7e) (w 0x1774205840d15b6 0x2a5c6ee85732002 0x231446985630336 0x3dba356c6cb117a))) (q (q (w 0x13e42f888210f52 0x2f0c7f384d71dfe 0x1d4425984b910b6 0x7240e18b19171a) (w 0x20b476f80d101b2 0x10944ba897d1302 0x43dc6ee45f180de 0x1f8c42083db07be)) (q (w 0x3b7c0e1819b1e4e 0x1bc2128b190972 0x29c447090688e43 0xe7c4d585230a86) (w 0x12e472f888d0e42 0x158c2128b190966 0x364068872f0336 0x6fc365863d105a)))))) (q (q (q (q (q (w 0x242c0378edf0392 0x4243af85f10d2e 0x17c631e86cb0d5a 0x447c3d08ab50f0d) (w 0x9043a8879b1fce 0x23ac2a190ad021a 0x1bc79180d101b2 0x2774463819b105a)) (q (w 0x17c44d689e91262 0xf3e365863d079e 0x234c2f8cf431199 0x6fc1cf89aa8d5b) (w 0x66c76f87211cda 0x281485786970ac6 0x1bc3658a0113c2 0x10944b486ad094a))) (q (q (w 0x27ac5fd805c8ebf 0x1d7c4ee89f1118e 0x7c202ec3cf1f56 0x43e4141904d0ea6) (w 0x1d7e5bf88c2879f 0x34c132816300ba 0x1ca4356405d88be 0x144a0b1c8cf0e2e)) (q (w 0x2802356c4f70e52 0x3dba416c957094a 0x3e247f38d7715f2 0x3643908751074a) (w 0x27cc50290af01a2 0x3b7c0e181c91362 0x3eac25289e100de 0x58c356882d0e2e)))) (q (q (q (w 0x34c13286cb084a 0x2fec3c546ad80ba 0x1c5c39489f113d6 0x27a44ee894f118e) (w 0x34c13286ad13da 0x276a22fc05d08be 0x1bc38b8729079e 0x252c4eb88c30336)) (q (w 0x17422f89d1139e 0x29c202ec0d304ca 0x3dec22b84d70a4e 0x337c60b40d581aa) (w 0x20fc75983a51ede 0x1e145628f270f4a 0x354093877b0f02 0x34c02e82c684cb))) (q (q (w 0x34e28588ce80bb 0x117e02e83cf8a1a 0x117c02e850b213d 0x117e7a9895680bb) (w 0xbfc807839f15d9 0x2bbc3178ea28d5b 0x3c3429187790dc2 0x17641a886ad0cfe)) (q (w 0x30b46a9821d0576 0x240038e6f16be 0x261c6d382bb0616 0x267467b8a09160a) (w 0x278c2e488cf1b3a 0x117c21289d71272 0x31ac847472180ba 0x403c41985570a46))))) (q (q (q (q (w 0xc9445c82bb0d2e 0x23144598f93160a 0x1c84287867d1186 0x17421282c908be) (w 0x29048008cb88e43 0x1df43bd8a231452 0x267408180d5024e 0x13044558ea11a6a)) (q (w 0x2c6425884b30972 0x43c4c38d7b1412 0x1724478856300de 0x26d44fb89e312ae) (w 0x174556842513ae 0x32ca2e4c7210c7a 0x1ab41a888331a46 0xc3415d8697201e))) (q (q (w 0x252c4a6810f1282 0x3f1472f478b8cfa 0x99446e482d8246 0x12cc08789751302) (w 0x1bc2128b190972 0x2ab441686ed1896 0x1e2c0168b7f00ba 0x1742e4867d0e42)) (q (w 0x407c278908e805b 0xc3434b813518d6 0x43c016892f12fa 0xb602e87210b92) (w 0xc74320853f1965 0x3bdc77842658712 0x215c03380610fda 0x31a44c38ff70ed2)))) (q (q (q (w 0x26741418f431412 0x27dc4da842504ca 0x28044ab89e31272 0x233a18ecaad11e2) (w 0x280425f831d1c02 0xc7621289d712ae 0x438425f844110a9 0x10dc28788cd1186)) (q (w 0x26122e4c5c700ba 0x1bc087897b0eb6 0xc7421b85c903e6 0x109402e802d0b8e) (w 0x13d433f86ac805b 0xb9401c83510dbe 0x3cc6d3830b185a 0xc7667682bb13c6))) (q (q (w 0x255c5048b05130e 0x109402e87290e32 0x3f6a2e4c02d2246 0x21a40f484430ada) (w 0x215456287a916f2 0x10940e38ff710ae 0x12fc18e89870506 0x275c4f189571402)) (q (w 0x1724016912300ba 0x58e0b188c283d3 0x27cc47780d5024d 0x12e425f877b1362) (w 0x109458c900f0966 0x35425f89e081ab 0xaec34b85811632 0x43c0378969061a)))))))) (q (q (q (q (q (q (q (w 0x201c4ed40d5884a 0x143c0b180d513aa 0x17240f487171f56 0x407a016c05d005a) (w 0x12cc24b40d5819a 0x3dbc8628cdf02c7 0x29043d287eb107e 0x1e043c187850972)) (q (w 0x35409383030ef6 0x25fc186813513e2 0x26b433e834914f6 0x27444ee893113d2) (w 0x231c0378aad11d6 0x7a64a789ed0a1e 0x12fc4ca8d1f12fd 0x171c4f58bd1086e))) (q (q (w 0x143c463806f03d2 0x253c4e889ed00ba 0xaec57f41e9805a 0x25fc51680cd061a) (w 0x12fc463810f1696 0x448c39489eb0a1e 0x27b44e8894f03d2 0x3f12016c05d005a)) (q (w 0x354181405d8dda 0x7a61d28a9a81ab 0x33b218ec50d119d 0xb4285802d0a1a) (w 0xd260368f2a805b 0xf9e4b7895f07cd 0x20d42e4c7c90f0d 0x43947d04641907e)))) (q (q (q (w 0x1ab60cd84270876 0x172641085c91031 0x1c8633b8e8b12c1 0x1c8427c843f0d59) (w 0x156c69987990b92 0xd840cd864119be 0x103469784968b93 0x288c4188a291482)) (q (w 0x20fc41a88330f92 0x155c246827104f2 0x1724291877915de 0x27dc4da83610292) (w 0x19046b28a148b93 0x2cc27a46419066 0x21c450a80a30d0a 0x199c48a85f90292))) (q (q (w 0x22ac28a829902ea 0x12c425984c11056 0x19042ad8ed50aae 0x3b488b90ad0c52) (w 0x1b2c2e488f10a86 0x24e44fb89b50b1a 0x425c4c381230c7a 0x28244f181cf12de)) (q (w 0xb41f3899d0df2 0x2a0a059c95712de 0x1fb452083db1546 0xf9e1d5883f1066) (w 0x13e424b843f1edd 0x12cc5148a41165e 0x1f8c3f387ed12c2 0x42ac66f855b1daa))))) (q (q (q (q (w 0x18f4847824107ce 0x3bc45648574887f 0x288c5208af1022a 0x20cc41b87ed0f52) (w 0x155c246883f106a 0xeac21f85230ef2 0x24e44fb89b50d96 0x407a2bacaad11e2)) (q (w 0x33b42e4c0f30616 0x28242ba89870d42 0x16346ce899d19ee 0xb4059895713c6) (w 0x4cc29388088167 0x2e34377865b09b2 0xf7c5c088791fb6 0x1fb4578886f177e))) (q (q (w 0x20e430b836506aa 0x28b441f8833106e 0x309425f855b0fba 0x9c63a45758506) (w 0x12fc2ad883507ce 0x23c4556896f0a86 0x26d44fb89e30aea 0x3b02013c1231402)) (q (w 0x20fc30687ed1562 0x3b021f3c55b0fba 0xf9a320c6bd11fa 0x2ab40e743e78d7a) (w 0x28242ba802711e2 0x27dc4da828307ce 0x9e50084bf13c6 0x1ab65568793039d)))) (q (q (q (w 0x20cc5148a41154d 0x6fc268841f169e 0x2b5430687a9168e 0x19b435d8ed28ddf) (w 0x212c44c86f51592 0x309456a86170dde 0x12fc66146ef8336 0x43cc17889868df3)) (q (w 0x2d1c5a781bf1066 0x25bc37786f90f52 0x43c4c346ef936a 0x1bc18180cd1a5a) (w 0x280425f8265119e 0x9964ab8027133a 0x17847e38d3b130d 0x2aac13e835106b2))) (q (q (w 0x1f245118a410932 0x26d441f88351066 0xa14455826f13ee 0x73c4b786ef0ab6) (w 0x280425f89e304ca 0x9c4ce86ad11e2 0x257c504426592ae 0x172c013899d04ca)) (q (w 0x255c4eb802d0166 0x1de42468622804f 0x94c3da86e910ce 0xd441b283550bba) (w 0xf7c1f08fdb1c32 0x20fc41c87ed10de 0x282435e828313ee 0x2ce25f858d0ab6)))))) (q (q (q (q (q (w 0x37c42ee8ce51fb5 0x1af44eb84bf072a 0x99405988f084cb 0x275c3658a691412) (w 0x390c83540b392ae 0x261c1cf8f9e84cb 0x29043ba810f1592 0x156c20684111066)) (q (w 0x233c0378b152066 0x2cc376873f04ca 0x255c4f189f7136a 0x2ce4eb8a01097e) (w 0x4c40998427023d 0x1ae4293880914e2 0x17a448a411f89ae 0x48c4fb89b5023e))) (q (q (w 0x21bc43c84991482 0x20cc41b883915e2 0x47e25f855b05da 0x1f1c400883b1a6d) (w 0x32a2098c7bf0f8a 0x3be441f87d30382 0xacc0988b4f1eb2 0x1e4c478811f130e)) (q (w 0x26d44eb86ed0e7e 0x25bc0e78a0113ee 0x391c41f411f93c6 0x41ac17689150ab6) (w 0x2cc4b7811f14d2 0x16343658a01097e 0x278c4fb89d7005a 0x393a059c02712ae)))) (q (q (q (w 0x1f245118ef92002 0x46408986710cda 0x156c59e883f106a 0x77403984e6823f) (w 0x137c26e840710e2 0x24420e84f50d12 0x22ac0ba901102da 0x5241a8811f0982)) (q (w 0x1a8409189e31272 0xd22098c0ed028a 0x3e1a099c2810982 0xf841d2804106be) (w 0x66c1ef81f1168e 0x1063f690c50f52 0x47c5fa8e931df1 0x20fc3e4836107aa))) (q (q (w 0x18403388331482 0x52474982d4823f 0x66c0338061023e 0x2e8208fc83f0f92) (w 0x10342108de50d72 0x47c58a8b190432 0x1fb4862804104f2 0x20cc520883f0f52)) (q (w 0x1ae424b411f8ab6 0x431413c81c19742 0x20cc3f680411482 0x4c448a4265907e) (w 0x12e413285570a46 0xbb4091811f0966 0x16344da89f70c7a 0x4c616481cf13c6))))) (q (q (q (q (w 0x35dc7c482b50f45 0x10ec27c427d84f2 0x1043f288211062 0x1c843ea827d07c2) (w 0x4c4478836119be 0x47c25984b904ca 0x27dc4da858d05da 0xb240e781230c7a)) (q (w 0xb483589e30336 0x5d4676404192ae 0x6440948d0a823f 0x61c08f88ab0266) (w 0x150c07c8581072a 0x43140e0411f92ae 0x1084098c7ed1482 0x2c6441f8833081a))) (q (q (w 0x20ca099c55b162a 0xf6a098c83f0262 0x24520c3d0c51fe6 0x12e40988d330c96) (w 0x6740cb81330966 0x26d44fb89e312ae 0x337c13881628383 0x7c47b790b70ab6)) (q (w 0x1fac5208b2f1076 0x61a0b1c7e30fce 0x4c466f87d51f12 0x4c609984b30972) (w 0x7040b181339616 0x255c4f189f7136a 0x9966758a088383 0x61a13ec6a10b91)))) (q (q (q (w 0x34ec69941879dee 0x261c0c387eb1076 0x19c030826504fa 0x27dc4da858d0382) (w 0x40ba0c3ca0912ae 0x58c5148a41033a 0x58e03787e30fd6 0x1bc08181338266)) (q (w 0x47c4788187119e 0x27dc4da802d0b1a 0x25bc504895713c6 0x1c6488c8a090082) (w 0x9c059863d0e62 0x4cc46e402793ae 0x40c087897d1302 0x2882020c97500de))) (q (q (w 0x155c4198a4117ea 0xc941d5843f0a46 0x231445988c9115a 0x191c31e858d0082) (w 0x73c21b89750592 0x117a059c7290b6e 0x2ab4059811f83e6 0x16dc28781cf086e)) (q (w 0x230a059c729005a 0x73c21b80b31816 0x1ca401685b70a1e 0x2e147c940b3804e) (w 0x73c21b80b300ba 0x9c39485b70a1e 0x15b40f8405d805a 0x12fc1418ca51fb6))))))) (q (w 0x1e944f38a050167 0x2ca099c86f1002 0x2ce43788010f4a 0x2cc32087e91561) (w 0x25f44c584bf0506 0x61e037810f130a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8412530502476195242009),(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,139103053660188),(14,4169401036213244305413),(15,1477219165248200709),(19,9335169519363980329047),(21,515044718053547161499015979150),(22,1139537164864127063),(32,310367761733170354308031798211640178319385),(34,1288063580369010695),(41,13825794191),(46,76473450448212694921830465),(66,92369178460297),(67,131956429430928),(89,128452537753131901211975688),(97,9187550532977523703905),(99,5071211535724672334564730135298228),(103,168797668231353639991157475904853425307652),(105,15100739608),(106,5152341161444192720586636165062664),(111,1144046262788169902),(112,1116979029519540358),(114,4169401060401426366472),(117,66497856775238581711151237),(122,1261037034399662085),(143,100066833129512),(144,2398355979150169522201),(151,2150128559605231334346751075393563),(152,239464030178527475951400048389414580978481924243955720),(153,8620653027635878363039476314611720),(154,631425893781140035533712720034),(155,210560839303228),(157,2398355985746165399560),(159,986386185466314899),(163,194072326029374),(164,4685909879624235917343),(167,29319845686868234897358860),(168,13134536697922923634724),(172,467994533489602041545992814728),(177,29322792848735461191319052874400457010218384171026),(189,76472860116356497841340573),(194,572017630178050079),(195,2854839791048769426563185284926129398882836505),(209,262460819671553603842240454660),(210,2150183025642303197664776273780740),(219,810742502202318980),(220,1026915284316102788),(221,1026919682362613892),(222,1026919682631049348),(226,860257356205531228),(229,13208377720165357772847),(230,262460819745340580137078677510),(231,1139537711398584407),(233,633902378470253115977607078050),(239,1148554809681158351),(240,1035923583082487942),(242,135254830145734),(243,11843025890646184722440),(244,21103644591356310488466182758950354988),(249,819747496996962329),(251,176478126571600),(261,311992928758686608703401328670),(265,633898146676441616215547707565),(268,10920927384338228887560),(270,102266259734690),(272,11807303351597028188180),(276,13577312588992682000429),(293,1612345298024652847),(294,1396146124410445839),(296,572017630178164784),(299,128452426897000134244352014),(300,9445602261634725044384),(301,277330607474187983474303238160),(306,139654620258367),(309,131957436235919),(313,14610298719827592028177),(317,1387177408666705956),(343,8855301943827497287845),(348,1477234008655077393),(355,98966247759924),(363,138552827412505),(364,4169401045559898611737),(375,76473745681695617339662520),(377,11437445232199360462895),(379,71939646596761015520010423),(381,104465954168998),(385,436893145997934600),(398,16644841496),(400,101715093651496),(402,1121498015665127448),(406,1008923970718064665),(411,210015244230715),(412,1139547059999326365),(413,1720444884831576111),(415,436899746759098376),(422,1108009767241474203),(441,108210667235642776568184879),(442,307041168638452088749129302044),(443,1603350193599430733),(444,869298644079460514),(449,100065759387702),(462,1135011022027219100),(464,16644251744),(467,122113314206249757130022941),(479,20937633108360573334613214997407694878),(481,1148524020670759074),(487,1843224),(491,1135007169977704473),(492,34156139261156903927382064),(497,869299743725363377),(499,5192928284427944167818133571641392),(502,360326454774497288),(511,122106193763037305243148341),(512,1603336997177827369),(513,887298196832829572),(514,896305396087570564),(515,950348591616016516),(516,124809201172684),(521,1459221259950268420),(526,125358017388676),(535,12027736550504854511622),(539,1153058409375260853),(540,126457663250566),(542,128463605808585524549951529),(544,28790497360),(550,756683909819277361),(554,51177428023221085793878941840464576518),(555,15053020595190753755202),(557,923326993851793540),(559,11274616856),(560,932334193106534532),(562,1062975421307985957),(563,986377388634980484),(564,309519165997544756919495245870),(565,65894242622850078675615876),(571,1010270297401675909507230244912),(575,72544109497576526230200526),(583,106390158148574576292544591),(584,8781695141205239062694),(586,1657386792527716423),(587,63473212927219888730776961222961381420),(588,1860056472676393039),(589,15495760461860801396750),(594,34155733387751285439406105),(615,68623484613248002332437292220082601988),(616,1071984270166769830),(617,1148554810352246968),(624,140202431144134),(627,74357461319989074437668999),(652,15827855904980976943130),(655,122608030015634),(663,262472305979671133941301526556),(682,13135072653769861390372),(684,508967237542707248),(691,15436906723),(693,76473265944715673285705885),(698,21103786607844569405611930542101831709),(704,139100570427549),(712,1612349146651181143),(713,202864257908784),(714,14130669886753909030948),(715,77078097884006443927306402),(720,594278926303732231058777817224),(724,1148557009912176828),(726,77380661335251488196714671),(746,1135037413527748780),(747,1139542110049312935),(748,846777897163571333),(749,1144052860663316666),(757,130307430326419),(759,2271899778577775274351287710793772),(760,72541157559089942221217816),(771,1080994217999302828),(772,623994323909329235073576566948),(773,1144045712428294318),(783,13503521126143398363182),(784,13503584177088541343790),(795,1080995317645164718),(796,1144046262788145326),(797,633902075796053850299794063534),(805,1787976885251334148),(807,77078356138431724882682018),(811,77078097884012491241300130),(813,279807395833728110513388732462),(814,9335174030110970650808),(825,108209708004941048402329640),(828,15385134050510213890067),(830,633901773859769365418655154240),(836,124809335308436),(852,1130472232457044028),(867,9076816018191502762162),(868,136901949841589),(874,15385147562958698979373),(876,1044961022799282309),(888,945896811412547764048678731839),(904,1153061708313116862),(905,42540427909027166961358010368744906900),(909,76473081297118850762317849),(919,30527775260712291088408584),(921,1076422440597069904),(929,1751936540138848260),(930,1126035161940942995),(931,1769950938648330244),(932,1441221704109449264),(933,92364815532057),(934,1135024766056366105),(935,1751958533056086060),(936,1823994134176776196),(937,2941225),(938,1842008532686258180),(939,12147966099),(940,76473745654672370307825840),(942,9445881522749001547998),(943,123155503644759),(944,508960088569397265),(945,10920927384338228887577),(947,812119798821158324069980110864),(949,3318031),(950,3547409),(952,572024227247931452),(953,4686022469615054446621),(954,262470492369526738817313349636),(955,25994340335143130677428228),(956,139104865722574),(959,138546787311641),(961,3514649),(962,3547417),(964,3350811),(966,3547421),(967,262463237744553761983627837444),(968,3547423),(970,1112492474403037348),(972,3252519),(974,3350823),(977,2398355985748044693540),(978,3481897),(980,3547433),(981,1769972931565568044),(982,14352044320389790793794),(983,1720444885033033759),(984,14499618272979467206722),(985,105558955261977),(986,1842030525603495980),(987,307041169708493860410606764060),(989,18610530701354691351287750754771795977),(990,3350833),(992,15385147558008749203476),(993,62870636653085369849487502),(996,3547445),(997,1144051203005931545),(998,508963389251969091),(999,10201260087),(1001,3547447),(1002,14942340130748496445506),(1003,53171412006152339592386521244270780445),(1004,123314344715807602564980802),(1006,508967237542608944),(1008,756685010740740136),(1014,3547457),(1015,3252549),(1016,1463706163987136516),(1017,3252551),(1019,3318087),(1020,3318109),(1023,1148557009039663292),(1024,3481929),(1025,1711436584052031539),(1027,69826572509271),(1029,572025878662783005),(1030,9445881522749001294014),(1031,1026900988382969956),(1032,1080944183911415920),(1033,963850593599782998),(1034,819735405523927094),(1035,14020088513050473963612),(1037,4612235516962065317968),(1039,3514711),(1041,1035908187637710950),(1042,684627416702812184),(1043,1040435979876753580),(1045,2515281262251981717995589676318748),(1053,3514721),(1054,1134992872366907445),(1057,14021128846212858257453),(1058,3449189),(1059,3481957),(1062,14020097521898996146236),(1064,3449191),(1065,3481959),(1070,277332120402588641210264829996),(1071,2089330854743483207648287756976153),(1074,130868618288730361684992008),(1079,3481969),(1080,136354073264332),(1083,4612194980714980483113),(1084,12101573074643205824517),(1085,1080947483116970008),(1086,4612194980714644938793),(1087,8560329705973257527462),(1089,136902083084313),(1090,8560329705973257527465),(1095,1153061709319733421),(1098,233104988913774),(1103,1032519373351505834276999733268),(1107,1035907085978312785),(1112,1008928926910300366),(1118,548888),(1119,77380587633869427754893516),(1125,981897982155882520),(1133,77380587588826833874542796),(1137,77078282130749907755303060),(1147,1148554810352263394),(1151,1035911484024741943),(1154,657599221734236185),(1160,9408965514403885097150),(1165,13023964316573926596628),(1171,9408668240540568223906),(1172,626473226597592412882832957588),(1177,13577366650332836798481),(1179,9408979014204631015586),(1183,131399223615536),(1187,59152694578462176571797440854736879652),(1193,140200686051509),(1198,122113314269300151913250857),(1202,347130056145608490370827127914625436934169),(1203,1153060608667033757),(1206,136902083346496),(1210,1491011),(1211,633902378470275642222282490038),(1217,4686036006805437022256),(1228,14020088513050473570349),(1234,34156139337704901708029969),(1239,9076874566636261753039),(1241,1153060608666992797),(1243,136349240836228),(1250,7424248318089935559899494610419758),(1260,9408979015305954599074),(1274,4169428084752466501714),(1276,828750302903738504),(1279,11806425149670295044113),(1286,8117535719683770228744),(1287,188023401275474),(1288,1540287703248683087),(1289,828762948898160788),(1291,76473782579684604398510133),(1292,18858385500),(1293,13209454080476299665487),(1294,210015244755006),(1295,1441187618913329169),(1297,3416421),(1298,279807093676109723846278717476),(1299,869298094323679385),(1300,3383639),(1301,2810185),(1302,508960088569380905),(1303,3416445),(1304,3121505),(1306,563017030879158364),(1307,563017030409396301),(1308,1071984270166614182),(1309,14093884498193834369086),(1310,66498963579883003948712076),(1311,1153061709319864540),(1312,3383679),(1313,3137917),(1314,995365345026359356),(1315,38388006967749042118557776),(1316,11363568183911840456729),(1317,101715093749800),(1318,1148557009912430812),(1319,1157564209166024768),(1320,9335174030110769250488),(1321,1612349146651205702),(1322,1148557007965921468),(1323,3121473),(1324,1148557009912299708),(1325,1157565308677881920),(1326,1157562001888608320),(1327,2271904730338006202848682145497134),(1328,1148557007965921461),(1329,2892119),(1330,3137889),(1331,25703489616),(1332,141295700901952),(1333,495452590638293074),(1334,74357719596934553157623974),(1335,3800466178931396575270),(1336,436899747228958790),(1337,2892097),(1338,21542740048),(1339,3579028674008131797040),(1341,136905774383158),(1342,9335174025162362724533),(1343,2892085),(1344,76473450290564167573381265),(1345,1720444884831707191),(1346,3137857),(1348,84122639171612),(1349,869296994543542434),(1350,4686022496006420422697),(1351,3023207),(1352,136349710721076),(1353,9445872508951536042172),(1354,1153060608666992819),(1356,27649646672),(1357,262470492037476332793191841836),(1358,9408924976506190790818),(1359,103366442524819),(1360,896315842521899142),(1362,1148522370933645490),(1364,1107989974287310995),(1365,13135468944695325073413),(1366,140754468380829),(1367,633901772789642016570379354272),(1369,105015844151461),(1370,3416373),(1371,633902378470253114877692625053),(1372,855785096552505513),(1373,1148522920622260386),(1374,210560839303216),(1375,2398346974700297912356),(1376,1148557009912398008),(1377,7748752016770491292439080270831660),(1378,3383655),(1379,2941285),(1380,210015244476478),(1381,116010826260646),(1382,140200081907766),(1383,1819512527466643500),(1384,7084252354570109820981),(1385,1724939137335443543),(1387,1144046262788087982),(1388,77380144857964063808397509),(1390,968375087236792486),(1391,77380587377133459179020441),(1392,1607853794636169276),(1393,34155880939183128199897108),(1394,14020097521897922011165),(1395,4686036011753104982076),(1396,623979815286658158755778363540),(1398,226503757905980),(1399,436899745752383536),(1400,3449161),(1401,83568722632728),(1402,4612235510912603635741),(1403,2398346971950914764808),(1405,1108009767845454002),(1406,100065759387672),(1408,1843230),(1409,8523265057949247439010),(1411,3449175),(1412,3137879),(1413,1441187617906696221),(1414,1441221704109391903),(1415,1139514621251829917),(1416,1878069772278267964),(1417,1139514621721690274),(1418,53331683213320),(1419,1477236207812411397),(1420,53331683229704),(1421,563017030140919868),(1422,83572547723273),(1423,4612235510914415722556),(1424,11363649242107861958661),(1425,27649777761),(1426,76171182117838041390874820),(1427,1855551774141546556),(1428,76171182117838041390874757),(1429,1008923976489762841),(1430,22079610960),(1431,3449129),(1432,16643448857),(1433,1008923976490221664),(1434,106115154485405),(1435,1387141674270367780),(1436,13134536697924198768681),(1437,572024229395660862),(1438,4686022487208448499743),(1439,9224480046622017282231),(1440,235851754471504),(1441,27918082140),(1442,76473450290564168848580770),(1443,10920927384338698674214),(1444,9187334333253415149730),(1445,436893147071717396),(1446,9150157071043290169397),(1448,4612172460519632535612),(1449,633898145016018457555637633181),(1450,194068164886588),(1451,436899745752399932),(1452,13577871053488552017967),(1453,2398355985748044693524),(1454,193521630584924),(1456,131955757547545),(1457,9445818464106941382829),(1458,193521630584849),(1459,77380661434351570652512413),(1460,633901471333153050184327495884),(1461,1661854653530554376),(1462,1148555905367113890),(1463,4612235516959917588540),(1464,4612235516959917514800),(1465,864791189852258329),(1466,12214525977),(1467,1080963973643952153),(1468,3514697),(1469,34155733378734739530481672),(1470,131948912238617),(1471,123151745474585),(1473,139646433157145),(1474,1144014369366663193),(1475,123159664394265),(1476,77380661164109754017374368),(1477,1603340847750209572),(1478,1787965337157812228),(1479,228700096462856),(1480,9445602263833815408807),(1481,436899743067701256),(1482,9261251928781256556691),(1483,633901471333153050184327233708),(1484,76473782579614785410146357),(1485,9445818464106941358256),(1486,12101528030948404568089),(1487,163279154610184),(1489,14020088513049064480837),(1490,828761849184362517),(1491,9150665977799572135956),(1492,30527332525343722908581896),(1493,633883637721715641268445642897),(1494,846777897297813668),(1495,216195324652494868),(1496,1333091880732508185),(1497,2398355981899552555037),(1498,1612349146651058246),(1499,12101573072442370629657),(1500,1121496924677243028),(1501,436899746759081992),(1502,1477242806694625348),(1503,1783483730447679532),(1504,940942028867029695485570678852),(1505,14610298737421724516418),(1506,851279847053607069),(1507,1711436585126035547),(1508,508966138030981168),(1509,4169450602750603296816),(1510,508960090381402120),(1511,1157562001888608368),(1512,633901773859764864018856452264),(1513,2531609),(1514,3984951637365066612804),(1515,9150157071043290112029),(1516,1477242804882251784),(1517,1121499673590669445),(1518,1720444884832100455),(1519,828761849185280148),(1520,139650863194285),(1521,1148557009912430780),(1522,4169401048307872243732),(1523,4989928379747691525259775898361864),(1524,4685765762786892619796),(1525,1121523316177813670),(1526,1121499673590669476),(1527,10920936392636995239944),(1528,1121531559897653429),(1529,633901772789227611178028703764),(1530,210015244238899),(1531,1771072098453726330888),(1532,9298023809294114586780),(1533,34155733365226689427349525),(1534,3449113),(1535,9445872506202152796308),(1536,9445881522749001547966),(1537,869298643609600157),(1538,9187442420738211446838),(1539,100061397041177),(1540,1477237308465479748),(1541,1008906378532282393),(1542,117661570228358),(1543,9076694401758298259591),(1544,5192928283521324121560996096958642),(1545,123160269340877),(1546,3984951637364395507720),(1547,314470321470415540720478142508),(1548,3726481021160122425364),(1549,122414069709916001290829830),(1550,153935184863237),(1551,16710819895),(1552,8781695141208258961583),(1553,76473450290564718738555040),(1555,34156213174254881670037540),(1556,633883637574137181230851162269),(1557,1612356293946564678),(1559,196264503443464),(1561,277330607695589446404731625488),(1562,9076870067985174544455),(1563,633901773896261945780009869336),(1564,1107986675685277735),(1565,846777897163571353),(1566,1040432681274720391),(1567,8523251547150365376687),(1568,633901771793477297595206615200),(1569,9408708773487305965734),(1570,9445881522746383933623),(1571,9445872513900143747260),(1572,1080981565830127687),(1574,8560320698771720708229),(1575,9445881518900173889726),(1576,1022418282630906004),(1577,77380661420849018577494191),(1578,1085495069048594558),(1579,8449626707038779580580),(1580,950363987329343654),(1581,77380144655275140729553056),(1582,9408924972108614082722),(1583,6247616059698279057990599152410644),(1584,6789217068525882196125),(1585,9298023808193663434908),(1586,8449437547608159715461),(1587,9076874545743393079471),(1589,1107986675685302447),(1590,62870636594536924620898437),(1591,38387564200831634429575199),(1592,7674638256168252850309),(1593,1040435979876753589),(1595,115465624470716807497261159),(1596,1080943079768596521),(1597,1715907196317302832),(1598,1724914395572043824),(1599,115461492400044299175059507),(1600,180333263233032),(1601,9408668240540769550498),(1602,1612345298226176038),(1603,76775866208405513500532884),(1605,7047444454062500708488),(1606,633902378470018916152197423266),(1607,9445872508951535780027),(1608,8855473062466562695209),(1609,633902378359608698477062373582),(1610,4685981958111746310182),(1611,1139516821281816738),(1612,74962477686172243348209766),(1613,9445881518900173586611),(1614,9076870068535266418886),(1615,633902378211998707192077582498),(1616,9298194926832661831741),(1617,15385147566807594008612),(1618,1477242806694608904),(1619,14020088513050138124341),(1621,1080994217999442085),(1622,633901773785977887723682726069),(1623,2150190453584585897409895756611588),(1624,1914091971422199856),(1625,633901773084911518939671339176),(1626,1787965339640995844),(1627,123323420617485105863606301),(1629,1139540462862303411),(1630,13577312605488041033805),(1631,1261030437598470149),(1632,10920936384940078211079),(1634,13577366650332836921392),(1635,1441214007528095785),(1636,563017030879158301),(1637,572025878663102526),(1638,14942159953224739758086),(1639,23623114769),(1640,869299739899117598),(1641,869298094457921700),(1642,1080994217999442092),(1643,9408956492909435797708),(1644,75264044833085625088704680),(1645,77380587498728999716487330),(1646,9076883578782177681577),(1647,193520556793885),(1648,9445872513900143411373),(1649,77380144848951916751347888),(1651,9445881522749269713084),(1652,9445881522749135503548),(1653,136347965202495),(1654,16644243543),(1655,13208440776058035019846),(1656,111225344823614089892069413),(1657,77075810226508329185181721),(1658,14094708658021262041135),(1660,1107991623957405877),(1661,210015244214303),(1662,3137817),(1663,16644489241),(1664,1135032458006888515),(1665,15089828501748629839881),(1666,1711436584052031547),(1667,1711436584052023325),(1668,9408965508355497582782),(1669,614076294861681134167680811156),(1670,572025878663102524),(1671,1603411766384828452),(1672,277330607695589446404865884176),(1673,25636626539),(1674,981897982156251301),(1675,9408979023553701462238),(1676,2941239),(1677,22012256297),(1678,195720251220004),(1679,34155733432787281847328776),(1680,114859759342597481028878381),(1682,14021128846212858519629),(1683,193522435891229),(1684,196819494387719),(1685,1085473625552068770),(1686,1139516820879220884),(1688,1603340847884836932),(1689,14611406631727425667101),(1692,103366442377268),(1693,1787976885251530756),(1694,13135667103081949831245),(1695,196819494412295),(1696,120960709066900),(1697,120960708026389),(1698,1261037035473543173),(1699,1477224662940590105),(1700,14094897809210108289103),(1701,14020088513049668231213),(1702,631425893670518123384370798754),(1703,1477234009393643528),(1704,2435204420304856203268),(1705,108312969494662),(1706,1441220604597854239),(1707,104465954168871),(1708,77380661434355418943291554),(1709,1333088032240345093),(1710,671089676161064968),(1711,968380035508920501),(1712,14094897809208564785231),(1713,990910128676315293),(1715,9445872513900143747292),(1716,463924093772234760),(1717,1720444884026376251),(1718,9445881522748665594029),(1720,1148557009375428796),(1721,99515802632220),(1722,7121271974300132548756),(1723,14905446628855839596585),(1724,8892375605650314944687),(1726,981902380337037398),(1727,77378373745326616365891759),(1728,77380144655277889709932689),(1729,1950128466028929083),(1730,176480140083262),(1731,209461327659056),(1732,76473745654667421699965096),(1733,572024230268117084),(1734,4686022496006085288028),(1735,210015244755054),(1736,117653515984921),(1737,66498484090639526938181777),(1738,77380661420849022000152751),(1739,1153061709319905485),(1740,117659958689817),(1741,563003285909954620),(1743,13577312604388260847633),(1744,1612350795918622799),(1745,1720444884228038718),(1746,4169459609949858037808),(1748,68915560935102388437680260),(1749,9335178527112722612397),(1750,120960977502356),(1751,8892375604550803300525),(1752,1153058409375654072),(1753,6493974569610265034833),(1754,75264524430416589580189750),(1755,1153058409979633848),(1756,1085497268072390820),(1757,9445854497302611009720),(1758,9334863232799689334808),(1759,1121526065091354820),(1760,9187519006128649724039),(1761,9335174032860353700024),(1762,77380587629366377950445736),(1763,13134545706772720951337),(1764,140204712665245),(1765,1130473331968671806),(1766,633901773380063927714825642046),(1767,1121527164602982497),(1768,1153058409308528824),(1769,633902378470036933849577357485),(1770,1148557009912316094),(1771,9408965514402811355326),(1772,77078245444448234050519202),(1773,226504764604424),(1774,1603340847884836900),(1775,563012082338471996),(1776,14020966716625669070893),(1777,9224480049372071608498),(1778,262470492369517728868474404903),(1780,9445881521099398504670),(1781,1067452079008948356),(1783,1153060609606557853),(1784,1139548160517439645),(1785,9445872513899807908013),(1786,1148557009375518910),(1787,8412679160296561352741),(1788,4787215711312213245700122248380584),(1789,1148554809747972277),(1790,1720444885033033783),(1791,9335137996365948010660),(1792,436893149018005529),(1793,34156213174253781957345348),(1794,71637304344289428509073540),(1795,1387141674270367764),(1796,1139548157295960173),(1797,77380661380311127192035536),(1798,77380144857966262831538351),(1799,1040457421158686884),(1801,1657386792661819409),(1802,1135039063399170237),(1803,2695489),(1804,13577312605486631624745),(1805,231452566929476),(1806,572017632325795902),(1807,62871706577752443885592712),(1808,9445854497302006735029),(1809,1117020816129425449),(1810,1126035161941237938),(1811,1107986125593821247),(1812,1107986675685179539),(1813,70126147164355531113824388),(1815,96723142191511191782031399),(1816,15238595941778422685775),(1817,968378385771675814),(1818,1148557009375502556),(1819,9335174032860353724600),(1820,1148524020201087142),(1821,1040432681274720425),(1822,1144037465621381325),(1823,22951944259),(1824,6491133718588424492176406040780825),(1826,8523233532201361793186),(1828,98967322140813),(1829,1031424932129874068),(1830,1441220604597878837),(1831,1033125766064871882756),(1832,4888635188481643205669913334481065),(1833,8523251547150365376678),(1834,9408911461862038323398),(1835,9224412492627606724791),(1836,2576128490155799620174094440783916),(1837,887308094182588581),(1838,72846488535441619373424808),(1839,139648178307159),(1840,5192923328738667914020240177209492),(1841,886453927976544622506294968326),(1842,1040457421293019305),(1843,1121496924677243037),(1844,9335137998564367016093),(1845,77380587633858430155210914),(1848,8449626711987856973988),(1849,107599010140683813456879657),(1850,563017030140698653),(1851,92369177993256),(1852,1139543210634780829),(1853,9408961009155191931064),(1854,1148554810351878313),(1855,1720444885033427047),(1856,1153058409375260841),(1857,1657386792662081584),(1858,1585335794821365789),(1859,53331011706888),(1860,74357498236005668575559814),(1862,131957302001805),(1863,15237866389980641550423),(1864,138003474841748),(1865,1992383481145001558020),(1866,1441221704109490207),(1867,49183504813245866964854251157456994308),(1868,3800466178931396231185),(1869,28791414881),(1870,1148557009173881015),(1871,9445872508950931800237),(1874,9445881518899099844731),(1875,75323056717894),(1876,1616862093402579047),(1877,633901773084767401552370876584),(1878,16711680064),(1879,188022327394355),(1880,4612194980717128286268),(1881,1612349146651205719),(1882,9408979012556504359090),(1883,9445872508950931742893),(1884,4612194980717128286244),(1885,572025878662840349),(1886,8412706204991989383300),(1887,4612194980717128024093),(1888,9445881521099197178046),(1889,16644751542),(1890,16644489369),(1891,1491097),(1893,1148557009912447198),(1894,1657386790648406055),(1895,122113314206249757130080309),(1896,4686022496006085288016),(1897,59152937974807478921969944492704645156),(1898,23623114829),(1899,2150175605558518084890695901233196),(1900,16643702808),(1901,16710811672),(1902,704536),(1903,31133566489221897969254408),(1904,136905304703000),(1905,1139547611097129129),(1906,544759510679549845812714553484),(1907,1445688469291941924),(1908,616566985904869154411413684248),(1909,77380439978821254500040758),(1910,136905774579814),(1911,262470492037476332790507159556),(1912,122113314174702019078856733),(1913,1477234009930588228),(1914,77378373754336014173970577),(1917,2213847999418284015624),(1918,13208377720165559361615),(1920,1040432131384664217),(1921,125351037165593),(1922,1031427681043259561),(1923,13503521126143398363185),(1924,1031424932129742981),(1925,135252279746723),(1927,9076870067985173766183),(1928,1121518917393236174),(1929,126450683011097),(1930,10920927384338698674184),(1931,1126035161940902037),(1932,11437445230550093045801),(1933,125908712800453),(1934,71335183677961894102401192),(1935,1062975421308903557),(1936,100617461989529),(1938,15089914069593136472110),(1939,1860056472005304382),(1940,2150190453584401461496005454520324),(1942,11363464594523139940357),(1943,20771337592410081520240230993746149422),(1944,119688342114800850189107244),(1945,1333091880732491801),(1946,227056064061478),(1947,311994441502579288907440308268),(1948,126457663250599),(1949,1387199398966370354),(1950,279808000370424893023302664236),(1951,5192923329041194462796328870584482),(1952,995348848325410876),(1953,572019281996030039),(1954,77380587629366378084737121),(1956,162730472669191),(1957,1612476690469806167),(1958,572025879535607895),(1959,6936846558870249725476322070962180),(1960,1035890043883544624),(1962,122113314269304002955452469),(1963,990907379897245849),(1964,11363649245956354228265),(1965,235852828254300),(1966,126457663250575),(1968,17614096554156082120614521895129235460),(1969,14610298723676822274079),(1970,1720444884832018511),(1971,2545947948336506118150),(1972,4237626170582651432904893260144566382616428548),(1973,188023401308247),(1974,122113314174702019414540329),(1975,10920927390935567114248),(1976,1585447395251560456),(1977,1720444884026400827),(1978,1477224662806372377),(1979,14647106653327127003140),(1980,123323420671532150286983234),(1981,1842020080779730948),(1982,1711436585125765173),(1983,517249969098023311461261407400700556984364),(1984,136895036579864),(1985,11806425149670295044141),(1986,1657386792661942317),(1988,14905541226988472623148),(1989,66498188942734347585355909),(1990,1612356293946564646),(1991,1860056472676524070),(1992,1612415117617307735),(1994,193528878342224),(1996,115465033918169381509677135),(1997,14020088513049668362285),(1998,5755951639738425180188),(2000,732949363068065805943653335046),(2001,1711436585125773371),(2002,202326246514768),(2003,869283249305419806),(2004,6789226075724599771238),(2006,1148524020133839001),(2007,262474118076966323544475885574),(2008,9408947469215426076850),(2009,1148524020133937305),(2010,74357498236005667501957255),(2011,1720513058714345599),(2012,9076667380160534036652),(2013,1333091880732368901),(2014,1477225213166403592),(2015,11363487112520941248532),(2016,123315119627687931564097602),(2017,1148522370866495654),(2019,14610330271413866733609),(2020,5132066196407398453069165263569008),(2021,1107989974287311011),(2022,9445881521099398504638),(2023,9445881521098123124919),(2025,9335183037310225391812),(2026,1085497268072390852),(2027,1062977070777999524),(2028,1148524020201087154),(2029,13577312604387119996969),(2030,123314344747334449559617602),(2031,1085493419445690537),(2032,6004321182253595136336352428212229),(2033,1720444884026253343),(2034,1387176309222187044),(2035,14905446628856040955950),(2036,114859316620739711664037924),(2038,101167217795220),(2039,1603338098971279396),(2040,9482775008696390312105),(2041,14905446628856040898589),(2042,72846303991414949198241954),(2043,13208332683068834242601),(2044,2150098845719558013830939430526982),(2045,77380587633858429484122274),(2046,85767745667097),(2047,12102523333613684621382),(2048,1603336999258103813),(2049,869299743725289634),(2050,13577312601638340788271),(2051,127005875413161),(2052,8560329690579155214505),(2053,77380587593326033643094178),(2054,1121523315171057833),(2056,8117414157133615865989),(2057,1477231810236170308),(2058,10883889788148015767558),(2059,75264155684703894810968198),(2060,628947897750361596845895303334),(2061,633902378470293655521213210786),(2062,15089733919008555704326),(2063,9372053976120137523348),(2064,475426708082689692630238068884),(2065,76775977064526833899610274),(2066,193530691453025),(2067,428359293447726618612752400430),(2068,1153058409308233897),(2069,9335097462319832473769),(2070,136349105725449),(2072,1139516820744904867),(2073,572019280922140680),(2074,13208440781556264263750),(2075,77380587539282836839481501),(2076,58337681405931764137042065),(2077,3023169),(2078,77078356174462170833584300),(2079,37783101282035265012547652),(2080,76471347307691621823561876),(2081,6789217066326523355284),(2082,1824032070549258244),(2083,520010609877152227081282126804169385082911),(2084,1002816059063739968965534875654),(2085,1612476699126849623),(2087,9408915964910768808070),(2088,446468079719961639672241948649216935002116),(2089,9408961001455388909737),(2090,3579082725450198777904),(2091,1603372184301789285),(2092,1117012568047149199),(2093,2150098845719631791801134055735300),(2094,1153058409173934249),(2095,9445854497301805334697),(2096,633883637574105654933947916441),(2097,1044936280432255139),(2098,1441214007528095789),(2099,626473226892744839257891913916),(2101,16644489303),(2102,631419243951253386574278500514),(2103,38387564232380473133367375),(2104,136902083084312),(2105,508967238280945744),(2107,15237839367829363499111),(2110,5192928284428645743144262272819362),(2111,1148557007965921437),(2112,67405252188283597323616392),(2113,49183728018801218013165088064927760390),(2115,1076464776895717551),(2117,1080995317645164711),(2118,8818584112559025389730),(2119,77380587593326032837787810),(2121,851279296895164548),(2123,16643711031),(2124,9335137974922786513058),(2125,2150158270771006118245676664365097),(2126,8560329707621518287023),(2127,16643711001),(2129,42041724014258893791073901641265717390),(2130,633901773564567400001813487778),(2131,77380587593332631719747760),(2132,9445872513898667016349),(2134,77380587593326032367927453),(2136,77078356138428975969394850),(2137,11363433067675876753413),(2138,77078356138405333248000157),(2139,193520556679197),(2140,77380144848956864553672879),(2141,15680241428790008881193),(2142,71335183677961894102442152),(2143,1139540462795194525),(2144,7748194942240954521428800699899948),(2145,4685936913316963606569),(2146,1441221704109383721),(2147,8892168410377017901201),(2148,633902378470275652120437309614),(2149,228701170335751),(2150,1139536614974398628),(2151,77378373754333265394868369),(2152,508960086958481428),(2153,13577871053489693007913),(2154,1153058409308151977),(2155,4685909887870908629023),(2156,9408884439714383716527),(2157,1008876141962338367),(2158,11363464594523139973161),(2159,138001461469350),(2161,15237582618667453521951),(2164,9408956470916921106580),(2165,2150098845719558013830938960642052),(2166,1441187619047645213),(2167,15089945617330784911409),(2168,124807321944247),(2170,1153060608063275196),(2173,1477236207812550661),(2174,89168609670513698986409990),(2175,16710893598),(2176,860289795288826018),(2177,37272797022480735233754175846124858267058357936157),(2178,9445872508950931792053),(2179,122113314269304002955452476),(2180,14905446626656480772125),(2181,8855473088856519794752),(2182,77078097640790622163222690),(2183,1387141674538803220),(2184,7748727293939270622022412823879742),(2185,7221154384979205387013652677926948),(2186,74357461319989076585472166),(2187,633901773564576422044139577501),(2188,141304224686144),(2189,124830483246286120871256151),(2190,1031432627436011654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d741a885231965 0x6763f4883907c2 0x4cc059892f0269 0xc347e48283033a) (w 0xf9a099c06f030e 0x233446984bf0506 0x47a099c1cf0266 0x4cc48e895b026a)) (q (w 0xb402e8027039e 0x230c4b289da823f 0x9c0e7811f125a 0x47e013850f005a) (w 0x2ab4099c50f039d 0xb40998026830f 0x1d443aa9102833b 0xc3406a805f00ca))) (q (q (w 0x21bc081810f1282 0x20e43f68a410932 0x12fc2ad883f1066 0x25144aa845f11b2) (w 0x1bb43498951129a 0x9f61a88a2c8383 0x23321a4c2bb1d56 0x16340e08a2d0082)) (q (w 0x13c438943598a1e 0xf9e6598eab0a7e 0xd2421fcb7d1199 0xd441ac850f0382) (w 0xd26016818707ce 0x22b21acc39f1ca5 0x233446288c90aea 0x26042ba88dc88bf)))) (q (q (q (w 0x1044ba810f12fa 0x704020c97508be 0x6742878349061a 0x1740c3811f0b1a) (w 0x2c4a08fc02d004e 0x61e18683e718d6 0x73c461810f12f6 0x47c287892d0d26)) (q (w 0x47e02e802d004e 0x9a0cecac9208d 0x436c5f341c18a1e 0x43c4bd830d0576) (w 0x7040e788c300de 0x252c4ed89d50506 0x1c5c02e802d0d26 0x2fc21a4c027023e))) (q (q (w 0x2e121f3c1cf0d26 0xeac4a0456d8082 0x1aac2c0457592b6 0x1042b688d28b93) (w 0x16341cf83e70aea 0x15b40f94041805a 0x22d422f88d283e7 0x117a0f9c1f312ea)) (q (w 0x58c09843e7917a 0x26c44f989e111de 0x2f9c14182790206 0x2f9a098c3e700de) (w 0x2f3c469828300de 0x9dc87541318262 0x1fb41ef83db0206 0x156c02f8065107e))))) (q (q (q (q (w 0x236445a84bf01aa 0x4c44a8894512aa 0x1040f982bb061a 0x163436581cf0b92) (w 0x143c38b802d0d26 0x9c08f805d0692 0xe7c36489728083 0x29043ba8ac9021e)) (q (w 0x2c54419840d0822 0x22ec037855b2066 0x266c25f81c1039e 0x250c4c68993132e) (w 0xb4365872d14ba 0x61a02ec041004e 0x2dcc5e889230d26 0x1040e78bd11176))) (q (q (w 0x143c016802700ba 0x19f4099405d804e 0x2f4409940d58e52 0x35402e8a4f1322) (w 0x9e01680270082 0x9c2868ced0a16 0x2f9c1cf8c72804f 0x2ec2016c2bb0d42)) (q (w 0x1e0c3d287eb1c5e 0x1bd2020c2830f02 0x2a6a02ec6bb0766 0x129c31b40d5881a) (w 0x1694109821c823f 0x1a0c36186c51af2 0x1c943128c5d1d82 0x12fc7d24131878e)))) (q (q (q (w 0x3fc4775413393e6 0x270a0b1c5bb062e 0x3ec63241878a06 0x61e0c389f68383) (w 0x15f411b864f0c0d 0x32345f68be30b52 0x329c4cb41f3886e 0x2a14379421392d6)) (q (w 0xece3138c9c8693 0x34721f3c7291e89 0x173c0cd8a53158e 0x15b628189ca88bf) (w 0x19222bac50312f1 0xc3c55c45c9a076 0xb54113814c8bc3 0x6340c7868e829b))) (q (q (w 0x17a602b8304844f 0x17ec311c38d0dd5 0x191e28589c88c83 0x424069464f8a02) (w 0x14044e4467d9602 0x86412181f08d5b 0x193a362c19b00de 0x129c333464f8cfa)) (q (w 0x161411a8f1c8cfb 0x5a406281428ddf 0x1be65c882fc818b 0x15942d7818b1c89) (w 0x1444091831c8e27 0x4c21c45118c9e 0x185437b464f893a 0x18c42188e548e43)))))) (q (q (q (q (q (w 0x9e41b38af68eb7 0x1e1e38486388ed3 0x1bac37486bd0e7d 0x1e4e1b690dc8f17) (w 0x32a404c52508ad 0x32f2416c4e30586 0x2a241724831897a 0x2166164835106d2)) (q (w 0x161a42dc3610291 0x166c386488d8b66 0x304217cc68705f2 0x8b410e8b6d0686) (w 0xf1c2d683f707e6 0x209c13484908687 0x52244ec20d03b6 0x14b45ab48b786c6))) (q (q (w 0x156c79a883291fb 0x252e79e8644925f 0x19924afcc0307e5 0x63c2d549618baa) (w 0x16f471549658316 0x25ae1d488f892d3 0x25c635e84db044d 0x26ae78c8d191fed)) (q (w 0x432250ac50f1271 0x22ca510c6910e2e 0x143c4594a15942a 0x293e14187e09467) (w 0x205253cc5f31b71 0x44744496b92d6 0x404a543c18f0316 0x190c7ff4a8988ea)))) (q (q (q (w 0x6242c246438bbe 0x1a6c4b84a97831e 0x1af438c8c4692e3 0x2a9e25f8e849547) (w 0x18ac558c43909fd 0x1a6c38787110d0a 0x2b1e24e84389573 0x2b5648f83891a71)) (q (w 0x2b322c9c5931d05 0x440058815062e 0x385c1ef4acd802a 0x26da56dc283176e) (w 0x2bae00880150016 0x1f8257bca4f0b25 0x16bc2dd841f15b6 0x4400580150b4e))) (q (q (w 0x2b6e50a818f0316 0x2c00a85bb15ed 0x13ec1134af78022 0x2a1c4b2893d0d7a) (w 0x2b6c3068af70dee 0x25c440944fb8d26 0x1af411384d5141e 0x208c6d1893d0d22)) (q (w 0x20cc5148a4109f6 0x4400580150ab6 0xf7a113c939097e 0x2c00a8323149e) (w 0x3e41cd44d58022 0x135427dcd3905ce 0x20fc3f68e4d123e 0x86c0c4818d041e))))) (q (q (q (q (w 0x89c49d893907a6 0x1294566891c89ab 0x24f449c810f084a 0x39343f18a411476) (w 0x208e113893b142a 0x208c4b2c5031025 0x4400a800b1272 0x2054087892a9047)) (q (w 0x208c48f8e670a06 0x2d7429688d70312 0x89c49d8a1509aa 0x24e400880150016) (w 0x13562818a86844f 0x1a4c56d860d15ee 0x89e49c82271262 0x12411c50315d5))) (q (q (w 0x2fec00e80bf021a 0xf840938b5d0296 0x2cc3f487811072 0x1f84407806f0506) (w 0x24ac54390170b66 0x5449886931046 0x63c0c580110016 0x63e5758a15124a)) (q (w 0x54186810f1029 0x247c27d80110016 0x86c0c4818d041e 0x2852107c3d3142a) (w 0xc5c7e5421b821e 0x129448e821b102a 0x24f43488a21041e 0x5431e8f43084a)))) (q (q (q (w 0x285410a80110016 0x16341138aeb073e 0x634182418f831e 0x204c34a896b0316) (w 0x4400a800b031e 0x636113839f15d6 0x24e418986971e15 0x440058015102a)) (q (w 0x28ca0c6c18d1246 0x544db818d021e 0x2c4b280110016 0x63649c8011002a) (w 0x26da0c7c2490c89 0x14945e3420f8a06 0x86e1cf8e4c842b 0x2ad45118b8b1641))) (q (q (w 0xa0c5fb42278342 0x1efc21e87c489f7 0x634285892c887b 0xa1e14383e0831b) (w 0x54005818d136d 0x10ec2b7418d8022 0x1a5628788ca8877 0x26641b6819f1fc9)) (q (w 0x14b46b984f48fc3 0x8ac62b480f8a46 0x35f44828694902b 0x116c2338461041e) (w 0x172a22dc9b7031a 0x119e2d785a503ae 0x10c43478521002d 0x3d9c09345cb8aca))))))) (q (q (q (q (q (q (w 0x161c2d88e148d2b 0x6d478f83071a16 0x392c15d8c650836 0x137483348238aca) (w 0xb743bc84f50d0a 0xd3246bc1cf05be 0x235a48ec75709be 0x87438986351e36)) (q (w 0x1a8449c86c10d7e 0x18c429d873e923f 0x15f446b86e90dca 0x16bc2d585b10afe) (w 0x247c3a289b703ba 0xb740d981b50aca 0xb760d783310d42 0x1d1a198c6c31c49))) (q (q (w 0x92c1b9457d81a2 0x295c663424b8ac6 0x19921b9c3690dae 0x200c7ac48d7894e) (w 0x3fa2401cab5145e 0x133a48fcab5145e 0x2732267c06500be 0x282428785031cbe)) (q (w 0x12e4294855c9247 0xece21883b2924b 0x83411582370c75 0x2ec25180b08457) (w 0x1cdc6dd44a382f2 0x24b648f88348c77 0xc4c31d493196ba 0x17d42c1463b8d2e)))) (q (q (q (w 0x300a4b2c5bd127b 0xd8c3d1496b852a 0x2856141859292e3 0x7de26081f7143d) (w 0x28ce7dc82c10439 0x21fa51dc06f17dd 0x179c36b4a4f8aca 0x33347784a5786e2)) (q (w 0x2b6e6668d76959b 0x2232237c46f0825 0x3443a8488d8aca 0xacc21e8f5895d7) (w 0xacc06b8b5a95ef 0x258c28782c695f3 0x20ec42442c78a06 0x2c06141818495ff))) (q (q (w 0x1242582c4cb214d 0x3f244ec89d15ae 0x5e46c040fd800e 0x211421d8a52969f) (w 0x158c4408887158a 0xb1e163896e8877 0x2d7e3488c4f0185 0x2dce0bb8b8920c1)) (q (w 0x25ae614896b1755 0xd3434785210bb5 0x2e0620f84e0869b 0x2e2614b8c972149) (w 0x32a5c5cc7d1439 0x1a7c1d940cb858a 0x3c6c2fa8fd4858b 0x19402f8b8c8767))))) (q (q (q (q (w 0x2e863928de89723 0x3dd25d5c3ab0de5 0x1a56037810d0d2a 0x1bda5e3ca111535) (w 0x1cc45c446f78762 0x1a6c49b880c9713 0x1c7434d907c926f 0x24de38e893697a3)) (q (w 0x38f25f3c68d09fd 0x1a6c68b4bef88b2 0x2fee1568ef497e3 0x2fc6315854b17e1) (w 0x1bd2162c5b10589 0x1c646cb46f18de2 0x1124021842e9823 0x12cc2a940438886))) (q (q (w 0x110e34d8596885f 0x402a2cbc6a31c51 0x3ddc5e14c258e62 0xef2616c619141e) (w 0x94c19b8a9b06ce 0x1f7c35986f51b1e 0x3c07e46f58faa 0x1f7e20d8d4081fb)) (q (w 0xf7c1f083ad1e5d 0x9a43ae4c319aaa 0x312e35e870f1cd6 0x312a627c4b30ab5) (w 0x2a746ec4c578e32 0x31765c88bc2953b 0x40aa632c2690c71 0x15f2634c5650b6a)))) (q (q (q (w 0x8b4880457d81b2 0x35c472422d8682 0x258e4b183419182 0x394422c849d12c1) (w 0x1a2c630829319ba 0xc8c2e185030186 0x34fc61649618d26 0x15cc507841109ae)) (q (w 0x288c583885106ee 0x3d342b188911126 0x30b4208801e8ae7 0x3acc1bb804709ae) (w 0x10942b98c85141e 0x2bc458388911446 0x3e442b1889310a2 0x224c42888bd0b1a))) (q (q (w 0x28a433984f8803f 0x41482d4573958a 0x4145c6467381fe 0xe8c3a74c2d81fe) (w 0x13943634c73875a 0x1b1e134830489cb 0x308635081db1842 0x31d62b286a11239)) (q (w 0x161411d80e905d1 0x15940ed821d0366 0x31f663a80150576 0x1c1c2c285f718c9) (w 0xc04347821d05be 0xaec0648c21060a 0x21fc2538c75002a 0x1a842b28c7d0b4e)))))) (q (q (q (q (q (w 0x161411d82e88193 0x308410e42df8366 0x5463a80c905be 0x24d2064c2bb0aca) (w 0x24ec0c4818d14f2 0x3c6c49e80128313 0xc141a5868f09ba 0x87415d85a3181a)) (q (w 0x2a1c2b28d791b5e 0x26da1a5c6270d42 0x100a253c1dd036a 0x129a201c5870db2) (w 0x7742018651086e 0x1594064834b0b56 0x354c2c186a1150e 0xd2c2d581dd0806))) (q (q (w 0x1a8454380c90aca 0x10140da84028697 0x15942d385a503ba 0x129e3508a870192) (w 0x6d42d1c45b1021 0x13b42c348118806 0x2aec34781b305be 0x30841828ad70e0e)) (q (w 0x159440881dd10fe 0x1a8454380c90576 0x10dc4db42df894e 0xd2c16f44ed8ca2) (w 0x13b42d242df894e 0x6d46a984050b06 0x159406484031022 0x10dc49c40c98d42)))) (q (q (q (w 0x24d454b85a70ca2 0x1594064818b031a 0x10d47da40c98d42 0xb7c064834b8d42) (w 0x63449a40c98aca 0xaec1858300831b 0x100e67689c885bf 0x16cc67644a78b66)) (q (w 0x3242cf86a105be 0x106020812685bf 0x3242d982df1391 0x1474243800c85bf) (w 0x502276c7df1e3e 0x147620a84f50a82 0x1d5c48e85cb0a42 0x2a8434784ed080a))) (q (q (w 0xb7c21a843109b6 0x63415d85650d42 0x147216fc0c90b62 0x1e2a202c52109b6) (w 0xe5c3008d2d0a86 0x152c38985db0282 0x140420280170956 0x1d5c48e84ff0a42)) (q (w 0xb7c06485b30b62 0x159415d84db0d1e 0x121c70a44058d42 0x6d478f82e90db6) (w 0x1c1463244878fbe 0x13fc2d78e330956 0x121a276c6a103ba 0x3a4202448781f6))))) (q (q (q (q (w 0x1a3c2768487041e 0xaec2b286a109b6 0x101616f80c90b62 0x121e0d9839305d1) (w 0x87438981db0d8d 0x16c40c682bb0d42 0x502276c2df0192 0x13b40d982e90722)) (q (w 0xaec3ab891d0a42 0x1594350874501d2 0x147684f89c88283 0xd1c10e8c670e25) (w 0x176c2318638868f 0x32418584a688c7 0xd1c1724587880a 0x1a84347858717be))) (q (q (w 0x16c40c682bb0aca 0x1ba21a3c2df0192 0x129c06445878a7e 0x6cc73844a7880a) (w 0x18e455d8fc28b3f 0xaec35081dd0b5e 0xb7c06485b1031a 0x167c276821708b2)) (q (w 0x129a2cfc565082a 0xd1c2cf84071e12 0x50406485b1031a 0xd1c0798402868f) (w 0xd1e20280c90b66 0x400c1bc81b319a5 0x4c1988c64894f 0xba406680408b3f)))) (q (q (q (w 0x1a8401682dd1626 0x63425382df0576 0xa0c03784051392 0x16d44ab85b11402) (w 0x1bca016c0c90b66 0xb450386b3157a 0x255c5008a090506 0x129c4ce859f0c62)) (q (w 0x16d415d839f04d2 0x18341a385b1031a 0x159435081dd0b5e 0xb606485b305be) (w 0x28045048b011229 0x18342da85b112ae 0x16cc16f85650b5e 0x267435081dd0192))) (q (q (w 0xbf418380c90b66 0x1a840ee82bb005a 0x18c41988012805b 0x16cc01688ce8083) (w 0x7742d780410192 0x159415d834705be 0xc2c61e402d8d42 0x13b2016c2bb005a)) (q (w 0x208c17486010702 0x3ec78481b51e3e 0x15941a3802d0b46 0x3242d985b10576) (w 0x249c643402d8282 0x161a020c2bb17be 0x2aec63490cd2126 0xb42b286a1060a)))))))) (q (q (q (q (q (q (q (w 0x3262ff86bd03ba 0x161a0a0c5652199 0x8cc83641b58d7a 0x15940a081b52126) (w 0x32416085ff005a 0x29402c40c98026 0x14e424584c9010a 0x3f40bc8086810b)) (q (w 0x24c2052cd410916 0x281c47889d706de 0x148c2a0896f1402 0xbec19983f5014a) (w 0x136c27f87090dfe 0x18cc5f580850a26 0x6440ee86a10b5e 0xb42b285891c92))) (q (q (w 0x25c450340859cca 0xe7c1e3896f133a 0x4a461e82fb0562 0xf1c1f740a583ba) (w 0xa0c2ac41298622 0x255c500899d13ae 0x183429180a50252 0x14340ee86a10b5e)) (q (w 0x26745d988f0814b 0x1a1c387839f12de 0x23f20a0c7410562 0x281c47889d7107a) (w 0xc141cf896f133a 0x2bc0b481290282 0x1cc02c81431826 0x1434052848b010e)))) (q (q (q (w 0x84440a80850a0a 0x6448498e49036e 0x4c0168f1b0b12 0x15943508beb1cca) (w 0x168c0c680c903ba 0x216886821c80e7 0x16bc31980730c06 0x4c0ee85650d42)) (q (w 0x160a039c18d0b46 0x87430180879e36 0x1c3416085990c66 0xf1c39390df060a) (w 0x212052c5650d42 0x16d470790d90356 0x157c24540858d42 0x3f46fc809502d2))) (q (q (w 0x2aec27a81430c06 0x303c17d8acb0582 0x3c6c29c80850666 0x29401685650d42) (w 0x63428581dd0026 0x36fa042c5a300e6 0x403478d888d1bd6 0x10d401680850a26)) (q (w 0x2232039c5a300e6 0x159478d80871c0a 0x12146df40858b66 0xb0455940a58912) (w 0x3263028622815f 0x50665f810d1719 0x155c2ad85251dad 0x158461a41439daa))))) (q (q (q (q (w 0x28741298d8e836b 0xb7e62a818c85bb 0x1e1a198c71d1889 0xf142f0434784d2) (w 0x3ae0ba80ea87eb 0x35b2202d0311689 0xf1425344898e32 0x62e0c58c40894f)) (q (w 0x5ea0e9c71903a5 0x1c5c0f9417b8a7a 0x4c634e813083e7 0x217217cc59d05f1) (w 0x1cc479f44c98b9e 0x1067f6804089db 0x20aa29cce3f0c95 0xda447e447188e2))) (q (q (w 0x119e35084668a7b 0x133a2acc6a10601 0x344c37a44cf80de 0x67668e819c8abf) (w 0x4fa109c5cd0425 0x2aec64f413f8586 0x2b645b445878d3a 0x166600685a28b13)) (q (w 0x16767e088670de1 0x3a522cfc20d18c5 0x122a2d2c7af150a 0x2ac2245c0950bfa) (w 0xbf22e5c6a3001e 0x205a2edc3072006 0x23c0b445e18d66 0xeac09b8baa8c07)))) (q (q (q (w 0x188e1898b52826f 0x192e1d88d851d29 0x1a2c1608fdf0439 0x1b6e5878df08d8f) (w 0x1116223846f0889 0x2274442446f8fe2 0x75c82983170d16 0x1e1441f8e308de3)) (q (w 0x65c0a846f38ef6 0x1c7c3128b5e82a3 0x1bd67a189ee832f 0xf4c3488a5b20bd) (w 0x143c50347078652 0x1c9e15d8adc8e27 0x374a3c3c5431ac5 0x29040ce47af871a))) (q (q (w 0x1bc5c9419d9446 0x204668181268fe3 0x1ec45c88fbd088d 0x1886310886110c6) (w 0xd5c1d28c7b1f45 0x113c69290508f63 0x353a227c7550b3a 0x320444648158842)) (q (w 0x3ccc0df819117d6 0x1bc5788b2f03de 0x208e15290c6902f 0x125a415c3b11675) (w 0x29048628f9b1f32 0x20cc3f68a2f1452 0x20f6359883f106a 0x125c54d8d831131)))))) (q (q (q (q (q (w 0x9e46c38f9a90bb 0x2a1416e486386ce 0x20ec718487fa18a 0x1da2442c7e30fd6) (w 0xda475f4195832a 0xda4296905491fb 0x20d43378b10923b 0x386440b886c9263)) (q (w 0xa0c25f8dcf0c1a 0x1bb41768162902f 0x12cc2108b1882c7 0x29c242ec85d126b) (w 0x133c419493989ae 0xd5c1b38c169277 0x25be0338b16927b 0x395a098c5b10261))) (q (q (w 0x1d0254bc21d16da 0x11cc3674aa18d7a 0x297a239c5290aa6 0x12a47ae4ab18a4a) (w 0x2e424080968953 0x25e10682951916 0x32ca240c50f1391 0xde41634ab39526)) (q (w 0x2b2e1c482c6957b 0x282a56cc4751745 0x1dfc4684add9e86 0x1b0c3874b018e26) (w 0xc2c0204b118d32 0x45c7274b178cfe 0x25c45ad80250222 0x2d72088c3a90566)))) (q (q (q (w 0x22c05a411796aa 0x2da62a58cd6968b 0xb1a5c9d03517b9 0x421c31b48e391c6) (w 0x1a1c6eb89110956 0xf1c17f858d078e 0x12fc3ee4ba38d3a 0xf1c2cd82fa9767)) (q (w 0x166e34e87230d5e 0x27ac4538c910fb9 0x2444306859b129e 0x2e8c1e38fd90d0e) (w 0x229e00f8a1c8b37 0x253e07b80e70b45 0x2b9a5d1c503138d 0x3446574ae78d66))) (q (q (w 0x194e32990bc97bb 0x95a5cbc60d172d 0x32ac175425799ea 0x1ffe1c487ff14c2) (w 0x19e2607c307058d 0x316c1634679856e 0x13e02782fa9843 0x2aca59acb35058d)) (q (w 0x1cc418384050712 0x13d42f58ee4860f 0x5ac3428521069e 0x76404f826c869f) (w 0x9b638988d083b3 0xef21c4ced50f6d 0xe0a1dec7ab0fb6 0x10164bc83838a1e))))) (q (q (q (q (w 0x17ae39b87230c71 0x16cc2b286091119 0x12bc3e14609836e 0x37e10680df0c72) (w 0xf8231cc72d1c41 0x140c20245c98b92 0x1f0e06c8f60880b 0x1f245838eaf0599)) (q (w 0x1f6e6c788991126 0x3efc7b990c50f69 0x2ad452087eb0b3a 0x1dec3c186f30972) (w 0x1bc0938b4b0efa 0x43147f3895c9567 0x20ec76a859c92bb 0x1f8c3f588851482))) (q (q (w 0x3443a8875512ba 0x272c0868ab301b2 0x2ace4fd89b90a06 0x282c31e860d0b1a) (w 0x16cc2b280c311ee 0x30d64ac802d058e 0xc5c363c6c71c75 0x62428788d1186a)) (q (w 0x6262b285b31af2 0x417432c90630d8d 0x15942d98d79062e 0x1b1e0ee82fa8cb3) (w 0xb0c4b88d53073e 0x64401682c70562 0xe7c1a48e4c986b 0x248c3598c3505fe)))) (q (q (q (w 0x194435585830b0a 0x30c47b860d0d26 0xb416385b30aca 0x13a45ca87448693) (w 0x354c23d8d1509e6 0x189c34985850cd6 0x30c01686590ca6 0x5a328c5b30aca)) (q (w 0x17d410e911d09ca 0x35e434986510bee 0x16cc2b280c30c4e 0x5ac3ed88e489cb) (w 0x397437781911246 0x2dbc57a85dd0b0a 0x3c6c6f186b10a42 0xe7c27984ef09d2))) (q (q (w 0xd2c6e08305083e 0x183434984e503ba 0x19641b1862711ee 0xb1c2d985650186) (w 0x8720b5c349005a 0x25942fb800d15f6 0x1a4c0b58dbf12d2 0x30c32c86271af2)) (q (w 0x5ae01685b30aca 0x1f6c272c8b7120d 0x354c0c889230696 0x17dc20f85830b0a) (w 0xb0417a821d17d6 0xd246e8816b0586 0xd8c6bc88f70c1a 0xb1c2d985650186))))))) (q (q (q (q (q (q (w 0x16cc34984d5005a 0xd2645b88ae82d7 0x1356163850f11a6 0x25220b5c16b0311) (w 0xd2c4e38189902e 0x1d2a274c5b30aca 0x386a277cb7d102e 0x3864592886d0816)) (q (w 0x22d403984bf08ba 0xb42878ee109aa 0x16cc2b280c30c1a 0x107c219800f02d6) (w 0x1c0439e40739b82 0x1a4c18c8dd105fe 0x16cc2b280c30aa2 0x21446544338586))) (q (q (w 0x1d1426a86c303be 0x1a4c03985a30866 0x5ac1e98565005a 0x10ce28788d080e7) (w 0x5a039d00d00e6 0x118c36181df010a 0x8342b286930e8a 0x21601686090422)) (q (w 0x2142d184ef09d1 0x1594061900d00e6 0x155a039c16b0b66 0x140c03941df925a) (w 0x84640b895880e7 0x2dc41f086711dcd 0x1722108c21106c6 0x844219887b06c6)))) (q (q (q (w 0x1774061860d089a 0xb1c44681b10322 0x10646df850f005a 0x1cc0b585650b66) (w 0x31e40f38a1e8423 0x25544548363163a 0x6c40c882111406 0x6fc01682c7111a)) (q (w 0x30342d584190a1e 0x16cc349800708b2 0x1cc281816b0aca 0x79c02980b483cf) (w 0x30342d581db055e 0x22340d8802f0a06 0x1164052841908fe 0x15442d985650d26))) (q (q (w 0x1cc003816b07a6 0x29625084cc80a7 0x16cc2b280531651 0x2272029c07302d6) (w 0xc5c0eb8e6502c6 0x3e5437340738b66 0x21cc41d85c906a2 0x1cc0c4416b8c92)) (q (w 0x14c0e788c1138e 0x10142878503005a 0x3ab4202805307ce 0x1ce202863b00a7) (w 0x3704594808508c1 0x15942f58ad708b2 0x1c8c396818d0b66 0x3032042c3131ba2))))) (q (q (q (q (w 0x18d41348beb0d8e 0xc4c281808503b6 0x16cc3788e3a810b 0x1cc02980850626) (w 0x10142d985650186 0x14c285875e80a7 0x21628589bc80e7 0x14e029850300e6)) (q (w 0x1ce2d182c31549 0x2422029c50f00a5 0xbea0c4c3630b4a 0x40220f3c1d7062e) (w 0xc5c0b1826915ae 0x75c24881e70b76 0x3ac20b1c5bb062e 0x1ff4652421186c6))) (q (q (w 0x19420880d9044e 0x58e0b18404844f 0x1152134c50f1171 0x2bc434a42af821a) (w 0x2cc7ed878110da 0x177c00184bf11fa 0x2eda1f3c2c900de 0x1ff410c90830096)) (q (w 0x10160cd806f0f42 0x50220cca8d1535 0x1ad451a444d8206 0xd7413a8a9a88c3) (w 0x2f2c206842106e2 0x2eec5e68b5108c2 0x177c03784bf0a5a 0x2c64210877488c7)))) (q (q (q (w 0x85223fc06f097e 0x103441a847f145e 0x177c58a855b0822 0x140c4bc80271312) (w 0x12fc28788b900de 0x25044c0897512f6 0x14c4be898502c6 0xc4c45d44cd8a16)) (q (w 0x30f422d44d58632 0xaec07780e308b7 0x13a61b387b481c7 0x1b245f08bf919b1) (w 0xabe13b82ae89df 0x30fa290c3cd187d 0x149442e45b3878a 0x1acc686887f146e))) (q (q (w 0x9e413881428b77 0x3b822e4cd5507c2 0x17d65d185eb96fa 0x251a17bc2f716bd) (w 0x20543628f330cea 0x2cbc13d8f590a4a 0x2ad4511880315e2 0x1bc0cd87e50fce)) (q (w 0x18261b18a2c8bef 0x1bc05988390ab5 0x18d630489e5097e 0x19341a886851c11) (w 0x21d42a18cc709ea 0x3344b187e90816 0x13ec0598b7b10ca 0x37dc4df84bf00de)))))) (q (q (q (q (q (w 0xb1c1418635039e 0x13ec3d98c0489f7 0xc4c18c85f502c6 0x18d602984cd061a) (w 0x230443b81cf11a1 0x14c31a88c509aa 0xc3416383190bea 0x20548284635899a)) (q (w 0x21343f083be8c93 0xf84726810904f6 0x1ff43f687c9145e 0x12fc0818649100a) (w 0x14942ef822706c6 0x3df41df46518422 0xf847268109109a 0x20143fe87ed145e))) (q (q (w 0x19221dfc5df06c6 0x19440cf83bf0206 0x14942ef8227097e 0xabc1f042118422) (w 0x3de441f87ed0f92 0x177c11383631ef6 0x2564092c211024a 0x22d44a189490e36)) (q (w 0x18d44a88945129a 0xc642fa816300a6 0x133418682c70626 0x13dc76e42118a06) (w 0xefe1e387ae855f 0x2a9417d82f91b61 0xb1a17cc723078e 0x16cc1bc46358006)))) (q (q (q (w 0x26fa1bcc2bb17b6 0x16ce02985031e06 0x2de468e82150c91 0x1e843d38a23145e) (w 0x4343a8879b1f42 0x444a324c06f0206 0x25ac51180df0d4e 0x2c0c17c82a102f2)) (q (w 0x263c45188e5080a 0x6342c68649030e 0x34042818211099a 0x89c25f80530d96) (w 0xd6c0cd85df134a 0x37e2fa887d06de 0xd3a17cc71b0efd 0x150c6f789671d1a))) (q (q (w 0x272c4b1872d071e 0xb2417c80cd131e 0x1bc25f83030246 0x48c27d85b301be) (w 0x58c2fa82c90a06 0x52448340df80a6 0x10160138eda85f3 0x101483888770865)) (q (w 0x37c2fa805302c6 0x13ee28788c4880b 0x101602980df080a 0x14943ea861520dd) (w 0x2a3440d8acf0a52 0x2f222d9c4bf0d66 0x1c8c1e383f104de 0x143c46485b311a6))))) (q (q (q (q (w 0x21f41a8836d06b6 0x12fc76d88bd0bbe 0x143c45745b38866 0x3b6c01385b28c93) (w 0x1c8c1a186ae8b67 0x37c2d943438d26 0x14c0b184cd0422 0x37c27d84050bea)) (q (w 0x9c4a440df80a6 0x156c518884c880b 0x166a2d9c4bf12b6 0x16cc1a1c34302f2) (w 0x6345a8852d11b2 0x1dd22cdc4bf0bbe 0x206c51b85250932 0x256c2ad86b31066))) (q (q (w 0x12fc2ef894512a2 0xdbc46c83431292 0x89c09289430b36 0x13340c6850f116a) (w 0x177c4a4894512a2 0x844281840512b2 0x14c06f894d0bea 0x143c73b40df82c6)) (q (w 0x3a422d41259292 0x89e15d83791b52 0x28dc208852508fd 0x177c3598b15146a) (w 0x26844cf84bf00de 0xd0e4c68993132e 0x12fc5a58ba51459 0xaec0c682270686)))) (q (q (q (w 0x42ec45d4343804e 0x177c2ad82271072 0xd0c462826d097e 0x4942878027031a) (w 0x89c0018edc844f 0x2472113c2c7024a 0x23a41a1c283097e 0x14b41b943799326)) (q (w 0xdcc47083e686e7 0x23f445643738bbe 0x118c46f437386e6 0xdcc45d898d132e) (w 0x1484630850f06f2 0x4940c689530576 0xdce0c681351602 0x3f6c2968ca310d5))) (q (q (w 0x6445e284bf11ca 0x23040718bb905ca 0x26fc4e580030bbe 0x14844a98373131e) (w 0xaec0928227026a 0x84428180df058e 0x13340b1818d00a6 0x143c46140df8bea)) (q (w 0x4d62818b8681c7 0x37c0b1c50f1186 0x140c4de40df8a16 0x58e2858162831b) (w 0x25e428480031171 0xcbc0848cd08007 0x36d40cb850f1172 0x37c2db858d1316))))))))) (q (q (q (q (q (q (q (q (w 0x8460b182c903c6 0x29045bc9001089d 0x1e9c5118a2f0cf2 0x6fc10c87a10f3e) (w 0x107c210842709a2 0x89e03786b30b1a 0x9ec66781511a21 0x288c41986c51e66)) (q (w 0x206451487a90f92 0x158411384f91042 0x37c2db863d0186 0x25f40cd898112ea) (w 0x5460b1821100a6 0x9ec7a48d4b1f5d 0x28bc3628f330432 0x226444887a90f92))) (q (q (w 0x16ea113c06f0336 0x18340a883630ed2 0x163403782271b1e 0x25f40cd898112ea) (w 0x844359816300a6 0xb1a0a8c57504d2 0x20f424740038006 0xe1c180028423)) (q (w 0x5460b1815100a6 0xe029800302c5 0x43449a80d91ddd 0x135c0378ba9146e) (w 0x26044ba816309b2 0x25f40a8866f0cee 0x9a42ba800300a6 0x37c39b90288007)))) (q (q (q (w 0x50a0a8c0031282 0xebc1d2845514fe 0x3932113c36317d2 0x1d4422b8f89110a) (w 0x89c06c80d10eaa 0x149408686b3146e 0x297a113c3631a1a 0x290441d8d8f1a92)) (q (w 0x8247cd88811112 0x343451b8525044e 0x25d41b1850312f2 0x2ac21b9c6b31302) (w 0xb747188557146e 0x220452086b31b1e 0x25821bcc8891076 0x3e4821820d0c52))) (q (q (w 0xdcc1638e7511ba 0x18f42c68db50d66 0x25f4365892101be 0x9a4001894100a6) (w 0xdce0a8897302c6 0x89e11383791f35 0x20ec2ad84b11c15 0x39345b787eb0bba)) (q (w 0x262c38f8197073e 0x16dc31e858d044e 0x25f44c0897501be 0xd8c0b1826900a6) (w 0x25041b98323058e 0xde60a889730006 0x68441d8c4f0ee9 0x2d5c4b887eb0a52))))) (q (q (q (q (w 0x262c0cb839f1c9a 0xde433886b30d6a 0x26044ba80df0b6e 0x58c134805312fa) (w 0xdcc19182c706c6 0x5444b980031282 0x54673a88dc8007 0x73a001c0030ae9)) (q (w 0x14c013850f0646 0x37c34985b71c6e 0xe2ba80031312 0x43140a14373a1aa) (w 0xbe21bcc06f0ed2 0x42b46bc90f506a2 0x1bc39788e50a86 0x26fc4e68c051182))) (q (q (w 0x14c0e790b11292 0x16dc21b82c702c6 0x37c6db831906e6 0x34f42ce41cf8006) (w 0x288c520883b0eaa 0x1e843cf87a701b2 0x66c0818f3317ee 0xe0e0378935021a)) (q (w 0x2a1c0e782d70865 0x37c2db86930a06 0x9ec3628142839f 0x1e1455a87a5107e) (w 0x1bc3b4877d0f02 0x8640238e9685af 0x19cc10543e780de 0x39341f08379048a)))) (q (q (q (w 0x2ad441d87e904f6 0xf9c3d087a70f4a 0x1da477d80d101b2 0x37dc602836300de) (w 0x16344a489bf1346 0x36dc1b9816300a6 0xc21b82c7039e 0x140c0c380df0b6e)) (q (w 0x400474944059db6 0x432c44385c9108a 0x247c36987e5106a 0x19c40cd82d5117a) (w 0x113e1b18f590cea 0x26c3068af10935 0x1d3c06184b3102a 0x109c3b786890f5a))) (q (q (w 0x37420585ed00c2 0x400459c85711c9e 0xb54066827b117a 0x3d6415b86750336) (w 0x14b4294852306c6 0x232426a844f0a4a 0xc6445a8053118a 0xb1c6db840506e6)) (q (w 0x37c2db8003086e 0x3792030c163039e 0x3eec6ad896f04e2 0x1ea45bc90cb1c9e) (w 0x18442588491446 0x113c294852d0a4a 0x232416a8f59056e 0xb1c26a83630336)))))) (q (q (q (q (q (w 0x23140e785b7086e 0x58c1b988b500a6 0xc6db8319080a 0x1724457406181be) (w 0x1f1c55a883b0fca 0xdcc45a88bd00c2 0xd8c0b183191192 0x10dc1638db709aa)) (q (w 0x73c06f85b70006 0x20d44488ac280c3 0x36421687508137 0xb541098acf1536) (w 0x26c55a8a2f04f6 0x218c43f8a370a4a 0x1acc1b181031636 0x3761fe82c70336))) (q (q (w 0x132433b84510421 0x26c55a827b1eb2 0x1f6c4318a370b9e 0x149443f819b01ba) (w 0xb1c35983631636 0x25745428d8e8137 0x37643f87d514be 0x2d2c05f904912b9)) (q (w 0x37425988850de6 0x26a44ef85290a4a 0xd8c04d8b1b021a 0x26e03786b3058e) (w 0x25144a682271285 0x18f4029858d12a2 0x101403086b306e6 0xb1c6db8313039e)))) (q (q (q (w 0x16dc0b18003086e 0x26c48040bf81be 0x18f4029858d017e 0xc4c2db843702c6) (w 0x73c00180df1b6e 0x9ea05fc061080a 0x82c3d080dd956a 0x39341f083e7048a)) (q (w 0xb5c3b485f701ea 0x27f40cd810300de 0x16344ad89e71376 0xd8c202837300a6) (w 0x73c2db8437058e 0x36dc18980bf1202 0x58c030800301be 0x107c2588e00839f))) (q (q (w 0x2aec17b8b6311f6 0xb7c0e78625032e 0xdcc0b185b7017e 0x18400180df1b6e) (w 0x18620280610212 0x2fe313843109a1 0x220a0cbc0f90081 0x73e06f80610e6e)) (q (w 0x41c2108c2530991 0x37c0308737039e 0x1ff468d83e6839f 0xde2129c19b0f42) (w 0x1e9c3d2883b0fd2 0x288c13d840107ce 0x34406c8253156a 0xd8c037819b1df6))))) (q (q (q (q (w 0x26fc46089490c6a 0x58c029858d0a06 0xb1a15bc187039e 0x241a17bc003200e) (w 0x58c17b88b70a06 0x143c15b42f7839e 0x184394856d05ee 0x1c7c81142b781be)) (q (w 0xadc27b8693150e 0x37c03080030b6e 0x65e0cb84ee85ef 0x1a4c38f873700a6) (w 0x184394800305ee 0x15f45ad431981be 0x218415a8353074a 0x9e41388f070992))) (q (q (w 0x183406185610706 0x163418c82c71566 0x4344fd89b90c7a 0x73c02989e5126a) (w 0x10cc17b895900de 0x18439482b70b6e 0x184355816301be 0x2544113894c8187)) (q (w 0x1f8c10d42278d66 0xc06f911b03ce 0x79e06182b7039e 0x26c0f38945044d) (w 0x1cdc31e80530b1a 0x30c0e780df00c2 0x26e0b182b70592 0x73c06188b70c91)))) (q (q (q (w 0x35ca04dc09b02c6 0x39d415d8041187a 0x1acc04d82c7061a 0xc0b186930186) (w 0x73c06f80610e6e 0x39345428a1c8137 0x73e1a488d08187 0xc0298693032d)) (q (w 0x78c35587370e52 0x65e06f80610e3e 0x9c412980dd0415 0x39341f080f50212) (w 0x40c2fb82d70ed2 0x65c16383630336 0x163428189cd00de 0x18f45e789fd1376))) (q (q (w 0x143c469805313ce 0x1cdc38f809b1342 0x14e0b180df00c2 0x16dc16f85031fe9) (w 0x26c029895b0d56 0xc06f80610e3e 0x14e11d85d48007 0x2f02030c31f1ae9)) (q (w 0x26e2ef8a23145e 0x18616380f900c1 0x50a06ec50f1cbd 0x1fac69040df907e) (w 0xd9c3be8783145e 0x149435a8b1e832f 0x2304579800283cf 0xd8c088420b8a06))))))) (q (q (q (q (q (q (w 0x82e287820a8223 0x2eaa10dc9991efd 0x191433688691482 0x142c07142279c06) (w 0x8ee28f816881c7 0xb1a129c3b91675 0x3cc16342b78eae 0x378c16d86e881e7)) (q (w 0xb5e35f853309ba 0x364216dc54311c9 0x3423542df821e 0x263c1b488e485ef) (w 0x5c00985988633 0xdce30a8e1c8693 0x152c3ae43799786 0x140c19643838c62))) (q (q (w 0x149435a881a865b 0x16043558aac8773 0x3e416343e7858e 0xbde00982f681f3) (w 0xd220a3c1470aad 0x1c5c2d486e70a36 0xd8457c43fd8d7a 0x82c16f80028803)) (q (w 0x14dc2a283488007 0x3d45e98b208417 0x187470e440580ca 0xe2818002884f) (w 0xd22202c0d90809 0x2764216c5330a7e 0x11460838908889f 0x2132191c323058d)))) (q (q (q (w 0x31c222ace7f1486 0x1a1c17f445b9046 0xe1c16344639222 0xc7e18f82c6870f) (w 0x236a092c5030249 0xe14171446b88ba 0x14cc23542e38366 0x5e41568e1e88ff)) (q (w 0x126e40782c6891f 0xfca266c5d9058d 0x157a268c3f72132 0xd1a277ca1d1cb2) (w 0x10942b943478956 0x18b4706870c8a13 0x151629289388a43 0x2f1a2afcb9101e9))) (q (q (w 0xf8433b82b5048a 0xb3c11085251c9a 0x2ad43e08a290fd6 0xd8c3be877b0f06) (w 0x15d636482c68adb 0x1df42b685290f81 0xafe15f82c68adb 0x2c6a2becd9b14e1)) (q (w 0x2bb22c0c6b50a4a 0x1cc432045999e4e 0x2b6425d84488b37 0xe461c882c68893) (w 0xb1a0d3c1a7058d 0xb9416342e785ce 0xc3618682c685cb 0xb1a1c2c385058d))))) (q (q (q (q (w 0xbac16342e985d2 0x3a607482c685d7 0xb1a077c0ef058d 0xc6c16340fb81f6) (w 0x6b60d682c68637 0xb1a184c309058d 0xaec163430b8616 0xe6616483988577)) (q (w 0xb1a15ec2bd058d 0xe04163437f86fe 0x6be0d782c68703 0xcca0d9c1b3058d) (w 0xb2419743338592 0x6de16481b6865f 0x6f20ddc2c90375 0xb8416341bd8592))) (q (q (w 0xe561ca82c685c3 0xb1a1c9c393058d 0x2fb4163459d975a 0x16ce5dc82c68b53) (w 0xb1a21bc437058d 0x2f7c16345b792a6 0x176657482c68bab 0xb1a2facb13058d)) (q (w 0x31ac16345f79906 0x189e62882c68c3b 0xb1a1cec2c90739 0x33e41634641995a) (w 0x194e6af82c68ca3 0xb1a32ccd2d058d 0x175c163467594c2 0x19e663082c68baf)))) (q (q (q (w 0xb1a342cd4d058d 0xb246c443e387c6 0x1a5650982c68d27 0xb1a353ceb7058d) (w 0xb2472d46ab955a 0x1b266fd82c68d8f 0xb1a377c795058d 0x3c0416346f1a03e)) (q (w 0x1c6e81082c68e03 0xb1a3a5cf05058d 0x43a4163475794fa 0x1dbe51382c68ebb) (w 0xb1a063c2c9018d 0x4104163479599b6 0x1f6e1648dbc8f5f 0xb1a3f0d105058d))) (q (q (w 0x21641634803a11e 0x7ce0f982c6901f 0xb1a40bcffb058d 0x3d5c16348199876) (w 0x211654f82c6907b 0xb1a016c02d058d 0xb2410944a7894e 0x10602082c68427)) (q (w 0x3f2243c487058d 0x70416340fd8592 0xb262ed82c68383 0xb1a2edc727058d) (w 0x3c8416347278f0e 0x212658b82c68f0f 0xb1a183c307058d 0xb5c16347ff8ffe)))))) (q (q (q (q (q (w 0x18e631c82c685af 0x257a163c2e3058d 0x3c3c223425984b2 0x64c16a42e383de) (w 0x14d42a08348888f 0x39603780e4909b 0x21662de8fd3188d 0x21761e982df1809)) (q (w 0x1c4243ac0d92165 0x1a6443dc7151542 0x220e3068dd890fb 0xba2446c76d0159) (w 0x7921bfc2bd06fe 0xd5c27441e58d36 0x146c23e887089d3 0x1f9c5fe844c8a37))) (q (q (w 0xf6c5858f88889b 0x149c3ea8bc3089a 0x40c5c6489d8a56 0x32fc1d28bbf021a) (w 0x1bcc1ed8b0b218a 0x125a44ec89d110a 0x290441f8cdf1daa 0x2c2c3bd87850de6)) (q (w 0x38d40134497a18a 0x1ed2379c1e31402 0xd441aa86e916b2 0xa0c6638cb707be) (w 0x2c2c2ab85230de6 0x28246938a070d7a 0x1e1424b886f107e 0x27dc22681410f02)))) (q (q (q (w 0x39d2226c103136a 0xea420044978cde 0x341c01481a28803 0x177c5178ca30136) (w 0x1b0c2a4870a8137 0x400c1f741a38d36 0x22a63d48e968de7 0xefa070c0e10255)) (q (w 0x1cc426843bf8e3a 0xbe617c89cc89a3 0xd8c1b082db1395 0x217419588c085b7) (w 0x150c1a08ae28657 0x61448348b585b6 0x23664e688cb8c1e 0xa5614a817d07dd))) (q (q (w 0x236e392829707e1 0x2f8a47bc3b1120d 0x35643008a2d06a2 0x248649588fb8e2e) (w 0x24b6600822d0cc5 0xf6c8628b0b03d1 0x24e62fa859c83d3 0x30624a0c32b1cf9)) (q (w 0x2af460182b10682 0x2304495862d05fe 0xfc423183c71292 0x1abc32b89bf078e) (w 0x1c9419584d31282 0x27246cc86911256 0x271c4c784811182 0x195e16d898e88c7))))) (q (q (q (q (w 0x1f024a0c2752009 0x21a4a1c36f0a5a 0x10262a384090be6 0x10222a3cb751b31) (w 0xbda204c5430a66 0x365217bc4df09ba 0x42e42fa44dd8e4a 0x18fc61546df8dbe)) (q (w 0x40724a2c6d70da6 0x3de4408c811021a 0x2b145da84f8928f 0x2526308842b1452) (w 0x253635e87032035 0x255a4a8c30d03e5 0x93c2644125824a 0x254e0d982e8849f))) (q (q (w 0x40424aac5411b25 0x255e2a1838f02f2 0x7324acc4bf1c39 0x1ca46e2404b8096) (w 0x257e25a864492b7 0x3e324b0cecd1f19 0x2722121c33b0486 0xc9c092433ba12e)) (q (w 0x258e285833a864f 0x116401580a30439 0x25962ff83488057 0x9a4b4cea919dd) (w 0x3354373496f80fe 0x1d444ae49718dca 0x1cb446749999a8a 0x26a64598c970dd6)))) (q (q (q (w 0xc46388071db5 0x372c62349df919e 0x148c4ef88cd0e62 0x230c4598c971352) (w 0x234c1e2839f0a22 0x22cc8018601078e 0x3d0c77188cc9167 0xc4638edb004e)) (q (w 0x234c46785111186 0x2302459c3c71166 0xc28188c7114e 0xf1c469839f119e) (w 0x22ce46288b311a2 0x3b724d4c003119d 0x233446188c71e86 0x18ec46749df91a6))) (q (q (w 0x22cc4d480d313be 0x1d2c09240d3878e 0x169c82785aa9167 0x1a5c25382fe8b4f) (w 0x1b922d5c30d0576 0x16f439485850d06 0x1d4c69446e58be6 0x27340a487771982)) (q (w 0x24ac4d182ed216a 0x239400189c10ac6 0x34406c89bf0e5e 0x78c6fb806f1df6) (w 0x120446085bd0c6a 0x2cda3a9c50b137a 0x1243bb443d887a 0x17742058149182a)))))))) (q (q (q (q (q (q (q (w 0x29643758e91139a 0x1ca44d187530dce 0x1cbc47285430ac6 0x10f44bc80d1019a) (w 0x37dc0378efb01b2 0x142c4de863503c6 0x120446085bd137e 0x8623a9c0031382)) (q (w 0x49c6a2821997ba 0x15c442587850f52 0xd4c1af86eb0bba 0x23942a1875306a2) (w 0x158c6fb806f0e5e 0x270c2de89bf0c6a 0x1ca400189c11346 0x23040f1850b137a))) (q (q (w 0x86409347538902 0x15c442587850f52 0x270c03789b30bba 0x1ca424088c11346) (w 0x66c00189c10ac6 0x23941af835306a2 0x8ac363421986c2 0xc55186e510b2)) (q (w 0x195c44f422b8e52 0x86406c8d450efa 0x23041a8822b137e 0x1ca41e981e30ea6) (w 0x18c77d42198902 0x1bc77d406381b2 0x86424088c10caf 0x1d4c1158df70d8f)))) (q (q (q (w 0x150c1a046e583c6 0xb52372c4810dca 0x1f244ae8cc115d6 0x15c442587ed0f52) (w 0x296437589cd0bba 0x37dc2b180630dca 0x268c4e1822b137e 0x1d4c46080031382)) (q (w 0x864240872903c6 0x1ea466089988457 0x2ffa372c7ed0f0a 0x371c6ee840b0bba) (w 0x42d44e686e51096 0x26fc6fb843d12f2 0x3441a085430d26 0x24ac4d189c3019a))) (q (q (w 0x78c46080031382 0x8ac10c84810e52 0x3f5c4ad42198d8e 0x6446fb822b8be6) (w 0x8663a981e30432 0x1204460822b0c69 0x8640f1850b137a 0x2e7c51d422b8ea6)) (q (w 0x2b34472443d80de 0x1e943f4810b0a86 0x8ac0c88a3b087a 0x18d421b895b12f2) (w 0x270c0f187530432 0x1ca400189c11346 0x142c4de84811182 0x19465a8d328433))))) (q (q (q (q (w 0x8ae3c1883b024e 0x49421ecee31b31 0x86624088c10432 0x1ca41f890031b31) (w 0x166c24088c110ba 0x263c4958c25052e 0x37dc32b42978432 0xd0421e8657824a)) (q (w 0xa5c1a88acb071e 0x8644c7885d14a2 0x230214bc4811182 0x1d8a21ec481087a) (w 0x30641b58aab1e52 0x195c55a8a230f4a 0x18ec3be8781137e 0x270c1a08d99024e))) (q (q (w 0x1204460806f1346 0x239400189c1024a 0x13c432c8d9886d7 0x230410c898f06d6) (w 0x150c21e82970902 0x13147684219852e 0x273435881791146 0x150c52a86e7155e)) (q (w 0x24ac1c7817b137a 0x8644e380031382 0x3b420bdc32b0e5a 0x1b9c4e686b1097e) (w 0x271c00189c114aa 0x271a14bc72d0432 0x1204460821921a2 0x26f414b8acb0682)))) (q (q (q (w 0xa5e0bd81250902 0xdae2408d911181 0x24ac2d5834101c9 0x26f40928219138e) (w 0x148c24088c102f6 0xdac4bc8647052e 0x25e434b86af0b8e 0xc396832b06d6)) (q (w 0xa0c465417b8432 0x27342e38ac0852f 0x49400189c1052e 0x5ec4c78219138e) (w 0x24ac49f88fa852f 0x8644e381250506 0x236414b817b131e 0x49414180031382))) (q (q (w 0x5ec4c78219138e 0x183c1418bb2852f 0xc4e0812506d7 0x8644e3817b131e) (w 0x28942ee8a4c887b 0x27044df8df7116a 0x8644e384810006 0x13160bd898f024a)) (q (w 0x36942ee85231499 0x1314490860d02d6 0x271c0928283097e 0x1af40bd898f0432) (w 0xc3421e89cd0e2e 0x32c43c0416b852e 0x2f945d781270b1e 0x2120bdc28300de)))))) (q (q (q (q (q (w 0x1204460854702d6 0x1c1c23f854c82d7 0x5ac10c86cb0c8e 0x2d244bc42978e2e) (w 0x241c14b898f0752 0x28844068dd5041a 0x864001892b073e 0x10f638b869102d6)) (q (w 0x5ac82f846b1e21 0x1c5c3488dd5101a 0xc5c2a3447f8432 0xff41cc820b08fe) (w 0x20346ea820d042e 0x5ac10c80031442 0x23041e987170d22 0x151c460420b8902))) (q (q (w 0xb6c5aa43998902 0x142c29189bd16ba 0x82c1cc83cd1cd6 0x1af410c89c71256) (w 0x3662105c43d0e2e 0x263c24088c10662 0xa5c64942db8416 0xc105898f05b6)) (q (w 0x82e38b86bd0432 0x293414bc5dd20e5 0x1c3416dc42d0c1a 0x271c25f86bd101a) (w 0x1c5c4b189bd0432 0xc8c0f989790d22 0xe660b5820b1256 0xff640b84f10f5d)))) (q (q (q (w 0xd4445f8523022d 0x40f44bb898f1826 0xff410682170792 0x258c4de8399073e) (w 0xc8c0f9905f12f2 0x1af434887170416 0x5ac10c89c71256 0x142c4ac89bc822f)) (q (w 0x271c08b89cd0c1e 0x82e00189c10432 0x7d449c4217873e 0x1a5c15d82fd03a2) (w 0x1bba0fac3231d02 0x25621ccc641035e 0x183c565898f0756 0x24ac10b81f512f2))) (q (q (w 0xc4e08117139a 0x142c4de8219138e 0x1b044b843fd82d6 0x263c1f8829b1516) (w 0xe6482f820b0756 0x85c0fa897907fa 0x45c4e682191256 0x32520fac16b0646)) (q (w 0x1d2c15d89bf1872 0x27044e389790d2e 0x273447b83230006 0x21ac4188a9a8417) (w 0x3b4c6138a2304fe 0x2b246b587210cb6 0x35210bc5630c1e 0x12fc2c9822704fe))))) (q (q (q (q (w 0xb7c10540d58cb6 0x45c10c84811182 0x7d4396898f02d6 0xf6c54282168417) (w 0x1a5c30e42178756 0x26fc10b8979044f 0x268c4e18191035e 0xc8c4e680031382)) (q (w 0x9041a889bd131e 0xe662e08584842f 0x1c841cc80d5137d 0x1ae435d87e31482) (w 0x25e41d5813707b6 0x268c4e185b30c4e 0xc8c00189c10c1e 0x290439080d48733))) (q (q (w 0xf6c35c86bb0fc6 0x35630783ab026e 0x162a09bc323044d 0x3544df85c109e6) (w 0xc4e089a31386 0x17d412082170732 0x82c1a886dd1256 0x1cb44c7872b137a)) (q (w 0x5ac08b89cd03ea 0x25e206ac219138e 0x82c2fa80d5026e 0xbe206ac16b1256) (w 0x3561a880d5022e 0x325c0b583f50a8d 0x230406a898f1256 0x387206ac0850902)))) (q (q (q (w 0x325209bc2fb073e 0xa6c0df83f1073e 0x183c1fa8a33026e 0x24ac34b905d137e) (w 0x35408b89cd02d6 0xc4e0832b0e5a 0x271c32389bd097e 0x12044608d990432)) (q (w 0x241c1d8895881ab 0x183c06a898f139a 0x45c00189c1139a 0x3560428219138e) (w 0x49208bc6850ffd 0xe1c1754137840e 0x81e56582e482d7 0x492105c4a70ca5))) (q (q (w 0x314c1f841af835e 0x3b1210bc3c3043a 0x866287876f0576 0x23c2113c50f1401) (w 0x274214dc52d0a1e 0xe6600182f9900e 0x1c4c35985b71411 0x2c6c76382191596)) (q (w 0x2b2c389829b06a2 0x275c2878219070e 0x49210cc50d0a1e 0x1c8c4ed407780ee) (w 0x250c41a429b8e72 0x80e10181248787 0x152c3ad86831741 0xff618882fa87eb))))))) (w 0x1ed221ec30b0bed 0xf6c1f083a504f2 0x23fd0c51e4a 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,19949194611137382822494212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,139103053660188),(14,4169401036213244305413),(15,115759333264102050753077272),(19,139103523110999),(21,4219253760957356236317245979197585),(22,127008962437172),(32,9076662876560906420276),(33,99143944944950097314693188),(34,1288063580369010695),(37,262464748901864310168371920935),(39,855785096552194183),(41,1135037413527748797),(46,210015244214327),(48,1121502421094473780),(49,2213848002167801323525),(57,77077876293373087024464004),(59,84121834545192),(66,136903559741526),(67,8707908163813708087502),(75,3914977999496187675971710406951044),(77,567611759503734255397161606097245829398557),(82,1080995317242536140),(87,860288146155643045),(89,128452537753131901211975688),(95,8892375605649576943782),(97,572025876515373109),(98,544759510679549847462585999500),(99,5071211535724672334564730135298101),(100,9445872497405053116589),(101,945858736420978835),(103,168797668231353639991157475904853425307652),(105,869299743725125656),(106,139104932773974),(110,139654687866967),(111,1069617976785578143752609185836),(112,74960189938588396257607814),(113,16710893592),(114,4169401060402500149268),(116,10000425012),(117,8117414155484079988869),(119,84122639835188),(121,10268876852),(122,1261037034399662085),(124,10537312308),(125,10000310324),(126,702645114753835061),(136,37781330187413862595395608),(139,5172640920948404851418847859867700),(143,1080995317645107374),(144,2398355979150169522201),(146,1376296),(148,77076142290422408846508185),(151,2150128559605231334346751075393563),(152,77077913371533558848872610),(153,202326246514785),(154,136904230830105),(155,8560118009300698333224),(157,2398355985746165399560),(159,986388934245384339),(160,983009019209995691254937231378),(161,871547570499917299768749309996),(163,572017632325894206),(164,4685909879624235917343),(166,762656900146834892375619485716),(167,29319845686868234897358860),(168,55011880739633654969933878),(172,467994533489602041545992814728),(177,2039904),(181,7121271964953813876788),(189,34155954870277359087591444),(194,572017630178050079),(195,876630),(196,8264713370900474896437),(197,77380587377133459179102368),(198,136904230830166),(199,13577312604387119865903),(202,4611978777144930140165),(203,1265580220942393389),(206,8458787381582760482718055527645215),(209,1153061708313092311),(210,2150183025642303197664776273780740),(211,95119098552372),(214,92919806599220),(215,125905154768936),(217,125905692565556),(218,9076870067981147463751),(219,774711505958502453),(220,1026915284316102788),(221,1026913085091250229),(222,1026915284114505781),(224,1031425481684066356),(226,860257356205531228),(229,13208377720165357772847),(230,262460819745340580137078677510),(231,76167935017930529062690840),(233,77078356138415229255475362),(236,71938096854073946101915783),(239,4612122918172804685860),(240,1035923583082487942),(242,140202632470726),(243,563003285842821180),(244,435582533303392589543607963695422059651101),(249,77078356174431381487894580),(250,9445872513348574822452),(251,3579082717203525869585),(257,8560118003803140194344),(259,9334921797192131969076),(261,8449577165794013626420),(263,118207298977924),(264,33854018585804027585839148),(265,14020390255875379257397),(266,1711436585126076507),(267,42540468498610614810766361070618902690),(268,12953264180),(269,4237311749177297981555786200275051154778791982),(270,102266259734690),(272,11807303351597028188180),(275,16107380848),(276,13577312588992682000429),(277,1062184593820041681650153889812),(278,105016045478050),(285,552187755378171936426568073356),(289,115465624213971494951591983),(293,13209309965288424874031),(294,1396146124410445839),(295,33854018585804027250180135),(296,572017630178164784),(297,4686022487209253724191),(299,70622985924103462496388182473861021710),(300,633883637795502617563283849373),(301,277330607474187983474303238160),(306,139654620258367),(308,136901411913752),(309,131957436235919),(310,16912449560),(313,14610298719827592028177),(317,1387177408666705956),(318,851242458490085417),(323,1441214007528095761),(330,58337681405931764069900433),(331,1067415241476546640),(333,1157562006384918624),(343,1761304),(347,10335969332),(348,1477234008655077393),(349,12282388532),(350,12550823988),(351,12013690932),(354,1085494519158989007),(355,8449478081654073696308),(356,609124836751513567388557918260),(363,626472017524212379006811807796),(364,4169401045559898611737),(365,5172640921855542145165262968332368),(366,210015244754991),(367,14361747481),(368,103914923008052),(369,54504352029562670621589363097424175112),(370,846777896961998900),(371,828760198978109492),(372,846774597487591476),(373,846777896022474804),(375,76473745681695617339662520),(377,11437445232199360462895),(379,14161658060),(380,8486511150049497186391),(381,104465954168998),(385,436893145997934600),(387,9335137989766461972532),(388,101717107875892),(389,101717107744820),(390,136901614297140),(396,7896071240446439505981),(397,106115288604724),(398,16644841496),(399,136902151184436),(400,101715093651496),(401,136901614182452),(402,1121498015665127448),(403,106115288473640),(405,1121513967912951894),(406,1121519458960465945),(407,7084382990302365024309),(408,1148557007093506231),(409,9150449853404493840437),(411,210015244230715),(412,1139547059999326365),(413,16644751415),(415,436899746759098376),(416,7895909108658213396501),(417,4612194978515957129245),(419,131957436178623),(420,131956026753228),(421,8560329705974398378119),(422,76776087812551869449257115),(423,621517536988779257672169062540),(428,8523224525002509697087),(437,4685981958111477899305),(441,4685981954811802279998),(442,307041168638452088749129302044),(443,1603350193599430733),(444,65799361937179488462671738836804452414),(447,842263300809064500),(448,139100906020916),(449,77380661434359820211380431),(450,106115557072948),(451,106115556941876),(452,7139715221655244070559828821950492),(456,103915459944500),(457,139100905906228),(458,139100905775156),(460,9187487424850460147799),(462,1135011021691519029),(464,16644251744),(467,122113314206249757130022941),(473,8892371100950639263949),(476,563009333559517264),(478,262462633466165444101101944862),(479,9408978994412817670317),(481,13023964319322235707412),(487,1843224),(491,1135007169977704473),(492,34156139261156903927382064),(497,869299743725330484),(499,139104932306996),(502,360326454774497288),(506,77077913376038259464462529),(510,869299193969426585),(511,122106193763037305243148341),(512,2398324456700885835801),(513,16644751512),(514,454892702778204165),(515,950348591616016516),(516,626470506219354898182767755468),(521,1459221259950268420),(524,1416263396679288190627311359769991481307529257),(526,125358017388676),(531,4685909887871848267823),(534,139104328851662),(535,193520556802127),(537,138555176222744),(539,1153058409375260724),(540,126457663250566),(541,14056914439506230026321),(542,9408663730892553003060),(543,131951596798039),(544,28790497360),(545,77077913330993465621053602),(546,12102523333613012975620),(547,11363464594522804396052),(548,114860054490519156277485576),(550,982999348172468244482850267161),(551,77078356133924824908570786),(552,123151745212441),(554,4686036006804967432252),(555,15053020595190753755202),(557,596749969941091719748711989381),(559,3948067158065498464297),(560,563009333559525467),(561,1148535560240545856),(562,1062975421307985957),(563,614090803816416130059610931383),(564,309519165997544756919495245870),(565,9445872508401713119451),(567,812118891499541243854078394372),(568,307041169708493862060008423452),(569,14021110831815758454861),(571,1010270297401675909507230244912),(575,123624471543818438381576233),(576,14362550358),(579,9335083923479846879284),(580,1148557009375166637),(581,72845898136035275568423069),(583,72845455400660107969831048),(584,8781695141205239062694),(586,1657386792527716423),(587,563003285305827357),(588,1860056472676393039),(589,63475837256996001871011892),(593,62569032400989367489888392),(594,34155733387751285439406105),(595,8449478085502699847732),(596,15436669071),(612,33854018585804027250196524),(614,846777896961876020),(615,1022569605905532871670086443017),(616,76473450290568017340547232),(617,1148554810352246968),(618,1121498024322269208),(622,77078245480487477101183151),(624,140202431144134),(626,64682217385380668580044853),(627,74357461319989074437668999),(628,15089999660526313381934),(630,626470506366834265832541364386),(631,519972560685190728660015027419023581478942),(637,136904499298328),(644,15238334719805224304680),(648,225),(652,15827855904980976943130),(653,1117015317967151310),(654,16644751385),(655,122608030015634),(656,633902378359595188228338614447),(663,262472305979671133941301526556),(668,1788117074393161732),(670,563003284097843229),(674,563003285842878534),(675,14362787865),(682,13135072653769861390372),(684,1040432681274720422),(687,119996218070699937080950789),(691,15436906723),(693,76473265944715673285705885),(694,382498151756759435198178190410558715895828),(697,124832438024644398577795112),(698,136901949841460),(702,4612122918174616764476),(704,68725987041340),(707,77380661380303427321823394),(708,633901471333153050184327495877),(712,1612349146651181143),(714,14130669886753909030948),(715,968375087236694163),(716,4685936913316963663932),(717,1139543211641413805),(718,846777897297674292),(719,1135012671898640540),(720,594278926303732231058777817224),(721,131951194325124),(722,572025876515356703),(723,631423777533779945867128914054),(724,1121499673590530100),(726,77380661335251488196714671),(731,140200686051380),(733,1416267478904474746426018125508525269551751176),(740,58492522495126516876833653783871692831),(741,69521425950599287018021011),(746,828760199582089268),(747,1139542110049198132),(748,623979815286658157105034461236),(749,968375087236694068),(752,14020097521898996146268),(756,9076694405056833142919),(757,136905304703063),(759,2271899778577775274351287710793772),(760,72541157559089942221217816),(762,1139514621251829812),(769,66497856833787026402918545),(771,1080994217999302828),(772,4612194978515957227561),(773,1144045712428294318),(783,13503521126143398363182),(784,3657493733483393899122762931036145081599074322),(785,633900564638585650286750335133),(794,8412152194057900466201),(795,1080995317645164718),(796,9335174032859749425204),(797,1121528813735911607),(800,633901773785977887723682725940),(801,812186593374793230410742022193),(803,15101247574),(804,16710352920),(805,572024227247915039),(807,1035947775090065607),(808,1107991623957405748),(812,1139516820878950452),(813,279807395833728110513388732462),(814,9335174030110970650808),(825,262463238002884740210099429380),(826,1148557007965921332),(828,6789203555527171481652),(830,77380144848943670346965168),(836,124809335308436),(842,828762947757178932),(851,9445872508950931677236),(852,1130472232457044028),(853,140754468184116),(854,16644841558),(866,10920927384338631565337),(868,1148554809747972148),(874,15385147562958698979373),(876,1044961022799282309),(877,9335178530957926088861),(879,42041724011790268927789950927698673716),(888,9372053976120137252916),(889,477901681466904748307764232352),(890,76170812710020874381303895),(891,1720444884026400799),(892,5192905983371837441557511305314479),(896,1040432130981830708),(904,1153061708313116862),(909,475426708082676179631124676660),(915,1139528916379344948),(919,30527775260712291088408584),(921,1076422440597069904),(929,1751936540138848260),(930,1126035161940942995),(931,1769950938648330244),(932,1441221704109449264),(934,1135024766056366105),(935,1751958533056086060),(936,1823994134176776196),(938,1842008532686258180),(939,9335174025162362724404),(940,76473745654672370307825840),(942,9408956470915042017332),(943,123155503644759),(944,508960088569397265),(945,10920927384338228887577),(947,812119798821158324069980110864),(948,4611978777144930369544),(949,3318031),(950,3547409),(952,572024227247931452),(953,4686022469615054446621),(954,262470492369526738817313349636),(956,139104865722574),(959,138546787311641),(961,3514649),(962,3547417),(963,100616321048628),(964,3350811),(965,626472622134718654160500687036),(966,3547421),(967,262463237744553761983627837444),(968,3547423),(969,11363757328498919055401),(970,77380587498725151291490356),(972,3252519),(974,3350823),(977,2398355985748044693540),(978,3481897),(980,3547433),(981,1769972931565568044),(982,14352044320389790793794),(984,4686036004053637881904),(985,105558955261977),(987,307041169708493860410606764060),(989,18610530701354691351287750754771795977),(990,3350833),(992,15385147558008749203476),(993,2150158270771006118239077379776518),(996,3547445),(997,1144051203005931545),(998,508963389251969091),(999,10201260087),(1001,3547447),(1002,14942340130748496445506),(1003,53171412006152339592386521244270780445),(1004,123314344715807602564980802),(1005,9334737104521325355032),(1006,508967237542608944),(1007,1031445275376517253),(1008,9445872508950931791924),(1014,3547457),(1015,3252549),(1016,436899744141484052),(1017,3252551),(1019,3318087),(1020,3318109),(1024,3481929),(1025,77380587593326032367927348),(1027,69826572509271),(1028,1010196854899879905402200621122),(1029,572025878662783005),(1030,9445881522749001294014),(1031,55617155432282649463857204),(1032,123622995624126565484666905),(1033,963850593599782998),(1034,1477234009930588168),(1036,846777896962039860),(1037,4612235516962065317968),(1039,3514711),(1041,1085469776657268881),(1042,684627416702812184),(1043,1040435979876753580),(1045,4686022487209253806111),(1046,968374535534575763),(1048,13577312605488041173069),(1053,3514721),(1054,990907379897016372),(1057,14021128846212858257453),(1058,103366442246196),(1059,3481957),(1060,7785390790849468727348),(1062,131956228079773),(1064,3449191),(1065,3481959),(1069,4685909879623765975069),(1071,2089330854743483207648287756976153),(1073,4612235513111626752041),(1074,130868618288730361684992008),(1079,3481969),(1080,136354073264332),(1082,11363433067675876794373),(1083,4612194980714980483113),(1084,12101573074643205824517),(1085,5172628541548454922157845388984510),(1086,5172628539734992374234409397125310),(1087,572025876515250217),(1089,77078245372369198797570159),(1090,1445725305884565583),(1094,15975240682192081371144),(1095,1153061709319733421),(1098,233104988913774),(1102,172881056634404904272801227475779668123673),(1107,38388006922709196480167960),(1108,71946534241062551288331947064757895172),(1112,1008928926910300366),(1113,1031427681042202664),(1115,4686035998006323879967),(1118,548888),(1119,77380587633869427754893516),(1131,72846488539933675336818864),(1133,77077913200375332196516015),(1137,77078282130749906077515828),(1150,4612194980717128065053),(1151,1035911484024741943),(1154,657599221734236185),(1160,9408965514403885097150),(1165,13023964316573926596628),(1166,4612122911576070422557),(1167,15385147558008749203492),(1169,2080894),(1170,193522435891277),(1171,9408668240540568223906),(1172,626473226597592412882832957588),(1174,42540468506038256817591281268511187106),(1175,463924093772234790),(1176,1589839394113216572),(1177,13577366650332836798481),(1178,53332153065480),(1179,77078356084376432981581986),(1181,874016801191287238682191536137),(1182,2576175538225075417860921795027005),(1184,13577312601638340780073),(1185,15385147560757058314260),(1186,7708202052238864384415947920293948),(1187,479164098140114835557433659434000871399449),(1188,1860048775423909967),(1189,61146779985817524438604509915531132972),(1190,77078356057357582922604706),(1191,131951932645510),(1192,9408979025199075967028),(1193,8449455560357066211380),(1194,7564011834922329342097),(1195,1139516819134095493),(1196,572019282465792062),(1199,1657386792662171727),(1200,911232072313303401007386591279),(1202,9335133495515099644110),(1203,1153060608667033757),(1204,4686022496006085320774),(1205,633883637574137173534135525521),(1206,136902083346496),(1207,9335079406134445023319),(1210,1491011),(1217,4686036006805437022256),(1228,435607955214782188190436114303638191620102),(1234,34156139337704901708029969),(1237,31133566489226846711226409),(1239,9076874566636261753039),(1241,1153060608666992797),(1243,136349240836228),(1250,7424248318089935559899494610419758),(1260,9408979015305954599074),(1274,4169428084752466501714),(1276,828750302903738504),(1279,11806425149670295044113),(1286,8117535719683770228744),(1287,188023401275474),(1288,1540287703248683087),(1290,4169459609948045951017),(1291,76473782579684604398510133),(1292,18858385500),(1293,13209454080476299665487),(1294,210015244755006),(1295,1441187618913329169),(1296,77078356174462170967818414),(1297,3416421),(1300,3383639),(1301,2810185),(1302,508960088569380905),(1303,3416445),(1305,74356059178275094559817890),(1306,563017030879158364),(1307,563017030409396301),(1308,1071984270166614182),(1310,66498963579883003948712076),(1311,1153061709319864540),(1312,3383679),(1314,995365345026359356),(1315,38388006967749042118557776),(1316,11363568183911840456729),(1317,101715093749800),(1318,1148557009912430812),(1319,8560329707622524969126),(1321,1612349146651205702),(1323,14020088508101261893661),(1324,1148557009912299708),(1325,1157565308677881920),(1326,1157562001888608320),(1327,2271904730338006202848682145497134),(1329,2892119),(1330,3137889),(1331,25703489616),(1332,141295700901952),(1333,495452590638293074),(1334,74357719596934553157623974),(1335,3800466178931396575270),(1336,436899747228958790),(1337,2892097),(1338,21542740048),(1339,3579028674008131797040),(1340,1139543212379906212),(1341,136905774383158),(1344,76473450290564167573381265),(1345,1720444884831707191),(1348,180326148710470),(1350,4686022496006420422697),(1351,3023207),(1352,136349710721076),(1353,9445872508951536042172),(1354,1153060608666992819),(1355,631419243840500862888850063522),(1356,27649646672),(1357,262470492037476332793191841836),(1358,631424986791600399434116333730),(1361,1148557009375502524),(1362,1148522370933645490),(1363,1585335795895246877),(1364,1107989974287310995),(1370,3416373),(1371,633902378470253114877692625053),(1372,633902378027481726860758859910),(1373,1148522920622260386),(1374,869298643609600052),(1375,2398346974700297912356),(1376,1148557009912398008),(1378,3383655),(1379,126457864577158),(1380,210015244476478),(1381,139101174472756),(1383,1819512527466643500),(1384,7084252354570109820981),(1385,1724939137335443543),(1386,1139516820946182196),(1389,17613609744133712665672854680073576454),(1390,76776087263050585321775191),(1391,77380587377133459179020441),(1392,1607853794636169276),(1394,14020097521897922011165),(1395,572025879401054268),(1399,436899745752383536),(1400,3449161),(1401,83568722632728),(1403,3800484175735572308009),(1406,100065759387672),(1407,2924897),(1409,8523265057949247439010),(1410,77380587593332631518183569),(1411,3449175),(1412,3137879),(1414,1441221704109391903),(1415,1139514621251829917),(1416,9445881510652762874046),(1418,53331683213320),(1420,53331683229704),(1421,563017030140919868),(1423,4612235510914415722556),(1425,27649777761),(1427,1855551774141546556),(1429,1008923976489762841),(1430,22079610960),(1431,3449129),(1432,16643448857),(1433,1008923976490221664),(1434,106115154288692),(1437,572024229395660862),(1438,4686022487208448499743),(1439,9224480046622017282231),(1440,235851754471504),(1441,27918082140),(1442,62870636581019528467644549),(1443,10920927384338698674214),(1446,9150157071043290169397),(1447,77380144655277889709908113),(1448,4612172460519632535612),(1449,633898145016018457555637633181),(1451,436899745752399932),(1453,2398355985748044693524),(1454,193521630584924),(1456,131955757547545),(1458,193521630584849),(1459,77380661434351570652512413),(1460,1148554259388358860),(1461,1661854653530554376),(1462,1148555905367113890),(1465,633902376256387104909458383001),(1466,12214525977),(1467,1080963973643952153),(1468,3514697),(1470,131948912238617),(1471,123151745474585),(1472,140202431144007),(1473,139646433157145),(1474,1144014369366663193),(1475,123159664394265),(1476,9335137994714264248482),(1477,4686035980413936566320),(1478,1787965337157812228),(1479,228700096462856),(1481,14094924830807268581446),(1483,633901471333126026384050061423),(1484,76473782579614785410146357),(1485,9445818464106941358256),(1486,12101528030948404568089),(1491,9150665977799572135956),(1492,30527332525343722908581896),(1496,1333091880732508185),(1499,12101573072442370629657),(1501,436899746759081992),(1502,1477242806694625348),(1503,1783483730447679532),(1505,14610298737421724516418),(1509,4169450602750603296816),(1510,508960090381402120),(1512,631425893818038048723517841570),(1514,3984951637365066612804),(1515,9150157071043290112029),(1516,1477242804882251784),(1523,1108007568553853107),(1527,139653010940109),(1528,1148557009375387855),(1529,633901772789227611178028703764),(1530,210015244238899),(1531,1771072098453726330888),(1533,77380144655278989489971345),(1534,3449113),(1536,9445881522749001547966),(1537,869298643609600157),(1539,100061397041177),(1540,1477237308465479748),(1541,1008906378532282393),(1543,106115288719412),(1544,140204713058509),(1547,314470321470415540720478142508),(1548,3726481021160122425364),(1549,122414069709916001290829830),(1550,153935184863237),(1551,16710819895),(1552,77380144655275139454468148),(1553,76473450290564718738555040),(1554,9335137989766461898914),(1556,633883637574137181230851162269),(1558,1787965338030383108),(1559,196264503443464),(1560,53171655395067583412431608611286155295),(1561,277330607695589446404731625488),(1563,633901773896261945780009869336),(1566,1040432681274720391),(1569,9408708773487305965734),(1572,1080981565830127687),(1573,77380661434359819607441570),(1574,8560320698771720708229),(1575,23623114831),(1579,77078356160951921304895650),(1580,950363987329343654),(1582,262470492037476332790977019913),(1583,6247616059698279057990599152410644),(1587,9076874545743393079471),(1590,62870636594536924620898437),(1591,38387564200831634429575199),(1593,14352044306644888551455),(1595,115465624470716807497261159),(1599,115461492400044299175059507),(1607,9445872508951535780027),(1611,1139516821281816738),(1612,74962477686172243348209766),(1613,9445881518900173586611),(1616,9298194926832661831741),(1618,1477242806694608904),(1619,14020088513050138124341),(1623,2150190453584585897409895756611588),(1627,123323420617485105863606301),(1629,1139540462862303411),(1631,1261030437598470149),(1634,13577366650332836921392),(1635,1441214007528095785),(1636,563017030879158301),(1637,572025878663102526),(1639,23623114769),(1640,869299739899117598),(1647,193520556793885),(1648,9445872513900143411373),(1649,77380144848951916751347888),(1651,9445881522749269713084),(1652,9445881522749135503548),(1653,136347965202495),(1654,16644243543),(1656,111225344823614089892069413),(1657,77075810226508329185181721),(1661,210015244214303),(1662,3137817),(1663,16644489241),(1664,1135032458006888515),(1666,1711436584052031547),(1668,9408965508355497582782),(1670,572025878663102524),(1671,1603411766384828452),(1673,25636626539),(1679,34155733432787281847328776),(1683,193522435891229),(1685,1085473625552068770),(1688,1603340847884836932),(1693,1787976885251530756),(1694,13135667103081949831245),(1696,120960709066900),(1697,120960708026389),(1698,1261037035473543173),(1699,1477224662940590105),(1704,2435204420304856203268),(1706,1441220604597854239),(1707,104465954168871),(1708,77380661434355418943291554),(1710,671089676161064968),(1712,14094897809208564785231),(1715,9445872513900143747292),(1716,463924093772234760),(1720,1148557009375428796),(1723,14905446628855839596585),(1727,77378373745326616365891759),(1733,572024230268117084),(1734,4686022496006085288028),(1735,210015244755054),(1736,117653515984921),(1737,66498484090639526938181777),(1740,117659958689817),(1743,13577312604388260847633),(1744,1612350795918622799),(1746,4169459609949858037808),(1749,9335178527112722612397),(1750,120960977502356),(1753,6493974569610265034833),(1757,9445854497302611009720),(1761,9335174032860353700024),(1763,13134545706772720951337),(1764,140204712665245),(1766,633901773380063927714825642046),(1772,77078245444448234050519202),(1773,226504764604424),(1775,563012082338471996),(1776,14020966716625669070893),(1783,1153060609606557853),(1784,1139548160517439645),(1785,9445872513899807908013),(1786,1148557009375518910),(1790,1720444885033033783),(1791,9335137996365948010660),(1792,436893149018005529),(1795,1387141674270367764),(1801,1657386792661819409),(1803,2695489),(1804,13577312605486631624745),(1806,572017632325795902),(1809,1117020816129425449),(1811,1107986125593821247),(1812,1107986675685179539),(1817,968378385771675814),(1818,1148557009375502556),(1819,9335174032860353724600),(1820,1148524020201087142),(1823,22951944259),(1824,6491133718588424492176406040780825),(1830,1441220604597878837),(1831,1033125766064871882756),(1833,8523251547150365376678),(1839,139648178307159),(1840,5192923328738667914020240177209492),(1841,886453927976544622506294968326),(1844,9335137998564367016093),(1849,107599010140683813456879657),(1850,563017030140698653),(1852,1139543210634780829),(1853,9408961009155191931064),(1857,1657386792662081584),(1858,1585335794821365789),(1859,53331011706888),(1862,131957302001805),(1863,15237866389980641550423),(1867,49183504813245866964854251157456994308),(1868,3800466178931396231185),(1869,28791414881),(1870,1148557009173881015),(1871,9445872508950931800237),(1874,9445881518899099844731),(1875,75323056717894),(1878,16711680064),(1880,4612194980717128286268),(1881,1612349146651205719),(1882,9408979012556504359090),(1884,4612194980717128286244),(1885,572025878662840349),(1886,8412706204991989383300),(1889,16644751542),(1893,1148557009912447198),(1894,1657386790648406055),(1895,122113314206249757130080309),(1896,4686022496006085288016),(1898,23623114829),(1900,16643702808),(1901,16710811672),(1902,704536),(1903,31133566489221897969254408),(1904,136905304703000),(1905,1139547611097129129),(1908,616566985904869154411413684248),(1910,136905774579814),(1913,1477234009930588228),(1917,2213847999418284015624),(1918,13208377720165559361615),(1925,135252279746723),(1929,126450683011097),(1930,10920927384338698674184),(1931,1126035161940902037),(1933,125908712800453),(1938,15089914069593136472110),(1939,1860056472005304382),(1940,2150190453584401461496005454520324),(1942,11363464594523139940357),(1944,119688342114800850189107244),(1945,1333091880732491801),(1946,227056064061478),(1947,311994441502579288907440308268),(1948,126457663250599),(1949,1387199398966370354),(1950,279808000370424893023302664236),(1952,995348848325410876),(1953,572019281996030039),(1957,1612476690469806167),(1958,572025879535607895),(1959,6936846558870249725476322070962180),(1960,1035890043883544624),(1962,122113314269304002955452469),(1964,11363649245956354228265),(1965,235852828254300),(1969,14610298723676822274079),(1970,1720444884832018511),(1972,4237626170582651432904893260144566382616428548),(1973,188023401308247),(1974,122113314174702019414540329),(1975,10920927390935567114248),(1976,1585447395251560456),(1981,1842020080779730948),(1982,1711436585125765173),(1984,136895036579864),(1985,11806425149670295044141),(1986,1657386792661942317),(1988,14905541226988472623148),(1989,66498188942734347585355909),(1990,1612356293946564646),(1991,1860056472676524070),(1997,14020088513049668362285),(1998,5755951639738425180188),(2000,732949363068065805943653335046),(2003,869283249305419806),(2004,6789226075724599771238),(2006,1148524020133839001),(2008,9408947469215426076850),(2009,1148524020133937305),(2011,1720513058714345599),(2012,9076667380160534036652),(2017,1148522370866495654),(2019,14610330271413866733609),(2022,9445881521099398504638),(2023,9445881521098123124919),(2029,13577312604387119996969),(2030,123314344747334449559617602),(2032,6004321182253595136336352428212229),(2033,1720444884026253343),(2035,14905446628856040955950),(2039,1603338098971279396),(2041,14905446628856040898589),(2043,13208332683068834242601),(2044,2150098845719558013830939430526982),(2046,85767745667097),(2048,1603336999258103813),(2049,869299743725289634),(2056,8117414157133615865989),(2058,10883889788148015767558),(2060,628947897750361596845895303334),(2062,15089733919008555704326),(2066,193530691453025),(2067,428359293447726618612752400430),(2070,136349105725449),(2073,572019280922140680),(2075,77380587539282836839481501),(2076,58337681405931764137042065),(2079,37783101282035265012547652),(2082,1824032070549258244),(2085,1612476699126849623),(2091,1603372184301789285),(2092,1117012568047149199),(2093,2150098845719631791801134055735300),(2098,1441214007528095789),(2101,16644489303),(2104,136902083084312),(2105,508967238280945744),(2107,15237839367829363499111),(2111,1148557007965921437),(2112,67405252188283597323616392),(2115,1076464776895717551),(2117,1080995317645164711),(2118,8818584112559025389730),(2123,16643711031),(2125,2150158270771006118245676664365097),(2126,8560329707621518287023),(2127,16643711001),(2129,42041724014258893791073901641265717390),(2132,9445872513898667016349),(2138,77078356138405333248000157),(2139,193520556679197),(2143,1139540462795194525),(2144,7748194942240954521428800699899948),(2145,4685936913316963606569),(2146,1441221704109383721),(2151,77378373754333265394868369),(2152,508960086958481428),(2153,13577871053489693007913),(2155,4685909887870908629023),(2159,138001461469350),(2161,15237582618667453521951),(2166,1441187619047645213),(2167,15089945617330784911409),(2168,124807321944247),(2170,1153060608063275196),(2173,1477236207812550661),(2174,89168609670513698986409990),(2175,16710893598),(2179,122113314269304002955452476),(2180,14905446626656480772125),(2181,8855473088856519794752),(2183,1387141674538803220),(2184,7748727293939270622022412823879742),(2186,74357461319989076585472166),(2187,633901773564576422044139577501),(2188,141304224686144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37ca262c2a3047d 0x2564500454d8bf6 0x14b458f45859412 0x163e00189c08b17) (w 0x24522c9c50f13ad 0x3d0c48445ab8a06 0x7cc285890d1232 0x241c48a8003061a)) (q (w 0x7ce47c89170b56 0x18d448385071211 0x3b8c6e18125004e 0x1192013c697061a) (w 0x9c48a44658ac2 0x9e48b81f31226 0x26da0f9c6bd19cd 0x1a8c71345078a1e))) (q (q (w 0x35c00c84f48ac3 0x127c28d4019819a 0x16ae0018a208a37 0x84a2d9c68117cd) (w 0x86442442138ba6 0xece22c83b28ba7 0x123a1c1c6990705 0xf2446d448f8996)) (q (w 0xf261e484dc8bef 0x2f4226ec17912d5 0x1cdc311461d8d7a 0xb2615d82c88c47) (w 0x28ca271c4e30b95 0x173c79b45cb9e16 0x116e005845a8c4f 0x203a132c00304c9)))) (q (q (q (w 0xc233465386c6 0x195e2e78a5e88cf 0x25a2e6c5cd0bdd 0x14ec204409784ce) (w 0x90e12482428813 0x169a29dc00310f9 0x2b5408b45a78d32 0x11862928460822f)) (q (w 0x1b7a2f7c7191259 0x179432146858dc2 0x170e2e181248c87 0x49214ec29d0249) (w 0x6a4092429f853e 0x69e0d381248353 0x492147c28f0249 0xaa409242a7854e))) (q (q (w 0x17062e081248553 0x4922dfc5bf0249 0x16e409245b58b6a 0xc5e18b81248b73) (w 0x492194c3290249 0xc6c092430f861e 0xaae15581248637 0x492149c2930249)) (q (w 0x1fc09242918522 0x1f603e812480ff 0x49203dc07b0249 0x6b4092407580ea) (w 0xc5618a8124835b 0x492184c3090249 0x74409241f983f2 0x75e0eb812483a3))))) (q (q (q (q (w 0x4920d5c1ab0249 0x7ec09241b18362 0x7560ea812483f7 0x492191c3230249) (w 0x7f409241ff83fe 0x816102812483fb 0x782092c2010249 0x78c0dc41e183c6)) (q (w 0x6de0f181b68373 0x171a0ddc1e30375 0x78c040420183c6 0x20e0f180828103) (w 0xcba199c1e30665 0xd8c2b641e383c6 0x13be68984ee865f 0x19422b6c5cf0c41))) (q (q (w 0x14942ab45c7894e 0x194615482048c43 0x1a4e34e8c9b05f9 0x2062363c32716e5) (w 0x3da236ec2bb0616 0x1b1478a827b008e 0x11e037819b0ec6 0x1b160eb830f05f5)) (q (w 0x7c40f688431865 0xfde18783f68dbf 0x204c28389051049 0xca4357420f841e) (w 0x39ea283c7370b86 0x165c10746e18d22 0x19420fdc02f03f6 0x28402c4651861e)))) (q (q (q (w 0x1b960ea820e8143 0x1a5c87882fb0e8a 0x16fc33246ef862e 0x27dc00189e88e0f) (w 0x1afc1c790a88e27 0x1cae28788c68e43 0xa4c10e47398006 0x12fc869474b853e)) (q (w 0xf4c4eb8a010f16 0x1d6e88c8a928ea7 0x1dbe44b88551725 0x13d23bbc719156d) (w 0x105e26d841701ee 0x310a19cc4590672 0x83a3d7c1d7061e 0x3600b8013001a))) (q (q (w 0x4e801830f104d 0x5e455902d17b1 0x11ba3dac5010a39 0x2ec40f881c90052) (w 0x1bc2128b2f0206 0xa1a014caf1173a 0xa1e45580171c2e 0x2452237c61112bd)) (q (w 0x1a741378a0918de 0x75402782fd03fa 0x2ec02680b68fff 0x1dd643a8774901f) (w 0x83a0b5c0f902d5 0x4f410748138586 0x205e0ed81dd043a 0xc041cf868b2221)))))) (q (q (q (q (q (w 0x28a435081d705f6 0x19c7f048199482 0x63cc85390002 0x3e0a3ccc1d505f5) (w 0xf1c1fb482586be 0x209e1888b5287ef 0x1e1a065c13d0195 0x7547d6413d835a)) (q (w 0x15940d886d89093 0x8c0a946d98b6a 0x3bc0d682ea82a7 0x212e18586f081df) (w 0xbec18080af0409 0x21660e8821c815f 0x249c55d82c105f6 0x215c3d48b4690bb))) (q (q (w 0x26ac7fb8af707aa 0x6bc34a41c7838e 0x75c2dc82048d2b 0x21d61618fb2840b) (w 0x104a43ec35b221d 0x3a4107489f8fde 0x232e2e18e36916b 0x80a3afc5930ebd)) (q (w 0x170c37040af815e 0xbf411681fe8dc3 0x236e60b8d8e91b3 0x2b842f6819f0ae1) (w 0x21a0cfc36d0bda 0x15942d882c505ae 0x21e34f85f314f2 0x13fa16bc49d0cf9)))) (q (q (q (w 0x15c616b84c719c6 0x17b6154832715bd 0xfc42fb82a30b95 0x3c6c6a0467d878e) (w 0xb2247cc54111ef 0xe161c28abd03a2 0x1b8c2fa847d0a41 0x7ce35e85f903e6)) (q (w 0x79223ec30f0cf9 0xc3c3cc44398872 0x7443494521878e 0xe742fb46938c5a) (w 0xd601a834e873b 0x28fa1a7c49f09fd 0x1874216854912ca 0xefc42e45f7926e))) (q (q (w 0xdf4063461d861e 0x22fc51f86e70906 0x113a063c6bd0cea 0x3a7c2c3437d8706) (w 0x199c711874a8707 0xe40db444f8cc2 0x19dc26b87748b0f 0xa7411f4661941e)) (q (w 0x83a371c1ab011e 0x43b203bc07700fa 0x1da03ec221034a 0x69c2ce41a58586) (w 0x75403a81fc8b3b 0x19cc3a88ece8eeb 0xc240ea85da91f7 0xc241c9859c8bb7))))) (q (q (q (q (w 0x167687784568727 0x27ea114c2230451 0x1a4c60142138426 0x3422349c3c708fa) (w 0x12dc2ad49058c1a 0x152429b83829213 0x2fc43bb90b5001a 0x180437143838e32)) (q (w 0x1b8e15390388a6f 0x12422c9c5931185 0x18942dc81d7062a 0x1dde48286448923) (w 0x316434583bf152d 0xc3c0eb87af0b5a 0x322d6c71d078e 0x189439281a307ea))) (q (q (w 0x7cc0d1800c87eb 0xfd20d1cbf10e32 0x1c9431285b91736 0x18340da41f38552) (w 0x6d64188a891a7a 0xfd61e381d707f9 0x293c2d38051015d 0x75c34c85650b6a)) (q (w 0x169e08c905a87fb 0x8341e690871bb1 0x342408f85b28d33 0x3eb208fc699154a) (w 0x19122d9ce9d2116 0x1af42ee86011106 0x1ebe0ba8d928d33 0x433a1c8c39112a5)))) (q (q (q (w 0x86445c4883878e 0xd6c682490592e6 0x68c31685f4921b 0x50a0d1c69b1546) (w 0x1ac3dd49138746 0x1d403d85a28f77 0x136c34d89ae9243 0x24412f80b49257)) (q (w 0x138c1a486371242 0x23ea12fc26b1256 0x14cc006426b81fe 0x2c008820e89c7) (w 0x1c741be400b802a 0x39c6a040118016 0x10d45de820f0816 0x5626d84ff083e))) (q (q (w 0x13fc7e184351025 0x1f7a1bec1d70d36 0x1c941fb453381ee 0xb0479c8e3287ef) (w 0x2c6ec8a9d0c56 0x437c0e88b6c8c6f 0x2d231bc00b0c6e 0x21346a0481380f6)) (q (w 0x3b43d7484d929e 0x17dc2b380c68f5f 0x304429f871d0022 0x31e00584db0d36) (w 0x83a30ec00b0c39 0xd8c568471d9552 0x31e30e80c691f7 0x3060b980c10271))))))) (q (q (q (q (q (q (w 0x325a09cc7310bd9 0xc9c1f745ed83a2 0x15845fa432782ee 0x3f8c54d45618562) (w 0x9d47414731982e 0x18145b4492b8c2e 0x75c2d5878b023e 0x217410686bd05f6)) (q (w 0x2c42e83970016 0x87c1608858823f 0x25622d5c2ff05f6 0x1f2411048598c2a) (w 0x1e4406042218fda 0x1cc41288899048e 0x3872060c2090c36 0x15aa104c4b30c32))) (q (q (w 0x2c4f185f30a6e 0x22646b08a1a848f 0x2da229bc83f10ae 0x2c34d8c571822) (w 0x24de59888ce925b 0x3e2421349398a0a 0x1fe45a6835f1e4a 0x1edc29884b3105e)) (q (w 0x96a213c9b513ee 0xf7c667835f06a6 0x225c3f6883b07b6 0x283249fcac91132) (w 0x254e455902d0982 0x1fb4428824b048d 0x24fc44c88930482 0x91e31e89f71592)))) (q (q (q (w 0x1b0431483d121bd 0x17e42658a170cca 0x16e40eb80bf10e2 0x5241a8824713da) (w 0x254c15589150762 0xf4c4968a090a2a 0x96a05fc505119e 0xd7c1a980a90c36)) (q (w 0x52486b89531c3a 0x233c48a83b113ee 0x24b4504863d0a0a 0x92e12484c8848f) (w 0x435c70e835f06a6 0x91c48a83b10292 0x2fc213844b0972 0x5143658939130e))) (q (q (w 0x148c4968a090c7a 0x31cc7929064817f 0x20fc3f68ecf075a 0x20bc3fc89151212) (w 0x14c44fb8a011052 0x27dc0a286cb0f6e 0x792123c0bf136a 0xf46544825b883e)) (q (w 0x21cc1ed8699142d 0xf444028b790fda 0x11b45b486bd1402 0x96c5ea44278016) (w 0x17e64f689e30ac6 0x2de41cf88730eed 0x1af450083d1084e 0xf462368b6908f2))))) (q (q (q (q (w 0x2bc4437883b0369 0x1f9c3f487eb1446 0x21cc41841b58fca 0x9dc021862716f2) (w 0xf7c41287f706a6 0x112c25f8ecf07b6 0x29c5a28182884f 0x181c0188231000e)) (q (w 0x2c3c36d8d411252 0x18c4052863301ee 0x109c1cf8d0906fa 0x17e42c681d7036a) (w 0x148c27b83d113c6 0x136c4fb855107a6 0x261c5b486bd0d36 0x11b423a84791272))) (q (q (w 0x282450084bf048e 0x2960058505017e 0x60e2828cff119d 0x3ad417a89210249) (w 0x159c42e81bd0e8a 0x9bc2ff86050b8a 0x1af41ed83df142e 0x97409241b58016)) (q (w 0x17740c880590db6 0x2ef46988fef083e 0xf5467841bd8016 0x102c00c82cf05a2) (w 0x83c15882f5037a 0x159c3a28eb51242 0x12fc35e89e30b8a 0x168200cc9ed1402)))) (q (q (q (w 0x56c148809f00ea 0x23dc3c586db129e 0xe7c08f80190bfe 0xf4c22c8339036a) (w 0x141446784db0aa2 0x6600586bd0d36 0x27208fc4a104bd 0x1140b9876b04ee)) (q (w 0x1c541cf8ecf07be 0x2da41a48915023e 0x1a6c4fb81830032 0x1f243c887ed0d7a) (w 0x2bc441a8a23107e 0x156c41c886f106e 0x254c0548a01097e 0xa5a00cc505119e))) (q (q (w 0xd4c50b82770c4e 0x1af41ed83df104a 0x156c41f87ed1412 0x1a2c27e85ae813b) (w 0x1a6c1be86ff1c66 0x18c429d411f83ae 0x47c19c8b690692 0x24541d4898716ce)) (q (w 0x642c6809d073e 0x12fc26d855107a6 0x145c0058a011412 0x148c05284530a2a) (w 0x183c4ac4019817e 0x10a04ecceb13da 0xffc41b87f715e2 0x245425f81490ab6)))))) (q (q (q (q (q (w 0x13dc42c87b708ea 0x16344da89f7028a 0x33ac3658a01013a 0x153a04ec019017e) (w 0x1d400a8059095a 0x35044a780f7086a 0x261c02181d70816 0x1a7c7aa8a830fee)) (q (w 0x27b43f68a4115e2 0x3b4441f8833106e 0x145435c855b12a6 0x13dc25f809d08a6) (w 0x233c4fb85510a46 0x1bb405f8a010a0a 0x282200cc5030032 0x166478892d17ae))) (q (q (w 0xd8416784410f8d 0x1f24720409d81ae 0x104461640a58fda 0x313c5e187f30086) (w 0x75c0528805107e 0xac475a85670b1a 0x26d44fb89e3013a 0x10e2008987097e)) (q (w 0x1fb43e4807d05a9 0x156c181883f00ca 0x10c2b480d706c2 0x3b7448a84bf13ee) (w 0x1a6c26d88f109ee 0x2f5c02c8a011412 0x23c4295852711e2 0x6628180190a46)))) (q (q (q (w 0x39342458e9b0fd5 0x10e005839f1576 0xf2c3818709089d 0x7e42c440598016) (w 0xbfc71987050df6 0x1f634d82c30e8a 0x393204ec67316b5 0x3d8c62780a594e6)) (q (w 0x2740688b8d1786 0xb0410e8405043e 0x2d47e1809f0562 0x83c01e807503aa) (w 0x254c155805900fa 0x11ec24289e30ace 0x27dc6a088f70906 0x2da45038363136a))) (q (q (w 0x166005854b0a92 0x20ec0938c4f18b9 0xb3c3e380ff0f06 0x83c0ea8fc30562) (w 0x33427980e70086 0x27dc5b4841700b2 0x24545038363136a 0x3fc2af8c2c8087)) (q (w 0x2ff441d8c4f1786 0x16672687e70fd6 0x10e431b848d204d 0x1f2479d407d83ca) (w 0x244c32a883f024a 0xa7c158870f1a12 0x1442f490df043e 0x79403e80570c6e))))) (q (q (q (q (w 0x1641cf83ad0746 0x26d44fb89150086 0x23c4292852906c6 0x281c29682af0d36) (w 0x28240c185230032 0x75c51c8e328087 0x1641cf83a9130e 0x18942dc89b513ee)) (q (w 0x28241578043122a 0x6450385250a52 0x15e45b89148087 0x10e00c8a070086) (w 0x108c23787ef0c85 0xf8413f859d1ec6 0x20e43f68af110de 0x1f61d1883f106e))) (q (q (w 0x2764da89f713da 0x83c01280d12089 0xb0c16682cf082e 0x26d45b48fc30562) (w 0xdf420b8870804b 0x2740eb80251622 0x9fc2ce8acf091a 0x20fc3f687c907c2)) (q (w 0xeb41d189870ab6 0x164504839f0752 0xd8c4da89f70292 0xabc50084bf09b6) (w 0x23c40218741122a 0x281c29685290a4a 0x642a883d30a46 0x16403e855a8033)))) (q (q (q (w 0x1aba012c4bf06c6 0x140c00c40438b82 0xe7c2d58f888033 0x3514339407d8016) (w 0xeb4489883f0f0a 0xac4493409d80b2 0x87c13c8193157e 0x1641d48987013a)) (q (w 0xccc4da89f706c6 0x16600583d30246 0x27e16283b310e1 0x245205fc1930ed1) (w 0x15c504405980b2 0x140c27b8edd00b2 0x15e00c85290a4a 0x280202cc865107d))) (q (q (w 0x435a08fc92d05b2 0x14c425987f91aee 0x12e458a415b8f6e 0x93c090418388ea) (w 0x3e82090c3b1030a 0x22643d48791008a 0x148c08f40458f2e 0x61602b8a070032)) (q (w 0x6d614184bf21ad 0x1bdc083819b0089 0x9c412589e30f56 0x6d45008121013e) (w 0x56c22985150a2e 0xec41af83530306 0x15c0c28a090292 0x27b403789b513ee)))))))) (q (q (q (q (q (q (q (w 0x2c52022c9150032 0x4860ad847108ea 0x56e3f687851331 0x2b2444c810501fe) (w 0xec41a982090242 0x282448a806f0292 0x26d44fb8523023e 0x11400c8057140e)) (q (w 0x1fac6638a00808b 0x6444f1878314f2 0x1bc77d872f024e 0x7a208fc0d706c2) (w 0x24b43f58a090a6e 0x49c50087830f0a 0x26d44fb806f02f6 0xd8406b811f13da))) (q (q (w 0x148c022852b0a4e 0xabc02b8a070032 0x20e443787528033 0x1544516855b06a2) (w 0x62022ca01097e 0x161c2c140198a06 0x17cc6b386831bfe 0x275a02bc7290b7a)) (q (w 0x140c00c811f8a02 0x6c462681248033 0xd2c80c820f213a 0x75c35185b50aca) (w 0x49609182ae8243 0x1f245118a2f008d 0x20d406c80d10f52 0x13046678303107e)))) (q (q (q (w 0xc4c1e286f88307 0x3a340628e60830b 0x61410e40c58dd6 0x1bac34386c10c02) (w 0x616005872d0dce 0x6c67c7804b0edd 0x23720dec36d088d 0x30ba0fcc98b20fe)) (q (w 0x1c32118cdc700de 0x2a9417d86872116 0x108c21487c2848f 0x37bc3588ed08497) (w 0x93e4eb8a01097e 0x27b421881db2229 0x40dc2ff8871049e 0x259c39086a30eb6))) (q (q (w 0x148c4ce838f21ea 0x127427f41db8016 0x16347118669093e 0x27b488b8a6c849f) (w 0x34ac438862f049e 0x1a8c26d8c251cf2 0x1b041c790f50e42 0x312127c00b1bde)) (q (w 0x28044d288ab02f2 0x76c4f1819b049e 0x259c6f785dd0d82 0x275c291838f0e42) (w 0x13b2062c019133a 0x1afc78d82d7069e 0x17cc5c48d6718be 0x136c00c85230eb6))))) (q (q (q (q (w 0x2ad45d3800b0d46 0x267403781270efa 0x2fcc4f141db8032 0x31447880d703b6) (w 0x140c46789d70a46 0x31628188cf19fe 0x35042058b2d1949 0x1bc2918ba7019a)) (q (w 0x275c0edca01097e 0x640629119119e 0xc3c6bf40c58a06 0x13744a9424f851e) (w 0x33fc005825d861e 0x97e00c899d0a46 0x48609081d70b2d 0x253c1078f8b1a81))) (q (q (w 0x5a42cb851e84ef 0x27b404781d7002a 0x1b8c63b90030782 0x41c4c386a3061e) (w 0x5e45628a4115e2 0x254c419883712ae 0x28041c784bf0ab6 0x2674291800b122a)) (q (w 0x644eb825f2232 0x8f411d801482d3 0xf041f48cbb13da 0x1e641808c772006) (w 0xe3c007800703aa 0x3e00586a31402 0x5bc884814d177d 0x306c1bc83bb076a)))) (q (q (q (w 0x19402f80ff185a 0x1f243c280d70606 0x12fc2ad883f0f1a 0x14ac4da89f7122a) (w 0x3140b488f10a4e 0x140c4eb8a01119e 0x21c40eb8a6c802b 0x191406489ed0c1a)) (q (w 0x1b042ee821d1da2 0x1bac87a824f0d62 0x1a8c500846b0dce 0x2c2ad883910de) (w 0x400c0e882fa8193 0x3145988987061e 0x54612859b119e 0x64281899d0a46))) (q (q (w 0x306406340158016 0x22fc4f180d70562 0x17dc2b388f10d1e 0x276483f86bd125a) (w 0x545048a690d36 0x644ce852309b6 0x2c3658503119e 0x178c12281b0802b)) (q (w 0x3874419883b0d76 0x156c76890730fba 0x9744c340c58c1e 0x644ce85231662) (w 0x281c005852d11e2 0x54376873b03b6 0x31e28189d7119e 0x5362598a671ec9)))))) (q (q (q (q (q (w 0x5a60ea80510ca1 0x1054305864f0e0d 0x7442bc813f03ae 0x165c4168d41069a) (w 0x5a410780e70586 0xc3c35182a909b6 0x400a0b4c5330b7e 0x7543cc81ff0356)) (q (w 0x1c1a0b7c00b061e 0x21c42bc84ab093e 0x20b409f8d41069a 0x5bc10780e70586) (w 0x14cc0b484ff17de 0xaa435184db0b7e 0x22ac8168e8682d3 0x5bc0bc8c6c82df))) (q (q (w 0x1c20f84a9158e 0x74432f86508363 0x22c03d8c030176 0xaa40bc84dd2022) (w 0x236a03dc00b061e 0x1acc2b18cfb033e 0xbc0ff40bb9482 0x27b42dc81d7040a)) (q (w 0x22ac66788330176 0xc3c15489b500f6 0x5bc0bc80b080f7 0x1440fe9003046a) (w 0x7543cc841f00aa 0x136c03d820f09fe 0x261c48a830f0d46 0x2c600582a91662)))) (q (q (q (w 0x67e1c581790c05 0x20cc30680bb1931 0x22ac2608ccf1c3a 0x1a2c28f84fd033e) (w 0xc041cf90030782 0x1ec10781d50f32 0x245418786a3136a 0x278c0588b31130e)) (q (w 0x165203dc9d70016 0x124c22b87550342 0x1e4441d81730ab6 0x287444c8897020a) (w 0x75c096839f13da 0x165c41682ff037e 0x1ec05e80e70586 0xc3c48a816913c6))) (q (q (w 0x27dc59889870d46 0x281c4eb86ed136a 0x14a400c899d0a46 0x281c29688f10a4a) (w 0x1a40c1407b93ae 0x5e41568db280d3 0x154028816f1632 0x235a028c41f00de)) (q (w 0x23dc2bb8579158e 0x35041a68d2b013e 0xb0c41680cb027e 0x13fc028820f01ce) (w 0x2c35184db0a66 0x12c41f5866680ab 0x6c458c86291606 0x300c35184ff083e))))) (q (q (q (q (w 0x1b7a04fc00b0716 0x288c51787a504f6 0x2c63be8781156a 0x28f422e8053013d) (w 0x5e415690110116 0x148c03780691156 0x26d44fb8019133a 0x3dc00489e309b6)) (q (w 0x14e503852d11e2 0x4fc24790590171 0x5e415684b101ce 0x5bc58c820f0106) (w 0x13fc20f805100de 0x2674291805500a6 0x136c29688f10032 0x1a8c063807b0dda))) (q (q (w 0x233c48a8107130e 0x140c00a8a0713ae 0x21f40de873080a3 0x1df43bd8ab51482) (w 0x53422b901d024e 0xd2a029c06f0d66 0x14c4f685b10aca 0x261c4da89f7007a)) (q (w 0x127c3324055820e 0x23dc2bb85790956 0x4fc6a0834d1a56 0x39c161882d0196) (w 0x136c2998055041e 0x41c4c386a30dda 0x59202ac00b140e 0x4044045837b0a3e)))) (q (q (q (w 0x2607b800902f2 0x27dc00480691155 0x33f42b0408b936a 0x313a04fcba9024e) (w 0x3a5c22b87a71076 0x27c06c80d1203a 0xf402989ed03ba 0x41c4c389b513ee)) (q (w 0x4202029c06f0336 0x39c09f854f095a 0xab4029820f0106 0x27dc03488ab02f2) (w 0x41c4c386ed136a 0x22c4eb88cf122a 0x2454028805513c6 0x14a400c899d0a46))) (q (q (w 0x1ec29688f10a4a 0x233c00a8a07018e 0x5ba028c50313ae 0x1ee424a82890152) (w 0x924421874f1536 0x28bc4378f7d198a 0x156c41a88391446 0x26d44fb801920e6)) (q (w 0x177c2928529119e 0x14cc50084bf13c6 0x54503852d11e2 0x14e291850313ae) (w 0xc3c29083c70e39 0x233c67f80558d36 0x26740288a0900a6 0x261a029c5030032))))))) (q (q (q (q (q (q (w 0xe2c23e807b820e 0x22e48a87250d36 0x41c4c3830f10b9 0x23c448a88cf0116) (w 0x275c00a8a070a5a 0x26740288a0900a6 0x14e00585030032 0x278a045c4bf1c01)) (q (w 0x288c51788f7008e 0x36406887a90f92 0x434441f8835019a 0x7942a4854b0ab6) (w 0x27dc25f808b083e 0x148c5038a01136a 0x2e603d88ce813f 0x79434385e91571))) (q (q (w 0x2e41e38fcf0262 0x2c48a87250d36 0x105c0dd84c48173 0x18ac43880950bfa) (w 0xf1c7e787110d86 0xe2c05c8107130e 0x245439288cf0886 0x357447b40958016)) (q (w 0x22a205cc52300de 0x2c6441f81050496 0x34406c806f0ab6 0x278c0cd81070606) (w 0x14a44da89f70172 0x2e648a806f0a4a 0x24405b804d0105 0x5e41568009091e)))) (q (q (q (w 0x2e425884c11156 0x2545b485490a96 0x14c04f8019133a 0x282429688f1119e) (w 0x275c00a8a0700a2 0x2628085030a46 0x563d2880105c5 0x2822004c1250011)) (q (w 0x3b3412b40198022 0x442430b83b7049a 0x1940808751059e 0x1f1c3c281270216) (w 0x20e43e88873112e 0x12fc5ae822b107e 0x35c4da89f70012 0x23c400c8a010566))) (q (q (w 0x2d7200cc9d7119e 0x281c4a1804d906a 0x275c50080090032 0x6646788f101ae) (w 0x324028c3e905f5 0x7f40c882d306a2 0x35c0bf82a71242 0x20fc3e484bf0b2e)) (q (w 0x75c34f8a0918fe 0x4845ae88331482 0x233c4788009061e 0x644c385ad1402) (w 0x119a029c00b13ae 0xc0417d868b068e 0x280400b841f09fe 0x32ec18040918d3e))))) (q (q (q (q (w 0xb4c1a886f3046e 0xa9c49081fd0322 0x136c63f80530122 0x20dc3e48a4115e2) (w 0x4845ae883f1066 0x280400485ad1412 0x233c47880d713ae 0xc3c0eb85970d3e)) (q (w 0x14e0058019130e 0x2565728f5b1111 0x278a04fca010012 0x15400486d91d62) (w 0x281c1b7809f1412 0x280400c898700a6 0x2e4a00cc8f113ae 0x3b4467d8f8d0096))) (q (q (w 0x21bc1218f85122a 0x20cc41c8ac51482 0x12fc5ae860f1b4a 0x27dc004861d1412) (w 0x2cc44c389ed1402 0x64025c9d7119e 0x3cf44b08a9a80a7 0x179c562886f1b42)) (q (w 0x20e433686b50d6e 0x377c58f8b511066 0x26d44fb84bf16ba 0xdbc4f6800900ab) (w 0x640298a071402 0x16ba00cc8f113ae 0x394c34582c1211a 0x83a029c00b2006)))) (q (q (q (w 0x7f402981a90142 0x2bc404882a71242 0x4842cb8b5d106e 0x2cc44c3830f03ae) (w 0x136c008842d0862 0x12c34f8a010012 0x4600c88cf13ae 0xdbc06b87c10099)) (q (w 0x244788011140e 0x4650089d7119e 0x3e142148ecd0399 0x183c3b78f8f19f6) (w 0x290425f89f713da 0x3c02882768033 0x75c09085970192 0x2904578886f0032))) (q (q (w 0x20dc41c883b158a 0x12fc48a85571066 0x28245988987061e 0x275c0048dc90a86) (w 0x44467838f1402 0x2a412d8016801f 0x6610a894a802f 0x2132025c6b31b19)) (q (w 0xae420580170a96 0x20dc3718af11156 0xc3c02a8b5d06a2 0x12c50483c70a42) (w 0x5e0048a0113da 0x1acc4f185df1469 0x38e45008a090242 0x5c0eb830f0012)))))) (q (q (q (q (q (w 0x3c5038937130e 0x3e4eb88cf0022 0xc3c17d85ed07e1 0x15c43bc40118016) (w 0x44801859b0bf6 0xf4c88c86a30552 0x308c0bf800b09b6 0x204a00bc00b061e)) (q (w 0x152c10784cb014e 0x2ae4161823916d2 0x5fc0058aa510ba 0x19f429083c7073a) (w 0x202c504872507ee 0x281c18786a30552 0x275c5988987002e 0x5e00788cf11e2))) (q (q (w 0x7fc0bf807503f5 0xc3c0eb82051846 0x1ec00585b90552 0x3c00b88cf122a) (w 0xb4c1588c3c8097 0x8140ff819103f6 0x381c4c3830f03ae 0xdbc572888b0f92)) (q (w 0x16e4504804b140e 0x23c406b801703e6 0x3c15489d7119e 0x12e0ea8300802f) (w 0x8fc41681a9041e 0x5740af8157152a 0xfc4801859b0bf6 0x261c351830f1846)))) (q (q (q (w 0xf4c1c79119126e 0x2c00b800f0552 0x150429a800c809b 0xd6c1b68bbe80a3) (w 0x24c0d4823e80a7 0x74416185cb041e 0x1a8c3cc82fb05fe 0xd442ee81c5061e)) (q (w 0xaa43598d0d1036 0x1a8c392869280ab 0x15203ac00b061e 0x1d450488ab0982) (w 0xc3c0e286e280ab 0xd4402a80751412 0x2403a8a091a1a 0x1345038937130e))) (q (q (w 0x3e4eb800f002e 0xfc032826b1229 0x1fb43c28221024e 0x26745008b5d107e) (w 0x244fb89b513ae 0x17c0248bcc802f 0x3d8c7f390648093 0x2e347678915075a)) (q (w 0x36406880490ea2 0x2d7441f87ed002e 0x26d44eb899d1402 0x233c007800913ee) (w 0x1260048a18802f 0x1fb4110867307b5 0x19448a8557107e 0x27dc0048049024e))))) (q (q (q (q (w 0x267406b8361136a 0x275c467800f11e2 0x1362a1892c8093 0x49c12480ff0f75) (w 0x20fc3f6878507be 0xec42ab835f028e 0x26d400489150292 0x30b45df40558c7a)) (q (w 0x20fc3f68b0d0492 0x155c1af8353028e 0x36448a81490762 0x26d44fb800900aa) (w 0x2d0a02ac9d7133a 0x17e00483630f82 0x28bc7268de10ce5 0x155c41f88350fda))) (q (q (w 0x281c02f80d9122a 0x2402a8a090706 0x275c4ce89b513ee 0x1240058b31130e) (w 0x3e467800f002e 0x2447880d701c9 0x280400789d7119e 0x3946a18bba802f)) (q (w 0x242a184bf00de 0x12600789d7119e 0x3ccc224889f1f8d 0x1ea45178af11d72) (w 0x20d441b835b0596 0x2eec58f80d9107e 0x1bc4fb80e516ba 0x12450386b3097e)))) (q (q (q (w 0x280400780091412 0x12646789d7002e 0x278c5b4854b11f1 0x28bc02381e509c2) (w 0x107c3d487c91446 0x364068883f106a 0x3945ae8bcd019a 0x1bc4da89f70012)) (q (w 0x233c0248dc9140e 0x5c500800f13ae 0x1645ae4017933a 0x5c14180e500de) (w 0x233c4eb800f1402 0x243f840178012 0x35c4eb800f008f 0x233a024c8f1119e))) (q (q (w 0x11e00789d7008e 0x107202ac19b0161 0x39a46a08def006a 0x150c88c838f0eb6) (w 0xeec50e40359cf2 0x20cc5208c2d00a6 0x16606c85571a1a 0x14c5678193123d)) (q (w 0x1d4413980ad0132 0x28bc4868105185a 0x157441f88350eda 0x1bc06880d90982) (w 0x300c35483c880bf 0x17c4558bfb06a2 0x1c940838987078e 0x281c02c8a090d36))))))))) (q (q (q (q (q (q (q (q (w 0x27dc0048915006a 0x2c4ce80cd136a 0x4140ad403593ae 0x3db202cc557107e) (w 0x4143f687511aaa 0x281c1b18557107e 0x245402c8a09009a 0xd44da89f70012)) (q (w 0x12402380d901a2 0x5c00789d7119e 0x2c10e40098a02 0x5e0058abc801f) (w 0x30a201ac00b1805 0x2c61040478016 0x1360058aba8093 0x17d202cc00b192d))) (q (q (w 0x2c203405f8016 0x1ee005867880eb 0x308a048c00b1a55 0x2c6ac40938016) (w 0x27e005856a8133 0x42d2050c00b2005 0x2c3ca40a78016 0x2c60058c24815b)) (q (w 0x2a0205cc00b03a5 0x2c58140bb8016 0x31e0058802817b 0x1372064c00b12a1) (w 0x2c25340cb8016 0x39e0058c5681cb 0x8b207bc00b1895 0x2c31140ff8016)))) (q (q (q (w 0x42e00582c88203 0x1342090c00b1045 0x2c2f7412d8016 0x4fe005894c8263) (w 0x9620abc00b0d09 0x2c2e3415d8016 0xae005802a82bf 0x10f20b2c00b042d)) (q (w 0x2c00941698016 0x5be005820a8027 0x209a0b9c00b0d8d 0x2c3a541798016) (w 0x60e005881682ff 0x23620c9c00b0709 0x2c42e419f8016 0x2e00581a28343))) (q (q (w 0x25a004c1250011 0x4ac0fe8059006e 0x1fc0c5812d07f2 0x282201bc2a902fa) (w 0x1c940b94059969a 0x563068014812f 0x2daa092c36f0b15 0x4b64a082750386)) (q (w 0x5ce0e1824303dd 0x5f619487230085 0x62004c5030011 0x288c517886f06ee) (w 0x20d441c835b06da 0x158c25f8b5d1d62 0x10ec52340198bbe 0x62e30785df0bc2))))) (q (q (q (q (w 0x1e0479487a50ec5 0x49c60c84110446 0x66c1188efb17ee 0x2419d41a380de) (w 0x406410680128363 0x15942da86a103ae 0x233c004851c8027 0x14942948418837b)) (q (w 0x207c50841c58d66 0x10ac4b4876f0cde 0x74e2d28914839b 0xa0c70c802910d9) (w 0x287416e83bc83b7 0x20ca0f2ca410212 0x1d4465b879b0a12 0x40c1f680651ef6))) (q (q (w 0x129425f80d7021a 0x12dc54c41ef884a 0x446400841f39292 0xcbc07a40118552) (w 0x115c7bd901d00ca 0x34340a6810d0a52 0x1fc2032c3630d66 0x12e42388457203a)) (q (w 0x3dac0ad882081eb 0x43458c810301ea 0x3d60378935084a 0x4aa053c0a71ae1) (w 0x14b404a415b80fe 0x7ee5328cce812b 0x220a04bc2a9012d 0x3cd46ed420b855a)))) (q (q (q (w 0x29140b6420d884a 0x261c1df81a0842b 0x85e50389150236 0x261c10ec8191531) (w 0x12fc7a189ed0362 0x272410b8a091402 0x3c9c4f642218012 0x44419839f1032)) (q (w 0x46c4558987199e 0x446409c8915006e 0x281c10b8a090442 0x27240de8a4b133a) (w 0x1dc4fc40118012 0x154c49889f4806f 0x5dc01b4139897e 0x14b450488f110ea))) (q (q (w 0x27240de81391e86 0x177c57340378012 0x4c504839f13c6 0xdc4f683f50d8a) (w 0x22aa009c1bd1402 0x4ac02d807f1d0e 0x202c478817701da 0x27244f68425037a)) (q (w 0x14b474c40378012 0x220c47881bf1156 0x282439280971f5a 0x261c0de89ed006e) (w 0xaa400489c90236 0x1a847148076806f 0xaa401b820503ae 0x245408d89870026)))))) (q (q (q (q (q (w 0x267400489c90022 0x382008c1bd1496 0xc44835401382ee 0x244e481bd133a) (w 0x1d543ec84f8806f 0x3eda04bc66f0bca 0x3861c68dab14ce 0x33ec43c892b0f1d)) (q (w 0x20e45208af110de 0x4648128833106e 0x3844f189150226 0x87c25f89f7136a) (w 0x28247a189ed017a 0x38650080091392 0x19c06d81531775 0x46467d8acf0ea2))) (q (q (w 0x21bc49589150226 0x20cc41c878d1482 0x150c5ae88f1107e 0x2f410f80e10a46) (w 0x26d45048f4313da 0x280425f89c913ee 0x2f42d941538012 0x261c0a983bf0662)) (q (w 0x26740de8a070362 0x8520a9c0370022 0xe2c023839f045e 0x2f40bb80ed02ba) (w 0x3d0c04a89ed11e2 0x15440de8a090e76 0x1b2c50080091392 0x13c0188072808f)))) (q (q (q (w 0x5dc076812b09ea 0xf1c291852d11e2 0x25a039cfb30d1a 0x168c36986d70036) (w 0x20cc0ee8a2f1452 0x4e45ae89ed106a 0x26d4089811903ce 0x245450084bf13ee)) (q (w 0x11c43a8fad00e6 0x27240a981b1130e 0xdc4ce81bd0012 0x27b42a680bc808f) (w 0x20cc5208fb71ad2 0x22ac03684c1199e 0x267450391190176 0x130410640739412))) (q (q (w 0x7ac112828c812f 0x2a4440879f0da2 0x13c0df80811e6a 0x173202dc05b05f6) (w 0x2874573821f003e 0x66402d839f0142 0x1eb45c687b90036 0x3d3430c861b1786)) (q (w 0x7ec455405b8d66 0x5b41cf808f143a 0x2f4151838b07de 0x44c08c805b13da) (w 0x5dc076812b122a 0x1494294852d11e2 0x48c4fb89b50a46 0x261c0398a090c7a))))) (q (q (q (q (w 0xdc023899d0362 0x244e481bd0022 0x87c19e87aa80b7 0x2f426b851910c2) (w 0x3cd44f686570c3e 0xe7c25c82fb037e 0x363c16e8553085e 0x2224520883b143a)) (q (w 0x1acc02d86d31102 0x27dc4da8a0900e6 0x18f400489c9037a 0xdc02381b1130e) (w 0x25a02dc99d0022 0x3f3445589ed00da 0xf1c1058687037e 0x16c3928fb31f5a))) (q (q (w 0x272402381b1130e 0x444ce81bd0012 0x11e36681c48023 0x27b202dc4c91b15) (w 0x280425f8f43043a 0x3732040c9c91412 0xe7c05080b10bf6 0x281c88c83f1049e)) (q (w 0x22aa04bc99d0552 0x20ec66780ed02b6 0xc9c1cf8a1d112e 0x25c1b788f102ee) (w 0x6c44c380810552 0x441a8899d037a 0x20601b80091412 0xdc4ce852301c1)))) (q (q (q (w 0x281c0d889870102 0x8c097814e812f 0x19c06d8bbb081e 0x2efc1ba89150a72) (w 0x21bc19b892b0452 0x20e45148a410932 0x26d404b8b5d1066 0x20425f801113ee)) (q (w 0x282400489c91402 0x40cc0238b3a8047 0x22ac1f9806d073e 0x1cec47880cb02ee) (w 0x1acc1b7835b06da 0x26d450080230d96 0xd444ce81bd13ee 0x272450485510022))) (q (q (w 0x261c04080370012 0x2841f740238362 0x2872023c2ad011e 0x1db452080ab02e2) (w 0x1304667883f1066 0x245402388ab00da 0x148c076816d0112 0x5c4055406782ee)) (q (w 0x333c41f8ccb0eda 0x11c455806d0982 0x2454076816d0112 0xdbc478806702ee) (w 0x6c44c3802300e6 0xd4450480370102 0x27240de899d0022 0x84466540898012))))))) (q (q (q (q (q (q (w 0x1b42608d691b16 0x3dac4f640978d66 0x6ec2b485b10b9a 0x1b3c2ee823f0cca) (w 0x28bc583883b08e6 0x28744488893112e 0xe7c0508079095e 0x131c1f784a3016e)) (q (w 0x25c45582ad008e 0x19c0448051091a 0xd6c1b688f102ee 0x18f403986b306de) (w 0x2040d889870046 0x6f44da8a09006e 0x27240088351133a 0xcc476140238012))) (q (q (w 0xd443768a6919d2 0x267450380090022 0x2476140478046 0x212403b801280cf) (w 0x6f4525806710ea 0xdbc4788023133a 0x2232009c011008e 0x1f7441f862704aa)) (q (w 0x1b45b289351ad2 0x280425f89c90dda 0xa5415085ca80e7 0x4a413780731156) (w 0x6c44c3869d078e 0xd440048013006e 0x5dc1b6835b0046 0x44023836f11e2)))) (q (q (q (w 0x41aa009c1bd133a 0x5dc009872502f2 0x8c023836f11e2 0x26740de80091392) (w 0xc5440c40118022 0x3d0c4f684bf1532 0x6d448a40139392 0x28040098a011412)) (q (w 0x261c5048011037a 0x2ba009c0090362 0x16e40eb8301034a 0x42011c3150d42) (w 0x56a01bca0917ae 0x1ce455804782ea 0x24548718833199e 0x2724504801101da))) (q (q (w 0x6c44c383150012 0x1de01b88f1037a 0x6f403b802313d9 0x8e00981b1130e) (w 0x1b603684c11ad1 0x42dc66f8c4f08ad 0x1de3f1883308fe 0x1e66678a73143d)) (q (w 0x435a02cc0590021 0x1d2040c4c10502 0x1a2426f82f709ce 0x29e44b7841d09ea) (w 0x5b404781b70306 0x5d44aa80eb02ce 0x1a8448a80811156 0x4c0d889871412))))) (q (q (q (q (w 0x150c4e483510046 0x1641b18a0701da 0xdc47880090022 0x2c245644013837a) (w 0x155c2ad84711ed6 0xec487182091066 0xd8c00989ed122a 0x27dc4da803700b2)) (q (w 0x244e48a090022 0x18341cf887a8027 0x8e1e98e1313fe 0xde4f681d705f5) (w 0x1af438a860d1e96 0x39d202cc3150d3a 0x16450387411d4a 0x20cc5628a2907a6))) (q (q (w 0x1a7450084bf0ab6 0x272448a811b130e 0x154400880130012 0x106c2e24059837a) (w 0x7f409b803b03ae 0xc5407881a9011a 0x405201dc29d00fe 0x142458c84d90232)) (q (w 0x26d42128a0f1812 0x1d651484bf1392 0x26dc27387791975 0x1a2c16182370466) (w 0xa7401d8fa903fa 0x22ac03f8059009a 0x1a741b086ed0046 0x20e4437883f0fda)))) (q (q (q (w 0x278c47e8a0703ae 0x2bc403a89ed07fa 0x12fc2ad8833106e 0x245408d8987062a) (w 0x27240088013037a 0xee50085510012 0x6f418a8075006d 0x156c419883715e2)) (q (w 0x46c4c38a01097e 0xde00489c9122a 0x1fc05a823503f9 0x146c13788ab095a) (w 0x4fc53b89ff0ef2 0xec01b839f009a 0xff44f188fd140e 0x2bc403a89ed03ae))) (q (q (w 0x20fc41988370fda 0x4c50084bf0ab6 0x46c4c3831506c2 0x244e48011122a) (w 0x125c5384037837a 0x18ac3bc403b8a5a 0x1c6435e80e70e16 0x1fe44781a080b3)) (q (w 0x122404c40898e32 0x2243bc80b90c56 0x109401d8a070e32 0xc5401b849113da) (w 0x46c4c38013037a 0x244e48011122a 0x9e40cc85a6806f 0x14f457781df0226)))))) (q (q (q (q (q (w 0x3a044c3610a5a 0x38d44478567167e 0x30043bc82f70c5a 0x1af434e8df5101a) (w 0x4fa046cc110e32 0x23402c839f1e82 0x28b45008089140e 0x46c4c3869d006e)) (q (w 0x27dc4da8361122a 0x244e480110026 0x8c5cc8d9e806f 0x1af450080110aa2) (w 0xc5402340238026 0x8c09f82fa808f 0x27b40eb80471156 0x1fb4578886f00ea))) (q (q (w 0x20fc41988371072 0x150c07689150ab6 0x280425f803711e2 0x6f418a869d05da) (w 0x8e004801300ce 0x24cc45580ed008d 0x1d44f683fd13c6 0x20dc41c8af110de)) (q (w 0x281c48a855b1066 0x19c17683150046 0x240088013037a 0x280425f803711e2) (w 0x23c42a180448047 0x1160088023006e 0x8c0228609140d 0x29a011c0111402)))) (q (q (q (w 0x6fc49740458a86 0x10447f7404783fa 0x6ac16989e31c9e 0x1d60de81230322) (w 0x19dc03a8ea7008d 0x28a40d084f9053e 0x44c08c87c91446 0x333c41f88351066)) (q (w 0x11450383630982 0x27b421283150022 0x245400980230922 0x6f4033803711e2) (w 0xc5403980091392 0xdc47880ed00ce 0x66429c4047837a 0xf6c16687931ec6))) (q (q (w 0x20cc3f687c91452 0x14e2039c363107e 0x2f0c5148ab51e5a 0x249462787e30fca) (w 0xd8c2c080730b92 0x2cbc507800080e7 0x1f8c3f38bc31452 0xd8c2c085c9189e)) (q (w 0x9e42108a9a8003 0x28a41f084f904e2 0x441f88330fda 0x19dc15a8b1b0a52) (w 0x24542c080730ce2 0x1145038363008e 0x4400989f7136a 0xdc47880091392))))) (q (q (q (q (w 0x4603382ed0046 0x4fc24480b90ef1 0x1a7402c808d009a 0x6f400883a08027) (w 0x280c56e89ee8023 0x25fa011c0031396 0x3d0c47a4037821e 0x2392023c8ef11d6)) (q (w 0x1664e389cd012a 0x2df2033c0031e25 0x276a03ac0671e86 0x2812044c9d505f2) (w 0x14b440589f10272 0x2402c804706de 0x272a046c0110006 0x1bd4501405980b2))) (q (q (w 0x1640088003011a 0x143c008408d8012 0x25603387da811f 0x4400480d51e86) (w 0x25c03a88cc812f 0x397c008800901aa 0x224008800901aa 0x44001800901aa)) (q (w 0x2f34336893a80eb 0x12fc2c58b5d0113 0xdbc296810f084a 0x234c4f889bb140a) (w 0x164023808d0046 0x44001800900ea 0x276c1cc89bc80b3 0x44004805913aa)))) (q (q (q (w 0x1d688589a080b3 0x43f202cc08f00b1 0x20fc41985730f0a 0x156c7008103021a) (w 0x1f3c45c897f084a 0x23625f89750006 0x3540468b771199 0x3a72046c0090022)) (q (w 0x35204bc33105b6 0x2560088009012a 0xc5c02185631325 0x2c647008833099e) (w 0x1a4445d898d0ab6 0x10e21282ed0e2e 0x1d944ff828300e1 0x1d543a1839f08ee))) (q (q (w 0x292430680211802 0x3d2c60484d709b2 0x2b14578886f141e 0xfc3f687c91452) (w 0x20fc41988371072 0x156c3e681f31632 0x254212804306c2 0x35434884bf012e)) (q (w 0x23400480110e2e 0x4406a843f00b2 0x3ff445640438012 0x10c008800901aa) (w 0x2406a875f011e 0xf0c74240438022 0xd044e58071897e 0x23600489c70902)))))))) (q (q (q (q (q (w 0x23441b7852d0271 0xc47f810f011f 0x10c04680110a1e 0x2540878ee0812b) (w 0x2560088043011a 0x12fc74280890249 0x9a4044c52d084a 0x2544c2897f1312)) (q (w 0x440018975011a 0x3cf44b0408d8086 0x2b144378da108d2 0x19b435a86b70bce) (w 0x2d446ef88331072 0xdbc296855d024a 0x268c4e089cb097e 0x440018009138e))) (q (q (w 0x27bc06b8070812b 0x217a038c003118e 0x26e44f280978ac6 0x29e348817d05da) (w 0x5f40538d010111 0x29e25f82ed0d22 0x91a054c06f07d9 0x1a1c7e789110956)) (q (w 0x2a405340ab85fe 0x29e25f842501ae 0x2264cf898d0111 0x2a64dc89fb03dd) (w 0x2a4296891b1d09 0x35c053808906c2 0x1c404784bf05da 0xcfc49d8e8480e3)))) (q (q (q (w 0x250c5c740898a5a 0x10fa047c0d700de 0x234008805900e2 0x442878043012a) (w 0x5f404b88e880e3 0x23ac25f88e10d22 0x12fc700810f0006 0x23600188eb084a)) (q (w 0x23ec6ef802511a9 0x23842a2808d11be 0xc475842511da 0x23bc008800911ca) (w 0x143c456408d91e6 0x1640088071011a 0xc05540438086 0xc4c1e387230d22))) (q (q (w 0x245c3859280b3 0x66403140438086 0x1c628788d280c7 0x10e021850b0021) (w 0x272a046c4811181 0x3c4c39c409581aa 0x25204bc0950006 0x25c04a80dd100e)) (q (w 0x37243bf8432814f 0x25cc18b81a08153 0x150c4479071021e 0x29c52d80a9133e) (w 0x2400880950086 0x440048096814f 0x25ec7a181f8812f 0x80435740a9821e))))) (q (q (q (q (w 0x19ec0548313030a 0xe3c2a1872d1bde 0x10c3bf81450006 0x440538009012a) (w 0x372403840a9812e 0x2a42c984331e86 0x4404a8043012e 0x2b1482540978012)) (q (w 0x25cc3fd80991452 0x41c4212810f1a8e 0x12fc52e8543111e 0x442c4ca899f00ea) (w 0x10c00180971322 0x29c0048011012a 0x2400880950bd6 0x40c60e875080eb))) (q (q (w 0x20fc3f687851eaa 0x25e25f810d0ab6 0xf6c1cf87331801 0x17742ad883f0fda) (w 0x1c5c52c8a4d06a2 0x12fc04b8eed13e2 0x1cac00189e9135a 0xc4e889ef0a86)) (q (w 0x151a053c8070133 0x29c5c140a98012 0x10c004809500ea 0x1c5c03f40a78022) (w 0xc5c0218543014e 0x25203fc0110152 0x4400480a78efe 0x1d843b3407f80fe)))) (q (q (w 0x20dc79a8af105e2 0x12fc2ad84bf1066 0x136401087468157 0x2bc450787971812) (w 0x20cc41b8a290a12 0x109458c855b007e 0x22f40558021897e 0x4402180950132)) (q (w 0x1d4004807f0b26 0x27c413e8a58807f 0xc4f489ad012e 0x1094252407f8a86) (w 0x254021807f012f 0x1d401f80110012 0xff 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,32154429962150614593126893571744024074544709181471),(1,2040039),(2,19949194611137382822494212),(4,1761333),(5,9408979020804116897844),(6,14631420108),(7,12483674284),(8,2031669),(9,1148557009845362871),(10,8620633217875092848282526047084552),(11,106115557081140),(12,309519165776233378077987061813),(14,4169401036213244305413),(15,115759333264102050753077272),(16,34155954870289455393456168),(17,76776087826070365180756065),(18,1393950400152372483058350531899666872756592665),(19,824226905019629593),(20,1042376646607885932362908114969),(21,515045625116864774940935815313),(22,127008962437172),(26,106115557081245),(27,1035927976699158553),(29,4612122915424696803357),(31,8855446029874420424744),(32,9076662876560906420276),(33,16107405365),(34,1148557009375125661),(35,76775645018598015891071004),(36,9445818439364641030196),(37,9076626847213795991592),(38,140200551833772),(39,855785096552194183),(40,14832746653),(41,14610384314609596538926),(42,46691668930476235555224748054582263816),(43,626472924403035518565576253481),(44,1148554810284843191),(45,21103969164386584973547737618183471148),(46,210015244214327),(47,139100905914420),(48,1121502421094473780),(49,270245117452034053),(50,172884213733461341704850207273174021087257),(51,136896043474969),(52,2535563674273743214498086555688977),(54,463924093771915281),(56,139654687866904),(57,20771337609743961784390296086350471199),(58,1080987064193253429),(59,8356667225514579886667377781579805),(60,436884902009708561),(61,828760199649271860),(62,8194702601991943040989290775961640),(63,626470203692279150354029256729),(64,4685909879622960668689),(65,684622468900487209),(66,136903559741526),(67,9335137995816192106548),(68,170158299258831290346124376510185773178905),(69,508960088904769561),(70,14362001432),(71,4612122896731052679193),(72,132504104681649),(73,9335137974922451017888),(74,136903559970902),(75,279805582297411218033370013721),(77,567611759503734255397161606097245829398557),(78,1393940870750453478197760117887777242909761561),(79,9335115471767049961629),(80,106115691372716),(82,1589839392301105205),(83,1135044009657335833),(84,12214247449),(86,9445872497402972569652),(89,128452537753131901211975688),(92,9408979020802640289975),(95,4611978781543245357064),(96,211029054255711107796525694499831518013420859503665180),(97,572025876515373109),(98,2576145826152975343767179460263976),(99,9445872508950931685428),(100,1148557009911996468),(101,9445602261634724896913),(103,168797668231353639991157475904853425307652),(105,869299743725125656),(111,1069617976785578143752609185836),(113,16710893592),(114,1031430430359216180),(116,10000425012),(119,6936804518167793008680),(121,10268876852),(122,1416266117775047627491371575350939588489347097),(123,9445881522749001416924),(124,10537312308),(125,10000310324),(126,702645114753835061),(127,12819341489),(128,9187564022332707307677),(133,9076667379610039926836),(136,37781330187413862595395608),(139,631425893670459576589214711860),(143,16644759648),(144,132503634845841),(150,4169428075403597389832),(152,631425893670518148126872502461),(153,202326246514785),(154,136904230830105),(155,8560118009300698333224),(157,2398355985746165399560),(158,824242853374230568),(160,983009019209995691254937231378),(161,871547570499917299768749309996),(163,572017632325894206),(164,4685909879624235917343),(166,572024229798355023),(168,55011880739633654969933878),(171,626470506219318860588716105780),(172,467994533489602041545992814728),(175,1108011415368032308),(177,2039904),(178,5192928283521803565767378060378284),(180,1148518521837396020),(181,869295894159401012),(183,1031442525121339444),(185,945894399795930544750801002504),(189,34155954870277359087591444),(190,9408961009154386305064),(191,132503634845736),(195,876630),(196,8264713370900474896437),(197,4686036006804967432284),(198,136904230830166),(199,13577312604387119865903),(201,9076667382909312073768),(202,4611978777144930140165),(203,1265580220942393389),(206,8458787381582760482718055527645215),(207,4990047223805073543605530114949160),(209,262474421894895264584408702996),(211,95118829191208),(212,95118829854760),(214,90718635196456),(215,125905154768936),(217,125905692565556),(220,1026915284114505769),(224,1031425481684066356),(227,31133566489228495978668073),(229,13208377720165357772847),(230,4685981958111746515023),(231,76167935017930529062690840),(232,100617059360808),(233,1116962534965387324),(234,100616522227752),(235,127005875298344),(236,71938096854073946101915783),(237,18777576760564212836885404366586322969),(240,1035923583015108649),(241,7084382990301290471465),(242,68623971457932995266389468276872019993),(244,435582533303392589543607963695422059651101),(250,9445872513348574822452),(251,3579082717203525869585),(254,6789194543930004275240),(255,8560118009300832780328),(256,1080992019110461481),(257,8560118003803140194344),(259,9334921797192131969076),(260,572013784035090494),(263,9798992004),(265,1711506409751666741),(268,12953264180),(269,4237311749177297981555786200275051154778791982),(275,16107380848),(296,572017630178164784),(297,4686022487209253724191),(306,139653479407679),(308,136901411913752),(310,16912449560),(318,851242458490085417),(323,74958713987345482345054233),(327,106114751782952),(329,132503030849576),(333,1157562006384918624),(341,132503030603816),(343,1761304),(347,10335969332),(349,12282388532),(350,12550823988),(351,12013690932),(355,8449478081654073696308),(367,14361747481),(368,103914923008052),(370,846777896961998900),(371,828760198978109492),(372,846774597487591476),(373,846777896022474804),(375,76473745681695617339662520),(377,11437445232199360462895),(379,14161658060),(381,104465954168998),(387,9335137989766461972532),(388,101717106917416),(389,101717107744820),(390,136901614297140),(395,136901614297128),(396,7896071240446439505981),(397,106115287646248),(398,16644841496),(399,136902151184436),(400,101715093651496),(401,136901613223976),(402,1121498015665127448),(405,1121513967912951894),(406,1121519458960465945),(415,436899746759098376),(417,4612194978515957129245),(428,8523224525002509697087),(437,4685981958111477899305),(441,4685981954811802279998),(443,1603350193599430733),(447,842263300809064500),(448,139100906020916),(451,106115556941876),(452,7139715221655244070559828821950492),(456,8449410521610939695156),(457,1139511322648936488),(458,139100905775156),(467,122113314206249757130022941),(476,563009333559517264),(484,9408965512754818982063),(487,1843224),(491,1135007169977704473),(492,34156139261156903927382064),(497,869299743725330484),(499,139104932306996),(513,16644751512),(516,76473450466229845768126668),(521,1459221259950268420),(526,125358017388676),(537,138555176222744),(539,1153058409375260724),(546,12102523333613012975620),(550,982999348172468244482850267161),(552,123151745212441),(554,4686036006804967432252),(555,15053020595190753755202),(557,72845455315073572302602373),(559,3948067158065498464297),(560,68726725288027),(561,1148535560240545856),(562,1062975412785160229),(567,1657386792527913039),(569,14021110831815758454861),(576,14362550358),(579,9335083923479846879284),(589,63475837256996001871011892),(614,846777896961876020),(617,1148554810352246968),(618,1121498024322269208),(625,139103053660364),(626,64682217385380668580044853),(628,15089999660526313381934),(631,63473212974261610223621411668859650078),(637,136904499298328),(643,1121531563320287272),(644,15238334719805224304680),(648,225),(663,262472305979671133941301526556),(667,1945624864925425743),(674,563003285842878534),(682,13135072653769861390372),(684,1040432681274720422),(691,15436906723),(694,446471403013109601990363110507715066273810),(698,136901949841460),(702,4612122918174616764476),(704,68725987041340),(706,9372063014100818206782),(711,136903559790678),(712,1612349146651181143),(713,15033171992),(716,4685936913316963663932),(718,2292174755704676234238833057022001),(719,1135012671898640540),(724,1121499673590530100),(731,140200686051380),(733,1416267478904474746426018125508525269551751176),(735,132506789388328),(736,136904835899432),(737,136905372803112),(742,277331515718263861816842534956),(745,950360136957984820),(746,828760199582089268),(747,1139542110049198132),(748,623979815286658157105034461236),(749,968374534258720808),(752,14020097521898996146268),(760,72541157559089942221217816),(772,4612194978515957227561),(784,193522435891291),(794,8412152194057900466201),(796,9335174032859749425204),(797,1121528813735911607),(800,633901773785977887723682725940),(803,15101247574),(804,16710352920),(805,572024227247915039),(809,6789203543979815608381),(812,1139516820878950452),(813,279807395833728110513388732462),(814,9335174030110970650808),(816,465557455375871997211187723817059923337241),(825,262463238002884740210099429380),(826,1148557007965921332),(830,633902378211998691249024860343),(842,8449437548705657290792),(851,9445872508950931677236),(853,140754468184116),(854,16644841558),(868,1148554809747972148),(874,15385147562958698979373),(878,103366375186484),(880,1148554810351878184),(882,824250550828695592),(887,9224493537627877703720),(888,9372053976120137252916),(896,1040432130981830708),(905,876646),(909,475426708082676179631124676660),(915,1139528916379344948),(924,16710942744),(930,1126035161940942995),(932,1441221704109449264),(934,1135024766056366105),(936,1823994134176776196),(938,1842008532686258180),(939,9335174025162362724404),(940,76473745654672370307825840),(942,9408956470915042017332),(943,15033172055),(948,4611978777144930369544),(952,572024227247931452),(953,4686022469615054446621),(954,55617340003327623834951720),(959,138546787311641),(961,3514649),(962,3547417),(963,100616321048628),(964,3350811),(974,3350823),(977,2398355985748044693540),(978,3481897),(980,3547433),(983,8117490733720444018833),(984,4686036004053637881904),(985,105558955261977),(986,16644841497),(990,3350833),(996,3547445),(997,1144051203005931545),(998,508963389251969091),(999,10201260087),(1001,3547447),(1002,14942340130748496445506),(1003,53171412006152339592386521244270780445),(1007,1031445275376517253),(1008,9445872508950931791924),(1016,436899744141484052),(1023,2765551049792613207549419488314630652949921832),(1024,3481929),(1027,69826572509271),(1028,1010196854899879905402200621122),(1031,7674638256168252833927),(1032,123622995624126565484666905),(1034,1477234009930588168),(1036,124830114099735461374910504),(1039,3514711),(1045,4686022487209253806111),(1046,968374535534575763),(1053,3514721),(1054,990907379897016372),(1058,103366442246196),(1059,3481957),(1061,9372053975568368173108),(1064,3449191),(1065,3481959),(1069,4685909879623765975069),(1071,2089330854743483207648287756976153),(1073,4612235513111626752041),(1079,3481969),(1080,136354073264332),(1083,4612194980714980483113),(1087,572025876515250217),(1090,1445725305884565583),(1098,233104988913774),(1102,172881056634404904272801227475779668123673),(1107,38388006922709196480167960),(1112,1008928926910300366),(1113,1031427681042202664),(1114,81922609938484),(1118,548888),(1125,9335174032860353331240),(1137,77078282130749906077515828),(1154,819690320177823768),(1160,9408965514403885097150),(1166,4612122911576070422557),(1169,2080894),(1170,193522435891277),(1178,53332153065480),(1180,16644759607),(1181,874016801191287238682191536137),(1182,2576175538225075417860921795027005),(1186,7708202052238864384415947920293948),(1187,479164098140114835557433659434000871399449),(1193,9150575970685123567641),(1206,136902083346496),(1210,1491011),(1217,4686036006805437022256),(1241,1153060608666992797),(1243,136349240836228),(1250,7424248318089935559899494610419758),(1287,188023401275474),(1290,4169459609948045951017),(1294,210015244755006),(1297,3416421),(1300,3383639),(1301,2810185),(1303,3416445),(1307,563017030409396301),(1312,3383679),(1318,1148557009912430812),(1321,1612349146651205702),(1323,14020088508101261893661),(1324,1148557009912299708),(1326,1157562001888608320),(1329,2892119),(1330,3137889),(1333,495452590638293074),(1335,3800466178931396575270),(1336,436899747228958790),(1338,21542740048),(1341,136905774383158),(1345,1720444884831707191),(1350,4686022496006420422697),(1351,3023207),(1352,136349710721076),(1357,262470492037476332793191841836),(1361,1148557009375502524),(1363,1585335795895246877),(1375,2398346974700297912356),(1376,1148557009912398008),(1378,3383655),(1380,210015244476478),(1381,139101174472756),(1385,1724939137335443543),(1389,17613609744133712665672854680073576454),(1395,572025879401054268),(1399,436899745752383536),(1400,3449161),(1401,83568722632728),(1406,100065759387672),(1407,2924897),(1410,77380587593332631518183569),(1411,3449175),(1418,53331683213320),(1420,53331683229704),(1421,563017030140919868),(1425,27649777761),(1427,1855551774141546556),(1429,1008923976489762841),(1432,16643448857),(1433,1008923976490221664),(1434,106115154288692),(1438,4686022487208448499743),(1440,235851754471504),(1447,77380144655277889709908113),(1451,436899745752399932),(1454,193521630584924),(1456,131955757547545),(1458,193521630584849),(1466,12214525977),(1467,1080963973643952153),(1468,3514697),(1470,131948912238617),(1471,123151745474585),(1472,140202431144007),(1474,1144014369366663193),(1475,123159664394265),(1477,4686035980413936566320),(1478,1787965337157812228),(1483,633901471333126026384050061423),(1486,12101528030948404568089),(1496,1333091880732508185),(1499,12101573072442370629657),(1503,1783483730447679532),(1505,14610298737421724516418),(1509,4169450602750603296816),(1534,3449113),(1536,9445881522749001547966),(1539,100061397041177),(1541,1008906378532282393),(1543,106115288719412),(1544,140204713058509),(1547,314470321470415540720478142508),(1549,122414069709916001290829830),(1551,16710819895),(1560,53171655395067583412431608611286155295),(1563,633901773896261945780009869336),(1566,1040432681274720391),(1572,1080981565830127687),(1575,23623114831),(1587,9076874545743393079471),(1607,9445872508951535780027),(1616,9298194926832661831741),(1619,14020088513050138124341),(1623,2150190453584585897409895756611588),(1631,1261030437598470149),(1635,1441214007528095785),(1636,563017030879158301),(1639,23623114769),(1640,869299739899117598),(1647,193520556793885),(1648,9445872513900143411373),(1653,136347965202495),(1654,16644243543),(1657,77075810226508329185181721),(1663,16644489241),(1670,572025878663102524),(1671,1603411766384828452),(1673,25636626539),(1679,34155733432787281847328776),(1683,193522435891229),(1693,1787976885251530756),(1696,120960709066900),(1699,1477224662940590105),(1704,2435204420304856203268),(1706,1441220604597854239),(1707,104465954168871),(1716,463924093772234760),(1720,1148557009375428796),(1736,117653515984921),(1740,117659958689817),(1750,120960977502356),(1757,9445854497302611009720),(1775,563012082338471996),(1784,1139548160517439645),(1790,1720444885033033783),(1809,1117020816129425449),(1817,968378385771675814),(1818,1148557009375502556),(1823,22951944259),(1841,886453927976544622506294968326),(1849,107599010140683813456879657),(1850,563017030140698653),(1859,53331011706888),(1863,15237866389980641550423),(1878,16711680064),(1881,1612349146651205719),(1882,9408979012556504359090),(1885,572025878662840349),(1886,8412706204991989383300),(1893,1148557009912447198),(1896,4686022496006085288016),(1898,23623114829),(1900,16643702808),(1901,16710811672),(1902,704536),(1903,31133566489221897969254408),(1904,136905304703000),(1908,616566985904869154411413684248),(1913,1477234009930588228),(1918,13208377720165559361615),(1929,126450683011097),(1931,1126035161940902037),(1939,1860056472005304382),(1940,2150190453584401461496005454520324),(1944,119688342114800850189107244),(1945,1333091880732491801),(1946,227056064061478),(1953,572019281996030039),(1957,1612476690469806167),(1958,572025879535607895),(1959,6936846558870249725476322070962180),(1960,1035890043883544624),(1964,11363649245956354228265),(1965,235852828254300),(1975,10920927390935567114248),(1976,1585447395251560456),(1981,1842020080779730948),(1984,136895036579864),(1988,14905541226988472623148),(1997,14020088513049668362285),(1998,5755951639738425180188),(2003,869283249305419806),(2004,6789226075724599771238),(2008,9408947469215426076850),(2012,9076667380160534036652),(2017,1148522370866495654),(2023,9445881521098123124919),(2029,13577312604387119996969),(2030,123314344747334449559617602),(2035,14905446628856040955950),(2041,14905446628856040898589),(2043,13208332683068834242601),(2044,2150098845719558013830939430526982),(2048,1603336999258103813),(2062,15089733919008555704326),(2079,37783101282035265012547652),(2085,1612476699126849623),(2091,1603372184301789285),(2101,16644489303),(2104,136902083084312),(2105,508967238280945744),(2107,15237839367829363499111),(2123,16643711031),(2125,2150158270771006118245676664365097),(2127,16643711001),(2129,42041724014258893791073901641265717390),(2139,193520556679197),(2143,1139540462795194525),(2144,7748194942240954521428800699899948),(2145,4685936913316963606569),(2146,1441221704109383721),(2152,508960086958481428),(2161,15237582618667453521951),(2173,1477236207812550661),(2175,16710893598),(2179,122113314269304002955452476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743073 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254001809713dd 0xfc03f80110012 0x2404a8b7f00ea 0x1ce4008407f8022) (w 0x2660388010812f 0x28a4562904b1801 0x19341ec8869073e 0x296452683510bba)) (q (w 0x12fc04c86910e2e 0x10c2a180971e86 0xfc1418011012a 0x1d4004807f0b26) (w 0xfe008807f0866 0x2df203ac3890aad 0x240088095007e 0x142c008803f1dc2))) (q (q (w 0x1acc768403f8022 0x26600482de80ff 0xc4e0807f007d 0x1fe25f80090022) (w 0x28bc48886b10435 0x20d430686110c26 0x14a42928ccf20e6 0x26fc45185df0032)) (q (w 0x1c8c0be83c70196 0x25e434b807f139a 0x268c02184bf0132 0xfc00189c11386) (w 0x44004898f0656 0x4200cc009137a 0x43c010407f80ce 0x6403380998f9a)))) (q (q (q (w 0x6600c8b7f0022 0x377c2c08025120d 0xc4d189c31382 0x6401f83630022) (w 0x26403f80198012 0x2a3c23740198032 0x245c340259dfa 0x245b040198032)) (q (w 0x104a00cc01900cf 0x1fd40298e731bbe 0x20d480e8b8d1446 0x156c06c80d10852) (w 0x268c8688b151632 0x12fc037812d1386 0x2400880031382 0x240c4a34053807e))) (q (q (w 0x1e1443988390266 0x2edc4028b791002 0xfc03f84250212 0x2ec2029c01900a6) (w 0x351c40287a91aae 0x32c45284c3050a 0x1094189829b078e 0xc4e8810f12f6)) (q (w 0x28a4330409993b6 0x1fec30885e50f92 0x351c0ed8fdb100a 0xa0c014886d084a) (w 0x11942c840ab90ee 0x200442981f1173a 0x18fc410881d0f52 0x135c6538a0f0bba))))) (q (q (q (q (w 0x2be141806f0d6a 0x19bc42a881f141d 0x2bc29786d3128a 0x221c05584b50976) (w 0xa0c43b8029139e 0x201c04c899106c6 0x274c4d38145084a 0x14c4de800313a2)) (q (w 0x4401f80430012 0x12e419f40198032 0x20447ee40298a52 0x14e0378d690a8a) (w 0x2bf200cc01900cd 0x3d0c46988bb00b2 0x8202cc003118e 0x16445788bd0222))) (q (q (w 0x164c0468003118e 0x10c0a2803f0012 0x16600c80110a1e 0x1354065806d1135) (w 0xc463811b1172 0x22ec39188af1176 0xc4638f4311a6 0x10c008850f0c12)) (q (w 0x642c9803f011a 0x6477080590012 0x66008850b0022 0xcac35786971b31) (w 0x170c004898f0e6e 0x25427280110032 0x4404280090022 0xc5c6cc403f8012)))) (q (q (q (w 0x6401f89cd0dc2 0x228a01fc0110012 0x18ec06589bf00d2 0x2394483810712f2) (w 0x2544e189a3011e 0x244c7832b0e6e 0x2404280110032 0x241a021c03f0022)) (q (w 0x270c2948525013a 0x10c03780bf1346 0x240088095007e 0x155c33980a480b3) (w 0x18c05f8059120e 0xfc4e189a300de 0x4404a804306c6 0x2400880850012))) (q (q (w 0x1a5c18b86ae807f 0x642e180a90087 0x1ac74340598022 0x1ae03f803e80cf) (w 0x16439b87b3007d 0x138a03fc0190022 0x1a4476580f70c56 0xc01b40859822)) (q (w 0x192047c011007e 0x25ec032c4250a8a 0xf5c4ba810f1302 0x6402c87290e6a) (w 0x23c03f8011007e 0x4402c871f170a 0x1dfa047c03f0032 0xfc00c80590e52)))))) (q (q (q (q (q (w 0x6c37740998022 0x1f417f87510d0e 0x30c086839f0206 0x1a5c00189ad13d2) (w 0x38fc860401b862e 0x1efc10f8a291482 0xb040e882cf001e 0x1f617f82fb0562)) (q (w 0x3c0d48031026d 0x74437784f502fe 0xbec343868d0582 0xe7c03e80cd05fe) (w 0x151406185230a52 0xc5c34b85c31a1a 0x6c21286b306c6 0x1fc00c808f0132))) (q (q (w 0x1cd40c4803f0022 0x1fc008801900b2 0x16438f89230132 0x1fc200dc0190022) (w 0xc606b8361113a 0x1a1c05083e519c1 0x3b7c0df830105f6 0xc4c31d80931216)) (q (w 0x42403780a90d2e 0x44394803f0036 0xe5c02b40598032 0x4439485431366) (w 0x240202bc0190be6 0x1ac01f810900b2 0x1540a6805280b3 0x245c48186b300d2)))) (q (q (q (w 0x1bc212845f0212 0x18f4008863b1216 0x6c08480a90032 0x42402c8901007e) (w 0x3e9a029c06b007e 0x35c47381010212 0x274c01f801b0346 0x2a431d89cf134e)) (q (w 0x1ac28580190022 0x14c4b6801100a6 0xc407a40538022 0x38fc5158b9c8063) (w 0x2b4c689405587f6 0xc202cc5cf0ba2 0xc602a805900ca 0x42006c4cb0019))) (q (q (w 0x14c018810921fe 0xc601f801b00d6 0x20042228f7b0fe9 0x68c03181270f02) (w 0x14e212806f01ae 0x196480863b1215 0xbb41898cd105f5 0x19476f81bf1202)) (q (w 0x64054806f0062 0x6c03581090022 0xd840294065807e 0x3dec014845680a7) (w 0x282c1b1854500c6 0x24d402988f500ae 0x1bc01889fd13ce 0x1ac212801b00ca))))) (q (q (q (q (w 0x243c0294069807e 0x6c035810900ca 0x15c48b4053807e 0x23a203ec01b11aa) (w 0x6403e89e5008a 0x84c22b40458152 0x11143fe8029145e 0x18c49a8f7b0fea)) (q (w 0xf4c36583630a8a 0x14c022406380de 0x1ac21280630212 0x1a401f801b00ca) (w 0x3dbc7948f58808b 0x2712029c7a90f92 0x14c4028857102a 0x1d543a888671fce))) (q (q (w 0x40c0e181c901b2 0x158c76f845f0346 0xc400c863d008a 0x109400d806500de) (w 0x424481803f00d6 0x42400890ff007e 0xbbc6dd401b807e 0x143c02188b88063)) (q (w 0xfc39b9070807f 0x6c04686490236 0x4400c85c30012 0x143c3e7803e808b) (w 0x170c004801b011a 0x14e0088019007f 0x14c394850f039d 0x1c400880190036)))) (q (q (q (w 0x11600d80450022 0x1efa029d001195d 0xfc41a88f591d1e 0xbfc15882c10122) (w 0x1354069863b09f6 0x22ec45c87370d2e 0x23400887390032 0x46c28780090036)) (q (w 0x2400d808d0022 0x11400d80110c92 0x198c160812080c7 0x3d2c0df860d060a) (w 0xe7c5148ac51e6a 0x22b41b0859900ee 0x22f42de80570be6 0x1a5c036889b1192))) (q (q (w 0xc46390c31172 0x1ca400d8009011a 0x25a02bc0190022 0x66c68740658036) (w 0xd4442088c51366 0x438c3948057115a 0x22bc0e7885b0292 0x6c04680190022)) (q (w 0x4428780650012 0x440388063008a 0x1c7c01f40458036 0xfe0088019008a) (w 0x240468c1f0021 0x3f42aa40578036 0x213c17d8a2303c2 0x18ac7598a6b1162))))))) (q (q (q (q (q (q (w 0xf2448880350c1a 0x66c17f86871f9e 0x34c31d867d09f6 0x22ec02b88b909aa) (w 0x1544004808d0006 0x1ce434880190e3e 0x114287801b0022 0x231201ac03f0022)) (q (w 0xbb40e381e309a6 0x6c04680190022 0x102202bc3d30012 0x304471a8aa30172) (w 0x283c531800080c7 0x1cc2be86770a52 0x64688363115e 0x6400885bd00c6))) (q (q (w 0x240468425117a 0x6c02b88b91192 0x3cd4423805280c7 0x1efc3e283a304f2) (w 0x22f47ac87a3157e 0x66c004801b011a 0x2e46b840538ac6 0x3ad453882f70a46)) (q (w 0x44c02982b10cee 0x1af46088c37115e 0x23421280190e3e 0x15c45c88c90012) (w 0x231400880030ace 0x15c000801b00c6 0x23421288bd1192 0x11428780090036)))) (q (q (q (w 0x19401f80350022 0x6008801b01c6 0x2645d863b1171 0x2732008c1d105f9) (w 0x313c3ea401988c6 0x138a00dd0b719be 0x14a440440358a7e 0x6c7f981e8807f)) (q (w 0x41ca8df08037 0x27b46758598808b 0xd44000802d00a7 0x143c84b89870dba) (w 0x1d7483540578002 0x120402b80f31412 0x267202bc50f0002 0x86428280570a1e))) (q (q (w 0x70445a40578002 0xaec18485db0d2a 0x3fcc88340638002 0x1a6000808680cb) (w 0x33fa035c503140d 0x1ce28182af00c6 0x254c25881210cc9 0x27c3178915167a)) (q (w 0x15fc35886c110e2 0x42fc1c882e9082a 0x3e41ca8727008a 0x17cc157899d0a86) (w 0xaec035800b1412 0x1160008939130e 0x21c409084b10055 0x1afc3608415167a))))) (q (q (q (q (w 0x17cc3748d410d62 0xae000800b1412 0x1fc430d81051ff1 0xac291814716ae) (w 0x6041d880811156 0x26d44fb8057122a 0xabc4ce855100e6 0x1a44f6800b1412)) (q (w 0xaec243804511e2 0x40358939130e 0x337c85b801a8057 0x1fac41f853702e6) (w 0x1e145628a410f4a 0x6e3bd87810f06 0x4145ab8209019d 0xac1a889150762))) (q (q (w 0x6c65f8127019a 0x28244f6804511e2 0x27dc035800b00d2 0x2674039806f136a) (w 0x1fa2005c001055e 0xeac3a48a15002a 0x1a7c2b2802d130e 0xa0c037836b13da)) (q (w 0x450084bf133a 0x12fc0378d1e802b 0x1e9c2918f5a8057 0x6442bd8f3309ea) (w 0x9f417440458506 0x261c15d8eb5008a 0x27b40bd80cd0056 0x261a015c00109b6)))) (q (q (q (w 0x2824015802d1a3e 0x2c50084bf002a 0x1cc037899d00d6 0x140c08f8001055e) (w 0x33fc000816e8017 0x140c0058057119e 0x1bc25f8d688017 0x2c02b8402802b)) (q (w 0x234400580a68057 0x1972022c02b00ae 0x1a600085c10646 0x2b042c988d30be2) (w 0x231c19185c10a16 0x22ea035c0010006 0xc4192831f2186 0xc46387290b7a))) (q (q (w 0x231a018c00100d6 0xc42f8406b9e86 0x15c04a8003118e 0x114015850b0b26) (w 0x12ac01a40318016 0x2a8c71a80850262 0x1c5c34885f30b7a 0x234c0648afc80e7)) (q (w 0x2c04a80570062 0xc600080450056 0x15d402f8261033d 0x6bc34b82bb1166) (w 0x15e00085c10646 0x15c01b880716ed 0x254018800300d2 0x1a6022802b0016)))))) (q (q (q (q (q (w 0x1de0008381191d 0x228425881210cd5 0x1bc087806d1ad2 0x10dc03b8c0b006e) (w 0xc2f987290b7a 0x2df201bc0010a16 0x1de0018f13100e 0x2540188069006e)) (q (w 0xde022802b0016 0x16f403984371709 0x262a034c0010e52 0xc8c2e08ac100ae) (w 0x22c4c240578002 0x15c08489190192 0xdc2128069021e 0x2c04a80450062))) (q (q (w 0x302a02bc0010056 0x142c02b89db0192 0x2540228031006e 0x3c4c000802b0016) (w 0xac00180950062 0x864480400b8016 0x425c76e402b8002 0xafc07482e68063)) (q (w 0x418d816a806f 0x15e5988030808b 0x212a01bc001006d 0x1a600086a301e6) (w 0x7fc10180ff009d 0x1ce00081d50612 0x5c027828f03f9 0x75445981af01ca)))) (q (q (q (w 0x74c00540178002 0x267450486dd06a2 0x261c079875d0432 0x13e00088cf00ae) (w 0xa1c3ff80ff0ee9 0x5c2df899d1402 0xd444db842500e6 0x22cc01b81c11392)) (q (w 0xaec0d7830900c6 0x15c4c3802d13da 0x245200bc001009e 0x30427440638c96) (w 0x149401f83570f12 0xec4415864b0a52 0x27dc48a807d8d66 0x27b4359814d136a))) (q (q (w 0x14044eb800b005a 0x1fe0008057130e 0x1acc03f836900c5 0x116a031c00b1392) (w 0x1440b084c70146 0x14600080f90fbe 0x20b4131815502b1 0x1444db80831f86)) (q (w 0x1e4455812103b2 0xba400783510c5a 0x275c00b812306fe 0xe44026804f0a02) (w 0x15c4c380f90576 0x426c61840518002 0x3dc43108c4f1aaa 0x1e945bc883b0fd2))))) (q (q (q (q (w 0x3f0c0df81ed0f4e 0x26d44fb80510322 0x275c027801700de 0xe44026800b0a02) (w 0x15c4c380f90576 0x2bba028c9150002 0xe6c19a87f115b6 0x21c203cc03d07a6)) (q (w 0x131c265833f1702 0xa9411c880f0962 0x1bc4da89f700f2 0x1e60fb88ab11e2) (w 0xaec719839f16ad 0x167c03c81e10002 0xda4296802d0d96 0x275c00b800b11e2))) (q (q (w 0x261c28080510302 0xf4c027812300ae 0xe8c06f40798002 0x4ec3c28197075a) (w 0x1fe2968369024e 0x33415d807905d1 0x275c02888f100fe 0x1bc02b89870a02)) (q (w 0x27dc4da804f002e 0x173203cc0010016 0x1b5c7b88621189e 0x1e9c5178b791076) (w 0x3f0c0df81ed0f42 0x6440d98769009a 0xaec4da856900f2 0xda4027801700de)))) (q (q (q (w 0x280402888f10a5a 0x261c28089d70016 0x102028c00100ae 0x14448a4079819a) (w 0x1464e480631412 0x245400081051aa1 0x5ec25f801d123a 0x26d400580510506)) (q (w 0x275c01689ed002e 0x15c4c389c90a02 0x3ee200bc001009e 0x5c4ce8c0f058e) (w 0x261c15d89c90d46 0x13a00bc00100ae 0x13ba00bc017213e 0x42458d8a4106e2))) (q (q (w 0x15140148d271066 0x14b421286b3029a 0x13e76d8016805b 0x13c6cc8503002d) (w 0x15e86188c680a3 0x18e46683431159 0x1fe00b8c1f00a1 0x20603f8269002d)) (q (w 0x13a43b881951f11 0x186c3ea84571ef6 0x3d340a685450052 0xa6359842500de) (w 0x20403f8c0700a1 0x747bd803e80a3 0x5ec25f8935067e 0x1fe141806f084a)))))))) (q (q (q (q (q (q (q (w 0x53401d807d115d 0x231c46984250d66 0x2c45e8edb1192 0xc34269850f0006) (w 0x2060008051002e 0x22cc01b8073041d 0xc3415d81c1035e 0x241a01bc001002e)) (q (w 0x61c4d1814500fa 0xc64325890680e7 0x2704359814d00e6 0x1640144073939a) (w 0x1cc084891900aa 0x16f428180370102 0x144186863b09a6 0x400580170006))) (q (q (w 0x2c04080731e26 0x140c269863b0006 0x40288017061a 0x263c3d9800880ab) (w 0xbb431d850300aa 0x2600b80510a1e 0xde00b85c1006d 0x27044e3807902f5)) (q (w 0xc34b83d30a06 0xdc00b830d0012 0x13e0008051009e 0x13c281815f131d) (w 0x400b80510d2e 0x15607c8040809f 0x2401b869700c6 0xf4c00b850f061a)))) (q (q (q (w 0x166000800b00a2 0x4186869700a9 0x42448e88d500ab 0x1645be8283097e) (w 0x13c01b800b07a6 0xde00b80510012 0xbf429681bf14dd 0x12fc59a80d3115a)) (q (w 0x2c39c8ee11176 0x143c18682bb0d2e 0x15d2005c001002e 0xdc00587b301ca) (w 0x14400b8009009e 0x58c00b40098002 0x417340098012 0x5e00082e48017))) (q (q (w 0x303a01bc001063d 0x4175404f8002 0x16600080f880a3 0x3ea031c00101d1) (w 0x415d40738002 0x1f600082bc80f3 0x2b2a040c00105c1 0x454840838002)) (q (w 0x21e00085a8810b 0x10da045c0010649 0x42db408f8002 0x12600080488123) (w 0x1762049c0010ba9 0x402f40978002 0x266000864080bf 0x196204ec00111c5))))) (q (q (q (q (w 0x433a409f8002 0x1600080048147 0x18d2052c0010bad 0x403d40a78002) (w 0x2a6000857480f7 0xf8a055c0010999 0x415b40af8002 0x2de00086a68163)) (q (w 0x1b2205cc0010d55 0x47ce40bb8002 0x2fe00086f0817b 0x1c6a060c0010e01) (w 0x43ab40c38002 0x2b600080ac8197 0x31a067c0010fc1 0x406440c78002))) (q (q (w 0x34600083e68193 0x126a06ac0011079 0x442240d78002 0x106000804081b3) (w 0x1e1a06dc0010215 0x403040dd8002 0x37e00085d280c3 0x2cd2070c001060d)) (q (w 0x407940e38002 0x39e000830a81cb 0x18e2074c0010619 0x41c340eb8002) (w 0x26e000809a81db 0xc8a078c00102ad 0x410c40f38002 0x3de000832081eb)))) (q (q (q (w 0xc6a07cc001022d 0x401340fb8002 0x3f60008206804f 0x6b207fc00103e9) (w 0x40b441018002 0x42e0008308820b 0x1b72088c001034d 0x407741138002)) (q (w 0x45e000839281df 0x64a08cc0010bb5 0x409e411f8002 0x60008904824b) (w 0x2722094c0ed002d 0x131c006412b8b1e 0x131c078400d816a 0x3c667f8ed8816b))) (q (q (w 0x2ae06c80ab041d 0x4b60318073041d 0x2e03981010015 0x2c10780630081) (w 0x233c053810b0232 0x3c403c86a300d2 0x275c4e480090dda 0x156c532805c80c7)) (q (w 0x146080805080bb 0x1a8c08c811f0155 0x142034c0fb00f2 0x4a2028c20f00e6) (w 0x36402840f180b2 0x3d408388ce80a3 0x2bfc49240d9922a 0x1a44c3410186ee)))))) (q (q (q (q (q (w 0x27244eb80a701b2 0x2403180f5119e 0x50a034c50300c7 0x20ec00b82b105e6) (w 0xd441ab83670fa6 0x37f43b88899112e 0x1acc4e189a301e6 0x1641d5812b012a)) (q (w 0xa2a083c06301b3 0x2b9c26087bd044a 0xe7c59e803f1716 0xd4417e89071636) (w 0x5c12081d1029a 0x268c079805900f6 0x4ac04a86b31386 0x41c4bc869700f2))) (q (q (w 0x18c31e8069131e 0xc040ea812c820f 0x239418c8eba8233 0x18c0838069012a) (w 0x36425f80c4820f 0x4ac4df89c3138e 0x3660048503131e 0x23944e3852d0315)) (q (w 0x140c04a812b137e 0x24031810701b2 0x241a06cc063031a 0x3c4472852d04a6) (w 0x141c021868112f2 0x3cc4e385c30e6e 0x2544de86b301b2 0x182021c06900c6)))) (q (q (q (w 0x21ac4728a2320ae 0x12fc0c586450a5a 0x26f4021860f0bbe 0x1a404a812b137e) (w 0x10e004806301b2 0x10c24080a71181 0x10e0048069137a 0x233a030c00913c5)) (q (w 0x425c021406381ee 0x17c060805280d3 0x233c4c3811306a2 0x1a4021826d133a) (w 0x3661cf88a680a7 0x41e07b81d105f6 0xd1417d80b10dc9 0x41c007807b0186))) (q (q (w 0x39409281130126 0x278c467807901ee 0x1562007c009130e 0x1e400789ed03ae) (w 0x14c467898701ee 0x144a007c0690086 0x142029c4f70246 0x42c0e881d500be)) (q (w 0x14e029804280a3 0x2040ff400f801e 0x2c143ac8ebd014a 0x12c444d86e70556) (w 0x155c2ad8ccf0a46 0x2c4638f271066 0x19fc340850f0756 0x232c3948ead0cf6))))) (q (q (q (q (w 0x3cc02180030b86 0x3c1368ee10012 0x29608780428103 0x206021810f0101) (w 0x3cc2e1850f1dd1 0x42401340b19dc2 0x225207bc9890187 0x3acc53588530cde)) (q (w 0x228415587590c1a 0x109442f80670962 0x29ec4ba897d0ac6 0x170c07b88cb0d2e) (w 0x19e004804301e6 0x1e434b80510601 0x3cc0338a03130a 0x19e00780810162))) (q (q (w 0x143c462801f118d 0x2400180431bfa 0x43c033800f20e2 0x36417f401f8086) (w 0x231c45c80790d2e 0x3cc0018081918a 0x3d32058c50f0012 0x24c3528293172e)) (q (w 0x3cc3408a7b00f6 0x2402c85c30d96 0x1bb405f897c81b3 0x2c9a083c00900b2) (w 0x1e7433285090bba 0x3d3401f84b10c1a 0x25fc2b1814d10be 0x343435989751302)))) (q (q (q (w 0xa4c1a880bf024b 0x164376807b002e 0x151449e4129820e 0x5fc21281251e9a) (w 0x1e403e897512fe 0x3640838a370252 0x1acc2e180f30006 0x23a4212803a820f)) (q (w 0x398a092c00913ba 0x1e6c449803d10a2 0x25c3ea8a1d025a 0x5342b18545073e) (w 0x23ac476842505fe 0x49451b8e7511c2 0x41c0a880790d2e 0x1acc36580f30006))) (q (q (w 0x43ec7a7403d8162 0x1fec4198b0708e6 0x287479388931102 0xbfc7a6839f0c32) (w 0x265403c8697084a 0x264c4c6899712e6 0xc02180b1007a 0xf600486b301e6)) (q (w 0x22045c58f9b0515 0x115c79387bd09d2 0x15141cf861b0982 0x3d3442f8101029a) (w 0x143c62488cd05fe 0x26142b180790d2e 0x27cc4f089eb1336 0x10c27b803d1362))))))) (q (q (q (q (q (q (w 0x1acc00780f30006 0x3e004801f00ce 0x19fc006826705fd 0x39c03c80d51b5a) (w 0x2d401a400d8532 0x1b471188ab001a 0x24089805f0b1a 0x3406089ec801b)) (q (w 0x6e401c8033005e 0x44c06e809300be 0x1a44c3807901ce 0x9b450088cf010a) (w 0x360048043001e 0x3b5403a81411785 0xd9444e8aee803f 0xd54798402f84f2))) (q (q (w 0x2efa019cb57028e 0x94201ac3af074a 0xd5460b8bbf04e2 0xcc295889d0a4e) (w 0x1aec3b94033805e 0x20ec564801e807b 0x1fac4428a4117fa 0x2efc86287e30fce)) (q (w 0xd40178103007a 0x27dc4da844d005e 0x36029800c803f 0x1c01c80df01ad) (w 0x24c32981b91a1a 0x261c03c80e701ba 0x10c4678085212e 0x34007899d0012)))) (q (q (q (w 0x13a401f805a800f 0xa42dd893506ae 0x278c431887f00de 0x10c35989b513ee) (w 0x3c003899d0012 0x428c3334007801a 0x48463382670302 0x12c405b80cf018e)) (q (w 0x20cc2ab855b0a46 0x1a5c17f839f1e4e 0x22c45c889b00f2 0x1ca4861806d0172) (w 0x9b428788cd118e 0x1c001800f0086 0x5047c48032801b 0x40c017801b1836))) (q (q (w 0x25fc46e806f021a 0x2fa00dc9751302 0xbe07486970dda 0x6e43b88351010d) (w 0x1a3c05b839f0d62 0x1cc27584f10152 0x6c03c8697005e 0xc2b387290172)) (q (w 0x29407b80770012 0x1c0078043001a 0x15a006c0071d5a 0x6e00180430a1e) (w 0x6c045850f0101 0x1c001800f0086 0x25fa00dc009001a 0x43c4ba89810052))))) (q (q (q (q (w 0x23ac4768028805f 0xa63598e7511c2 0xa4019c059017d 0x6c017869701d2) (w 0xc00780430dda 0xca00dc00d000e 0x25cc46f869701d2 0x22ec037810f005a)) (q (w 0x6c4c689950a1e 0x3c02186ed001a 0x33b2003c0070006 0x36021800701ea) (w 0x2bca007c0f5119d 0x34c17f401b81ea 0x6c00080790d2e 0x6e01b80f507a6))) (q (q (w 0xdc06584f101f9 0x10c087801a8053 0x2622017c007001a 0x170c34086970052) (w 0x1a5c06d40298a0e 0x280c4c28051022e 0x13c404f40298052 0xce5ba877f01c2)) (q (w 0x8044c2872d011d 0xc01480331406 0x1c00680090036 0xb2014c02f0086) (w 0x158c46e8d271276 0x29ec06c897512fa 0xce00485070d2e 0xbfc04381110141)))) (q (q (q (w 0x261403c8697023e 0xce00d80370066 0x3b45a7806d1141 0x25d44bf802d11ba) (w 0x1cdc03780370006 0x21c11b8666806b 0x2bc1f280a10962 0x3d3417f8d690c1a)) (q (w 0x12434b8079006e 0xd740f240398e6e 0x349c686883306e2 0xe44f488eb0a5a) (w 0x1bc1e9803501c6 0xd6001801b0066 0x27ac071802d11dd 0x1bc01a89b1130a))) (q (q (w 0xa400d80030066 0x10c003800d005e 0x15bc206859c800f 0x2b24336865b0c9a) (w 0x288c520886f1506 0x185c41a88331072 0x16141b9855b00ba 0x1bb403089f7097e)) (q (w 0xbb44ba80070c7a 0x192006c99d0756 0x1f5429180ad0482 0x1f8c4198cdf0aae) (w 0x31483b81cd097a 0x2c8a00dc1170216 0x23c400d89ed1032 0x281c05c89b513ee)))))) (q (q (q (q (q (w 0x1c31e873f0216 0x261c4ce80610dda 0x1f9200dc043001a 0xf7448a87e3033a) (w 0x6447a189ed04ca 0x233c08980dd06a2 0xa0c03086ed117a 0x2e400f88f08053)) (q (w 0x267400d8029140e 0x1bb4003863d0e7e 0x36021800d130e 0x22ac06a87af0839) (w 0x2d94077868d0a46 0x20ec1a886530bc2 0x225c57388f1145e 0x37f41d58e751122))) (q (q (w 0x18403185df133a 0x43c00486b3119e 0x6e00680070086 0x1154573835913d9) (w 0x1640e8801706a2 0x1e408588f100f6 0x177c4ce89871cea 0x1acc003801b00c2)) (q (w 0x12dc4c14017801a 0x218c3d88a9b0c2a 0x26741418a3708c2 0x177c54689b513ee) (w 0x1acc003801700c2 0x3d0c4ee400d801a 0x1aa00bc0090006 0x1dc00dc0030a1e)))) (q (q (q (w 0x34003863d0086 0x3d46768042801b 0x1bb4011401f801a 0x6a011c63d09ee) (w 0x45c06d401b821e 0x29ec4f7897f00a2 0x7c001801b1e86 0xa600680070086)) (q (w 0xb602780791879 0x2ac0168f4313d9 0x1e40278a070106 0x1c0218069130e) (w 0x804075402d801a 0x8c041872d0132 0xa40168003006e 0x34003863d0086))) (q (q (w 0x3d0c4bf40238012 0x3324023800301c6 0x18f437680170bbe 0x7c00d80030d66) (w 0x3400380430046 0x1c3af8042800f 0x1e408c80be800f 0x5e281899c801b)) (q (w 0x272200dc501000d 0x6c323401f81fe 0x1434003401b800e 0x6e00d909f119e) (w 0x6a011c02b115d 0x2672003c0070a16 0xc44c3400f801e 0x1d12014ccff0037))))) (q (q (q (q (w 0x42015c20f013a 0x1a740858079079a 0x1a74096802a8023 0x1e4005807b0096) (w 0x2e008869d0216 0x16342b380291412 0x46004800707a6 0x104441b8af11de5)) (q (w 0xe9c3eb8751189e 0x149c2958115023a 0x3ea2015c4bf14ea 0x1e408589ed03ae) (w 0x4600380110052 0x2bcc76d40298a1e 0xa600880291172 0xa44c587cb0021))) (q (q (w 0x142c595402d800e 0x140c008402f8a06 0xc46c880288063 0x25e2018c029021e) (w 0x25fc4c285030042 0x1b844ba80030062 0x8600880f3005a 0xba016c32d12f5)) (q (w 0x8600880290042 0x8434b80f30019 0x159c1e9800b0022 0x2401080110006) (w 0x460038a08801b 0x114343811102c9 0x8607d80f101da 0x1b54437818f0135)))) (q (q (q (w 0x14b45e588351072 0x33fc0074029954e 0x295c04d402f801a 0x75c1804031945e) (w 0xce08580790d3a 0xcc2b380910015 0x460048011005e 0x143c00f810f1175)) (q (w 0x4452e899f0a06 0x4200fc007001a 0x34ec5e1402f8a06 0xee481f840d0822) (w 0xbc4c78425004a 0x26542b18997131a 0x264c2ef84bf0006 0x266c4c88973003e))) (q (q (w 0x4407989a10dc2 0x2c0048007001a 0x444d080030ace 0x142c0048007001a) (w 0x1c491400b8022 0xc456281ca803f 0x14b455388351066 0x28c27880f8804b)) (q (w 0x2c008869101e6 0x1f4010402f8012 0x1c8c34880f301e2 0x62010c0110016) (w 0x34466850316fa 0x7c07986e101ea 0xc6003800b0022 0x13ec4be810f137d))))))))) (q (q (q (q (q (w 0xce00480110a06 0x442818f810119 0x1d3201ac00d0002 0xd401780110a06) (w 0x94472402f803e 0x962b189791386 0x109408780890179 0x25d40068563004a)) (q (w 0x12fc01080110a06 0x23aa006c007006a 0x177c00687130052 0x4400184bf005e) (w 0x2ccc019801f0042 0x4400580f50a06 0x244005400d8062 0x44285801f001a))) (q (q (w 0x1a4402c80408017 0x43c053400d81d2 0x86287801a8023 0x233c281811b0119) (w 0x8601088b9115e 0xf4c07280e70081 0xec45640258d3a 0x9b476d800d084a)) (q (w 0x233c00180c9118e 0x7c01080251186 0x2dd4053402187a6 0x25ea012c00b0012) (w 0x2a014c02508a2 0x82008c0090022 0x427c05340298052 0x294a017c0090016)))) (q (q (q (w 0x9c48585450ada 0x42421281031206 0x4ec1ef8ca104e2 0x1e0c3f5877b158a) (w 0x49c3c08801102a 0x24003806f014e 0xe7c04b80cd0016 0xc074800d0152)) (q (w 0x3603c83d3005e 0x275a009c0c90025 0xa4009800d026a 0x8a006c01f0042) (w 0x40078edb0236 0x43c00c4001801a 0x944bd89d70a06 0x6003800d0002))) (q (q (w 0x3c0748fb120e1 0x434e8079001a 0x24400b4013803e 0x33ca011c513002f) (w 0x64011807901d2 0x40098123002e 0x6003801f001a 0x4400082271199)) (q (w 0xbfa006c00113aa 0x3940738093009a 0x261434e8079119a 0x29a009c007140a) (w 0x2754006801316fa 0x6004800b0002 0x142c3da400d879e 0x2d02000c001001a))))) (q (q (q (q (w 0x12fc7fb88550056 0x1c038400d8016 0x231c00688ac800f 0x23404588c51192) (w 0x140c560850f0b26 0xc0688201000e 0x431e826d0036 0x1e005800912ea)) (q (w 0x275c4c39097014d 0x632006c0090016 0x4e0058009014e 0x43c4bd801512fd) (w 0x1c00680030026 0x412003c00b0002 0x233c07280e70126 0x9b400f80c900f2))) (q (q (w 0x29c4eb400d800e 0x12009c00b0012 0x40c00e814b136a 0x331c086812716ba) (w 0x2cc3f487811072 0x2c03780010506 0x16009806113ae 0x1428180c30129)) (q (w 0x82003c007001a 0x1fc4bf4005800a 0xa0c0538f510022 0xb4004800b12ea) (w 0x3c5c04b400d8006 0x1cf402a80a90dfa 0x1e434b80e9011e 0xc2b38201001a)))) (q (q (w 0x1c3658021000a 0x2c00083d30c7a 0x1e18e80058012 0x1c84f86ad0009) (w 0x1c2858004800f 0x4a003c00f000b 0x1e2888007213e 0x1a006c2010175)) (q (w 0x32002c0051d5a 0x1400180010c7a 0x7c0058009000e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h106 h108 h122 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3656,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1038,(R Z4162 u60 60),Z1038,Z1038⟩,(R u37 (R u1 Z1678 1) 37),Z2797⟩,⟨⟨(R Z190 u100 100),Z3873,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1199,(R u101 Z1935 101),(R u121 Z2938 121)⟩,⟨⟨(R u11 Z515 11),(R Z3966 u79 79),(R u11 Z515 11),(R u11 Z515 11)⟩,(R Z1391 u75 75),(R u108 (R u106 Z2250 106) 108),Z3246⟩,⟨⟨(R Z826 u79 79),Z4059,(R Z826 u79 79),(R Z826 u79 79)⟩,Z1533,Z2586,Z3436⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u36 Z1770 36),Z2830⟩,⟨⟨Z333,Z3902,Z333,Z333⟩,Z1222,(R u101 Z1987 101),(R u121 Z3040 121)⟩,⟨⟨(R u11 Z538 11),Z3986,(R u11 Z538 11),(R u11 Z538 11)⟩,Z1434,(R u101 Z2322 101),Z3296⟩,⟨⟨Z903,Z4078,Z903,Z903⟩,Z1554,Z2636,Z3509⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3775,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1129,(R u36 Z1831 36),Z2863⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z3930,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R u121 Z1274 121),(R u36 Z2029 36),(R u121 Z3138 121)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4018,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u85 Z1475 85),(R u106 Z2373 106),Z3316⟩,⟨⟨Z941,Z4126,Z941,Z941⟩,Z1580,Z2688,Z3564⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3820,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1166 85),(R u101 Z1894 101),Z2906⟩,⟨⟨Z486,Z3947,Z486,Z486⟩,Z1331,(R u121 Z2102 121),Z3204⟩,⟨⟨Z713,Z4036,Z713,Z713⟩,Z1512,Z2488,Z3339⟩,⟨⟨Z985,Z4144,Z985,Z985⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2765,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1044 21),(R Z4166 u60 60),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 (R u65 Z1704 65) 101),Z2803⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,Z1203,(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨⟨(R u11 Z519 11),(R Z3972 u79 79),(R u11 Z519 11),(R u11 Z519 11)⟩,Z1422,(R u108 Z2259 108),Z3257⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4063,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1539,(R Z2592 u122 122),Z3449⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),(R u36 Z1775 36),Z2839⟩,⟨⟨Z353,Z3914,Z353,Z353⟩,Z1226,(R u101 Z1997 101),Z3096⟩,⟨⟨(R u108 Z610 108),Z3997,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1438,Z2343,Z3301⟩,⟨⟨Z921,Z4087,Z921,Z921⟩,Z1559,Z2643,Z3515⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3782,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u21 Z1133 21),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z441 65),Z3934,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1288,Z2052,Z3155⟩,⟨⟨Z678,Z4024,Z678,Z678⟩,(R u85 Z1484 85),Z2420,Z3320⟩,⟨⟨Z946,(R Z4130 u60 60),Z946,Z946⟩,Z1588,(R Z2697 u100 100),Z3570⟩⟩,⟨⟨⟨Z158,Z3826,Z158,Z158⟩,(R u85 Z1170 85),(R u101 Z1901 101),Z2910⟩,⟨⟨(R u106 Z495 106),Z3953,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1339 u122 122),(R u108 (R u106 Z2145 106) 108),(R Z3209 u122 122)⟩,⟨⟨Z721,Z4043,Z721,Z721⟩,Z1516,Z2541,Z3384⟩,⟨⟨(R (R Z1011 u28 28) u52 52),Z4148,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,Z1642,Z2769,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R u36 Z1728 36),Z2812⟩,⟨⟨Z288,Z3882,Z288,Z288⟩,Z1214,(R u37 Z1961 37),(R u121 Z3026 121)⟩,⟨⟨(R u11 Z524 11),(R Z3976 u79 79),(R u11 Z524 11),(R u11 Z524 11)⟩,Z1426,(R u108 Z2268 108),Z3261⟩,⟨⟨Z883,Z4070,Z883,Z883⟩,Z1543,(R (R Z2615 u52 52) u59 59),Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1106 85),Z1808,Z2849⟩,⟨⟨Z400,Z3920,Z400,Z400⟩,Z1235,Z2011,Z3105⟩,⟨⟨Z622,Z4004,Z622,Z622⟩,Z1445,(R Z2354 u42 42),Z3305⟩,⟨⟨Z925,Z4095,Z925,Z925⟩,Z1563,Z2674,Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3787,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1143 21),(R u37 Z1878 37),Z2887⟩,⟨⟨Z462,Z3938,Z462,Z462⟩,(R (R Z1312 u28 28) u58 58),(R Z2062 u100 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z694 u16 16),Z4028,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1500,Z2435,Z3325⟩,⟨⟨Z967,Z4134,Z967,Z967⟩,(R Z1603 u79 79),(R u37 (R u21 Z2719 21) 37),Z3578⟩⟩,⟨⟨⟨Z162,Z3830,Z162,Z162⟩,Z1187,(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨(R u106 Z500 106),(R Z3958 u60 60),(R u106 Z500 106),(R u106 Z500 106)⟩,(R u11 Z1358 11),(R u108 (R u106 Z2156 106) 108),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R u11 Z741 11),Z4049,(R u11 Z741 11),(R u11 Z741 11)⟩,Z1520,(R (R Z2563 u52 52) u58 58),Z3417⟩,⟨⟨(R (R Z1015 u28 28) u52 52),Z4153,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,Z1654,Z2777,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3718,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),Z1757,Z2823⟩,⟨⟨Z308,Z3886,Z308,Z308⟩,Z1218,(R u37 Z1974 37),(R u121 Z3036 121)⟩,⟨⟨(R u11 Z530 11),(R Z3980 u79 79),(R u11 Z530 11),(R u11 Z530 11)⟩,Z1430,(R Z2299 u47 47),Z3292⟩,⟨⟨Z897,Z4074,Z897,Z897⟩,Z1547,Z2626,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),(R Z1814 u100 100),Z2856⟩,⟨⟨Z404,Z3924,Z404,Z404⟩,(R u57 Z1248 57),(R u36 Z2022 36),(R u57 Z3117 57)⟩,⟨⟨(R Z643 u5 5),(R Z4012 u60 60),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1455 21),(R u106 Z2366 106),Z3309⟩,⟨⟨Z932,Z4099,Z932,Z932⟩,Z1572,Z2680,Z3545⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3810,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1156 85),(R u101 Z1889 101),Z2894⟩,⟨⟨Z473,Z3943,Z473,Z473⟩,Z1317,(R u57 Z2080 57),Z3186⟩,⟨⟨Z705,Z4032,Z705,Z705⟩,Z1506,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3331⟩,⟨⟨Z979,Z4139,Z979,Z979⟩,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3602⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,Z1193,(R u37 Z1913 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u106 Z504 106),(R Z3962 u79 79),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1378,(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z817,Z4055,Z817,Z817⟩,Z1527,Z2573,Z3428⟩,⟨⟨Z1024,(R Z4157 u60 60),Z1024,Z1024⟩,Z1658,Z2793,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1039,Z4163,Z1039,Z1039⟩,(R u101 (R u65 Z1692 65) 101),Z2798⟩,⟨⟨(R Z191 u100 100),Z3874,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1200,(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨⟨(R u11 Z516 11),(R Z3967 u79 79),(R u11 Z516 11),(R u11 Z516 11)⟩,(R Z1392 u75 75),(R u108 (R u106 Z2252 106) 108),Z3247⟩,⟨⟨(R Z828 u79 79),Z4060,(R Z828 u79 79),(R Z828 u79 79)⟩,Z1536,(R Z2588 u122 122),Z3437⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1078 21),(R u36 Z1771 36),Z2832⟩,⟨⟨Z336,Z3908,Z336,Z336⟩,Z1223,(R u101 Z1988 101),(R u121 Z3041 121)⟩,⟨⟨Z565,Z3988,Z565,Z565⟩,Z1435,Z2329,Z3297⟩,⟨⟨Z904,Z4083,Z904,Z904⟩,Z1556,Z2639,Z3510⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3776,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1130 21),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2875⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z3931,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,(R u121 Z1277 121),(R u36 Z2030 36),(R u121 Z3143 121)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4019,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u85 Z1478 85),(R u106 Z2374 106),Z3317⟩,⟨⟨Z943,Z4127,Z943,Z943⟩,Z1583,Z2691,Z3566⟩⟩,⟨⟨⟨Z155,Z3821,Z155,Z155⟩,(R u85 Z1167 85),(R u101 Z1895 101),Z2907⟩,⟨⟨Z488,Z3948,Z488,Z488⟩,(R Z1336 u122 122),(R u121 Z2106 121),(R Z3205 u122 122)⟩,⟨⟨Z714,Z4040,Z714,Z714⟩,Z1513,(R u57 Z2490 57),Z3341⟩,⟨⟨Z989,(R Z4145 u60 60),Z989,Z989⟩,Z1634,Z2766,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4167,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1712,Z2804⟩,⟨⟨Z284,Z3879,Z284,Z284⟩,Z1205,Z1957,(R u121 Z2943 121)⟩,⟨⟨(R u11 Z520 11),(R Z3973 u79 79),(R u11 Z520 11),(R u11 Z520 11)⟩,Z1423,(R u108 (R u106 Z2261 106) 108),Z3258⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4064,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1540,(R Z2593 u122 122),Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1103 85),Z1782,Z2840⟩,⟨⟨(R Z375 u16 16),(R Z3915 u60 60),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1227,(R u101 Z1998 101),(R u108 Z3097 108)⟩,⟨⟨(R Z612 u75 75),Z3998,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1439,Z2344,Z3302⟩,⟨⟨Z922,Z4088,Z922,Z922⟩,Z1560,Z2644,Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3783,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1140 21),(R u37 Z1873 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z455 u75 75),Z3935,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1305,Z2053,Z3158⟩,⟨⟨Z690,Z4025,Z690,Z690⟩,(R u85 Z1488 85),Z2425,Z3321⟩,⟨⟨Z954,Z4131,Z954,Z954⟩,Z1592,(R Z2699 u100 100),Z3572⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3827,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1171 85),(R u101 (R Z1904 u69 69) 101),Z2911⟩,⟨⟨Z496,Z3954,Z496,Z496⟩,(R Z1340 u122 122),(R u108 (R u106 Z2147 106) 108),(R Z3210 u122 122)⟩,⟨⟨Z722,Z4044,Z722,Z722⟩,Z1517,Z2551,Z3388⟩,⟨⟨(R Z1012 u52 52),Z4150,(R Z1012 u52 52),(R Z1012 u52 52)⟩,Z1645,Z2770,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),(R Z1737 u42 42),Z2813⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,Z1215,(R u37 Z1962 37),(R u121 Z3027 121)⟩,⟨⟨(R u11 Z525 11),(R Z3977 u79 79),(R u11 Z525 11),(R u11 Z525 11)⟩,Z1427,(R u108 (R Z2274 u100 100) 108),Z3262⟩,⟨⟨Z894,Z4071,Z894,Z894⟩,Z1544,(R (R Z2616 u52 52) u59 59),Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),Z1810,Z2850⟩,⟨⟨Z401,Z3921,Z401,Z401⟩,(R u57 Z1239 57),(R u36 Z2016 36),(R u57 Z3106 57)⟩,⟨⟨Z625,Z4008,Z625,Z625⟩,Z1446,(R u106 Z2361 106),Z3306⟩,⟨⟨Z927,Z4096,Z927,Z927⟩,Z1566,Z2675,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3789,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),(R u37 Z1879 37),Z2889⟩,⟨⟨Z465,Z3939,Z465,Z465⟩,(R Z1313 u58 58),(R Z2063 u100 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z697 u16 16),Z4029,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1501,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3326⟩,⟨⟨Z969,Z4135,Z969,Z969⟩,Z1606,(R u37 (R u21 Z2720 21) 37),Z3579⟩⟩,⟨⟨⟨Z172,Z3831,Z172,Z172⟩,Z1188,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨(R u106 Z501 106),Z3959,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1363 u28 28) u59 59),(R u108 (R u106 Z2158 106) 108),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4050,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1521,(R (R Z2565 u52 52) u58 58),Z3418⟩,⟨⟨Z1017,Z4154,Z1017,Z1017⟩,Z1655,Z2790,Z3635⟩⟩⟩,⟨⟨⟨⟨Z35,Z3719,Z35,Z35⟩,(R u85 Z1069 85),(R u106 Z1758 106),Z2824⟩,⟨⟨Z319,Z3895,Z319,Z319⟩,Z1219,(R Z1983 u47 47),(R u121 Z3037 121)⟩,⟨⟨(R u11 Z531 11),Z3981,(R u11 Z531 11),(R u11 Z531 11)⟩,Z1431,(R u101 Z2304 101),Z3293⟩,⟨⟨Z898,Z4075,Z898,Z898⟩,Z1550,Z2627,Z3505⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,(R u85 Z1111 85),(R u36 Z1819 36),Z2858⟩,⟨⟨Z405,Z3925,Z405,Z405⟩,(R u121 Z1265 121),(R u36 Z2023 36),(R u57 Z3118 57)⟩,⟨⟨(R Z644 u5 5),Z4014,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1456 21),(R u106 Z2367 106),Z3311⟩,⟨⟨Z933,Z4101,Z933,Z933⟩,Z1573,Z2682,Z3546⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,(R u85 Z1157 85),(R u101 Z1890 101),Z2896⟩,⟨⟨Z476,Z3944,Z476,Z476⟩,Z1319,(R u121 (R u106 Z2093 106) 121),Z3192⟩,⟨⟨Z709,Z4033,Z709,Z709⟩,Z1507,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3333⟩,⟨⟨Z980,Z4140,Z980,Z980⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3608⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,Z1194,(R u101 Z1932 101),(R u121 Z2935 121)⟩,⟨⟨(R u106 Z505 106),(R Z3963 u79 79),(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1388 u75 75),(R u108 Z2198 108),Z3240⟩,⟨⟨Z819,Z4056,Z819,Z819⟩,Z1529,Z2577,Z3432⟩,⟨⟨Z1029,Z4158,Z1029,Z1029⟩,(R u37 (R u1 Z1666 1) 37),Z2794,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3660,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1040,Z4164,Z1040,Z1040⟩,(R u101 (R u65 Z1698 65) 101),Z2799⟩,⟨⟨(R Z192 u100 100),Z3875,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1201,(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨⟨(R u11 Z517 11),(R Z3968 u79 79),(R u11 Z517 11),(R u11 Z517 11)⟩,(R Z1393 u75 75),(R u108 (R u106 Z2253 106) 108),Z3251⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4061,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1537,(R Z2589 u122 122),Z3439⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),(R u36 Z1773 36),Z2837⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3909,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1224,(R u101 Z1995 101),(R u108 Z3084 108)⟩,⟨⟨(R u11 Z567 11),Z3991,(R u11 Z567 11),(R u11 Z567 11)⟩,Z1436,Z2332,Z3299⟩,⟨⟨Z906,Z4084,Z906,Z906⟩,Z1557,Z2641,Z3512⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3778,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R u21 Z1131 21),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z437 65),Z3932,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1280 121),Z2031,(R u121 Z3144 121)⟩,⟨⟨Z671,Z4020,Z671,Z671⟩,(R u85 Z1481 85),Z2375,Z3318⟩,⟨⟨Z944,Z4128,Z944,Z944⟩,Z1584,(R Z2694 u100 100),Z3568⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3823,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1168 85),(R u101 Z1896 101),Z2908⟩,⟨⟨Z491,Z3951,Z491,Z491⟩,(R Z1337 u122 122),(R u121 Z2109 121),(R Z3206 u122 122)⟩,⟨⟨Z719,Z4041,Z719,Z719⟩,Z1514,(R u121 Z2516 121),Z3351⟩,⟨⟨Z1001,Z4146,Z1001,Z1001⟩,Z1635,Z2767,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),(R u36 Z1724 36),Z2806⟩,⟨⟨Z285,Z3880,Z285,Z285⟩,Z1206,Z1958,(R u121 Z2944 121)⟩,⟨⟨(R u11 Z521 11),(R Z3974 u79 79),(R u11 Z521 11),(R u11 Z521 11)⟩,Z1424,(R u108 (R u106 Z2262 106) 108),Z3259⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4065,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1541,Z2594,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),Z1783,Z2841⟩,⟨⟨(R Z378 u16 16),Z3918,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1228,(R u101 Z1999 101),(R u108 Z3098 108)⟩,⟨⟨Z618,Z4000,Z618,Z618⟩,Z1440,Z2345,Z3303⟩,⟨⟨Z923,Z4089,Z923,Z923⟩,Z1561,Z2645,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3784,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1141 21),(R u37 Z1874 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z459,Z3936,Z459,Z459⟩,(R (R Z1310 u28 28) u58 58),(R Z2058 u100 100),Z3178⟩,⟨⟨(R Z692 u16 16),Z4026,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u85 Z1490 85),(R Z2430 u79 79),Z3322⟩,⟨⟨Z957,Z4132,Z957,Z957⟩,Z1597,(R u37 (R u21 Z2710 21) 37),Z3575⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3828,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1180,Z1905,(R u57 Z2923 57)⟩,⟨⟨(R u106 Z498 106),Z3955,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1341,(R u106 Z2152 106),Z3211⟩,⟨⟨Z723,Z4046,Z723,Z723⟩,Z1518,Z2560,Z3399⟩,⟨⟨(R (R Z1013 u28 28) u52 52),(R Z4151 u60 60),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,Z1646,Z2771,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3683,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u106 Z1755 106),Z2814⟩,⟨⟨Z293,Z3884,Z293,Z293⟩,Z1216,(R u37 Z1970 37),(R u121 Z3028 121)⟩,⟨⟨(R u11 Z528 11),(R (R Z3978 u60 60) u79 79),(R u11 Z528 11),(R u11 Z528 11)⟩,Z1428,Z2276,Z3263⟩,⟨⟨Z895,Z4072,Z895,Z895⟩,Z1545,(R (R Z2618 u52 52) u59 59),Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),Z1811,Z2851⟩,⟨⟨Z402,Z3922,Z402,Z402⟩,(R u57 Z1242 57),(R u36 Z2017 36),(R u57 Z3111 57)⟩,⟨⟨(R Z639 u5 5),Z4010,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1447,(R u106 Z2362 106),Z3307⟩,⟨⟨Z929,(R Z4097 u60 60),Z929,Z929⟩,Z1569,Z2677,Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3791,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1145 21),(R u37 Z1882 37),Z2890⟩,⟨⟨Z470,(R Z3940 u79 79),Z470,Z470⟩,(R (R Z1314 u28 28) u58 58),Z2064,(R Z3183 u58 58)⟩,⟨⟨Z700,Z4030,Z700,Z700⟩,Z1503,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3327⟩,⟨⟨Z970,Z4137,Z970,Z970⟩,Z1608,(R u101 (R u85 Z2736 85) 101),Z3589⟩⟩,⟨⟨⟨Z173,Z3832,Z173,Z173⟩,Z1189,(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨Z502,Z3960,Z502,Z502⟩,Z1369,(R (R u106 Z2168 106) u122 122),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z814,Z4051,Z814,Z814⟩,Z1524,(R (R Z2567 u52 52) u58 58),Z3424⟩,⟨⟨Z1019,Z4155,Z1019,Z1019⟩,Z1656,Z2791,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3721,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1761 u100 100),Z2826⟩,⟨⟨(R Z323 u5 5),Z3900,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1220,(R u101 Z1985 101),(R u121 Z3038 121)⟩,⟨⟨(R u11 Z532 11),Z3982,(R u11 Z532 11),(R u11 Z532 11)⟩,Z1432,(R u101 Z2310 101),Z3294⟩,⟨⟨Z899,(R Z4076 u60 60),Z899,Z899⟩,Z1551,Z2629,Z3506⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,(R u85 Z1112 85),(R u36 Z1822 36),Z2859⟩,⟨⟨Z406,Z3926,Z406,Z406⟩,(R u121 Z1268 121),Z2025,(R u121 Z3132 121)⟩,⟨⟨Z650,Z4016,Z650,Z650⟩,(R u21 Z1461 21),Z2371,Z3314⟩,⟨⟨Z934,Z4124,Z934,Z934⟩,Z1574,Z2684,Z3551⟩⟩,⟨⟨⟨Z149,Z3816,Z149,Z149⟩,(R u85 Z1158 85),(R u101 Z1891 101),Z2897⟩,⟨⟨(R Z481 u42 42),Z3945,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1325,(R u121 (R u106 Z2096 106) 121),Z3199⟩,⟨⟨Z710,Z4034,Z710,Z710⟩,Z1510,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3335⟩,⟨⟨Z982,Z4141,Z982,Z982⟩,(R (R Z1630 u16 16) u64 64),Z2753,Z3610⟩⟩,⟨⟨⟨Z181,Z3866,Z181,Z181⟩,Z1195,(R u101 Z1933 101),(R u121 Z2936 121)⟩,⟨⟨Z506,(R Z3964 u79 79),Z506,Z506⟩,Z1389,(R u108 Z2201 108),Z3241⟩,⟨⟨Z820,Z4057,Z820,Z820⟩,Z1530,Z2580,Z3433⟩,⟨⟨Z1036,Z4160,Z1036,Z1036⟩,(R u37 (R u1 Z1672 1) 37),Z2795,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1041,(R Z4165 u60 60),Z1041,Z1041⟩,(R u101 (R u65 Z1703 65) 101),Z2802⟩,⟨⟨(R Z193 u100 100),Z3876,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1202,(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨(R u11 Z518 11),(R Z3971 u79 79),(R u11 Z518 11),(R u11 Z518 11)⟩,Z1421,(R u108 Z2255 108),Z3252⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4062 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1538,(R Z2591 u122 122),Z3447⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1082 21),(R u36 Z1774 36),Z2838⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3911,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1225,(R u101 Z1996 101),(R u108 Z3095 108)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z3992,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1437,Z2333,Z3300⟩,⟨⟨Z920,Z4085,Z920,Z920⟩,Z1558,Z2642,Z3514⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3780,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u21 Z1132 21),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z440 65),Z3933,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1282,Z2047,(R u121 Z3150 121)⟩,⟨⟨Z677,Z4021,Z677,Z677⟩,(R u85 Z1482 85),Z2379,Z3319⟩,⟨⟨Z945,Z4129,Z945,Z945⟩,Z1586,(R Z2696 u100 100),Z3569⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3825,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1169 85),(R u101 Z1898 101),Z2909⟩,⟨⟨(R u106 Z492 106),Z3952,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1338 u122 122),(R u108 (R u106 Z2144 106) 108),(R Z3207 u122 122)⟩,⟨⟨Z720,Z4042,Z720,Z720⟩,Z1515,Z2537,Z3352⟩,⟨⟨(R Z1010 u28 28),Z4147,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1640,Z2768,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),(R u36 Z1725 36),Z2811⟩,⟨⟨Z287,Z3881,Z287,Z287⟩,Z1213,(R u37 Z1959 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u11 Z522 11),(R Z3975 u79 79),(R u11 Z522 11),(R u11 Z522 11)⟩,Z1425,(R u108 (R u106 Z2265 106) 108),Z3260⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4069,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1542,Z2613,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1105 85),Z1791,Z2842⟩,⟨⟨Z388,(R Z3919 u79 79),Z388,Z388⟩,Z1230,(R u101 Z2000 101),(R Z3100 u122 122)⟩,⟨⟨Z621,Z4002,Z621,Z621⟩,Z1441,(R Z2351 u42 42),Z3304⟩,⟨⟨Z924,Z4090,Z924,Z924⟩,Z1562,Z2646,Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3786,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),(R u37 Z1875 37),Z2886⟩,⟨⟨Z460,(R Z3937 u60 60),Z460,Z460⟩,(R (R Z1311 u28 28) u58 58),(R Z2059 u100 100),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z693 u16 16),Z4027,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u85 Z1493 85),(R Z2432 u79 79),Z3323⟩,⟨⟨Z962,Z4133,Z962,Z962⟩,(R Z1600 u79 79),(R u37 (R u21 Z2716 21) 37),Z3577⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3829,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1182,(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨Z499,Z3957,Z499,Z499⟩,(R u11 Z1355 11),(R u108 (R u106 Z2154 106) 108),Z3226⟩,⟨⟨(R u11 Z736 11),(R Z4047 u60 60),(R u11 Z736 11),(R u11 Z736 11)⟩,Z1519,(R (R Z2562 u52 52) u58 58),Z3412⟩,⟨⟨(R (R Z1014 u28 28) u52 52),Z4152,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,Z1653,Z2776,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u106 Z1756 106),Z2815⟩,⟨⟨(R Z298 u69 69),Z3885,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1217,(R u37 Z1971 37),(R u121 Z3029 121)⟩,⟨⟨(R u11 Z529 11),(R Z3979 u79 79),(R u11 Z529 11),(R u11 Z529 11)⟩,Z1429,(R u37 Z2285 37),Z3291⟩,⟨⟨Z896,Z4073,Z896,Z896⟩,Z1546,Z2624,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R Z1813 u100 100),Z2855⟩,⟨⟨Z403,Z3923,Z403,Z403⟩,(R u57 Z1245 57),Z2019,(R u57 Z3112 57)⟩,⟨⟨(R Z640 u5 5),(R Z4011 u60 60),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u21 Z1449 21),Z2365,Z3308⟩,⟨⟨Z930,(R Z4098 u60 60),Z930,Z930⟩,Z1571,Z2678,Z3540⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1154,(R u37 (R Z1888 u5 5) 37),Z2892⟩,⟨⟨Z471,Z3942,Z471,Z471⟩,Z1315,(R u57 Z2076 57),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z701,(R Z4031 u60 60),Z701,Z701⟩,Z1504,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3328⟩,⟨⟨Z971,(R Z4138 u60 60),Z971,Z971⟩,(R (R Z1627 u16 16) u28 28),(R u101 (R u85 Z2742 85) 101),Z3598⟩⟩,⟨⟨⟨Z175,Z3835,Z175,Z175⟩,Z1191,(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨(R u106 Z503 106),(R Z3961 u79 79),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1372,Z2170,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z815,Z4052,Z815,Z815⟩,Z1525,Z2570,Z3427⟩,⟨⟨Z1020,(R Z4156 u60 60),Z1020,Z1020⟩,Z1657,Z2792,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,Z1765,Z2829⟩,⟨⟨Z332,Z3901,Z332,Z332⟩,Z1221,(R u101 Z1986 101),(R u121 Z3039 121)⟩,⟨⟨(R u11 Z533 11),Z3984,(R u11 Z533 11),(R u11 Z533 11)⟩,Z1433,(R u101 Z2317 101),Z3295⟩,⟨⟨Z901,Z4077,Z901,Z901⟩,Z1553,Z2630,Z3508⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3764,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z1128,(R u36 Z1825 36),Z2862⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3927,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u121 Z1271 121),(R u36 Z2028 36),(R u121 Z3137 121)⟩,⟨⟨Z651,Z4017,Z651,Z651⟩,Z1470,(R u106 Z2372 106),Z3315⟩,⟨⟨Z936,Z4125,Z936,Z936⟩,Z1579,Z2686,Z3563⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3817,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1159 85),(R u101 Z1892 101),Z2902⟩,⟨⟨(R Z484 u42 42),Z3946,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1328,(R u121 (R u106 Z2100 106) 121),Z3200⟩,⟨⟨Z712,Z4035,Z712,Z712⟩,Z1511,(R u108 Z2479 108),Z3337⟩,⟨⟨Z983,Z4142,Z983,Z983⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2764,Z3611⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,Z1197,(R u101 Z1934 101),(R u121 Z2937 121)⟩,⟨⟨(R u11 Z513 11),(R Z3965 u79 79),(R u11 Z513 11),(R u11 Z513 11)⟩,(R Z1390 u75 75),(R Z2222 u75 75),Z3245⟩,⟨⟨(R Z825 u79 79),Z4058,(R Z825 u79 79),(R Z825 u79 79)⟩,Z1532,Z2583,Z3434⟩,⟨⟨Z1037,Z4161,Z1037,Z1037⟩,(R u37 (R u1 Z1677 1) 37),Z2796,Z3654⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
