import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2693760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771570872336) (lf 57349) (lf 57349)) (lf 1335331) (lf 811075) (lf 1925227)) (node (node (lf 40134926082057) (lf 15033720928) (lf 40134926082057) (lf 40134926082057)) (lf 1532077) (lf 1794255) (lf 1711436586065559612)) (node (node (lf 29139004465157) (lf 123158724870216) (lf 29139004465157) (lf 29139004465157)) (lf 106114751733905) (lf 1008921229322190992) (lf 3375401)) (node (lf 33537050976269) (lf 35738221912093) (lf 53332690001999) (lf 3359063))) (node (node (node (lf 1089541) (lf 138548129792016) (lf 1089541) (lf 1089541)) (lf 88255274378863047984037892) (lf 13758931077) (lf 110016382146554406048989228)) (node (node (lf 92919001391241) (lf 109962437656616) (lf 92919001391241) (lf 92919001391241)) (lf 11879686309) (lf 14832738501) (lf 141304224751841)) (node (node (lf 10537312389) (lf 15772418144) (lf 10537312389) (lf 10537312389)) (lf 11363464594523139899412) (lf 1540282755446358038) (lf 3309873)) (node (lf 103914386137229) (lf 106115557138589) (lf 53332690051105) (lf 3514795))) (node (node (node (lf 13221666949) (lf 16644243480) (lf 13221666949) (lf 13221666949)) (lf 2751782919) (lf 118211393151111) (lf 16040935598)) (node (node (lf 13892722831) (lf 12080472116) (lf 13892722831) (lf 13892722831)) (lf 7449468967) (lf 100949364644900102929432590) (lf 3350935)) (node (node (lf 118207768879239) (lf 16912449648) (lf 118207768879239) (lf 118207768879239)) (lf 106115288703129) (lf 68725987057755) (lf 3277117)) (node (lf 999903581619536014) (lf 4362592303) (lf 1013431976714698912) (lf 3375473))) (node (node (node (lf 11208417415) (lf 16644276252) (lf 11208417415) (lf 11208417415)) (lf 92919941079177) (lf 128106595131529) (lf 2040023)) (node (node (lf 7674638256168252833928) (lf 13422362691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 53331750395921) (lf 3375385)) (node (lf 828750302635278484) (lf 4228341787) (lf 14832853149) (lf 3342663)) (node (lf 15100813469) (lf 106115557171361) (lf 130307497435301) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 98965710602256) (lf 286739) (lf 286739)) (lf 811043) (lf 55530505183301) (lf 1007723)) (node (node (lf 84122371432583) (lf 1335403) (lf 84122371432583) (lf 84122371432583)) (lf 1925295) (lf 1053962173398220994) (lf 140754468831452)) (node (node (lf 99516071190675) (lf 13422690376) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 5839151123) (lf 3506473)) (node (lf 85837127537679366701088780) (lf 68723570810925) (lf 6376054863) (lf 3490135))) (node (node (node (lf 4630585349) (lf 92369177608216) (lf 4630585349) (lf 4630585349)) (lf 99517145063557) (lf 47834058006599) (lf 139104127590573)) (node (node (lf 7379454313395251101828) (lf 11275165736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611185293) (lf 14832738445) (lf 141304157634784)) (node (node (lf 1237015) (lf 15301697636) (lf 1237015) (lf 1237015)) (lf 103366442524820) (lf 14967038151) (lf 3424565)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 1585320401457348640) (lf 3424613))) (node (node (node (lf 2617319431) (lf 92369446043676) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 44535120453701) (lf 1657386792662171728)) (node (node (lf 82209907429036952849072136) (lf 138550545711156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702695) (lf 14027448463) (lf 3547567)) (node (lf 13745439023113) (lf 136901614280857) (lf 53332555702301) (lf 3440961)) (node (lf 35736342732825) (lf 12953575599) (lf 1153045214430625952) (lf 3482023))) (node (node (node (lf 1122313) (lf 12080021539) (lf 1122313) (lf 1122313)) (lf 128104447385737) (lf 8560226109437932765320) (lf 141303956185273)) (node (node (lf 82814444134824463330082835) (lf 15033172035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446953) (lf 62127843385361) (lf 3490073)) (node (lf 1269787) (lf 12819325083) (lf 15101304989) (lf 3457353)) (node (lf 12953329809) (lf 141300197728417) (lf 129757741613220) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 109960827043856) (lf 1335429) (lf 1335429)) (lf 29140078370853) (lf 11953940561512599404548) (lf 68727060930661)) (node (node (lf 110511187370119) (lf 2031651) (lf 110511187370119) (lf 110511187370119)) (lf 3288703013) (lf 7315529805) (lf 1153060608667254972)) (node (node (lf 12147925139) (lf 125358687682646) (lf 12147925139) (lf 12147925139)) (lf 1482805) (lf 1802388) (lf 3244331)) (node (lf 121506840682651) (lf 95509714830349899919622172) (lf 123710025162959) (lf 3293533))) (node (node (node (lf 4630814725) (lf 13087473688) (lf 4630814725) (lf 4630814725)) (lf 6641602578041397330052) (lf 47833655336967) (lf 925807)) (node (node (lf 112710479126669) (lf 138549740404776) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 5436465223) (lf 3162371)) (node (node (lf 47830433718279) (lf 138553766936676) (lf 47830433718279) (lf 47830433718279)) (lf 4228276263) (lf 6241869907) (lf 3359031)) (node (lf 12819062935) (lf 7084401006900703232156) (lf 141302345490653) (lf 3408231))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (lf 22542605918217) (lf 12101424440460528091144) (lf 1657386792527724592)) (node (node (lf 114908697043081) (lf 117660629778496) (lf 114908697043081) (lf 114908697043081)) (lf 12819226791) (lf 8781650092566125265038) (lf 3326221)) (node (lf 1261025489527685140) (lf 136901614182553) (lf 12839366271999406604316) (lf 3547567)) (node (lf 53330676293661) (lf 1441187619047702576) (lf 1603340847750594628) (lf 3391859))) (node (node (node (lf 40134925950983) (lf 1597475) (lf 40134925950983) (lf 40134925950983)) (lf 8560081976655523119240) (lf 647245) (lf 8389615675)) (node (node (lf 84672462880915) (lf 1925187) (lf 84672462880915) (lf 84672462880915)) (lf 91882494582086001678942224) (lf 114912858284177) (lf 3326235)) (node (lf 12550643867) (lf 35738222026781) (lf 16980353229) (lf 3195211)) (node (lf 106113677893785) (lf 9445602264933595545760) (lf 196819158614054) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 9664552976) (lf 1597575) (lf 1597575)) (lf 55528088969221) (lf 15369576645) (lf 68727060930605)) (node (node (lf 110510650499205) (lf 98967321215016) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 7315628109) (lf 210014909087806)) (node (node (lf 99516071190661) (lf 16644751446) (lf 99516071190661) (lf 99516071190661)) (lf 33538661720085) (lf 1761367) (lf 3457327)) (node (lf 121506572230797) (lf 103916399665309) (lf 14967038159) (lf 3408225))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (lf 3154452519) (lf 98530627489893313900199942) (lf 7584210991)) (node (node (lf 9731956871) (lf 109963242962996) (lf 9731956871) (lf 9731956871)) (lf 4228259887) (lf 7449731143) (lf 3252619)) (node (node (lf 10268893331) (lf 2031851) (lf 10268893331) (lf 10268893331)) (lf 170427658059798) (lf 14832853147) (lf 3506487)) (node (lf 855771900466610318) (lf 4362592315) (lf 141302345474257) (lf 3539303))) (node (node (node (lf 11208302727) (lf 125354795368476) (lf 11208302727) (lf 11208302727)) (lf 1333088032240467976) (lf 128106595147973) (lf 811091)) (node (node (lf 7674566190327676371080) (lf 15772155968) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 62128917192783) (lf 3391763)) (node (lf 88520954929289) (lf 1116998273120665752) (lf 15101305051) (lf 3293509)) (node (lf 53330676293649) (lf 1441187618913386528) (lf 1603340847750348836) (lf 3539315))) (node (node (node (lf 40134925950981) (lf 13423108168) (lf 40134925950981) (lf 40134925950981)) (lf 385069) (lf 1679555) (lf 2072701)) (node (node (lf 29139004465171) (lf 2031811) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783057) (lf 123709085556881) (lf 3522845)) (node (lf 981886983818403986) (lf 68723570860061) (lf 9298167940976811278492) (lf 3342667)) (node (lf 123708011454621) (lf 1597507) (lf 136904835899561) (lf 3473791))))) (node (node (node (node (node (lf 155653) (lf 9663963152) (lf 155653) (lf 155653)) (lf 303139) (lf 1614019) (lf 893035)) (node (node (lf 79790579942186610048679940) (lf 15301640227) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1925293) (lf 1925327) (lf 1711436585126035516)) (node (node (lf 10182728842672787832836) (lf 125357748158536) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 864788446912544936) (lf 1008921229322158224) (lf 3408169)) (node (lf 51129237020685) (lf 68723839311917) (lf 6510338135) (lf 3408215))) (node (node (node (lf 872488965) (lf 85772107743256) (lf 872488965) (lf 872488965)) (lf 88255274414894044026257412) (lf 15369543813) (lf 110016824881924623630434348)) (node (node (lf 110511187435657) (lf 117659019165736) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 15906480325) (lf 141304224751809)) (node (node (lf 12147990677) (lf 15033303136) (lf 12147990677) (lf 12147990677)) (lf 1387141674136010772) (lf 1540278906820018198) (lf 3326257)) (node (lf 121506572181645) (lf 139101174472885) (lf 53332689952801) (lf 3539297))) (node (node (node (lf 13221798021) (lf 138548666662936) (lf 13221798021) (lf 13221798021)) (lf 3154436103) (lf 927851487757353094) (lf 62129856946225)) (node (node (lf 13892706439) (lf 15772057652) (lf 13892706439) (lf 13892706439)) (lf 4228243471) (lf 14027448519) (lf 3416479)) (node (node (lf 14429642899) (lf 16913465468) (lf 14429642899) (lf 14429642899)) (lf 136902151184565) (lf 53332555816989) (lf 3350935)) (node (lf 999903581216882830) (lf 516155) (lf 1153045214564941984) (lf 3408241))) (node (node (node (lf 13355901063) (lf 138548935098396) (lf 13355901063) (lf 13355901063)) (lf 97318121808009) (lf 128107132035209) (lf 17249018089)) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 62127843418129) (lf 3408153)) (node (lf 828746454143238280) (lf 94905178124558541550665754) (lf 139103053766813) (lf 3375433)) (node (lf 10805780625) (lf 141300197728441) (lf 129757943210180) (lf 3375485)))) (node (node (node (node (lf 9518817198302440767492) (lf 105562780467216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351843) (lf 42336097181701) (lf 1941739)) (node (node (lf 92918464454791) (lf 1925283) (lf 92918464454791) (lf 92918464454791)) (lf 1532067) (lf 1679437) (lf 140754468831420)) (node (node (lf 10268876947) (lf 16644636744) (lf 10268876947) (lf 10268876947)) (lf 3557187603) (lf 6107586579) (lf 3522857)) (node (lf 85837127663781805736280084) (lf 68723570810909) (lf 12913153249393756520526) (lf 3539287))) (node (node (node (lf 1409392645) (lf 98966247473176) (lf 1409392645) (lf 1409392645)) (lf 125906229469349) (lf 5302198343) (lf 1067481769849749676)) (node (node (lf 9887797121270329483268) (lf 15771959336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218149) (lf 15906480269) (lf 141304157634752)) (node (node (lf 1677910035) (lf 15772450916) (lf 1677910035) (lf 1677910035)) (lf 101167217803412) (lf 122060220711062) (lf 3473717)) (node (lf 8117414157133615939732) (lf 139100905971885) (lf 12986944728738600452128) (lf 3457381))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (lf 95668720124038) (lf 40136939708425) (lf 1657386792662171696)) (node (node (lf 82209907429036952849055752) (lf 12885450816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819243183) (lf 14966972615) (lf 3383707)) (node (lf 18143619751945) (lf 106115288604825) (lf 68725987057693) (lf 3473729)) (node (lf 53328528777241) (lf 105565935583406) (lf 827491) (lf 3506545))) (node (node (node (lf 22541129293831) (lf 12080930868) (lf 22541129293831) (lf 22541129293831)) (lf 128104984289417) (lf 1044945627757707400) (lf 140754200363192)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 62128917192721) (lf 3522841)) (node (lf 1270064574820999186) (lf 104466222637210) (lf 139103322218701) (lf 3490121)) (node (lf 15100813457) (lf 141300197695649) (lf 7449665575) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 117657408552976) (lf 1597573) (lf 1597573)) (lf 55528357437477) (lf 13758963909) (lf 62129722662989)) (node (node (lf 110512261111943) (lf 2031779) (lf 110512261111943) (lf 110512261111943)) (lf 4094042157) (lf 5436448781) (lf 8255299679)) (node (node (lf 86321931657349) (lf 14362173526) (lf 86321931657349) (lf 86321931657349)) (lf 33538661834789) (lf 1605780) (lf 3260715)) (node (lf 86322065875085) (lf 106115557187765) (lf 15101321431) (lf 3211615))) (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (lf 8412490009117514285188) (lf 4899528711) (lf 7584211023)) (node (node (lf 918828891648401540) (lf 105565196386356) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 6376005711) (lf 3187075)) (node (node (lf 5838675991) (lf 917611) (lf 5838675991) (lf 5838675991)) (lf 4228177943) (lf 8255152219) (lf 3408183)) (node (lf 14966546583) (lf 9298023808194401632412) (lf 123710025212065) (lf 3424615))) (node (node (node (lf 4765048839) (lf 109961632350236) (lf 4765048839) (lf 4765048839)) (lf 26940786663433) (lf 1477220814650114056) (lf 1007715)) (node (node (lf 114910844559501) (lf 123158187999296) (lf 114910844559501) (lf 114910844559501)) (lf 12819226767) (lf 1712209) (lf 3293455)) (node (lf 1261021641035644936) (lf 864792845361676440) (lf 12839492374438441861148) (lf 3178821)) (node (lf 35736342700049) (lf 1441187619047702560) (lf 1603340847750594596) (lf 3424627))) (node (node (node (lf 22541129293829) (lf 1335363) (lf 22541129293829) (lf 22541129293829)) (lf 8560118005452542083208) (lf 745549) (lf 1007707)) (node (node (lf 1220629) (lf 917571) (lf 1220629) (lf 1220629)) (lf 91882494649641645491191824) (lf 123709085573265) (lf 3391773)) (node (lf 14698127515) (lf 68723839311931) (lf 14832738461) (lf 3244363)) (node (lf 123705863938201) (lf 9445602264933595480224) (lf 196819963920422) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 15771762704) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 13490495621) (lf 68726792429645)) (node (node (lf 92919001325701) (lf 105564391079976) (lf 92919001325701) (lf 92919001325701)) (lf 3020201997) (lf 14027432133) (lf 210014908956734)) (node (node (lf 10268876933) (lf 138552827412566) (lf 10268876933) (lf 10268876933)) (lf 1387141674136125476) (lf 52232641470535) (lf 3506479)) (node (lf 88521223348365) (lf 139100906021045) (lf 1008928926708973774) (lf 3440993))) (node (node (node (lf 11074117765) (lf 10201423896) (lf 11074117765) (lf 11074117765)) (lf 3154452519) (lf 118211393167559) (lf 909391)) (node (node (lf 96216999387271) (lf 117659824472116) (lf 96216999387271) (lf 96216999387271)) (lf 7449485359) (lf 5302181903) (lf 3260675)) (node (node (lf 118207768879251) (lf 16912449643) (lf 118207768879251) (lf 118207768879251)) (lf 170428463366166) (lf 14967070875) (lf 3522871)) (node (lf 999887088542466190) (lf 4362592315) (lf 141302345474209) (lf 3178861))) (node (node (node (lf 13355786375) (lf 10469859356) (lf 13355786375) (lf 13355786375)) (lf 1333091880732508168) (lf 110514274869385) (lf 811059)) (node (node (lf 7674638247921714299016) (lf 12885819456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 53331750395977) (lf 3178773)) (node (lf 101715094462601) (lf 1531963) (lf 139103322218715) (lf 3342661)) (node (lf 10805813401) (lf 106115691421881) (lf 130307766132933) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 14362001443) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 1794253) (lf 68726792364093)) (node (node (lf 15944596496389) (lf 16912449603) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766697) (lf 123709085524113) (lf 3178789)) (node (lf 1286173) (lf 35738221977645) (lf 1826911) (lf 3359055)) (node (lf 106113677861009) (lf 565315) (lf 128108474212521) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 10939924496) (lf 286725) (lf 286725)) (lf 319523) (lf 1630403) (lf 909419)) (node (node (lf 79791760533807327459983364) (lf 15302156388) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433763) (lf 1794243) (lf 141304224653501)) (node (node (lf 10182836931262867980292) (lf 13422649416) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 864788446912544912) (lf 1008921229187940496) (lf 3424553)) (node (lf 51131384569877) (lf 68723839311901) (lf 6510338127) (lf 3424599))) (node (node (node (lf 1409359877) (lf 10200834072) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 8412634141899923931268) (lf 110016824868412175078228012)) (node (node (lf 110512261177481) (lf 123156577386536) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 13758931085) (lf 141304224555201)) (node (node (lf 12147925125) (lf 16644833376) (lf 12147925125) (lf 12147925125)) (lf 103916265447573) (lf 1540282755446259734) (lf 3375413)) (node (lf 121508719730829) (lf 106115557073053) (lf 53332555735073) (lf 3375461))) (node (node (node (lf 1105927) (lf 10469269532) (lf 1105927) (lf 1105927)) (lf 385063) (lf 963883583311200390) (lf 62129856716849)) (node (node (lf 927837190414786694) (lf 12080513076) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 14966989007) (lf 3449251)) (node (lf 14429642887) (lf 101716973658265) (lf 68725718605853) (lf 3375425)) (node (lf 1318945) (lf 516143) (lf 9445746397716005126304) (lf 3441009))) (node (node (node (lf 13356032135) (lf 11274616867) (lf 13356032135) (lf 13356032135)) (lf 128104984289445) (lf 1044949476249747652) (lf 17249018041)) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 62128917192777) (lf 3424537)) (node (lf 828750302635278472) (lf 12819341499) (lf 15101305037) (lf 3408201)) (node (lf 12953329817) (lf 106115557105825) (lf 129757943210148) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 9664225296) (lf 1106053) (lf 1106053)) (lf 1368227) (lf 55530236715013) (lf 1958123)) (node (node (lf 110510650499207) (lf 917539) (lf 110510650499207) (lf 110510650499207)) (lf 1925307) (lf 5436448837) (lf 140754468700348)) (node (node (lf 99516339626131) (lf 138551887888456) (lf 99516339626131) (lf 99516339626131)) (lf 483379) (lf 14832672917) (lf 3162411)) (node (lf 85837127663781805736230924) (lf 68723570745373) (lf 123710025195735) (lf 3178845))) (node (node (node (lf 2483200005) (lf 105563317338136) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 43435608825863) (lf 1135037413930401964)) (node (node (lf 86321394720901) (lf 11275206696) (lf 86321394720901) (lf 86321394720901)) (lf 12684992653) (lf 8707854109071898083468) (lf 141304157438144)) (node (node (lf 47830433718291) (lf 15301738596) (lf 47830433718291) (lf 47830433718291)) (lf 103366241058964) (lf 1794139) (lf 3506485)) (node (lf 8117414157133615939724) (lf 139100905971869) (lf 1585320401457250336) (lf 3539301))) (node (node (node (lf 1543626759) (lf 105563585773596) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 44535120437257) (lf 13577312605488510795824)) (node (node (lf 114908697059465) (lf 13087801408) (lf 114908697059465) (lf 114908697059465)) (lf 11879702671) (lf 13893165199) (lf 3178761)) (node (lf 10330320810210796666888) (lf 136902151184553) (lf 68725718491165) (lf 3506497)) (node (lf 35736342732817) (lf 1581121) (lf 1876069) (lf 3539313))) (node (node (node (lf 22541666164743) (lf 12885426211) (lf 22541666164743) (lf 22541666164743)) (lf 6789194545579406164104) (lf 1044949476249747592) (lf 1024123)) (node (node (lf 10403094675) (lf 15301640259) (lf 10403094675) (lf 10403094675)) (lf 62126769446929) (lf 101553310987325458780586000) (lf 3195163)) (node (lf 1270064576834265106) (lf 1548349) (lf 123709890863261) (lf 3539273)) (node (lf 15101075617) (lf 7121298999747529801888) (lf 196819964149830) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (lf 29139809902597) (lf 125907840344261) (lf 62129722662957)) (node (node (lf 84122371432581) (lf 16912449571) (lf 84122371432581) (lf 84122371432581)) (lf 3288702989) (lf 6241755205) (lf 7449862207)) (node (node (lf 99516339658901) (lf 15772336214) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834773) (lf 14765555860) (lf 3309867)) (node (lf 103914386186389) (lf 106115557187741) (lf 15101321423) (lf 3318163))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 8412526040113556504708) (lf 5839118407) (lf 7584210991)) (node (node (lf 918828892453707908) (lf 12080144436) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 7449747535) (lf 3195139)) (node (node (lf 5838659603) (lf 1925232) (lf 5838659603) (lf 5838659603)) (lf 170428463464486) (lf 6376087579) (lf 3424567)) (node (lf 14966841499) (lf 9298010295745849426076) (lf 141302345490641) (lf 3457383))) (node (node (node (lf 9597689991) (lf 117658213859356) (lf 9597689991) (lf 9597689991)) (lf 10920688686960707141640) (lf 1477224663142154248) (lf 1007699)) (node (node (lf 114909770817673) (lf 125357211287616) (lf 114909770817673) (lf 114909770817673)) (lf 16040583343) (lf 53331750412361) (lf 3457297)) (node (lf 1261025489527685128) (lf 1116998273120764072) (lf 12839492372788972978204) (lf 3227973)) (node (lf 53328528744465) (lf 11806208975238779502624) (lf 1603336999258325028) (lf 3473779))) (node (node (node (lf 22541666164741) (lf 1597603) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 12175328519692063703106) (lf 1007675)) (node (node (lf 15944596496403) (lf 1597552) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783081) (lf 123709085556937) (lf 3440925)) (node (lf 12550627475) (lf 33539064504349) (lf 16980353181) (lf 3260747)) (node (lf 106113677893777) (lf 9445602264933327044768) (lf 1612349146315407398) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 9664593936) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 125907571875973) (lf 68726792429613)) (node (node (lf 110511187370117) (lf 11274838056) (lf 110511187370117) (lf 110511187370117)) (lf 7315234853) (lf 14832771277) (lf 210014103650366)) (node (node (lf 12147957909) (lf 125359358771296) (lf 12147957909) (lf 12147957909)) (lf 1387141674136125460) (lf 52232641372183) (lf 3178801)) (node (lf 103914654638229) (lf 139100906021021) (lf 1843297) (lf 3473761))) (node (node (node (lf 13221601413) (lf 15771828248) (lf 13221601413) (lf 13221601413)) (lf 2751782919) (lf 113812943986823) (lf 909359)) (node (node (lf 113809185431687) (lf 123157382692916) (lf 113809185431687) (lf 113809185431687)) (lf 4228243495) (lf 7449862223) (lf 3293443)) (node (node (lf 10268893319) (lf 16913358972) (lf 10268893319) (lf 10268893319)) (lf 1396149972701069334) (lf 122060556427418) (lf 3391803)) (node (lf 999903581619568790) (lf 4362592303) (lf 141302345375905) (lf 3309933))) (node (node (node (lf 11208351879) (lf 15771861020) (lf 11208351879) (lf 11208351879)) (lf 1333091880732491784) (lf 128106595147913) (lf 679987)) (node (node (lf 7674638256168252850316) (lf 16644571200) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688745) (lf 62127843418185) (lf 3227925)) (node (lf 101715631349909) (lf 4228358203) (lf 123709890977949) (lf 3211591)) (node (lf 10805813393) (lf 106115691389105) (lf 130307766132901) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 14362632278) (lf 40133852274697) (lf 40133852274697)) (lf 1433773) (lf 1925325) (lf 1711436586065690716)) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (lf 97318390276241) (lf 1008921229322191048) (lf 3227941)) (node (lf 33537319477275) (lf 35738221977629) (lf 53332690034775) (lf 3457359)) (node (lf 123705863905425) (lf 581699) (lf 136904835670185) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 92368640737296) (lf 155655) (lf 155655)) (lf 417827) (lf 1613893) (lf 876643)) (node (node (lf 79791760605864921497911300) (lf 1925155) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532079) (lf 1925339) (lf 141304224522429)) (node (node (lf 86321931657363) (lf 15772221512) (lf 86321931657363) (lf 86321931657363)) (lf 434227) (lf 6107619411) (lf 3457321)) (node (lf 51131384569869) (lf 33538661785629) (lf 6376087639) (lf 3473751))) (node (node (node (lf 2483101701) (lf 10939990040) (lf 2483101701) (lf 2483101701)) (lf 125905692598437) (lf 1630279) (lf 139104127590605)) (node (node (lf 110512261243017) (lf 125355600674856) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 15906611405) (lf 141303956119745)) (node (node (lf 6641530511650192507012) (lf 138553498501216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366442524836) (lf 12617996332616565440534) (lf 3391797)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 1585320401457348688) (lf 3391845))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (lf 319495) (lf 1646665) (lf 62129722499121)) (node (node (lf 26939175854089) (lf 16644472884) (lf 26939175854089) (lf 26939175854089)) (lf 91277957943850287122137102) (lf 16040730831) (lf 3514795)) (node (lf 1253401) (lf 136901614280873) (lf 68725987057741) (lf 3408193)) (node (lf 18143888220177) (lf 12953575611) (lf 1153045214564843680) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 11275624488) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101716168319113) (lf 936859236700815496) (lf 16712016057)) (node (node (lf 1812127763) (lf 14362894422) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 53331750363153) (lf 3473689)) (node (lf 828750302635262088) (lf 12685107355) (lf 16980386013) (lf 3424585)) (node (lf 15100813465) (lf 141300197728433) (lf 127558718357668) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 13087408144) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 11953832472922519257092) (lf 1941613)) (node (node (lf 92919001325703) (lf 1335408) (lf 92919001325703) (lf 92919001325703)) (lf 1053944579064430754) (lf 6241787981) (lf 139104060407996)) (node (node (lf 10537312403) (lf 123159664394326) (lf 10537312403) (lf 10537312403)) (lf 417811) (lf 1802436) (lf 3195179)) (node (lf 88521223397525) (lf 95507501207548606221221916) (lf 15101321435) (lf 3277149))) (node (node (node (lf 4630683653) (lf 10201096216) (lf 4630683653) (lf 4630683653)) (lf 125906229436549) (lf 5839069255) (lf 1957999)) (node (node (lf 95118293082253) (lf 16644374568) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 1695823) (lf 141303889002688)) (node (node (lf 1677910023) (lf 16644866148) (lf 1677910023) (lf 1677910023)) (lf 846777897163456660) (lf 6376104027) (lf 3522869)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 1585320401323032608) (lf 3359079))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (lf 26940786663461) (lf 1477224663142154308) (lf 1657386792661942320)) (node (node (lf 97316510998665) (lf 109964048269376) (lf 97316510998665) (lf 97316510998665)) (lf 16040468655) (lf 16040845519) (lf 3326217)) (node (lf 10330320810210796666888) (lf 136902151184537) (lf 12839492374438441861196) (lf 3522881)) (node (lf 53328528777233) (lf 35738356260913) (lf 59930162274341) (lf 3359091))) (node (node (node (lf 40133852209159) (lf 12886237248) (lf 40133852209159) (lf 40133852209159)) (lf 8560118009301034123428) (lf 1044949476249731208) (lf 8389615707)) (node (node (lf 10403111059) (lf 15302418532) (lf 10403111059) (lf 10403111059)) (lf 91880723694654925561987088) (lf 123709085573321) (lf 3293467)) (node (lf 10537361555) (lf 35738222026805) (lf 139103322218653) (lf 3162443)) (node (lf 88521223381137) (lf 9445602264933595545776) (lf 196819964149798) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 125353990062096) (lf 1335431) (lf 1335431)) (lf 55528894308389) (lf 112713432342661) (lf 68727060930637)) (node (node (lf 92918464454789) (lf 16912769148) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 7315497029) (lf 210014909087838)) (node (node (lf 10537345173) (lf 14362214486) (lf 10537345173) (lf 10537345173)) (lf 29140480991253) (lf 14765555860) (lf 3326251)) (node (lf 121506572230805) (lf 139101174472891) (lf 14967070935) (lf 3375457))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 5839052807) (lf 7584211023)) (node (node (lf 1216014783430647814) (lf 13087703092) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3288719399) (lf 6375989319) (lf 3227907)) (node (node (lf 5838659591) (lf 2031723) (lf 5838659591) (lf 5838659591)) (lf 170428463464470) (lf 14967087323) (lf 3473719)) (node (lf 14966841495) (lf 1564735) (lf 141302345490593) (lf 3506535))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (lf 1333091880732508196) (lf 1477224663142137864) (lf 1007667)) (node (node (lf 6493974569610265067656) (lf 12885778496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8781505959783715618958) (lf 62127843434569) (lf 3522833)) (node (lf 1261025489527668744) (lf 1116994424494424216) (lf 12839492374438441746460) (lf 3260741)) (node (lf 53330676293657) (lf 1441187619047604256) (lf 13134568224772871192612) (lf 3506547))) (node (node (node (lf 40133852209157) (lf 13422362659) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034107016) (lf 1695949) (lf 8255135803)) (node (node (lf 29138736029715) (lf 2031683) (lf 29138736029715) (lf 29138736029715)) (lf 97318524493969) (lf 114912724066449) (lf 3490077)) (node (lf 14698111123) (lf 68723570860085) (lf 139103053652125) (lf 3293515)) (node (lf 123705863938193) (lf 9445602263833815416992) (lf 136904835899593) (lf 3441023)))) (node (node (node (node (lf 873787397950718084) (lf 16644177936) (lf 873787397950718084) (lf 873787397950718084)) (lf 88253503491431971867082756) (lf 15369609413) (lf 68726792233005)) (node (node (lf 110512261111941) (lf 13087604776) (lf 110512261111941) (lf 110512261111941)) (lf 7315365933) (lf 15906513101) (lf 1720442135247568958)) (node (node (lf 99516339626117) (lf 15033262176) (lf 99516339626117) (lf 99516339626117)) (lf 1387137825643986964) (lf 1540282755446358086) (lf 3211569)) (node (lf 121508719763613) (lf 106115557138605) (lf 53332690051153) (lf 3490145))) (node (node (node (lf 11074183301) (lf 10201464856) (lf 11074183301) (lf 11074183301)) (lf 335911) (lf 118210990497927) (lf 16040935630)) (node (node (lf 11745239183) (lf 125356405981236) (lf 11745239183) (lf 11745239183)) (lf 3154436111) (lf 7449731087) (lf 3326211)) (node (node (lf 14429659287) (lf 2031728) (lf 14429659287) (lf 14429659287)) (lf 106115288703145) (lf 1810525) (lf 3178813)) (node (lf 999903581619568782) (lf 532543) (lf 1153045214564942032) (lf 3285391))) (node (node (node (lf 13355835527) (lf 10469900316) (lf 13355835527) (lf 13355835527)) (lf 97318121824421) (lf 128107132035269) (lf 1666398938913718322)) (node (node (lf 7674638256168252850312) (lf 138551351017536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446959) (lf 62128917192781) (lf 3277077)) (node (lf 720660063086346376) (lf 4094124083) (lf 16980353243) (lf 3227975)) (node (lf 12953329821) (lf 141300197744825) (lf 128108474179749) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 15033172003) (lf 40134926016521) (lf 40134926016521)) (lf 1417379) (lf 1695939) (lf 1711436586065690684)) (node (node (lf 29138736029701) (lf 117661166649416) (lf 29138736029701) (lf 29138736029701)) (lf 106114751766673) (lf 941365585509941392) (lf 3309861)) (node (lf 51129505521685) (lf 68723839311925) (lf 6510338139) (lf 3211601)) (node (lf 123708011454617) (lf 680003) (lf 128108407095464) (lf 83572547584016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x147a4a2c42f0a3d 0x21824a3c4350b02 0xdb41be868f0aea 0x1b943ee879a9293) (w 0x47c114832e9297 0x2536336869a823f 0x13424a7c6550d35 0xb3c2ca81c100c6)) (q (w 0x1f9c3d342cf8596 0x14924a8c7c30f4f 0x254e37086cb0f02 0x1294059495582aa) (w 0xe841a08328894b 0x25663f9878092af 0x1b844adc7f30e61 0xc1c0a8833712bb))) (q (q (w 0x25863f387e492bf 0x259633e89638f32 0x186c2a389678b52 0xf1411c833492d3) (w 0x1bec388822104f6 0x1ac435b86b30d72 0x18c434c496b8016 0x25be4ac86e092db)) (q (w 0x195c19b49718a42 0x1ce44bac69b12e7 0x1e2436286c70fee 0x163c24449778f0a) (w 0x197429049798b2a 0x25f6183833692f7 0x1f8c4bfc7f30fe1 0x4e409e801e9303)))) (q (q (q (w 0x164421d852a9307 0x261e20d8512930b 0x25843e14989824a 0x2636324867d1317) (w 0xdf44c7c0fd0639 0xd4444d49918cba 0x1a84469499391ba 0x1a9c46f49958d46)) (q (w 0x237a4cbc995124e 0x5924ccc92703da 0xf24147499b83ce 0x7940b2499d878e) (w 0x26862e585ec933f 0x1bca4d1c34b133d 0x47428846f38fce 0x24940f688dc934b))) (q (q (w 0x1ca43ee86f4934f 0x26a63f387468deb 0x19ac4d5c34f1325 0x26be1a6866a935b) (w 0x22ba4d8c7e10ee1 0x264e4c989ab0696 0x1fc44d5c7f30f2d 0x197a4dac5ad1367)) (q (w 0x22ba3e7c6cb0f9e 0x1ca24dbc3450692 0x268c46947298fba 0x26e60b281e7114a) (w 0x26ee3da87c90f0d 0x19aa4dec95b0e49 0x106423549bf8bfa 0x270e2fd85e29383))))) (q (q (q (q (w 0x147c3c0c9ab0f01 0x1e7e3d0879e9357 0x271e2d689c58e9a 0xc7a4e4c9a90e4d) (w 0x21024e5c6c30e4e 0x264c414882d069a 0x273e32a8696939b 0x104c28749d18a3e)) (q (w 0x22641a888c693a7 0x24ac14749b7936e 0x275610582250456 0x1a6a4ebc43f0a55) (w 0xd1c4df49d9877e 0x27763f9874493b7 0x1f8a376c7e10dd9 0x256c3a249df8fe6))) (q (q (w 0x278e0ed81b893c3 0x279643083511091 0xa3a4f3c11d1095 0xafc19a49e985f6) (w 0x104c28b42bf8586 0x27b60ed81ba93d7 0x1a3a4f7c7310669 0x47444c49f18c1e)) (q (w 0x27d63f987c093e7 0x47446349f78f5e 0x27ee4f083d693f3 0x1bda4fec11d02c5) (w 0x47446446f78d8e 0x28063f387c293ff 0x2312501c9510ca1 0x1e543bb4a05823a)))) (q (q (q (w 0x281e13d84750e2a 0xca2504c66111fd 0x44400f4a0b8222 0x12ec25f89d0941b) (w 0x12fe112832e8977 0x1c5a4e8c3a30d19 0x147a38bc27b0d82 0x196c2ea4a0f929e)) (q (w 0x284e1d6868c9423 0x14424f3c11713cd 0x126c2364a158aea 0x1f9c3934a1788d6) (w 0x224c47c801e9433 0x286e3d0872c91f3 0x15cc50ec10f0a2d 0x27743f84a1f8826))) (q (q (w 0x22ca510c3d713bb 0x2342511c8bd03fe 0x1a32512c90f03fe 0x83413945b78b6e) (w 0x7cc0af4a278416 0x28ae152828e9453 0x1eba516c5930a55 0x28c63d28a2f8fe6)) (q (w 0x9ea519c6730d35 0x27d43f847158e2a 0x1a7451ac64f13eb 0x28e629c85c2946f) (w 0x25b251dc9f50d31 0x253c2904a3d93ba 0x21f44738982947f 0x152c0c64983827e)))))) (q (q (q (q (q (w 0x290e4f083d29483 0x291636587310671 0xc74394c7290fd1 0x3f42a5838b0d02) (w 0x29263ee87e8948f 0xc8c525c7290d01 0x28360928a0c949b 0x27aa527c54b0d01)) (q (w 0x28c0af4a518ae6 0x29560e785aa94a7 0x19fa52bc53f0d01 0x256c3f14a599302) (w 0x19b41df8681066a 0x29761df833494b7 0xcd252fc74507a5 0x1f92530c3bf1486))) (q (q (w 0x298e1e989a99352 0x299639387e70e05 0x1d22533c11302cd 0x18b2534c7050fba) (w 0x14ec2cd4a6b8946 0x7040dc84cb0b37 0x29be20c85e694db 0xe2c2a58a4b0635)) (q (w 0x1fdc3c48a0e94e3 0x1cd439c86c50d8e 0x1b161df8583066a 0x1e12363c53f0a1d) (w 0x283e3fb87858fba 0x19744ec8a738a3e 0x1b162c186c50cae 0x1e6c53ac7dd0ecd)))) (q (q (q (w 0x1cd63ee873494ef 0x1a6c19a8a798fee 0x1c443ed86b694f7 0xaac3164a7d8016) (w 0xa3a53fc5e30bce 0x1f7438243ab8756 0xeaa540c7c50e0b 0x25942d3439b8736)) (q (w 0x1a021d5c6170a8e 0x1a024b2c6c30fca 0x2a162d78a8392c6 0x1dca543c3070635) (w 0x160c28f4a898fb6 0x5cc2b1853c9517 0x2a3631385e28ac7 0xcd2547c3bf07ad))) (q (q (w 0xebc1474a91860e 0x85c2ea439d873a 0x2a564d9869a9527 0x7040dd83690795) (w 0x2a5e4ad87628797 0x29aa35fc6c10d7d 0x179413b85e7054a 0x169a360c3470456)) (q (w 0x2a663fd8a6b8f3e 0x1ce43c4c7a10f11 0x2a7610b82569537 0x1a0254fc3bf1521) (w 0x83c18f4aa18cda 0x2a964b185ae9547 0x16a2553c9c507a5 0x298c34049ab9356))))) (q (q (q (q (w 0x2aa64e483d294c7 0x13942d74aab863a 0x2a0e54185a8955b 0x19fa557c7810b51) (w 0xdfc1ec8ab19352 0x2ad654d83389567 0x1b8a55bc6190cfd 0x1e843b54ab992c2)) (q (w 0x96c22a87091577 0x2afe321867e957b 0x55c375c6c90dd5 0xfd41d2899c9583) (w 0x16b2561c1df07ee 0x1adc0054ac589d6 0x1b2c4f746b78d72 0x1b2e03d81548d73))) (q (q (w 0x1c2a4f7c4970cf9 0x2b1e12d870b8d92 0xcd439dc6c90e75 0x2b2e27284549593) (w 0x1b243974acd8102 0x29f653e827a8d93 0x113a567ca770b5d 0x1c4413d4ad189ca)) (q (w 0x2b4e32d83348e23 0x11d256ac6530ba1 0xe4c14747738ee6 0x1f1e3e487c695af) (w 0x16bc3288ad98f3a 0x13945678aca95b7 0x2b7e0b9853c95bb 0x2b8639387e70dc5)))) (q (q (q (w 0x2a72571c7a70ec9 0xa9c1944ae585d2 0xefc4fd8a5c95cf 0x1da63e4876893f7) (w 0x2bc1594ae98dce 0x2bb6574815695d7 0x2042577c65713b1 0xf5a578c4e509d6)) (q (w 0x1f44034af38e92 0x2bb45654af58102 0x252c2d74af78102 0x72c4264af982ae) (w 0x195c34d4afb83ae 0x25764ae815495fb 0x1ac635986b10015 0x1b9c359c7c90e0d))) (q (q (w 0x2bfe0e585a88e0f 0xc1c580cab50a45 0x1f743724b038266 0x544582c7490dcb) (w 0x160c4d54b0787ae 0x2c2e32b86969613 0xce2586c07702ad 0x14fc2884b0f860e)) (q (w 0x19142d64b1181e6 0x2c5621185e69627 0x55258bc65d0a45 0xefc5314b19960a) (w 0x3fc0ab4b1b8cda 0x2c7e10b8258963b 0x372590c16f0355 0x195c3404b23815e))))))) (q (q (q (q (q (q (w 0x1f94593c31d164b 0x143a361c6c30e4e 0x286c18e4727894e 0x1e042d64a1b8dd2) (w 0x2ba40aa4b298a4a 0x2cae211851695d3 0x3c2596c5831145 0x2b043d14b2f82de)) (q (w 0x1fb43968b269583 0x2cc63f98700964f 0x5cc0d547318e62 0x2cd61a8866a9667) (w 0xc6a59bc0ed0375 0x184433e4aa99552 0x18641c4867e9673 0x2cf63c085a69677))) (q (q (w 0x1e4e23a89b10f25 0xd444d8c0a702cd 0x2d060b781ba967f 0x148a5a1c2e707b1) (w 0x2b5a19ec33d1536 0x27d43254a9b873e 0x26f418e4ad78d2e 0xf5c4f0833a937b)) (q (w 0x2d1e2c985c0968b 0x2d262f384a30bc9 0x17445a5c4070a2d 0x17025a6c6530a7e) (w 0x2a0412d4b4f8986 0xe140e483d896a3 0x2d563f987a496a7 0xc7c5abc65b0ba5)))) (q (q (q (w 0x1f7439787a916b3 0x1cbe3f787e90ea2 0x96c5adc70702ad 0x20412d4b5d8102) (w 0x28ee51d864a96bf 0x1a7e2f686530d3d 0x2d8629186590bd9 0xfd41f882f91535)) (q (w 0x2d962b3850e96c7 0x19ac34585dd064d 0x2d9e27484548bbb 0x1fc25b4c6310d2d) (w 0x28d434b47f196aa 0x2d563ee87f6946b 0x19fc524ca490f51 0xe8c49e8a9a96d7))) (q (q (w 0x2dbe3d087b696db 0xe961ca83a5051d 0x17bc33f89df0f5d 0x1daa4efc5cb0c22) (w 0x1a9c335476b96de 0x18ec31e8a0696df 0x2dce32c85f096e3 0x1f12506c4051419)) (q (w 0x1ecc3258b758fba 0xf142c38a0696ef 0x12cc24886190786 0x193c32586990d2e) (w 0x1fcc3ee87c10fee 0x8fc2f987af0f66 0x17ba5bcc6310cda 0x2dee3088b7796ee))))) (q (q (q (q (w 0x277a5bec05902c9 0x2dea4efc66d0c62 0xcaa5bdc5cb0c62 0x2dfe08c8167006a) (w 0x17b25c0c9510c95 0x4741954b838ca6 0x2e1e27a85c8970b 0x1f743d44b898ad6)) (q (w 0x2e2e307868a8f53 0x171a5aacb550f65 0x19b451a4b8d8af6 0x22dc4618978946b) (w 0x1ed63e487b492f3 0x170a5c7c5930b8d 0x1eba5c8c58d0aba 0x27453347af9662))) (q (q (w 0x2e4e308867e9663 0x1eaa5cac4d30b91 0xcc0b047ab8f92 0xdc2894b9782ca) (w 0x2e6e08d81671733 0xca25cec0370a2d 0x2dd43b34b9f823a 0x267416483f48ecf)) (q (w 0x26725bac39f1536 0x2e861f883f705fe 0x267417c80bf05ad 0x2e841cf8a9b16ea) (w 0x2e8e5b9852296eb 0x1a945d2c5670d19 0x2ea60b8836a974f 0x2eae48b842f1211)))) (q (q (q (w 0x19425d6c11d0a25 0x115a5d7c67d1316 0x12ac05a4bb1880e 0x1afe35f800a9767) (w 0x2eba5dac58d0a55 0xedc1f84baf8cda 0x2e406f4bb786da 0x2eee14383b29773)) (q (w 0xf545dec9dd0d39 0x1d9c22a43d58c62 0x2efe27486310c9e 0xcaa5e0c5cb0bdd) (w 0x15ac3154ae795ce 0x1a2c34685dd0556 0x18c43254bc3864e 0x1f94500864a978b))) (q (q (w 0xba4173881c8fcb 0x1d3e3a8874e9403 0x17c25e3c4e90ca1 0x20fa5e4c42f0b96) (w 0x13425e5c7ff05d6 0x10641194bcd8182 0x25025e7c32b0a26 0xfd25e8c82105d6)) (q (w 0x1a725e9c1ed133a 0x1f743d94bd596aa 0x2f5e2b385108f67 0x2f661d38397051d) (w 0x236a5edc4c308dd 0x25325eec80b05d6 0x176c3444a5994b2 0x2f86336869897bf)))))) (q (q (q (q (q (w 0x2f8e486838510a5 0x2a2623a8a890ea9 0xca25f2c5671349 0xaa41194be78746) (w 0xf42524be98076 0x2fa61058be8894b 0x111231fc60d0c7d 0x18343204445880a)) (q (w 0x110e20284428c1b 0x92a212c4030849 0x182c315424b841a 0x18b6305862c8c57) (w 0x8c2119c20b0465 0x82c11a42318416 0x190608a8956846b 0x188a312c6030c49))) (q (q (w 0x180c31046238c06 0x10461fd84108c43 0x87a21cc3fd0871 0xfec207421f8406) (w 0x8861018220881f 0x2e82111c2030445 0x162425d495783d2 0x2dc63028b708977)) (q (w 0xb3a5bac1e916e9 0x80c4b542cf859a 0x1af635e800a92d7 0x2a35ac6b50015) (w 0x1b64074400b8d76 0x1aee386827a81d3 0x9ea36cc70f04f5 0x1c64163427b8e26)))) (q (q (q (w 0xb1e38d82c68e1b 0x11d21b1c73d06c5 0x1dc423a470f8ede 0x1c663ba84748e27) (w 0x11d238dc77708e9 0x1dec26044758ef2 0x13063be84c08e7b 0x197a3b7c7d10cbd)) (q (w 0x1f6432f47718fa6 0x1dde3eb865e8eeb 0x1cf232fc7d50cbd 0x1f9c074473d8fe6) (w 0xd8e3f3836281d3 0x1b523b7c7e70edd 0x1f2438646d58f92 0x13063e484c08e1b))) (q (q (w 0x1ba23b8c7dd0ee1 0x1d4437c46e98f42 0x1b5e3a886d68df3 0x1c3a35dc7df0d75) (w 0x1f8435a470f8fbe 0x1b663f086d88d6b 0x1b72389c7e10e25 0x1f6c37e46dd8fb6)) (q (w 0x1d463ed87548dfb 0x1d5a3aac7db0ebd 0x1efc00547578f7e 0x9ee3df827a8017) (w 0x1b4a38cc7bf0e31 0x1e5437746d38f2a 0x1d663ca87588ddf 0x1af23afc7950f21))))) (q (q (q (q (w 0x1e5438d46bd8f2a 0x1bc63a186f08e37 0x1b42367c7430d9d 0x1d0c39146d18e86) (w 0x11fe23f801e8e47 0x7a201c403003d 0xfe400f474390e2 0x1016202801e87f3)) (q (w 0x7a23cc479003d 0x227c00f4485890a 0x1dee477801e8ef3 0x7a3bec8e3003d) (w 0x23f400f4791919a 0x1e8647a801e8f2b 0x7a3dfc8e7003d 0x23ac00f47c99062))) (q (q (w 0x1f4e45b801e8fa3 0x7a3eac80f003d 0x74244401f90a2 0x1f5e43a8488803b) (w 0x1222009c0130911 0x222c3eb40198032 0x1d0e10087428913 0x1de21fcc87307f1)) (q (w 0x22143bd477990ce 0x1df643c877c8ef7 0x1e523c8c86f0f21 0x223c3d04795912e) (w 0x1efe43e87be8f43 0x1f423e4c8270f91 0x21ac3e947d19102 0x1f5640287d48fa7)))) (q (q (q (w 0x1b0200fc847003d 0x85c5ac46c18bf2 0x1f6610b85d88faf 0x1f6e10b8a110635) (w 0x1f761be837f10c5 0x1f7e185830914f9 0x1f86191831d042a 0xcac57380350465)) (q (w 0x28643d387da8fcf 0x6400e88f88fb7 0xc6a3f9c9390026 0x1fa436487a916ae) (w 0x85c308867f0fde 0x203e39d8336900b 0x8ac19548318ffa 0x18ac157868c90a3))) (q (q (w 0x9cc150823490e3 0x222e203851290eb 0x227e085811b0ef1 0x22de1768611178d) (w 0x2312466c42f1171 0x8a419548e38c62 0xdfc1c2884a91cf 0x23be438868891d7)) (q (w 0x23d6344850f0946 0x25843418b4d1725 0x22dc30887c30f4e 0x1cac3d585d291fb) (w 0xc6c5a6c6531423 0x2d663088217100a 0x2d625d0c5750d19 0x2ab2402c8050cae)))))))) (q (q (q (q (q (q (q (w 0xfc1934b5983ae 0x8643a9840e978f 0x13642e985d10e1e 0x194c337854709ca) (w 0x1f1c5c986830ca2 0x1d1c3a587a712c2 0x1d4e174861107b2 0x25842e986530cf9)) (q (w 0x139422b4beb8f4e 0x2b3e567845697db 0xc9c25382ab0c55 0x29f25f7c68b0d1a) (w 0xa3a5f8c23b0482 0x1ada17cc2ff05f2 0xedc1f64bf38256 0x18c411f85ee97eb))) (q (q (w 0x15fc5194bf78b96 0x136426f84749467 0x2fee339869697f3 0x2fea5fec6130c91) (w 0x2fee3228bf90afe 0x2fe434c86750e2d 0x55a322ca330c8a 0x8fc5e04bff81f6)) (q (w 0x554199825a9803 0x193c34a85ac9807 0x301e17483d8980b 0x302630186050c95) (w 0x302e102820304ad 0x1f32606c5970ac5 0x50c0784c0f8dd6 0x434608c16f01e3)))) (q (q (q (w 0x1c2c3758c02821b 0x1c6c3de86249807 0x304e09786be8c4b 0x305603a806d0d7d) (w 0x11d260bc9b30b51 0x194432786130c6e 0xc3409583369833 0x8f411c87170d7e)) (q (w 0x97412d82190426 0x307618783369837 0x305460d4c1f8256 0x15fc2d44c1b983e) (w 0x308e32e83369843 0x48c0d78be90659 0x2fe460c4be98aea 0x1b7a60ccc1b1466))) (q (q (w 0x150c610400b8016 0x202c0ee884c9843 0x309e0918510984b 0x3d40a84c298aea) (w 0x8fc2f84c2b8256 0x44409283f8985b 0x14bc60d8474985f 0x193c6028499097a)) (q (w 0x302c2d785ad0ca2 0x10f42334c059812 0x72c5f488609813 0x18545e24c31838a) (w 0x22441e283c30e2e 0x1c2c60d4c33926e 0x1ee45fb4c1b8e76 0x30845fc88911836))))) (q (q (q (q (w 0x2fe461988f7126e 0x30ce47b89371842 0x1e5c61aca2f17ed 0x300c6158c14986f) (w 0x2fe43e68c1b0dd6 0x224461b8c211866 0x193a601c8f7126e 0x30d43e04c158c62)) (q (w 0x30c44978c03182a 0x30a44304c15849a 0x15c44e94c15982a 0x16642cb87f29837) (w 0x30e607a86bc9867 0x172c61dc6310bd9 0x6400e8790987b 0x300c6024c3f8026))) (q (q (w 0x1f1c3cf892f11ee 0x1d2c3a6895b0e0a 0x21841ec87450e92 0xe8c1d68afb11ba) (w 0x1922601cc1506da 0xcd2602c63713e2 0x8f419c4c158cae 0x2b404c80e09883)) (q (w 0x2ee60468bb89887 0x2fca622c60f0c91 0xf0c38b4bf3825e 0x275a322cbfb0c8a) (w 0x44447c89d7828a 0x2fee28785110836 0x30ac0aa80fb1825 0x30d43704c1382ae)))) (q (q (q (w 0x2fec48580811826 0x15242bd858508ea 0x22442d785ad0a7e 0x308448c88f7126e) (w 0xcd41298c1297f7 0x1cec375830d0786 0x19145fc87fd0e2e 0x30845fd82e305ba)) (q (w 0x94e47b89371122 0x19161d181f517d1 0x25d2129cc3704a5 0x1e8c3cb873b12fe) (w 0x30c4129892e92eb 0x207c32288610746 0x300c17488dd05d6 0x18442e84253849a))) (q (q (w 0x100447688fb0c8b 0x19fc49d4be987f6 0x2e4a5fdc6030c12 0x1cfc1c74c038cda) (w 0x1cfe0798510871f 0x19f2609c3b707e5 0x16642954c2b8c12 0x30de33886809863)) (q (w 0x2ee447c4c4786f2 0x309c4304c499886 0x19f2625c53f0a96 0x24bc626c6110cda) (w 0x314661a87e2989f 0x94c4978943189e 0x50c0a288f8989f 0x250c6258c4e98a7)))))) (q (q (q (q (q (w 0xaec34c425384a6 0x3cc0ab4c4b8572 0x1c3c3dd8622989f 0x305462546238c06) (w 0x1d6a62ac2b9056e 0xbc62bc40f0d7e 0x181c2e94c5987f6 0x316e32d85f08c0f)) (q (w 0x317615c82b70675 0x30aa62fc2b90669 0x80c12c4c2b8c06 0xa4c3414c61840a) (w 0x31961b98c3698c7 0x17c2005c00b0209 0xadc5e04c6780a2 0x12f42f64c698576))) (q (q (w 0x13c6334c6b896e 0x31b632d833698cf 0x1742637c48d081d 0x13543b94c718b96) (w 0x1e3c07a855498e7 0x31d63b987190d6e 0x31de30486050d2d 0x31e61dd86750d35)) (q (w 0x1a5a63dc08108a9 0x31f62c285ad096a 0x19fa303c6030c0d 0xf4a63fc61d0526) (w 0x10c2014c818776 0x3216079832c9907 0x1dea643c02d04b1 0x3226009801d0032)))) (q (q (q (w 0x96a631c29718c5 0x972645c6e70d66 0x2db2646c1570e0e 0x2d2a5b6c3a3112e) (w 0x48c28a4c8f81e6 0x320e1058c829923 0x30fa649c57b0a55 0x109c6494c3f91b2)) (q (w 0x325633a86989927 0x325e28984a10af1 0x101264cc1450ef5 0x1ef43104c9b803a) (w 0x134c23647bd8e36 0x32061b98c80993b 0x327e16d82e10e29 0x7400980190f7d))) (q (q (w 0x29dc22b4ca1922a 0x1d3c6404ca38b5a 0x1d144bf869a9903 0x31260ee8c48994b) (w 0xf5c653ca6904b5 0x4445738bce9953 0x1d3c1e94bcf9312 0x329665283d29957)) (q (w 0x313c28a4cad86e2 0x313e3d184070dd6 0x281a651c5ad1946 0x1d241e94c7998f2) (w 0x124c0c44caf8dca 0x2c1658281568313 0x3002658cbbd07ad 0x30cc2954cb397aa))))) (q (q (q (q (w 0x2bbc19b4cb598a6 0x552577c95b12fe 0x1ebc12d4cb78dd6 0x1b9c3b484569973) (w 0x114e20684529977 0x96265ec5710fe5 0x257419d4cbf847e 0x19f452485d092bb)) (q (w 0x17c2246c61b091a 0x8fc2e58c010972 0x94e129893e9983 0x144428984a10849) (w 0x331600781111987 0x94a60bcc171299 0x19b45414cc78cc2 0x332e00984249993))) (q (q (w 0xcd4666c73b0f71 0x152c1c28a62999f 0x2ac655883d294c7 0x33462c2857f0e35) (w 0x334e2c2857f0ee5 0x335633a830d14f5 0x1a7235cc6b90e01 0x27142d44cd78ffa)) (q (w 0x8fc65c85f0938b 0x1c1c0aa4cd98b96 0x1a3266dc25b0e0f 0xb5454d4cdd864a) (w 0x7a44ab8b7516c6 0x138627085ae96eb 0xc9a66fc54b0b51 0x252c2d64ce18416)))) (q (q (q (w 0x7a672c15719c7 0xcba673c123024a 0x2dd44084ce98742 0x3382675c879120e) (w 0x2072676c8470742 0x205a677c93516ea 0x326a678c92b16ea 0x1e8264dc43b087e)) (q (w 0x33ce49a801d0032 0x33d63a2895b066d 0x193a67bcad90b55 0x105c2374cf997f2) (w 0x19bc33e441789ee 0x339e0888ce699f7 0x2bca577c3bf15dd 0x26420b4af38dca))) (q (q (w 0x11b401b8464882f 0x2bbc3a283d699fb 0x4442894cff877e 0x340e11f8ca89a03) (w 0xf5a5e3cbc70651 0x2e2a682c66d147a 0x333419d4b8b86da 0x2f04127864a9a0f)) (q (w 0x1a5a684c7c70ba6 0x1a5a4d9c5a91366 0x2c40d74d0b8cda 0x343e05c80d69a1b) (w 0x25fc38287c71831 0x1d143a4874b12b6 0x245c17483bf07ae 0x244448988e510f6))))))) (q (q (q (q (q (q (w 0x306666388d103ae 0x2152688c1230651 0x344e29f854b184e 0x18446898c510cf9) (w 0x331c48889170cda 0x34561d18bee9a27 0xd0c689891b0d46 0x94e1298cc71832)) (q (w 0x321260cc06f02a9 0x186c2e84c8586da 0x128c2124cc78812 0x31ae63585ac9a27) (w 0xcd268bc0530871 0xce268cc3bd048a 0x1af45f98d1b848e 0x17b268ec7150e22))) (q (q (w 0x31ac25ac4b50962 0xfec22788e098d7 0x126c3f94d1f87fa 0x348e0a1877a9a43) (w 0x259a692c37f0cfd 0x59a4b3c1cb0a96 0x34a604e8d278236 0x1654695c4ef0b8d)) (q (w 0x18c4336898c9a5b 0x6ec16980c49a5f 0x1dbc3fa40c5837a 0x18c43368ad69a63) (w 0x1fd44b08b9295af 0x34d608581609a67 0xe425481a30169 0x34de06c80df0546)))) (q (q (q (w 0x119a69cc4cb0889 0x19b451d4d3b8a1a 0x4640b34a3b8c22 0x4f43bc4d3d813a) (w 0x16cc2db4d3f8272 0x16de2178bbe8b67 0x1de252bc36d14ad 0x19542904d41806e)) (q (w 0x16a43c085209a87 0x351630785d08f03 0x351e33689650fe9 0x35262a5838b129a) (w 0x1de26a5c09502cd 0x13ac3284d4d80b6 0xbb42758ada9a9f 0x4f404a877895b7))) (q (q (w 0x35460b081670272 0x78c6a9c13d02c9 0x10ac2f64d558112 0x18c434e4d578c66) (w 0x193c56c85ae9ab3 0x10c2ef82329ab7 0x292652486829abb 0x357e0b0805702cd)) (q (w 0x2a0c6b0c6550f01 0x2a9655286829ac7 0xcac6b2cae70465 0x35a6314868e9acf) (w 0x25126b5c9f70be5 0x1a1c2884b7396e6 0xe5417c8ac29adb 0x35be16c864a872b))))) (q (q (q (q (w 0x1cf254aca950b51 0x256431b84290976 0x26ec2f644bb92fe 0x19126b8c5250e7b) (w 0x26ec2f846458b96 0x27d64fa86489ae7 0x143a6bac63116d2 0xe544ab4d77880e)) (q (w 0x2b9e5738d5c872b 0x16da6aec4190a1d 0x28bc5b04d7980fa 0x7b41fb4b6192b2) (w 0x35f63b184549af7 0x174a6bfcb550d31 0x141c3c04d818b96 0x36162a0857d1b07))) (q (q (w 0x185c55689630d05 0x318c1ec4d878a8e 0xcd26c4c38318c7 0x148a6c5c205040e) (w 0x1f44064d8d8266 0xdfc4024d8f82aa 0x364e35385c29b23 0x365628780410a21)) (q (w 0x299a6cbc1ff1b25 0x72c2d74a678136 0x366e39f81509b33 0x5426cec0fd02a1) (w 0xefc4654d9f83ae 0x3b41fc4da19b26 0x14e46ca85111b47 0x160c1df89769b4b)))) (q (q (q (w 0x113c27288f29b4f 0x36a63b483fb07fa 0x1f8c1e88abf0d31 0x1dbc3e787470fea) (w 0x10041ff830706fe 0x170a55fc3bf0cda 0x36b63508dab83ce 0x368a4e8c6a313a1)) (q (w 0x106c28b4da38236 0xff45684daf8242 0xdf44274db187f6 0x36d60f585c09b67) (w 0x148a5a7c591169d 0xfe26dbc3ff07fa 0x1a426dcc01d0026 0x7940b04dbb8752))) (q (q (w 0x36fe0f281669b7b 0x213a6e0c0a702c5 0xff46164dc382de 0x10642894dc58802) (w 0x37262ba868e9b8f 0x372e076812107f1 0x25da407c80f0f15 0xff40998a8b0b06)) (q (w 0x19844724dcd87fe 0x37461df8dcd1b9f 0xfe46e9c5671b29 0x375e08d8a149bab) (w 0x4a444e835102c5 0x256c3d383371526 0xdf41e987450e8e 0x23b419688b5060e)))))) (q (q (q (q (q (w 0xfec21180371906 0x144c1fc811b0802 0x5e40e88367077e 0x20bc08d8dd7109e) (w 0xfe46ea88e91ba2 0x1274313868e9ba3 0x11bc23584c30026 0x36946e84dd78bee)) (q (w 0x2f1a6e8c8cb11ee 0x1a8c3464bc78686 0x376e2ba83a91bb3 0x171a6eec8f71ba2) (w 0x17e43154ddf89e6 0x1eb26f0c34d0cd6 0x175c18f8de38d92 0x175e20083fb042e))) (q (q (w 0x375c6f2c0330a25 0x29dc5564dd78846 0x23cc6eb88e1159a 0x1a3429f88f107fa) (w 0x29dc2eb88ec94ef 0x129c3078de1113a 0x175e351868d0d16 0x25be6c6896f02a1)) (q (w 0x175a53bc8e50266 0x175e18381cb01fa 0xd3c6ebc1e507e1 0x375447485d7105e) (w 0xd9c1b48bc7116a 0x377442781790502 0x36941fc8dd10d46 0xb2c515428191ee)))) (q (q (q (w 0x23c443983f107ee 0x28ae1a781e50baf 0x213c07e866114ed 0x175c45a81c50322) (w 0x20bc1ff83fd0652 0x72c4b745d79456 0x23a24b7c3ff07fa 0x3f44b78a778ace)) (q (w 0x15d44274bc78266 0xd0c45a8dcf178e 0x5d4515882f0bae 0x3b4351868d0d16) (w 0x28ae0f18a528baf 0x2c22529c3490651 0x370a584c3ff07fa 0x2c2629f8b0903a2))) (q (q (w 0x1bd618e86f50315 0x3b42888b0914ed 0x29de465866111ca 0xd0c19445d78bae) (w 0x2f1e5eb88e89613 0x3b453b834f1b79 0xefc1e94a7781de 0x1e2c0e4836d0e9e)) (q (w 0xffc1fe884f1b1a 0x370e33088e502de 0x3f45e3813312dd 0xe8c42788b51b9e) (w 0x20bc6e188cb0752 0xa0407685d714ee 0x3f437a428191ee 0x144a2ebc3070716))))) (q (q (q (q (w 0x325c28844a18942 0x128625085108deb 0x175c45a8c2f0de9 0x72c47d854b02d2) (w 0x1bd20b4c84f11d2 0x5a60b4882f1b46 0x85c5498de30635 0x227445a830706fe)) (q (w 0xd3c1a883491196 0x108c01b88ed02ce 0xfec28885130322 0x23dc14088fb0802) (w 0x17520c8c3f91b96 0x22722ebc72b0f56 0x36a43c3496f9b8a 0xffc1fe8d8d14ef))) (q (q (w 0x144c20d88e11b9e 0x64441783f91b96 0x369447b828102d2 0x36940b4816f11d2) (w 0x33d41e941698502 0xd3c0f881608323 0x2f1e17383d687f3 0x2762617c5690b85)) (q (w 0xd3c5b74c978cda 0x36965aa85ec9b47 0x10041fe863112da 0x19b41df88f31b53) (w 0x372e14088fb1b87 0x374647d866d1b51 0xb646eac3b707e9 0x1f043fc864f0d32)))) (q (q (q (w 0x18c42f68a2f0f6a 0xff42e384d311e6 0x7fc353834f0802 0x2da26eec8fb0cda) (w 0x10041fe86311b4a 0x36962bd88f30cda 0x23dc6e588cb1bba 0x5a60b4828111f6)) (q (w 0x36da140c7890eed 0x239409986310e7a 0x1dde20083fd0cc2 0x23dc0b4882f11e6) (w 0xff4099852682d3 0x164c4724db787fe 0x145a6eecdb71b97 0x15a42884de18aca))) (q (q (w 0x3cc07e884f1bc7 0x514220852a9bcf 0x37ae1df8da89bd3 0x25462e889510c91) (w 0x23cc465866d1bd5 0x1a846f5c6a711f6 0x1a341928bd69bdb 0x1a226f7c5670cd6)) (q (w 0x16542df4df18ace 0x4743bb882e9be7 0x37d647488f317ae 0x5e4093853b1b59) (w 0x543468367032a 0x159c6fa8ded001a 0x36b64748bd711d2 0x37d60f3813d0381))))))))) (q (q (q (q (q (q (q (q (w 0x363a6fbc07d02a9 0x113a6c7c1c503d6 0x363c2e38df989a6 0x1e2c3c386eb0ed2) (w 0xfec1ff83fd1b1a 0x37d441781330b2a 0x5e42ca80c306d2 0x14e42b285690032)) (q (w 0x23a46f6801511e2 0x363c6fc85c89beb 0x1e2c3c386eb0ed2 0xffc1fe81331b1a) (w 0x36942e14d8f87f6 0x37d46c7882f03ce 0x23a46f68dad11f6 0x30ec4794d8f91ca))) (q (q (w 0xff4183865f0f6a 0x197e336840107fe 0x8fc1758b7b11d9 0x227440685f711e6) (w 0xd0c4ed8b750cd6 0x370c465865f116a 0x2f0a32fc8f110e6 0x29725e1c3430746)) (q (w 0x36b63dc8da58e76 0x18c46d485f50cae 0xefc11f840107fa 0x2f0c46588f31b53) (w 0x370e47889db113a 0xcdc39b87b50bd9 0x22741a8882f0266 0xefc47986311b52)))) (q (q (q (w 0x22d4183840107fa 0x197c47d866b1b86 0x23a46c788e11bda 0x370e0b4866111ca) (w 0x6429d85391b25 0x37d60f68d2d1712 0x17f44798da91139 0x23ec6fa88cb1b86)) (q (w 0x23846f688f10cbe 0x5a433088e91b1e 0x227411f8b028cbf 0xd3c1a688b5105e) (w 0x2c0e1ff83fd0686 0x37126c7c4190bc5 0x8fc54f87370f6a 0xd241a888b5113a))) (q (q (w 0x232c1df8dcd105e 0x36326e1c66b1606 0x22d26e6c3ff07fa 0xd246fac8cb15ca) (w 0x37d2581c23f1606 0x2c0c0b1899f023a 0x37344178091027a 0x1ee43db870b0f12)) (q (w 0x23cc44e823f1b8a 0x370c2fb85fd11da 0x197c33088e502d2 0xffc1fe8a8a82d3) (w 0x23940b488e114ee 0x325a0b4c65f0cc2 0x1a8c4654a778b06 0x1a7433683bf11f6))))) (q (q (q (q (w 0x283c2c1863116d2 0xff44798a8b141f 0xc1c18e4b0387fe 0x3736079831c9b87) (w 0x239432f8b0302d1 0xd2c13a41698cc2 0x754562465f811e 0x37d608b8a149607)) (q (w 0x14426fcc38b0639 0x7241e94dfb8a72 0x37fe2c989d69bfb 0x23da29dc53b1471) (w 0x106428b416982d2 0x23c400c8db89473 0x38062ca85c09b73 0x1654701c58f1b71))) (q (q (w 0x132406680c49c0b 0x1560dd815f00aa 0x143a703c49b0b91 0x79c2e44e098936) (w 0x37466e888f29c17 0x1a842b28deb1c15 0x203a6f5c5651c16 0x372c1838db70266)) (q (w 0x203e2bd882f077e 0x7140a880f30941 0x1e2c37585650b92 0x37ac4178db70266) (w 0x37726dbc57b1b96 0x232c64b87f70f0a 0x36dc35086a711f6 0x36de6f5882f0af6)))) (q (q (q (w 0x170255bc383156d 0xf4a6e5c56d03c2 0x213c1c281c9147a 0x232c1df866d1b96) (w 0x1a8435388fb11e6 0x23dc6db8deb105e 0x28f42b285be947b 0x30ea51ec8f71b6e)) (q (w 0x28bc61dc40107fa 0x37761df83369b6f 0x38360998deb860e 0xd3441788b51196) (w 0x8fc44e8351068e 0x198447286310bea 0x1cec3d8840107fa 0xffc33687750ede))) (q (q (w 0x17b2707c3070802 0x3772708c40107fa 0xd3441788cb0266 0x4cc4174e1386a2) (w 0x8fc4658339069e 0x1cec709889d1b52 0x19ac1838e110f72 0x18c447b866111ca)) (q (w 0x22746d488ca9c23 0x384e45a83470686 0x384647b866b1c22 0x2fa418e856f1b65) (w 0x232c4078de70b7e 0xd441a685f9105e 0x23dc6db87a50e4a 0x2392407c3071c22)))))) (q (q (q (q (q (w 0x20bc09981ed171e 0x8fc4658339069e 0xc1c407889d1b52 0x17b43dc873b11ee) (w 0x384c20083fd0c62 0x38142e3480f91ee 0x36a446581ed171f 0xbb4274864e97d3)) (q (w 0x7fc40688cb1b53 0x1ddc4178b8f03fa 0x2fa444e89bf11c2 0x28f447b8631101e) (w 0x1dde4798db70f82 0x14f2407c2af0c59 0x37b43bb482f8ab2 0x28bc6e2477791ee))) (q (q (w 0x203403f84510ec6 0x36e427784f311c2 0x114626983fb07fa 0x1ddc2288169105d) (w 0x20362628e0288a3 0x347a228c77708a2 0x111c2f687b71576 0x1006318840107fa)) (q (w 0x383c29e855b11f5 0x13bc4df88b51b72 0x5a420088e113b6 0x114444e877709a6) (w 0x37420b4c8f311ee 0x1a842dc85bd1b42 0x203447b877702d2 0x134c20041698eee)))) (q (q (q (w 0x5a447984f511c2 0x127470441698eee 0x5a46d888e88803 0x17f44b744518ed2) (w 0x11463da845111c2 0x1e1c3308a8b11c9 0x23a41ff83fd08a2 0xba4327445182d2)) (q (w 0x11462288e108eef 0x147a406c34f0cd5 0x160c1ff83fd141e 0x5a6228816911d2) (w 0x373a228c37f0635 0x1cec66b416982d2 0x25be4da869c905f 0x1f9a507c26708d5))) (q (q (w 0x5a447947e7814e 0x28f608b851082d3 0x382362c23f0d89 0x8dc1374b8f8162) (w 0x5a60b488f697d3 0xf4a66bc41908c9 0x13142334d1f83a2 0x50429580911b43)) (q (w 0x36ce08d81629b63 0x371a551c0f31545 0x79c0b04db78216 0xdc02081629b73) (w 0x8ac084832a9b8b 0x374605381649b9f 0x8c23f3c7e702c5 0x5d41b542a98552))))) (q (q (q (q (w 0x379e1bf83d286d7 0xce26f6c09908cd 0x39453e4e0392f6 0xcd468c83390772) (w 0x296c2d08a7a9c0b 0x296e1df866d14c2 0x11d24f4c2f513d1 0x281a704c4990a5e)) (q (w 0x8c2707c3c3078a 0x13c45e64e118086 0x384e33689b2979b 0x4c00c801d0f91) (w 0x3ac59b4e15907a 0xda61b48178966f 0x385e27784f50031 0x256c099897b066d))) (q (q (w 0xd941474e1992b2 0x1a3434482af06cb 0x24d40098cf29c37 0xb435f8e0899e7) (w 0xc6c340831d0cfe 0x15cc2b08cf29c3b 0xfc019826c9c3f 0x1f7e3ef831c9c43)) (q (w 0x144a711c3690375 0xe2c5274e258216 0xe243404a4f8cda 0x274e2b289d29c4f) (w 0x1bf409b8c410441 0x38a638a87110d7a 0xba452e87311815 0x160c51f4e2b911a)))) (q (q (q (w 0x18442e94e2d877e 0x1e243fe8e2c9c5f 0x38aa718c7390e76 0x302a719c207040a) (w 0x10bc17485f10f5e 0x38d61048205111a 0x1146101820708a1 0x219435982eb04a9)) (q (w 0x25404d87371006 0x59c3a180690672 0x8140f28139027a 0x36f40948203040e) (w 0x21ea71bc34f111a 0x7140af4e398cc2 0x1d1412a83d700d2 0xefc39b895b0d66))) (q (q (w 0xd4443282e914ba 0x38ee1018207040a 0x369610382051b49 0x200c27280a310ed) (w 0x36943d18ac50b5a 0x38ec0b18161038a 0x2844324da58b06 0x38f617682e91006)) (q (w 0x22343308da510f5 0x36960798e3710da 0x21fc4468e3b1b71 0x3cc71b886d1b4a) (w 0x36e63a283d09b4b 0x1cdc43286b304a9 0x4e43a183390136 0x4a41018207040a))))))) (q (q (q (q (q (q (w 0x223212ac05700d2 0x38dc43682551c7a 0x38dc716886c84ab 0x1cec3fe87390f12) (w 0x1d0e10382050672 0x59c228834910d1 0x21fc35081e7112a 0xce43998a190e86)) (q (w 0x81c102813f10f6 0x9540948e3710da 0x149212ac0f31b4a 0x1d0e2178bc91376) (w 0x26ee2a583851505 0x36a657ccaf02a1 0x17c206dc0df0336 0x66e1048205085e))) (q (q (w 0x239a6d2c6310bdd 0xbac60548e7824a 0x273e4e785209c6f 0x55a71dc5d51105) (w 0x4745f34e3d80f6 0x3906318888c9c7f 0x8241028e438bde 0x391e35088909c8b)) (q (w 0x21b26f7c8911bde 0x391c4438bc31c66 0x4cc19c4bc39122 0x17542038b649c67) (w 0x21ec5e487b10f4e 0x17e433088771106 0x37bc5e188650bfa 0x82410182051122)))) (q (q (q (w 0x8142c187429787 0x37be2fc866a8e87 0xd1c09987431106 0x391e71c8bc310fe) (w 0x391e72389db10ed 0x2aec22a806913f9 0x10bc27281290f6e 0x220c44687431792)) (q (w 0x8142fe85f910ee 0x198443d8bc310fe 0x19ac1a38e47104a 0x1ed47224743868e) (w 0x81409983390e6e 0x7941fb49fd840e 0x21da5e1c2d90746 0xba44464e478336))) (q (q (w 0x1acc6058bc310da 0xd243a188650e6e 0x29723a1c9fd104a 0x375a5e1c207040a) (w 0xedc5e1886d0746 0x20941a487431b16 0x1d0e4488e3913fa 0x390a4fec6a31121)) (q (w 0x81452e87370f6a 0x27f44368209040e 0x38ac43647438e86 0x27f610382050d46) (w 0x193a5eacbd50bdd 0x29e434c4a819502 0x3912721c3bf1c57 0x1e942e94e45945e))))) (q (q (q (q (w 0x82410186111c8a 0x38dc5ba88029c8b 0x21dc0cd87b90e16 0x8042fc85f710ca) (w 0x21ec5b786a7110e 0x391444142018cc2 0x22343a188950402 0x8045e1886c8403)) (q (w 0xefc7208698910f 0x1cec3fe8b6f8cda 0x2254100886d110e 0x2dbc44a42018e86) (w 0x1ff41a1886d0e86 0x209409983390e76 0x804330887b0692 0x66a100c207040a))) (q (q (w 0x2da2443c7370f6a 0x38ca5b7c66d0b06 0x3692719c207040a 0x1ecc6d2c209040a) (w 0x160c34b4e418fee 0x39045b74e458cda 0x1d0c44a866110f6 0x2244446820110fe)) (q (w 0x1d0e0e381568403 0x45c190838b1089 0x21a4101820701e6 0x186c207487b8402) (w 0x80c00285d50ba6 0x40c36f87570412 0x14103838b063e 0x80443482030012)))) (q (q (q (w 0xc6c50c81470f4e 0x81c43b8dc71106 0x21ec10088690406 0x221c19c40059432) (w 0x81c10283f90252 0xe2c422886d1122 0x21ec00284510636 0x8044348a190406)) (q (w 0x101c71d4005840e 0x82410185131b8e 0xce439b87b51c8e 0x3cc10382050266) (w 0x81c0028825063e 0x286410088690406 0x127c2f140058f4e 0x143d88da48013))) (q (q (w 0xac43154005911a 0x38d443b44518956 0x21b46d188248eaf 0x1c944ad8a9f1c66) (w 0x14441b680f30646 0x81435085670d1a 0x225410088690406 0x15d4422487b800a)) (q (w 0x3f4443c68d108b 0x81c18d831f06da 0x225410088690406 0x38cc3998a19000a) (w 0x2254351834f104a 0x2254351866b000a 0xdf44434b6f800a 0x1ccc50c831b06da)))))) (q (q (q (q (q (w 0x80c103820514ba 0x1444a820110d2 0x38c2443cb6f10da 0x2dbc4368e330266) (w 0x1cca43dc87b10fe 0x81c1028a5d1396 0x95410088690406 0x21b4443887b104a)) (q (w 0x17dc3ab425596de 0x2114348475784aa 0xc6c30780fd06da 0x222a422c5d3063e) (w 0x1e9c18f85d501e6 0x2f243dc87b10d92 0x17f42fc88771106 0x8241018207040a))) (q (q (w 0x21ee12a820110d2 0x3cc0af81e510d9 0xc6c0948069079e 0xce46308c0b063e) (w 0x1cec38586c91b16 0x21a41018207040a 0x81643d88650402 0x21b41a781e507e9)) (q (w 0x302c1db82d91786 0x1cac4ad86b31b16 0x144c079831f0e4a 0x8143d685d5080e) (w 0x27f41048203040e 0x1444a887b10ca 0x2112102c20110d2 0x38cc3998a190f4e)))) (q (q (q (w 0x80c1038205104a 0x27f410088690412 0x1444a887b10ca 0xd3c0fd83f48403) (w 0x20941db82d91006 0x38cc6c58c0b1c6e 0x66c3dc873b0e16 0x1d5c446887710da)) (q (w 0x27f410088830bee 0x225412a887b10ca 0xd2c6eb4005800a 0x806053815e8337) (w 0x1dba101c4c50b91 0x123c2aa42058ce6 0x12c432a8a8a840f 0x14448420998fa))) (q (q (w 0x109c23540059c72 0xd2c04d816684ab 0x200e03482588eaf 0x2242412cb5516d1) (w 0x180c7044005800a 0x21961a28dce908b 0x2f3a434c3491709 0xd0c5f3486d8036)) (q (w 0x1896301862490ef 0x123243dc1d114c5 0x2214678448d891e 0x220e4478cee90ff) (w 0x140a25dc5890975 0x12ea281c50508ee 0x29440f44bb89ae 0x24c47c4505915e))))) (q (q (q (q (w 0x172c5494887915e 0x1407d8c389117 0x22462ba8a12911b 0xd740728c6714f9) (w 0x95c18f831b0572 0x1c2c3648a910672 0x1411f83070e76 0x95c149831a912b)) (q (w 0xc1c38586c9112a 0x1ae412b4895847e 0x300411f8c69058a 0x319c07286bc8d73) (w 0xc7c2ea8339005e 0x1c0450c87a712b6 0x172c0b483070e06 0x272e002823f042e))) (q (q (w 0x1b2444a8025063d 0x103a44ac169060e 0x174c014844b092e 0x96444a87ad0baa) (w 0x17c438a87591396 0xc1c35c85cb047e 0x146008605042e 0x19dc28587748d73)) (q (w 0x1dcc3a8840e8a17 0x315a3bac4970cef 0xa5c35c87750a16 0x17542e9844b092e) (w 0x33040b488950f5a 0x12c12b8c010c0a 0x172c11f85f104b2 0x87418f444b800a)))) (q (q (q (w 0x90403682588a17 0x225611f83388eeb 0x4745d68ae71709 0x256470149cb8692) (w 0x13ec2e449fd92b6 0x298e1a4866a9427 0x10bc284812d0a45 0x175e2eb831e94fb)) (q (w 0xae4545cad30bdd 0x177c2124a938576 0x10bc2f640438086 0x3222569c5cb0bbf) (w 0x4b42904ae79256 0x2ab45f5879896df 0x10bc2914bc38c22 0x102430985d0979f))) (q (q (w 0x333419c4be78cb2 0x4d418783389817 0x315e14882229873 0x2e1208cc1191a95) (w 0x59a630c11d1aca 0x26c6df4c6783fe 0x1452634c341023a 0x11e424284030af2)) (q (w 0x1f4263ec20b023a 0x3602644c13d0272 0x9a46df4a499492 0x31a432f8c7c84d3) (w 0x59a32fc3a10746 0x33121f2c3e504c6 0x8ac13a865f014e 0xf9608e834107ca)))))))) (q (q (q (q (q (q (q (w 0x36fa32fc3411709 0x197c1a0811d04c2 0x2e163088d2e84c3 0xb5a634c341173d) (w 0x9a41f24c7d8c5e 0x47432f826118d2 0x139c48442618682 0xdfc52d426989d6)) (q (w 0x743ea43e5860e 0x296e40d80190026 0x1a3a101c2030b85 0xb043274cc18ade) (w 0x1e9c3eb4cef856e 0x193c14b86248faf 0x26d45b44cf18c92 0x33d667a83d0936b))) (q (q (w 0xd926a5c3bf060e 0x6a40d582d3055a 0x3312169c1bd13da 0x14aa1b2c11110a2) (w 0x14aa4f6c06100ca 0x281a662c05700b6 0x17542e984970c2a 0x106c6f64d65800a)) (q (w 0x19cc2c386969b17 0x161c2c48a069b4b 0x1d3c1e84dcf800a 0x13cc0094dd78fde) (w 0x123c2d44ded89f2 0x145bc4e098b5a 0x2dc60028b7096f3 0x2fc23f0c0050fc1)))) (q (q (q (w 0x143584bf1800a 0x1ad600286b48d63 0x1ada35fc0050d7d 0x1435e46b7800a) (w 0x1c5600287148d7b 0x1c4238bc0050e2d 0x1435d4711800a 0x1b6600286d88d77)) (q (w 0x31e213dc00504f5 0x145034c79800a 0x327e0028c9e940f 0x31d262cc00518b1) (w 0x140054c75800a 0x2fce0028bf28017 0x381268ec0051a39 0x147074e05800a))) (q (q (w 0x1f7e00287de9c1f 0x38a270ec0051c39 0x13545034005800a 0x38c633088a29c53) (w 0x38ce50384090ba1 0x38d6083811311f1 0x81c38cc7190f1d 0x38de35e8714840f)) (q (w 0x228a71cc4330be1 0x9da71dc911042e 0x2082720c5fd014e 0x1ff2723c90d09ce) (w 0x18c45ea4cab9956 0x1ac43664e498b96 0x1bfa043c0870d9b 0x193a725c2210d7a))))) (q (q (q (q (w 0x160c34e4e4d89ca 0x4c00c87d09c9f 0x11d2728c921003a 0xee464f4e538d7e) (w 0x337a64fc3d307b2 0x196c2f74cdf83a2 0x1cec51783391cab 0xf147158a909caf)) (q (w 0xc7a715c2450c7a 0x7fc2e44e59842e 0xac415781ae9cb7 0x504662815e855f) (w 0x1c3c3c685509cbb 0x1e36221852a8e1f 0xc6c18e802d1c95 0x397e1a08d3c9c97))) (q (q (w 0xec2730c4b30c91 0x1dca143c27d050e 0x1702731c5810afa 0x145a253c4a7093e) (w 0x1fda732c41b0236 0x1a6412b8e678e0a 0x39a63368631047e 0x39ae1838133066d)) (q (w 0x59a736c60b0d15 0x2a42737c16501d6 0x4dc7294e71847e 0x19b44b64e73826a) (w 0x363e3058d8e9ceb 0x328251dc6311475 0x17dc2f24e778cc2 0x2d7c10789071cf3)))) (q (q (q (w 0x24e273dc60b04ae 0x95c10785e50cc6 0xb6411f88ab0c16 0x39da73ec8ab1256) (w 0x24f472886311c8a 0x25fc49c86a30d4e 0x120c23e8e7d0e02 0x363a73ec935090e)) (q (w 0x18645034e7f8bee 0xce43988e7a9d03 0x230c099823f060e 0x11f41a783431c2a) (w 0x19aa398c4870906 0x10bc5bc4e7b8bee 0x24543988e7b120e 0x23c430082d90cc2))) (q (q (w 0x24d449c8e7d1156 0x196c2ef47319256 0x37c63058df09d07 0x1394742ca6b0f95) (w 0x39fc4834e879c9a 0x11f472885831d0e 0x37c429f84870906 0x39dc30586890c62)) (q (w 0x11f416c8731127a 0x39f449a84870906 0x1ae2398c92b1272 0x39c418d83c3053e) (w 0x28bc4ad8a19060e 0x1c0c3d385d30e02 0x39da73ec5cb042e 0x39fe23e8483090e)))))) (q (q (q (q (q (w 0x1a8c49a8b7b1279 0x272e4e5866a9d13 0xa2449e8b6d1cd9 0x2db45bd893496db) (w 0xb64455823f1d12 0x26246304e898e62 0x3a26744893898c3 0x95a745c11b18cd)) (q (w 0x3a3610b823f1cfa 0x1cc416c8e891186 0xd3449c47319156 0x159c4904e898e62) (w 0x241c2c18e869d1f 0x11f42b389bf1ca2 0x1a2429f84870906 0xb6433089150c16))) (q (q (w 0x1a8c49a86311d12 0x3a1e398893d1272 0x11d414c835d0e2d 0x331c2e98b931aae) (w 0x1e9c4b08a2f0a5e 0x1f0c3e08d2f057a 0x172c5bd8a3b0c22 0x13a45738a350c9e)) (q (w 0x26fc33589070bf2 0x1804243848308fa 0x3a46336863111e2 0x2454749c42f089d) (w 0x17e42f18661080e 0x4744d84e958c16 0xb6474889389d2f 0x121c241830114b6)))) (q (q (q (w 0x24d47438e8908fa 0x160c73b4e898e62 0x1a9c72884eb146a 0x18c4243848308fa) (w 0x3a1c74489351272 0xb64398830114b6 0x120e243848308fa 0x1492398c13313f9)) (q (w 0x1ec12d4a5b8266 0x24f46e4885c9cef 0x3a26308864a9d0f 0x3632748c20f0bc9) (w 0x178a74cc3390cba 0x182c14185e51c22 0x3a6e284876e9c23 0x2df274ec1350a41))) (q (q (w 0x15a42e04b7d80c2 0x10407684049d3f 0x75c0998cfe81db 0x369c2924cff8b06) (w 0x27542f24ea18b06 0x182c14682891256 0xdfc1be8e8693ab 0xcea743c36d0c16)) (q (w 0xa7c2e94ea38a3a 0x139474a429f8532 0x3a961628a069d2b 0x3a9e1b7837b0e2d) (w 0x25644bf894f1289 0x3aae4e483d09d53 0x1a8449a8a3b1279 0x352c0998e7e9d5b))))) (q (q (q (q (w 0x236416c88c31d0e 0x3ab44904eaf8906 0x19ac330891519fe 0xefc757834713aa) (w 0x120c49c88d905b2 0x1a1c0cf83b29d5b 0x269413181670652 0xa341418869023a)) (q (w 0x67e1a8866b0906 0x19b464b85891c39 0x98e18388f10c02 0x24d449086311c9d) (w 0x2584131893d0d42 0x4d409b897f1432 0xf446a587450e8e 0xefc0cf88c31d0e))) (q (q (w 0x236416c8661122a 0x20f41a8866b0906 0xc0a0cfc9391d5a 0x98e14484830506) (w 0x1afc3b0419f833e 0x10bc5b942838872 0x21636680848513 0xa3621b81371745)) (q (w 0x2172181c1d707ad 0x1bf43884115822a 0xcd2241c21f0873 0x1a846f846cd98b6) (w 0x192c4908611127a 0x177c51787c11c9a 0x172c2fe890705b2 0x24d431885f91256)))) (q (q (q (w 0x67e73f819f04c6 0x24e2131c08104b9 0x1cec751419f833e 0x256451782888dfb) (w 0x1d8631a8a068513 0x17925b9c31907b1 0x30d43924ba38c16 0x3f410b8323186b)) (q (w 0x22ac41e885d1256 0xd3c1d488c31c22 0xdb449a8b6d069a 0x230a5b6c93d1cda) (w 0xd441a488ab1ce2 0x1a742c18e7e98b7 0x25fc74789350c62 0x39b41b683d30e8a))) (q (q (w 0x23641df860b0d12 0x36e2751c93d16da 0x316c455895b05d2 0x316e46c836d06a2) (w 0x724490856f10b9 0x3a8c62d883d03ae 0x1a245b688d9077e 0x182c49a893d1cda)) (q (w 0x360451886b896db 0x20141c48377042e 0x38444958a318c22 0xd3462dc8c31156) (w 0x290c7354db98686 0xefc0eb8a439cfe 0x230c1bf8351107a 0x2db46dc88d9068e))))))) (q (q (q (q (q (q (w 0xefc5214ea3926a 0x230c1bf8351107a 0x2db46dc88d9068e 0x3cc6f14a43926a) (w 0x230c1bf8307063a 0x21747518921068e 0x36e446c8a430392 0xd4441e893516da)) (q (w 0x256c7358e7e9487 0x20f44618a430e4a 0x23641df8351068e 0x290e49a8b6d1b72) (w 0x39a4495820f1745 0x22ac174823f16f6 0x36e446c83bf1486 0x290e335893516da))) (q (q (w 0x190608e86410de9 0x2cfc4838e950849 0x144c62d847d14ce 0x293c42e81f1022e) (w 0x258453a86411186 0x245472287f50fee 0x1a8c49e84870cc2 0x24d435389210c62)) (q (w 0x360223ec83d1486 0x9bc495820f0c22 0x8fc48388ab1b1e 0x25ec19c842f046e) (w 0x1cec0cf81330a4a 0x1e143fa87a70ffa 0x24f43188e450fee 0x24d423e85830d46)))) (q (q (q (w 0x39fc52186a71242 0x24f46dc893488fb 0x11f623e8a430d46 0xdb47438b9f1185) (w 0x1ff40e8874f07a6 0xefc6fa869d10ba 0x24d4318847d11b2 0x248433089150b06)) (q (w 0x24aa243ca430d42 0x384446182e91d1a 0x121c1a883491156 0x121e49a847d11b2) (w 0x1e5c3298a2f0bbd 0x18c427285ad136a 0x20c434e46418b06 0x4cc1df8da712f6))) (q (q (w 0x24d431886f58b06 0x11f446c8487107a 0x121e52186a11242 0x39fa42ec2e5140d) (w 0xba44554487890e 0x2db6107826e94cf 0x392a1f2c23f07c9 0x39c418e833701ca)) (q (w 0x2adc5c98247060e 0x1cec336837f153e 0x1fd44b087fd0d92 0x299a62dc3bf1cea) (w 0x27565c983d113aa 0xdb41c2811514a5 0x24f449a8c5b1186 0x23c423e88d9090e))))) (q (q (q (q (w 0x258462d88c313aa 0x39d43fe87f50e9e 0x11f446c88f1077e 0x121c49e866d126a) (w 0x25ec2f58a7a822b 0x1bd42c18da71d42 0x174a4eac133077e 0x28ec17488ab16da)) (q (w 0x1e9c0cf85cb0c22 0x294e336896d0fea 0x230c455822b1745 0x294c62d823f1256) (w 0x1ff439d833b046e 0xefc099893512da 0x23c43368661122a 0x121c49e847d11b2))) (q (q (w 0x290c3328115107a 0x139453587b6822b 0x241c49a842f187a 0x24d223ec583137e) (w 0xc6c3928a2f17ee 0xc1c23e88ab042e 0x1394535447d9d1e 0x17cc49087b70b06)) (q (w 0x8fc318842f1be2 0x17dc4558935120e 0x1a2429f81150bf2 0x11f449544878c16) (w 0x230c3308915090e 0x1a241d1836d0a7e 0x11f630586a31cda 0x1ecc6c0824f0bdd)))) (q (q (q (w 0x1ea4684424f8f4e 0x1f8c3f487eb145e 0xedc73a44878b96 0x22aa521c3ed107b) (w 0x1ecc4838c010bfa 0x2da46ba87f709ca 0x160c49a86110c62 0x19b43308915022a)) (q (w 0x35ea529c47d127a 0x299e0cf89df06da 0x369414884d71c1d 0x3604324864b1cea) (w 0x1e9c3e087f9198e 0x2b4c3d88a2f0f6a 0x8fc45589bf120e 0x24d4308863114ce))) (q (q (w 0x24542e58a531242 0x23c430086630cc2 0x248623e893d022a 0x206c73a81e91ba9) (w 0x2de43da82eb0ff2 0x18c411f842f0be6 0x23c43008661122a 0x22ac23e893d033e)) (q (w 0x17dc48389350bf2 0x67e08a89211256 0x1ecc4a286590bbd 0x160c72287f70f0a) (w 0x454331819e88fb 0xedc6688a7a833f 0xdb41bb83ed0e2a 0x24862c185a69037)))))) (q (q (q (q (q (w 0x1edc3cf8e8f09ca 0x39fc318853f15a6 0x17e4495860b0d12 0x45449a85fd120e) (w 0x192c1e7896c8c17 0x25843e087f91726 0x18443d88a2f0f6a 0x39fa1e7c66d0c62)) (q (w 0x24f431883cf15a6 0x241c0cf88d90c16 0x17e449589350bfa 0x2b8c227460b822a) (w 0x45c2bc4a538ba2 0x182a533c50f0a26 0x182e08a88ab0cc6 0xf62455c11702c1))) (q (q (w 0x9342ff49c5938a 0x18543098a0694d7 0x2db65b086e095c7 0x20c2582cb0507b1) (w 0x325c418c97712f6 0x2da24bbc3bf0266 0xdb41e84a7394e6 0x24f45f7874f1747)) (q (w 0x2fdc51d88c30f72 0x45433183bf1d1a 0x67c46c893505d2 0x177a461c92b0c16) (w 0x29cc3fb86590f66 0x24ae217863116d2 0x24f43a78ba31cd9 0x10bc2f98b790f72)))) (q (q (q (w 0x198448a83bf047e 0x17dc48386310cc6 0x45447886011186 0x67c46c893505d2) (w 0x85c18d419f8c16 0x454333819e8c03 0x67e1df8d02822b 0x2e4a305cac11559)) (q (w 0x399c5af48c39bae 0xba41df823f1cea 0x39d44ee83d091b3 0x241e02f844291e3) (w 0x24562e582171c5d 0x17a249ac0f71a39 0x2fcc388493d841e 0x2b061b6831c94e7))) (q (q (w 0x6ba52dc58314b5 0x3dc7294ba387c6 0x35ee184831a9a13 0x1a5e2c2863b0d2d) (w 0x1eea6c7c569168d 0x12542d747bb8d76 0x32526dcc4db08ae 0x13ec2e04dd58776)) (q (w 0x19bc297867c9baf 0x16b42a08bf89be3 0x4c435f4e118b52 0xddc33f4e2f825a) (w 0x39a65038e678ce2 0x2da2736c1ed07e5 0xb941e84e7f8cda 0xa5c3244e878706))))) (q (q (q (q (w 0x75c6f34e8f8c9e 0x2bfe2a58afe9bcf 0x4cc02580491d31 0x19f424786488097) (w 0xf041dd87149d2b 0x45608a89389d33 0x59a49ccb8312d9 0x4845954ea1806e)) (q (w 0x3ab601e81ae9d47 0x2da4757c6530bdd 0x8fc1444eb18c62 0x3ad608b89b09d67) (w 0x1ada270c54709c1 0x1b6c0814eb7826e 0x91c14641038d62 0xaf416285ee851b))) (q (q (w 0x1b6e27285a6858b 0x2f1a75cc1f11155 0x7941f64ebb83b2 0x1c6c10987149d7b) (w 0x12f4259864e9d7f 0x3b0609b86be8967 0x19fa761c61d0cfd 0x19244994ec58ce2)) (q (w 0x96462b825a9d8f 0x3b260b881b898af 0xe461c8827b0e81 0x1d061bd821b0645) (w 0x33ca761c3831d85 0x2443ca4ecb89ea 0x3b161b98ec49d9b 0xc8a643c025190d)))) (q (q (q (w 0x1a72767c21106f6 0x8444b54ed18c72 0x19a4b5c217060e 0xd7434d4ed38172) (w 0xb743884ed58cea 0xddc6bd4ed785c6 0x2de16180b69af7 0x962161c6570cf9)) (q (w 0xec1544ed9808e 0xe1c19142a98bd2 0xa941f645e98422 0x3b7611f85f29db7) (w 0x8c260ec1351839 0x4541474edf8c52 0x267608a899c851f 0x1b02561c1151585))) (q (q (w 0x4541ce46c1822a 0x29fe08a8a7e873b 0xe9254dc1151535 0x4544ab43a5822a) (w 0x2f4e08a8bd292af 0xe6a5ecc11517b1 0x4545b1439b822a 0x4e08a801296c7)) (q (w 0x6217cc11505f1 0x45400e4019822a 0x332e08a8cca803b 0x326a5bac11516e9) (w 0x4541ca4c9b822a 0x386e08a8e1a872b 0x385a4f4c11513d1 0x4546f64e17822a)))))))))) (q (q (q (q (q (q (w 0x45608a82d29bdb 0x1e52169c3310f9d 0x7b441b47cf8272 0x7fc42b4ee183ca) (w 0x4c3e94ee383e2 0x3b9e17486509dcb 0x18aa1c7c6bb071d 0xabe34784ab055e)) (q (w 0x4c255c01d0f29 0x18ae27a84ef1c2e 0x217a157c2af035d 0x2002774c8db03be) (w 0x309661281e903be 0x3bae0ef81ed10ad 0x3b9600e80191dc9 0x3bb64ce89e907d9))) (q (q (w 0x3bbe009801d0ef1 0x702778c9e907e9 0x388e09e80c31c46 0xc6a779c37f0d05) (w 0x642554ef58cae 0xdec38a44ab8026 0xe144244ef786de 0x3bee77a86809df3)) (q (w 0x175277ec1d31001 0x79c42b4eff8b96 0x78c4004f0183b6 0x2840b34f0383b6) (w 0x3c1e0b8828e9e0b 0xe740d781ab015e 0x4560b781149e13 0x3c2e1bd821b0635)))) (q (q (q (w 0x193a777c0191ddd 0x5c47764f0d8c6a 0x2ca787c1ab1ddb 0x69c1f684a90602) (w 0x2ce776899d1e1e 0x267208ac1390229 0x66c1fb84a985f6 0xe5c4f48bd28337)) (q (w 0x18e434c4eed874e 0x45600d81149e1f 0xc6a788c65312d9 0x123c2274f13853a) (w 0x3c5e17a83a49e2b 0x356a78ccad90c9d 0x2d542f94f1b89d6 0x1ed43fd8eb09e3b))) (q (q (w 0x2e4a78fc7870f12 0x4f447c4f219316 0x2ca792c1391e47 0x2ce1d0811f097e) (w 0x1fca08fc55d0fe5 0x363225fc4f309f2 0x4cc0a84d739ae6 0x3ca62ca87f29e4f)) (q (w 0x2e0a795c0df103d 0xb2c0e04b838c62 0x3cbe0fa83ec9e5b 0x3cc6047813d1335) (w 0x1e5256acad51671 0x1dea799c09b011e 0x4f44dc4f358272 0x1a2424f8e0a9e6f))))) (q (q (q (q (w 0x1d3c3e64e0b91de 0x13943088a529e73 0x3cee148864a94a7 0x2fa616c820f17d1) (w 0x19d41868d311929 0x136421a8b289a63 0x10544074f3d8b02 0x17f419385e70bca)) (q (w 0x9142f74f3f8456 0x185c7404f418c6a 0x3d0e35089be9d03 0x9d27a2c1390fa5) (w 0x3ce41eb487590ea 0x2cc473787d29e8f 0x2bcc0aa4f4983e6 0x3d3603e82ed1e97))) (q (q (w 0x5527a7c2df07ad 0x74c7a64cbb9976 0x1ed43fd869e9e9b 0x18ec28f87870f12) (w 0x47a34fc4350b12 0x3a0c19b411f8ada 0x1e2c3c3873b0f6a 0x10f400c4f51979e)) (q (w 0x156c2b58ee49ea7 0x3d5e09c87a09eab 0x1f3a7acc06f02a5 0x130c22247cf827a) (w 0x30f27adc46b08de 0x10d46b84f5d885e 0x35fc5e04f5f8b12 0x3d8e1078d809ec3)))) (q (q (q (w 0x9cc7b2c2c90495 0xb643274f6784ee 0x2d846be4f6989a6 0x18826bec631085e) (w 0x2cf44a246218f76 0x194c39e47bb89ca 0x1cf6495842f128a 0x25160ea84eb0b5d)) (q (w 0x2cf6550898114ed 0x26fa0d4c1730351 0x8341374f6b86a2 0x83c1904f6d8416) (w 0x20e47b589029edf 0x10dc21a8e529ee3 0x3dd6275864e9ee7 0x3dde0ec82ed07ad))) (q (q (w 0x19227bcc0c101bd 0x8143fa47678ece 0xbf417b828e840b 0x1a942c189249ef7) (w 0x74c2764f7d91ba 0x353e1768d4e9eff 0xe9c1cb899d1de1 0xf520cdc1e50336)) (q (w 0xa641c843d585da 0x7645624ef186ba 0x13ac1768f19158b 0x4e409e87909e33) (w 0x16de17685b69f03 0x54239ec6310e79 0x283c2f34f838dc2 0xe761ce868c941f)))))) (q (q (w 0x2b0c254c4a907e1 0x12a41fb4f8583be 0x112a254c1ed1dda 0x8544b54eed945e) (w 0x3e1e16c825712d7 0x147a55acab50a41 0xec0d34f898f12 0x1e943858eec8077)) (q (w 0x172c10b85d30f5a 0x1f1c7264eed860e 0x1b2e0ea86ca9f17 0x34527c6c1d51c79) (w 0x364a68ac6a30686 0x2e244bc8d2d1eaa 0x1f827aac1ed0d46 0x7e18bd2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759802112935745219127364654724322785640452),(4,1044961021658767556),(5,19949194611137382822494212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(29,56825601668094157741260933),(33,1049450876786745509),(37,12618969110132251762695),(42,67103094448295342832271508),(66,178283313818643190094904737796),(67,178283314408939000453610389508),(89,477900472430341611144162287764),(91,1216014784571498502),(98,67102983767830900373586054),(109,62870636581021727692275848),(116,126033542186047456325828627),(118,7342691439533838475398),(120,118207835963539),(129,19948309149407446254534660),(134,118209647976595),(138,67103500276666613709832339),(140,6789217058628868120709),(143,1117016417478754461),(180,67),(196,703177750596666467320108105748),(200,2398355985747843219478),(205,77380587377133458709299353),(207,292760366809874440),(212,8117553768722064375948),(256,7416352313939464470676),(257,1153045214430617760),(258,1724932539460239410),(259,2515281262251981717995589676318748),(260,945892588104166460805685567520),(271,10773132750418941878276),(272,10773348923201055662084),(273,10773348927599370608644),(280,810742502202318980),(281,1026915284316102788),(282,1026919682631049348),(293,11678310534),(295,1042471547653755157064297357353),(297,8412530502476195242009),(298,1044945627622998087),(304,1008912431551160473),(305,10920801280799883427865),(308,109957673000977),(317,1806001728584532012),(320,1544801748974714930),(321,212949263467218831024366600196),(323,864795044384989340),(324,1860038328989589542),(326,196835533316103),(327,102266259734690),(335,1603336999258267693),(340,8707894634869796700301),(343,76472970796818189708927124),(351,170427658133519),(353,1711436585126035507),(354,196819158556719),(355,129359121261711106125381646),(359,68009752131199995640807559),(361,15237560097920202039335),(380,869296994543485073),(385,11806353092076257017881),(414,26297162157932335048474646),(433,126035017979635242799349786),(434,900821092691943571),(436,981889732597473426),(437,104466222637203),(455,262462633392378466706752110620),(456,307041168638452088749129302044),(458,9445602261633315610769),(461,1139514621721690274),(462,9445872497402972487837),(466,869298643609600157),(469,37783433377471237355864141),(485,8191219155523746316430),(487,1616860993286873153),(490,34155622684767196247490577),(498,563003284097769513),(508,9187347829757370876052),(512,1712333),(513,887298196832829572),(514,896305396087570564),(519,1459208065542299652),(520,1459221259950268420),(523,1044947826981871749),(530,1026932878649892996),(540,1319612968828518444),(545,113263121064070),(546,117661570228358),(549,886454532365464780546823716868),(552,15906668685),(553,12101519016052702380037),(570,15053020595190753755202),(572,923326993851793540),(574,563010433071112265),(575,932334193106534532),(577,262460819671553603842240454660),(578,986377388634980484),(579,14056927951404959309865),(580,119860593524899),(582,4612235513113841639501),(592,1679508),(594,108313439240333),(595,1067476821644779680),(596,77380587521253595594170530),(597,1135026966690889852),(601,1657386791655301168),(602,196819158704207),(605,1860048774350102601),(607,1117016417277452433),(608,128452427041132916653998094),(624,12987070831176427241489),(641,123159329702032),(642,1117003217700716560),(645,11363649242107861958661),(669,1153045214363123867),(689,139103120875677),(717,1008928926440472731),(729,1139534415749677217),(731,4169356013962476527624),(747,30528992813381748808515604),(750,77380587629359778128920757),(751,1612349146315546697),(756,11363433064927097757716),(768,11363649245956354228265),(771,195720251220004),(773,279803768724151286813908172808),(774,1958062),(784,277331515939669825596911108140),(785,307042983687519092713074475052),(786,307042076661112988414421516332),(789,9298172442926567202940),(790,138554371571884),(799,1958094),(800,508960090045882400),(802,1603350194404761668),(815,106115020128409),(827,262470492037476336092465086468),(843,210014908981327),(847,47834259382334),(856,1751936540138848260),(857,3481897),(858,1769950938648330244),(859,1787965337157812228),(860,13208323652227797712937),(861,1751958533056086060),(862,1823994134176776196),(863,1842008532686258180),(864,9298280535363058737288),(865,15385147558008749203476),(866,436896997308899369),(867,1605725),(868,3547445),(869,10330613552982870114321),(870,1612459095599071270),(871,3350793),(872,3350797),(873,3318031),(874,3481873),(875,3547409),(876,1769972931565568044),(877,12987016787982040137801),(878,3252501),(882,3449113),(884,3514649),(885,3547417),(886,3219739),(887,3318043),(888,3350811),(889,3416349),(890,495449291163705369),(891,3514653),(892,3547421),(894,15975308257630592942118),(898,3449129),(899,1337586683192983560),(901,3547433),(902,128452426897000134244352014),(903,262472305979671133941301526556),(904,1783483730447679532),(905,14499618272979467206722),(906,1819512527466643500),(907,1842030525603495980),(908,12876304794493026664514),(909,14942340130748496445506),(913,3350833),(915,15906480324),(916,3121461),(919,14056905428455328612372),(920,1860038328989302809),(922,3449143),(925,3547447),(926,508958440778514505),(927,1802261),(928,11363649248705133256724),(929,10330307299411780313096),(935,3547457),(936,3252549),(937,20771479608898340437291402634765606944),(938,3252551),(939,7121204408760111628421),(940,3318085),(943,3318109),(944,2292187139941215097370564656316460),(947,1481746407194722384),(948,3481929),(949,2941257),(951,1878068121400131634),(952,1896082519909613618),(953,14610298737421724516418),(954,1333088032106160135),(955,13577312605486631624745),(956,756685010740740136),(957,1026900988382969956),(958,900800198816596040),(960,29319919527919614859411478),(962,3449175),(964,3514711),(966,8191322755910046236806),(968,864771401797632064),(969,12950091770787864870978),(970,1134987379439861884),(975,3514721),(976,80273342496880),(979,3416421),(980,3449189),(981,3481957),(983,2941225),(985,3449191),(986,3481959),(989,34155733495852522185310281),(990,2271899778577775274351287710793772),(991,963850593599782998),(995,3481969),(996,684627416702812184),(999,1134991228871409788),(1000,1008886589873487968),(1001,810728206269186100),(1002,657604719426961424),(1003,126041880375618785197236244),(1004,13134568224770857803817),(1005,15385039458423552778281),(1006,1134992872366907445),(1007,51177427936563469212387987540404125700),(1008,51177427936563469212387985891740778502),(1010,1715933587817988144),(1011,68916188137913341705371796),(1016,3137893),(1017,136354073264332),(1025,1333140808999944228),(1026,4612194980714644938793),(1030,1153058409375342745),(1031,138554371571901),(1037,9692973127868564347060493724656994452755583494132507901001766),(1042,197370525392990),(1047,170981440864318),(1048,1724930340168384534),(1054,210019539722353),(1058,15053034108739421585474),(1064,1031425481885687956),(1070,18777495598732707710884520403124232238),(1074,1031423831812808851),(1076,136901345706137),(1078,905324692319305875),(1080,9445872506752445677772),(1082,574473093789347041394067308676),(1083,1139547607875887252),(1085,4612235510912603635741),(1087,77379665039929774036516880),(1089,9445602261634590310416),(1091,9150490364358582894632),(1093,1603336997244936233),(1094,14942159953224739758086),(1096,140754468380829),(1098,170427658084374),(1103,756688860038086696),(1109,828750302903738518),(1115,111225787599526599590420497),(1121,309521886228262374873621823536),(1126,900818887359651892),(1132,4612194965321817595929),(1137,12080504884),(1139,101167217844357),(1141,810733703222796349),(1143,1153060608130384076),(1144,4612194960923569913904),(1146,140754468765916),(1148,136349240836228),(1150,366468034729754582889110405137),(1155,113263121064079),(1162,13134644792563807461417),(1168,1585320401323090000),(1173,549501283255115849),(1178,421967748591690495735579832242329492824068),(1180,14094924823110485590078),(1182,129757741613093),(1186,12987016787981905371153),(1187,1540284404713799759),(1188,9335169523751355654197),(1189,2892057),(1190,210015110283326),(1191,210013029818430),(1192,34156213174253781957345348),(1193,1265563178176659478),(1194,28412966809682178847457288),(1195,9445602263833815302289),(1196,3383639),(1197,3383607),(1198,2287567419519688425480),(1199,2287634973514098982932),(1200,3416445),(1201,3121505),(1202,1878069772278267964),(1203,37783433354953239218593817),(1204,37783433323428041827393568),(1205,6287809440369762416709180925820934),(1206,210014909112382),(1207,4058720597062372016160),(1208,1265563178176757782),(1209,170432557203478),(1210,194070111043606),(1211,563001636306821145),(1212,1013432525396541492),(1213,1540282755446104086),(1214,170428463489046),(1215,3383679),(1216,3137917),(1217,84122774044758),(1218,1013428127551529110),(1219,13490094213),(1220,13490364549),(1221,3121521),(1222,37783433377478385121067088),(1223,11363464594523139842073),(1224,11363568183911840456729),(1225,101715093749800),(1226,1157564209166024768),(1227,1157562001754161216),(1228,1134995625105686592),(1229,1013411081497002120),(1230,106115691282594),(1231,869295893421146248),(1232,196819964174406),(1233,869287647083937928),(1234,14765432985),(1235,136350247157824),(1236,3121473),(1237,29319919527919614859722784),(1238,9445854489600122683432),(1239,1153058409375342761),(1240,7416419872882147139732),(1241,4501501003276764282912),(1242,4501514514075646296096),(1243,101715093651496),(1244,55616233081574214498517032),(1245,37783433305411992103944221),(1246,1400652473018236948),(1247,1153058407294894249),(1248,1044961021121839240),(1249,1062975419631304873),(1250,29319919527907518755242016),(1251,1445708813008764960),(1252,2629941),(1253,9445854463213723517081),(1254,101709120864280),(1255,14094852763866106617878),(1256,1139547609687924917),(1257,15101173961),(1258,549492486692151321),(1259,122060220735623),(1260,210014908956737),(1261,1153058407294869673),(1262,3137857),(1263,563012082606768166),(1264,2629943),(1265,7010469897823791005838),(1266,833251703238492188),(1267,84122639171612),(1268,869296994543542434),(1269,120960038019220),(1270,122060220457095),(1271,14020088513049064480837),(1272,139102986403949),(1273,756688860037414952),(1274,1724940787072729168),(1275,3023207),(1276,136349710721076),(1277,292761466791313440),(1278,1860038328989302806),(1279,1134991228737126452),(1280,79169199677481),(1281,1607847196626649136),(1282,84122639663156),(1283,262470492037476332793191841836),(1284,136902620135496),(1285,103366442524819),(1286,896315842521899142),(1287,70126147051766641015070889),(1288,1391671665264181284),(1289,9445746396615218036881),(1290,16979828884),(1291,1044947826982305928),(1292,3416373),(1293,1265544484197122068),(1294,120959433678995),(1295,112713432014995),(1296,1724914395571945504),(1297,6641553030194527731764),(1298,7895931627206777421888),(1299,1044936279962443912),(1300,8301741982433502462088),(1301,905307647808536721),(1302,123709488152726),(1303,3383655),(1304,563012082606710825),(1305,210013231210558),(1306,4612194985664729186352),(1307,4169459608299785142320),(1308,125908846977172),(1309,563012082606784560),(1310,14765236377),(1311,14094852755069543628822),(1312,703187724824897537175839735820),(1313,945844527621631466694599745649),(1314,227052506890262),(1315,37783433305389451108917273),(1316,4612172462718655627300),(1317,1391681012522254396),(1318,37783433282875301464145940),(1319,1711436584387518493),(1320,112713432014996),(1321,309519165702432890982991708228),(1322,106389051217826614903808017),(1323,1711489367120257146),(1324,4612235516961863745596),(1325,1540284404713701401),(1326,170428664791078),(1327,1855518784765788192),(1328,292766964483670048),(1329,1153058409375244441),(1330,2531625),(1331,9298167939326604247193),(1332,2629929),(1333,128108407095337),(1334,67707742001203571661652110),(1335,127558718398628),(1336,37783433305389451108974621),(1337,262463237744553761984097738756),(1338,3449161),(1339,1720443783642538049),(1340,3137847),(1341,549490835746865190),(1342,1540278906215669779),(1343,1135034664815788228),(1344,1337631219118637104),(1345,37783433305411993916112928),(1346,37783433305410893599178784),(1347,169328817643556),(1348,11990861078954968186946),(1349,1612459098283425830),(1350,1139538264443166916),(1351,175926222913568),(1352,170428463489062),(1353,1612459094189662246),(1354,4501442454832206561312),(1355,2695479),(1356,1724931989905834064),(1357,869298644079460514),(1358,10920927384338698674214),(1359,170428664815654),(1360,208915598639164),(1361,1387199404939059250),(1362,37782916796576829731733536),(1363,1589806406750928928),(1364,19647332235247982129479712),(1365,19647332235247982129446932),(1366,12987016787981905764384),(1367,1544788004811014176),(1368,37783433354935644885319712),(1369,37783433354935644281241632),(1370,3468379744108309430294),(1371,14020088513050473668653),(1372,3121433),(1373,3514697),(1374,24181209932205710035435528),(1375,563012080325107765),(1376,1387212592636117012),(1377,9445602261634255175837),(1378,12987016787982039916561),(1379,1950085029682266120),(1380,238048428572710),(1381,12101573072442572193800),(1382,99136086609449551411879961),(1383,29319845686892426971840520),(1384,12101573072442572193860),(1385,1612349146516873289),(1386,940942028867029695485570678852),(1387,563012083076808752),(1388,3023201),(1389,34156139337732941200752657),(1390,34155733486834876428845064),(1391,122060556427421),(1392,2531609),(1393,2292182188181463838263381710028846),(1394,89464680070542517336350758),(1395,1026940575633997924),(1396,1481701871268839432),(1397,71333560125763489279221905),(1398,1481701871268823048),(1399,227055459901462),(1400,900799097895395409),(1401,1265547233580154912),(1402,756683907134595081),(1403,279803768023161506162335227924),(1404,29319845686869884097691656),(1405,864776896871931929),(1406,210013029646387),(1407,12987070831177568067609),(1408,3210102802481169088534),(1409,12987016787982039588881),(1410,19647258394216945212882952),(1411,19647332181193240051105812),(1412,1121502422705283220),(1413,210014103650355),(1414,10330505461644010881029),(1415,170427859386390),(1416,761877),(1417,106389641590200916993515552),(1418,127558718095493),(1419,1540278906014556182),(1420,1445673074249875464),(1421,563000535318757408),(1422,10330415389651463372805),(1423,10920927384338228887560),(1424,8117414157133615890579),(1425,62870636653085369849487502),(1426,1711436584052031539),(1427,15790975927630359339028),(1428,29319919505397767626555414),(1429,125908846542981),(1430,963862685744357416),(1431,86321730322579),(1432,7416419867934143488133),(1433,8117553784115428565140),(1434,1153058409375146137),(1435,999887088206897294),(1436,14020088513050473963612),(1437,14020088513050473570349),(1438,4612122918174616723516),(1439,9187383865151929393300),(1440,8191075030989150511246),(1441,11806208974137992675345),(1442,2398355979149968146454),(1443,1013430876867526816),(1444,127558718431396),(1445,14765162565),(1446,1391679912071176228),(1447,8302025743298712887456),(1448,1661854653530554376),(1449,11806479192864883712025),(1450,3137895),(1451,1603340847750209572),(1452,106389641527147772022104089),(1453,1337586683192967176),(1454,22064667280066536146149396),(1455,10920801280799883444249),(1456,1860047125082587158),(1457,633883637795502616463772221585),(1458,16980385988),(1459,12101573059248230899720),(1460,210014909112414),(1461,1607853794636169276),(1462,1265571974269681686),(1463,12617996332616565071891),(1464,4095582550115855319084),(1465,96716463884617087231197205),(1466,9445602261634590720145),(1467,4169459615997574381606),(1468,309519165886850777280309231657),(1469,563012082606669862),(1470,828754151395762311),(1471,828761847977156741),(1472,1607847196761096240),(1473,196820836687942),(1474,563012082607030352),(1475,9445746396615486808224),(1476,9445872500153832251552),(1477,140754467790909),(1478,1153045213624926303),(1479,62871706577752443885592712),(1480,9445746396066401747101),(1481,14020088513050473963580),(1482,1153045214430232657),(1483,828750302635278469),(1484,9933234309),(1485,101165808427141),(1486,120956212289669),(1487,103366442524825),(1488,140754468438173),(1489,636367678234040732257176682636),(1490,140754468741308),(1491,139103321989308),(1492,104466222637213),(1493,117661166862407),(1494,13154820249),(1495,4612194984565083340848),(1496,1477288985042165768),(1497,1067447680156934276),(1498,1013430327111630998),(1499,9445602261633180622909),(1500,7674750854956036792455),(1501,9298023808193663434908),(1502,176478999003198),(1503,4169292961917285048328),(1504,196819964174374),(1505,309519165702428384634584989728),(1506,202317723697200),(1507,11806208975237504303121),(1508,1612344197774909478),(1509,684626311486185496),(1510,8781650092015966797969),(1511,1540278906820042774),(1512,1134986279256465449),(1513,77379554359465331444252834),(1514,495449841389256742),(1515,16980385940),(1516,1139516821281816738),(1517,8560221605838372503688),(1518,864770297587703849),(1519,9445872504553489531077),(1520,210015110414398),(1521,9298059818841827450941),(1522,139103321890969),(1523,13134590742770001485897),(1524,8560118005444689322021),(1525,15385147566807594008612),(1526,12101573072442572177416),(1527,9445872501801958703285),(1528,262463237744544753136515039236),(1529,1787965337627713540),(1530,7121289990348714803263),(1531,196820165500969),(1532,123314603042287727034376258),(1533,208924121587772),(1534,13577312605488041033805),(1535,10330320812410021150725),(1536,196819964174377),(1537,1711436585461653564),(1538,111230510447942460804563023),(1539,11806425149670160670752),(1540,7674777890300112208007),(1541,197365692940310),(1542,139102919516317),(1543,3023129),(1544,118208037290131),(1545,9445602263833278414911),(1546,170432557203494),(1547,4612122919274463871008),(1548,10330505461644010897415),(1549,16980222153),(1550,170430141284371),(1551,170428463259667),(1552,1585320401255530525),(1553,170429872848918),(1554,88514981232656),(1555,14765432989),(1556,16980025501),(1557,208915598762076),(1558,196819158614057),(1559,1153045214564450461),(1560,118211393142934),(1561,136354408882380),(1562,169882130620457),(1563,1711436584052031547),(1564,170430141087763),(1565,24025899075),(1566,196820165500998),(1567,981897982156210240),(1568,1396143375027191815),(1569,62871559003799854209179781),(1570,1657454962584436816),(1571,1711436584052023325),(1572,74961075566961964667256977),(1573,210014908588079),(1574,1711436585461653596),(1575,13024392145892263796744),(1576,209464549220393),(1577,136353871487108),(1578,210027525054511),(1579,732948758531360015135107252228),(1580,2804229396311583113222),(1581,563012080257998901),(1582,170427591024662),(1583,1396143375564267558),(1584,8412620622303874842777),(1585,940931148534558564588571697184),(1586,1711436584052072507),(1587,8301904129062719357064),(1588,106115490029721),(1589,13209454077727453339680),(1590,170430946590742),(1591,1459210814321369092),(1592,195720318328900),(1593,980480551227314684194674253890),(1594,168797668150216573936684183442075429158916),(1595,25636462686),(1596,63472786966907651102848931733105393708),(1597,12101424440460527869977),(1598,7010555477762455486575),(1599,14020088513049668231213),(1600,1950127362490720288),(1601,108312969494662),(1602,99516808667157),(1603,1333088032240345093),(1604,1008890439305035872),(1605,1265537886321950728),(1606,14508622630536774728974344),(1607,14764515349),(1608,120959433875613),(1609,118207567093831),(1610,210014103388219),(1611,210015110283329),(1612,8412683654554367066212),(1613,65894390187793823386845316),(1614,1044945627757215825),(1615,122113314174702019414401056),(1616,981902380337037398),(1617,544722937205041189675008729096),(1618,4501428928088392564768),(1619,1445681871416770568),(1620,19647332181198188725927944),(1621,1724914395572043808),(1622,36875705778900111823470621),(1623,19647332235236435579551764),(1624,4058707070319363227680),(1625,495451490656698409),(1626,1117010918779699332),(1627,1950076232515371016),(1628,1616818657256849416),(1629,24181209923189713613799432),(1630,1139547059999424718),(1631,162730472669192),(1632,1139540463197847709),(1633,125357748551812),(1634,122060220211335),(1635,13134644785966536564809),(1636,4612122919274463854624),(1637,8412697195593711812805),(1638,2941239),(1639,197366498344998),(1640,14942340134597927993410),(1641,14610298741271156064322),(1642,51681207738406),(1643,1044961021591625926),(1644,454902048492953608),(1645,14508622639543973983731720),(1646,9445872497403710840981),(1647,12987070831177568362525),(1648,103366442524835),(1649,1265564827913945120),(1650,29319919473846178935898120),(1651,99515802632220),(1652,7121271974300132548756),(1653,77378632022261646301397008),(1654,869295895300300828),(1655,1657386790648406055),(1656,61147003104704680988997221355635703874),(1657,119860593524848),(1658,2398355985747843350550),(1659,13614134027244725207072),(1660,8276134276315008738097187422486576),(1661,1711436585126035547),(1662,1044949476249747589),(1663,436896996973215769),(1664,13154820243),(1665,2398355979150169473032),(1666,4612194960923569815584),(1667,197366498246678),(1668,17614096554156082120614521895129235460),(1669,210015110414430),(1670,66498484090639526938181777),(1671,6493974569610130817159),(1672,103366442524829),(1673,1067478469435760772),(1674,1139547610224795829),(1675,12027664488512367419431),(1676,170428664791087),(1677,170427657928711),(1678,51509734935509093607023667548965191684),(1679,11806353092076257116189),(1680,1117012568382750917),(1681,8412683654553561759844),(1682,14020088513050138124341),(1683,828750302635163781),(1684,905324690909896837),(1685,9445746397715132653728),(1686,1153045213558153376),(1687,563012083076792400),(1688,495449840583950395),(1689,14130768977492731273276),(1690,828750302635278483),(1691,66800826099900788803485832),(1692,122609909424262),(1693,8154397739816322244744),(1694,7416419879479216906373),(1695,756688860172288040),(1696,7268773850052505419816),(1697,1540298698834763798),(1698,1603411766250586180),(1699,210564866080828),(1700,4612122919272450531357),(1701,292766964685078550),(1702,7342560826347343609896),(1703,13577312604388260847633),(1704,55616786528941771397931048),(1705,828750302635163783),(1706,101165338599559),(1707,1612350795582922825),(1708,210014304976958),(1709,34156213124709237045723168),(1710,15369732297),(1711,828750302635262087),(1712,37178048044889095121666070),(1713,309514329740872988338164072470),(1714,484580867991042345405566264820243863289892),(1715,8412544059460069523588),(1716,1139536614571606189),(1717,202867277873190),(1718,141304224260244),(1719,1657421977235603564),(1720,4058725100662469214230),(1721,3615953696699328020505),(1722,549501284194697296),(1723,1802309),(1724,4169356013961335742481),(1725,1387177408666705956),(1726,4169356017811304136712),(1727,197370525368382),(1728,195720318328868),(1729,29319919527921814218211350),(1730,4612122917624860639254),(1731,37783101264009320020279328),(1732,114859759342597481028755488),(1733,936859236700397701),(1734,1540278906820018201),(1735,1013428127618302109),(1736,4612194980714980483113),(1737,9187491980684071280800),(1738,1802373),(1739,9187491980684071280793),(1740,12986944727638283100185),(1741,1261128844090482710),(1742,10330415389651731947542),(1743,10330613566177009647636),(1744,8228180212511533465736),(1745,1121523865665151129),(1746,210014103625815),(1747,1544788004341030934),(1748,13577312605486161862673),(1749,1153045214564941977),(1750,197366699671590),(1751,120959769223301),(1752,64987400661665223802036359),(1753,828746454143139973),(1754,1013431976714698897),(1755,125907571515539),(1756,106397573627091220791820296),(1757,9445872506202152771741),(1758,869295893421146260),(1759,869295893421129864),(1760,7416419872881677353108),(1761,169328817643540),(1762,887310291930628229),(1763,15369576596),(1764,139104060145821),(1765,1013431975909367965),(1766,1387190602873348146),(1767,262472003526792244406432153644),(1768,7416419872882147139734),(1769,16980385925),(1770,210014103412795),(1771,8302034753246343725201),(1772,1139547609687924924),(1773,139104932602013),(1774,170428664791062),(1775,9445746397715132317841),(1776,123708817047700),(1777,15100780692),(1778,13154459781),(1779,96718677692073663508422681),(1780,122060220784775),(1781,170428664815638),(1782,1013429776952729733),(1783,1153058409173942441),(1784,1711436585126060123),(1785,1153045214430625999),(1786,16979828889),(1787,10330505461644010897425),(1788,11363757328498918924308),(1789,14698111124),(1790,11806208975238779346969),(1791,123709488177287),(1792,1013430876397756576),(1793,12618969113984703447062),(1794,51509734935511209227198982651962769412),(1795,9445746396615486775456),(1796,1585320401457225760),(1797,9445872501804442026137),(1798,1396163717603172377),(1799,32039854985043497655459884),(1800,8276094665860639745236720700375072),(1801,4612181467719021592608),(1802,981897982155882520),(1803,1013429776953188487),(1804,1860038328989499417),(1805,9445872497404113436834),(1806,34714098371530974360876913147404806476809793323014),(1807,121509860581488),(1808,6789194545579406041221),(1809,549711271537550547573542109319),(1810,13154590867),(1811,14020088513049064284205),(1812,17614238560735380151456110419145769004),(1813,8187715631),(1814,14094852756718811095062),(1815,15089828501747556081668),(1816,136900472651816),(1817,3969679664935280474793129573946818688950059052),(1818,1116979029519540358),(1819,262463237744553761983627837444),(1820,1612342547567656967),(1821,8412679160296561352741),(1822,10330361346455935025169),(1823,1139516820946329753),(1824,75263048690887397167366297),(1825,170982246301761),(1826,1720443784515035223),(1827,9298059812248247607377),(1828,508962289538809894),(1829,51177306242105847302383458256748167174),(1830,13577312605487772540976),(1831,1720435537305329726),(1832,1008926177124515936),(1833,262470492037476332790507159556),(1834,196819963764774),(1835,1950285695184846870),(1836,11363649242107862130708),(1837,9445746396615688069273),(1838,8191322730618124664967),(1839,7416460411875863240837),(1840,13577312605488510918735),(1841,119687567288493311217205314),(1842,120959769190533),(1843,1711436585125765173),(1844,517249969098023311461261407400700556984364),(1845,1396163717401845785),(1846,9445746381771073093808),(1847,828750302635253896),(1848,170428463489065),(1849,262470492369526738817313333252),(1850,210015110438974),(1851,10920688686960707051537),(1852,1121526064956907684),(1853,1153058409174081720),(1854,163284255154217),(1855,210015110439006),(1856,2535581007852476998544656895000622),(1857,1612349145577234483),(1858,1661881595122647120),(1859,11806479219254303899693),(1860,13577366650333441073200),(1861,8301904129062719258757),(1862,55528894365737),(1863,1657386792661942317),(1864,129757943210021),(1865,1477228511902638148),(1866,940945655644529074519124312141),(1867,7416419879479820943513),(1868,1819512527936544812),(1869,15385134050510213890067),(1870,1540282755446358035),(1871,1013431975908999325),(1872,7268845915344198598789),(1873,125908846616709),(1874,2251609936497372893390938420232236),(1875,15089914069593136472110),(1876,1860038328989589566),(1877,1391648023146627120),(1878,66498188942734347585355909),(1879,196820836663334),(1880,1720571877820973094),(1881,1860038328989589545),(1882,7416419872882147172505),(1883,14647106643978392584196),(1884,869295893689606294),(1885,11806353092076256960529),(1886,7121298999747529801881),(1887,17614319690372888063741565640026431525),(1888,15089828501747421822980),(1889,14020088513049668362285),(1890,1711436585125814331),(1891,1657385143260504144),(1892,7010605009111415439502),(1893,8302016732800856170608),(1894,76169742915970285777748092),(1895,11363487112520941248532),(1896,1720437186371239983),(1897,7305658333200229924999),(1898,210013029638203),(1899,14610330271413866733609),(1900,10920657160113913782279),(1901,71635976111166526131118240),(1902,196819963920425),(1903,76473302878739515617616004),(1904,106113677393944),(1905,869283249036984348),(1906,981897982156111924),(1907,13577312604387119996969),(1908,88518202753052),(1909,106113677393948),(1910,486444288650321924),(1911,981897982156013608),(1912,307041168638461097597651427356),(1913,14020088505352482988085),(1914,1387176309222187044),(1915,14905446628856040955950),(1916,6198808639032118452264),(1917,114859316620739711664037924),(1918,5756032705080064180249),(1919,195719848296484),(1920,88520954478620),(1921,88520953921552),(1922,6789163015433339699345),(1923,783720904035377307),(1924,626464157218677832465591206033),(1925,11363649248705133297709),(1926,1657386790648414255),(1927,1720442135448633391),(1928,210014305017918),(1929,11363685274753373192237),(1930,12101482989454908506180),(1931,7121294490099581730973),(1932,4169459609949992132625),(1933,34156213124709234898108433),(1934,210563859267622),(1935,188573828235302),(1936,13614260143428863828028),(1937,1116976830362042500),(1938,136349710737540),(1939,1261055726567235604),(1940,1117016417613070540),(1941,74961075454363176883257360),(1942,8191151602079091572878),(1943,58337681405931764137042065),(1944,1013411082570768519),(1945,9297920205609078169724),(1946,8412404431376664789092),(1947,55616233018523269959516200),(1948,3023169),(1949,13577312605488510509093),(1950,4169401057656271274006),(1951,76171514145705173299142825),(1952,196820165476399),(1953,9335174021312796885161),(1954,6641517000300547833908),(1955,1661864000788758560),(1956,4564039868334647805547381726953524),(1957,19647332181193240051105800),(1958,34154847921516098097430545),(1959,11806425149670294937632),(1960,4058675554468558782486),(1961,981896882443313287),(1962,76473745582594432687308852),(1963,689133765109252208),(1964,10330505457795518857223),(1965,8560253131035562279046),(1966,1612350795784314953),(1967,495449840919633942),(1968,549499634457231398),(1969,195724143591525),(1970,11879637126),(1971,8560118005452407636102),(1972,1657439573716639854),(1973,1153058407294771353),(1974,1044936280432255139),(1975,11363937476332505939988),(1976,77380439960798605022396440),(1977,262470492369517728869279481860),(1978,13577312605487772336145),(1979,11806425167262682431505),(1980,7674777876553801015432),(1981,837766848812695697),(1982,9482766000938252165184),(1983,6815127335798129937043955002908697),(1984,864775251229179968),(1985,1855500640340590612),(1986,77378373745326615426252957),(1987,421999320008056699665972204400819526844422),(1988,1932095923027591238),(1989,15680241429890661425200),(1990,10330613552982870097937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693760,get4 s2693760 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693760 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ad27c7c1ed0b85 0x179a11ec137047a 0x23e276fc5e31dbe 0x29c5134f918122) (w 0x289e413834b10f2 0x3e4e517897f1d61 0x7400980190ef9 0x3e5e57083229f2b)) (q (w 0x3e42546c4151519 0x2ea41474f91813a 0x2bf64ee8afc9f33 0x3e6e1df8a6107a6) (w 0x1b127cec1c910ad 0xc1c22546c5885e 0x2e046c04f9f842e 0x37ce2778df29703))) (q (q (w 0x3e8631385770d11 0x39c47d1ca791ab1 0x1b603681549f4b 0x23ba57bc1d715ed) (w 0x7cc2e44fa7893e 0x3e9e7d386889f53 0xe727d5c2df1ded 0x15ac4bc4fad8ade)) (q (w 0x79c35085c90b8e 0x1d8631987608ad7 0x15dc27b80b10959 0xf622bbc627082a) (w 0x3ec60ec8faf938e 0x2aaa7d9c2110635 0x3aac18e4afd95fa 0x23e2755c307077e)))) (q (q (q (w 0xd447204fb58112 0x363e0f08d8e9c83 0x3a5a6e8c3511ba1 0x5a40424e97868a) (w 0x3cfe7a18f3e810b 0x21420cdc34b0335 0x547114fb7868e 0x2ce19f80b29c47)) (q (w 0x283a56dc1d915b5 0x180c7404a0f8bf6 0x2b8e3018ae29d03 0x1d827b9c3fd1ee5) (w 0x91454947618c0a 0x34c61e18d309527 0x3592225c2170895 0xeb468846078c0e))) (q (q (w 0x19ac2ed88709acb 0x159c344850f0946 0xd1c79f48718d42 0x388e2408e229e7f) (w 0x2ca08ac1070229 0x1a9425440b383be 0x3ee60f38d2c8953 0x2f543fe865b1591)) (q (w 0x248a5eac6311ab2 0x1acc2254fbb8d8a 0x163c7944fbd945e 0x17c666685f09e53) (w 0x1b827dfc1c902a1 0x5cc0de4a45948a 0x3f0e10a831e9f83 0xf4a69dcd3b02cd))))) (q (q (q (q (w 0x75c4114afd95fa 0x196c5804fc583a2 0x2fda6b9c1331ae6 0x57a683c23f1a0e) (w 0x18c476e4fc7812a 0x18e46584fc9885e 0x3cb679683ca9f97 0x1e1c39d87b50d99)) (q (w 0x3abc4b646cd8f16 0x1b9402581548f0f 0x1d24025c95b12b2 0x20bc68c4fcd8e8a) (w 0x1c5a417c3bf0c7a 0x170a7e7c2e505be 0x38027e8c55b0b1e 0x101c12a4e0189de))) (q (q (w 0x3d1609e8f4484ab 0x24227e9c1291bd5 0x5427eac83f014e 0x3f2c38a497192e2) (w 0x4b44b84fcb9d32 0xdec7e549718a12 0x254c0a84fcb86de 0xc8c10e87de92a7)) (q (w 0x3eac7e547418e82 0x1f5e50c87d69f97 0x159c7ebcfa70b91 0x170c20089789fb3) (w 0x3f7627985c09fb7 0x28527efc5830b59 0x252c0a84fe1821e 0x36ea7f2c5ad1fc7)))) (q (q (q (w 0x13946724dbb8aea 0x183c3444fe78102 0x82610485ac9fd3 0x281a25cc4b91d49) (w 0x3eac1eb4ea58a0e 0x3fae74c8fab87a6 0x6be0568121035d 0x37a7f6c0c10381)) (q (w 0x3fbe06081c1098a 0x192265ec55f1979 0xb9474c4ff189ba 0x1d0677b87409fe7) (w 0x3fd61b883810e29 0x3fce1e98ff307b1 0x369423a86131fe1 0xdd41c387149fef))) (q (q (w 0x126e24d84249ff3 0x3bda2eac0290ba9 0x9e67f58ff304f2 0xc727fdc08b1da5) (w 0x43c5904ffd8612 0xc8c14883d89643 0x3c1c0df4fff86f6 0x131e26384c505ae)) (q (w 0x21325d0c3a91741 0x742014f0783c2 0x108c20f84890032 0x332e6658514a003) (w 0xff61fe83ff0a3d 0x1e8a1ffd0010a2d 0x1b2801c0cb0dae 0x4cc716406d8262)))))) (q (q (q (q (q (w 0x85c10880049c5b 0x2dce5b9825c800b 0x369c802ca79147d 0x401e2c183bf1bd6) (w 0x7d41ee8b231339 0x5a4183800487bb 0x1d3c3858b72800b 0x157c2b88ee49647)) (q (w 0x4026283852096e7 0x3a72081c1690205 0x7747844e9d8a12 0x16b46108c729e13) (w 0x8e45484c739c12 0x1524503500b878a 0x13941748faea01b 0xba417688069f5f))) (q (q (w 0x42c08d87d0a01f 0x404605c80d88fa3 0x3c8a809c0bb01ad 0x3102791c10b0236) (w 0x18c464a4c41826e 0x31044bf896b0786 0x100c5b25015860e 0x4c244c01d0912)) (q (w 0x323c19150178032 0x40435e47db8fb6 0x2994191501981f2 0x58403480f304ba) (w 0x40647fc4a6582ca 0x406e1838600a033 0x3bb280ed0191cb1 0xd24459501f8c1e)))) (q (q (q (w 0x157c2875021869e 0x409608587a0a047 0xc1c11f8a4502a1 0x40422550278266) (w 0x286435987b51cb2 0x112e18387330e6e 0x40a60a88ae11b85 0x542815c40718e1)) (q (w 0x72c07e902d9436 0xc72817c3070266 0x1b8450c895912f6 0x25ee07e81510dc6) (w 0x409a818c0a504e9 0x702813c0fd0396 0x2fc7f781b90b36 0x207c03e890a8b37))) (q (q (w 0x38fe1a08e3ea067 0x1a246ca8d130a1d 0x1b246438e58a06b 0x3bb46c087ad0e16) (w 0x3bb611f8307042e 0xc1c7768b8b0c01 0x2f243d78b1e9717 0x3e5e7cb8156963f)) (q (w 0x24d24fec9fd1f05 0x39ac6cf8f0b0772 0x1dc39d86eb0d92 0xc1c29289550f16) (w 0x3e0e217813303ae 0x367a574cae908a9 0xc1c1be80fd1436 0xce432c85f09437))))) (q (q (q (q (w 0xd244e545f19602 0x35cc32e85f09397 0xd0c2ee8d149603 0x101c3ec4d158746) (w 0x2f2611f8bc88fb3 0x37da6b9c1332051 0xc3471b4df7838e 0x2c060998b009c6f)) (q (w 0x10bc5805029847e 0x100c2875037847e 0x382e2b38e0aa073 0x404e24280892025) (w 0x49a81dc4ef0b7d 0x40dc485503d81d6 0x410627a85bea07f 0xfd24dec9bd1cd5))) (q (q (w 0x3e1e1db83c31f0e 0x40d2821c34d137d 0xf842e450458ace 0x411e2b3868d1f4e) (w 0x41264508eed1171 0x408a66ec56719b9 0x40045b24bdf97be 0x2e560e28b94a097)) (q (w 0x2e2e3dc86c91715 0x327a826c65d179d 0x15242d7504f9fea 0xf5a829c4db20a3) (w 0x413c16dc3bd05b6 0x415609c8402a09f 0x3c9a635c5cb18d5 0x3a7408150578396)))) (q (q (q (w 0x24ac32a873ca0b3 0x24ae11f8f928e7b 0x4142670cce110d5 0x2ee43bc505189be) (w 0x15525dcc1dd1886 0x15d415745558e32 0x310e03a8e2e855f 0xff61fe8e9d1d81)) (q (w 0x38be26f85490b4d 0x26825ffc07517fd 0x822319c633086a 0xf62104c97f12b2) (w 0x3bba760c38105c2 0xc7282dc4f709e2 0x2543be505d9ff2 0x16a42a18bf8a0bf))) (q (q (w 0x136c23a50618b5a 0x41963188da4a0c7 0x40a812c11b2049 0xef47a75067805a) (w 0x11ba7a7cff31fea 0x41a620c80a70bf6 0x3b1a75bc1351d6d 0x3fca763c6030c0a)) (q (w 0xa42084ff39fea 0x3672835c455089e 0x3dc35f4d9d8266 0x13c47bc506d81fe) (w 0x2ce09180b29ef3 0x41be2fd841908d1 0x17b2189c3131b01 0x1752838c6590a36))))))) (q (q (q (q (q (q (w 0x29ba2eacb1d043a 0xc42e850738bf6 0x9c01485d8a0eb 0x111460d80188bb3) (w 0x41a4811846b0986 0x20e283bc419014e 0x41e641988291792 0x3fd283dc57b0e79)) (q (w 0x1a94705507d911a 0x11bc02d8464a0ff 0x223c7ae8878a103 0x308e6118bcea107) (w 0x31c422784910c45 0x114e03b84528c47 0x421609884370a49 0x3fca5b7c50916dd))) (q (q (w 0x421e0e48fbf111a 0x4226098843716c1 0x28bc5b083330be5 0x25fc78885dea117) (w 0x201a788c631145e 0x2c3435e508d9bee 0x2e244774b0d911a 0x3960728102a11f)) (q (w 0x42464978eed118d 0x424e485880d119d 0x425646a8eed1165 0x26b2848d091115d) (w 0x236a84ac80d212a 0x26542c190978e7a 0x233c84890950d46 0x424684890950d46)))) (q (q (q (w 0x396430082b92031 0x1b240388e71153a 0x2c7c430873b0e16 0x8fc1838dbb0f72) (w 0x22bc46388dd1792 0x2e2c5e44b1f925e 0x26b446a88b31717 0x5a48498b1f101a)) (q (w 0x24fc7be873c963f 0x425c4674f7d9216 0x265435190938b06 0x183c58f4f7d9efa) (w 0x2c7e7be90910c06 0x424672c90190c01 0x42561be81d11551 0x22b2824d0491205))) (q (q (w 0x14644528b2d0e7a 0x247473e8ae4a12f 0x2b9611f86c51f76 0x2b947ddc6c51179) (w 0xefc7d24ae5a12e 0x228445c89090b06 0x2c7c57290999202 0x8145194ae58bfe)) (q (w 0x425c45042058a0e 0x40dc5c58838963f 0x409c6dd88529717 0x233c82488330c1e) (w 0x2b9458f8b8b1202 0x40dc44c4b1f9efa 0x2c7c5c5c82b1172 0x160c39e4b1f95ca))))) (q (q (q (q (w 0x2cb44178f82a04f 0x146445488a71052 0x401a417c30702d2 0x1b144174f838266) (w 0x229481b8836905f 0x2b9458f9099105e 0x1c72417cae51716 0x409c41f4ae58d76)) (q (w 0x3d743d7825c963f 0x222c22687769717 0x1c2c3d387c104ba 0x3d743dc87b1145e) (w 0x24fc10b863105d2 0x1a8449788af11ba 0x40d2226d07f1c16 0x11344208e0b8d42))) (q (q (w 0x2e2a226c82f0ace 0x24fc17482170102 0x1a847be892f115e 0x1136417844d208a) (w 0x159c2268e0b1215 0x382c463444d905e 0x11364178567089a 0x1cec8278c390d79)) (q (w 0x1ee403c80710e9e 0x74411f8bc919b2 0x10bc71f88dd05d2 0x22bc497893711ee) (w 0x20be4488861127e 0x22bc41790291081 0x3f7a417c42f124a 0x13940e887b70f3e)))) (q (q (q (w 0x20dc411882d20f2 0x34544e58891107e 0x333419b4b8b889a 0x425a66cc65d20e2) (w 0x11344178b8b2052 0x173c773482f885e 0x2aec3e08257089e 0x1ee43db8a2f0e16)) (q (w 0xba4217823f1792 0x24bc457893f09ca 0x173e4178f7d124a 0x4741a48d6d0651) (w 0x40a458f88369717 0x20bc2e790971716 0x350a2e7c44d085e 0x160c09989d51b4e))) (q (q (w 0x20cc68a88cf105f 0x2404485844d1396 0x33fc41949d58b9e 0x3df44848b8b05d2) (w 0x242c48088a113aa 0x21022e7c44d0b9e 0x173c4578be5207e 0x33745eb49d5889a)) (q (w 0x11344ea88711717 0xdb4347444d8b9e 0x185438d8e9907a2 0x369426e84d70c1e) (w 0x1f043fc87770c96 0x1ee451787b50e9e 0x24fc17486311eba 0x242c49788af11ba)))))) (q (q (q (q (q (w 0x1a8435288f7126e 0x11362e78567089a 0x3d2a2e7c6750c0d 0x59a4eac3bf0266) (w 0x2547ab4bc99e06 0x3554812816702c2 0x357c6a04cdd83c6 0xdc3be4d4182ce)) (q (w 0x5526a1c1671abe 0x1d243728d6d8266 0xf0c34d4da787b2 0x10245034e3f8cea) (w 0x2dc420486229e97 0x38fc4a7869d0d3e 0x1e943b1873d085e 0x1034739469f9d52))) (q (q (w 0x2b4c31d86230812 0x3c2c34f87f70f66 0x3aa439287630f4a 0xefc80382050e7a) (w 0x172c21783070b06 0x24cc2728ec6840b 0x230469288d68813 0x188e0fc8d92881b)) (q (w 0x1a7e2a5838b1505 0x1adc3b985450205 0x190c692494f82d2 0x1b244bf87ef0d32) (w 0xc1c18e8eab0e4a 0x1418d46438cda 0x364e183873b0d92 0x39ce2c785590b81)))) (q (q (q (w 0x1a0a763c5951fb9 0x3a4412b4f5792c2 0x9147b04e918d66 0x120427f4f61878a) (w 0x35747d34f7d88f6 0x7ac2df855b1efa 0x19322adc55b0b86 0x1e9c638464d9e72)) (q (w 0x28465088e589f4f 0x110a695c5911a55 0x12227eec4c30032 0x122627c8ded0032) (w 0x1634244840109fd 0x159c72d85c30406 0x377a6f6c1ff0d4a 0x16342ad4ddf8b22))) (q (q (w 0x396c5c490169cb7 0x1a940ff8ded1a56 0x161431b869c9713 0x55401281509bdb) (w 0x91c21b8b00a02f 0x307c80b86bea06b 0x1d143a4895b0dca 0x33d674c8cf4a07f)) (q (w 0x2b5c3fa824f0fed 0x18442e58e7f0c62 0x411681088c6849f 0x412640480a31171) (w 0x28c04e81390fa9 0x204409c905ea0f3 0x59c0b08d5f20f2 0xdae1cb836aa0bf))))) (q (q (q (q (w 0xda27d9c3891f65 0xda62e1853b0ad2 0x11d229dc22f1629 0x19b446150798a82) (w 0x137c5fe48c3877e 0x19c43378e8097fb 0x35ae6b58e4ca0ff 0x23c284bc7610c91)) (q (w 0xe941f8509985d2 0x74c5a1509b83f2 0x193c2748814a13b 0x26f618389bca13f) (w 0x28644ac8991179d 0x3f47df86e30dc2 0x1984099887c9323 0x3d9c0508304a143))) (q (q (w 0x82c00b827f04de 0x21a2851c285041a 0x8143bd50a58416 0x17f42fc88810efa) (w 0x22241a890a310e2 0x316c44b866110fa 0x42943e988730f22 0x6c00880171126)) (q (w 0x1ff43c34205911e 0x39c439b873b0f6a 0xefc1028779047e 0x42943e987910c62) (w 0x223c00d8011002e 0xdfc1e842059126 0x81610288268f0f 0x3c52851c8eb1541)))) (q (q (q (w 0x1e4c2c54f15892a 0x1e4e25084248b17 0xd522c5c63b0b15 0x17ca100c1610402) (w 0x6ea852c2470866 0x31629580c5099a 0x44853c66111f1 0x6c3df80170036)) (q (w 0x7a854c0170022 0x6c07981171bf2 0x293a6fcc0170022 0x962855cdf90e52) (w 0x2224439823f12d6 0x17e4841877aa15b 0x38fc85688671ba2 0x25fc359828d1d3a))) (q (q (w 0x1cac4ad8959145e 0x5c008801b0e4a 0x9ac7d28778851b 0xfc41fb83b7111e) (w 0x2034146831d06da 0x160c85588970d46 0x5c75c801f060e 0x58407980110036)) (q (w 0x8141a7816500d2 0x39c43bc428d904e 0x1c941db826b12b6 0xed46fc83f107ee) (w 0x21c43538da3112e 0x5840b2828d1102 0x9fc449834f1d72 0xa2c00b80110036)))))))) (q (q (q (q (q (q (q (w 0x209c0f283070622 0x409c447426b840a 0x209c6d18a271102 0x37e4661428d840a) (w 0x21c443388970bf2 0x2d84440823f0e4a 0x111c21790270be2 0x209c31883070022)) (q (w 0x8fc6058bf6876b 0x17dc2fe877b0ef2 0x4400d83b510f2 0x6c3d08307002e) (w 0x6c47c80170022 0x9ac09480170022 0xd3c47c426ba152 0x5c008801b04d6))) (q (q (w 0x2212135c205104e 0x1cf4518887914de 0x160c44788970ef2 0x203444086a3051a) (w 0x6c13588931b46 0x209c10580170022 0x110a135d0a9040a 0x15945c3428d8986)) (q (w 0x289e2fb8a6e876b 0xe8c6704b87910a 0x197c4354c0b90d6 0x814413820b04d6) (w 0x197e1058b4884d7 0x18b2413cf471c99 0x23e232fc5e50cbe 0x2d2600b801b0022)))) (q (q (q (w 0xeca6fcc6610f7d 0xece670832b0246 0x6c5a490271bf1 0x197a670c0170022) (w 0x201232fc20b04fe 0x2ec428a4f478716 0xbba5d8c0f30296 0x1c8c1774ae595ca)) (q (w 0x420e1e18c948e47 0x17b62f78d170bd9 0x32a67dc54119f5 0x1bac36b81570056) (w 0x13ac0ea86510f9a 0x1a405282d90faa 0xd342fe82731eda 0x82c00b80110036))) (q (q (w 0x2d246708879041a 0x345e1d08b088057 0x3fc07d886b108e 0xdb434150a981e6) (w 0x82c67683270a96 0x42b62fb865ea157 0x1b8c850d0a102a5 0x19e4856877b0fae)) (q (w 0x1de467088791692 0x42be00d80170022 0x1fbc0e586eb17fd 0x21ac1a190ab19da) (w 0x1de403a90a9215e 0x5c008801b0056 0x3214646402b9692 0x1d410c82e90ea6))))) (q (q (q (q (w 0x1dec44488730416 0x338443c8679215a 0x75c00b80110036 0x29418242199692) (w 0x17f41a382731eda 0x9fc10c875390ce 0x21e4142820d0416 0x6c3c88b4919c2)) (q (w 0x19fa10cc0170022 0x8743978323169a 0x8643e980ff06fe 0x42b43bd802b0f22) (w 0x5c008801b0cf2 0xae5a48ce110f2 0x142a10cc20b170d 0x17643d686c9060e))) (q (q (w 0x2d5c28545d981fe 0x2d3610e8a190f4e 0x2d3437185d92141 0x82c5c380ff1692) (w 0x17665a48ce110f2 0x37e2513c20b144d 0x2d3600b80110036 0x302a5abcb49105e)) (q (w 0x2d5c4378b878686 0xac44b85d910d6 0xc445c3402b9692 0x21be1058e788bb3) (w 0x2d3403a82e913a9 0x2d242ec879103ae 0x1d4c00b80110036 0x834105827f0bb2)))) (q (q (q (w 0x2d246708879050a 0xa143088896850b 0x4400d886f0ef6 0x2d246708879002e) (w 0x1dea142c02b0c1e 0x6c44b90ad0c22 0x338443c80170022 0x172c2ea47539692)) (q (w 0x1cac39687ab0dd2 0x1e440eb83070a16 0x3fc00b80110036 0x2d5e351904293ab) (w 0x1acc65f49d593aa 0x3fc183850b0e56 0x3232285c075043a 0x1de25c3c1d705d2))) (q (q (w 0x21bc3bd89d50a16 0x183c14287d30ea6 0x5c008801b0056 0xae5a48ce110f2) (w 0xc1c3928fbd0e55 0x3f46dd8846850b 0x85c1428307063e 0x2d5c3bc8219203e)) (q (w 0x6c2ec86a30fa6 0x415a10cc0170022 0x33b485580f31572 0x82c1a18b4d0656) (w 0x3db416c8ad68a17 0x2d2467088790bfa 0x17665a4834d0b06 0x6c423ceed0ef1)))))) (q (q (q (q (q (w 0x37e2437c0170022 0x142c3e9886f0bb2 0x225c85687530ef6 0x5c008801b0432) (w 0xac5a48ce110f2 0x9c405287d48a17 0x4400d82d905da 0x836106820b002e)) (q (w 0x176619b89e10605 0xba443385fd0419 0x8365a48ce110f2 0x2c8288cd320c1) (w 0x40fc60f83070d6e 0x367c0aa80490bb2 0x256c372879f0676 0xc0c3a287490e9a))) (q (q (w 0x8340eb888910e6 0x28cc3188cf88ea7 0x1f1c35f888910e6 0x1d2c095812f12fe) (w 0xefc18187530e8a 0x1e44106802b10e6 0x5c008801b0a16 0x1a9c821402b84d6)) (q (w 0x1d473e8258841b 0x28c411f88970432 0xd0c3e9821704d6 0xac440820d0ef2) (w 0x86600d80170022 0x225c308820d108d 0xac440821910e2 0x142e00b80110036)))) (q (q (q (w 0xc9c1b6823f13bd 0x21c444b850b10d6 0x6c10687790432 0x220410580170022) (w 0xa6470742198056 0x331c6c0867f1cea 0x161c3d389610ff2 0x35c43d887b51ebe)) (q (w 0x19b413585cb0266 0x21f42178f5d0c62 0x184444488730cc2 0xac4408871112e) (w 0x5c00882190efa 0x4400d877b0036 0x15a428b4219802e 0x411c51888968a17))) (q (q (w 0xd0c1a687d30ef2 0x4400d877b0432 0xac44086a7002e 0x1d4e1a68dee8433) (w 0x1d4c3bc90371bf1 0xac44086a704d6 0x4410c8a270efa 0xeca10cc01b002e)) (q (w 0x21ac145820b04fe 0xba411f8b7a8417 0x1e4410583470ef2 0x5c008801b0432) (w 0x192a105c311112e 0x1844318866d1e42 0x1e444398c5a8767 0x5c008801b0432))))) (q (q (q (q (w 0x6c44b820b0fa6 0x1de2105c0170022 0x197c3be85f911b2 0x225c1058885215a) (w 0x6c10c82050f22 0x2e2a105c0170022 0x41ec2e1465f8d42 0x49c330819d10fa)) (q (w 0x8140a38bd7174a 0x1a84008801b0432 0x82c438865f0ace 0x423a102c02b1102) (w 0x2e9419283b1033a 0x81443c8a2717ae 0x864145827f0ace 0x220410586a110e2))) (q (q (w 0x15642e1402b8056 0xbb40e983d8840b 0x8660e98e3c8417 0x23e213fc569184d) (w 0x5c00d80110056 0x5e05084a48023 0x28b2015c04902a5 0xdfc0c84049827e)) (q (w 0x185c33e428b860e 0x174622485d0894b 0x307c19b806f1c6d 0x1b9439a8155202e) (w 0x1cd66ab8a068cbf 0x3ac23bec7550bd9 0x1cdc39d87b50ffa 0x21be2fb8a7e908f)))) (q (q (q (w 0x2842439c5690a1d 0x1cbc59c82c30ca6 0x21bc3bd8611042e 0x144c07984790cf2) (w 0x44201850f0a7e 0x30d41838e588e5f 0x2b9c2fb8ede90f3 0x3cc397879510f2)) (q (w 0x93418884030a26 0x44242847908fe 0x11fc2428f9511f2 0x21a397c01108f2) (w 0x86c77a4881825a 0x40e2444cb3b0712 0x29428049d58022 0x23e24f0c46508d6))) (q (q (w 0x100c4f08a118bfa 0x11fc2428f95080a 0x1cbc3bc801108f2 0x29c508846a944f) (w 0x144c5138569024e 0xc447ca84050806 0x11fc4ea872f0ef2 0x1cbe008848508f2)) (q (w 0x11944f085b90a1d 0x17f4202840313b6 0x11e423f84851f2a 0x23e439787d30022) (w 0x19b46288b38880b 0x21bc3bd84050ef2 0x12147ca86790fe6 0x44201847908fe))))))) (q (q (q (q (q (q (w 0x101600884030d8e 0x1bac3d185830b51 0x1f2472881cb20ae 0x2d940798ce70a7e) (w 0x1e54289850f175a 0x429c6508403080a 0x4423c847f090a 0x29fa202c72f0fa6)) (q (w 0x14fc59c8ae70bf2 0x18c45b087e30a1e 0x101421787950cda 0x100c5d687c90266) (w 0x11e423f90a71942 0x39422dcc011090a 0xd1c2dc8871204e 0x11fc8538ca1080a))) (q (q (w 0x16e6008848508f2 0x1f242dc90370ef1 0x32842028403175a 0x121423c847f214e) (w 0x3a0c18e45b98022 0x1fbc3f186c9145e 0xe2c33686310d02 0x7c29f80f30f2a)) (q (w 0x21cc287851316ca 0x11fc8538ca10806 0x1f4c008848508f2 0x328200fc4050b72) (w 0x7c72890a7204e 0x44242847908fe 0x18c42ef401f880a 0x7e00f88f888f3)))) (q (q (q (w 0x12162ca81e71c45 0x421a291c6550a45 0x29fa2dcc74f0dd6 0x177e23280098012) (w 0x127c118803508d1 0x8c653f85e30556 0xaae74c8ed10e29 0x1efa234c11b0a25)) (q (w 0x4042363c08f0136 0x26a4603472f811a 0x10c28947c98d06 0x2c9430040438942) (w 0x2d0a4d4ca1912c2 0x258477d49d583b2 0x1e4c5d649e19432 0x15142a68a068f27))) (q (q (w 0x4ac5868ff29423 0xde41c68a10944f 0x1c1e383825c9423 0x136c516c5470b5d) (w 0x1da43d18db89573 0x2c3e11f8b0e961b 0x132406b4b258266 0x27843cc4b4381c2)) (q (w 0x2d3617482569693 0x17c2554c37f1551 0x175a2f8c23f085e 0x13545944b578b96) (w 0x29140aa4b8b8b02 0x17d2522c06f048e 0x176432c87b50576 0x34641de833d0e6e))))) (q (q (q (q (w 0x3e1219ec133048a 0x2e4a2eccac31e2e 0x1b243f5831b0cae 0x18446c087ad0f56) (w 0x302e01f8ede8beb 0x32fa628cda10a55 0x13c0aa4c858102 0x15840094ca180de)) (q (w 0x3bc0d34cbf8ae6 0x186434140ef81d6 0x76c08a41a7871a 0x331e01f8756822b) (w 0x33861c281cd07b1 0x40025abc21716ad 0x1942364ce78b2e 0x11a620d846899db))) (q (q (w 0x142a67cc5610a21 0xb24769450b822e 0x166e05c8a6d0b36 0xc8a536c1110a21) (w 0x2aaa6d0c2930522 0x36ee18381c901fa 0x253c64b84bd0d31 0xb407c804f12fe)) (q (w 0x2aac0c8854d0e8a 0x298458d83d31552 0xefc6dd866d060e 0x16ec750494f870a) (w 0x39c2554cd950a26 0x3b726f7c74512b6 0x2f44318825b0f5e 0x2434217823f1282)))) (q (q (q (w 0x3ccc04880891162 0x2e5c034810b0f2a 0x21c40f3816502c2 0x198448d813d0f5f) (w 0x21c408d810b0f2a 0x37e643889408f2b 0x37be1748def07a1 0x4e40f38f3302cd)) (q (w 0x388e43887950f5e 0x388c71bc6611235 0x1f746f74e2390e2 0x388c6f18df91162) (w 0x37be4388795077e 0x276a6fcc1e702cd 0x239c2128b3f0b76 0x3edc2508511175a))) (q (q (w 0x21c46f789ff1192 0xf44748874a9c47 0x203c6b3823f077e 0x198c2508aa906da) (w 0x250417489ff0652 0x22c46f788c91396 0x41524ffc8711c46 0x1e543d785131abe)) (q (w 0x19840ff891b1736 0x21c444b89ff11be 0x1ebe66887148f2b 0x33224ffc5f719ad) (w 0x35844d94aa98b06 0x326c21d80129993 0x131424e8ee49937 0x279c2884cd78a6e)))))) (q (q (q (q (q (w 0x37826b0c53f0a96 0xefc4784d67883e 0x1fc0e68ca891e3 0x231417488f09bc3) (w 0x15aa6f7c9b711d6 0x79c35085671fb6 0xecc5db8a3a8ad7 0x388e4c08e74976f)) (q (w 0xfd41b683b70cfe 0x18445db82d907ee 0x1a9c4628bb78cda 0x22fc0f388b3208a) (w 0x23ac6a38c969c7b 0x2ce41df8e229a8f 0x388e33688bf1c7a 0x38f63fc883d07e9))) (q (q (w 0xb6417487b51166 0x233444c8b791dba 0x238c7118e7b0bf2 0x19ac33088bb0f2a) (w 0x23140f388c1116a 0x359c4bc85c29c47 0x79c6f781170ad2 0x37be2b588c92042)) (q (w 0x23ac26985691f51 0x230e30888c3175e 0x22fa728cf570f85 0x15ac4648def1186) (w 0x26dc462902105d2 0x10e411148c39c46 0x9c14c8d1906e6 0x96c12b82c30d06)))) (q (q (q (w 0x1f0c39d870b12c2 0x8fc1748ee70f9a 0x3d0432d8d188533 0x9c11186fb0d76) (w 0x1c2c517825b04ae 0xba43e687c10e76 0x13cc7724223847e 0x18c43bb443989f2)) (q (w 0x173446083730446 0xa6430c88f109a6 0xba42e688c109a6 0x171c2b689788447) (w 0x88e0f982231f52 0x88a14cc5f91669 0x23ac2bd85c30a7e 0x34144788bd5038a))) (q (q (w 0x226411f82e9077e 0x38f2111c8c50532 0x2de476e82d90f6a 0x198445d88e3119a) (w 0x88c4598a23208a 0x22642ce88c1116a 0x88e46285f70532 0x88c2b5c56b1191)) (q (w 0x2de437e87fc8447 0x23141748e7517aa 0x226411f88c1116a 0xefc33088bb0532) (w 0x15ac1118da31166 0x8fc72a8a5c8447 0x1064437456b8c62 0x373a37ec9d30adb))))) (q (q (q (q (w 0x192c1ad85270922 0xb647bd81290c9e 0x28455b827502ca 0x196411b824503fa) (w 0x36a423c85f31012 0x21ac37e88b9119a 0x18c433688c1116a 0x1f1c3c287f512c2)) (q (w 0x26dc33088bb0ff2 0x1ecc2b588990bf2 0x39d43fe873b0fee 0x22cc35088c9077e) (w 0x88e11188c50d4e 0xd6e1e083bb1d01 0x202401f81fd02cd 0x26c16c82ed04ee))) (q (q (w 0x1dde6bf8c008ad7 0x22fc4db83bf11c6 0x368c459866d0446 0x22cc1e78c0090d7) (w 0x88c45f88c51b46 0x37be1078b809aff 0x226404d856b04e6 0xf3c5e082371afe)) (q (w 0x21ac46288e30c22 0x368c4598223117e 0x21ae6e988c88ad7 0x19a4461456b8ad6) (w 0x35fe29f856b0cd3 0xe60b3803901c1 0x202404d81fd1a4d 0x231417482ed1132)))) (q (q (q (w 0x20242748bae9c47 0x35fc7118167012a 0x22fc308811b1172 0x2ebe111886b0a7e) (w 0x20244758e51116d 0x18445d781fd03e6 0x14fc4358223117e 0x230a45bc8c51172)) (q (w 0x22dc5d7c8b30d4e 0x23ac1d948b78a7e 0x2ebc11188bf05d2 0x27429f800d1e92) (w 0x22dc46285fd1132 0x14fc334886b0ad6 0x22de73286698ad6 0x22dc2b5822314d5))) (q (q (w 0x1fc63f88e748ad7 0x3d745d7c6611175 0x19a46cb88b3079e 0x88c45f88b71172) (w 0x7f401c466990d6 0x134c27482d91012 0x19a42bd8d7515ae 0x22644db809b0cda)) (q (w 0x88c45f86110ad6 0x231445b88b910d6 0x15ae2b289788073 0x19b464b88eb1a65) (w 0x41143538bb68cd3 0x167433488b31446 0x19a62bd8223117e 0x2314334856b1479))))))))) (q (q (q (q (q (q (q (q (w 0x2f5c0ae8fd68cd3 0x1a843ca856b0446 0x230a2b5c6691192 0x19a62b58dab0a7e) (w 0x21ae0a0813b0fa5 0x109c45bc3cf1879 0x26da435c86b0a56 0x2fdc44c48c397ee)) (q (w 0x238c4d088cd014e 0x232443588bb079e 0x231435388b30d42 0x22fc01c856b0cd2) (w 0x17f413a49798446 0x8fc51d889905b2 0x8dc4618979077e 0xf3c4d08bc1119a))) (q (q (w 0x232443588bb11c6 0x231435388b30d42 0x88c45f80390ad6 0x106c7a240398cd2) (w 0x20240fd86ac8447 0x13ac45c89bf1362 0x35d423e8899136e 0x160c3368631049e)) (q (w 0xe445e86790c22 0x88c289456b9176 0x28c0f181668447 0x13ac1df8a368cd3) (w 0x18c42c186691012 0x22f435188b305d2 0x79445946698072 0x117c23083bf1a76)))) (q (q (q (w 0x19ac2898cb308b2 0x22f42c186690a22 0x370222cc6310072 0x232422c88990446) (w 0x88c39e88b88447 0x88e01c88bd0b06 0x160c22cc3bf1c91 0x88c4db9021047e)) (q (w 0x192a111c039117a 0x19cc5b446699e72 0x1d743aa871319a6 0x1df63be87108eab) (w 0x1cec11f8c150eed 0x181a3bbcc010f72 0x160c5d742138426 0x22f41df88c517aa))) (q (q (w 0x22cc44c823f0072 0x211c701486b86a6 0x2314461c23f1e3e 0x3d5445e858312f3) (w 0x4cc46488991172 0xd3c41586611176 0x84c707486b90d6 0x12bc5fe87f91b4a)) (q (w 0x1f043da83c50786 0x2fdc7248b730f4a 0x22fc477892b0b96 0x238c60d823f0b06) (w 0x19ac45d85f7118a 0x230445a86a30cc2 0x232443888bd1132 0x2f52109c8b910d6))))) (q (q (q (q (w 0x2264511c3bf047e 0x22f42c182131166 0x2ebc464886b10e2 0x35744774213918a) (w 0x159c5b9cc1b10d7 0x2324600c6a117ab 0x20bc4594c159172 0x9344db834d1056)) (q (w 0x8dc08d88749967 0x41dc45f84590446 0x22cc37a882b014e 0x238c65989bf0d46) (w 0x305445e8583118a 0x84c2fe86611176 0x2312109c8c91172 0x88e5d78213204e))) (q (q (w 0x2a2a43ac00d024d 0x35e2545c73b0f66 0x20244598c1585da 0x16fc2e1843907c2) (w 0x231439e857b0ab6 0x22ec2b38871174a 0x20ac46486a10426 0x198411188bd0072)) (q (w 0x2ce429f8f8e8427 0x184412784870af6 0x32ce81b88b88447 0x19b43538223117d) (w 0x226410988c511c6 0x88c2fb8cb28447 0x22ec01c882b1132 0x7b45db42238cc2)))) (q (q (q (w 0xd342fc88bf1967 0x1a9c10988c50446 0x88c35389ae8447 0x84c33c86fc8447) (w 0x20ac44c90371172 0x88c33088bb0072 0xdb416c8e6c935f 0x341c4ef8b7b076e)) (q (w 0x26bc45f88c5047e 0x22ec11188990266 0xe4353882b0cc2 0xbec11a42238426) (w 0x1ea42e889a0935f 0x172c3f187e9145e 0x1e5c4bf8b688ba3 0x2b343b585f29343))) (q (q (w 0x24408584048ed7 0x267c202cb9702c2 0x4fc46288b903ca 0x34ce4d085aa972f) (w 0x212c404854b09d6 0x19b40e281f103f6 0x10140b24d3b8426 0x19b44d044059172)) (q (w 0x2cc47a249a18426 0x13ac2d581cf1096 0x59c08d8f448b57 0x10144d085ab2092) (w 0x2e5c45d85831a76 0x22fa202c8b9118a 0x152c4f38a390ad6 0x23145cb84050a7e)))))) (q (q (q (q (q (w 0x338a202c2131172 0x16ae0ea86cb09d6 0x1b2e3f78e570fc5 0x22624d0c2eb1ced) (w 0x4cc2c1834d12f2 0x25e6463834f1056 0x230e09985831185 0xe3e1e183c5071d)) (q (w 0x1a643fe8a8b0fed 0x231c4bc8bae9517 0x1014461882a92f3 0x231433088bb08fa) (w 0x2e5e4bc88c70426 0x338e45c847d175d 0x17b25cbc8e3172d 0x28bc4bf87558eaa))) (q (q (w 0x296c05282549a77 0x1e9c3c2880918e2 0x1fd43fb84eb1056 0x39146ba88b9080a) (w 0x198445d858308fa 0x25e447186110cda 0x84c5cb8899117e 0x17f46714255918e)) (q (w 0x231c10988e304aa 0x29fa12acb971132 0x22e420c89c30e4e 0x238c33088bb08fa) (w 0x84c33c82550bf2 0x23145cb8899118e 0x10161b68aa884ab 0x194223ec8311299)))) (q (q (q (w 0x4cc23e472785c6 0x88c45e48318b06 0x279a111c8c704aa 0x3f8c2d7425582f6) (w 0x1dc03786b69133 0x5dc0b7857892f3 0x2243e98f450376 0x335c066809501aa)) (q (w 0x10747ad40cd893a 0x5de05c81ba81ab 0x22e21c7c3bf071d 0x13bc4628809182a) (w 0x20ac24e8ee50872 0x231c11188b30072 0x22f44638baf0ab2 0x270e1df86988fa7))) (q (q (w 0x84a5cbc661118d 0x1e5c4bf8c1594ee 0x338e2d78baf19af 0x338c0e885611095) (w 0x231c3e9853f09a6 0x299a6bfc2231166 0x3d142b588bf0846 0x45c06688c502be)) (q (w 0x35fc2bc81db0a32 0x19e424e87d30b3a 0x22ca066c8c70426 0x231c3e9822319ae) (w 0x14fc26981d90b5e 0x15ae3e982231166 0x20ac2b580cd1011 0x338a066c8c7175e))))) (q (q (q (q (w 0x14fc26980cd03ae 0x88c45988c70fa6 0x15ae4a38a06819b 0x1d8c38d8e991e21) (w 0x101c39e844f0b12 0x22d4330850f1176 0x14b406684d31182 0x185c30c88c71172)) (q (w 0x33430888bf1aba 0x23345cb88ba8fa7 0x184445f8d5d0fa6 0x134c69747d3819a) (w 0x335e318864894cf 0x1d823e9c7d314cd 0x194432482e51d8a 0x1e9c3d587c30fd6))) (q (q (w 0x101c45f861118e2 0x13f42a3850f0832 0x33426988b5117a 0x338e23d852d0902) (w 0x184463882ed1405 0x357427d88bf1012 0xd6a501c0cd09a6 0x1f2c66b8f110976)) (q (w 0x233422787631576 0x280c45c86611176 0x101c29684d3116a 0x231c67180cd0a1e) (w 0x25fc49c435b8fa6 0x231a227c631145e 0xd6e1ad87d38426 0x270a466c4eb14a9)))) (q (q (q (w 0x15fc707493992e6 0xab615680b492e7 0x26be13a89af04e5 0x2e62501c4191439) (w 0x46c5ce4a1d8236 0x2e667d387c294ab 0x28a24fbc9f70c91 0x5d40784a29822e)) (q (w 0x5d6160871481e3 0x2b7a5cec6e902ad 0x5443a4adf8ac2 0x335e5f9877290eb) (w 0x3b628780ed0a79 0x31ca0d4c5610351 0x108428a4ce399a6 0x37605c80dc9aff))) (q (q (w 0x3aea6cbc1f70b81 0x19b434f4dab877e 0x2a2c3298b768d3f 0x192a5bbc3bf0c62) (w 0x380e3188b999732 0x388e45883511085 0x162474c84990e35 0x342c34c867f0d02)) (q (w 0x1b244bf87ef1b4a 0x267a71ec66d0e4a 0x160c1044e51827e 0x1cbe27b872e8413) (w 0x77417c83c71d91 0xaa615484ac9cab 0x12b641a80fd10a9 0x26ea72bc379140d))))))) (q (q (q (q (q (q (w 0xa420749bb83a2 0x7dc2b48a12881f 0x155c23985529427 0x155e088832c8aa7) (w 0x2c562f38b150805 0x8bc3d0c01f0f41 0x44447422f962a 0x223e58c8c068023)) (q (w 0x21d2500ca0117b9 0x2c56289850f0ac2 0x2c66085811b08fd 0x2f762ac85651ddd) (w 0x281a670c2e719c1 0xf4c34182b90922 0x31966c48c6507b2 0x1ada3a1c0fd0e85))) (q (q (w 0xcea6c4cbff00da 0x2fcc35b81050056 0x1504714402b8dba 0x1b7670485a90b5a) (w 0x38a62ac85650fe5 0x4102736c171037d 0x1a845d24e778aca 0xdae1e3836a9cf3)) (q (w 0x2f7a1e3cabf18b5 0x13cc2444abf8abe 0x2f7e31d8f5e8913 0x2e2a3c9c11d0f25) (w 0x4cc4fe4b8b8852 0x81e247820693fb 0x2912263c4c9098d 0x30ac63244c9825e)))) (q (q (q (w 0x30ae053846c948b 0x1e82206c6030819 0x9f45dd40138026 0x316e445891c9777) (w 0x3196337852f0d01 0x3a0e287845f0b91 0x263a62fcc5f04ad 0xd7419b498f8716)) (q (w 0xefc683435f86be 0x1cbe058872e9a0f 0x3a8627984f91f29 0xa1401480250bad) (w 0x8fc73e8a8704b2 0x9610b85cb060e 0xd2414c88e70f25 0x25fc4e142999172))) (q (q (w 0x240c60187e30baf 0x4746f18fb717c6 0x242435388cf0c62 0x22e4350890d0cda) (w 0x378c5f188f09d63 0xba4350890d023a 0x242435388cf1142 0x272a478c8b91d62)) (q (w 0xa6645c88f10532 0x7241df8cab1385 0x32ae087851091e3 0x18325e3c1cd178d) (w 0x704268860d85aa 0x1292758c1450882 0x76c7e044a5892a 0x8162c782049d8b))))) (q (q (q (q (w 0x3b2670685931235 0x1ce43c4857b2009 0x23247648133077e 0x4cc4214ec99086) (w 0x1afa768c91b0f2a 0x29f45f38475206a 0x1edc2c38789179e 0x2b4c2298bdf1ae2)) (q (w 0x19ac2fc89310b96 0x1e943b188fb1276 0x18c448d842f16c2 0xefc66c8f5088a7) (w 0x114c4cb8a7d8e7a 0x24e2229c6311236 0x1ee43da873b0ff2 0xb641374939877e))) (q (q (w 0x181c3258ad3841e 0x1cdc3d387c7179f 0x2b8c32b83370e66 0x2f9e1df90831386) (w 0x3834431827f0425 0x23ec49d873b0b72 0x1ff46d28be68b73 0x17bc7a082370b72)) (q (w 0x172c81a8bdf1272 0x83446f86fd1262 0x18c4229890d0bfa 0x23ec3ca88431282) (w 0x3b4448d88b10b3a 0x16e65718bce88a7 0x3c12229c66108a5 0xbb454741fd83fa)))) (q (q (q (w 0x15a46cd48fb83a6 0xd3446f81910fba 0x4cc1a388c9060e 0x114c330891b1c46) (w 0x2b7c25547dd9162 0x15a42e084f909e6 0x1f740e48863038a 0x256c3a288fb1042)) (q (w 0x232470687390dd2 0x246c1a883471d92 0x237c71183bf0cc2 0x25044588453069a) (w 0x1f7681b884288a7 0x18c44a04bcf88a6 0x39c439b87b50be6 0xefc229823f085e))) (q (q (w 0x378a5efc3491192 0x2f7c5e74be7822e 0x2f3c3ca87dc979f 0x159425547dd88a6) (w 0xd3c3ee88de8957 0x246c315890d0f2a 0x18ae0f382050cc2 0x171c2c785950955)) (q (w 0x12ae0f3862b0b92 0xba45bb860f1d21 0x19943ca462b847e 0x17dc31544ab8956) (w 0x341c19d89310e6e 0x1f74099890d047e 0xefc255884308a6 0x1dda3eec9411c6e)))))) (q (q (q (q (q (w 0x18c45454b778c62 0x38da5efc23f179f 0x114c2558843206e 0x396407f8f9e99b3) (w 0x1ed435987331432 0x366e19c8d078e6e 0x24c403d8cb917ed 0x39ec410894117a2)) (q (w 0xc1c109834316c6 0xcec19c83b71332 0x237c2558843112e 0x8fc2ce87dd132e) (w 0x225e66c890d08a6 0x39ec4a08bf71261 0x16743ee899708a6 0x1cdc3da8cd9121a))) (q (q (w 0x1bf44864999912e 0xc1c683893119b2 0x26641a188c9112e 0x12ac42187dd11be) (w 0x4cc71b445388a6 0x114e255884308a6 0x14f2255c5691b5d 0x357229ec1730aba)) (q (w 0x2b8c324455d8ab2 0x225e2f589ce8fbb 0x1b8437587a30411 0x95c17580849193) (w 0x274766408584b2 0x2f4610a86be9333 0x1f9a65cd0271219 0x21a411487930f9e)))) (q (q (q (w 0x1e4e4a1834510a2 0x21460b08b7f0f9d 0x1adc35f8e6320c1 0xd244a1400b8016) (w 0x4740f3885099b3 0x214271bccd9124e 0x2662428ccd9023a 0x4740b18dc110da)) (q (w 0x32436980b69333 0x1d3c36b8ebb209e 0x2ca42d684310f46 0x160c03f8b8b05ce) (w 0x218c49d890d1c8e 0x38dc4c3882111be 0x1f3c09481e3038a 0x4fc48d87931162))) (q (q (w 0x21440f281db023a 0x2664362890c816f 0x79446f80b71c6e 0x214408e87931162) (w 0x19844a140b799b2 0x2de05b891b0193 0x11b2369c5751921 0x83c52446d7887a)) (q (w 0x1844194832b06da 0x54462181568f27 0x11d45fc8a2c8f9f 0x214670885810afa) (w 0x36d24ccc11702cd 0xe0c1d94a2d89f6 0x39bc03187a09493 0x31ba621c1651662))))) (q (q (q (q (w 0x17ba3acc7150eb2 0x1c6a637c6350476 0x3a646f884b7094a 0x238c51d824f090e) (w 0x23043368a49187a 0xba43e98611116a 0x184467d8bf8894b 0x380c1e784a491c7)) (q (w 0x22cc17487d30c22 0x160c4bb44a58446 0xdcc18681908fa7 0x1e7c81f88509493) (w 0x2d143a682431923 0x75c09982df0606 0x4cc648874c8487 0x307480b802a8607))) (q (q (w 0x21443d1873b0dd6 0xf4c3888717070a 0x4cc0eb8a491d0e 0x84c11188b30486) (w 0xc0a015c8c1116a 0xac3a287490096 0x84c45a88c103ae 0xae09982231166)) (q (w 0x542025c1331f99 0x40038133020a 0xcdc0298b168003 0x1b844ad89590676) (w 0xe1413d86df0002 0x3a1c1eb83d305be 0x60998a490096 0x25fc19b865712d9)))) (q (q (q (w 0xcda003c6e112b6 0x12e4ad8959162e 0x5440798de311d5 0x84c01588bd000e) (w 0x1e11188b30266 0x185c25b8c6508e9 0x2ac470c804b12c2 0x195c3a28747207e)) (q (w 0x4003819107a6 0x22cc10988b51182 0x10e2000c1330446 0x22cc2b485c106b6) (w 0x15ec4bb40078446 0x724404884b000e 0x22f400081c503a6 0x88c45982130056))) (q (q (w 0x22ca000c0391056 0x23140008223077e 0x1d3c6d54001975e 0x33428740078ffa) (w 0x1f4c109402b88de 0x445e8b971176 0x82201cc2231166 0x14e3a2874d0f3e)) (q (w 0xae2fb84190055 0xac45f84a51189 0x3360ed81668057 0x4124003c00714ed) (w 0x88c4598001117a 0x20ac4db8b971176 0x22e401582130072 0xae01c882b136e)))))))) (q (q (q (q (q (q (q (w 0x88c45980011f75 0x20ac4db8b971176 0x3d12015c02b0072 0x76c0b38161143a) (w 0x20ac4f3802b1096 0x19544b2402b8072 0x160c66f40398f32 0x84c60a87fb0f3e)) (q (w 0x445e82231166 0x60158b971176 0x26aa015c3bf1a3d 0x3662082c57d0a0e) (w 0x13542d642098a96 0x88e0898fc68427 0x3a7c2e0853f2145 0xe1452285ae8487))) (q (q (w 0x124433e43038a96 0x1c9a1adc5470b4e 0x74418144398c32 0xac61588bb28607) (w 0x365a248c12f1eb1 0xa5c57244a58ad2 0x70225bc6490c9e 0x231a36fc0b907be)) (q (w 0x133448340018002 0x1cec3858c5e8e4f 0x2a6c00042398472 0x20ae1d180009013) (w 0x204a425c49513dd 0x4a47bb8dd103c6 0x195c3508337121e 0x1fe473a896d1236)))) (q (q (q (w 0x21461df874b0e6e 0x109c13a8f6908d9 0x1f1c2f78c3d046e 0x26fc2fe88510f6a) (w 0xefc3bb88a3014e 0x6f23bbc5cb0c62 0xbc33b4851838a 0x1594703850e9167)) (q (w 0xe7c17f83f2916b 0x58405083549173 0x4f479a48bb82be 0xa3c2cd877a917b) (w 0x22144f1817102de 0x22fe05788bd03ba 0x1442460c62f1c89 0x2b9a0d2c1a1034a))) (q (q (w 0x348a462c58f0b2a 0x165c57348c7828a 0x34426849078b32 0xb4416a806701a3) (w 0x51400c81c10882 0x2c840d5877b02e6 0x2fc0d280ad03ba 0x6ea220c0b1120e)) (q (w 0x241c2208199118e 0x2fc05680b103ba 0x231e3e988388883 0x24740dd8965917a) (w 0x15d42b481991262 0x1bd416c8c7c8333 0xb3c06f49ab99fe 0x26ac48e42cf89e6))))) (q (q (q (q (w 0x15c0308839059e 0x1dec00c81b1117a 0x77405f81991642 0x5cc05880ad034a) (w 0x34602d80d08363 0x34403384c301bd 0x70416882d50596 0x1dec0b980190362)) (q (w 0x7740cc8b210356 0x2fc0d280ad0162 0x20e2033c4411222 0xb2c16488bf1356) (w 0x247448880bf015a 0x6662b08b3281a3 0x166c067805905ad 0x33e05f81b50366))) (q (q (w 0x37a0d8c089118d 0x15d449881b101a2 0x244405f80cf0356 0x133c462891d0882) (w 0x6940cc8ae7098a 0x33e03380b103ba 0x22f4068ca2b1985 0x15d449887d31072)) (q (w 0x2474067877b1642 0x11044888067118a 0x69405680b103ba 0x24440788c9880cf) (w 0x6ec45e88390fa6 0x34441c40cf82e2 0x6e2068c1b70fa6 0x241c48880d112ca)))) (q (q (q (w 0x15a4498891d019e 0xa3c0b881ab0aea 0x2b4057888500ce 0x6940cc8ae70182) (w 0x2ad2033c0b103ba 0xc1c71384df1d4a 0x24bc5848001125a 0x1f8c3cb83c30b4e)) (q (w 0x20e4336873108fa 0x15d409488bd1262 0x5bc59081b90a7e 0xb5c11b80590ef6) (w 0xa3c17c82b501be 0x131448e89111752 0x15ec4628907099e 0x12bc05688ed1252))) (q (q (w 0x6940cc8ae70182 0x23544ce80b103ba 0x33e44280af00ce 0x15c03084c701bd) (w 0x70417c816f0ef6 0x26740678e6d037e 0x2b9c060806711aa 0x2bc0ee88850332)) (q (w 0x19e0d280ad0162 0xce40a98251063d 0x229c39d86eb0d92 0x1aa4460834d0ffa) (w 0xc1c2288dc91262 0x231448e900711aa 0x3e62067c9071222 0xfcc1f680cf05ae)))))) (q (q (q (q (q (w 0x2bc07981a5110a 0x20e480388d500c2 0x4462891d022e 0x24440dc81290246) (w 0x1dec05c81bf120e 0x64c0ee80ad021e 0xbe2067c0b100ce 0x235406780d19752)) (q (w 0x4a448e8911200e 0x6fc0dc88c5120e 0x69405881dd110a 0x2e409180010326) (w 0x2b4033810f0ef6 0x247467f8910819f 0x2472078c8c5120e 0x5144888cff0b82))) (q (q (w 0xb6406980f10376 0x64c0d180b103ba 0x1dec05c81171072 0x23540568067021e) (w 0x2bc44280cf133a 0x13ec212887281a7 0x1e243fe8e2d123a 0x244406d87390e76)) (q (w 0x4a40a2805712fa 0x64c05881dd0376 0x48c00081171072 0x19c087877b0172) (w 0x267446a83b7015a 0x34c0578885019e 0x24747c1891081a7 0x235406988c5120e)))) (q (q (q (w 0x20e400080cf133a 0x221403381170246 0x1ef2033c0b1015e 0x2d62067ca0705be) (w 0xe92069c1d7154e 0x267473640db8792 0x2bca078c2f905fe 0x2da20c9cfbf0392)) (q (w 0x42c3d041a39706 0x6c65eb8dd3034b 0x2dfa0d9c5651afd 0x272c000415982b2) (w 0x217c2258a90836b 0xfdc1f781f1076e 0x94746836d05b2 0x3dac49688ad047e))) (q (q (w 0x206a0dbc34f1cf6 0x38ac16c82970c36 0x3a3411f8eed004a 0x7c40dfc66d060e) (w 0xd3c10b8a7110be 0x248c183893302d2 0x1a8c4a0866d0d4e 0x4f47b34251836e)) (q (w 0x1fbc3648321041e 0xb26183838b149e 0x3cc164811710bd 0x17f47ea8b3f1ba2) (w 0xd3c0a38251115a 0x1a8c4a086a71246 0x94648481e5036e 0x2cba164c0911aa5))))) (q (q (q (q (w 0xb243d081070272 0x37340b042cb9662 0x27406a42cf860e 0xb2416781390f42) (w 0xe2c52787ef0d92 0x17dc33082cb10be 0x25040f28251125a 0x6dc35386a31246)) (q (w 0x1e8206ac909069e 0x94616481b78272 0xe8c35185dd17dd 0x24241a782c88597) (w 0x4241288160859f 0x469e82cf0f42 0x794484834f01aa 0x217c0918d1681ab))) (q (q (w 0x8fc398879715fe 0x1cc42f58a5a859f 0x26cc3cb895905a3 0x217c0e5854b15fe) (w 0x4416788ad0166 0x198448b85830cda 0x2ce1a182cb1282 0x3a0c2ac8d2d19e5)) (q (w 0x248c353866b116a 0xd0c484883f0166 0x2d92165c0d50002 0x24b44c784530832) (w 0xce43998d071432 0x20fc0998307047e 0x22b406a82cb10be 0x24b2167c909041a)))) (q (q (q (w 0x33cc19c855d1a0e 0x1724101823f09ea 0xb3c18381330ad2 0x1a9c06a883f0596) (w 0xb3e484820d115a 0x34ac2ac856519e5 0x163476542d58d4e 0xb5469585c30b92)) (q (w 0x242435382cf122e 0x29bc60585de859f 0x296c21384191b8e 0x341c3c4892d0bee) (w 0xc4411f83390e72 0x245c0998307115a 0x248c821883f0cc2 0xedc06883ec85ab))) (q (q (w 0x198448b85830d36 0x25fc332866d0022 0x1fbc527885f0e4a 0xb5435189410d92) (w 0x22b47c6881d1212 0x35441f82cf1246 0x34639686e90596 0x2ec06b81a10a21)) (q (w 0x36bc65587a1011a 0xe941f386810a7e 0x19b400880d106da 0x1b243f78a4f10be) (w 0x242416a86a31282 0x248c4568f8d103a 0xb2c06a883f059e 0x316205dc72d0dd2))))))) (q (q (q (q (w 0x85c44587751096 0x3cc07b8dc7125a 0x1e82068c9411212 0x2ea0d0c121021e) (w 0x1acc3d587ef01a2 0x2504336872b0d92 0xb3c16a88ad0d46 0xb2c48480d5107e)) (q (w 0x34609089868177 0x1064287857314fd 0x6fc49682ff8bee 0x22b44a088f31266) (w 0x248c16a86650d46 0x242416580d5059e 0x3f41c58dc28747 0xf241d1885e8793))) (q (q (w 0x1a8c4a0883f0176 0x35448482cf05aa 0x2ea44f440bb8596 0x370c1b683a387da) (w 0x2dc21e4c34d0022 0x36144b489b30712 0x11062c1866d1506 0x207405283011ef1)) (q (w 0x14fc70f844103aa 0x3cc6e38511125a 0x11f41db83c30792 0x250447985830266) (w 0x198448b43c98d46 0x245a1e4c3c90883 0x2564685866105a2 0x160c22042d192fe)))) (w 0x25041e4872505a2 0x2d18d46 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(2,51509734987502575367690101888523583492),(3,4612122915424361062417),(4,1135034664815829188),(5,32154296157679423409373186054131757113508085415940),(8,163),(9,981897982155833478),(11,7268791877096472420489),(12,119860593524871),(14,119860593524883),(15,80273342496881),(18,55529364168745),(21,1441205211435073565),(28,1589839394113216572),(29,56825601668094157741260933),(33,128106527760532),(36,123709488152729),(37,1860034479557951510),(41,1445708812538994720),(42,67103094448295342832271508),(51,1026907036435193956),(54,10330568516987066195975),(66,49183727934602858485059269188141498372),(67,178283314408939000453610389508),(89,9187347842948758511641),(91,138550613057660),(93,9187347835805154279496),(98,67103315809224227145515142),(100,16913195132),(102,828748653367820424),(103,148380726276937133354443399985792811409452),(104,13490167941),(105,279803768724151304958333386777),(106,1121502420355907656),(109,869299744127860893),(110,7674638256168252833927),(114,1033125767164584837124),(116,126033542186047456325828627),(118,67103500542402082072862854),(119,6936696433976968110220),(120,549703714644382321117173522574),(129,1033125766064871882756),(130,3579082731498989207584),(134,118209647976595),(138,999920074092650643),(140,6789217058628868120709),(143,1117016417478754461),(172,6789217054780443140229),(180,67),(186,14905469169393964777511),(187,8191075029339883053191),(196,703177750596666467320108105748),(200,2398355985747843219478),(201,19647332181191590783664148),(204,986391683225854100),(205,9445872482559229968537),(207,292760366809874440),(208,10537312390),(209,1720571877820973126),(210,84122639843460),(211,14020088508101261893661),(212,986376289861664908),(215,8117414157133615865989),(216,139103321661574),(217,123708816654469),(218,1153058405080047668),(219,84122774061188),(223,32071357757856762755511657272462188585),(254,8301863588419735814289),(256,614079015092344711674588217492),(257,1153045214430617760),(258,140752589643936),(259,307041169708493862060008423452),(260,12987070831176628543513),(261,11806425149670160539665),(262,1121520015763841193),(265,12986944728737727979552),(268,10330469437794794242065),(271,10773132750418941878276),(272,10773348923201055662084),(273,5903665252851260727429),(279,8560320674032574939270),(280,5111741693516869019157902449246373),(281,1026915284316102788),(282,1026919682631049348),(284,1950086129596571684),(286,3468379744108309454855),(289,940902440125533548230730555457),(293,11678310534),(295,563012082607046697),(296,7416419867933875036292),(297,8412530502476195242009),(298,86321931657268),(304,1008912431551160473),(305,10920801280799883427865),(308,109957673000977),(309,1335320),(316,122113314206249757130006560),(317,1806001728584532012),(319,15100977309),(320,1544801748974714930),(321,212949263467218831024366600196),(322,1391667813751791620),(323,864795044384989340),(324,1860038328989589542),(325,4611978786491584479254),(326,114912388505734),(327,102266259734690),(332,9187491968584946090036),(335,1603336999258267693),(340,584376917663376681140430995624),(341,1000371008327802053104945807404),(342,918838238302544004),(343,9335079425376905306260),(344,130302598029444),(351,170427658133519),(353,1711436585126035507),(354,196819158556719),(355,129359121261711106125381646),(356,905324690909896839),(357,9187347831403886215220),(359,9187491964737125482568),(360,349851649493335772219062683382507863711769),(361,15237560097920202039335),(362,633900564011432386074531201077),(365,1441187618040913952),(380,869296994543485073),(383,1135044010664599709),(385,63145470000283397004500115044417675293),(393,13134568224770388041779),(414,29319661174411294348271641),(429,114860939934234693262360653),(431,170428396429334),(433,126035017979635242799349786),(434,900821092691943571),(436,77379554490073567854813330),(437,139101174456467),(455,3910993503941543952412),(456,307041168638452088749129302044),(458,9445602261633315610769),(461,1139514621721690274),(462,9445872497402972487837),(465,477902286077393007962693566621),(466,869298643609600157),(469,37783433377471237355864141),(473,563012082606768176),(474,1153045213423935648),(483,68727060570165),(485,8191219155523746316430),(487,1616860993286873153),(490,34155622684767196247490577),(494,515041394061004091374806638734),(498,563003284097769513),(508,9187347829757370876052),(510,15090976935049859096580),(511,1031445275578318996),(512,1712333),(513,887298196832829572),(514,6973432263148120498208),(516,202317320953929),(518,14020390286112150470763),(519,1459208065542299657),(520,1459221259950268420),(523,1044947826981871749),(530,1026932878649892996),(540,13577366650331427348521),(544,16711024726),(545,113263121064070),(546,117661570228358),(549,1400675013006532637),(550,1139536063473451095),(551,227056735010878),(552,15906668685),(553,138555177050236),(556,508962289538834470),(564,13490135173),(570,15053020595190753755202),(572,1612350795582988361),(574,563001636306796566),(575,932334193106534532),(577,262460819671553603842240454660),(578,1013423726082072711),(579,14056927951404959309865),(580,1139534415414304913),(582,4612235513113841639501),(584,1261048029516038151),(589,1026935627428962436),(592,1679508),(594,1013431975908974737),(595,1067476821644779680),(596,9335065917328412975266),(597,123708548292741),(598,7895909108658213396501),(601,1657386791655301168),(602,196819158704207),(603,61146779990770190921103793021832724496),(604,2251609936497299083896645445173292),(605,1860048774350102601),(607,1117016417277452433),(608,128452427041132916653998094),(612,328790262736429063),(624,12987070831176427241489),(641,123159329702032),(642,1117003217700716560),(645,123708212748441),(657,1540298698364862486),(669,127558718234757),(670,123709958086813),(681,1567320846489067548),(682,307041169708493860410606764060),(683,103366241058963),(685,1153060607929073883),(686,125909182669001),(689,139103120875677),(693,465523892186404555211658022938705217830956),(694,1135044010664624329),(699,9335083938325132976273),(709,274854728797776962301364633666),(725,34155733495824480477560849),(729,1139534415749677217),(731,4169356013962476527624),(732,2256099848174853617755014588941136196970972809839218475054),(743,59153140828614983371089976507165425700),(744,14056914439506095644745),(746,881497936505247464562423439365),(747,227057339318337),(748,9445602261633785413789),(750,77380587629359778128920757),(756,11363433064927097757716),(758,108210888628095210616373320),(760,391853303111426070),(762,4612194980714644938788),(768,11363649245956354228265),(771,59152937974807478921969944492704645156),(773,279803768724151286813908172808),(774,1958079),(784,277331515939669825596911108140),(785,9187491980684071280797),(786,307042076661112988414421516332),(789,15680777423668334043177),(790,138554371571884),(793,1612350795784314959),(799,1958094),(800,508960090045882400),(801,37783101119885884734742548),(802,1603350194404761668),(806,11843318662559812943920),(815,69952773394358380187920401386791182358),(820,1445717610175758384),(827,262470492037476336092465086468),(843,210014908981327),(847,4612122919271846379549),(856,1751936540138848260),(857,3481897),(858,1769950938648330244),(859,1787965337157812228),(860,13208323652227797712937),(861,1751958533056086060),(862,1823994134176776196),(863,1842008532686258180),(864,9298280535363058737288),(865,15385147558008749203476),(866,436896997510225961),(867,7895967656007152246870),(868,3547445),(869,209464347377686),(870,188570942292006),(871,3350793),(872,3350797),(873,139101375733917),(874,3481873),(875,8560226112736668483719),(876,1769972931565568044),(877,12987016787982040137801),(878,479138343962291102634094280808997119688736),(879,636368282696950539571294249095),(882,3449113),(884,3514649),(885,3547417),(886,3219739),(887,3318043),(888,3350811),(889,3416349),(890,495449291163705369),(891,3514653),(892,3547421),(894,1135044010664796361),(898,3449129),(899,14508622630536774728990728),(901,3547433),(902,128452426897000134244352014),(903,262472305979671133941301526556),(904,1783483730447679532),(905,14499618272979467206722),(906,1819512527466643500),(907,1842030525603495980),(908,12876304794493026664514),(909,14942340130748496445506),(913,123615026459538941398024208),(915,13423403151),(916,3121461),(919,7564070381717485133959),(920,1860038328989302809),(922,487303126926402423054669378816728260526124),(925,3547447),(926,62128715915337),(927,1802261),(928,67132261031769992436841700808414363654),(929,10330415388002196004872),(935,3547457),(936,3252549),(937,1153058409174016169),(938,4259929636046356571904250721163467710878253122),(939,7121204408760111628421),(940,262467771732989741396790706180),(943,3318109),(944,34156249986663390040768556),(947,1481746407194722384),(948,3481929),(949,279807697917532495987616301081),(951,1878068121400131634),(952,1896082519909613618),(953,14610298737421724516418),(954,1333088032106160135),(955,5050849890401391604887635712720961),(956,756685010740740136),(957,1026900988382969956),(958,59485184138904297180464477873870585900),(960,29319919527919614859411478),(962,3449175),(963,11806479192865823432752),(964,3514711),(966,8191322755910046236806),(968,864771401797632064),(969,55617266090229096805867612),(970,1121520014622662780),(975,3514721),(976,9798992004),(979,3416421),(980,3449189),(981,3481957),(983,262472608284849956900372332588),(985,3449191),(986,3481959),(989,34155733495852522185310281),(991,963850593599782998),(995,3481969),(996,309519165960660268824102510624),(999,1012719580152844817852717539348),(1000,1008890439170834528),(1001,563003285574262809),(1002,657604719426961424),(1003,15385071001762416369684),(1004,13134969048988199067689),(1005,1032535088169139764695795048484),(1006,61146779990768680132836224800051904558),(1007,51177427936563469212387987540404125700),(1008,51177427936563469212387985891740778502),(1010,1715933587817988144),(1011,68916188137913341705371796),(1016,196271215091774),(1017,136354073264332),(1025,1333140808999944228),(1026,4612194980714644938793),(1028,869298643609600052),(1030,1153058409375342745),(1031,138554371571901),(1042,197370525392990),(1043,279807697917532493240246599712),(1045,139101174472756),(1047,53332152950809),(1048,563003285574238233),(1054,210019539722353),(1058,15053034108739421585474),(1059,170981642190886),(1061,1711436586065436741),(1064,999903581216882721),(1070,18777495598732707710884520403124232238),(1074,1031423831812808851),(1076,136901345706137),(1077,1153060607593382089),(1078,905324692319305875),(1079,9298280535364602503364),(1080,139104932864184),(1081,15101100189),(1082,810733705035423879),(1083,1139547607875887252),(1084,508962286787174420),(1085,4612235510912603635741),(1087,77379665039929774036516880),(1088,14456814951072598404406563834676953092),(1089,9445602261634590310416),(1091,9150490364358582894632),(1092,114859316620751259287593005),(1093,1603336997244936233),(1094,14942159953224739758086),(1095,279794096136858633875023380488),(1096,140754468380829),(1098,170427658084374),(1099,115465033769529702011428886),(1100,29319845686869884097708052),(1103,756688860038086696),(1109,828750302903738518),(1113,262470492037476336092465086485),(1114,140752589529248),(1115,563012082606850113),(1116,77378373754332165681971345),(1117,614076294566438645148876439697),(1121,508960090045620249),(1124,1265564827444174880),(1126,106389641527148872808505361),(1132,4612194965321817595929),(1137,8276163990502839726534314276036674),(1139,101167217844357),(1141,810733703222796349),(1143,1153060608130384076),(1144,4501500985682296021017),(1146,140754468765916),(1148,136349240836228),(1149,1441214007527809041),(1150,366468034729754582889110405137),(1162,13134644792563807461417),(1168,1585320401323090000),(1173,227056735207465),(1178,421967748591690495735579832242329492824068),(1180,197369719693334),(1182,129757741613093),(1186,12987016787981905371153),(1187,1540284404713799759),(1188,9335169523751355654197),(1189,2892057),(1190,210015110283326),(1191,4612163435725574111261),(1192,34156213174253781957345348),(1193,28412966809682178847457300),(1194,28412966809682178847457288),(1195,9445602263833815302289),(1196,3383639),(1197,3383607),(1198,2287567419519688425480),(1199,2287634973514098982932),(1200,3416445),(1201,3121505),(1203,37783433354953239218593817),(1204,37783433323428041827393568),(1205,6287809440369762416709180925820934),(1206,210014909112382),(1207,4058720597062372016160),(1208,3468379716618840866835),(1209,262472608284858969597722222636),(1210,194070111043606),(1211,563001636306821145),(1212,14647043593583743614985),(1213,232759023736076107085114449942),(1214,170428463489046),(1215,3383679),(1216,3137917),(1217,84122774044758),(1218,1013428127551529110),(1220,13490364549),(1221,3121521),(1222,37783433377478385121067088),(1223,11363757328498918924313),(1224,26296830094016060927975446),(1225,101715093749800),(1226,1157564209166024768),(1227,1157562001754161216),(1228,828750302903738504),(1229,1013411081497002120),(1230,106115691282594),(1231,869295893421146248),(1232,10920981420936486133777),(1233,869287647083937928),(1234,14765432985),(1235,136350247157824),(1236,126035128835757662777286697),(1238,9445854489600122683432),(1239,4706083587042561680726951893991556),(1240,7416419872882147139732),(1241,4501501003276764282912),(1242,4501514514075646296096),(1243,101715093651496),(1244,55616233081574214498517032),(1245,4612235510914549817373),(1246,3210012724991264759828),(1247,1153058407294894249),(1248,1044961021121839240),(1249,210014909087809),(1250,29319919527907518755242016),(1251,1445708813008764960),(1252,2629941),(1254,101709120864280),(1255,14094852763866106617878),(1256,1139547609687924917),(1257,15101173961),(1258,11806353092076122742801),(1259,122060220735623),(1260,210014908956737),(1261,1153058407294869673),(1262,3137857),(1263,563012082606768166),(1264,15385147558008749203492),(1266,833251703238492188),(1268,869296994543542434),(1269,120960038019220),(1270,122060220457095),(1272,139102986403949),(1273,756688860037414952),(1274,1724940787072729168),(1275,1616854396015837264),(1276,136349710721076),(1277,292761466791313440),(1278,3468379719917845553172),(1279,1121522215256924358),(1280,105562780344361),(1281,1031445274437066899),(1282,84122639663156),(1283,262470492037476332793191841836),(1284,136902620135496),(1285,103366442524819),(1286,896315842521899142),(1287,8449514118148882112681),(1288,309517049787010571166800003101),(1289,1153045213155139729),(1290,16979828884),(1291,1044947826982305928),(1292,3416373),(1293,3578961113414436593686),(1294,10268778629),(1295,112713432014995),(1296,1724914395571945504),(1297,62128715735081),(1298,7895931627206777421888),(1299,29233155004771096251301176074144553634511502630918),(1300,1013396238090027144),(1302,1013431976714641553),(1303,3383655),(1304,563012082606710825),(1305,210013231210558),(1306,4612194985664729186352),(1307,4169459608299785142320),(1308,125908846977172),(1309,563012082606784560),(1310,14765236377),(1311,14094852755069543628822),(1312,703187724824897537175839735820),(1313,945844527621631466694599745649),(1315,37783433305389451108917273),(1316,4611978786491987132438),(1317,1391681012522254396),(1318,37783433282875301464145940),(1319,1711436584387518493),(1320,112713432014996),(1321,309519165702432890982991708228),(1322,120956547833989),(1323,1711489367120257146),(1324,4612235516961863745596),(1325,1540284404713701401),(1326,170428664791078),(1327,1855518784765788192),(1328,292766964483670048),(1329,1153058409375244441),(1330,3732359554131425573421058676301860),(1331,941321049181356124),(1332,2629929),(1333,128108407095337),(1334,14765432979),(1335,127558718398628),(1337,262463237744553761984097738756),(1338,3449161),(1339,1720443783642538049),(1340,3137847),(1341,549490835746865190),(1342,4169459604451024707606),(1343,1135034664815788228),(1344,1337631219118637104),(1345,37783433305411993916112928),(1346,37783433305410893599178784),(1347,169328817643556),(1348,11990861078954968186946),(1349,67077591777318),(1350,1139538264443166921),(1351,175926222913568),(1352,170428463489062),(1353,196833385521199),(1354,4501442454832206561312),(1355,2695479),(1356,1724931989905834064),(1358,10920927384338698674214),(1359,170428664815654),(1360,208915598639164),(1361,1387199404939059250),(1362,37782916796576829731733536),(1364,4612122918174616682528),(1365,19647332235247982129446932),(1366,12987016787981905764384),(1367,1544788004811014176),(1368,37783433354935644885319712),(1369,37783433354935644281241632),(1370,3468379744108309430294),(1371,14020088513050473668653),(1372,12987070831176427577376),(1373,3514697),(1374,24181209932205710035435528),(1375,1153060608466002139),(1376,1387212592636117012),(1377,9445602261634255175837),(1378,12987016787982039916561),(1379,1950085029682266120),(1380,238048428572710),(1381,12101573072442572193800),(1382,99136086609449551411879961),(1383,29319845686892426971840520),(1384,12101573072442572193860),(1385,8560118005452541141029),(1386,940942028867029695485570678852),(1387,563012083076808752),(1388,3023201),(1389,4169450602750603173905),(1390,34155733486834876428845064),(1391,14899962013),(1392,2531609),(1393,279807395833728110513388732462),(1396,24181209932196912868540424),(1397,71333560125763489279221905),(1398,1481701871268823048),(1399,227055459901462),(1400,900799097895395409),(1402,756683907134595081),(1403,279803768023161519357078741012),(1404,29319845686869884097691656),(1405,864776896871931929),(1406,28412155116929533650141204),(1407,12987070831177568067609),(1408,47833453740057),(1409,12987016787982039588881),(1410,19647258394216945212882952),(1411,19647332181193240051105812),(1413,210014103650355),(1414,130579668687734103938957320),(1415,170427859410966),(1416,761877),(1417,106389641590200916993515552),(1418,986396082614501511),(1420,932334193576419462),(1421,563000535318757408),(1422,10330415389651463372805),(1423,684600475513331736),(1424,990895282853224595),(1425,1072075721021279122924192833544),(1426,1396163716797767705),(1427,15790975927630359339028),(1428,29319919505397767626555414),(1429,125908846542981),(1430,963862685744357416),(1431,86321730322579),(1432,7416419867934143488133),(1434,1153058409375146137),(1435,999887088206897294),(1436,14020088513050473963612),(1437,14020088513050473570349),(1438,4612122918174616723516),(1439,9187383865151929393300),(1440,8191075030989150511246),(1441,7637744768020833730696),(1443,1013430876867526816),(1444,13023964316573926596644),(1445,14765162565),(1446,10920981434130827100196),(1447,8302025743298712887456),(1448,1661854653530554376),(1449,11806479192864883712025),(1450,3137895),(1451,3726548576804404535316),(1452,106389641527147772022104089),(1453,1337586683192967176),(1454,22064667280066536146149396),(1455,10920801280799883444249),(1456,1860047125082587158),(1457,633883637795502616463772221585),(1458,16980385988),(1459,12101573059248230899720),(1460,210014909112414),(1461,1607853794636169276),(1462,1265571974269681686),(1463,1540282755445891091),(1464,4095582550115855319084),(1465,140754468700361),(1466,9445602261634590720145),(1467,62129185472553),(1468,309519165886850777280309231657),(1469,563012082606669862),(1470,828754151395762311),(1471,828761847977156741),(1472,4169459615997775708196),(1474,563012082607030352),(1475,279803767727882993844539785224),(1476,1139534415212847257),(1477,3579060206902842753046),(1478,1153045213624926303),(1479,62871706577752443885592712),(1480,9445746396066401747101),(1481,14020088513050473963580),(1482,1153045214429585441),(1484,4169459615997775872048),(1485,101165808427141),(1486,1932061834005872648),(1487,103366442524825),(1488,140754468479133),(1489,636367678234040732257176682636),(1490,140754468741308),(1491,139103321989308),(1493,117661166862407),(1494,13154820249),(1496,99140034136120129107468309),(1498,1013430327111630998),(1499,77378373727299019824046181),(1500,515043811359164434478686937128),(1501,1135012671898640540),(1502,176478999003198),(1503,4169292961917285048328),(1504,196819964174374),(1505,309519165702428384634584989728),(1506,202317723697200),(1507,11806208975237504278545),(1508,6789090951241090170896),(1509,684626311486185496),(1510,8781650092015966797969),(1511,67077793103910),(1512,123615100264526885496700934),(1513,77379554359465331444252834),(1514,140754468741321),(1515,16980385940),(1516,1139516821281816738),(1517,8560221605838372503688),(1518,1013431426019033128),(1519,67077793103913),(1520,210015110414398),(1521,9298059818841827450941),(1522,139103321890969),(1523,15100780697),(1524,8560118005444689322021),(1525,15385147566807594008612),(1526,12101573072442572177416),(1527,9445872501801958703285),(1528,262463237744544753136515039236),(1529,1787965337627713540),(1530,7121289990348714803263),(1531,196820165500969),(1532,123314603042287727034376258),(1533,208924121587772),(1534,13577312605488041173069),(1535,10330361346456203501573),(1536,139104932864201),(1537,1711436585461653564),(1538,111230510447942460804563023),(1539,11806425149670160670752),(1540,7674777890300112208007),(1542,139102919516317),(1543,3023129),(1544,118208037290131),(1545,9445602263833278414911),(1547,4612122919274463871008),(1548,10330505461644010897415),(1549,16980222153),(1550,170430141284371),(1551,170428463259667),(1552,1585320401255530525),(1553,12618969110135473422358),(1554,88514981232656),(1555,14765432989),(1556,16980025501),(1557,8560226109437932544153),(1558,196819158614057),(1559,1153045214564450461),(1560,118211393142934),(1561,136354408882380),(1562,169882130620457),(1563,1711436584052031547),(1564,170430141087763),(1565,24025899075),(1566,196820165500998),(1567,981897982156210240),(1568,1396163716596441095),(1569,60755865068526755334267016),(1570,1657454962584436816),(1571,1711436584052023325),(1572,74961075566961964667256977),(1573,210014908588079),(1574,1711436585461653596),(1575,13024392145892263796744),(1576,64987400661665223802011784),(1577,136353871487108),(1578,210027525054511),(1579,732948758531360015135107252228),(1581,107602810669858705757347881),(1582,170427591024662),(1584,8412620622303874842777),(1585,940931148534558564588571697184),(1586,1711436584253612092),(1587,8301904129062719357064),(1588,106115490029721),(1589,13209454079376720781344),(1590,170430946590742),(1591,1612350795582660649),(1592,195720318328900),(1593,8032705744873831707113114852130845),(1594,168797668150216573936684183442075429158916),(1595,25636462686),(1596,63472786966907651102848931733105393708),(1597,12101424440460527869977),(1599,14020088513049668231213),(1600,1950127362490720288),(1601,108312969494662),(1602,1333105624627839001),(1603,1333088032240345093),(1604,1008890439305035872),(1605,1265537886321950728),(1606,14508622630536774728974344),(1607,14764515349),(1609,118207567093831),(1610,210014103388219),(1611,210015110283329),(1613,8043748802220925706402),(1614,1044945627757215825),(1615,122113314174702019414401056),(1616,10330505465492771381255),(1617,544722937205041189675008729096),(1618,4501428928088392564768),(1619,1445681871416770568),(1620,19647332181198188725927944),(1621,14765236371),(1622,36875705778900111823470621),(1623,19647332235236435579551764),(1624,4058707070319363227680),(1625,77379554359465328021217381),(1626,1117010918779699332),(1627,1950076232515371016),(1628,9298059801252393132119),(1629,24181209923189713613799432),(1630,139104865722574),(1631,121509860581509),(1632,1139540463197847709),(1633,125357748551812),(1634,122060220211335),(1635,7121204411509360500869),(1636,33249039131141550303870998),(1637,68916889267324277317238932),(1638,2941239),(1639,197366498344998),(1640,14942340134597927993410),(1641,14610298741271156064322),(1642,51681207738406),(1643,262470492037476332790977060868),(1645,14508622639543973983731720),(1646,101165338599536),(1647,12987070831177568362525),(1648,11806479192864413949969),(1649,8032705744873831626048321559461917),(1650,29319919473846178935898120),(1651,1031446924644434117),(1652,7121271974300132548756),(1653,77378632022261646301397008),(1654,8560226109435851899015),(1655,1657386790648406055),(1656,61147003104704680988997221355635703874),(1657,119860593524848),(1658,1000287590675154022842518306838),(1659,13614134027244725207072),(1660,14698127508),(1662,1044949476249747589),(1663,436896996973215769),(1664,13154820243),(1665,2398355979150169473032),(1666,4612194960923569815584),(1668,17614096554156082120614521895129235460),(1669,210015110414430),(1670,66498484090639526938181777),(1671,6493974569610130817159),(1672,103366442524829),(1673,1067478469435760772),(1674,1153060609539449013),(1676,170428664791087),(1677,170427657928711),(1678,51509734935509093607023667548965191684),(1679,11806353092076257116189),(1680,1117012568382750917),(1682,14020088513050138124341),(1683,828750302635163781),(1684,905324690909896837),(1686,1153045213558153376),(1687,563012083076792400),(1688,60479716868155),(1689,36876406899307695263318048),(1690,828750302635278483),(1691,66800826099900788803485832),(1692,122609909424262),(1693,562165247730158332890473501265652242513986),(1694,7416419879479216906373),(1695,756688860172288040),(1696,487803992264968770081652883496),(1697,495235562099890609634571075656),(1698,1603411766250586180),(1699,6641530496803094102081),(1700,4612122919272450531357),(1701,292766964685078550),(1702,7342560826347343609896),(1703,13577312604388260847633),(1704,55616786528941771397931048),(1706,101165338599559),(1707,1612350795582922825),(1708,210014304976958),(1709,34156213124709237045723168),(1710,15369732297),(1711,828750302635262087),(1712,689119468974743604),(1713,309514329740872988338164072470),(1714,139100570427549),(1715,125909182554260),(1716,1139536614571606189),(1717,34156213124698791014170662),(1718,1261055726567235592),(1719,1657421977235603564),(1720,4058725100662469214230),(1721,3210003713942310035476),(1722,549501284194697296),(1723,1802309),(1724,4169356013961335742481),(1725,1387177408666705956),(1726,4169356017811304136712),(1728,195720318328868),(1729,29319919527921814218211350),(1731,37783101264009320020279328),(1732,8052809885368284702762095335383058),(1733,936859236700397701),(1734,1540278906820018201),(1735,123709488234653),(1736,4612194980714980483113),(1737,71946615422696261560994911438455848964),(1738,1802373),(1741,30527332525343723781038102),(1742,10330568523584135995417),(1743,10330613566177009647636),(1744,1387137825576951828),(1745,1121523865665151129),(1746,210014103625815),(1747,26296534923590134860554248),(1748,13577312605486161862673),(1749,1441205211434917905),(1750,197366699671590),(1751,120959769223301),(1752,64987400661665223802036359),(1753,828746454143139973),(1754,1013431976714698897),(1755,125907571515539),(1756,106397573627091220791820296),(1757,2398355985748044521497),(1758,869295893421146260),(1759,869295893421129864),(1761,169328817643540),(1762,887310291930628229),(1763,15369576596),(1764,139104060145821),(1765,1013431975909367965),(1767,262472003526792244406432153644),(1769,16980385925),(1770,210014103412795),(1771,8302034753246343725201),(1772,1139547609687924924),(1773,139104932602013),(1774,170428664791062),(1775,9445746393866841620625),(1776,180758893067846718323998040081),(1777,15100780692),(1778,13154459781),(1779,96718677692073663508422681),(1780,122060220784775),(1781,170428664815638),(1782,1720437186572705854),(1783,6087934511562433011760),(1784,1711436585126060123),(1785,1153045214430617801),(1786,16979828889),(1787,10330505459994743455761),(1788,1013411081496985736),(1789,14698111124),(1790,11806208975238779346969),(1791,123709488177287),(1792,1013430876330598560),(1793,508966138299318320),(1794,51509734935511209227198982651962769412),(1796,1585320401457225760),(1797,9335174022963675234504),(1798,1396163717603172377),(1799,32039854985043497655459884),(1801,4612181467719021592608),(1802,981897982155882520),(1803,1013429776953188487),(1805,9445872497404113436834),(1806,34714098371530974360876913147404806476809793323014),(1808,6789194545579406041221),(1809,9298280511169976664088),(1810,13154590867),(1812,136354543149262),(1813,8187715631),(1815,12987016787982040014877),(1816,136900472651816),(1817,3969679664935280474793129573946818688950059052),(1818,1116979029519540358),(1820,1612342547567656967),(1821,8412679160296561352741),(1822,6267574085787558647063809985314860),(1823,25636356155),(1824,9187383869000824160409),(1825,170982246301761),(1826,1720443784515035223),(1828,508962289538809894),(1829,51177306242105847302383458256748167174),(1830,13577312605487772540976),(1831,1720435537305329726),(1832,968380035106021512),(1833,262470492037476332790507159556),(1834,58337201673477412225163406),(1835,20771337592410081520240228793716146205),(1836,11363649242107862130708),(1837,1153060607929049303),(1838,8191322730618124664967),(1839,7416460411875863240837),(1840,13577312605488510918735),(1841,119687567288493311217205314),(1842,120959769190533),(1843,1711436585125765173),(1844,517249969098023311461261407400700556984364),(1845,1396163717401845785),(1847,828750302635253896),(1848,170428463489065),(1849,123709756670112),(1850,210015110438974),(1851,1153045214564819145),(1852,139104932864188),(1853,1153058409174081720),(1854,163284255154217),(1855,210015110439006),(1856,309519165997544756919495245870),(1858,1661881595122647120),(1860,13577366650333441073200),(1861,8301904129062719258757),(1862,55528894365737),(1863,1657386792661942317),(1865,1477228511902638148),(1866,940945655644529074519124312141),(1867,905323042246492313),(1868,1819512527936544812),(1869,15385134050510213890067),(1870,188022797295635),(1871,1013431975908999325),(1872,8302016732800453058632),(1873,125908846616709),(1875,15089914069593136472110),(1876,1860038328989589566),(1877,292766964685078548),(1878,66498188942734347585355909),(1879,196820836663334),(1880,67103316025426146988507271),(1881,1860038328989589545),(1882,7416419872882147172505),(1883,1787976885251268612),(1884,869295893689606294),(1886,7121298999747529801881),(1887,17614319690372888063741565640026431525),(1888,11806208965891655467037),(1889,14020088513049668362285),(1890,8191340761509577040022),(1891,1013430876330262673),(1895,11363487112520941248532),(1897,7305658333200229924999),(1898,210013029638203),(1899,14610330271413866733609),(1900,10920657160113913782279),(1901,71635976111166526131118240),(1902,196819963920425),(1904,106113677393944),(1905,869283249036984348),(1908,88518202753052),(1909,106113677393948),(1910,59380406329385),(1911,981897982156013608),(1912,307041168638461097597651427356),(1913,14020088505352482988085),(1915,14905446628856040955950),(1916,6198808639032118452264),(1918,5756032705080064180249),(1919,195719848296484),(1920,88520954478620),(1921,88520953921552),(1923,1013415480079679516),(1924,76472675441733133644497041),(1925,11363649248705133297709),(1926,1657386790648414255),(1927,1720442135448633391),(1928,1860048774350053438),(1929,11363685274753373192237),(1930,1477231810236194886),(1932,4169459609949992132625),(1933,34156213124709234898108433),(1934,210563859267622),(1935,188573828235302),(1937,136349710737557),(1938,136349710737540),(1939,1261055726567235604),(1940,136354543165644),(1941,74961075454363176883257360),(1942,8191219157173013758094),(1943,58337681405931764137042065),(1944,1013411082570768519),(1947,55616233018523269959516200),(1949,13577312605488510509093),(1950,4169401057656271274006),(1951,9187509996730573037737),(1952,196820165476399),(1953,9335174021312796885161),(1955,4612194980714175078429),(1957,17614319690372887953074616395503091756),(1958,34154847921516098097430545),(1959,122113314206249757129834525),(1961,981896882443313287),(1965,8560253131035562279046),(1966,1612350795784314953),(1968,67077592096815),(1969,195724143591525),(1970,11879637126),(1971,8560118005452407636102),(1973,1153058407294771353),(1975,11363937476332505939988),(1976,77380439960798605022396440),(1977,32039855025575894636969988),(1978,13577312605487772336145),(1979,11806425167262682431505),(1980,7637857366808617689224),(1982,120410550632592),(1983,6815127335798129937043955002908697),(1984,864775251229179968),(1987,231996580512209646855947702481386629319701062641401862),(1988,1932095923027591238),(1989,15680241429890661425200),(1990,10330613552982870097937),(1992,1117003218775326857),(1993,227056735207462),(1995,18135842811238431282331656),(1997,423374103127572512),(1998,8264843959344669401113),(1999,13209201877794634932228),(2000,1153060608197370013),(2001,170981642190910),(2002,508958439100555305),(2005,1000352269977598010409617891360),(2006,9445872500151751557277),(2007,279803768797938281253037219872),(2008,29319919473864323226796049),(2009,11363757328498919055401),(2010,9150274191577006022788),(2012,1153045213558153369),(2015,10330469431197724491796),(2017,11363433067675876753413),(2018,702645111263600673),(2020,1612350794844676137),(2021,1000289707808124493122297569312),(2023,15089945617330784911409),(2024,1153060607929049248),(2025,170434436276277),(2026,761183661088899096),(2028,1153060608130424992),(2030,981899631423717575),(2031,1585320400987488288),(2032,16979828883),(2034,29319919473846178935914516),(2035,279803768797938268057018507284),(2036,140754468700269),(2037,1000352269977598010409013837856),(2038,8191286718314249896081),(2039,62568921720526574835605640),(2040,13577312605488510771273),(2042,14905446628856040898589),(2043,555404300915976843947222932127814867558466),(2044,14905446626656480772125),(2045,7305671852795540676743),(2046,1387141674538803220),(2047,96725429056282854917668884),(2048,125908712800453),(2049,106690655276233193636855816),(2051,436896996973256726),(2052,1540282755714834454),(2053,170427859460137),(2054,17614238568165740544017971682778382365),(2055,756683909819277361),(2056,7674566190327542120583),(2057,36391186522030295863961056291794813060),(2058,68627683109179902579236928475881578514),(2060,262463237855265752723526688774),(2061,1387164214594281513),(2062,419245490366227133614272204014627229769734),(2065,16980336836),(2066,84122639843440),(2067,62128917241929),(2068,47833453764633),(2069,195726291075173),(2070,18135842874288826065534996),(2071,3579060196456140087321),(2072,70125113957525223174881425),(2073,1117002668414541833),(2074,5838675975),(2075,47833655091225),(2077,9445746397716005118153),(2078,6641530511650326749316),(2085,1139536614907396302),(2086,1540278906215882774),(2088,12987016787980898795549),(2089,12986944719391476154397),(2091,10330613578271906013204),(2092,846779399837820634627183788036),(2093,8043721778971679006760),(2094,1000348642941646050462498267156),(2095,6789122479188066500624),(2096,8276094662233603991441753449431069),(2097,1010191112170163810792387452994),(2098,210014304952407),(2099,1365185175439622160390),(2100,1031438677367398553),(2101,99143871148963304418385990),(2102,15089733919008555704326),(2103,8449545644995675234440),(2104,1612349146114220115),(2105,125907571646628),(2106,13134568224772870938629),(2107,76473118411317472434397337),(2108,1010196854899879905402200621122),(2109,122603130511433),(2110,2150098845719558013830939430526982),(2111,37783470270965980770877486),(2112,1044949476249731207),(2113,25636487227),(2114,1540282755445891079),(2115,435607954930828453739312696836582212288518),(2116,1860047125082218503),(2117,1860047125082587199),(2118,693297202197227846362175053846),(2120,51177428023221085351112044226535464966),(2121,900825485100638272),(2122,29318849481636657039179805),(2123,7464206541237011115812727172841516),(2124,4612194960923569913897),(2125,633893309312767021187264168093),(2126,11806208974137992618001),(2127,911191574073109562025365282864),(2130,196819963944967),(2131,118207298977924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693760 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c2a58aa90881 0x2ec168885f0396 0x248c16a86a31282 0x354484883f059e) (w 0x19b452c40bb8596 0xb3e11f8d9a8597 0xb464c78ae10e85 0x2a5216acbf319a5)) (q (w 0xf262c187810caa 0x248a059c0b3107d 0x35405d80b303da 0x160c34f8ee88167) (w 0x7141e686a31282 0x248c3308917137e 0x2252263c20d069a 0xc1c6ce86e112b6))) (q (q (w 0x3ba441f81330002 0x131c45681c5079a 0x242406a80b30002 0xc1c16740b38176) (w 0x2ce05984408177 0x3042167c58f0a79 0x3443d044c7821e 0x1c32267c9d7098e)) (q (w 0xafc31e82451526 0x7e4617453d878a 0x177e059893e8b37 0x145a30dc02d20b1) (w 0x1a6e29f867b0fb2 0x2612386c56513d5 0x165c0e047bd8286 0x2bc278899d0032)))) (q (q (q (w 0x1cbc72a80d701be 0x1f660a2808d0172 0x210a40dc30b1d35 0xcc23f4885816e) (w 0x22f67048554912b 0xf6245fc0630381 0x3fc684464d8c9a 0xc7407b8e4a9183)) (q (w 0x231e5a485a8918b 0x249a483c97f1c89 0x2abc292496588a6 0x6bc590801e930f) (w 0x1f5c079869a9357 0x1a6e10b87a717d6 0x1f5e6d78cab003d 0x17224e5cb6f1b11))) (q (q (w 0x15bc34849e389f2 0x279e1c187168d23 0x1f6e10b8a190fb5 0x26a24f5ccdd1039) (w 0x24d4c7db0a7e 0x364448d425384a6 0x73c34f49ef91a2 0x29166a085169457)) (q (w 0x29666f389dd1299 0x281a538c07b19b5 0x15f48044a9b86c2 0x2aa61a18ce8954f) (w 0x18443d3896115a9 0x2b5674c8190955f 0x2aa600081231551 0x370a570c1331f7d))))) (q (q (q (q (w 0x1d346314ae586fe 0xe0c37186e912c2 0x2bce1dc8a4895cf 0x3ec2584c1b702c1) (w 0x10c42924b1785da 0x4dc30d4431826e 0x1e146f5831b063a 0x1ff43fb873b0d92)) (q (w 0x1af253bca771a92 0x3c2c74c8137005a 0xce461c831b063a 0x5a439d86c91522) (w 0x2cec7344b33860e 0x20d46d1890e968b 0x194c2eb87c09693 0x38ca2ebc9510c92))) (q (q (w 0x2dfc3d04b83853e 0x42425bfc139027a 0x1cec36482391882 0x8e610b830702d2) (w 0x2c225cbc13f1861 0x2ea60f18d550232 0x3afa08ec11d0001 0x194c32885d309be)) (q (w 0x28cc4ec8e3f15c6 0x18dc4bf87a70f8e 0x1d1c3a586050c72 0x5a41eb8cb10e8a) (w 0xaaa5d7c3bf05d2 0x13c4bf86bd1c7e 0x87410d80f90e8a 0x2bf41e98a610322)))) (q (q (q (w 0xaae0e8837d212a 0x1e424bac9751625 0x30fa20bc4170e5e 0x25423c8c4f509de) (w 0xe144784afd8c22 0x2ece77c88b09627 0x19b442a8b1311a1 0x2ece5d9889a9627)) (q (w 0x302e468838510a9 0x37c06c82a30169 0x4e00c8012816b 0x4a06cc9631899) (w 0x7dc4f14013803a 0x2e446ef80128547 0x2a3a0fbc1f70546 0x18dc4b742a38cd2))) (q (q (w 0x278e66987730cd3 0x197432a8e43066d 0x30648434b91877e 0x7240b487470dc6) (w 0x30562a68dce9823 0x313260cc545140d 0x28463368b931422 0x30be0ef899d0745)) (q (w 0x2ab4134c2691039 0x2618c4470b5e 0x150c6c14c3f8246 0xefc43d4c598afa) (w 0xdf46dd4c5f8cda 0x25f454b845698c7 0x4a54bc12f00de 0x1a0a63ec55f0ae2)))))) (q (q (q (q (q (w 0x23ac308898f0e52 0x245c468891110aa 0x37aa648c3111236 0x4a64cc66d1c86) (w 0x18dc70744f589ea 0x336630b85451963 0x33a67c6894b1289 0x33ee33f87291b85)) (q (w 0xf1431c89f51e1d 0x3f41c58cfa9a0f 0x345e0ef83f29a13 0x348e1c48f130cfd) (w 0x18c43198f611421 0x1a9c3a94d2b8cda 0x23c26a0c3c7119e 0x1a9c19388cf06da))) (q (q (w 0xd1c11588330cd6 0x17e46a080010532 0x24144708d2b1206 0x1ecc3fa89610c62) (w 0x24243368b690fee 0xd1c00048e18af6 0x214c4708a089a83 0x28264c08c0291c3)) (q (w 0xf1c0004d499cfe 0x300c37e88d49aa7 0x39fc1c587f512c2 0x8340008d53109a) (w 0x12d45084d7f88a6 0x3d846ba89610f66 0x172c30887f50fee 0x213446a86311cfe)))) (q (q (q (w 0x12d6336816911ae 0x20e44118d2b1069 0x1f52695c1691076 0x33f4052809314da) (w 0x2e44293842708da 0x34ac47d8b130266 0x25843fe874f0c62 0x1fdc3d987850fea)) (q (w 0x12d44d2866d13b2 0x3cfc33085b50b62 0x17f42bd8d7f13b6 0x149e22988e1041a) (w 0x253c550817f0639 0x20fa3eac385060e 0x276c2d88dfd134a 0x1b244b087d50002))) (q (q (w 0xe143fe87f50e9e 0x236c42f83bf192e 0x238410685271266 0x2e3a293c4530af6) (w 0x207467984fb014a 0x7140e985950b1e 0x23861e883d305b2 0x7cc62185b51855)) (q (w 0x20fc7ea83511ed6 0x34422dac9090bfa 0xdb41bf8001068e 0x325c3fe874f11c2) (w 0x236c2da857b077e 0x149c22980b31212 0x399c10e87588b6b 0x36047b08d7518e2))))) (q (q (q (q (w 0x2cec3d386310c22 0x39fc3fa89610cda 0x11bc04984448eb3 0x1e44009841508ca) (w 0x23542c985950b1e 0x15ec3ac820d0bfa 0x83446b85b508a6 0xdb41078326882b)) (q (w 0x23543088d491b02 0x105400083471e7e 0x15ec73f87f50f4e 0x105610685b508a6) (w 0x11646c08be91475 0x1fd43d383bf0c22 0x16c461344459cfe 0x10541e3800113b6))) (q (q (w 0x10562da852708a6 0xf1c22cc27f0001 0x23862da84530a4e 0x7e45db87531205) (w 0x238446786a7069a 0x16d422984150a4e 0x38342c988fe882b 0xefc34e87fd0e76)) (q (w 0xd344198001119e 0x18c44388351068e 0x149e20a857b1212 0x16d61df8fa31c19) (w 0x10543508bd50a4d 0x149e3368ab2882b 0x242446783c708a5 0xd4414c8da310e2)))) (q (q (q (w 0x1cfc4de48e18bf2 0x198442988ff0ad2 0xd1c000837f18c6 0x27661a688cf077e) (w 0x256c484874511f5 0x3a8447f88111c1a 0x159c2ad85bf0cc2 0x233c4ec89650d42)) (q (w 0x16741a3834d0002 0x2f8c6fe49d9882a 0x1ff43a7827f10a6 0x242431889c3077e) (w 0x276443884530cda 0x21c422989091aa6 0x32cc481427f93b2 0x9fc46786a70ea6))) (q (q (w 0x2764438890908a6 0x1a9c0ff8bb684ff 0x27641e388ce93b3 0x23843ca89091206) (w 0x9fc41983510532 0x2386203895084ff 0x29c615846b09a6 0x161c69885b89627)) (q (w 0x8dc2e5844520e2 0xf3c3198f611782 0x1fe43e387f50f4e 0xd1c33686311386) (w 0x20d41e38001088b 0x22dc21386611626 0x5a42fe85cb0c22 0x16ec74b4b8f8c62))))))) (q (q (q (q (q (q (w 0x3dc41e38001134a 0x1bf413f8b8f1072 0x38525c7c27f0cf2 0x156c59a8e772076) (w 0x2e3c4b286a10ace 0x9fc2fe84150b3a 0x20f64bf883c971f 0x420c42582911b9d)) (q (w 0x31c46c0864b1cfe 0x1e9c4b087c10ff2 0x30f43d88a2f0f6a 0x18447b08b13084e) (w 0x1bf446888d50b96 0x3d0c4cb866d0cc2 0x20b44e689ad0c62 0x16741268b8f11ae))) (q (q (w 0x5a413f820d0bfa 0x79c8128b3e9627 0x20fc13f83511e62 0x15642874b139626) (w 0x156e350855a967f 0x2e3e1a381110655 0x23525eac5691955 0xa2a5f1cd090c22)) (q (w 0x318c42a428b877e 0x1fbc39d83bf1c1a 0x13bc2b486610486 0x42b285590026) (w 0x2fa630b8e0e8487 0x34242c389bd0c32 0x21346bf838b01fa 0x90c46b88d111b6)))) (q (q (q (w 0x19840b48b130002 0x8343368679082a 0x4c257856904fe 0x9d2121c5650ab2) (w 0xa9c05a824b060a 0xca45c7845b1776 0x239c506847f0a26 0x8342fe8243068e)) (q (w 0x13bc2b480110cf2 0x4c266827f087a 0x2132121c5650ab2 0x2c6a182c8db17c6) (w 0x437e830506fe 0x90c0e285bb13b6 0x83433686791626 0x90e2b4853f04fe))) (q (q (w 0x1cec1838e0d1921 0xc141bf8aa10fde 0x3bf222dc66d0cf2 0x16ee58d84cd8392) (w 0x16ec46d879311a9 0x41a38a0b06da 0x24c286847f08b6 0x11944ff8cfd014a)) (q (w 0x14fc00885fd08da 0x156400984ef0486 0x2c4c10685690aca 0x2aaa121c27f0cc2) (w 0x2c6a22dc307077e 0x4cc7618a49182a 0x18f448b885f125a 0x25343a3896112da))))) (q (q (q (q (w 0x1d144bf89c30c0a 0x16ee33683bf07a6 0x13360e28dd70999 0x302c42f844510b1) (w 0x13342dd838511d6 0x111610681690bfa 0x1f1c11b90830b71 0x1fac365897f0f52)) (q (w 0xd1c50887e30fd2 0x16242c380011ec2 0xc1409986310b96 0x236c42688d5096a) (w 0x357422288d711a2 0x19b42fe866102d2 0x101c59f4305841a 0x3a7c269879112a2))) (q (q (w 0x18c430885cb1e0e 0xd1e0bd88db11aa 0x28644b08e1d12ed 0x326439980f70c76) (w 0x245c0998e0d137a 0xefc1bf866d1266 0x41a383c7060e 0x1e840228d5d184e)) (q (w 0x90c18284ab1956 0x19840b48b13041a 0x4a121c41504fe 0x159c2ad8e772076) (w 0x167412189650d42 0x1b5a121c27f082a 0x34ea13fc0131c2e 0x2ce44c687e309be)))) (q (q (q (w 0x19b42e586310c22 0x167c4fb8754860b 0x39fc34b83050a8e 0x18c4308866d0b96) (w 0x1e9c815846e860b 0x39fc6ba87f509a6 0x39021a3c6110cda 0x3604325820f05b2)) (q (w 0x1fd43fc87a70f8e 0xb6411b8b7a882b 0x29c2fe8e4104e6 0x185410d8b80888b) (w 0x8fc5a644b585ca 0x164c39e88a2899b 0x106c7ad45b98af6 0x157c07685108b77))) (q (q (w 0xe861d080008c0b 0x2efa36bc3430001 0x2b0c4038af505b2 0x1a9c4568867072a) (w 0x2f74279908c8f23 0x21242e185c70dc2 0x4cc3c885b916c2 0x1a9c318842f03da)) (q (w 0x2a47374791915a 0x2f742798485003e 0x143a00fc5c30b8e 0x239e5ee8793a002) (w 0x80c2ca8569003d 0x1e444148b9b11ce 0x22b4102866b0bfe 0x7e22381ed0d4e)))))) (q (q (q (q (q (w 0x22c44038af505a1 0x2f742b384f31092 0x16e42e185c70b36 0x27341a18001060e) (w 0x1a9c45683cd003e 0x3bba00fce3103da 0x22846968205076a 0x7e35381ed003e)) (q (w 0x39fa168c47b11dd 0x185c83543439532 0xe7c19345b98c22 0x198459645ff845a) (w 0x239e5cf80008f23 0x2cb409f811707f1 0x13ac0ea83431052 0xfe600f88a5115a))) (q (q (w 0x43c0908d4d1a6d 0x2ce44538dc713fe 0x22843fa84d312c2 0x2cb48138e450686) (w 0x19b445686311146 0x201c06086610a7e 0x15cc2b083f91dde 0x14fc0e2801f114a)) (q (w 0x355444f8d5087f3 0x73c41489cd100e 0xf341fc88490396 0xfe60e2801f114a) (w 0x20a44e681171489 0x117c16c8bb891d7 0x229c1a386111732 0x1f6420c808d165a)))) (q (q (q (w 0x18c400f88a510ce 0x38c222fc407115a 0x22b422f88a1204e 0x71447581d5100e) (w 0x32ac0908779079a 0x7c45283f90a22 0x34fa22fc3f90a1e 0x227c0b0816714aa)) (q (w 0x20a44e688071aaa 0x117c42481cb039e 0x22941e681c507f2 0x1e444d943f9803e) (w 0x2294424854b08bf 0x117a3c8c66d0c62 0x19b431888a50a7e 0x117e456801f07f2))) (q (q (w 0x54445189070dc1 0x2ee23ecc129028a 0x13ac40380b91caa 0x19044da88a109a6) (w 0x22b443388a3165a 0x1f64330801f114a 0x20a4079866d0c62 0x14440908779022e)) (q (w 0x1e4422f8cab114a 0xfe6456801f07f2 0xc1618289811899 0x228222fc55f05a1) (w 0x408c1688419204e 0x306c45042d1915a 0x31f41688eef204e 0x1a8c00f88a5115a))))) (q (q (q (q (w 0xfe445886611146 0x228443588b085a3 0x33223bcc8ad204e 0x1e462c181330396) (w 0x118628684611b7d 0x26b44e690271142 0x15d442487911052 0xb4423b87790a7e)) (q (w 0x198445188ad0c62 0x22c4351801f114a 0x383a3ecc3cd07f2 0x393c6d2886b97fa) (w 0x25fc3e3831d053e 0x1e5c3ce86c90f4e 0x201c46687a30f32 0x24421e846720b6))) (q (q (w 0x22a444e80f3113e 0x160c2578481060e 0x39ec45385cb0a26 0x1e4441489cd0fb2) (w 0x1de429f85751092 0xf3431890271142 0x400f88a5115a 0x198445186a31a2a)) (q (w 0xb4423b83f91162 0x27cc82b8828803f 0x4fc6de42d181e6 0x11de08b8a5087f3) (w 0x14aa240c01f115d 0x10ec6d841438286 0x185479d85d28ef3 0x10840d48cca8c2b)))) (q (q (q (w 0x32fc05685151656 0xdfc61f40ad83ba 0x6a644d86791766 0x21a210c6311159) (w 0x55c07380470046 0x1be4520818b02a2 0x1b9482b40478dd6 0x2bfa073c8a30e92)) (q (w 0x2b9c50387a30b02 0xee41688c590dd6 0xf4c1ec82b90266 0x21247e2854b01ce) (w 0x6a44f981231052 0x226c454889d01e6 0x39e00088a3003e 0x1ada082c5410209))) (q (q (w 0x4c40968e630046 0x5440ab8aff1482 0x2c9c37187990dee 0x8e2a580fd0d86) (w 0x197418482b90ad5 0x3ffc2a08de707b2 0x1b0c4ac874d063a 0x1b8c37086e91432)) (q (w 0x2a6a096c1d706fe 0xae42be8581052a 0xf6466f8a410316 0x1d1c3cc86f707a6) (w 0xdfc2a586c3164e 0x16bc249818c852b 0x1b0c59387990dee 0x21242a581d1052a)))))))) (q (q (q (q (q (q (q (w 0x22744f981a9022e 0x7c44d88b11152 0x1fba14ace3101e6 0xc0c82984e1008e) (w 0x1b0c23987470f32 0x8e0eb854b0046 0x11e0e1818f0381 0x6342d7849301cd)) (q (w 0x22a444e854b0046 0x6a4451889b03ae 0x1b8c379801f01e6 0x1b0a011c6eb0f46) (w 0x63e371812d0a8e 0x48c23880231091 0x22740c7800101ce 0x6a4451889b1152))) (q (q (w 0x228c793801f01e6 0x7c44d81d701e6 0x22c414a88290cc2 0x137c30b8aa48047) (w 0x75c096815681cf 0x19bc2a08a828247 0x14fc0118510825b 0x63c1bf8b3c831f)) (q (w 0x226c45886611146 0x46469f41c3803e 0x70c00089b702c2 0x76440381c50046) (w 0x7c44d81d71052 0x1e5c4bf8c968047 0x46600f889b0b52 0x59c0b08a1d1a7d)))) (q (q (q (w 0x2cb408c41c3936e 0x8c0c788b10cc2 0x39fc4c08a4e8047 0x63e08d81b28233) (w 0x6ce31c8c4b0c9d 0x115a14ac3410001 0x2168c84b09ba 0x894000430398d2)) (q (w 0xd061a48000844b 0x2193c3270001 0xca4000432b8656 0xd261c980008653) (w 0x21c9c39f0001 0xcbc000432d865a 0x49e1888126865f 0x2084c1090001))) (q (q (w 0xc9400041118222 0x4960928000864b 0x219fc33f0001 0x8a40004345868a) (w 0xe7e18883b08453 0x21ccc3990001 0x8b4000422b8456 0xd5e1888356845b)) (q (w 0xd521a9c31106a5 0xc4411a43558622 0xeb61d68000846b 0x21d8c9a50001) (w 0x177400044578d82 0x124e5d6800088e3 0x21cdc39b0001 0x30a400044e196c6))))) (q (q (q (q (w 0x43608680008ad7 0x22eecbef0001 0x262400046c190da 0x1f665ba80008def) (w 0x2436c87f0001 0x220c000487f99d6 0x227669e80009107 0x244fcc270001)) (q (w 0x2f94000487790ee 0x1f9e3f3800091d7 0x2432c8650001 0x984000486990d2) (w 0x2246448800084c3 0x21b2c3650001 0x397c0004907941a 0xa1e18882869313))) (q (q (w 0x24d2c9d10001 0x298c00049ad9aca 0x276e630800093a3 0x40f229dc53b0001) (w 0xc4410049f38622 0x27de53680008403 0x8c2506c3111a8d 0x340400042318622)) (q (w 0x282e50580009423 0x2206c3110819 0xc444d7422f845e 0xaa618882a8935f) (w 0x21d2522c3111629 0x2dc00048758622 0x1b4e3698000816f 0x2442c8850001)))) (q (q (q (w 0xc4445d48b99172 0x155e2ab80008623 0x20acc1590001 0x2ea400048bb96fe) (w 0x62ff80009493 0x1af22ffc6a70b8d 0x191c38a8455085a 0x1a04341867120fe)) (q (w 0x1d0e03e8742885b 0x2152528c10b0d8d 0x15cc0094a63931e 0x3cc28b4a6d8ac2) (w 0x298c48d4a839b86 0x182a531c5710ae6 0x2bb45f64a998102 0x243a550c1cb1537))) (q (q (w 0x20448b8aa10ace 0x2a86203834d1146 0xc1c19c900b14e5 0x2b9e20c88fe94e7) (w 0x396448888551542 0x1b5c1838147095a 0x3a2550c34d1146 0x2fcc35b814d02fa)) (q (w 0x2045af90a51dae 0x19642f385f711fe 0x85448b86310bde 0xc1c4728913041e) (w 0xdd41a688a3047e 0x1ed435987330dae 0xc7c39c86e90e6e 0x1b5c1838e591222)))))) (q (q (q (q (q (w 0x3f0a074c34d1146 0xd3445186d7060e 0xdd40748a7282fb 0x17a411f88e51226) (w 0x5f41a688a30dae 0x12b4550831d01d3 0x1b5c183814710aa 0x19665d084ac82fb)) (q (w 0x2a8635186d7028e 0x28646ed817d1bb1 0x1ccc50c8ac10e66 0x2b0636b83071542) (w 0x964171807514e5 0x1cac3598aed84ae 0xdb41e1896b0646 0x4ac54888e51226))) (q (q (w 0x8fc5608339025e 0x1b5c1838aa1122e 0x1a8c346834d1146 0x5f62ba817c95eb) (w 0x1cac3598c8515cd 0x2a845ab891102fa 0x228c36b8307080e 0x25aa0becaf5069a)) (q (w 0x4bc0be8aa18786 0x2b0454883390256 0x1b5c18388e51226 0x5f61a688a3047e) (w 0x215425680e90645 0x25ac0be81471bb6 0x244c0958a910786 0x2b0419c812f11ca)))) (q (q (q (w 0x228c11f86d7060e 0x2bb405940e9869a 0x3a439586b3190a 0xf0c095812f12d6) (w 0x244c5608a910672 0x8fc36b830711ca 0x3472074c34d1146 0xb8c16e80750786)) (q (w 0x3214059825704b2 0x1cac35988e51226 0x256c19c812b1522 0x8fc36b83070e4a) (w 0x4bc550834d1146 0x256c54883390256 0xc1c47289130e4a 0xd34451823f0dae))) (q (q (w 0xc7c07f8d1c82fb 0x2a448058aa10786 0x4bc095823f060e 0x10b429f8a8292d7) (w 0x2fb418c82dd080e 0x1acc3b48c8504b6 0x244c399873712c2 0xc1c7d9823f11ca)) (q (w 0x54c07b80ff0102 0xc1c19c87390dd2 0x39fa216c081047e 0x2a0e2b486230af6) (w 0x263c42a842d121e 0x245c074891b02fa 0xc1c19c873b0ffa 0xd34451823f0dae))))) (q (q (q (q (w 0x143c531886e885b 0xc1c21688ff0832 0x10b60be80e90dae 0x298e5378aa31b8d) (w 0x25aa551c0ff1f85 0x52412c870112b6 0x3ecc11f88e51226 0x246c18f834d1146)) (q (w 0x1b5c183817d01d2 0x2ec216891092d7 0xd3445186d712d6 0xa941db8d16885b) (w 0x128c407862d1516 0x179c2f2866d0c62 0x83c71d86650cce 0x263c42a8917085a))) (q (q (w 0x8fc074891b02fa 0x1b5c1a683071146 0x203c76d862c81d3 0x5f62f385e50946) (w 0x2b0c47f82d916bd 0x1acc0be86630bee 0xf0c0ef8a730e6e 0x19b442a8a8b076e)) (q (w 0x21f44898679131e 0x8fc18380e911ca 0x38ec10a8211041e 0xc720bec631049a) (w 0xa961b683a9095a 0x84454883c314e5 0xedc545442d842a 0xfba251c631047e)))) (q (q (q (w 0x1a2c30784a31ade 0x1f1c2f78653054a 0x1a8c21687370f6a 0x244c318817d1236) (w 0xc1c074814711ca 0xc7a0bec917047e 0xc1c0a38ba1095a 0x1ada251c17d0d46)) (q (w 0x1cdc38886b30eea 0x244c3368a731c56 0xc7c07b823f11ca 0x246c7d98d7b1546) (w 0x5f6183817d0946 0x1cec17d87fd1485 0x38ac68e81df185e 0x239443e89130cda))) (q (q (w 0x3fc07b830701d2 0xc7c42a836d0712 0xc1c4c78d7b0636 0x1962251c17d1146) (w 0x30c22f7c91b0d46 0xc7a316c64915b2 0xc1c0a384a30bde 0x183c29f862c8947)) (q (w 0xa94345868d12ae 0x21c448784e50396 0xc1c074814710fa 0x1eba152c6310d46) (w 0x420c82985ad052e 0x14f43cf86490c9e 0x256c517897f0f8e 0x1cac39684e50396))))))) (q (q (q (q (q (q (w 0x21c4152890f0e4a 0xc1c07488e51226 0x10b464242a58c62 0x1c94395895b0d66) (w 0x244c316c23f02fa 0x2a5c35b465991ca 0x18642bf8cd31c1e 0x26341a184af0c2e)) (q (w 0x1394203853f14da 0x1a9c48785130a22 0x228c2f7866d0bb2 0x21f448988ff0cb2) (w 0x18c4074814711ca 0x3dc07f80f3122e 0x2444182890e8bdf 0x371c29f85691236))) (q (q (w 0x17bc2238511142a 0x245c472891301e6 0xc142b689108bdf 0x2394489853f0ae6) (w 0x1d622b6c679088e 0x172c18289510b3e 0x101c20c89110c22 0x2394489856d0a1e)) (q (w 0x15b648b84470c62 0x2edc333ce7b1221 0x77c2b6890f0d4e 0x246a2b6c91701d2) (w 0x39322b6c56d1bb6 0x1b243e384a315a6 0x2a2c3fe87f9046e 0x245c31880e91cea)))) (q (q (q (w 0x128e33686591146 0x39fa1d1c1df0745 0x18644bf871519a2 0x370c67d87250c2e) (w 0xedc1e183a306da 0x243c3368e2b0946 0x1a8c35386631236 0x23fc32c88a30bb2)) (q (w 0x21f448985ef0ada 0xe8e48b80e911ca 0x243c251c66d148d 0x15b635186a71236) (w 0x23fc32c87531145 0x7b45db89111cf6 0x246a2ecc91701d2 0x176607485d910e2))) (q (q (w 0x4ac17180751a39 0xce4841825704b2 0x25fc359853d085a 0x1c94395895b145e) (w 0x2394489823f02fa 0x95e48b8631060e 0xe8c42a82a511fd 0x3a44df42a5922e)) (q (w 0xc1c1d188550ada 0x246c15282571146 0xc1c1d188550946 0x243c35385d884af) (w 0x420c3d7425784ae 0x23ba152c6311cfe 0x318c42a8c1b0aea 0xe8e47f83bf0b9a))))) (q (q (q (q (w 0x283c1338bdb18f9 0x17dc20c90730a1e 0x91416f89fa84cf 0x17dc133866a8adb) (w 0x23fc1e3891b1222 0x18ac39b8e7084cf 0x24442fb82671146 0x246c1d188ff077e)) (q (w 0x27d46ac4267878e 0x170c2e4857b09a6 0x71422d43a38c62 0xdb4344860f0746) (w 0xefc5eb8e7901e6 0x23441e3891b0ace 0x2464350890f1232 0x23441e3891b121e))) (q (q (w 0x1dc2058a9a8747 0x420c68e8a0701fe 0xc1c4ad897f183e 0x13944b7857f0b0a) (w 0x3a9c422440b8c62 0x1f041e98b590c92 0x161420587450f2e 0x15b4413896f05ca)) (q (w 0x13941df863103ae 0x362c47c440b860e 0x1b0c3a345d9811a 0x13bc27a45ef980e) (w 0xe661cc832c89df 0x1194237805b045d 0x494289422f9422 0x3caa232ca1111f2)))) (q (q (q (w 0x207a27ac4d309d6 0x224c27584f51caa 0x160c7c9462b83be 0x1a2e1b989e68cb3) (w 0x17d61c4821b0be9 0x128a073c54701cd 0x128461947af860e 0x24ac3cb44a19232)) (q (w 0x176440f893f119a 0x23e421f8467110e 0x250c3d781110dee 0x24644858c1b093a) (w 0x30cc286853f0af6 0x218425088459232 0x14dc24e87f28943 0x25ae0ff8988919b))) (q (q (w 0x272a4c4c11b1655 0x1d143a489590dca 0x347c7608e98931b 0x74438d8773131a) (w 0x272e2a485430b06 0x1b435b888d12e1 0x2ffc1dd8e990e22 0x232468f8ec105b6)) (q (w 0x160c0e889cb00a6 0x30847048c789397 0x1bac464897f0f46 0x232616d8ec10dc2) (w 0x36224f3c0f512e1 0x23dc49b898d1192 0x36544f948c993ce 0x6c076801c931b)))))) (q (q (q (q (q (w 0x27cc09389850a56 0x191200dc9d31b2a 0x2ed400c40ed8fe2 0x6a00cc43f130a) (w 0x3ac4c2801d0b1a 0x6e4e9801513ee 0x1fc66ff86f7214d 0x6c3f88d95024d)) (q (w 0x100c0a080188037 0x3994085826b0a1e 0x1e8200cc9d3028e 0x43c6d784039bfe) (w 0x6628880190036 0x15942ac87bd0039 0x331444a401b8032 0x236a00ec50d08ce))) (q (q (w 0x106c20145df8bbe 0x326c2c8801d0a26 0x1564008801309de 0x6600d80190aca) (w 0x162a00dc2e7033d 0x31b45c1401d8a8a 0xd7e1af85870d2a 0x2274128811d02c1)) (q (w 0x162e14a81e50807 0x2abc62380310905 0x120e308896117d6 0x2c6a34ac34f02c1) (w 0x6223dec36d0a7e 0x30fc15741898b46 0xdf40c842af875a 0x195c47845a3860e)))) (q (q (q (w 0x3efa0c8c3bf0322 0x16ba3f8c0f30dd6 0x1bbc2a4816d0312 0x307c2c28ff5140e) (w 0x1bcc4ad8aef18ba 0xe041b886e30dc2 0x23944898caf1b3e 0x1ff451987a301e6)) (q (w 0xefc42a81d70fe2 0xefc07988550326 0x1bbe08b8dc68313 0x3a6074834f1069) (w 0x245a3f8c3bf16ed 0x1b7244ac6a113de 0x79446846dd99a2 0x22744c18694913b))) (q (q (w 0x144a34ac91911a2 0x1a5634a889d8846 0x349a4c2c3410655 0x16744688a2501d2) (w 0x7f447e881293df 0xd4408d8df883fb 0x2154348891a91fb 0x1a461b6837d06fe)) (q (w 0x3bb4142860f2036 0x846fc8341112a 0x23f445189ef079a 0x23f444e891091fb) (w 0xdc6f248fd8236 0xa4445403791fa 0xa1435987ab04b2 0x183c348901b0e56))))) (q (q (q (q (w 0x38ec44a823f1dda 0xa161e689111146 0x1e54348c3c7122d 0xa1648c828506a2) (w 0x1e5408e8de31815 0x7f244ac3cd0682 0x245c44a8795023a 0xd0448881471626)) (q (w 0x4744ed8cc283fb 0xa1401b81fd0682 0x282473a41fd9232 0x245c4ec8794850b) (w 0x7f446880e91222 0x134c2ff41fd9232 0x24ac3e6857b0c9e 0x1a412d87010e16))) (q (q (w 0xfd44c182d91336 0xdc3368a8b076e 0x8fc35380e903fe 0x245c3ca86311146) (w 0x3aba01bc91901d2 0xefc54586571b5a 0x8fc48b86310bff 0x2a2c3da8eae912b)) (q (w 0x2a7c31888fd8e6e 0x8fc48b899b877e 0x225445149d99146 0xefc54549db91a2) (w 0x27ee31889ef847e 0x115a01bc03713b5 0x246c1e388650d8e 0x2d2433588d10d42)))) (q (q (q (w 0xdc1a885f9122e 0x24640a3859d03fa 0x7f633c86ad006f 0x2cd4021c0431309) (w 0x7f43488f6b023a 0x1efa0fec8d11232 0x355473781670236 0x209a22bc0a103c6)) (q (w 0x204a0ecc2ed03b2 0xdc48781d908ae 0x245c1a88631077e 0x24420ecc8d11232) (w 0x23fc2fe90770eee 0x7f448d891703b2 0x766468891906a2 0x21f40ec86a30335))) (q (q (w 0x17e440641fd9232 0x7641a88bb71222 0x246448b81fd1236 0x268c528816083fb) (w 0x115e48c81d906a2 0x4f43638cc71ecd 0xd4422b81391306 0x24640fe866303b2)) (q (w 0x28da0ecc1d903ca 0x245c31884eb05d6 0x7644518037121e 0xb9c0e2819e83fb) (w 0x204c03f81e511a2 0x67e0ec88a303c6 0x30b222bc20f064d 0x1cc32d830f0506))))))))) (q (q (q (q (q (q (q (q (w 0x28bc6548a5d00d6 0x7f43a2858512b6 0x239411f83bf1b56 0xb9c0e28037121e) (w 0x76445181e31026 0x1ae0cf81e511a2 0x3964445802f1f3d 0x7644ec4073860e)) (q (w 0x7f61dc86b8833f 0xa0e01b8d61121d 0x2152187c1d11635 0x1a412a8ca903a2) (w 0xd04035816502c2 0xba401b890f033e 0x2464451823f122e 0xd0403588bb03b2))) (q (q (w 0x67e1df8919033e 0x67c468811d10ed 0xc0c46846639232 0xb8c1524691833e) (w 0x3a04697864b09be 0x39fc34b857f2106 0x1f8c3f5897f0f8e 0x243c47289130d02)) (q (w 0x246c3368283006e 0x76445186310cc6 0xdb440482b5122e 0x67c468887d0d22) (w 0x1a540798dc28507 0x76445189151222 0x1b243d48917033e 0xe2c52787ef0fd2)))) (q (q (q (w 0xa961418037121e 0x198e11f88fd1ce1 0x38ec0dc8abf02f1 0x58453282cd0216) (w 0xb641b68bd9072e 0xedc1fa83f11306 0x2e6c48b86310cc6 0xa9448d86a3101a)) (q (w 0x1ac0ec88a310fa 0x24640cf88d101d2 0x2b0a0bcc28302f6 0x67c46880e910fa) (w 0x6e648c817910aa 0x204c3e6807f158d 0x39ec47f83951c9a 0x21f43188e8d1222))) (q (q (w 0x23440748037121e 0x245c0bc8855033e 0x76448c88a3047e 0x1a520dcc1b905b2) (w 0x5e442a819f022e 0x1a8c48d81bf1222 0x243c47289130372 0x2344074806b006e)) (q (w 0x24640ec88a3033e 0x7442f740378506 0x5e624e857880d7 0x1ae2a5838b00d5) (w 0x67e4ea89e10e8d 0x85432d8c6f0fbd 0x6e6191831d0422 0x1b0a0dfc2dd1e19))))) (q (q (q (q (w 0x40320ecc38b0a96 0x33dc32742838a86 0x73c17586310b06 0x249449f881f10c2) (w 0x4a152c037115e 0x15742b28e171812 0x1e840488d5d0832 0x3022166c4691b6e)) (q (w 0x17c69b457989e2 0x14dc0bc45ef88ce 0x1de4295846718fa 0x5e60488141087e) (w 0x29fa348c15d0375 0x17ec83b9069093a 0x36dc3d082cd02f2 0x10643778d5d08d2))) (q (q (w 0x14e43488d548d2b 0x17c28080130a6e 0xb346e384c300c6 0x12742348db70f42) (w 0x7ec0bb405f9aba 0x14e40358f2511ba 0x140400988cd1286 0x24fc492849d18fa)) (q (w 0xa92031c8af10c2 0x11ac2fb806309e2 0x3cc24984d300be 0x5e4048853f1b8e) (w 0x11a46db87a1059a 0x1a5420c86ef1aba 0x13ac0e785ae80bf 0x76440f879900c7)))) (q (q (q (w 0x14fc07981e50bde 0x250c03588dd0122 0x24fc43088af18fa 0x119c2fb843d124a) (w 0xb3434a805f08de 0x124c6db87a10122 0x3cc23486ef0832 0x218202fcd5d1b8e)) (q (w 0x30fc6e3406b8f5e 0x5e62c18ce482ef 0x4cc398889714b5 0x7ee4bf89590b06) (w 0x3b1c00985770d55 0x207c2ae85691426 0x7240e9892510c2 0x17c42088dd03ae))) (q (q (w 0x106443942a5838a 0x34dc6e3449d924a 0x157427781c50132 0x24946ae8e290182) (w 0x127443081c7103e 0x371a261c05f1082 0x2d404687a1166e 0x38a479480c10986)) (q (w 0x71c40f8d5d0aca 0x1574277849d10c2 0x71402f8841124a 0x12760878dc6816b) (w 0x119a261c08d0af1 0x312407884cb0bb2 0x143a078c4f10182 0x4424e80f114da)))))) (q (q (q (q (q (w 0x207c15281c50832 0x2d40e5886103aa 0x273a05ac05f1082 0x1e82078c95912fe) (w 0xa9604c808d093a 0x13140dd81970a1d 0x183402341978832 0x13ac672404789a2)) (q (w 0x11c2bd8595124a 0x2d402f8841127e 0x23e421e80c301e6 0x15c0cb810f0242) (w 0x43c09088f90186 0x371c152881f00d2 0x11c5368a38808f 0x2a341188a6e80af))) (q (q (w 0x303c7c6410f8832 0x65e17584eb0ca2 0x249474f857b15ad 0x183c3138943032e) (w 0x106408784630552 0x24c02d80f31082 0x207c49f82eb11f2 0x280c0908887054a)) (q (w 0x15c61f804714da 0x2914009405b80be 0x30fc02f841900b6 0x280c02b812111f2) (w 0x67a023c04714da 0x1f2440f860f127a 0x17ec22e88af0bb2 0x250c53f837f08c6)))) (q (q (q (w 0x15a42b98575124a 0x2d449f84190a7e 0x1064287849d11ba 0x77c023405782ee) (w 0x2a8c7b9404780ae 0x16e16e8ff880af 0x1c6c10a8c8d0646 0x421426c85430d7e)) (q (w 0x160c67285a920c2 0x256450c893711ee 0x1bac3d190510dc2 0x3f403481570dc6) (w 0x13ac0bc410f9082 0x49c071810f0a0a 0x3f403480b50066 0x210449f804710c2))) (q (q (w 0x369a087cdc700be 0xbb4443855706da 0x22bc282809f0456 0x2d402f8841127e) (w 0x60c4a2417780d2 0x1e7c10c81798196 0x1d2c3a686e50daa 0x60e27582e90e92)) (q (w 0x6140c090031289 0x1b54065418189d6 0x55c67486e7030e 0x13ac0c1820b0302) (w 0x414400540cb85d2 0x1c24098879f0303 0x2e1c12e870701f6 0x24dc47b8557041e))))) (q (q (q (q (w 0x38c46e82e91082 0x55c03681808307 0x1d34372879f17fe 0x60c1b68c070e92) (w 0x26404688f901c6 0x23740bb80cb103e 0x1a405a893711ee 0x17c420804710c2)) (q (w 0x2842065c10f127e 0x5e2071c10f0832 0x26440f84eb05d6 0x1b9c36a80e30f42) (w 0x4144005804500da 0x1a405a893711ee 0x3ec07a810f127e 0x17c420804710c2))) (q (q (w 0x1e8c3758d6c8017 0x210403480b50016 0xb8c38b400b80be 0x336c23a82b9061a) (w 0x8fc79e895d0672 0x23dc0998c590266 0x4144370895b126e 0x2c0ab86eb0f46)) (q (w 0x218402f884100d2 0x2e49f80b5008e 0x12042fd822b0bcd 0x106408780cb0016) (w 0x32f425189428017 0xc1c422852b0876 0x28440758919088e 0x218402f88410832)))) (q (q (q (w 0x2c6e38d5d008e 0x1e842508cc48133 0x371c6ae80330132 0x2104223800b1232) (w 0x532005c04700be 0x266099823f1916 0x2d4034893f05d6 0x6448c805f1082)) (q (w 0x23440f800b124a 0x3cc01988870f42 0x2e7459340339b8e 0x210407e8069016a) (w 0xe2c287853f00be 0x11c4308b651286 0x249420c80331422 0x230c49f400b8016))) (q (q (w 0xce457805f1082 0x371c37b81110f41 0x38a421e8464808f 0x10642ae84ef08ce) (w 0x21144eb40cb8016 0x371c0238c3f10c2 0x8ac83940479232 0x160c3188e1281c7)) (q (w 0x32c019892481d7 0x32c492804701c6 0x357402f8841088e 0x90411d87e08067) (w 0x1ec43f785f30d92 0x18c433686c30d02 0x21844a180fd0716 0x357429f85690ace))))))) (q (q (q (q (q (q (w 0x119c2fd8427115e 0x24942ae84ef08de 0x210447b893f0832 0xcc005893700be) (w 0x1f3c036906c808f 0x32e61984ce80db 0x24fc2b980eb1232 0x14fc4a18047016a)) (q (w 0xcc02f884100d6 0x1ae6ae8943008e 0x3f92071c0ff12a5 0x38c213906f09a6) (w 0x11c07f800b016a 0x4cc02f88410066 0xe42071c05f1082 0xb74171897f1daa))) (q (q (w 0x2c746468b870dc2 0x22bc03a82151f2e 0x2d449b817b01c6 0x24fc02380ff0cf2) (w 0x17c420806b0066 0x3ae38b906081c7 0xe1c1ba82dd0f46 0x2ffc7cb8c8d0dd6)) (q (w 0x23dc4578075042a 0x1d642080ff126e 0x109c28f865516d1 0x1e8c2d684d320de) (w 0x1b84375895912fe 0x24fc023800b016a 0x38c43080751b3a 0x2d401980471082)))) (q (q (q (w 0x11c2c1805f127e 0x10ec4f98c5080eb 0x371c6ae8cbd0aea 0x106401080751232) (w 0x1ac019800b00be 0x193c607814c8043 0x18c403d82eb0252 0x1314457881f0a56)) (q (w 0x119c2fd84d309e2 0x3cc65e843b08d6 0x24fc20c8dc71aba 0x2c05a805f1082) (w 0x160c4c3407580d6 0x16c32540e3884e 0x2f34055862f031a 0x11d438d86250da2))) (q (q (w 0x1f1c3d185e920a2 0x1b9c37586f31432 0x33a40a8881f0dc6 0x23dc2e6906f115e) (w 0x8433c800b126e 0x218462c80e301fa 0x3cf429f8cbd0aea 0x11c03580751232)) (q (w 0x17c42080b50066 0x18c44e740e3927e 0x134c44c410f8b06 0x15d443080fd01c6) (w 0xcc02380b50a7e 0x38e02f884100d6 0x25fc4ac8583139d 0x25644bf810e829b))))) (q (q (q (q (w 0x5de0a886e1021f 0x246449f8047016a 0x4a402f884100ea 0x1fec6d2855482f3) (w 0x1e043cb87891c12 0x160c31880f10a42 0x3cc51c41819e7a 0x4a407181790307)) (q (w 0x2d40c1815081c7 0x15d402f88410dc2 0x1d448c813300d6 0x22020bcc05f1082) (w 0x55c603820b0262 0x218407e837d02a2 0x23dc22388dd02f2 0x21040108033016a))) (q (q (w 0x24fc03a891900be 0x3672010c6e10e8a 0x17c4208033016a 0x4c637080751232) (w 0x6bc3d080bd0c55 0x15dc0fa852d0026 0x16b440f84d9040e 0xea42c185a91606)) (q (w 0x4c443085751406 0x24dc47b87970042 0x11c33c800b016a 0x17c420806b127e) (w 0x8607180751232 0x160c318813301e1 0x17c420893f008e 0x84071c0751232)))) (q (q (q (w 0x155429680128043 0x4c633c817b0aee 0x3409881271471 0x17c69c84cb002a) (w 0x1abc7f440158a7e 0xb64094862b178a 0x4c462481810182 0x2fe443085071406)) (q (w 0x41bc457806d20c2 0x207c26984d9002a 0x382458185ad0a7e 0x1b843cb87c10b52) (w 0x2464010857b01c6 0x1674035867900ea 0x2d40058033008e 0x24fc47b8841126e))) (q (q (w 0x78c201400b80be 0xdf441488a1136e 0xf4c4178641100e 0x226c0e883bf1eee) (w 0x343200ac8af003e 0x7d40d740218ae6 0x22ba023c5750752 0x13944b740758cc2)) (q (w 0x38f43f78b3a816b 0x2122060c66d0d92 0x20a447883c708b2 0x18c4336801f1136) (w 0x4740e140e3915e 0x7c44d81e7078e 0x38e45680e3115e 0x38c5d9837f08b1)))))) (q (q (q (q (q (w 0x19e4457801f1136 0x201c6bc88a081c7 0x7ac277900f1052 0x170c2df88ad03ce) (w 0x114c35085670ab6 0x228c00f889b01c6 0x52071c8af00ea 0x228c6ac87fd0e9e)) (q (w 0x38c4528075165a 0x22bc00f889b077e 0x37d44244015915a 0x38c4528023002a) (w 0x20bc4144015915e 0x228c00f889b002a 0x22bc07188a500ea 0x2294277822e802b))) (q (q (w 0x408c414882f0b6a 0x219c2fb841900be 0x1d4451801f1136 0x38e45780150af6) (w 0x5741a983250b65 0x2f5c22f84ef0b92 0x7c43886a10ace 0x38e07188af002a)) (q (w 0x201c1a0811d1491 0x212468f8f7706fa 0x20a43fe8df50e9e 0x226c1df882f1ab2) (w 0x15ec03a88a3003e 0x38c45288af002a 0x228483d801481c7 0x38e03a88a301c6)))) (q (q (q (w 0x22b2093c36d1b85 0x1f5430d40e381c6 0x25843c28dc30636 0x1fd43fb82470d92) (w 0x19b44a68a7b0ffa 0x1d445188a9077e 0x226c1bf80150af6 0x38c45888af003e)) (q (w 0x22bc0a381b5060e 0x7c4bb889a8263 0x228c45780150af6 0x22c4098882900ea) (w 0x16c46ae413181c6 0x38c01188a50262 0x2d2a0bcc015115e 0x16c46a486450352))) (q (q (w 0x342c3fa87a7115a 0x2294098801f0842 0x22c400a857b0046 0x228200fc8af01c6) (w 0x7c45381790e7a 0x228c00a857b115a 0xa74325401580ea 0x7e1bd82e50636)) (q (w 0x3aba011c1d70169 0x1d742f6407599de 0x325434c86d90ca6 0x312c15b8eae81c7) (w 0x5e616287348263 0x6063298d450d1d 0x60e35285671be5 0x17220c2c55d2095))))) (q (q (q (q (w 0x1a9422f84ef03da 0x60e0c181850ace 0x1a942b381ed0405 0x61e1a58014830b) (w 0x3f620c6c8930951 0xf844384197a096 0xf342ce8197134e 0x2e9c23d81850d4a)) (q (w 0x24640748870832f 0x2fc27f85c4833f 0x18fc16b873d0af6 0x8dc49f83e107b6) (w 0x634485842f1602 0x210481b801513d2 0xe5c0cf81831216 0x6140cb868d17b2))) (q (q (w 0x63600886a50ace 0x63443883e10409 0x1a940cb80130d1a 0x3f620c6c567030a) (w 0x63472d904b03da 0x404a0c6c1850d4a 0x4c17c8bd70216 0x262420084ff055a)) (q (w 0xea45ec8fd90b92 0x7fc2b38ba7072e 0x1a940c28011031a 0x350443841838306) (w 0x312c037907c830b 0x2b840aa8dfd151e 0x1cec37487450ffa 0x4cc0b4873912b6)))) (q (q (q (w 0x239a037c1c9077e 0x32848434197868a 0x5a439d86eb0676 0x1a4c03741a98392) (w 0x161c5718ff706be 0x6a43c58a3f0b12 0x30443e287f70f4e 0xdc416f865f0e2e)) (q (w 0x5a46fe8a8f0702 0x1be0e483bf0266 0x1bc1df8f110e89 0x207c0f582af10c2) (w 0x24fc09983bf1e9a 0x210449b88dd125e 0x2e9435081971232 0xefc6fe406f8306))) (q (q (w 0x6a60c28840832f 0x256c09983bf1845 0xdb40cb874512b2 0x70e0c28860832f) (w 0xeb40e181970351 0x61446e406f80de 0x2462037c18300de 0x1be475806f030a)) (q (w 0x111c46e85671c15 0x65e0998952830b 0x6a62b384471c15 0x1fe41e98ea71fed) (w 0x9143da87450f82 0x3d743188f110b12 0x5a41df873d1336 0x70e497893f126e)))))))) (q (q (q (q (q (w 0x1fe42698dd50fb9 0x9143da87c10b82 0x3c442bd85890b0e 0x1cf44cd8f5d0c62) (w 0x24fc0e181c5077e 0x6a4497856702d2 0x70e70589188353 0x1bc22385670352)) (q (w 0x70a037c183030a 0x1bc2238567089a 0x4cc3188a7c80df 0xab4158868e830b) (w 0x35e06f80d709f2 0x6b20d4c8251879 0x15d46e4817108a2 0x25c04588f88387))) (q (q (w 0x48405641f5802a 0x4865888680815b 0x8540dc8bf11c71 0xc8c32d83090616) (w 0x4bc35841b9863a 0x1cf448c42198256 0x2045ad8c848463 0x1dc5f98ce2848f)) (q (w 0x1e7c0ab815120a6 0x30fc0c4425d8dd2 0xdc12b88348313 0xa766ec882b04af) (w 0x1f6440982eb1e35 0x5443e82570c62 0x72c07486a3122e 0x20d46ed8855121e)))) (q (q (q (w 0x67c14e853f006e 0x17ac7c586e6853b 0x20457b8b5d02ae 0x2342152c1d705d2) (w 0xa7600a829d112a 0x1774154c22b064d 0x16142a4885c855b 0x19cc33a80d3104e)) (q (w 0xad447883bf0046 0xdb4415839b11a2 0x21f431888e51226 0x245c4d688550396) (w 0x21c448789bf11fe 0xdc41a829d1a82 0xabe4fa86988047 0xa746a080230559))) (q (q (w 0x35040c483288047 0x20d414e86a1121e 0x8c35188d1006e 0xab65fe8a068313) (w 0x2e043d382e50f86 0x32546f68ae30c0e 0xac62e586311466 0x38847fd8a0b0f41)) (q (w 0xb644098237084e 0x2a3c47d8bc1187a 0x1ff43fb874f0f66 0xae648b81d70c62) (w 0x3d2a154cd410551 0x139441385d705ca 0x115c15842c595c6 0xae434c86570ada))))) (q (q (q (q (w 0x350431888e51226 0xdc41a83bf03ae 0xaa44888329122e 0xa746a081890252) (w 0x1a8448786a311a2 0x277415841898046 0x8ac48883bf1bfa 0x23444728913041e)) (q (w 0xdb44878037106a 0x1792154c855056a 0xb143aa42b18bf2 0x25fc3e38ded17fa) (w 0x19d43a2874b145e 0xefc4788dfd0ce6 0xae62e581d70c62 0x244c15c82b11221))) (q (q (w 0xaa401b883511ca 0xe6c15a83ad10aa 0x6241b6868510fa 0x1a8c46886a1121e) (w 0x8e48b829d0046 0x99c41a418984ae 0x40c44094257806e 0x75c5478f7705b2)) (q (w 0x7c0714267877e 0x28646f68a2f0f9a 0x1d143a3874f12fe 0x244c4cd823704ce) (w 0x15b41df88ff0c62 0x23fc2fe81d7060e 0xa74121890f0046 0x6244688037106a)))) (q (q (q (w 0x234412b8665122e 0x7e48b80230312 0x20d2071cea717f1 0x244c47280370816) (w 0x8c0c488d1003e 0x8c0c483a3122e 0x8e48c801f922e 0xfe20c4c1e31fd9)) (q (w 0x90e01b811d052a 0xcba12bc2770029 0x8ac00a42678742 0x9a657882688457) (w 0x30b213bc08f0f41 0x50447c429d999a 0x1aa4270413b8276 0x20ac0f28893052a))) (q (w 0x73c2a584048553 0x250c1d0824310c2 0xaa440f42439056 0x224c1c9899d0486) (w 0xd43d042438b3a 0x1e8201acd5f02ce 0x26c46af896b0d82 0x154c29503fe)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1031430429889372212),(2,51509734987502575367690101888523583492),(3,4612122915424361062417),(4,1135034664815829188),(5,16644874441),(8,163),(9,14631420108),(10,1376296),(11,7268791877096472420489),(12,15101255881),(13,292756517915074568),(14,20771439044077621903010668894841487389),(15,139104932773974),(16,7564011834922329342097),(17,16980295766),(18,55529364168745),(21,1441205211435073565),(25,136354811420724),(26,6789145001034830217362),(27,14362550358),(28,1589839394113216572),(29,56825601668094157741260933),(33,9187527997381965676596),(35,1139516819134095493),(36,123709488152729),(37,1860034479557951510),(41,1445708812538994720),(42,67103094448295342832271508),(43,419245490143172625989889735177264083181586),(45,1000289707807975867736719171613),(47,15369576601),(49,12987016787981905403921),(51,1026907036435193956),(53,138555109974217),(54,1012719580152844824450391343129),(55,1139536065151549513),(57,108211996324561212066406441),(58,111234383827307544068096047),(66,49183727934602858485059269188141498372),(67,178283314408939000453610389508),(76,26295907648714439252934664),(86,927851484938379397),(89,136902150586440),(90,34156213124710336087703584),(91,138548733771828),(93,454892702174224406),(96,51343966918200530299349478621498015797),(98,67103315809224227145515142),(100,16913195132),(101,1117010918779723933),(102,828748653367820424),(103,148380726276937133354443399985792811409452),(104,13490167941),(105,279803768724151304958333386777),(106,1121502420355907656),(107,42041399453605602031719395905256882308),(108,1589839395522650204),(109,869299744127860893),(110,7674638256168252833927),(113,18777495616067495222806128876532965422),(114,1033125767164584837124),(115,4612194978516762591264),(116,1121513967912951894),(117,479136350120297425260026634645980542402589),(118,563012082606833726),(119,6936696433976968110220),(120,1860047125552488470),(129,1033125766064871882756),(130,4612122917624860950560),(132,84122639949876),(134,118208037281844),(135,1860048775021256726),(136,10000425012),(138,999920074092650643),(140,4612194978517903384605),(142,10268876852),(143,1117016417478754461),(144,1711436586065297429),(145,170158797699022537960076802108947137986568),(146,10000310324),(147,169337474686996),(150,4612122919274396745760),(152,1720571877619277871),(157,1117010915356762244),(161,122060220711059),(166,1860047125753815062),(172,6789090952890425581620),(180,67),(186,14905469169393964777511),(187,34155733464294335283642388),(188,487303126926402423054669378816728596168748),(190,762646327728140965562313678873),(192,107603732989098573951705156),(193,16980385985),(194,508954591548153881),(195,106115288473640),(196,8191286718313780134033),(198,139103321989272),(199,123708816695429),(200,33247858386365456320765974),(201,19647332181191590783664148),(203,3468379737510031597588),(204,986391683225854100),(205,9445872482559229968537),(207,1139534415145738326),(208,10537312390),(209,1720571877820973126),(210,84122639843460),(211,14020088508101261893661),(212,549501283724935238),(215,8117414157133615865989),(216,139103321661574),(217,14094969864054763028527),(218,1153058405080047668),(219,84122774061188),(220,487335527000796349506957941368260634419220),(223,1657386790648406057),(225,9335079425378717270173),(236,15385147560757058314260),(250,1116972981668618280),(251,9445746396616157536401),(253,227055661408281),(254,108202587390580814418116649),(256,614079015092254635833548767285),(257,1153045214430617760),(258,140752589643936),(259,307041169708493862060008423452),(260,12987070831176628543513),(261,11806425149670160539665),(262,1121520015763841193),(265,12986944728737727979552),(268,1751936540608749572),(271,10773132750418941878276),(272,10773348923201055662084),(273,5903665252851260727429),(274,95119098552372),(276,92919806599220),(277,125905154768936),(278,125905692565556),(279,70126147083293487673917492),(280,1117010362916126793),(281,1026915284316102788),(282,1026915284114505781),(284,130870131137938629264220189),(286,3468379744108309454855),(289,9150454359202137382964),(291,2693409302139673714708),(293,11678310534),(295,563012082607046697),(296,7416419867933875036292),(297,8412152194057900466201),(298,86321931657268),(299,8560118009300698333224),(302,8701416192574039760036338036056084),(304,1008912430745722932),(305,10920801280799883427865),(307,7121271964953813876788),(308,109960827248721),(309,1335320),(315,761192459464155268),(316,122113314206249757130006560),(317,1806001728584532012),(319,70125999554378543873982599),(320,1544801748974714930),(321,2150175606465101724096830399414301),(322,563012082606784572),(323,864795044049289269),(324,1860038328989589542),(325,562985691106246678),(326,114912388505734),(327,102266259734690),(330,106115288473652),(332,9187491968584946090036),(334,170980635361321),(335,1603336999258267693),(337,4169459615995359789088),(338,34155733401262083516080148),(340,8301940162807540645940),(341,153825244167971894369393398524290219261981),(342,4103490942438518049781845644519863777363345452),(343,4501514521223411400766),(344,1121526064956645540),(351,170427658133519),(353,1711436585126035507),(355,129359121261711106125381646),(356,905324690909896839),(357,563009333357953084),(358,125909182521497),(359,15101288605),(360,940933566386332928225162371080),(361,15237560097920202039335),(362,262472608284849956898157551620),(365,1441187618040913952),(380,869296994543485073),(383,1135044010664599709),(385,106115489800244),(386,2535581006945598197925843233734722),(391,4612122918173140287517),(392,614076293828537355353701097525),(393,13134568224770388041779),(402,103916265185332),(403,103366442385460),(404,103366442254388),(405,101166076821556),(406,103365100077108),(407,846777896022474804),(414,29319661174411294348271641),(415,106115288604724),(416,136901614051380),(417,4612194978517903704144),(419,70125113741324399755960414),(420,106115557187636),(425,864792844556238901),(426,1116998273120665653),(427,1116994423688986677),(429,114860939934234693262360653),(433,126035017979635242799349786),(434,900821091886456884),(436,77379554490073567854813330),(437,139101174456467),(455,3910993503941543952412),(458,9445602261633315610769),(460,842263300809064500),(462,9445872497402972487837),(463,7084401006900166230069),(464,106115556941876),(466,869298643609600157),(469,37783433377471237355864141),(470,139100905775156),(472,14765203508),(473,563012082606768176),(474,1153045213423935648),(483,68727060570165),(484,3579082729298287919126),(485,8191219155523746316430),(487,1616860993286873153),(490,34155622684767196247490577),(494,515041394061004091374806638734),(498,563003284097769513),(508,968380035106021524),(510,15090976935049859096580),(511,1031445275578318996),(512,1712333),(516,202317320953929),(517,279806488991712879161029074969),(518,14020390255875379257397),(519,1459208065542299657),(520,1459221259950268420),(522,7768779433092912015993599641354341),(523,4706026644218901250290153277235264),(530,1026932878649892996),(534,767554863326364489163036991513),(536,1540282755446284295),(540,13577366650331427348521),(544,16711024726),(545,113263121064070),(546,5050817698821882098877690800906341),(549,1400675013006532637),(551,227056735010878),(553,138555177050236),(555,103366441467941),(556,15100780596),(557,292766964684947476),(560,70428083358764568998772889),(564,13490135173),(568,77380587629359778128920628),(570,15053020595190753755202),(571,112713432015001),(572,1612350795582988361),(574,563001636306796566),(575,932334193106534532),(577,567611759503734255397161606097245829398557),(578,1013423726082072711),(579,14056927951404959309865),(580,1139534415414304913),(582,4612235513113841639501),(584,1261048029516038151),(585,13154590772),(589,1026935627428962436),(590,125907571548307),(594,1013431975908974737),(595,1067476821644779680),(597,123708548292741),(598,7895909108658213396501),(601,1657386791655301168),(602,4169459612147069132845),(603,61146779990770190921103793021832724496),(604,2251609936497299083896645445173292),(605,1860048774350102601),(607,1117016417277452433),(608,128452427041132916653998094),(609,932355636938809479),(611,14429692051),(612,328790262736429063),(614,1333127616471048228),(615,122060220735645),(631,123709689569481),(634,614071458125209349542170599505),(641,123159329702032),(642,1117003217700716560),(645,123708212748441),(657,1540298698364862486),(659,4612172442924828983328),(669,127558717841460),(670,1914226675017990191),(681,1567320846489067548),(682,307041169708493860410606764060),(686,125909182669001),(689,139103120875677),(693,16979828788),(709,110513871855668),(717,1153045214564720797),(721,2398355981898344538134),(725,34155733495824480477560849),(730,4169387546856449810457),(731,4169356013962476527624),(732,812186593374793230411010482246),(733,8560253131031535730821),(743,59153140828614983371089976507165425700),(744,14056914439506095644745),(746,881497936505247464562423439365),(750,9445872501801958703156),(751,7516782656),(756,11363433064927097757716),(760,391853303111426070),(762,563012082606710829),(767,7382507558),(768,11363649245956354228265),(770,9335052420824188600454),(771,59152937974807478921969944492704645156),(773,279803768724151286813908172808),(778,111234309995293603084910637),(784,277331515939669825596911108140),(785,9187491980684071280797),(790,41376562282337582873147072985474342937),(793,1612350795784314959),(801,37783101119885884734742548),(802,1603350194404761668),(806,279807698323392388059114111008),(812,1860048775021256742),(815,69952773394358380187920401386791182358),(817,60477300711465),(819,77380439897765808062627926),(820,34155733495845924578508832),(827,262470492037476336092465086468),(837,15089999660526313381934),(843,210014908981327),(845,126035128867287808038314025),(847,4612122919271846379549),(857,3481897),(858,1769950938648330244),(859,1787965337157812228),(860,13208323652227797712937),(861,1751958533056086060),(862,1823994134176776196),(863,1842008532686258180),(865,15385147558008749203476),(866,436896997510225961),(868,3547445),(869,209464347377686),(870,188570942292006),(871,3350793),(872,3350797),(873,139101375537204),(875,136902151184436),(876,1769972931565568044),(877,12987016787982040137801),(878,4516380041046413477258176878303836370794545184),(879,636368282696950539571294249095),(882,3449113),(884,3514649),(885,3547417),(886,3219739),(888,3350811),(890,495449291163705369),(891,13489971252),(892,3547421),(894,1135044010664796361),(898,3449129),(901,3547433),(902,123708817088660),(903,262472305979671133941301526556),(904,1783483730447679532),(905,14499618272979467206722),(906,1819512527466643500),(907,1842030525603495980),(908,12876304794493026664514),(909,14942340130748496445506),(913,123615026459538941398024208),(915,13423403151),(916,3121461),(919,7564070381717485133959),(925,3547447),(926,62128715915337),(927,1802261),(928,67132261031769992436841700808414363654),(929,10330505473189151449105),(935,3547457),(936,3252549),(937,1153058409174016169),(939,7121204408760111628421),(940,37783101304554912215531573),(943,3318109),(944,34156249986663390040768556),(947,1481746407194722384),(948,3481929),(949,279807697917532495987616301081),(951,1878068121400131634),(952,1896082519909613618),(953,14610298737421724516418),(954,1333088032106160135),(957,1026900988382969956),(958,59485184138904297180464477873870585900),(960,29319919527919614859411478),(962,3449175),(963,11806479192865823432752),(964,3514711),(966,8191322755910046236806),(968,4058720595963329880089),(969,125908847116494),(970,1121520014622662780),(975,3514721),(976,9798992004),(979,3416421),(980,3449189),(981,3481957),(985,3449191),(986,3481959),(989,34155733495852522185310281),(990,995399429886844960),(995,3481969),(1000,1008890439170834528),(1001,563003285574262809),(1003,990902429477290097),(1004,9445602261633315512372),(1005,15385575404921151725609),(1007,51177427936563469212387987540404125700),(1010,1715933587817988144),(1011,68916188137897948341239860),(1016,62129185497129),(1017,136354073264332),(1025,1333140808999944228),(1026,4612194980714644938793),(1028,869298643609600052),(1030,1153058409375342745),(1031,138554371571901),(1037,15385134050510213914643),(1045,139101174472756),(1047,53332152950809),(1048,563003285574238233),(1054,227061969952881),(1059,170981642190886),(1061,1711436586065436741),(1064,999903581216882721),(1076,136900204765236),(1077,500914421684389410373760454653303683801132),(1078,77379665039929768600305680),(1079,9298280535364602503364),(1080,139104932864184),(1081,15101100189),(1082,702645114753835061),(1084,508962286787174420),(1085,4612235510912603635741),(1087,77378632022261638986366992),(1089,9445602261629959307280),(1090,138546787024920),(1092,114859316620751259287593005),(1093,1603336997244936233),(1094,14942159953224739758086),(1095,279794096136858633875023380488),(1096,140754468184116),(1098,117653516066857),(1100,29319845686869884097708052),(1102,15369142405),(1103,14765236276),(1109,828750302903738518),(1113,262470492037476336092465086485),(1114,140752589529248),(1115,563012082606850113),(1116,77378373754327766762922036),(1118,479138177808791629520348145693450481958940),(1119,8191250689517230866567),(1120,2150158270771006118239077379776518),(1121,508960090045620249),(1122,51177306242105847302383458256748224518),(1123,309514329740872973494287368224),(1124,65967969568596936395267506744143880217),(1132,4612194965321817595929),(1136,59543766075636484630397008),(1137,8276163990502839726534314276036674),(1141,139103321661492),(1143,1153060608130384076),(1144,4501500985682296021017),(1146,140754468765916),(1148,136349240836228),(1149,1441214007527809041),(1155,896305396288897076),(1162,13134644792563807461417),(1168,1585320401323090000),(1173,227056735207465),(1178,421967748591690495735579832242329492824068),(1180,197369719693334),(1186,12987016787981905371153),(1187,1540284404713799759),(1188,9335169523751355654197),(1189,2892057),(1190,210015110283326),(1191,4612163435725574111261),(1192,34156213174253781957345348),(1194,28412966809682178847457288),(1195,9445602263833815302289),(1196,3383639),(1197,3383607),(1198,2287567419519688425480),(1199,2287634973514098982932),(1200,3416445),(1201,3121505),(1202,138555176222816),(1203,37783433354953239218593817),(1204,37783433323428041827393568),(1206,210014909112382),(1207,4058720597062372016160),(1208,3468379716618840866835),(1209,262472608284858969597722222636),(1210,279808000149081970839575068694),(1211,563001636306821145),(1212,14647043593583743614985),(1213,232759023736076107085114449942),(1214,170428463489046),(1215,3383679),(1216,3137917),(1218,1121486477437599796),(1219,29319919527919614054105110),(1220,125908846583941),(1221,3121521),(1222,8117270037547090878517),(1223,11363757328498918924313),(1224,26296830094016060927975446),(1225,101715093749800),(1226,1157564209166024768),(1227,1157562001754161216),(1228,828750302903738504),(1229,62126769479718),(1230,106115691282594),(1231,869295893421146248),(1232,10920981420936486133777),(1233,869287647083937928),(1234,1139547609687924788),(1235,136350247157824),(1236,15385147562956551528489),(1237,66497856775238581174190193),(1238,139100570230836),(1239,4706083587042561631185704712175669),(1241,4501501003276764282912),(1242,4501514514075646296096),(1243,101715093651496),(1244,55616233081574214498517032),(1245,4612235510914549817373),(1246,3210012724991264759828),(1248,1044961021121839240),(1249,210014909087809),(1250,29319919527907518755242016),(1251,1445708813008764960),(1252,2629941),(1253,17614238568164833406926900441416704025),(1254,101709120864280),(1256,1153058409375014964),(1257,15101173961),(1258,11806353092076122742801),(1259,122060220735623),(1263,563012082606768166),(1264,15385147558008749203492),(1265,65799077966111156447896891583153815584),(1266,833251703238492188),(1267,3468379716619109343251),(1269,101165338329104),(1270,122060220457095),(1271,67077591801897),(1272,139102986403949),(1275,14765154356),(1276,136349710721076),(1277,67077793128489),(1278,3468379719917845553172),(1279,1121522215256924358),(1280,105562780344361),(1282,84122639663156),(1283,262470492037476332793191841836),(1285,103366442246196),(1286,5755947152634022469685),(1290,16979828884),(1291,1044947826982305928),(1292,3416373),(1293,3578961113414436593686),(1294,10268778629),(1295,112713432014995),(1296,1724914395571945504),(1297,62128715735081),(1299,29233155004771096251301176074144553634511502630918),(1300,1013396238090027144),(1301,4612122919271846354961),(1302,1013431976714641553),(1303,3383655),(1304,563012082606710825),(1305,210013231210558),(1306,4612194985664729186352),(1307,4169459608299785142320),(1309,563012082606784560),(1310,14765236377),(1312,703187724824897537175839735820),(1316,828746454008995892),(1317,1391681012522254396),(1318,37783433282875301464145940),(1319,1711436584387518493),(1321,309519165702432890982991708228),(1322,120956547833989),(1323,1711489367120257146),(1324,37782510954681564624494617),(1325,1540284404713701401),(1326,170428664791078),(1327,1855518784765788192),(1328,292766964483670048),(1329,11364239310426204446770),(1330,3732359554131425573421058676301860),(1331,941321049181356124),(1332,2629929),(1333,128108407095337),(1334,14832746653),(1335,127558718398628),(1336,14508622639543973983731729),(1338,3449161),(1339,20771155060629888646737203813885034520),(1340,3137847),(1341,549490835746865190),(1343,1135034664815788228),(1344,1337631219118637104),(1345,115461603265161823108702321),(1346,37783433305410893599178784),(1347,169328817643556),(1348,11990861078954968186946),(1349,67077591777318),(1351,175926222913568),(1353,196833385521199),(1354,4501442454832206561312),(1356,279803768724151291762180300820),(1358,10920927384338698674214),(1360,6287809440369946884149918021337094),(1361,11363433067675876794373),(1362,37782916796576829731733536),(1363,1540284404982276118),(1364,1121502421094473780),(1365,19647332235247982129446932),(1366,12987016787981905764384),(1368,37783433354935644885319712),(1369,37783433354935644281241632),(1370,3468379744108309430294),(1371,14020088513050473668653),(1372,12987070831176427577376),(1373,3514697),(1374,24181209932205710035435528),(1377,9445602261634255175837),(1378,12987016787982039916561),(1380,238048428572710),(1381,12101573072442572193800),(1382,99136086609449551411879961),(1383,29319845686892426971840520),(1384,12101573072442572193860),(1386,1000287590675154022842249773078),(1387,563012083076808752),(1389,4169450602750603173905),(1390,34155733486834876428845064),(1391,14899962013),(1392,10330568530181004402708),(1393,279807395833728110513388732462),(1394,1387177409069359124),(1396,24181209932196912868540424),(1397,71333560125763489279221905),(1399,227055459901462),(1401,562985691508899862),(1404,29319845686869884097691656),(1405,864776896871931929),(1406,37783101322569310993514564),(1407,12987070831177568067609),(1408,47833453740057),(1409,12987016787982039588881),(1410,19647258394216945212882952),(1411,19647332181193240051105812),(1412,6789122479188067008644),(1413,210014103650355),(1414,130579668687734103938957320),(1415,170427859410966),(1416,761877),(1417,1121520013615366168),(1419,34155733495845923638968337),(1420,932334193576419462),(1421,563000535318757408),(1423,684600475513331736),(1424,990895282853224595),(1425,1072075721021279122924192833544),(1426,1396163716797767705),(1428,29319919505397767626555414),(1429,125908846542981),(1431,86321730322579),(1432,7416419867934143488133),(1433,1072088114281993257530836820006),(1436,14020088513050473963612),(1437,14020088513050473570349),(1440,8191075030989150511246),(1441,7637744768020833730696),(1442,4237311749177297981555786200275051154778791982),(1443,1013430876867526816),(1447,8302025743298712887456),(1448,1661854653530554376),(1449,11806479192864883712025),(1450,3137895),(1451,3726548576804404535316),(1452,106389641527147772022104089),(1455,10920801280799883444249),(1456,1860047125082587158),(1458,16980385988),(1459,12101573059248230899720),(1460,210014909112414),(1461,1607853794636169276),(1462,1265571974269681686),(1463,1540282755445891091),(1464,4095582550115855319084),(1465,140754468700361),(1468,309519165886850777280309231657),(1469,563012082606669862),(1470,828754151395762311),(1472,4169459615997775708196),(1474,563012082607030352),(1476,1139534415212847257),(1477,3579060206902842753046),(1478,1153045213624926303),(1480,60478710095894),(1481,14020088513050473963580),(1482,1153045214429585441),(1483,118211393142937),(1485,101165808427141),(1488,140754468479133),(1489,636367678234040732257176682636),(1490,140754468741308),(1493,117661166862407),(1495,34155881083317008778731552),(1496,99140034136120129107468309),(1499,77378373727299019824046181),(1502,176478999003198),(1504,196819964174374),(1505,309519165702428384634584989728),(1507,11806208975237504278545),(1508,6789090951241090170896),(1509,684626311486185496),(1511,67077793103910),(1512,123615100264526885496700934),(1513,77379554359465331444252834),(1514,15100780691),(1515,16980385940),(1516,1139516821281816738),(1519,67077793103913),(1520,210015110414398),(1523,15100780697),(1524,2535581007852476998544656895041580),(1529,1787965337627713540),(1530,7121289990348714803263),(1531,196820165500969),(1532,123314603042287727034376258),(1533,208924121587772),(1534,13577312605488041173069),(1535,10330361346456203501573),(1536,139104932864201),(1537,1711436585461653564),(1538,111230510447942460804563023),(1539,11806425149670160670752),(1541,7896071240446439505981),(1542,139102919516317),(1545,9445602263833278414911),(1546,20771337604794015790745954374455230493),(1547,4612122919274463871008),(1548,20771337599837721755952508793843449885),(1549,16980222153),(1550,170430141284371),(1551,170428463259667),(1552,1585320401255530525),(1554,88514981232656),(1561,136354408882380),(1562,169882130620457),(1563,1711436584052031547),(1564,170430141087763),(1565,24025899075),(1566,196820165500998),(1567,10537312308),(1568,1396163716596441095),(1570,1657454962584436816),(1572,74961075566961964667256977),(1574,1711436585461653596),(1575,13024392145892263796744),(1577,136353871487108),(1578,210027525054511),(1579,732948758531360015135107252228),(1580,3579078225696647258134),(1581,107602810669858705757347881),(1583,68725986828317),(1586,1711436584253612092),(1587,8301904129062719357064),(1589,13209454079376720781344),(1591,1612350795582660649),(1592,195720318328900),(1593,8032705744873831707113114852130845),(1594,168797668150216573936684183442075429158916),(1595,25636462686),(1597,12101424440460527869977),(1598,16980353230),(1599,14020088513049668231213),(1600,1950127362490720288),(1601,108312969494662),(1602,1333105624627839001),(1603,1333088032240345093),(1604,1008890439305035872),(1606,14508622630536774728974344),(1607,14764515349),(1609,118207567093831),(1611,210015110283329),(1612,563010430923350038),(1613,8043748802220925706402),(1614,1044945627757215825),(1615,122113314174702019414401056),(1617,544722937205041189675008729096),(1618,4501428928088392564768),(1619,1445681871416770568),(1620,19647332181198188725927944),(1621,14765236371),(1622,36875705778900111823470621),(1624,279808000481105357465560014892),(1625,77379554359465328021217381),(1626,1117010918779699332),(1627,1950076232515371016),(1628,9298059801252393132119),(1629,24181209923189713613799432),(1632,1139540463197847709),(1633,125357748551812),(1634,122060220211335),(1638,2941239),(1639,197366498344998),(1640,14942340134597927993410),(1641,14610298741271156064322),(1642,51681207738406),(1643,262470492037476332790977060868),(1644,20771479621280159013947425708774359069),(1646,101165338599536),(1647,12987070831177568362525),(1648,11806479192864413949969),(1649,8032705744873831626048321559461917),(1650,29319919473846178935898120),(1651,1031446924644434117),(1654,8560226109435851899015),(1655,1657386790648406055),(1656,61147003104704680988997221355635703874),(1658,1000287590675154022842518306838),(1660,14698127508),(1663,436896996973215769),(1665,2398355979150169473032),(1666,4612194960923569815584),(1667,549501284194582575),(1668,4612235516959112011801),(1669,210015110414430),(1671,6493974569610130817159),(1673,1067478469435760772),(1676,170428664791087),(1677,170427657928711),(1678,51509734935509093607023667548965191684),(1680,1117012568382750917),(1681,114859316620756203868667949),(1682,14020088513050138124341),(1684,905324690909896837),(1687,563012083076792400),(1689,36876406899307695263318048),(1690,828750302635278483),(1696,136901614182452),(1697,495235562099890609634571075656),(1700,563012082607046716),(1701,292766964685078550),(1703,13577312604388260847633),(1706,101165338599559),(1707,1612350795582922825),(1708,210014304976958),(1709,34156213124709237045723168),(1710,15369732297),(1711,828750302635262087),(1713,309514329740872988338164072470),(1715,125909182554260),(1716,1139536614571606189),(1717,34156213124698791014170662),(1720,4058725100662469214230),(1721,3210003713942310035476),(1722,549501284194697296),(1723,1802309),(1725,1387177408666705956),(1726,4169356017811304136712),(1728,195720318328868),(1731,37783101264009320020279328),(1732,8052809885368284702762095335383058),(1734,1540278906820018201),(1735,123709488234653),(1736,4612194980714980483113),(1737,71946615422696261560994911438455848964),(1738,1802373),(1742,10330568523584135995417),(1743,10330613566177009647636),(1744,1387137825576951828),(1746,210014103625815),(1748,13577312605486161862673),(1751,120959769223301),(1753,828746454143139973),(1754,1013431976714698897),(1756,106397573627091220791820296),(1761,169328817643540),(1762,887310291930628229),(1763,15369576596),(1765,1013431975909367965),(1767,262472003526792244406432153644),(1769,16980385925),(1770,210014103412795),(1773,139104932602013),(1774,170428664791062),(1776,180758893067846718323998040081),(1779,96718677692073663508422681),(1780,122060220784775),(1781,170428664815638),(1783,6087934511562433011760),(1784,1711436585126060123),(1786,16979828889),(1787,10330505459994743455761),(1789,14698111124),(1790,11806208975238779346969),(1792,1013430876330598560),(1793,508966138299318320),(1794,51509734935511209227198982651962769412),(1796,1585320401457225760),(1798,1396163717603172377),(1799,32039854985043497655459884),(1805,9445872497404113436834),(1809,9298280511169976664088),(1810,13154590867),(1812,136354543149262),(1813,8187715631),(1815,12987016787982040014877),(1818,1116979029519540358),(1823,25636356155),(1826,1720443784515035223),(1828,508962289538809894),(1830,13577312605487772540976),(1831,1720435537305329726),(1832,968380035106021512),(1833,262470492037476332790507159556),(1834,58337201673477412225163406),(1835,20771337592410081520240228793716146205),(1836,11363649242107862130708),(1838,8191322730618124664967),(1840,13577312605488510918735),(1841,119687567288493311217205314),(1842,120959769190533),(1843,1711436585125765173),(1845,1396163717401845785),(1848,170428463489065),(1849,123709756670112),(1850,210015110438974),(1852,139104932864188),(1854,163284255154217),(1855,210015110439006),(1856,309519165997544756919495245870),(1858,1661881595122647120),(1860,13577366650333441073200),(1861,8301904129062719258757),(1862,55528894365737),(1863,1657386792661942317),(1865,1477228511902638148),(1866,940945655644529074519124312141),(1868,1819512527936544812),(1870,188022797295635),(1871,1013431975908999325),(1873,125908846616709),(1876,1860038328989589566),(1877,292766964685078548),(1878,66498188942734347585355909),(1879,196820836663334),(1880,67103316025426146988507271),(1881,1860038328989589545),(1882,7416419872882147172505),(1883,1787976885251268612),(1884,869295893689606294),(1886,7121298999747529801881),(1890,8191340761509577040022),(1895,11363487112520941248532),(1897,7305658333200229924999),(1899,14610330271413866733609),(1900,10920657160113913782279),(1902,196819963920425),(1904,106113677393944),(1905,869283249036984348),(1909,106113677393948),(1910,59380406329385),(1912,307041168638461097597651427356),(1913,14020088505352482988085),(1915,14905446628856040955950),(1919,195719848296484),(1920,88520954478620),(1921,88520953921552),(1924,76472675441733133644497041),(1928,1860048774350053438),(1930,1477231810236194886),(1932,4169459609949992132625),(1934,210563859267622),(1935,188573828235302),(1937,136349710737557),(1938,136349710737540),(1940,136354543165644),(1942,8191219157173013758094),(1943,58337681405931764137042065),(1944,1013411082570768519),(1947,55616233018523269959516200),(1950,4169401057656271274006),(1952,196820165476399),(1955,4612194980714175078429),(1959,122113314206249757129834525),(1961,981896882443313287),(1965,8560253131035562279046),(1966,1612350795784314953),(1968,67077592096815),(1969,195724143591525),(1970,11879637126),(1975,11363937476332505939988),(1977,32039855025575894636969988),(1978,13577312605487772336145),(1979,11806425167262682431505),(1980,7637857366808617689224),(1982,120410550632592),(1983,6815127335798129937043955002908697),(1984,864775251229179968),(1987,231996580512209646855947702481386629319701062641401862),(1988,1932095923027591238),(1992,1117003218775326857),(1995,18135842811238431282331656),(1997,423374103127572512),(1998,8264843959344669401113),(2000,1153060608197370013),(2002,508958439100555305),(2005,1000352269977598010409617891360),(2006,9445872500151751557277),(2007,279803768797938281253037219872),(2009,11363757328498919055401),(2010,9150274191577006022788),(2012,1153045213558153369),(2018,702645111263600673),(2020,1612350794844676137),(2021,1000289707808124493122297569312),(2023,15089945617330784911409),(2024,1153060607929049248),(2025,170434436276277),(2028,1153060608130424992),(2030,981899631423717575),(2031,1585320400987488288),(2032,16979828883),(2035,279803768797938268057018507284),(2037,1000352269977598010409013837856),(2038,8191286718314249896081),(2039,62568921720526574835605640),(2040,13577312605488510771273),(2046,1387141674538803220),(2047,96725429056282854917668884),(2048,125908712800453),(2051,436896996973256726),(2056,7674566190327542120583),(2058,68627683109179902579236928475881578514),(2060,262463237855265752723526688774),(2062,419245490366227133614272204014627229769734),(2065,16980336836),(2066,84122639843440),(2067,62128917241929),(2068,47833453764633),(2070,18135842874288826065534996),(2071,3579060196456140087321),(2073,1117002668414541833),(2074,5838675975),(2075,47833655091225),(2086,1540278906215882774),(2088,12987016787980898795549),(2089,12986944719391476154397),(2091,10330613578271906013204),(2094,1000348642941646050462498267156),(2095,6789122479188066500624),(2096,8276094662233603991441753449431069),(2097,1010191112170163810792387452994),(2098,210014304952407),(2099,1365185175439622160390),(2101,99143871148963304418385990),(2102,15089733919008555704326),(2104,1612349146114220115),(2106,13134568224772870938629),(2108,1010196854899879905402200621122),(2110,2150098845719558013830939430526982),(2112,1044949476249731207),(2113,25636487227),(2114,1540282755445891079),(2115,435607954930828453739312696836582212288518),(2116,1860047125082218503),(2117,1860047125082587199),(2121,900825485100638272),(2122,29318849481636657039179805),(2123,7464206541237011115812727172841516),(2124,4612194960923569913897),(2125,633893309312767021187264168093),(2126,11806208974137992618001),(2127,911191574073109562025365282864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693760 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a215ac2951491 0xa546338a1d1abe 0xad615482b503fe 0x319c1b28a1d04ed) (w 0x9de15a82a9052a 0x90a154c05f1239 0x2492121c261036a 0x9dc1218261036a)) (q (w 0x2c49741b58606 0x98613b82608487 0x357c0b38a1d0151 0xfa414a858b1492) (w 0x6d613081b50606 0x52130c1e50591 0x4740da4277811e 0xc1c2f88014836b))) (q (q (w 0xad611f8abc852b 0x18c473f8b551db9 0xb641b68ebc8573 0x3e947468025076e) (w 0x268a162c1b5002a 0x29c23481e504a2 0x17c4988583058a 0xdc4a09027121a)) (q (w 0x946330834f12ca 0xb1648690271281 0x1d8c034826908a9 0x4a4144899f19ba) (w 0x248c2f8823f0b06 0xdc1a780d51756 0x592144c1b5060e 0x79455081291006)))) (q (q (q (w 0x24146208c390672 0x160c8138701108e 0x8fc18381690cb2 0xb5e0da86310cc6) (w 0x28bc17c87c1213d 0xfc476e82d9072e 0x24040f2842f07ea 0x18c433183b705ae)) (q (w 0xdc144814704d6 0x9443518015036a 0xa26330834f0f2a 0x1a8c0a3826b0335) (w 0x1e820cdc28904a2 0x66c2348e2504c2 0x23d44068461069e 0x1a8c1a7819b00be))) (q (q (w 0x321c18f419b84a2 0x10dc61c8aa1010a 0xae442387010e4a 0x5a481385830cb2) (w 0x8fc3368a8b060e 0x2fd2128c0150c62 0x160c73a836d1dc2 0xd1c20a89df04be)) (q (w 0x18c40cd8147088a 0x26bc11b8661006e 0x17c05385fd08d2 0x28f212fc1b5069e) (w 0x293c33e88590a7e 0x247472287f512c2 0x66c33681b504be 0xdc106805f0c62))))) (q (q (q (q (w 0x7c475a425f8cc2 0x1fd44b08a4f10b2 0x97c308891d1c8a 0x17c1068661006e) (w 0x18c40cd834f036a 0x45c09c8d42841b 0x178c42981f11d72 0x1fd42fc8961149e)) (q (w 0x6d48138e451206 0x183c1068631069e 0xda12fc19b0c22 0x97e12f826b8cc2) (w 0x330c0858f310ef5 0xd3c48e81ff1736 0x383a144c19b0c22 0x39d473f8da50b12))) (q (q (w 0xc8216bc63112fe 0x3ba181c6811622 0x45c01a8167002e 0xe2c77188571d72) (w 0x1f8c392830306da 0xc1c107822705ae 0x17e435382b10bc6 0x198401b82890ea6)) (q (w 0x183c30b861904be 0xd3c0da81690c06 0x5e106819b0cda 0x3b8c42b86a707ed) (w 0x192432584e505b2 0x14fc288811710a6 0x19fc33e836d0716 0x66c1a787e30f82)))) (q (q (q (w 0x391479b4035836a 0x19843d08037011e 0xd3c1e6810b0236 0x2c22047c24d0336) (w 0x3b843ab80ef9abe 0x9aa12fc34f028e 0x39fc047825f0b06 0x83400b803512fe)) (q (w 0x5e0cd866d0c62 0x281c4b087c11d29 0x1ec451782e31d02 0x17cc5bc85890b0e) (w 0x17c480842f0572 0x19b40b4891f123a 0x370a01ac23f0c62 0x23e50c89610242))) (q (q (w 0xce476e851d1cfd 0x18c439987b10fea 0xdb40478121847e 0xdc01a86a707e2) (w 0xedc1e18ee10cc2 0xc1c5188e2b0cc6 0x19b40da834f028e 0x5c00a86310336)) (q (w 0x9443018ad6806b 0xfb416c826b0b06 0xd3c0a3808f06da 0x18c433183b70cda) (w 0x66c00b801503ca 0x9aa01ac1b5006a 0x6d418380350242 0x5e00b80150336)))))) (q (q (q (q (q (w 0xd658988050029 0x1e8401b87570529 0x4a409c813d027e 0xd3c0da8eb9022e) (w 0x3560f2801701aa 0x35440e8a2b10bd 0x66c1a781b519ba 0x5c33080370b06)) (q (w 0x7fc5cd80ee81ab 0x5c06a8923069e 0x39c461c8f8681df 0x1c94395895b0d66) (w 0x24cc0b4823f1b86 0x198401b86a703fe 0x248c5f3885f0716 0x6d40cd834f01aa))) (q (q (w 0x3bc812804501e6 0x3cc400a4121802e 0x248c07790250242 0x5e1a7801701aa) (w 0x3561c5854b0d05 0x326a077c2730029 0x48621f8c1b0c0a 0x39d205ac0b5127d)) (q (w 0x25fc7338b3b02f2 0x1f0c3e08961145e 0x34bc32485470a82 0x139433686110b96) (w 0x151c69741798c62 0xb4072419b8c2e 0x3f147ce883681cb 0x21840e48840841b)))) (q (q (q (w 0x97e247870e84a3 0x37a2135cc650259 0x182420642738b32 0x88e0f782228513) (w 0x56214ac1dd0e5d 0x180c310415982b6 0xac631e8f6082b7 0x22ca16bc3fb0ced)) (q (w 0x7744d5430387f6 0x4c615d8130868b 0x2c5a1a3c37f0c85 0x854002434b89d6) (w 0xd3e0618eb0800b 0x105a067c297019d 0xc1c67a429783ba 0xd9634d89a886bf))) (q (q (w 0x521a8c3510029 0xbf400a42fb85f6 0x896112801485fb 0x5217ac2f50029) (w 0x17e400a43018602 0xdee2fe801486e3 0x521c8c5fb0029 0xcfc00a434d869a)) (q (w 0xbde17b8014867f 0x52132c2650029 0x29400a40a18142 0x29e0538014814b) (w 0x5204dc09b0029 0x22c00a4097812e 0x24e04980148117 0x52114c2290029))))) (q (q (q (q (w 0x89c00a42498492 0x27e04f8014844f 0x521c9cd410029 0x9b400a426f84de) (w 0x9d613a801484db 0x8ca00ac2710029 0x9341ac4233849a 0x2a612680a884e3)) (q (w 0xd4a1abc24d06ad 0x9341aa4353849a 0xd560eb88c8849b 0xd6646a805f119d) (w 0x136c2a3861f1549 0x54c013831e872f 0x6cc503402781fe 0x19b42a385850b3e))) (q (q (w 0x1fec3db81a28367 0xe8e00685ba8737 0x242c40f903316cd 0x99e61f826687b7) (w 0x3a2a1f0c5451d01 0x26c6d943e98136 0xd96308836487ef 0xc7a1fdc2771ca1)) (q (w 0x6da201c0f70616 0xba468141b7827a 0x3adc1af44058102 0x185c1afc7730e36) (w 0xdfc34086830cde 0x10561dc8004881b 0x105e2b9841f0a2d 0x30e468c84150999)))) (q (q (q (w 0x1cac4ad86b3066a 0xcd611f83070e4a 0x10642fb8009045d 0x144452b83288013) (w 0x9dc0c389b8882b 0x28740c480a88843 0x10fe39381c08877 0x61c1fd44458a56)) (q (w 0xa7614e8e70830f 0x25fc6ac8c93089d 0x1136211849287f7 0xd0408e80430cd5) (w 0x114616c82748087 0x9d222ec22b10d1 0x1ab4335445f846e 0x151430e8b7088c3))) (q (q (w 0x288434c44638a9a 0x11a61fd874488cb 0x270a237c4d313fd 0x1ed43c487f90a46) (w 0x10bc23c86310f6e 0x172c480801711a6 0x330a23dc9230252 0xdf422d43f787ee)) (q (w 0x5c46988570903 0x357c52a87a08943 0x45c7f0857502ce 0xdf449388571e02) (w 0x5c469845b06fe 0xfda254c3510947 0xfde1a8891d08f6 0x1a440a85b71245))))))) (q (q (q (q (q (q (w 0x32240b0816303c6 0x3cc1fb85130846 0x234c48083510952 0x9dc3e84423802e) (w 0x322223dc16102ca 0x11ee1a8847b1736 0x108e23d81c50845 0x108c08e845d07ed)) (q (w 0x95c7b280ee87ef 0x39d43188f1c8847 0x29c28c83a288bb 0x12821d1c3f706f6) (w 0x7140798869022e 0x108c0308b7d02c6 0xdec053835101de 0x128602f83f688f7))) (q (q (w 0x12a608e8c8902c5 0x58c0e280f30945 0x9d4125813d0592 0x12a411a827d0542) (w 0xdec05383510942 0x92e1fb83a308f6 0x1d144ad8e710239 0x3c040f18815178e)) (q (w 0xa861df816302ca 0x1043d38c5b0655 0x320c3998407083a 0x4f409c833b1eb6) (w 0xefc15081291912 0x5c4698519047e 0x1fc449140418496 0x2474125801711a6)))) (q (q (q (w 0x1f9a020c0410bee 0xaa42e68e8d0212 0x20543d082e71912 0x10404880a3013a) (w 0x106125801711a6 0x1acc3da80730551 0x1ccc39b8a190f4e 0xc1c00b88d314ba)) (q (w 0x92c020823f0682 0x1a400d88148083 0x5840b181c503c6 0x4a482685f08037) (w 0xefc366811d0036 0x5c4698341047e 0x104480842f0496 0x8fc4cd89228037))) (q (q (w 0x5c469824b0036 0x2a72020c9250037 0x1ce16e8e890582 0x11d2048c3771ff9) (w 0x3a0430b8d7b17a2 0x4f63a884108213 0x266a125c08b1a1d 0x198448742a1847e)) (q (w 0x187410d85d28553 0xb061c4861d16d6 0x95a173c5832109 0x92402c828f044a) (w 0x8960538e5080b3 0x4a02cc05904dd 0x13ba137c2050b2a 0xe8e2e385c30ab2))))) (q (q (q (q (w 0x89e31482270bc9 0xfde13b809b0f41 0x2412208c6bd1f55 0x10448744098812) (w 0x11ee7e78474883b 0x10460b48c1f0821 0x37c05880bd0025 0xc341b140bd81ba)) (q (w 0x1bb436c816b0ce2 0x425a06ec2f10e3e 0x37e2a085470cf6 0x9b20b5c2ed1ee9) (w 0x108a178c20f046e 0x3cba032c0ef00ca 0x29412b40ef8602 0xbd484d42578602))) (q (q (w 0x13f21b1c1f907ea 0x3845a182b3093e 0x107441b42b3815e 0x127e1b680ee8847) (w 0x4e60b3813907ed 0x77405782fd01c1 0x8b43148aea81c3 0x1bec62b422d875a)) (q (w 0x52664382190292 0x20e210cc3071f65 0xddc61b44a1836a 0x128625088d48947) (w 0x22e04580970f41 0x92a04bcef70fbd 0x2b400987a10162 0x1c9c45f8442815b)))) (q (q (q (w 0x110e51390868163 0x962254c11b0f41 0x56a038c0710482 0xc7a0adcfb30c02) (w 0x19a2120c31d1de2 0x1b247ff42598b0a 0x18ec4b744c58e9e 0x328a265c58509aa)) (q (w 0x242c40f903309ce 0x23dc49b840a899b 0x24fc6fa88411216 0x134600588f48817) (w 0xf3429f86af0816 0x1d32205c6610b3a 0x13560e8802b04ba 0x144407981d10901))) (q (q (w 0x48465a44d990c2 0x48660d8d951866 0xc244bc847b1609 0x32d2184c7730616) (w 0x14fc26c44e19936 0x2102205c6610816 0x3fc66b44d9947a 0xefc22d828b0996)) (q (w 0x24dc26c81d706fe 0xb52265c90b11ee 0x116c1458a5901fe 0xb560eb837f077e) (w 0x116e08b81db0401 0x314c22d82d51081 0xf3429f84cb1b5e 0x15042a388f7126e)))))) (q (q (q (q (q (w 0x102c4a1854b10c2 0xb94016893485ab 0x34645438ae50772 0x1cec3648de707b2) (w 0xb6183837f0e9e 0x42216ac66105a9 0x12cc0288cef01ee 0x2b2c5af81570ca2)) (q (w 0x29d438286e50f8e 0x1d1c3a4874b1432 0x13944478c071f5e 0x75c040837f05d2) (w 0x426012892e80a3 0x21621dcc5970025 0x339a205c839022e 0x2c8c3d1445b8b32))) (q (q (w 0x132e22d850e8967 0xefc4ad8fd307f5 0x1e8401f82b289fb 0x6b4125816f0116) (w 0xebc13e81dd1e12 0xfe00880af05fa 0x2b5c51a84d71d01 0x13e400941ad8c62)) (q (w 0xa8442f41dd89e6 0x2d1c606848884fb 0x207c7d582b3838a 0x13f41df874511f6) (w 0x19e42a9893f0ebe 0x21040bd89370a7e 0xbf633082d5124a 0x207c105808f0e8d)))) (q (q (q (w 0x19b449f86ab03ee 0x249442083cd0a7e 0xbf44a1837f05aa 0x27243c341f78cc2) (w 0x654660894315ca 0x39740dd83b701e6 0xbb414687270162 0x4c40f84a7127e)) (q (w 0x2d3c16784ef097e 0x164c024813f0b82 0x14fc0fb819583e6 0x6ee16a8661124a) (w 0x12020fbc98d0a21 0x218442080fd04a2 0xbf633081bb051b 0x71416c80d7103d))) (q (q (w 0x1f041e983d11b52 0x13f439386310e8a 0x504662852b077e 0x640d88dd31216) (w 0x21842c9893f06fa 0xbf40dd853f0283 0x6c616a8661124a 0x164c2e181c5129d)) (q (w 0x14fc0d889430d56 0x6ec4308937079a 0x6c616a8661124a 0x2b320ddc34d0cd5) (w 0x198a16ac39b1576 0xaba17ec631076e 0x5e43ac42af8c62 0x2441c48a06875f))))) (q (q (q (q (w 0x3a3c0d943d19b86 0x1cac4bf87c72106 0x132483683d10e4a 0x16842cf83070c62) (w 0x151c23a866d1c56 0x11520d9c5850afe 0x10ac26082ef018e 0x1aec503871d09ae)) (q (w 0x29d43fc8631035a 0x1f92063ce7f0fee 0x6b630c8b3b1b42 0x1b240d68091018d) (w 0x19b43188e7f0ffa 0x10ac21988c0818f 0x1bac586855485df 0x55c2bf85850dce))) (q (q (w 0x26721e8c0811fce 0x39541f684899ad2 0x11c1a28c530172 0x77c1e881d5103e) (w 0x19e447b89370a7e 0x23741d4817b127e 0x44005890b0362 0x30c24481c087a3)) (q (w 0x116c62983ff0f42 0x2cac0ef8c0d1642 0x14fc1e880f30a2a 0x440d888dd0752) (w 0x24bc61a893e8187 0x70439f8e588383 0xd5c18380c3125e 0x198442089250a7e)))) (q (q (q (w 0x3e5c668805a8187 0x72c0408fe7191a 0x8fc216405b81fa 0x242c12e805b0e72) (w 0x72c47b89370016 0x30d472c405b81fa 0x3f4183805b125e 0x24fc06188610a92)) (q (w 0x16e3308841124a 0x30e0d08b2b0f41 0xfc4ce8fef0159 0x2c8460683010116) (w 0xfe00881df0752 0x1554245834f0fe5 0x24dc2bd857f0b0a 0x75426640ad91ee))) (q (q (w 0xfc40f8503015a 0x19e4492853f028a 0x2b660681df02f6 0x6843d08ead0a29) (w 0x77c59080ad0383 0x1382056c53f0752 0x70400680ad1836 0x14fc0ef8c0d1642)) (q (w 0x6c446e80110752 0x16143188cf0801b 0xf1431b84b6815b 0x5445f989e30ee6) (w 0x1e8c03b807d0dd6 0x2b42d68ce51c7e 0xdac14740ad89ca 0x1fec05640bf817e)))))))) (q (q (q (q (q (q (q (w 0x23dc49b825d0f96 0x173407e81cb0cf2 0x2494005890b127e 0x3443085430a92) (w 0xb1a056c1b1124a 0x18e462a82bf19de 0x1f2c39c8a071c1e 0xdb41ba8c050ff6)) (q (w 0x1cb418f831d0436 0x24dc272825d0f96 0x24bc07e81cb11ee 0x482147c307127e) (w 0xa3c48541218022 0x150c2a4853f0242 0x16c056800d10c2 0x3633089251082))) (q (q (w 0x312427a80e1017d 0x242c40f85050602 0x77c26984e509d6 0x6cc49f405b8022) (w 0x242c056c93711ee 0x15ec2a58861099e 0x342c658894c817f 0x1e5c4b0897f1676)) (q (w 0x31a070c66d0f32 0x2ec2147c66d1c56 0x39fc14787f714ea 0x2c48584e50b5a) (w 0x150407081b10a7e 0x24fc49b88f70a8e 0x312450f8c32851f 0x134c272890b099e)))) (q (q (q (w 0xebc49742bf927e 0x24fc47b8937051e 0x210205fc943017e 0x15ec267890b015a) (w 0x344a1854b10c2 0x207a056c661124a 0x3841ab8b03072a 0x4442088f7126e)) (q (w 0x1b243d981b881c3 0x1fdc177867b0c32 0x39fc16a8d750ffa 0x139433685410a8e) (w 0x237405680e0851f 0x21842a085470362 0x2fc49f89430a96 0x2494420800d0d52))) (q (q (w 0x275c3d0400d8cc2 0x25e45f98154815b 0x1e344d38b4e817f 0x14440fb88750a56) (w 0x6c400c859d0a7e 0x16443c940e1801a 0x164c07042c78b1a 0xb3c7ee40e1801a)) (q (w 0x143c20f82d5996a 0x9ea1a7c0191d46 0x1b244b088891cce 0x1e3c32487cd0f86) (w 0x184438785510c6e 0xdae2978d7484f7 0x9ec2458d9505a9 0x24dc2ce8d0706d6))))) (q (q (q (q (w 0x640bd866d11ee 0x7e429f85c109a6 0x23740c189430c22 0xd3c497893f0362) (w 0x23740fc853f0b82 0x3407085930362 0x3861a785c0801b 0x692006c6610019)) (q (w 0x6962888d95030e 0x6c446e800d0a7e 0x32d417e80b084f7 0x24fc0f2827308b6) (w 0x2d5c497841f00be 0x42c20387a1060e 0x14446ca850f01e6 0x6c446e800d0a7e))) (q (q (w 0x24ba006c66104f6 0x35448586111aba 0x1b243cc87ef155a 0x1d0c25b40b183b2) (w 0x1edc54986eb2106 0x1e8c39c87cb0ff6 0x6c6556825d1ab6 0x18c4090890b09ca)) (q (w 0x72c47b8937001a 0x218449f83cd01fa 0x370a0ecc9251082 0x3f40e5800d0162) (w 0x1d450340b18716 0x28bc3e38d570ec2 0x194c33786710c32 0x2a1455287970f3a)))) (q (q (q (w 0x242c2728aad1b0e 0x24fa03ac8f7126e 0x24940ec89430162 0x6c2058c84110c2) (w 0x139407e81cb0c62 0x6c647b89371216 0x3d048418e8f0559 0x1cac517897f0f8e)) (q (w 0x7662e586310e4a 0x25f213dcf410ef9 0x28bc39d87c110d6 0xe1c1ba827b0f72) (w 0xc1c07e81d9063a 0x34ca0ecc5cb0c62 0x134c0ec857f0ce6 0x27c20d812908ce))) (q (q (w 0x326c65a892f0a56 0x16640d884470016 0x23dc49b800d0a32 0x12bc49f81cb079a) (w 0x157c63e85710022 0x2c4492884110c2 0x242c30882428163 0x1e643f78aad01aa)) (q (w 0x72c6e186c30d92 0x2c44a1838b01fa 0x2494420800d10c2 0x313c56740b1927e) (w 0x207c81981d5128a 0x242c0e08145007e 0x77c02d81211642 0x15d41d4893f001a)))))) (q (q (q (q (q (w 0xfe0588841124a 0xddc1c4819b140d 0x133c485807509ca 0x26cc2bd857f0b0a) (w 0x19b447b8937001a 0x128a03ac93f0c62 0x383c5038e751302 0xd0c30c857f0b0a)) (q (w 0xc0415f819b1a5e 0x3403a81d5103e 0x24fc71588f7126e 0xfc4a180b10cda) (w 0x417201fc841124a 0x28644ad8a2f0a7a 0xc1c37186e10dce 0x2c65258dc280eb))) (q (q (w 0x210406ac0fd0901 0x3faa090c84103ae 0x124409580770d7a 0x75c44c84c502ae) (w 0x1e8c375874f09ca 0x4bc208407796b2 0x1cec07f83bf1bd6 0x75c5ac87a30e9e)) (q (w 0x237449f890b00ee 0x3449b88f7124a 0x15d435784d080ef 0x3bcc01687ee8257) (w 0x24bc09589430c22 0x23dc49b800d0016 0x237449f884103ae 0x218403b8925007e)))) (q (q (q (w 0xfc46e88410242 0x2a64485402d924a 0x2c43c892e807f 0x72c07e803f00ef) (w 0x2494420800d10c2 0x2b3a090c93f005a 0x1394040803f191e 0xbf41f6412b9216)) (q (w 0x314c05c8e5506ae 0x75440f8047068a 0xea42ba812b038a 0xb44928841001a) (w 0x4f476b40478022 0x29d45e1826305a2 0xddc18c870b12c2 0x3fc3d187990f36))) (q (q (w 0xfc5568acf150a 0x242c2728081126e 0x207c1ab83948257 0x1aa4336812b03aa) (w 0xb400680471286 0x21044928121127e 0x3cc03b40478022 0xc1203bc93f142a)) (q (w 0x23dc49b800d0a32 0x250c005892f088e 0x2494090804700ee 0x11e46e893f005a) (w 0x1dc4978d911285 0x2d6203bc93f0016 0x242c01f80810966 0x48201fc2e903ae))))) (q (q (q (q (w 0x24fc023803f00ee 0x344208925005a 0x19b400680b0805b 0x250c1c5884101fa) (w 0xfe430802d0306 0x2d1a023c2c701c1 0x11c497861114ce 0x3449f802d0ad2)) (q (w 0x1de6ca849a808f 0x7e40c180471285 0xfe46e803f005a 0x2b0a023c0111339) (w 0x4440440e18022 0x4ae00883a48243 0x2f4a09ec01112ad 0x445ec41b18022))) (q (q (w 0x76600882f88383 0x326a121c01108fd 0x4470d42638022 0xafe0088906855b) (w 0xe72168c0111f59 0x441ee42d58022 0xbf60088b1885f3 0x1f6206dc01101b5)) (q (w 0x4411743198022 0xd160088362845f 0x162004c0110011 0xa3401f40118022) (w 0x134c622894880b3 0x207c15984a507a6 0x13f43a287c111f6 0xfc16383bf0c62)))) (q (q (q (w 0xb42b7893f1082 0x126c6c7428d80b2 0x1640168dd316ca 0x19b4058428d851a) (w 0xdfc006851101e6 0xfe0168569007e 0x250a159c2cf0025 0x6402c828d007e)) (q (w 0xbf41fc402d805a 0x23740d2818718fa 0x393201fc02d1326 0x166318823f16a2) (w 0x2e5c2958c7d0995 0x14a421f4187827e 0x18c433183b7030e 0xb449f813f03ca))) (q (q (w 0xb74364901c830f 0x3a3473e80710f72 0xc1c10b802517ee 0x24fc48588f7126e) (w 0x218401f8187125e 0x42c1fb402591ba 0xb409f899f07f2 0xfe46e802d1326)) (q (w 0x2da473a869712e5 0x139447b89370336 0x1f8c4bf866d1216 0x24944a18861149e) (w 0x293c3f587c70872 0x249448584e51286 0x24fc012803f10c2 0x23744c98224804b))))))) (q (q (q (q (q (q (w 0x212038c02d004a 0x112c73e8b0f1db2 0x21e407c8101047e 0x2c4978217028e) (w 0x1c40168447127e 0xaa012c861004a 0x21841be84fd0e8a 0x96492893f004a)) (q (w 0x15ec024813f087d 0x25fc73a8e7f076e 0x3433686810fc6 0xb45c4894303fe) (w 0x1c6180826c801b 0x250c1c5800d127d 0x3601688dd1712 0xf1c4a185670281))) (q (q (w 0x340168025127e 0x9400c8861004a 0x9602383f0801b 0x21603f82eb00b1) (w 0x5940b0810707ed 0x3f7417c8188820f 0x2e5c13980a90e4e 0x15cc3f98c33143a)) (q (w 0xfe426c815f0ac2 0x7c40a38117027e 0x23740a0c00d005a 0x5bc0624187807e) (w 0xc441fb82771866 0x4fc26c815f0ae6 0xb40a3811703b6 0x250a062c3cd001a)))) (q (q (q (w 0x340168df507ca 0x3164928187018a 0xb400684770195 0x9cc71a40c5818a) (w 0x65409f811f02be 0x32e016800d03e6 0x32c3938b4107ed 0x7cc09f85930092)) (q (w 0xb4062803f001a 0x3cc361403f8282 0x23742b481948093 0xb400680c5007e) (w 0x3a02006c0c50032 0x420c38a402d86ee 0x77c17d8024807f 0x8ec5a8402581c2))) (q (q (w 0x96a062c1bf05ba 0x32065c23b0262 0x9cc121400d8cc2 0x4c60ee85c6823f) (w 0x184462685d11a5d 0x5be46a81418c62 0x84461d86c90371 0x1a0452687b10fde)) (q (w 0xd4a0c3c66d0d86 0x11a41eb41898306 0x6961be802a832b 0x6e64058a011ee9) (w 0x6fe14e865314f5 0x242c48c9027127d 0x3c543874211801a 0x16243928763131e))))) (q (q (q (q (w 0x10bc39e8b610a5e 0x242c49b88f70c62 0x3448c8133060e 0x186425d8e0e844b) (w 0x263c68489bd0e4a 0x19b407e85450a9a 0xd1211dc38b060e 0x250a06dc02501b6)) (q (w 0x24fc4928183044a 0x89646e82111082 0xe2c4c787291805 0x60c81389248487) (w 0x3c52146c00d1232 0xa7624c848f0ece 0x1c6c07e80751b39 0x23dc0e585490a86))) (q (q (w 0x1d60068919126e 0x81c24c849512a1 0xc1c3b742078aaa 0x19cc29890650fea) (w 0xb3e2e5800d1232 0x24dc47b8075040d 0x18c44a18183124a 0x1e244a340758b96)) (q (w 0x10d40d4839b0caa 0xb3c03a42dd8b06 0x250c0c1892505ba 0x2c497800d1232) (w 0x25fc5858e5880eb 0x362437186e11432 0x3f42a489710ee6 0xb3e2c182070396)))) (q (q (q (w 0x1d646e80751081 0x1e9c40d85d50d7d 0x10dc2d28bf90dd6 0x172c6ba87fd0fea) (w 0x24dc47b8b690352 0x24642a085830cda 0x2c4978611001a 0x6b450342f9927e)) (q (w 0x2d143f786c90122 0x6b633c806a8123 0x2444ef82b70765 0x19b438780fd0716) (w 0x254215bc6110c62 0xada17dc495091e 0x172c17d893711ee 0x6a215bc6310c22))) (q (q (w 0xbf633684350b12 0x1fd43d383130edd 0x161c29890651a92 0x18442e582fd056e) (w 0x3448c81ad125e 0x29e45f041ad8cda 0xbe40d642b79cd6 0x24fc11280751082)) (q (w 0x6b638c854e80eb 0x1cf414e852f0b12 0x23dc4859027085e 0x8963188919126e) (w 0x6b214ec49905f5 0xa742da852f0b06 0x3e220d6c6310b96 0xbe60d4839b0caa)))))) (q (q (q (q (q (w 0x6b4188c4350b12 0x23dc112800b125e 0x21040068919126e 0x3f4184898e835b) (w 0x9e2112c37f0392 0x1c3c0e482251392 0x1cec70642258e36 0x126469282798fde)) (q (w 0x23dc2978583044a 0x2464336893f126e 0x24644bb800d1216 0x1d40d68841001a) (w 0x9e46014225927e 0xdfc33c806b125e 0x2104112800d1232 0x89649f8075035a))) (q (q (w 0x13432e8c7b1189 0x135c26085250a3e 0x246447b890b0852 0x2e4c497806b001a) (w 0x25843c28a75156e 0x342c3fa87f70ff2 0x89431b85890182 0x6b433c837f0cda)) (q (w 0x210449b88f700ea 0x1360068919127e 0x43c83687250481 0x4cc81a902f078a) (w 0x23dc5b48d590cae 0x60c4928583126e 0x3448c894311ba 0x1adc10e832280eb)))) (q (q (q (w 0x1e141738b6f20da 0x160c3fe87f70d92 0x249447b80750183 0x24644a188dd0306) (w 0x1e9414f4075801a 0x172c0998e0f021e 0x24dc47b85831ab2 0x23740c1892505ba)) (q (w 0x72c43041ad9286 0x1e7c49085a900b6 0x24942c181ad0ff6 0x230c4a188dd0306) (w 0x23dc3b9847500ea 0x2c49782dd126e 0x23740c189251216 0x16e00689191286))) (q (q (w 0x1d626f8e8517f9 0x134c59081d91891 0x24841d485750386 0x7543cf8861103e) (w 0x26cc3fd81c50396 0x24fc318867320ca 0x2c0c189250b06 0x2c497807500b6)) (q (w 0xa34492890b0b06 0x13442088dd0306 0x3448c89430c62 0x614485405b927e) (w 0x210449f805b035b 0x2aaa0e1c00d1232 0x1d1432b908920da 0x74c176820b08ca))))) (q (q (q (q (w 0x159c51642258c62 0x9062bd8583124a 0x4214677906d0e81 0x1b243c287c709da) (w 0x1ff43fb87f90182 0x207c1208d591c92 0x11d43bf8e99044a 0x23dc3b987130e36)) (q (w 0x24bc25a8447126e 0x3448c86310016 0x3a7c2b184ee8183 0x15ec2c1892503c2) (w 0x28dc0eb8f7e844b 0x11ec43082251f96 0x1dfc74c836f06fa 0x23dc389871b0182))) (q (q (w 0x18c425a8447126e 0x2464005892f0622 0x138c32640c1801a 0x207c128827985da) (w 0x24bc3098241044a 0x74c13c428d8016 0xa7e7948db484f3 0x159c13c881f09f6)) (q (w 0x21041468075124a 0x2c49786130916 0x218411285b484f3 0x2104060827906fa) (w 0x70c00689190c62 0x16c49f8943009a 0x3042c385b48183 0x246449f884100b6)))) (q (q (q (w 0x18e415b405b801a 0xddc2c48dcf1c1e 0x4cc5b040c18712 0x18c433686810fc6) (w 0x3448c890b085e 0x3a0426e8d2e8387 0x161c3368e2b0182 0x1cf40e183770b12)) (q (w 0x246449b88f71216 0xb5a0e1c841001a 0x19146c0848d0062 0x24bc30885cb170a) (w 0x19b433c893700d6 0x1ea473f8589088e 0x24643f187e912fe 0x1ac4974225801a))) (q (q (w 0x19e4112806b989a 0x24fc026805b0386 0x1fd44b0806a844b 0x24640e1822520ca) (w 0x16c33c804d001a 0x1f0c039404d927e 0x3dc043405b8e06 0x367c01381551a9e)) (q (w 0x1e9c37586c90f86 0x126424a8c710f5a 0x1ae05d830703ae 0x14cc2988281154d) (w 0x40d4183806b0aaa 0x1ae0998a1b0b96 0x40b444c83bd01c5 0x1ce18381d712be))))))))) (q (q (q (q (q (q (q (q (w 0x2b6c3d18087196d 0x11d45fc86130b5e 0x1cc07f80f720da 0x41b4091407383ae) (w 0x1604731847512f2 0x21e21781d7020a 0x38e0eb837d12f5 0x16b46c0864707b1)) (q (w 0x1e5c0a88317062a 0x1d3c37587a70ede 0x2a9c3c5878312b2 0x172c2aa85330a62) (w 0x38e07181d71e7a 0x3dcc37586c9004d 0x197428385090f46 0x38c4c387810b52))) (q (q (w 0x1e2484240e383ae 0x1c5468e86bd0e72 0x7ec3f187251a46 0x19b418380ff01ee) (w 0x20c41e183c50b06 0x70e09989908247 0x258407b8d2301b9 0x1ccc4de82bb1432)) (q (w 0x38341df8d4b1932 0x19b41bf83070266 0x7ee18385f081bb 0x7944cf8f2302cd) (w 0x23740538993044b 0x2c3a13cc211009a 0x1b6a140c72512b6 0xa362a58a4f12c6)))) (q (q (q (w 0x38401282f50255 0x2cec4c5843881c3 0x19fc1ad815a8257 0x56e3f187250f2e) (w 0x2747928d3511f1 0x2760f2822504c2 0xfc41fa82f50381 0x169c01c87ba8383)) (q (w 0x8fc0df403989ca 0x4220dfc307085e 0x42613c82110016 0x6fc71583c302b5) (w 0x19b42c183071d66 0x6fe4f0876482b7 0x24dc11c87b90d71 0x264c005892f070e))) (q (q (w 0xdd446e8919013a 0x8440268df510c2 0x276084800d1286 0x79635c8ccd161d) (w 0x4a40af8b2f1f21 0x2c08b892f03ca 0x84446e804d03e2 0xe2413c838b10c2)) (q (w 0x276084809d06ee 0x4260e889c70349 0x7961df83070555 0x21842ba847711dd) (w 0x844005892f03ca 0x24dc47b893f0d5e 0x2741e6859d009a 0x3448c89430b06))))) (q (q (q (q (w 0x4043398e528017 0x1204652805309b6 0x7441be81a50212 0x4dc09a83bf0b06) (w 0x5d434e41e5a00e 0x13c33a897f0d7a 0x1d1410e821b01f2 0x12047cd85a3194a)) (q (w 0x7441be81a5212a 0x29da027c3bf060e 0xc1c1df800b06fe 0x160c04e804d028e) (w 0x12a2005c00d1232 0x2547da409d8216 0x3a742189066812b 0x2a1c0728ad482eb))) (q (q (w 0x2864620821915ca 0x327c3a2874712b6 0x59a0f8c37f060e 0x582108cd55013a) (w 0x7fc7928421013a 0x23744c9892507d2 0x13fa10dc00b009a 0x17241018401097e)) (q (w 0x7745c6421d8ace 0x7340bf881f141a 0x8744a1894f068e 0x79c49f8937040a) (w 0x2c49283bf10c2 0x125c678417f809a 0x17042698e930c92 0x161c2c487630f82)))) (q (q (q (w 0x8c43188f110af6 0x19e42b3806f0b9a 0x23dc485817f0d56 0xf3448c81e7127e) (w 0x2c492804d001a 0xed43f9417f877e 0x8760f382051f72 0xbb440f80b901ad)) (q (w 0x3cc04e8eab05b2 0x1aac2b385111cca 0x79c1be893f043a 0x249402683cd10c2) (w 0x1340bf80a70016 0x80c69040d78436 0x28a210ec2050b92 0x3a8c1fb82319e4a))) (q (q (w 0x874355806f1fc2 0x7cc10d83cd001a 0x249406b850b0ad2 0x86e485804d0016) (w 0x249402684ab0461 0x35c10d80a70016 0x1b7c7be40d7809a 0x8748008f291ce6)) (q (w 0x143c10dce29083e 0x7fc04e84851c52 0x35c7a3892f02f6 0x249449f81831286) (w 0x1fca04ec04d0016 0x57c0de8dfb0876 0x2a40078368837b 0x8142e381dd00aa)))))) (q (q (q (q (q (w 0x7fc0af81bd07be 0x145a007cd671e52 0x3c2428e290436 0x5ec7a3892f013a) (w 0x60c4a1804d03fe 0x24fc06b800b124a 0x3c5f38860801f 0x3e0058925009a)) (q (w 0x19443408cd91839 0x1f1c3f790150c9e 0x1b24532812b12b6 0xbac27487250e56) (w 0x2541c5881f1b86 0x3ae4079810b10c2 0x24dc47b822502c2 0x7fc06b800d1232))) (q (q (w 0x60c4a1866d009a 0x242c007800b124a 0x7cc455400f927e 0x3c46e824d02fe) (w 0x35c0058925009a 0x15621782b4801f 0x2a1c6e180f92029 0x1fbc3f1873b0d92)) (q (w 0x24bc4c4853f0d02 0x24dc47b838b1e8e 0x19b406b800d1232 0x2e8c1124095809a) (w 0x142c2cd8a55007a 0x3ca404a88610ad2 0x1340ff818f0236 0x2c49281831286)))) (q (q (q (w 0x3c49f804d1e4a 0x79c5cd8f24807b 0x35c01e824d001e 0x3e026800b124a) (w 0x3a3401ec2cd125d 0x2494026800f01ae 0x3d1c01e40958016 0x250c0c188dc807b)) (q (w 0x24fc1758094813b 0x3b1204ac0d7103e 0x38d4792826107be 0xf8c0d540a98226) (w 0x3e440b980a902ce 0x170c2e0811509de 0x2494007856903e6 0x802054c04d0016))) (q (q (w 0xb245988e351e4a 0x3c06b80a9049a 0x134005892503e6 0x13423b800e8153) (w 0x2c49280a91e52 0x42e0e6894e8153 0x13ec2b38c1b053d 0x2c4928095001e)) (q (w 0x25401e8942812b 0x2c49280d710c2 0x2a449f800f009a 0xe2c2a58a848017) (w 0x1f42748d7c801f 0x406418f403d8266 0x409c429404d8636 0xf4480409590be))))) (q (q (q (q (w 0x20fa01ec4231246 0x4cc41940a99b3a 0x2a406bd027021e 0x16b43d187970dd6) (w 0x409c40840a98b06 0x44e409881d102a 0x245c42a828d11fd 0x20ec0f28832822b)) (q (w 0x2540b4909301aa 0x24040c288d281ab 0x7c06a84231246 0x25206ac00b001a) (w 0x45600681150d3e 0x215447f84e5001d 0x9a2007c66d122e 0x2540e280a903d2))) (q (q (w 0x354005800d003e 0xf408940a9838a 0x2a406a801f03d2 0xf60e2800b001a) (w 0xb12007c00f1235 0x340078583022a 0x3f41c58d728153 0x108c487885712ca)) (q (w 0x2c006803d0152 0xd2c089403d838a 0x424c1be858303c6 0xdc0208095002e) (w 0x356005803d001a 0x35408ac93303c9 0x25400b909302d2 0x3401e80370082)))) (q (q (q (w 0x3c6408940d58016 0x354484863103c6 0x10400b85832126 0x3401e80370016) (w 0x34813801e807b 0x3f40cb40d58016 0x160c06a883f1756 0x356005800d003e)) (q (w 0x25406a81cb163d 0x356005800d003e 0x72c06b86e11b39 0x25406a89091066) (w 0x356005800d003e 0x35e6ce813316d9 0x108c491842f0c62 0x2c006801f1202))) (q (q (w 0x4f41d380468227 0x40dc08dc34d0382 0x71c4698995102a 0x240442b81130392) (w 0x3400f80d50846 0x3a06ac03d0016 0x3e42a88350396 0x20ca054c0d50151)) (q (w 0x72c41f8113a04e 0x3400780950152 0x8ec058400f81aa 0x2a6336838b01fa) (w 0x247c487885712ca 0x108c491890111d2 0x2c00680d5001e 0x160c2728108801f))))))) (q (q (q (q (q (q (w 0x424c08a800d006e 0xdc0b4800b002e 0x3401b8095001a 0xf541a8905e81ab) (w 0x12041df82a101e6 0x160c0e8837d0016 0x354484800d006e 0xdc04a80172126)) (q (w 0xdc020800b001a 0x3e006803d001e 0xf605083510421 0xc82050cf0302c9) (w 0xc18580ab0536 0x2fe437886d102da 0x72c104806320a2 0xd8429a854b0716))) (q (q (w 0x29040c58e7f1cea 0x1b2437c897f0f3e 0x293c3f787e30fda 0x72c48988e5122e) (w 0x152c1c58037106a 0x2c006801f1236 0xe0068037095a 0x25fc3d18c7701d5)) (q (w 0x257c37086eb057a 0x36741ba838713fa 0x5a407e902f0266 0x19641998d5880c7) (w 0x192055c97f021e 0x144423680f31ede 0x16a42d6853f09a6 0x29c05587250f2e)))) (q (q (q (w 0x273433586a3105a 0x196005837b060e 0x18c41df8bbd0349 0x5c46b406580ca) (w 0x17a407540d59076 0x1c943cb83c50786 0x4182075c92b1f4a 0x1e5c19c810107fa)) (q (w 0x24ac4238f1f01d6 0x8fc183816901aa 0x91472440eb8542 0x16a461082831c1e) (w 0xc4405587971c5e 0x19ac351882d06b2 0xdd41c389cd01aa 0x3ac1bd806506fa))) (q (q (w 0x196223800b02d2 0x2ae1a8837b08c1 0x19442180eb002e 0x160c031800b0b06) (w 0x24b2031c00f0006 0x120402780f31b8e 0x160c03189330bbe 0xc0b4800f088e)) (q (w 0x20b401e880a809f 0x237a031c1c50d46 0x19aa032c843002e 0x18e1bd89cd00c6) (w 0x310461c80050099 0x211c39283c50786 0xc1c11f892b1f4a 0x160c0328063000b))))) (q (q (q (q (w 0x7440e785df01aa 0x3c223804f0396 0x136005800302d2 0x13e41c801711a9) (w 0x31bc83285cf16d1 0x28bc4bf87ab0c66 0x18e2e587250e56 0x3ae2ef85830231)) (q (w 0xe2c58d4109888e 0x13400781090a96 0x74407541098006 0xc00784470212) (w 0xdec0dd4003809a 0x218c0918176809b 0x4cc461804d0d46 0x20bc426885b109e))) (q (q (w 0x4a405040eb90be 0x160c31890071e32 0x5c42680a706a2 0x2c411800d10aa) (w 0x208c00b884d0542 0xf1c42640a18016 0x2c07580a08213 0x217c0068855001e)) (q (w 0x29e473f40eb8006 0x160c4318339022b 0x19ac13a86a3046e 0xdec1a680a50602) (w 0x208c18381331186 0x208c0ea8801002e 0x2bec0504119802e 0x215442f80eb0232)))) (q (q (q (w 0x3c005800d0006 0x2c3c4cb804c8007 0x1b8450c895b131e 0x4cc18388d30dc6) (w 0x24742fb89c08143 0x46c81480bb084e 0x4cc4698965132e 0xd34180845e8177)) (q (w 0x256c587833906f6 0x205405d898f0e4a 0x54c0e281c700d2 0xc1c09980a11b3a) (w 0x35ca050c8d301fa 0x3f4050837d041a 0x1074211890f10ae 0x2c006800f0006))) (q (q (w 0xdc412189108007 0x3400f891b0cd6 0x3407483070016 0xfd2007c00b0d4e) (w 0x96c1db82d903da 0x3c040823f1ce2 0x1c94395895b0d66 0x246c1c580fd1b86)) (q (w 0x1a9c00680e9003e 0x245c47f88d10016 0x214406b400f801a 0x1cf431883670af6) (w 0x89c0fb82ad073e 0x10bc73c8371050e 0x51c1a688cf00de 0x21c42b3800d132e)))))) (q (q (q (q (q (w 0xc2ce8965001e 0x21c40a381890016 0x2c001859d12ca 0x2840c188da8143) (w 0xc2ce800b12ca 0xc1c12189028143 0xc0440c80a88177 0x1d0c81681c507ea)) (q (w 0xd3433583710176 0xedc09983070d4e 0x370c39686e9137a 0x2a205dc38b01fa) (w 0x5a405d88cf11ae 0x4cc1408dc28153 0x17242b2826e8177 0x35e10281dd0b8e))) (q (q (w 0x3c05dc0fd0175 0xc0440e40eb8716 0xedc0e281c707ea 0x26f4353834d1ae6) (w 0xe2c07580a911b6 0x3c07e800b0142 0x5c0c6400f8006 0x236a050c59d12ca)) (q (w 0x5742e1857b000a 0x2f5c4e680a1105a 0x265c00f856710e2 0x5a42ce800d12ca) (w 0x20d2054c00b01aa 0xb0470740eb806e 0xbf414285870a9a 0x13c0d481410b96)))) (q (q (q (w 0x273433583710cda 0x10bc1c580d502d2 0x466005800d01d6 0x15ec5e582050261) (w 0x16740028b791dc2 0x1a9c06a811902d2 0x3ac00b8833085e 0x3c054800b001a)) (q (w 0x422c73a40058006 0x3a0208cc63112fe 0x4194841867f0b12 0x1b244bf87ef1cfe) (w 0xc1c715831d0e4a 0x5a408dc66d0c62 0x3e02098c00d01d6 0x79c0b381610136))) (q (q (w 0xe2c4e6813101e6 0xf0c6c9409b905a 0x38ac3dc80f90202 0x19b47e4811b08ba) (w 0x26c11f842f0716 0x3ac46780d502d2 0xc005800f001a 0xc00780a9000a)) (q (w 0x26e00b883e800b 0x3c00280a991b6 0xf1c4b240058016 0x1674005800d003e) (w 0x1724200826e801f 0xefc2d140f98b86 0x1400781c90266 0x70c484400f8006))))) (q (q (q (q (w 0x14006800f122e 0xf4c5ca8648801f 0xefc22787450f82 0x159c344860f0c62) (w 0x13fa080c42f0d42 0x1724101840103ba 0x21c45eb815d1fa2 0x57407c41318ace)) (q (w 0x159c4388bd706a6 0x259207cc6a1079a 0xdf42ce800b0202 0x68a080c00d01d6) (w 0x185c517897f1b9e 0x301c55987450c32 0xf041dd866d05d2 0x79c06b413da132))) (q (q (w 0xc1e3810081af 0xd42080c00f000a 0x16744b2887101f2 0x40441983c70016) (w 0x3e600780050006 0x16744b286a10261 0x42c4f541018016 0x329c67041319266)) (q (w 0x35c40e8a0100fe 0x4c41a8823f079a 0x2c48481310cca 0x3c07c883f0202) (w 0x2592002c003000a 0xc005859d1802 0x1a9c026400f800a 0xe2c07e811a80ff)))) (q (q (q (w 0xd41ac40d782d2 0x23441c580d7105a 0x177c005800d00fe 0x28c433340d7888e) (w 0x3446880e90d4e 0xe2c05d40f98016 0x28c437e804e8177 0x35c07c80bb0cf2)) (q (w 0x1422385df0016 0x3a05dc00f0006 0x20fa06bc0bb078e 0x20740e281c9007a) (w 0x35c499810b129e 0xf600580bb001e 0x187473887b903f9 0x8fc776844b1666))) (q (q (w 0xf1c4998917125a 0xc005800d0dfa 0x3c1c58679000a 0x2eda002c03d0176) (w 0x19ac1b888591dd6 0x3e353859d069a 0x28c442986fd10b1 0x5c411800f206e)) (q (w 0x215400b818d10c6 0x2152007c00b001a 0x2dcc429403d830a 0x217c4f28823007a) (w 0x25942b388710d42 0x2c006827d0b3a 0xc42f800f109a 0x3c084403d800a)))))))) (q (q (q (q (q (w 0x1442f8003007a 0x1600f891a8007 0x409c4b289971741 0x376c486400f800a) (w 0x424c469400f801e 0xc002800f003f 0x2dca007c00d0016 0x8d201ec5750d46)) (q (w 0x143c1258419015e 0xc047bc8a6d0fae 0x2c0c41080a504ae 0x4cc0a6879703be) (w 0x194318858301a2 0x1341a689970d46 0x130c009404d86f6 0x14b410340afa046))) (q (q (w 0x134c27889210026 0xb746b8842708da 0x2bc20c88d50b96 0x1e5c581880b052e) (w 0x235c0bd8133021e 0x160c31888df1fc2 0x3466fa882c8177 0x15d43eb80930176)) (q (w 0x5a402688d311be 0x14001800f06f6 0xa026c00d0016 0x259205dc00b1bb6) (w 0x1402680bb1186 0x19205dc00d0016 0x3c00180bb007a 0xa54057403d8016)))) (q (q (q (w 0x1f0444581b9080e 0x1d402b40658f4a 0x41945b482cf0cae 0x194517897f187a) (w 0x160c18880630806 0x237c46b88cb0c62 0x234c00282170b96 0x357446a87d7001a)) (q (w 0x15d4026800f0016 0x34401e800311be 0x3e001803d11be 0x3c46d8ddb1281) (w 0x332007c00b0006 0x614480403d87ee 0xbdc00a404d905e 0x3a02bc37105aa))) (q (q (w 0x340058005009a 0x15f423980e2809b 0x196035807300c7 0x285c035c4f10025) (w 0x23ec213881508da 0x158c3c487451b1a 0x15ec5c8873912b6 0x18c42da81331c1a)) (q (w 0x15d43eb8093105e 0x2c1bd800d000a 0x3574032893080eb 0x5a422387d7008a) (w 0x75c0998f3d1276 0x40d4039406592ca 0x1ce0eb81331e7a 0x68444c84d32101))))) (q (q (q (q (w 0x2ee20c8dc701e6 0x2ec498806300e5 0x75c09980650a7e 0x5a403a893b12ca) (w 0x3c026844706f6 0x2c001800d000a 0xd4408b803c809b 0x2c00188331fc2)) (q (w 0x29e4727403d809a 0x18c418383bf1bba 0x109c61e883880c7 0xa540578ed30832) (w 0x3ddc52e87ff046e 0x1fdc3a7873b0f66 0x18c72781290ffa 0xc1c6fa8631077e))) (q (q (w 0x409c01e87d70126 0x2c00180050aea 0x3c006804d0846 0x76c09c8106807b) (w 0x210c711811700c7 0x2c001804d007a 0x25a01ec00f0542 0x18d408186bd1d9e)) (q (w 0x4d419a8d6b00f2 0xba411f813700aa 0x7ec272842f02d2 0x22f42d4404d82f6) (w 0x248c417800e80ab 0x340058005007a 0x45c1a88062801f 0x3c6fa883e80cb)))) (q (q (w 0x3e001803d1282 0xf65d2819d1fb1 0x13fc2f0808b00ad 0x80c2e48fa110e6) (w 0xb440ce82490d12 0x15bc5b9803d1cf2 0x2f5c0d08fe10d42 0x28408b8352807b)) (q (w 0x114c4388bd7007a 0x3e001800b001e 0x6cc048802d0161 0x66c318857f0b0a) (w 0xb63368e2b09ca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1031430429889372212),(1,1278005),(2,136903559970902),(3,4612122915424361062417),(4,1135044010664599604),(5,2031669),(6,1761333),(7,1015861),(8,574460400068223070638363279400),(9,14631420108),(10,8560081975006121230376),(11,16711688345),(12,15101255881),(13,1121519462786007127),(14,20771439044077621903010668894841487389),(15,1008916280579383360),(16,7564011834922329342097),(17,16980295766),(18,9445602263833815261224),(19,93097618525725993520513029),(21,1441205211435073565),(22,20771479608897131437716337457430208532),(25,136354811420724),(26,5050877102110045638707539054338072),(27,14362550358),(28,309519165554840921246966292540),(29,56825601668094157741260933),(31,14906689647095226679340),(32,123155570753623),(33,1153058407227531316),(35,12953575596),(36,15385255662543895494709),(37,1860034479557951510),(38,26088391592036794634183659969443078168),(39,1121521658252230680),(40,170159960956085299226614961939580748898329),(41,1445708812538994720),(42,58488547095799759462919605856837566492),(44,4169401049957609578504),(45,125732897434902148344569897),(47,15369576601),(49,828748653367820328),(50,136899735003176),(51,1026907036435193956),(53,981899631423725713),(54,1012719580152844824450391343129),(55,1139536065151549513),(56,58337459945912690623447080),(59,1026941675346919621),(63,1121520015763841064),(66,508960089106096145),(67,11419163613188545884024683317442667479610828144646),(69,80274080735272),(71,1878069772278005813),(73,110510113611816),(74,900805693891338268),(76,26295907648714439252934664),(77,136902150586392),(78,136354542354496),(79,110510113595432),(82,110510650499112),(83,110511187370024),(84,136896714375192),(85,76171514123187175698931752),(86,999917328266313860),(89,136902150586440),(90,74957459536704070734037024),(91,138548733771828),(94,539804727765020336780639010951),(95,983009018693486852242998968324),(96,170159960956080347466974374289091586334745),(97,1031445271484186758),(98,508950741512429576),(99,11419241678046739857707219073609001408780755599380),(100,16913195132),(101,14094924923711571435528),(103,18112881625602677411431079099828224049),(105,279803768724151304958333386777),(106,136896378830872),(108,1589839395522650204),(109,9445746381770670186536),(110,170159794802568494044591282463157663244304),(111,61147023387110355373454437032139374636),(112,1153027619828244520),(114,1365185175439756402694),(115,4612194978516762591264),(116,1121513967912951894),(117,14362001432),(118,563012082606833726),(119,58337681405931762861875240),(120,1860047125552488470),(124,557133770813051731289211052073),(130,4612122917624860950560),(134,118208037281844),(135,1860048775021256726),(136,10000425012),(137,7379382238756098203672),(138,170982447652958),(140,1860055373164765254),(141,37783101218967275560149012),(142,10268876852),(143,118211392716932),(144,106115557081140),(145,309517049934625056152585707541),(146,10000310324),(147,169337474686996),(149,37783433377461888755277865),(150,4612122919274396745760),(156,6789122479188268449832),(157,1117010915356762244),(158,170159960956060534380941897337556552720416),(160,563012082607030345),(161,122060220711059),(164,6003840850637946191236890502553621),(172,689133765310586932),(173,309518863323354481945108455465),(180,67),(181,13577312605487772475409),(183,68915855830770249428967488),(186,846779399838023303757710950421),(188,309519165886913842518969303093),(190,762646327728140965562313678873),(192,107603732989098573951705156),(193,16980385985),(194,508954591548153881),(195,2535581006945266048428531004022804),(200,33247858386365456320765974),(201,19647332181191590783664148),(202,64985297336450927187853344),(203,3468379737510031597588),(204,986391683225854100),(205,563012082338496589),(207,1139534415145738326),(211,14020088508101261893661),(212,549501283724935238),(214,9150485842613657673753),(215,8117414157133615865989),(216,9445746381770670342316),(217,20771479608897131437806413299140960281),(218,12953264180),(219,10268893316),(220,911181902666552644992034668585),(223,12138520601035868119076),(236,106115355779217),(238,123709689569425),(248,67128549350808292903837929318360776728),(250,1116972981668618280),(260,12987070831176628543513),(261,11806425149670160539665),(262,1008892088639037473),(265,12986944728737727979552),(268,1387177408263987241),(271,10773132750418941878276),(272,10773348923201055662084),(273,707149264204210309),(276,90718635196456),(277,125905154768936),(278,76473007492139706985095220),(279,8560320688878599569460),(281,1026915284114505769),(286,3468379744108309454855),(288,9335169504515271155799),(291,2693409302139673714708),(292,96218475716648),(295,563012082607046697),(296,1116978479695929377),(297,8412152194057900466201),(298,86321931657268),(300,4169401053807980822560),(302,8701416192574039760036338036056084),(303,262472305979671135590703185948),(305,981902929958609095),(306,128104984256552),(307,869295894159401012),(309,14020088499305101885472),(310,6789194543930004275240),(311,1153045214631919776),(312,1116998273120534569),(313,14430101639),(314,8560118009300832550952),(315,84121834545192),(317,59485244996039046744155911038689558572),(319,70125999554378543873982599),(321,2150175606465101724096830399414301),(322,563012082606784572),(324,1711473419906539573),(325,562985691106246678),(327,170159960956085300436278682842905453076505),(330,923348435066822791),(332,9187491968584946090036),(334,4169459612149284053069),(337,4169459615995359789088),(338,34155733401262083516080148),(340,136904230830166),(343,549501284194582590),(344,8188108847),(345,123708884222109),(348,563012082137088041),(351,109411407282228),(353,1711436585126035507),(355,1031448024693047511),(356,905324690909896839),(357,563009333357953084),(361,15237560097920202039335),(365,1441187618040913952),(366,508962289740341327),(375,2150158270166432550492467376627733),(376,6789194527429007564837),(378,106114751782952),(380,508962289539014726),(381,34156213174253781957451853),(382,563012082606989391),(383,1135044010664599709),(384,106114751537192),(385,32039854985043498058162197),(386,2535581006945598197925843233734722),(391,4612122918173140287517),(396,1153027619828146228),(402,103916265185332),(403,103366442385460),(404,103366442254388),(405,101166076821556),(406,103365100077108),(407,846777896022474804),(410,93393689006820155724308521),(414,29319661174411294348271641),(415,106115287646248),(416,136901614051380),(417,4612194978517903704144),(420,106115557187636),(421,4169401061503622676497),(422,136902151184424),(424,136901614051368),(426,8052730660229118212312928069328921),(429,114860939934234693262360653),(431,1182062011631151234645120477179426128735338500),(434,15385147569556372758569),(440,136904835899432),(445,136904835670056),(455,3910993503941543952412),(456,128108474212392),(457,136901613223976),(459,37782510878124768871424032),(460,842263300809064500),(464,106115556941876),(465,1153045214564786336),(469,37783433377471237355864141),(470,139100905775156),(472,14765203508),(474,1153045213423935648),(476,122609976590540),(483,68727060570165),(484,3579082729298287919126),(485,8191219155523746316430),(487,1616860993286873153),(493,99141067694259250158682137),(496,2535581007851997329148947311476765),(507,84122438541352),(509,1860104853671256126),(513,1387137824704372755),(514,34154847921516099171254297),(516,202323562160225),(517,1026902635367858200),(518,34712057837009096456689305059443140879224660131844),(519,1459208065542299657),(522,14020354239722945462324),(523,125907839983764),(526,123159664861280),(529,123159664394264),(530,1026932878649892996),(544,16711024726),(545,3568500366793346710363913094988348832337829894),(546,8191322752610840346774),(550,125904350126132),(552,8560118003801260433448),(553,138555177050236),(555,103366441467941),(556,15100780596),(558,563012080526409766),(561,309518561534684497447146176541),(567,1121522214787137617),(568,77380587629359778128920628),(570,15053020595190753755202),(572,1612350795582988361),(573,2292174755704676234238833057022001),(574,563001636306796566),(577,567611759503734255397161606097245829398557),(579,14056927951404959309865),(582,4612235513113841639501),(585,13154590772),(589,1026935627428962436),(590,125907571548307),(591,58337681387902520139423784),(592,1026875694917255192),(593,1711436584052023349),(597,123708548292741),(604,2251609936497299083896645445173292),(611,14429692051),(612,328790262736429063),(618,2150175600420029899663414239895572),(631,123709689569481),(659,4612172442924828983328),(669,127558717841460),(686,125909182669001),(693,16979828788),(725,34155733495824480477560849),(732,812186593374793230411010482246),(750,9445872501801958703156),(751,7516782656),(762,563012082606710829),(767,7382507558),(771,59152937974807478921969944492704645156),(773,279803768724151286813908172808),(778,111234309995293603084910637),(785,9187491980684071280797),(790,41376562282337582873147072985474342937),(802,1603350194404761668),(815,69952773394358380187920401386791182358),(837,15089999660526313381934),(843,210014908981327),(857,3481897),(858,1769950938648330244),(859,1787965337157812228),(861,1751958533056086060),(862,1823994134176776196),(866,436896997510225961),(868,3547445),(869,209464347377686),(871,3350793),(873,139101375537204),(875,136902151184436),(878,4516380041046413477258176878303836370794545184),(882,3449113),(884,3514649),(885,3547417),(890,495449291163705369),(891,13489971252),(901,3547433),(902,123708817088660),(903,262472305979671133941301526556),(904,1783483730447679532),(906,1819512527466643500),(907,1842030525603495980),(909,14942340130748496445506),(913,123615026459538941398024208),(925,3547447),(926,62128715915337),(935,3547457),(936,3252549),(940,37783101304554912215531573),(948,3481929),(949,279807697917532495987616301081),(952,1896082519909613618),(953,14610298737421724516418),(954,1333088032106160135),(962,3449175),(968,4058720595963329880089),(975,3514721),(976,9798992004),(979,3416421),(981,3481957),(985,3449191),(990,995399429886844960),(995,3481969),(1001,563003285574262809),(1003,990902429477290097),(1005,15385575404921151725609),(1011,68916188137897948341239860),(1016,62129185497129),(1026,4612194980714644938793),(1031,138554371571901),(1045,139101174472756),(1047,53332152950809),(1048,563003285574238233),(1054,227061969952881),(1061,1711436586065436741),(1078,77379665039929768600305680),(1079,9298280535364602503364),(1080,139104932864184),(1081,15101100189),(1085,4612235510912603635741),(1087,77378632022261638986366992),(1089,9445602261629959307280),(1090,138546787024920),(1094,14942159953224739758086),(1096,140754468184116),(1098,117653516066857),(1102,15369142405),(1103,14765236276),(1114,140752589529248),(1115,563012082606850113),(1116,77378373754327766762922036),(1121,508960090045620249),(1123,309514329740872973494287368224),(1132,4612194965321817595929),(1136,59543766075636484630397008),(1137,8276163990502839726534314276036674),(1141,139103321661492),(1144,4501500985682296021017),(1148,136349240836228),(1149,1441214007527809041),(1162,13134644792563807461417),(1180,197369719693334),(1186,12987016787981905371153),(1189,2892057),(1192,34156213174253781957345348),(1194,28412966809682178847457288),(1196,3383639),(1197,3383607),(1198,2287567419519688425480),(1200,3416445),(1202,138555176222816),(1203,37783433354953239218593817),(1204,37783433323428041827393568),(1206,210014909112382),(1207,4058720597062372016160),(1210,279808000149081970839575068694),(1211,563001636306821145),(1212,14647043593583743614985),(1214,170428463489046),(1215,3383679),(1218,1121486477437599796),(1219,29319919527919614054105110),(1221,3121521),(1227,1157562001754161216),(1228,828750302903738504),(1232,10920981420936486133777),(1234,1139547609687924788),(1235,136350247157824),(1236,15385147562956551528489),(1238,139100570230836),(1241,4501501003276764282912),(1242,4501514514075646296096),(1243,101715093651496),(1245,4612235510914549817373),(1249,210014909087809),(1250,29319919527907518755242016),(1253,17614238568164833406926900441416704025),(1256,1153058409375014964),(1257,15101173961),(1258,11806353092076122742801),(1263,563012082606768166),(1267,3468379716619109343251),(1270,122060220457095),(1271,67077591801897),(1272,139102986403949),(1275,14765154356),(1276,136349710721076),(1277,67077793128489),(1280,105562780344361),(1282,84122639663156),(1283,262470492037476332793191841836),(1285,103366442246196),(1297,62128715735081),(1303,3383655),(1304,563012082606710825),(1305,210013231210558),(1309,563012082606784560),(1310,14765236377),(1316,828746454008995892),(1321,309519165702432890982991708228),(1325,1540284404713701401),(1327,1855518784765788192),(1328,292766964483670048),(1329,11364239310426204446770),(1332,2629929),(1333,128108407095337),(1334,14832746653),(1335,127558718398628),(1336,14508622639543973983731729),(1338,3449161),(1343,1135034664815788228),(1344,1337631219118637104),(1345,115461603265161823108702321),(1347,169328817643556),(1348,11990861078954968186946),(1349,67077591777318),(1351,175926222913568),(1354,4501442454832206561312),(1361,11363433067675876794373),(1363,1540284404982276118),(1364,1121502421094473780),(1366,12987016787981905764384),(1368,37783433354935644885319712),(1370,3468379744108309430294),(1372,12987070831176427577376),(1378,12987016787982039916561),(1380,238048428572710),(1382,99136086609449551411879961),(1383,29319845686892426971840520),(1384,12101573072442572193860),(1387,563012083076808752),(1390,34155733486834876428845064),(1391,14899962013),(1392,10330568530181004402708),(1393,279807395833728110513388732462),(1394,1387177409069359124),(1396,24181209932196912868540424),(1399,227055459901462),(1401,562985691508899862),(1404,29319845686869884097691656),(1405,864776896871931929),(1406,37783101322569310993514564),(1407,12987070831177568067609),(1408,47833453740057),(1409,12987016787982039588881),(1411,19647332181193240051105812),(1415,170427859410966),(1421,563000535318757408),(1425,1072075721021279122924192833544),(1426,1396163716797767705),(1428,29319919505397767626555414),(1431,86321730322579),(1436,14020088513050473963612),(1449,11806479192864883712025),(1458,16980385988),(1460,210014909112414),(1463,1540282755445891091),(1468,309519165886850777280309231657),(1469,563012082606669862),(1472,4169459615997775708196),(1474,563012082607030352),(1477,3579060206902842753046),(1493,117661166862407),(1495,34155881083317008778731552),(1499,77378373727299019824046181),(1504,196819964174374),(1508,6789090951241090170896),(1511,67077793103910),(1514,15100780691),(1515,16980385940),(1519,67077793103913),(1523,15100780697),(1524,2535581007852476998544656895041580),(1529,1787965337627713540),(1531,196820165500969),(1533,208924121587772),(1535,10330361346456203501573),(1537,1711436585461653564),(1541,7896071240446439505981),(1542,139102919516317),(1545,9445602263833278414911),(1546,20771337604794015790745954374455230493),(1547,4612122919274463871008),(1548,20771337599837721755952508793843449885),(1549,16980222153),(1550,170430141284371),(1551,170428463259667),(1552,1585320401255530525),(1554,88514981232656),(1566,196820165500998),(1567,10537312308),(1568,1396163716596441095),(1574,1711436585461653596),(1577,136353871487108),(1579,732948758531360015135107252228),(1580,3579078225696647258134),(1583,68725986828317),(1589,13209454079376720781344),(1593,8032705744873831707113114852130845),(1594,168797668150216573936684183442075429158916),(1598,16980353230),(1599,14020088513049668231213),(1600,1950127362490720288),(1602,1333105624627839001),(1611,210015110283329),(1614,1044945627757215825),(1618,4501428928088392564768),(1620,19647332181198188725927944),(1621,14765236371),(1622,36875705778900111823470621),(1625,77379554359465328021217381),(1628,9298059801252393132119),(1629,24181209923189713613799432),(1633,125357748551812),(1634,122060220211335),(1639,197366498344998),(1640,14942340134597927993410),(1641,14610298741271156064322),(1642,51681207738406),(1646,101165338599536),(1647,12987070831177568362525),(1649,8032705744873831626048321559461917),(1654,8560226109435851899015),(1656,61147003104704680988997221355635703874),(1660,14698127508),(1663,436896996973215769),(1666,4612194960923569815584),(1667,549501284194582575),(1673,1067478469435760772),(1677,170427657928711),(1678,51509734935509093607023667548965191684),(1684,905324690909896837),(1687,563012083076792400),(1690,828750302635278483),(1700,563012082607046716),(1707,1612350795582922825),(1708,210014304976958),(1710,15369732297),(1713,309514329740872988338164072470),(1720,4058725100662469214230),(1721,3210003713942310035476),(1722,549501284194697296),(1723,1802309),(1728,195720318328868),(1732,8052809885368284702762095335383058),(1736,4612194980714980483113),(1738,1802373),(1756,106397573627091220791820296),(1762,887310291930628229),(1763,15369576596),(1765,1013431975909367965),(1769,16980385925),(1770,210014103412795),(1774,170428664791062),(1776,180758893067846718323998040081),(1783,6087934511562433011760),(1784,1711436585126060123),(1786,16979828889),(1787,10330505459994743455761),(1790,11806208975238779346969),(1792,1013430876330598560),(1793,508966138299318320),(1794,51509734935511209227198982651962769412),(1796,1585320401457225760),(1799,32039854985043497655459884),(1813,8187715631),(1826,1720443784515035223),(1835,20771337592410081520240228793716146205),(1840,13577312605488510918735),(1849,123709756670112),(1850,210015110438974),(1852,139104932864188),(1855,210015110439006),(1856,309519165997544756919495245870),(1865,1477228511902638148),(1871,1013431975908999325),(1873,125908846616709),(1876,1860038328989589566),(1879,196820836663334),(1904,106113677393944),(1909,106113677393948),(1919,195719848296484),(1921,88520953921552),(1932,4169459609949992132625),(1942,8191219157173013758094),(1952,196820165476399),(1959,122113314206249757129834525),(1961,981896882443313287),(1965,8560253131035562279046),(1966,1612350795784314953),(1969,195724143591525),(1977,32039855025575894636969988),(1980,7637857366808617689224),(1997,423374103127572512),(2020,1612350794844676137),(2031,1585320400987488288),(2035,279803768797938268057018507284),(2038,8191286718314249896081),(2040,13577312605488510771273),(2056,7674566190327542120583),(2065,16980336836),(2067,62128917241929),(2068,47833453764633),(2074,5838675975),(2075,47833655091225),(2089,12986944719391476154397),(2091,10330613578271906013204),(2095,6789122479188066500624),(2097,1010191112170163810792387452994),(2098,210014304952407),(2101,99143871148963304418385990),(2102,15089733919008555704326),(2104,1612349146114220115),(2106,13134568224772870938629),(2108,1010196854899879905402200621122),(2110,2150098845719558013830939430526982),(2115,435607954930828453739312696836582212288518),(2121,900825485100638272),(2124,4612194960923569913897),(2126,11806208974137992618001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693760 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb41a18541018d 0x19b471584e50336 0x16e41bb81be805b 0x1d4430c8e810442) (w 0x334c1778d2f0dfe 0x15fc2c281b319a2 0x38ac272819b02f2 0x115201ec0ff0cda)) (q (w 0x15040a58a7505de 0x39fc1a189b50fee 0x19b40cd802d007a 0x3c48988e509ca) (w 0x2542016c00d11fe 0xc142e586110b3e 0x239420384191222 0xf631884471226))) (q (q (w 0x15cc1828a7f1221 0x239433c850f0a7e 0xf43ac40579226 0xdec02b84191222) (w 0x243c489802d088e 0x2c0078003001a 0x9c5538f72805b 0x2dbc183813314b6)) (q (w 0x1e7c1ad80278b06 0x1bac36489610f0a 0x1ff43fa87f70ff6 0x160c8138e45120a) (w 0x2a22039c6310cda 0x3a4c32485b91096 0x161c21786310cda 0x1d8c3f1873d0b12)))) (q (q (q (w 0x1c3c34040758f82 0x1f8c03a84dd0182 0x161c217866d0232 0x240403cc73d0b12) (w 0x5ec03988e9123e 0x1ce007802d0006 0x24618080a51ef1 0x20645fd834d093d)) (q (w 0x25f401383b70512 0xd6c58186790266 0x1b244b087850f3e 0x1fdc3fd873b0dd6) (w 0x160c72287fd0fea 0x2bf2013c6310cda 0x101c20c891d0b96 0x2e14437891c812f))) (q (q (w 0x25c287853f0ae6 0x11b204bc6310cf2 0x143c04984131ea6 0x346a050c37b0fae) (w 0x46c047906d0e66 0xc1c33680c108ea 0x23e2c485870266 0x23c27180911029)) (q (w 0x15ec56f80a114da 0x5ec775891f02d2 0x298a047c09709a6 0x1d64078891d0e4a) (w 0x234c1838133011e 0xdec3188027123e 0x3c0018073088e 0x1e82013c02d0016))))) (q (q (q (q (w 0x29b2016c09f0126 0x35742358f5b087a 0xdec20c849d005a 0x23e1e3800e80e7) (w 0x262c2044027804e 0x41b483140918512 0x65c2648b8b1652 0x41404bc3070266)) (q (w 0x160c484893311e6 0x3bc3648126813f 0x48c52d83b70f16 0x27c0ea881d1062) (w 0x24cc47988db069a 0x21c1cb8710813f 0x2bcc07f80f70d6e 0x4cc6b984c9067a))) (q (q (w 0x27c0eb837f060e 0x24cc001800f1756 0x242400689170016 0x75c082809711e6) (w 0xc5d58909013e 0x2c49988f3001e 0x9c491800d122e 0x111c41785de810f)) (q (w 0x9c48b8923010e 0x15041774027801a 0x2b346dc8157155a 0x1cb43b486e90f3e) (w 0x23fc0be80810e56 0x3400788e51226 0x29d456640878016 0x128c0c387e905de)))) (q (q (q (w 0x15fc2c28a0706ee 0x66c04080c50b42 0x25e272866d0256 0x21c04b828f0685) (w 0x139448988e5001e 0x9aa043c00d11fe 0xa940288b230fde 0x23441bf81d705d2)) (q (w 0x3c47f8081010e 0x146006891311ca 0x15e22385f700ad 0xddc3e1859f01bd) (w 0x20141b283050bea 0xc01e80571222 0x111c48988e5001e 0x15a01ec00d0016))) (q (q (w 0xf412789110832 0x2c006800f0006 0x2a8c35e403d80a2 0x1dd438a84030586) (w 0x1c0c02d86c90fd6 0x17d43d687ab06ee 0x85c48a880506ca 0x230c01e40518c22)) (q (w 0x40dc480403d804e 0x14417d870e80af 0xbfc48e85cb0c22 0x5ec31885870b12) (w 0x15c48f88e90cf2 0x93c17f891c80a3 0x243c02880570cf2 0x3c001800d007a)))))) (q (q (q (q (q (w 0x40a201ec0270016 0x14600689171756 0x15e0068583122d 0x16a46e380490f31) (w 0x11d2024cd5d0a7e 0x1e643d8806d18d6 0x231c2a389a90dc6 0x4b4024892d042e)) (q (w 0x177c1bf81d700ae 0x245c4918051088e 0x9c01e88f31266 0x20ca013c00f001a) (w 0x102c031403d80ca 0x108a024c17b1072 0x9c00680eb0b06 0x2a1c0ba831c80a3))) (q (q (w 0x1db43b186c912b2 0x5c4674057860e 0x18e813805b9066 0x1d6c01486cf0105) (w 0x114568906b08aa 0x20e475187a100ae 0xa665584e502f6 0x45c1a883f71791)) (q (w 0x32ac0bd834b0052 0x172c6bb8a528053 0x10bc29f85470052 0x18c01e837f0072) (w 0x3c07580030016 0x14400680270846 0x1241a888388053 0x3543ac804e8073)))) (q (q (q (w 0xa40398447004e 0x340058003001e 0x352401c403d80a2 0xf4028837f00e6) (w 0xc013800d0052 0x3aa014c00f0016 0x9c21180398226 0x5c849403d801a)) (q (w 0x9c21180eb007a 0x7c200bc00b001a 0xe201ec0e70e36 0x2440264039801a) (w 0x5c00780eb079a 0x9c00684230052 0x5a401e40498006 0x3104702403d86fe))) (q (q (w 0x168420687ef0e76 0x2b945438215007a 0xc1c11f83350432 0xdfc0b4817b0afa) (w 0x39455a403d85d2 0x137c1d5404d847a 0x13432a850706be 0x8645728a87042a)) (q (w 0xf4183823f066a 0x240c20b8013095e 0xdfc0b4817b0092 0x45c67c8d9105d2) (w 0x3ac1e680910072 0x342118017001e 0x5e0018029004e 0xae41a1842708dd))))) (q (q (q (q (w 0x28c40278d5d0a7e 0x3ac01480170b06 0x3c013800d0846 0x5e00783c70016) (w 0x2c0018065107d 0x56a014c027002e 0x3ac014890906fe 0x34211800f0152)) (q (w 0xa6013800b002e 0x7bc0af8129161d 0x1ccc4ea881d0146 0x24b405589a90e8e) (w 0xdfc08b802900be 0x5c054883f079a 0x2c00680270846 0x5e00786790006))) (q (q (w 0x9e46b8079119d 0x5ec006862311a2 0x15a4005859d001e 0xa60b48003002e) (w 0x234407486a701b5 0x2c00b8003001a 0x19aa01ec73d0073 0x1a9c1a6804986e2)) (q (w 0x5c01e88cf1206 0xf6014857b0016 0x1a9c2e4807710e5 0x9c026c56903f2) (w 0x3c0bd803d0b9a 0xc00b800b0b3a 0x132013c03902d2 0xe6353834d0092)))) (q (q (q (w 0xe40138be71059 0x23c0058003002e 0x23fc31688d0804f 0x5a4005800d1226) (w 0xf408a8b24807b 0x9c00780290af6 0x1f047f84029811e 0xb8c1e18e0f1d02)) (q (w 0x11742c38589145e 0xae47158fc916f2 0x10bc11f866d0c62 0xf1c02d80d502d2) (w 0x34013802901d6 0x21ca013c00b001e 0x78474f84d311c2 0x184431887590af6))) (q (q (w 0x111c46a88d70b96 0x34039807f011e 0x2c0018017004e 0x1ff45414029801e) (w 0x2c94518873b11aa 0xa46ae800f01f2 0xc00b8569004e 0x25fc832403d8016)) (q (w 0x149c3a284351d02 0xba40e9820b027a 0xdfc84c83bb0782 0x23403390108093) (w 0x784024881709f6 0x24446c888ed1252 0xa46ae803d1b22 0x9c3eb800f001a))))))) (q (q (q (q (q (q (w 0xa600180170ad2 0xf65f3807f1059 0xf46ae8a31009d 0x5c2b4800b001e) (w 0xf601480270006 0xd46ae8a3d1071 0x111c014803d06fe 0x15a4005800f004e)) (q (w 0xe2013c003002e 0x242446d80a9206e 0x161c0e980dc8053 0x5ec09989770516) (w 0xd65f3883f1266 0x9c00689170052 0x3c0058003002e 0x40dc5f3883e8017))) (q (q (w 0xc00b89090016 0x2e0068027122e 0xd622380350bbd 0x13ec14a8e730025) (w 0x427440e81e11c02 0x1e8422385df0ad2 0x20fa01ccbd50956 0x1f6c3a38039147a)) (q (w 0xdfc01a8d5d125a 0x245c00584470bbe 0x3400b8569004e 0x972001c00f0006) (w 0x2342005c1690396 0x246a006c91b033e 0x25e4639400f8046 0x3344109871a802f)))) (q (q (q (w 0x744011d0531842 0xd62cc8fec804f 0x9ba01cc4f700d5 0xee201ec3a3076a) (w 0x151c83c40498b32 0xf60f6803c809b 0x15a43868e010565 0x50c3d0404f83c2)) (q (w 0x106c131859904e6 0x1444289855f18fa 0x17ac4e140519836 0x664010801280af) (w 0x8604487a08027 0x47411589b70655 0xefc0ca40638006 0x21840e8893f05d2))) (q (q (w 0x24940da88dd1bea 0x113409d806311d6 0xc05b80030cc2 0x1b14511890880cb) (w 0xdc031805f0b06 0x19c5eb841c80cf 0x6a033c003023a 0x233c5eb80a9204e)) (q (w 0x19401b806711ba 0x4740da80b700be 0x179a00dc003028e 0xc11584190722) (w 0x19e09483fa80cb 0xc347850d0659 0x1b6001856a80d7 0x30c00981450069))))) (q (q (q (q (w 0xc2ba8c3f021a 0x1e841398c7c80e7 0x1de0018111024a 0x1e600d86611081) (w 0x1a32041c661127d 0x21e001832d00ee 0x3ec2a4812f18e9 0xdb426a80d30322)) (q (w 0x18c405a857f010e 0xefc0eb8259126e 0xc448886109ca 0x226092889c810f) (w 0x5a411586af010d 0x1e404188dd0b3a 0x194330890b0192 0xcfc19340658006))) (q (q (w 0x8ac06480651056 0xb6415140658006 0x8ac30785db002a 0x19c3a240158006) (w 0x1ac1b683d30322 0x7241df8631002a 0x33144f6893f11ba 0x44447c82c710c2)) (q (w 0x159c22c8b650306 0x1944928bd71ba6 0x32411580790cc2 0xc19440158006) (w 0x3cc22b824680cb 0x19e00181d700ca 0x13540158a690291 0x26b4430806706da)))) (q (q (q (w 0x8fc1df827112ba 0x23dc49b801b0b9a 0x1e446e81d70102 0x54019890b0192) (w 0xefc202402b8006 0x249422c8251127e 0xcc48588dd0056 0xc03c80150036)) (q (w 0xd4009402b8cc2 0x21465d881f0252 0x1b4c1f583df080e 0x20ac4d68c3f1122) (w 0x60c49284e50102 0x25fc01f40138006 0x32141238701111a 0x15243e58cf0806b))) (q (q (w 0x3f9c305800b0afe 0xd4107832d01e6 0xb8c3b5842b0866 0x20ac2e68059047e) (w 0x31431888f7126e 0x4c430808109ca 0x242c0c18925127e 0xac00d88410066)) (q (w 0x4e00180c9002a 0x2184116804700e5 0x7140e582d9103e 0x20ac0098059010a) (w 0x2494019890b0102 0x6c420893f0306 0xc064802b002a 0xcc0d640138cc2)))))) (q (q (q (q (q (w 0x6c4208003127e 0x5646e80131232 0x415c37587a31fbd 0x218407984e50396) (w 0xcfc036832f127e 0x20ac019890b0456 0x40dc0018183124a 0xcc4858919002a)) (q (w 0x4c00d88411286 0x2465c40158006 0x259400980051282 0x20ca015c003002a) (w 0x108c41f902714de 0x8ac1c9837110e2 0x160c51140358006 0x21c41928e78807f))) (q (q (w 0x11c2023c00317ae 0x20b441586d70d46 0x1401a883f007e 0x5402384230036) (w 0x6e00180130056 0xc1b8822b14dd 0x233c29f89a4806b 0x214c318882f0f22)) (q (w 0xfe00189091202 0x25644aa8797002d 0x10bc4998a5b0266 0x72c4f381690e7a) (w 0x19aa00bc0950b06 0x5c4918185132e 0xdc44d68035007e 0x4c002801b0726)))) (q (q (q (w 0xc0158015008e 0x20bc46185de806b 0x71c1758a70807f 0xe4099823f102a) (w 0x8bc036902310ae 0x248c48084190bee 0x40dc0018047007e 0x4c002801b006a)) (q (w 0x2102009c02b002a 0x6d4420401580c6 0x19b44fd893e8037 0x6c46e80150026) (w 0xbd409040158006 0x33144f6832704da 0x444195401b8006 0xc19f82668057))) (q (q (w 0x14ac15f832a806b 0xc04440398006 0x1ff4640847a80c7 0x26d473a86170afe) (w 0x19b449b82af1a0a 0x5a41df84e504b2 0xcc485893f0026 0xc00a892503ae)) (q (w 0x19242bf8be880cf 0x18c44da86971cea 0x1f1c0d381690cda 0x1e5c3ce896112fe) (w 0x72c2a582090f32 0x19c46e803510c2 0x4c492893f09ca 0x242c49b822b002a))))) (q (q (q (q (w 0x23c2033c0030066 0xe1400a866d0c62 0xc22c88610026 0xe2035c93f00ce) (w 0xcfc09485930036 0x314c222401b8006 0x16741db89a70b26 0x1a041f0867e8073)) (q (w 0xc341938d5706da 0x25843d983370cb6 0x1fd43fb82450e76 0xe473a8a8b0ffa) (w 0xcfc33686310036 0x218449f806b11ba 0x2464033845900c6 0x242c11581690026))) (q (q (w 0xaa00dc0030066 0x12c52f402b8006 0xf6c034807080cf 0xcfc370876302aa) (w 0x2c0411b81190006 0x1a6099890b085e 0x8dc18081f504d9 0x10bc0e38b01103e)) (q (w 0xac430893f00d2 0x1ac46e833f006a 0x8ac019890b0036 0x6e00180150026) (w 0x4c00d88d90029 0xc019890b127e 0x77c6098a8a806b 0x16431886a905b2)))) (q (q (q (w 0xe8404086790cda 0x6c0098003047e 0x5422c89251216 0xd446e893f0066) (w 0x2bfa01ac00310c2 0x1c243cf8ab919a6 0x55c5ff814917e6 0x8fc0e5808102d2)) (q (w 0x1c8417940698006 0x16bc011829109ce 0x1e8c0658c8504b6 0x1bac517897f0d66) (w 0x2040b486e10dce 0x552011c23f0396 0x72c040802300d2 0x4c2e68c5f0a96))) (q (q (w 0x242c00a8035126e 0x8e001801b0066 0x223438586ff18ad 0x2b3c3d18433005e) (w 0x13945568add15f2 0x5a42e6823f0046 0xcc00d890b0102 0x4c2a580150396)) (q (w 0x2ac2011c003006a 0x12f42a6852f019e 0x2c6c7cd8ca9061a 0x7241df8a6113de) (w 0x19b411f8169070a 0xe45e7893e805f 0x20449b866d005e 0x4c2e6890b047e)))))))) (q (q (q (q (q (q (q (w 0xd4019801b002a 0x2464011892500c6 0x6c00a90370006 0x5600180331216) (w 0x3aa00dc9fb107d 0xbe00a80238cc2 0x227c086811f14d9 0x198400a40338006)) (q (w 0x179420f880e806b 0xe4c1b883270bce 0x5400986790456 0x19e400440638006) (w 0x1a600180150026 0x1ae01a889500c5 0xc9c1f383490021 0x1e8400183930cd6))) (q (q (w 0xdc401588d10a76 0x5411586610726 0x223457c40118006 0xe8402688550396) (w 0x7a41f687150e2e 0x10ac21982d905c6 0x2143b580591026 0x23fc040891309ca)) (q (w 0x2a2c1e283c3076e 0xc336823f0c62 0x13a454089a08057 0xc641fa881305b2) (w 0xac48786a703da 0x19b43188a8b076e 0x4c33c800911fe 0x5448b86d7047e)))) (q (q (q (w 0x4401a88d10006 0x460b4802f00d6 0xd04015cf0320bd 0x30fc00186c51066) (w 0xbe001800702f6 0xbc3628c5f10a5 0xd60018458805f 0xbc511805f107d)) (q (w 0x16600a80130b06 0x17dc117855d09dd 0x17e00180150832 0x337440e8a011bc1) (w 0xa641a08be710be 0x108c02f801b13f6 0x146400a823f00b2 0x19b403183cd0022))) (q (q (w 0x6e00183bf0026 0x39d4484805f1245 0x8fc19d873b0ffa 0x4c4188133206e) (w 0x18c008801b077e 0x19e4004805a8037 0x2600180150026 0x5400880a9204e)) (q (w 0x40dc01f40598036 0xfe031801100b2 0xd045bc8a491401 0x354009882d023a) (w 0x54004842f0152 0xb640d840598006 0x1b5c3538b790002 0x24217806300b2))))) (q (q (q (q (w 0x4c06a84230152 0xc28c8169002a 0x233c02f88d28003 0x3cc0e380988013) (w 0x105403d82eb10a6 0x18c4365887f006a 0x1a448086a70cda 0x8fc2ef80090dae)) (q (w 0x4cc00a8013206e 0xfc03180110002 0xc9a000c0030036 0xc36b40098006) (w 0x4e001832e8023 0x44200ac003187d 0xc192401b8006 0x1660018124807f))) (q (q (w 0x20aa02dc003043d 0xc1d6405f8006 0x1a600183b080c7 0x2812035c00313f1) (w 0xc24940718006 0x1e600185dc80e7 0x94a03dc0030ded 0xc43640818006)) (q (w 0x21600188828107 0x1f9a043c003113d 0xc44840898006 0x23e00189d0811b) (w 0xe3a048c00313ed 0xc50540958006 0x2660018884812f 0x22e204fc0031551)))) (q (q (q (w 0xc0ac40a18006 0x2be00189ac8147 0xd02058c0030239 0xc52440b58006) (w 0x2ee0018318816f 0xe82060c00304a9 0xc24140c38006 0x31e0018984818b)) (q (w 0xe4a064c0030731 0xc0da40cb8006 0x33e00189b6819b 0x8a2068c003067d) (w 0xc02140d38006 0xe00184a08087 0x8206ac09308d9 0x86060815f0446))) (q (q (w 0x34a40db8d350f41 0x30c03240c18592 0x2e605c8f2c81af 0x3aba06dc9651285) (w 0x3765458657199e 0x37e35380110cd5 0x1e840a280b90179 0x18c2b781dd035e)) (q (w 0x164c263808b181a 0x1ec056406383d6 0x37140448cc28117 0x40588073027e) (w 0xce03d803280e7 0x306c00d80490115 0x19b443d404980a2 0xcc02488611286)))))) (q (q (q (q (q (w 0x2ae436e87148067 0x3ec05f8ce280a3 0x2263cf800b20a6 0x1e82005c00b01ea) (w 0x1ca00dc01b00b2 0x1fc44208073819e 0x9a045c001125e 0x75c7a784431296)) (q (w 0x1b9460f8088815b 0x1d143a4874d12b6 0x1e6c097865e8113 0xb9416f8027015a) (w 0xefc0448a8f1e9e 0x364028402783ae 0x1a2c1b98383009a 0x19b43088ab11a0e))) (q (q (w 0x9c430808d1286 0xcc48584e504b2 0x24bc1df808b03ae 0x24fc0b486af126e) (w 0x237449289190002 0x4e0698012804f 0x92005c6eb0015 0x16400940258d52)) (q (w 0x30c01240138f42 0x5406b402581a2 0x4e04b80128067 0x2512026c0d101c1) (w 0x2ce440f87ed0f3e 0x134430854b0176 0x2104497893f0d52 0x24944a1866d019a)))) (q (q (q (w 0x2494040800101a2 0x401380cd1082 0x192028c06d009b 0x17c4f8405980ee) (w 0x1f3400587ca80ef 0x16431880770c92 0x23dc024890b09ca 0x72c068805f126e)) (q (w 0x249449f80cd1082 0x2184013804d1232 0x2494420808100a2 0x2e0008027019a) (w 0x1ef404340278cc2 0x75c065801500ca 0x2c01b8835000a 0xc3a024c02711a2))) (q (q (w 0x1442a8c0b0a96 0x2c024802711a2 0x245a024c00b0552 0x21c42a404d804e) (w 0x14182853f0a96 0x4489891111ca 0x1e9c7b1809e80a3 0x19242a587c310aa)) (q (w 0x184402884e50282 0x2444487804d0c62 0x2c0248027000a 0x1fc441c40058002) (w 0x17fa005c001105a 0x78c0dc4049847e 0x23545fb8a2f0f82 0x13600086310092))))) (q (q (q (q (w 0x2f7c5bd82e30129 0x121c601866d047e 0x20d2028c6310c22 0x243c00280370102) (w 0x24ba002c001004e 0x33c42040278002 0x1943438068806f 0x242202cc37b011e)) (q (w 0x4a47548163014e 0x14fc2d483c90f2e 0x217c1df81d100d2 0x2bc46d883f00e2) (w 0x24fc06585830132 0x20bc46f4069800a 0x1a441788da80e3 0x1ab40214069800a))) (q (q (w 0x19e449f883f0156 0x1f4c46d407780d2 0x1a6034800500ee 0x16a432b8ac90f45) (w 0x18ec1c08283152a 0x12466a8f9b0c7a 0x1de0e883bf047e 0x160c49b806d10c2)) (q (w 0x5a404c88dd000a 0x36243b9408180d2 0x1560eb8e0900aa 0xb841c089cb1389) (w 0x1c42043c1d70b06 0x32b2044c3c10776 0x28cc02a408b8cea 0x14c4bf86e50f3e)))) (q (q (q (w 0xb6c3a287490e9a 0x160c4f3808b0e22 0x21c044808703ae 0x24dc47b858306aa) (w 0x14c036886080a7 0x20446e80051286 0x2cbc010405380d2 0x207c23e81ef0252)) (q (w 0x21040358007077e 0x19b42c189bb10c2 0x1a446e80050043 0x1f4c002405580a6) (w 0x14e029805511ba 0x217c2c1893300ed 0x1404c816900da 0x236c002882f00d2))) (q (q (w 0xa9c03d823280ab 0x2d4058802a80d7 0x1fec3cf8cdf107e 0x160c2238007192e) (w 0x1540298069000a 0x1c0178004800f 0x1f4c02a805300d2 0x1e46d8055000a)) (q (w 0x12e2015c0cd1081 0x26cc4c3835d071a 0x31646b18969182e 0x19b42c181cb0a96) (w 0x25040368016805f 0x1404d80b3088e 0x217a00bc007127e 0x24cc496802f0066))))))) (q (q (q (q (q (q (w 0x4400081690266 0x1c49f80170136 0x2dc40f4007800a 0x35643fc87c702d6) (w 0x23741df85830c62 0xdc00388410162 0x25d437a4017800a 0x160c0eb813319fe)) (q (w 0x14e1df8007000a 0x23443081d1175d 0x14c04c8027002e 0x1abc002858311ba) (w 0x7bc4cc4017800e 0x2b14009881f04ee 0xb2c430879f06da 0x325c1df89bb0ff6))) (q (q (w 0x9c01b861111ba 0x15633685831082 0x154034c7d311b9 0x15600b8007000a) (w 0x14034802111b9 0x16200bc055002e 0x240c05a80b11446 0x8600088d51072)) (q (w 0x15605880cb00b1 0x1fc400f804d0181 0x160c8138020809b 0x15405b88108043) (w 0x327202cc0cb0162 0x1ffc1bd896f014a 0x109c02c8833041a 0x3c643fb87b3187a)))) (q (q (q (w 0x160c81386311ab2 0xefc003806d000a 0x20b402a801e80b3 0x1404c802100b2) (w 0x11b202ac017000e 0x16b404884d3005a 0x35c43cb853f084e 0xdec57d884d0f22)) (q (w 0x1b42e58631021e 0x14c03888d5003e 0x142c180550266 0x14e0008017000e) (w 0x2c01080b50099 0x5c00380050132 0x1402988c300a6 0x10c4194021800e))) (q (q (w 0x136065866b06f6 0x10c063806b00c9 0x13400580b50162 0x19aa005c001204e) (w 0x7c461837b0196 0x5c002800b0fa6 0x1c01086790d5a 0x2f041788efe8017)) (q (w 0x6045b487f70f66 0x43c3d286310b06 0xc0c207814e802f 0x207c3a88301002e) (w 0x14fc2a48b030ee6 0x1e4437087970126 0x18c416e810f1216 0x17c0098583204e))))) (q (q (q (q (w 0x4cc62c893711ee 0x34405788610396 0x1442080271286 0x5e00580cd000e) (w 0x26435190270099 0x218c0e585ac803f 0x109c236803309a6 0x208417c837b014a)) (q (w 0x409c0688931121a 0x42c1801f1606 0x17c35180788043 0x43c3cb80210087) (w 0x400f813301a2 0x2c0038005002e 0x5c4618006802f 0x1400580cd1082))) (q (q (w 0x440218098803f 0x230c00b40218002 0x1c005801f0042 0x944304017800a) (w 0x19e449b892f005e 0x1400b802b0266 0x7e000800b02d2 0x3240b8803b0465)) (q (w 0x30c00a83f303b2 0xbc61280a110c2 0xedc0138937103e 0x5a400f88310b56) (w 0x1aa41e685830266 0x2c00b802b0cf2 0x7e0008005000e 0x134c1bd80d50025)))) (q (q (q (w 0x35d4419836d084e 0x409c1278d490352 0x19b42c180030c22 0xcc42c40218002) (w 0x160c087879715fe 0xf3406680110042 0xa4c39140258002 0x2b5c3f184eb11c6)) (q (w 0x3524158810f1aea 0x5a4336858310b6 0x18444b380330c22 0x4cc3368583004a) (w 0xf3406680110042 0x33400880211186 0x1400b801f079a 0x2b82003c00b000e))) (q (q (w 0x40d4370824520fa 0x10bc0258b0100ce 0x1c491400b8266 0x2c1c0168450802f) (w 0xdb483e837b012e 0x6444808237048a 0x2c06e90350196 0x108c3f88133077e)) (q (w 0x18c428c891f11d2 0x1041068857123a 0x2494493801700da 0x2e0008007000a) (w 0x265c02f801100f1 0x249c492800b11a6 0xcea005c001000e 0x256c4bf804b00ae)))))) (q (q (q (q (q (w 0x146400384230266 0x313200fc3bf000a 0x161c157908704be 0x40d43a287e30dc2) (w 0x23a400f8977077e 0x4cc17e8611123e 0xac400285190846 0x5c003891d0cda)) (q (w 0xb4a00fc0010016 0x3c45e08e750a36 0x19b4517897f0232 0x247431885cb0016) (w 0x1c2118133002e 0x8600080050a32 0x27c42b85451cad 0x360430a829d041e))) (q (q (w 0x1e943e08c4d1806 0x7c46980210fc6 0x19b448f88e90562 0x2c00282fd0c22) (w 0x247449286310b96 0x160008017000e 0x12003c661125d 0x4e40b0400b8032)) (q (w 0x7e00a804e802f 0x2f5a010c0011259 0xd4002401b8036 0x32942a6801c804b) (w 0xe141df8b1b11e2 0x51c002859d04a2 0x218447b89370cda 0x9e220893e803b)))) (q (q (q (w 0x5e0f380b1002d 0x3040b080a31985 0x405881e702ce 0x159c01f868c8057) (w 0x24fc05a802a805b 0x11c49f402b800a 0x118c478402f800a 0xe145798ab11636)) (q (w 0x8433688f30392 0x861df80270266 0x126c6e5857b08f9 0x7c28b8d95084a) (w 0x8442f8569002a 0x20fc0138133077e 0x1401784530056 0x2ba200ac001127e))) (q (q (w 0x71c03e85c709a6 0x7b404288b504de 0x217c0548133085e 0x177c22380270052) (w 0x236c00880050d4e 0x12200ac93f002a 0x1cc00fc0150c62 0x86011884101d6)) (q (w 0x374c5b28d130d1d 0x37f41b680010ace 0x23ec40f806310c2 0x142ce80db079a) (w 0x3472011c015077e 0x18543038ae320ea 0x25b46ea86570ce6 0x1e9c3e38c1f1aae))))) (q (q (q (q (w 0x1d2c4ad8a2f12fe 0x91401187450e8e 0x5431885cb01ba 0xefc49b892f02d2) (w 0x8400580011216 0x74010400b803e 0x1984002800b006a 0x1912007c00f0017)) (q (w 0x12c43d3827b0892 0xabc17287f506e6 0xf3c51d8e75050a 0x184431885cb116e) (w 0x244400a800f0cda 0x41df800b1226 0x1aec37d805a8017 0x2c04e8004801f))) (q (q (w 0x14005800d0cc2 0x1e0008006801b 0x3654203803901d9 0x242c0a0853f0a1e) (w 0x5400280070032 0x1e00686610016 0x1f042a68e611c1d 0x37c45178c4d18fe)) (q (w 0x2fdc028848716f6 0x18c45ef823f049e 0x6600a86110cda 0x244400686a71965) (w 0x234448c8011002a 0x400380050016 0x2e018800e800f 0x24bc00280cb002d)))) (q (q (q (w 0x2d4c42c400d8002 0x29413a803505b2 0x8dc23c890306f6 0x377419d88170cb6) (w 0x3441c813311f6 0x1fdc3a7873b0f66 0x21c42298e750ffa 0x24bc1df801f0196)) (q (w 0x40038015000a 0x3e0658036801b 0x3c43880171081 0x90440f400f800a) (w 0x64c37082ed15de 0x24e47a0907d02a2 0x340b486310b96 0x218409983bf126e))) (q (q (w 0x51c00a806d04a2 0x1bc485801b008a 0x400280070a32 0x944008c6310322) (w 0x32c099806d10c2 0x3c0a38015000e 0x4cc00880148037 0x2bc4308251000e)) (q (w 0x3c0a3801b10e2 0xc435a400f800a 0x307432285d30efe 0x123439d87a709da) (w 0xabc3fe87f505da 0x16741df89c31476 0xbf4308866d000a 0xf3c7ae85cb0c62))))))))) (q (q (q (q (q (w 0x1c00a88b7086e 0x3c06d800d02d2 0xb2006c0050b3a 0x141388bd70d42) (w 0x3600f800c801f 0x36c04e80cb10e1 0x2e02008c0050b3a 0x543188e030016)) (q (w 0x123460c80c48017 0xedc73a82af0fea 0x269c00582d907da 0x16741b68379071a) (w 0x34449b8169000a 0x1c17e861111ba 0x5449782b10b96 0x400680110cda))) (q (q (w 0x28bc83887708037 0x277c3f187e90662 0x7660182851a92 0x5431885cb0036) (w 0x44497866d000e 0xcc4308001001a 0x6e00688dd01a2 0x20b43538ee1176d)) (q (w 0x142ce8003002e 0x40658011002a 0x9fc2c783ca8007 0x274c030805d0492) (w 0x32c1bd809304ea 0x1d200bc0050036 0x28bc2bd85c109a6 0x5bc7ae873d0a7e)))) (q (q (q (w 0x1400a8169000e 0x3400888d511ae 0xb646f7401f8002 0x18c400980170012) (w 0x4400a88d50c22 0x400d80cb001a 0x19b400e8006802f 0x762e580150c62)) (q (w 0x3400f8017119d 0x9d42de8cec802f 0x32c1bd80930cd6 0x5bc60a873c803f) (w 0xb6400b801f119e 0xde41c680130016 0x2134158801d06da 0x235446b8611004a))) (q (q (w 0x443368169000e 0x6c00280cb002a 0x37da005c001001a 0x10bc08c80830dc2) (w 0x4cc00a890310b2 0x1e92003c001000e 0x9946c083ef107a 0x741b68009041e)) (q (w 0xcc06f80070c22 0x54005807f0d4e 0xc00280cb0022 0x3a001c00d0036) (w 0x2f5c0c188710162 0x142ce80db013a 0x62003c003001a 0x5a44978003126e))))) (q (w 0x62004c001000e 0x340b488d511ae 0x1e00080070006 0xc06f803d14d5) (w 0x1400480070d4e 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h44 h51 h52 h58 h59 h63 h64 h79 h106 h108 h120 h122 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3896,(R u1 Z3 1),(R u1 Z3 1)⟩,Z830,(R u37 (R u1 Z1678 1) 37),Z2700⟩,⟨⟨Z161,Z4000,Z161,Z161⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z476,Z4105,Z476,Z476⟩,Z1225,(R Z2061 u120 120),Z3508⟩,⟨Z688,Z1514,Z2387,Z3716⟩⟩,⟨⟨⟨Z35,Z3916,Z35,Z35⟩,Z906,(R u106 Z1756 106),Z2776⟩,⟨⟨Z184,Z4022,Z184,Z184⟩,(R u85 Z1103 85),(R u101 Z1936 101),Z3302⟩,⟨⟨(R u106 Z503 106),Z4136,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1313 u58 58),(R (R Z2193 u44 44) u59 59),Z3550⟩,⟨Z714,Z1538,Z2439,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3937 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u51 Z946 51),Z1809,(R (R (R Z2854 u115 115) u120 120) u127 127)⟩,⟨⟨(R u79 Z335 79),Z4044,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1142 21),Z1983,Z3328⟩,⟨⟨Z547,(R Z4163 u120 120),Z547,Z547⟩,Z1432,Z2332,Z3602⟩,⟨(R u79 Z775 79),(R u63 Z1562 63),(R Z2483 u108 108),Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3958 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1018,Z1860,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z405,Z4079,Z405,Z405⟩,Z1193,Z2026,Z3432⟩,⟨(R Z614 u108 108),(R u21 Z1461 21),(R u106 Z2362 106),Z3651⟩,⟨(R u79 Z807 79),Z1644,Z2586,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3901,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 (R u1 Z849 1) 21),Z1724,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z172,Z4007,Z172,Z172⟩,(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z488,(R Z4110 u120 120),Z488,Z488⟩,(R u57 Z1242 57),(R u57 Z2080 57),Z3514⟩,⟨Z693,Z1518,(R u63 Z2399 63),Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3922,(R u1 Z39 1),(R u1 Z39 1)⟩,Z923,Z1770,Z2797⟩,⟨⟨Z190,Z4028,Z190,Z190⟩,(R u85 Z1108 85),(R u101 Z1940 101),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,(R (R Z1337 u89 89) u122 122),(R u123 Z2213 123),Z3566⟩,⟨Z719,Z1542,(R (R Z2458 u44 44) u64 64),Z3778⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3943,(R u1 Z91 1),(R u1 Z91 1)⟩,Z968,Z1819,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z378,Z4048,Z378,Z378⟩,(R u85 Z1156 85),(R u101 Z1988 101),Z3339⟩,⟨Z567,Z1436,Z2344,Z3616⟩,⟨Z789,(R u79 Z1587 79),(R Z2487 u108 108),Z3830⟩⟩,⟨⟨⟨Z141,Z3983,Z141,Z141⟩,Z1031,Z1867,Z3096⟩,⟨⟨Z429,Z4085,Z429,Z429⟩,Z1200,Z2030,Z3437⟩,⟨Z618,(R u85 Z1487 85),(R u106 Z2368 106),Z3656⟩,⟨(R u79 Z811 79),Z1648,(R (R Z2592 u113 113) u122 122),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3906,(R u65 Z22 65),(R u65 Z22 65)⟩,Z894,(R Z1737 u42 42),Z2764⟩,⟨⟨Z176,(R Z4011 u60 60),Z176,Z176⟩,(R u21 Z1077 21),(R u37 Z1908 37),(R Z3210 u122 122)⟩,⟨⟨(R u106 Z495 106),Z4125,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1288,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3521⟩,⟨Z701,Z1524,Z2413,Z3747⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3927,(R u1 Z45 1),(R u1 Z45 1)⟩,Z930,Z1774,(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z288,Z4032,Z288,Z288⟩,(R u85 Z1112 85),(R u37 Z1959 37),Z3317⟩,⟨⟨Z521,Z4146,Z521,Z521⟩,(R u27 Z1352 27),(R u37 Z2281 37),Z3572⟩,⟨(R u79 Z762 79),Z1547,Z2464,Z3786⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3948,(R u1 Z103 1),(R u1 Z103 1)⟩,Z992,(R Z1841 u52 52),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z392,Z4069,Z392,Z392⟩,(R u85 Z1166 85),Z2009,Z3380⟩,⟨(R (R Z588 u28 28) u44 44),Z1440,(R Z2351 u42 42),Z3620⟩,⟨Z793,(R (R Z1628 u28 28) u64 64),(R (R Z2562 u52 52) u58 58),Z3835⟩⟩,⟨⟨⟨Z151,Z3990,Z151,Z151⟩,Z1038,(R u37 Z1873 37),(R u57 Z3112 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4092,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1205,Z2044,Z3449⟩,⟨(R u79 Z647 79),Z1503,(R u106 Z2372 106),Z3663⟩,⟨Z815,Z1655,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3912,(R u65 Z27 65),(R u65 Z27 65)⟩,Z899,(R u106 Z1752 106),Z2768⟩,⟨⟨Z180,Z4017,Z180,Z180⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z499,(R Z4130 u60 60),Z499,Z499⟩,Z1305,Z2170,Z3540⟩,⟨Z706,Z1532,(R u79 Z2426 79),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3932,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z941 27),Z1787,(R u63 Z2815 63)⟩,⟨⟨(R u79 Z331 79),Z4038,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1131 21),(R u37 Z1970 37),Z3322⟩,⟨⟨(R u79 Z539 79),(R Z4157 u60 60),(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2311 101),Z3578⟩,⟨(R u79 Z771 79),(R u27 Z1554 27),Z2475,Z3792⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3953,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1013 u28 28) u52 52),Z1847,(R u57 Z2926 57)⟩,⟨⟨Z401,Z4074,Z401,Z401⟩,Z1182,Z2019,Z3403⟩,⟨Z596,(R Z1445 u91 91),(R u106 Z2356 106),Z3639⟩,⟨Z797,(R (R Z1632 u28 28) u64 64),(R (R Z2567 u52 52) u58 58),Z3841⟩⟩,⟨⟨⟨Z157,Z3994,Z157,Z157⟩,(R u21 Z1044 21),(R u101 Z1890 101),Z3158⟩,⟨⟨Z465,(R Z4098 u60 60),Z465,Z465⟩,Z1216,Z2052,Z3458⟩,⟨(R Z669 u69 69),Z1510,Z2379,Z3670⟩,⟨Z819,Z1659,Z2688,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3898,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z162,Z4001,Z162,Z162⟩,(R u85 Z1064 85),(R u101 Z1896 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z481 u42 42),Z4106,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1230 u120 120),(R Z2062 u120 120),Z3509⟩,⟨Z689,Z1515,(R u63 Z2388 63),Z3718⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3918,(R u1 Z36 1),(R u1 Z36 1)⟩,Z908,(R u106 Z1758 106),Z2777⟩,⟨⟨Z185,Z4024,Z185,Z185⟩,(R u85 Z1105 85),(R u101 Z1937 101),Z3303⟩,⟨⟨(R u106 Z504 106),(R Z4137 u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3551⟩,⟨Z715,Z1539,Z2444,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3938,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z953 27),(R Z1814 u115 115),Z2863⟩,⟨⟨(R u79 Z344 79),Z4045,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1143 21),(R u101 Z1985 101),Z3331⟩,⟨⟨(R u79 Z551 79),(R Z4165 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1433,Z2333,Z3613⟩,⟨(R u79 Z776 79),(R u63 (R u27 Z1566 27) 63),(R Z2484 u108 108),Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3959,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1027,Z1863,(R u123 Z3083 123)⟩,⟨⟨Z406,Z4080,Z406,Z406⟩,Z1195,Z2027,Z3433⟩,⟨(R Z615 u108 108),Z1470,Z2365,Z3652⟩,⟨(R u79 Z808 79),Z1645,(R (R Z2588 u113 113) u122 122),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z862 65) 85),Z1725,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z173,Z4008,Z173,Z173⟩,(R u85 Z1069 85),Z1905,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u106 Z489 106),(R Z4111 u60 60),(R u106 Z489 106),(R u106 Z489 106)⟩,(R u57 Z1245 57),(R u57 Z2083 57),Z3515⟩,⟨Z694,Z1519,(R Z2404 u15 15),Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3923,(R u1 Z40 1),(R u1 Z40 1)⟩,Z924,(R u51 Z1771 51),(R Z2802 u120 120)⟩,⟨⟨(R Z270 u5 5),Z4029,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1109 85),(R u101 Z1941 101),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨(R u27 Z515 27),Z4143,(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R Z1338 u89 89) u122 122),(R (R Z2218 u105 105) u108 108),Z3568⟩,⟨Z720,Z1544,(R Z2459 u64 64),Z3780⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3944,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z988 u91 91) u115 115),Z1822,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z379,Z4065,Z379,Z379⟩,(R u85 Z1157 85),(R u101 Z1995 101),Z3341⟩,⟨Z576,Z1437,Z2345,Z3617⟩,⟨Z790,(R (R Z1601 u91 91) u127 127),(R u57 (R u51 Z2490 51) 57),Z3831⟩⟩,⟨⟨⟨Z147,Z3984,Z147,Z147⟩,Z1034,(R Z1868 u108 108),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u65 Z434 65),Z4086,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1201,Z2031,Z3439⟩,⟨(R (R Z640 u5 5) u15 15),(R (R Z1496 u89 89) u125 125),Z2369,Z3658⟩,⟨(R u79 Z812 79),Z1651,(R u51 Z2613 51),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,Z896,(R u106 Z1749 106),Z2765⟩,⟨⟨Z177,(R Z4012 u60 60),Z177,Z177⟩,(R u21 Z1078 21),(R u37 Z1909 37),(R u63 Z3225 63)⟩,⟨⟨Z496,Z4127,Z496,Z496⟩,Z1293,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3522⟩,⟨Z702,Z1527,(R u79 Z2415 79),Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3928,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,(R u51 Z1775 51),(R u51 Z2812 51)⟩,⟨⟨(R Z296 u69 69),Z4035,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,(R u37 Z1960 37),Z3318⟩,⟨⟨(R u27 Z522 27),(R Z4154 u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u27 Z1358 27),(R u37 Z2284 37),Z3574⟩,⟨(R u79 Z763 79),Z1550,Z2465,Z3787⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3949,(R u1 Z104 1),(R u1 Z104 1)⟩,Z995,(R (R Z1842 u44 44) u52 52),(R u57 Z2923 57)⟩,⟨⟨Z395,Z4070,Z395,Z395⟩,(R u85 Z1169 85),Z2011,Z3388⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1441 u91 91),(R Z2352 u42 42),Z3632⟩,⟨Z794,(R (R Z1629 u28 28) u64 64),(R (R Z2563 u52 52) u58 58),Z3837⟩⟩,⟨⟨⟨Z153,Z3991,Z153,Z153⟩,Z1039,(R u37 Z1875 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z459,(R Z4095 u120 120),Z459,Z459⟩,Z1206,Z2046,Z3452⟩,⟨(R u79 Z648 79),Z1504,(R u106 Z2373 106),Z3665⟩,⟨Z816,Z1656,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3913,(R u65 Z31 65),(R u65 Z31 65)⟩,Z901,(R u106 Z1753 106),Z2770⟩,⟨⟨Z181,Z4019,Z181,Z181⟩,(R u21 Z1082 21),(R u101 Z1932 101),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u106 Z500 106),Z4131,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1310 u28 28) u58 58),Z2181,Z3542⟩,⟨Z708,Z1533,(R Z2429 u127 127),Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3934,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u51 Z943 51),Z1796,(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z332,Z4040,Z332,Z332⟩,(R u21 Z1133 21),(R u37 Z1971 37),Z3323⟩,⟨⟨Z542,Z4158,Z542,Z542⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u101 Z2317 101),Z3579⟩,⟨(R u79 Z772 79),(R u63 Z1557 63),Z2477,Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3955,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1014 u28 28) u52 52),Z1848,(R u57 Z2927 57)⟩,⟨⟨Z402,(R Z4075 u120 120),Z402,Z402⟩,Z1187,Z2022,Z3412⟩,⟨Z599,Z1447,Z2358,Z3641⟩,⟨(R u79 Z804 79),Z1633,Z2579,Z3854⟩⟩,⟨⟨⟨Z158,Z3997,Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),Z3178⟩,⟨⟨Z470,Z4099,Z470,Z470⟩,Z1219,Z2055,Z3488⟩,⟨Z671,Z1511,Z2382,Z3680⟩,⟨Z820,(R u37 (R u1 Z1666 1) 37),Z2689,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3899,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z163,Z4002,Z163,Z163⟩,(R u85 Z1065 85),(R u101 Z1898 101),Z3199⟩,⟨⟨(R Z484 u42 42),Z4108,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1232 u120 120),(R Z2063 u120 120),Z3510⟩,⟨Z690,Z1516,(R u63 Z2390 63),Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3920,(R u1 Z37 1),(R u1 Z37 1)⟩,Z920,Z1761,Z2778⟩,⟨⟨Z186,Z4025,Z186,Z186⟩,(R u85 Z1106 85),(R u101 Z1938 101),Z3306⟩,⟨⟨(R u106 Z505 106),(R Z4138 u60 60),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1326,(R (R Z2195 u44 44) u59 59),Z3563⟩,⟨Z717,Z1540,Z2450,Z3775⟩⟩,⟨⟨⟨Z88,Z3941,Z88,Z88⟩,(R u51 (R u27 Z954 27) 51),(R Z1817 u115 115),Z2869⟩,⟨⟨(R Z349 u69 69),(R Z4046 u120 120),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1986 101),Z3333⟩,⟨(R u79 Z556 79),Z1434,Z2339,Z3614⟩,⟨Z777,(R u63 (R u27 Z1571 27) 63),Z2485,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3981,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1028,(R Z1865 u108 108),(R u123 Z3085 123)⟩,⟨⟨(R u1 Z408 1),Z4083,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1197,Z2028,Z3434⟩,⟨(R Z616 u108 108),(R u85 Z1475 85),(R u106 Z2366 106),Z3653⟩,⟨(R u79 Z809 79),Z1646,(R (R Z2589 u113 113) u122 122),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3904,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z868 65) 85),Z1728,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z174,(R Z4009 u120 120),Z174,Z174⟩,(R u85 Z1073 85),(R u37 Z1906 37),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z491,Z4112,Z491,Z491⟩,(R u57 (R u27 Z1248 27) 57),(R u106 Z2161 106),Z3517⟩,⟨Z697,Z1520,Z2409,Z3742⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3925,(R u1 Z43 1),(R u1 Z43 1)⟩,Z927,Z1772,(R Z2803 u120 120)⟩,⟨⟨Z284,(R Z4030 u120 120),Z284,Z284⟩,(R u85 Z1110 85),Z1957,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z516,(R Z4144 u120 120),Z516,Z516⟩,(R (R Z1339 u89 89) u122 122),Z2276,Z3569⟩,⟨Z721,Z1545,(R (R Z2460 u44 44) u64 64),Z3783⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3946,(R u1 Z99 1),(R u1 Z99 1)⟩,Z989,Z1831,(R Z2883 u64 64)⟩,⟨⟨Z386,Z4066,Z386,Z386⟩,(R u85 Z1158 85),(R u101 Z1997 101),Z3351⟩,⟨(R Z586 u28 28),Z1438,Z2349,Z3618⟩,⟨Z791,Z1606,Z2541,Z3832⟩⟩,⟨⟨⟨Z149,Z3987,Z149,Z149⟩,Z1036,(R Z1869 u108 108),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u65 Z437 65),Z4087,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1202,Z2033,Z3443⟩,⟨(R (R Z644 u5 5) u15 15),Z1500,Z2370,Z3660⟩,⟨(R u79 Z813 79),Z1653,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,Z1750,Z2766⟩,⟨⟨Z178,Z4013,Z178,Z178⟩,(R u21 Z1079 21),(R u37 Z1910 37),(R u63 Z3231 63)⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,Z1294,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3524⟩,⟨Z703,Z1529,(R u79 Z2417 79),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,Z934,(R u51 Z1782 51),(R u51 Z2813 51)⟩,⟨⟨(R Z298 u69 69),Z4036,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,(R u37 Z1961 37),Z3319⟩,⟨⟨(R u27 Z528 27),(R Z4155 u120 120),(R u27 Z528 27),(R u27 Z528 27)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2291 37),Z3575⟩,⟨(R u79 Z766 79),Z1551,Z2469,Z3789⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3951,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1010 u28 28),(R (R Z1843 u44 44) u52 52),(R u57 Z2924 57)⟩,⟨⟨Z397,Z4071,Z397,Z397⟩,(R u85 Z1170 85),Z2016,Z3395⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1442 u91 91),(R Z2354 u42 42),Z3635⟩,⟨Z795,(R Z1630 u64 64),(R (R Z2565 u52 52) u58 58),Z3839⟩⟩,⟨⟨⟨Z155,Z3992,Z155,Z155⟩,Z1040,(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z460,(R Z4096 u120 120),Z460,Z460⟩,Z1213,Z2048,Z3454⟩,⟨(R u79 Z656 79),Z1506,(R u106 Z2374 106),Z3666⟩,⟨Z817,Z1657,(R (R u51 Z2620 51) u59 59),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3914 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,Z1754,Z2771⟩,⟨⟨Z182,Z4020,Z182,Z182⟩,(R u21 Z1083 21),(R u101 Z1933 101),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u106 Z501 106),Z4133,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R Z1311 u28 28) u58 58),Z2188,Z3545⟩,⟨Z709,Z1536,Z2435,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3935,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u27 Z944 27),Z1798,(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,(R u21 Z1140 21),(R u37 Z1972 37),Z3325⟩,⟨⟨(R u79 Z543 79),Z4159,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R u27 Z1367 27) u59 59),(R (R Z2325 u105 105) u125 125),Z3591⟩,⟨(R u79 Z773 79),(R u27 Z1558 27),Z2481,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3956,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1015 u28 28) u52 52),Z1854,(R u57 Z2928 57)⟩,⟨⟨Z403,(R Z4076 u60 60),Z403,Z403⟩,Z1189,Z2023,Z3415⟩,⟨Z603,(R u21 Z1449 21),Z2359,Z3644⟩,⟨(R u79 Z805 79),Z1637,Z2580,Z3861⟩⟩,⟨⟨⟨Z159,Z3998,Z159,Z159⟩,(R u85 Z1060 85),(R u101 Z1892 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z471,Z4100,Z471,Z471⟩,Z1220,(R Z2058 u120 120),Z3491⟩,⟨Z674,Z1512,Z2383,Z3684⟩,⟨Z821,(R u37 (R u1 Z1672 1) 37),Z2693,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z847 1) 21),Z1712,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z164,Z4006,Z164,Z164⟩,(R u85 Z1066 85),(R u101 Z1901 101),Z3200⟩,⟨⟨Z486,Z4109,Z486,Z486⟩,(R u57 (R u27 Z1239 27) 57),(R u57 Z2076 57),Z3512⟩,⟨Z691,Z1517,(R u63 Z2394 63),Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3921,(R u1 Z38 1),(R u1 Z38 1)⟩,Z922,Z1765,Z2796⟩,⟨⟨Z187,Z4026,Z187,Z187⟩,(R u85 Z1107 85),(R u101 Z1939 101),Z3309⟩,⟨⟨Z506,Z4139,Z506,Z506⟩,(R (R Z1336 u89 89) u122 122),(R Z2196 u59 59),Z3564⟩,⟨Z718,Z1541,(R (R Z2456 u44 44) u64 64),Z3776⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3942,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u51 (R u27 Z956 27) 51),Z1818,Z2875⟩,⟨⟨Z359,(R Z4047 u60 60),Z359,Z359⟩,Z1154,(R u101 Z1987 101),Z3337⟩,⟨Z565,Z1435,Z2343,Z3615⟩,⟨Z788,(R u79 Z1582 79),(R Z2486 u108 108),Z3829⟩⟩,⟨⟨⟨Z139,Z3982,Z139,Z139⟩,Z1029,(R Z1866 u108 108),(R u123 Z3087 123)⟩,⟨⟨(R u1 Z417 1),Z4084,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,Z2029,Z3436⟩,⟨(R Z617 u108 108),(R u85 Z1481 85),(R u106 Z2367 106),Z3654⟩,⟨(R u79 Z810 79),Z1647,(R (R Z2591 u113 113) u122 122),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3905,(R u65 Z21 65),(R u65 Z21 65)⟩,Z883,(R Z1734 u42 42),Z2753⟩,⟨⟨Z175,(R Z4010 u120 120),Z175,Z175⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1907 37),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u106 Z492 106),Z4124,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3519⟩,⟨Z698,Z1521,(R u79 Z2412 79),Z3746⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3926,(R u1 Z44 1),(R u1 Z44 1)⟩,Z929,(R u51 Z1773 51),Z2806⟩,⟨⟨Z287,(R Z4031 u60 60),Z287,Z287⟩,(R u85 Z1111 85),Z1958,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u27 Z520 27),(R Z4145 u60 60),(R u27 Z520 27),(R u27 Z520 27)⟩,(R Z1340 u122 122),(R u37 Z2278 37),Z3570⟩,⟨Z723,Z1546,(R (R Z2461 u44 44) u64 64),Z3784⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3947,(R u1 Z102 1),(R u1 Z102 1)⟩,Z990,(R (R Z1839 u44 44) u52 52),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z391,Z4067,Z391,Z391⟩,(R u85 Z1159 85),(R u101 Z1998 101),Z3359⟩,⟨(R Z587 u44 44),Z1439,(R Z2350 u42 42),Z3619⟩,⟨Z792,Z1608,Z2560,Z3833⟩⟩,⟨⟨⟨Z150,Z3988,Z150,Z150⟩,Z1037,(R Z1870 u108 108),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z443 65),Z4088,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1203,Z2042,Z3447⟩,⟨(R u79 Z645 79),Z1501,Z2371,Z3661⟩,⟨Z814,Z1654,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,Z898,Z1751,Z2767⟩,⟨⟨Z179,Z4014,Z179,Z179⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u106 Z498 106),(R Z4129 u120 120),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1296,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3525⟩,⟨Z704,Z1530,(R u79 Z2421 79),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3931,(R u65 Z65 65),(R u65 Z65 65)⟩,Z936,(R u51 Z1785 51),(R u63 Z2814 63)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4037,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1130 21),(R u37 Z1969 37),Z3321⟩,⟨⟨(R u27 Z532 27),(R Z4156 u60 60),(R u27 Z532 27),(R u27 Z532 27)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2304 101),Z3577⟩,⟨(R u79 Z769 79),Z1553,Z2471,Z3791⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3952,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1011 u28 28) u52 52),(R (R Z1844 u44 44) u52 52),(R u57 Z2925 57)⟩,⟨⟨Z400,Z4073,Z400,Z400⟩,Z1180,Z2017,Z3399⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1444 u91 91),(R Z2355 u42 42),Z3637⟩,⟨Z796,(R (R Z1631 u28 28) u64 64),(R Z2566 u58 58),Z3840⟩⟩,⟨⟨⟨Z156,Z3993,Z156,Z156⟩,Z1041,(R u101 Z1889 101),(R u57 Z3124 57)⟩,⟨⟨Z462,(R Z4097 u60 60),Z462,Z462⟩,Z1214,Z2050,Z3456⟩,⟨(R u79 Z657 79),Z1507,Z2375,Z3668⟩,⟨Z818,Z1658,Z2687,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3915 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z904,(R u106 Z1755 106),Z2773⟩,⟨⟨Z183,Z4021,Z183,Z183⟩,(R u21 Z1085 21),(R u101 Z1934 101),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z502,Z4135,Z502,Z502⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3546⟩,⟨Z713,Z1537,Z2437,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3936 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u51 (R u27 Z945 27) 51),Z1800,(R (R (R Z2853 u115 115) u120 120) u127 127)⟩,⟨⟨(R u79 Z334 79),Z4042,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1141 21),(R u37 Z1974 37),Z3327⟩,⟨⟨(R u79 Z545 79),(R (R Z4162 u60 60) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,Z1431,Z2329,Z3598⟩,⟨(R u79 Z774 79),(R u63 (R u27 Z1560 27) 63),(R Z2482 u108 108),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3957 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1016,Z1856,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z404,Z4077,Z404,Z404⟩,Z1191,Z2025,Z3417⟩,⟨(R Z613 u108 108),(R u21 Z1452 21),(R u106 Z2361 106),Z3645⟩,⟨(R u79 Z806 79),Z1639,Z2583,Z3866⟩⟩,⟨⟨⟨Z160,Z3999,Z160,Z160⟩,(R u85 Z1061 85),(R u101 Z1894 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z473,Z4104,Z473,Z473⟩,Z1222,(R Z2060 u120 120),Z3495⟩,⟨Z684,Z1513,(R u63 Z2385 63),Z3690⟩,⟨Z822,(R u37 (R u1 Z1677 1) 37),(R (R Z2696 u115 115) u120 120),Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
