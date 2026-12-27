import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s284776 : Store4 := (node (node (node (node (node (lf 1204357) (lf 14967038159) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 2056371) (lf 55528894308389) (lf 55528894308389)) (node (lf 9002839869819446395028) (lf 3350935) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8560262142083443769480)) (node (node (lf 147337511043085) (lf 9003056068993060733092) (lf 147337511043085) (lf 147337511043085)) (node (lf 26940786663461) (lf 2056315) (lf 26940786663461) (lf 26940786663461)) (node (lf 8254890043) (lf 3285391) (lf 8254890043) (lf 8254890043)) (lf 14295916691)) (node (node (lf 5704687637) (lf 57731139051561) (lf 5704687637) (lf 5704687637)) (node (lf 7315234853) (lf 2089213) (lf 7315234853) (lf 7315234853)) (node (lf 139100906021045) (lf 1753174) (lf 139100906021045) (lf 139100906021045)) (lf 9076798002144061571222)) (node (node (lf 4093812749) (lf 201219084509230) (lf 4093812749) (lf 4093812749)) (node (lf 11215841098488869093392) (lf 1144052860462039232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117111478853765) (lf 139653278580836) (lf 117111478853765) (lf 117111478853765)) (lf 9224371956933029675162))) (node (node (node (lf 13221568645) (lf 53332622835744) (lf 13221568645) (lf 13221568645)) (node (lf 99517145063557) (lf 16712114389) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228276247) (lf 3293521) (lf 4228276247) (lf 4228276247)) (lf 14832738501)) (node (node (lf 13892706439) (lf 6980165670) (lf 13892706439) (lf 13892706439)) (node (lf 468400752277356552) (lf 16980598971) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 16845856923) (lf 3277179) (lf 16845856923) (lf 16845856923)) (lf 696340)) (node (node (lf 1237015) (lf 15638257865) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 2089185) (lf 4228259887) (lf 4228259887)) (node (lf 4362592303) (lf 2031736) (lf 4362592303) (lf 4362592303)) (lf 123709622509781)) (node (node (lf 999903581619536014) (lf 1958121) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 12953460905) (lf 3162383) (lf 12953460905) (lf 12953460905)) (lf 127008023060679) (lf 8389402717))) (node (node (node (lf 13355901063) (lf 7248609381) (lf 13355901063) (lf 13355901063)) (node (lf 1026915284316102788) (lf 16443547861) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4161159190) (lf 3293535) (lf 4161159190) (lf 4161159190)) (lf 184723389874192)) (node (node (lf 10403094675) (lf 9076870068535266164902) (lf 10403094675) (lf 10403094675)) (node (lf 8560118009301034107016) (lf 68727664902204) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8389107771) (lf 1572928) (lf 8389107771) (lf 8389107771)) (lf 9003002018649834406036)) (node (node (lf 2147663892) (lf 15638012073) (lf 2147663892) (lf 2147663892)) (node (lf 16040452263) (lf 16980582625) (lf 16040452263) (lf 16040452263)) (node (lf 17114325179) (lf 126457259802696) (lf 17114325179) (lf 17114325179)) (lf 136904298930391)) (node (node (lf 6510092321) (lf 2023669) (lf 6510092321) (lf 6510092321)) (node (lf 483379) (lf 3309861) (lf 483379) (lf 483379)) (lf 127008023044231) (lf 139103322218709))) (node (node (node (lf 4899282953) (lf 59380608049188) (lf 4899282953) (lf 4899282953)) (node (lf 6912598055) (lf 17114783975) (lf 6912598055) (lf 6912598055)) (node (lf 136352328261800) (lf 3195245) (lf 136352328261800) (lf 136352328261800)) (lf 14027432137)) (node (node (lf 7748434236364146507923) (lf 66527500754985) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 2089087) (lf 3288703013) (lf 3288703013)) (node (lf 68723839311917) (lf 138551351017536) (lf 68723839311917) (lf 68723839311917)) (lf 712726)) (node (node (lf 18925174811) (lf 16980484325) (lf 18925174811) (lf 18925174811)) (node (lf 35737416605737) (lf 2040033) (lf 35737416605737) (lf 35737416605737)) (node (lf 35738289045536) (lf 138552693194836) (lf 35738289045536) (lf 35738289045536)) (lf 14832853147)) (node (node (lf 15101075617) (lf 2023651) (lf 15101075617) (lf 15101075617)) (node (lf 32988906012708) (lf 3260715) (lf 32988906012708) (lf 32988906012708)) (lf 6979919880) (lf 192422991355990)))) (node (node (node (node (lf 1204359) (lf 17114587351) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 1859795) (lf 55528894341157) (lf 55528894341157)) (node (lf 9002857884217955877012) (lf 3178833) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8560262142083443753096)) (node (node (lf 18119524367) (lf 9003074085041038983332) (lf 18119524367) (lf 18119524367)) (node (lf 22542605918217) (lf 8523849851) (lf 22542605918217) (lf 22542605918217)) (node (lf 12685107355) (lf 3342703) (lf 12685107355) (lf 12685107355)) (lf 14430134419)) (node (node (lf 117110136283283) (lf 66527500509225) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315365933) (lf 17114833089) (lf 7315365933) (lf 7315365933)) (node (lf 139101174472885) (lf 1835104) (lf 139101174472885) (lf 139101174472885)) (lf 9076770979996205891734)) (node (node (lf 414348759649124364) (lf 17114718439) (lf 414348759649124364) (lf 414348759649124364)) (node (lf 11215908654132681342992) (lf 3350935) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 125908377182341) (lf 138553901154406) (lf 125908377182341) (lf 125908377182341)) (lf 1810525))) (node (node (node (lf 13221666949) (lf 53332488618016) (lf 13221666949) (lf 13221666949)) (node (lf 125906229469349) (lf 16712114357) (lf 125906229469349) (lf 125906229469349)) (node (lf 3422871575) (lf 3342673) (lf 3422871575) (lf 3422871575)) (lf 8781650092566125265038)) (node (node (lf 44533509398541) (lf 7382818854) (lf 44533509398541) (lf 44533509398541)) (node (lf 6789194545579406164104) (lf 17114816699) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1548349) (lf 1179664) (lf 1548349) (lf 1548349)) (lf 6174711828)) (node (node (lf 712727) (lf 15638257833) (lf 712727) (lf 712727)) (node (lf 7449485359) (lf 2089153) (lf 7449485359) (lf 7449485359)) (node (lf 8523358271) (lf 2064508) (lf 8523358271) (lf 8523358271)) (lf 119311441764553)) (node (node (lf 1318945) (lf 1071986469257216176) (lf 1318945) (lf 1318945)) (node (lf 11879653521) (lf 3211535) (lf 11879653521) (lf 11879653521)) (lf 118210990497927) (lf 8389369941))) (node (node (node (lf 1122313) (lf 59380608049188) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 16443547829) (lf 1368103) (lf 1368103)) (node (lf 4161060886) (lf 3318163) (lf 4161060886) (lf 4161060886)) (lf 184724396580880)) (node (node (lf 10403111059) (lf 1908841) (lf 10403111059) (lf 10403111059)) (node (lf 163831125229612) (lf 68727664771132) (lf 163831125229612) (lf 163831125229612)) (node (lf 4362575925) (lf 109964048269376) (lf 4362575925) (lf 4362575925)) (lf 9002984002601856041108)) (node (node (lf 2147663880) (lf 1941613) (lf 2147663880) (lf 2147663880)) (node (lf 1450033) (lf 2072801) (lf 1450033) (lf 1450033)) (node (lf 1144019871287689390) (lf 138551887888456) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 136903762043081)) (node (node (lf 6510092321) (lf 2007267) (lf 6510092321) (lf 6510092321)) (node (lf 12550840499) (lf 3326245) (lf 12550840499) (lf 12550840499)) (lf 1646665) (lf 139103053717709))) (node (node (node (lf 92918464454791) (lf 9003074085041039229124) (lf 92918464454791) (lf 92918464454791)) (node (lf 127004935774343) (lf 17114783959) (lf 127004935774343) (lf 127004935774343)) (node (lf 1531963) (lf 3342701) (lf 1531963) (lf 1531963)) (lf 15101206729)) (node (node (lf 1220629) (lf 57731273269289) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 69827176546366) (lf 4094042157) (lf 4094042157)) (node (lf 8389140541) (lf 139650862661696) (lf 8389140541) (lf 8389140541)) (lf 6308945942)) (node (node (lf 12550627475) (lf 16980484301) (lf 12550627475) (lf 12550627475)) (node (lf 26941055115281) (lf 2040001) (lf 26941055115281) (lf 26941055115281)) (node (lf 35738154827808) (lf 139652204838996) (lf 35738154827808) (lf 35738154827808)) (lf 14967070875)) (node (node (lf 123158188531856) (lf 2023635) (lf 123158188531856) (lf 123158188531856)) (node (lf 32988906012692) (lf 3309867) (lf 32988906012692) (lf 32988906012692)) (lf 57179973951496) (lf 140202833862871)))) (node (node (node (node (lf 9798992004) (lf 1843297) (lf 9798992004) (lf 9798992004)) (node (lf 1315079681447624741) (lf 1728691) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9002857885867424645268) (lf 3211601) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14631420108)) (node (node (lf 18119770127) (lf 7382827111) (lf 18119770127) (lf 18119770127)) (node (lf 468400752277372964) (lf 8389615675) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 12819325083) (lf 3187075) (lf 12819325083) (lf 12819325083)) (lf 753749)) (node (node (lf 117110136283269) (lf 15638257893) (lf 117110136283269) (lf 117110136283269)) (node (lf 1433647) (lf 2089209) (lf 1433647) (lf 1433647)) (node (lf 1564735) (lf 1867876) (lf 1564735) (lf 1564735)) (lf 9076798002144061472918)) (node (node (lf 414364153214615564) (lf 16040911055) (lf 414364153214615564) (lf 414364153214615564)) (node (lf 11879702697) (lf 3178765) (lf 11879702697) (lf 11879702697)) (lf 118211393167559) (lf 68725987057749))) (node (node (node (lf 13221798021) (lf 8302034753247350751392) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 16980549845) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228177943) (lf 3162463) (lf 4228177943) (lf 4228177943)) (lf 1712209)) (node (node (lf 1771031555610981269512) (lf 9076870068535266394310) (lf 1771031555610981269512) (lf 1771031555610981269512)) (node (lf 8560118009301034123428) (lf 1144052860663316666) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4362575931) (lf 1376296) (lf 4362575931) (lf 4362575931)) (lf 121510599237829)) (node (node (lf 14429642899) (lf 15638241481) (lf 14429642899) (lf 14429642899)) (node (lf 7449468967) (lf 17114603713) (lf 7449468967) (lf 7449468967)) (node (lf 8523341883) (lf 2080894) (lf 8523341883) (lf 8523341883)) (lf 136903762043093)) (node (node (lf 532513) (lf 1007667) (lf 532513) (lf 532513)) (node (lf 1466419) (lf 3277083) (lf 1466419) (lf 1466419)) (lf 127008023109831) (lf 139103053766869))) (node (node (node (lf 2751602697) (lf 6980149284) (lf 2751602697) (lf 2751602697)) (node (lf 3154452519) (lf 16443416757) (lf 3154452519) (lf 3154452519)) (node (lf 106115288703145) (lf 3342687) (lf 106115288703145) (lf 106115288703145)) (lf 14027448521)) (node (node (lf 12013756563) (lf 66527500755045) (lf 12013756563) (lf 12013756563)) (node (lf 1532079) (lf 68726725247036) (lf 1532079) (lf 1532079)) (node (lf 68723839311925) (lf 116561118134336) (lf 68723839311925) (lf 68723839311925)) (lf 9003002017000365523092)) (node (node (lf 2147647496) (lf 68726792429613) (lf 2147647496) (lf 2147647496)) (node (lf 35737416622121) (lf 2072769) (lf 35737416622121) (lf 35737416622121)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (lf 123709622493385)) (node (node (lf 12953329809) (lf 2007219) (lf 12953329809) (lf 12953329809)) (node (lf 12148170899) (lf 3162411) (lf 12148170899) (lf 12148170899)) (lf 6979977289) (lf 1135030266232520908))) (node (node (node (lf 110512261111943) (lf 9003074085041039229092) (lf 110512261111943) (lf 110512261111943)) (node (lf 95668787273862) (lf 16577781975) (lf 95668787273862) (lf 95668787273862)) (node (lf 4228358203) (lf 3162479) (lf 4228358203) (lf 4228358203)) (lf 15101206673)) (node (node (lf 434197) (lf 66527500738633) (lf 434197) (lf 434197)) (node (lf 3288702989) (lf 69827176415294) (lf 3288702989) (lf 3288702989)) (node (lf 8389107765) (lf 1638472) (lf 8389107765) (lf 8389107765)) (lf 9076798002144061571270)) (node (node (lf 14698111123) (lf 1957999) (lf 14698111123) (lf 14698111123)) (node (lf 35737416605713) (lf 16711950529) (lf 35737416605713) (lf 35737416605713)) (node (lf 117111747322053) (lf 138552827412566) (lf 117111747322053) (lf 117111747322053)) (lf 14698569883)) (node (node (lf 1351717) (lf 2023603) (lf 1351717) (lf 1351717)) (node (lf 6936804533563976614036) (lf 3326251) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 8560262142083443769540) (lf 15101321431)))) (node (node (node (node (lf 11074084997) (lf 53332622934048) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 9224480056518695862450) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228276263) (lf 3260753) (lf 4228276263) (lf 4228276263)) (lf 14027432133)) (node (node (lf 9731956871) (lf 60480119693350) (lf 9731956871) (lf 9731956871)) (node (lf 468400752277372936) (lf 1702429936701104186) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 12550824091) (lf 3219847) (lf 12550824091) (lf 12550824091)) (lf 6174711828)) (node (node (lf 98966046916740) (lf 128108608659657) (lf 98966046916740) (lf 98966046916740)) (node (lf 3288719399) (lf 17114800353) (lf 3288719399) (lf 3288719399)) (node (lf 4362592315) (lf 1884262) (lf 4362592315) (lf 4362592315)) (lf 9076798001593970114710)) (node (node (lf 999887088542466190) (lf 1958125) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 11879686313) (lf 3326221) (lf 11879686313) (lf 11879686313)) (lf 127007486189767) (lf 6510321749))) (node (node (node (lf 13355786375) (lf 15504023779) (lf 13355786375) (lf 13355786375)) (node (lf 125906229436549) (lf 16980549813) (lf 125906229436549) (lf 125906229436549)) (node (lf 4161159206) (lf 3211615) (lf 4161159206) (lf 4161159206)) (lf 53331750363153)) (node (node (lf 7674638256168252850312) (lf 9076843046387410583718) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8560081976655523119240) (lf 2072701) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 68723839311931) (lf 1474612) (lf 68723839311931) (lf 68723839311931)) (lf 9003002018649834406084)) (node (node (lf 14429642887) (lf 15638241449) (lf 14429642887) (lf 14429642887)) (node (lf 4058562945784431820814) (lf 2072825) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 8523341871) (lf 117661166649416) (lf 8523341871) (lf 8523341871)) (lf 123709622509769)) (node (node (lf 794657) (lf 999474) (lf 794657) (lf 794657)) (node (lf 434227) (lf 3178789) (lf 434227) (lf 434227)) (lf 118211393151111) (lf 123709890928845))) (node (node (node (lf 4899086345) (lf 7248584740) (lf 4899086345) (lf 4899086345)) (node (lf 6912548903) (lf 16712130775) (lf 6912548903) (lf 6912548903)) (node (lf 136352328261812) (lf 3178861) (lf 136352328261812) (lf 136352328261812)) (lf 14027448465)) (node (node (lf 14161240211) (lf 66527500755017) (lf 14161240211) (lf 14161240211)) (node (lf 12483674284) (lf 9335178535360133824700) (lf 12483674284) (lf 12483674284)) (node (lf 4362575917) (lf 117660629778496) (lf 4362575917) (lf 4362575917)) (lf 1761367)) (node (node (lf 1269787) (lf 200119438647340) (lf 1269787) (lf 1269787)) (node (lf 26941189333009) (lf 16980385985) (lf 26941189333009) (lf 26941189333009)) (node (lf 35738289143840) (lf 125358553464916) (lf 35738289143840) (lf 35738289143840)) (lf 14967087323)) (node (node (lf 15100813457) (lf 2056439) (lf 15100813457) (lf 15100813457)) (node (lf 1482805) (lf 3195179) (lf 1482805) (lf 1482805)) (lf 5369307144) (lf 1826911))) (node (node (node (lf 110512261111941) (lf 8707908163813707907236) (lf 110512261111941) (lf 110512261111941)) (node (lf 1384489) (lf 2039929) (lf 1384489) (lf 1384489)) (node (lf 4094124083) (lf 3211631) (lf 4094124083) (lf 4094124083)) (lf 14430150867)) (node (node (lf 696341) (lf 66527500738601) (lf 696341) (lf 696341)) (node (lf 7315267629) (lf 9408965512754617893054) (lf 7315267629) (lf 7315267629)) (node (lf 8389107757) (lf 1736788) (lf 8389107757) (lf 8389107757)) (lf 8191327264458147414166)) (node (node (lf 119859250946194) (lf 201219084509286) (lf 119859250946194) (lf 119859250946194)) (node (lf 35737416572945) (lf 1843393) (lf 35737416572945) (lf 35737416572945)) (node (lf 125908377215173) (lf 139652339056726) (lf 125908377215173) (lf 125908377215173)) (lf 16846119067)) (node (node (lf 55528357437477) (lf 2056403) (lf 55528357437477) (lf 55528357437477)) (node (lf 9002857885867424759956) (lf 3178801) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8560262138234951729288) (lf 14967070935)))))
set_option maxRecDepth 65536 in
private def p284776 : Prog := (q (q (q (q (q (q (q (q (w 0x3f607e82750209 0x88a082c2a30579 0x44210fc21f04e6 0x702111c2bd04da) (w 0x9ec0e242738536 0x5840d941bf837e 0xf407d4275808a 0xbda13dc133007b)) (q (w 0x5a40e142bd864e 0xd9e0ae81ae86cb 0xa6c101816b0389 0xda60b581be838b) (w 0xbf21b5c0430009 0x602171c0b305c6 0x70a0c3c17f030e 0x3a405842fd82d6))) (q (q (w 0xbec059436d8116 0xdbe0c4818485f7 0x59e0b68167069d 0x5b6077813301f5) (w 0x3ea1a7c04506d5 0xa8c15940fb81de 0xdc619282f486d7 0xb92110c15f0441)) (q (w 0xb9601080b306e2 0x1a4033812502a5 0x79c02081a680cf 0x1a6136810e8083) (w 0x6ea092c2ab016d 0x9040bc41538096 0x4ac15941bb8032 0xaae0c7820a8483)))) (q (q (q (w 0x6ae01f81e50355 0xd2a1b8c0ed0205 0x79c0d34373859e 0x12e02581b886eb) (w 0x81a0dcc03f06e9 0x1bc10341e783ce 0x2cc15e830e86eb 0x2dc0a882be857b)) (q (w 0x49c1434125824a 0x94c15a41298252 0xc3e0f582b282a3 0x69e01f81eb034d) (w 0x8ba0f5c2a3061d 0xc3e1078245053a 0x9ca013c027005d 0x57c048402f83f6))) (q (q (w 0x7ee09d83528123 0x8820e2c04f0389 0xbd405942218522 0xbde17b80b285eb) (w 0xa9a059c2f90165 0xc9417442a78652 0xbe6192830c85d3 0xbd2186c3250639)) (q (w 0xc9c18c42f5864a 0xbde19382f68633 0x2ca183c321060d 0xc4c18440b38642) (w 0xc4618983108613 0xb9a179c30105e5 0x57c0c142e78602 0x402180c19b049a))))) (q (q (q (q (w 0x72c0d943138112 0xc8601f8054863b 0xc96029810d014d 0x8a2193c04d0071) (w 0x1241114329812e 0x5a40de81c303ee 0x7cc1b34223853a 0xdde02281b086cf)) (q (w 0xda21bcc0490381 0x13c17e4369809e 0xdee078826e85fb 0x4c41bec2a50565) (w 0x9d614a82748263 0xdfe026804f0009 0xaee06480cb0575 0x3f21c0c03b00a9))) (q (q (w 0x1a415d43838232 0xbfa034c0c9018e 0x38e07182ff85ea 0x6f2087c14d021d) (w 0x95a0a6c29d02d2 0x3c40874385817e 0xc5c10a82f50142 0x842050c21104ae)) (q (w 0x6441828319070a 0x67c0e581c0821f 0x43e0b9810e862f 0x43c06d80d70141) (w 0x12414d831681b7 0x37c02983350676 0xb5406d810f002a 0x81c0fb820b034a)))) (q (q (q (w 0x1f41b840db80de 0x36c0dd833c81bf 0x31c08940db8696 0x47c13740c98192) (w 0xdac15d80bb01c6 0x55417040e38546 0x37a087c2b9055e 0xcfc10a826f052a)) (q (w 0x38c00a80550076 0xdac09581a5021e 0xad206fc2050546 0x43e12a80e38176) (w 0xd32089c12f06f9 0x4be198811f8596 0xbec18481bb0321 0x4bc06a81130416))) (q (q (w 0x7e2097c06f021e 0x35c09882fb0622 0x43c03780df025e 0x1f41c140d781b6) (w 0x35e06b837481b7 0x31e06580c7044d 0x32e1a582d50661 0x37e1c282e30635)) (q (w 0x32c06a80d90141 0x35614a83588143 0xd2c06cc2c10699 0x64410440a18142) (w 0x34002410f83f2 0x4be0c7817a801b 0xd1406b81e90141 0x35e05f80e28143)))))) (q (q (q (q (q (w 0x862071c263057d 0x43a061c07f0186 0xbd41718303062a 0x52c00c80150186) (w 0x56408e83250292 0x352061c0a102b6 0x1d401340d5851e 0x30c0f480ca804f)) (q (w 0x2a401d80da80eb 0x1bc03a40c380aa 0x6c40e5833c80eb 0x7dc0df40db833e) (w 0x5ac02882070092 0x30e04f80c2821f 0x43a0b9c13b02b5 0x10c19e80050396))) (q (q (w 0xcfc06d803b008a 0x14a022c0750376 0xa5419f40db86f2 0x940164045808a) (w 0xb603a81a4804b 0xcc2022c06f008a 0xc2a087c0a102e6 0x86010819105ce)) (q (w 0x16417683070321 0xe0c01d802100c6 0x5409b821500fa 0x564095811d0186) (w 0x86105809f02b6 0x9d40b2837f037d 0x7cc0f681cb030a 0xcd41998339033e)))) (q (q (q (w 0x28410381f70042 0x6ec0878075008a 0x1161b581f88043 0x7e202cc0950149) (w 0x4c417b8207029e 0x18e1038045027e 0xd1c0cf81cb0445 0x33c12f833f067a)) (q (w 0x164051822900c6 0x114098813f05ee 0xba417c830d0046 0x540c883050606) (w 0x47a011c20b040e 0x25417b404586d6 0x64404a802480b3 0x18402c82eb060a))) (q (q (w 0x29c03f8131008a 0x82c01180550152 0xc1418c82568047 0x84410a819100fe) (w 0xc5c19e4025802a 0x40c13e8059867e 0xec029804901aa 0x186054807d00aa)) (q (w 0xc5c04b829d06c5 0x1840a1835906a6 0x9402980a70092 0x82c103802303ee) (w 0x1d405080210376 0x6cc0c481f48043 0x1bc01680208047 0x8fc1a24021868a))))) (q (q (q (q (w 0x81a010c3410042 0x841a4402583d2 0x2fc05c82128043 0x72c0cf814c805b) (w 0x9240b4818080c3 0x1d600c833c80c7 0x36a03fc14b0209 0x25614b819f039a)) (q (w 0x25e0d8836f0365 0x2860f4813b0565 0x1d40108095067d 0x9940b38230812b) (w 0x1d419080948147 0x25e1c08096812b 0x29610181bb06a9 0x29e0cf81cd0361))) (q (q (w 0x29605282c506c1 0xd4c050c2a30141 0x29401081bb059e 0x73404b40a58042) (w 0x25e0ff8201033e 0x8414580a506ae 0xa2c04b8334814b 0x25403a8021014a)) (q (w 0x25e101834c812b 0xb6c03a83210129 0x61203ac06f0042 0x67c13a409582ca) (w 0x2a61628020814b 0x70c0ed815d0129 0x13401c81b3062e 0xe60cf80f50086)))) (q (q (q (w 0x12021c04d0009 0xbf4052828b0072 0xe614b81d3033e 0x8bc11680d10139) (w 0xd64050835a809b 0xe416781b9066a 0xe601080750152 0x1d60c0800902f9)) (q (w 0xe601082db0071 0x2a41af80a1066d 0xb3c1ae40958072 0xb6c01c8021012a) (w 0x5c09740218042 0xb409c815a8073 0x5240638158805b 0x2760d2833e812b))) (q (q (w 0x9ac07380e50249 0x892061c2630153 0x254171832304c2 0x382063c02d0226) (w 0x92c06140cf85fe 0x346010832c8187 0x63405482530421 0x2a60fb824b04c6)) (q (w 0xd1c0fc80950579 0x3560ba833c812b 0xae401680a90129 0x44c10582070536) (w 0x2560a880c2805b 0x8f411a81fb06a2 0x81c0c681f7005a 0x7a41a2829b0416))))))) (q (q (q (q (q (q (w 0x81417080d10692 0xa6c09d8094805b 0xd1c11a80c6812b 0xae410381f7012a) (w 0x10a04ac20b031a 0x29418b81bd02d6 0x7dc14d819f0396 0xd5a021c1e9040e)) (q (w 0x7a404a80430356 0xb84068802d0692 0xb60378331040a 0xda2021c12300bd) (w 0x584048409583ee 0x7540af81ae8123 0x4e406b815a8153 0x31e00b832a8187))) (q (q (w 0x3460c6819d02ee 0x6a2063c0c700a5 0xa8c1a540d7807e 0x36e16682d7069a) (w 0x6c2070c14b0699 0xa24087c1af0016 0xfc0378050823b 0xd3409d81ea823f)) (q (w 0xb74163834b0662 0x12408f834305a2 0xcc002811d067e 0x76414b81db0382) (w 0x6e419f411d83ba 0x7440e68343024b 0x1cc028411d823a 0x4be0d4833e80a3)))) (q (q (q (w 0xcfa098c04b0681 0x474098413f8356 0x53609d836a823b 0x53e16582a30699) (w 0xd120a8c0db04dd 0x8f4009832d06da 0x5d40bb82330486 0x5960e4813082c3)) (q (w 0xcfc1a782950362 0x59e0ec81dd01ae 0x6bc018800b008d 0x2e0ec81dd0362) (w 0x59c19780ef02a1 0x53c0aa80ca808f 0x40a0a8c0ef04de 0x17400681e90482))) (q (q (w 0x6d40a7826f01da 0x6ac19f834f052a 0xcbc06581d903ba 0x11c1a1815502a2) (w 0xcfc020832e801b 0x1061a5828d051e 0xcba023c1cb0261 0x53e01d834f02da)) (q (w 0x51c05c80b3054d 0x3e40ad81490296 0x3bc099807102ae 0xb0407081568167) (w 0x842070c2b70256 0x9641a28133847a 0x11c19e416784a6 0x3840a781670362))))) (q (q (q (q (w 0x77c0208071024a 0x1061a581d903ba 0x1041a182d30695 0x4960cd833c8083) (w 0xcc408e80410691 0xb241a64041801a 0x104077826f0546 0x53e0d3833e823b)) (q (w 0x10408e832f052a 0x5941bb800a823b 0x7640ee81a7067e 0x174002811d0082) (w 0x17611b80d48017 0x524015c02b05c9 0x44c061815702b6 0x7a409d820b00ca))) (q (q (w 0x2c089c34300e2 0x15c00683310082 0x30c015815a8017 0x1c409d820b00ca) (w 0xa64071400d83d2 0xd34130822b068e 0xae06e82e30646 0xdea020c23f0429)) (q (w 0x3bc13740718242 0x37605d80de8187 0xd32071c0410659 0x90c0bc411d84e6) (w 0x20604080408243 0xa740b4820f0099 0x8fc19e8347068a 0xcb411982430472)))) (q (q (q (w 0x5ce14e836482db 0x5d6045811501f9 0x17a00cc0190241 0x2c08180f301ea) (w 0x38a090c143051e 0x1f40bbc0050112 0x3fc08a80e282f7 0xa3c1a2817b006a)) (q (w 0x6ca071c07d0286 0x91c026417b82be 0xd1c107829d02d2 0xd0419e816d0652) (w 0x5d4196804b0032 0x1360a1812101c6 0xcf40e580910365 0x12c00c833f0682))) (q (q (w 0xab2071c32d0356 0xa741438129059a 0x5b41948347041e 0x4c4090c32d0016) (w 0xdc01a80e30686 0x23c046808b000a 0x23e026834b0526 0xb7c1a181e90089)) (q (w 0x11608a80ff0256 0xcfc0d582df0685 0x1041968045052a 0xd140bb8345006a) (w 0x1341a5807d011e 0x5a40cd80748083 0xcf41248343039e 0x6ec1a08021068e)))))) (q (q (q (q (q (w 0xcb411f804b0652 0x1402180fd022a 0x9440564045868a 0xcb404980e9022a) (w 0xd1411a83290452 0x23e09f834280eb 0xd1c0b981cf0396 0xd1a03ac34b00ea)) (q (w 0x92c04980e38452 0x3a408a80b10156 0x6ec0bc832d0026 0x4c2055c345047a) (w 0xcc055833d00ea 0x40a022c045006e 0x1d614281a30086 0x10c08180f300bd))) (q (q (w 0x13402080450526 0x57c18e40438016 0x6ac00c833f067a 0x45419681210686) (w 0x1d402180350202 0x10402282930696 0x106098800b009a 0x10401d834f025d)) (q (w 0x1040a8832e8083 0x10e06881248083 0x341a682c90685 0x46c0ab81490296) (w 0x402f806d0276 0x104198800b00ae 0x59408e40018696 0x69c0ab833f0296)))) (q (q (q (w 0xd040fe806d0276 0x44c01980370096 0xcc402b8001000a 0x372000c34b0082) (w 0x5640ab821700e2 0x22c05b8345018a 0xce06b833e801b 0x21c00640378392)) (q (w 0x3fc081811900fa 0xcc414f81570256 0x340a580d8801b 0xcc4036828f055e) (w 0x4020805b001b 0x9ea018c0350062 0xc401ac32f01de 0x43a018c0410662))) (q (q (w 0x67c098404582ca 0x1414681f1008a 0x40c0448118808b 0xdc1a0404d81fe) (w 0x11401940378096 0x132022c0310002 0x48c01a804d869e 0xa7c005805f024e)) (q (w 0x6e419f828d0662 0xc400280450686 0xd22000c0010082 0xf2018c001059e) (w 0x6ca01ac0ef027a 0x734011403d8312 0x8e144819f014e 0x4c201ec03d0361))))) (q (q (q (q (w 0xd4197834f0046 0x41a4800b0696 0x8ec194400b8062 0xd2c005808e8047) (w 0x5a41a0400b8062 0xd616c83488063 0xd02000c00b0002 0x2e0fb815303fa)) (q (w 0x460de80110381 0x10614b819f039a 0xb641a181e50139 0xb3c1a58041067e) (w 0x7dc03f80968083 0xcc2020c041008b 0x41b9804105b6 0x1dc06340418262))) (q (q (w 0xa440bd405b80d6 0x78c04a820680eb 0x1fe0e5819f0362 0xa3400880450695) (w 0x67c0e5807f04e2 0x47c19f407f80e6 0x12c1a0800100fe 0xaf203fc0510076)) (q (w 0x81c03281f9017a 0xd2c0f4813b02b6 0x52c0a4834d0582 0x33a032c073028e) (w 0x44406480bb01e2 0x5c032815902ae 0x14c03f833d0032 0x1041a4804b00ae)))) (q (q (q (w 0xa341b3405780e6 0x5f2032c19f0396 0x8a40cc815d0466 0x76c1008347030a) (w 0x13c1b4810702e6 0x67c0e582a304de 0x35c165833f069a 0x1fe198816b0196)) (q (w 0x63c195801b004d 0xcbc08a8161031a 0xd34151826f01de 0xcb406580e90596) (w 0x1fc19e801b8032 0xcc2013c3310692 0x254082401b8036 0x1fc0e2834c80ff))) (q (q (w 0x32c0d5833f0396 0x15c013801b067a 0xd2402583410002 0x42413740278082) (w 0x1941a582a300fe 0xda40ed8201030a 0xcf401980578396 0x6ac02c40658036)) (q (w 0x25c161829b0696 0xcc400d8065069a 0x77c02f40658092 0x9a40c5407f8552) (w 0x6b413c81970436 0x19c0df81c700f6 0x61405a816f0052 0x3840ec81f300be)))))))) (q (q (q (q (q (q (w 0xa340cf804904b2 0x1cc0dc833f00fe 0x55410282b905c2 0x12c1a0802700ca) (w 0x400180410692 0xcf406f81328053 0x1a402b813700e2 0xa41a2815902ae)) (q (w 0xae40a582e1055e 0x1940398155040a 0xd240258341004e 0x6e419f80010082) (w 0xa9409c82f68053 0x9841378157063e 0x894085810d0132 0xb0411b834b0452))) (q (q (w 0x1640e38171068e 0x67c014834d0536 0x1cc02481b9067e 0x12c1a0802700ca) (w 0xa600080410692 0x7cc146807f01c1 0xcfa001c25b0006 0x614170800303ce)) (q (w 0x7dc0ed82010406 0x1940aa80730052 0x1041a48001004e 0xe0258341040a) (w 0x6ba010c04b0041 0x12c1a0819f0396 0x42013c20703c6 0xd0a014c27704fe)))) (q (q (q (w 0x55a02bc00305a6 0xd340a5813b00da 0xd0401b80110536 0xd2c0ee81db0096) (w 0x17e0fe836880b3 0x634085805b0419 0x9bc06a822903de 0xa8c1a38237030a)) (q (w 0xd3414e833d02de 0xbc0088369037e 0x13c0fe819f0392 0x63402e8346805f) (w 0xcf40df820d02e2 0x5c404d830e80b7 0x53a02ec237068e 0x1640258341005e))) (q (q (w 0xd2c00183430002 0xbe020834900ae 0x4c202cc1ef0309 0x4001834300be) (w 0xcfc0ec805880bf 0x6fc0d3805b02de 0x12c1a0804f03fa 0xbc198805f00f2)) (q (w 0xc1a180570696 0xdc02083490002 0x12000c0030686 0x1c0be81a1001e) (w 0xc040af80a90442 0xe00c833d0336 0xcac01f801500a9 0xc19f806b00ee))))) (q (q (q (q (w 0x67c1c081b08007 0xcac00b804b0682 0x1e19e806b00ee 0xd2c0d3833f0442) (w 0xcb4045821d04b2 0xe14980370006 0x10c005c00b0419 0xe01b8003001f)) (q (w 0x35c19f80a9000d 0xdc0018283001e 0x6419e40038526 0xcf4011832c800f) (w 0x914126824f068e 0x2da001c003001f 0x39c07282f50236 0x334042826b05de))) (q (q (w 0x8a412980c104ba 0x94410a8211044a 0xd1c11a8329065a 0x3dc025834100c6) (w 0x6840d840158336 0x140198295069e 0x54004801d0047 0x2601b8003068a)) (q (w 0x1241a0819f02e5 0x35c029804b067e 0xcb411f8329068e 0xd1400a80130012) (w 0x66c005806b0006 0x12c0184009806e 0xca41a3824902fa 0x2e0cd832d047e)))) (q (q (q (w 0x60c00e801f0045 0x66c004800b04a2 0x260018345006e 0xbc418480170325) (w 0x1c042400b840a 0x3540bc80c10016 0xcf411e82150422 0x3dc00183450012)) (q (w 0xd2c0a6834c8007 0x1e0f182d30592 0xc00382df0661 0x36c13d83308007) (w 0xc19780c301de 0x2841a64003806a 0xb3c16283310696 0x1e001834305b6))) (q (q (w 0x1bc00180250685 0x26001834303ee 0x6c19e804706d1 0x1c1a480030686) (w 0x5602380a48017 0x6419681150625 0xc9c0028015067a 0x3b414a800b069e)) (q (w 0x24061826f065e 0x67c165834d0546 0xcc4065804b0682 0xcfc00383490002) (w 0x2fc067400981ae 0x5c160834b0562 0x4240a58053069a 0x4ac0ab815b0292)))))) (q (q (q (q (q (w 0x3b413680f1009a 0xcfc14a807302aa 0xd0c004801901ae 0x2e00383490006) (w 0x99c1348163043d 0xa6c0a282bf005a 0xa84151834d02ae 0x554157804504de)) (q (w 0xcb404481b700e6 0xcfc00a833d0032 0xc1a1800901ae 0x3200bc0070692) (w 0x4ac00b834b0282 0xd3c14a8155009a 0x5419e800b0012 0x1c1a480d7067e))) (q (q (w 0x4b403480ce801b 0x52c0ab81590176 0xc1a1800900e6 0x3840f182ab01b2) (w 0xcfc14a807302ce 0xd0c004801901ae 0xa0400383490006 0xd2c09d80168037)) (q (w 0xcf4005800d0036 0x2406b833f002a 0x1407a83268017 0x67c000834f0016) (w 0x612002c0d7067e 0x6c401e80a303ae 0x11c14e80610136 0x8f411a833d068e)))) (q (q (q (w 0x22c1a282150466 0x6dc14a80070692 0x1d2005c07d033e 0x8400c833d008e) (w 0x1c1a4800b065a 0xcfc0cf80030686 0x5fa005c00501ae 0xcf4048804702d6)) (q (w 0x8400c800f011a 0xd2406b833f065a 0x140018343000e 0xd1c0238172801b) (w 0x85411e8235067a 0x4c006808b068a 0xec02880550092 0x1c1a4807d0016))) (q (q (w 0xc1a1800900e6 0x2e06b833f033e 0x78c0fb802903c1 0x6541058209030a) (w 0x740c38181031a 0x4023816b04a2 0x60cf80030686 0xc6c12b82af0059)) (q (w 0x854060808505e6 0xd0c1a2823d0422 0x55400383490006 0x27c0db80f70012) (w 0x26c071400d867a 0xcac07580af0126 0x1740bc80390026 0x419e800d001e))))) (q (q (q (q (w 0x1c1a480d7067e 0xc1a1800900e6 0x42000c00b000a 0x884013827903ee) (w 0x3c19e804702be 0x419680210032 0x1cc00383490016 0xa5400183430012)) (q (w 0x1406b833f033e 0xabc05940018262 0xaa002c0030686 0x2e405680cf0126) (w 0x5140a480d300fa 0x1140ab815b01f2 0xd2c09a82a3054a 0x45c039800f000a))) (q (q (w 0xd0406182a102aa 0x2400183430096 0x1c000832f01de 0x24c056400b813e) (w 0x33c15f802b04d2 0x34c03e80830536 0x3e41a681450292 0xa94022815702b6)) (q (w 0xa8407781350546 0x2c1a280b3013e 0x30c0aa811700e6 0xc1a1804b0682) (w 0x1c000832f0012 0x4d401d80fa8007 0x140e5834b00ea 0x20400c8345067a)))) (w 0xd040cf8003065a 0x419780c30096 0xd2406b833f0012 0xe)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok284776 : (runProg 5 (evenMask 217) (s284776,get4 s284776 0) p284776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h15 h27 h28 h33 h44 h58 h59 h64 h76 h78 h79 h91 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u21 := Z1042
  have u85 := Z1043
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u14 := (R (R u33 Z3947 33) u78 78)
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s284776 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u79 Z2426 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,(R u121 Z2941 121),Z898,Z898⟩,⟨Z1338,Z3613,Z1338,Z1338⟩,Z1869⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),Z2591,(R (R (R Z270 u2 2) u5 5) u38 38),(R (R (R Z270 u2 2) u5 5) u38 38)⟩,⟨Z990,Z3105,Z990,Z990⟩,⟨(R u21 Z1456 21),Z3823,(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R u121 Z2100 121)⟩,⟨⟨(R u14 Z478 14),Z2663,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u21 Z1083 21),(R u128 (R u120 Z3292 120) 128),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1533,(R u33 Z4083 33),Z1533,Z1533⟩,Z2219⟩,⟨⟨(R u14 Z688 14),(R (R (R Z2830 u39 39) u53 53) u56 56),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1205 u56 56),(R u128 Z3313 128),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1753,Z4147,Z1753,Z1753⟩,Z2325⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z923,(R u121 Z2975 121),Z923,Z923⟩,⟨(R u27 Z1353 27),Z3694,(R u27 Z1353 27),(R u27 Z1353 27)⟩,(R u101 Z1936 101)⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u121 Z3138 121),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u85 Z1493 85),Z3870,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨Z512,(R u120 Z2679 120),Z512,Z512⟩,⟨(R u21 Z1131 21),(R u128 (R u120 Z3298 120) 128),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u27 Z1558 27),(R u33 Z4097 33),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2250⟩,⟨⟨(R u79 Z775 79),(R u128 (R u120 Z2890 120) 128),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u120 Z1226 120),Z3382,(R u120 Z1226 120),(R u120 Z1226 120)⟩,Z1799,(R u14 Z2345 14)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z932 u81 81),(R u121 Z2980 121),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z3755,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,(R (R (R Z2034 u38 38) u39 39) u56 56)⟩,⟨⟨(R u65 Z437 65),Z2645,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1041,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1041,Z1041⟩,⟨(R u14 Z1510 14),(R u33 Z4065 33),(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2166⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u120 Z2692 120),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1168 85),(R u128 Z3302 128),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u79 Z1595 79),Z4107,(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2255⟩,⟨⟨(R u14 Z793 14),(R u121 Z2930 121),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3495,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z1811,Z2367⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z2567 u34 34) u58 58) u178 178),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u27 Z954 27),(R u121 Z3036 121),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1445 u76 76) u91 91),Z3811,(R (R Z1445 u76 76) u91 91),(R (R Z1445 u76 76) u91 91)⟩,(R u120 Z2049 120)⟩,⟨⟨Z455,Z2656,Z455,Z455⟩,⟨(R u21 Z1077 21),Z3211,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1515,Z4077,Z1515,Z1515⟩,(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171)⟩,⟨⟨(R (R (R (R Z644 u5 5) u9 9) u15 15) u45 45),(R u120 Z2790 120),(R (R (R (R Z644 u5 5) u9 9) u15 15) u45 45),(R (R (R (R Z644 u5 5) u9 9) u15 15) u45 45)⟩,⟨Z1193,(R u128 (R u120 Z3307 120) 128),Z1193,Z1193⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z4122,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,(R u101 Z2311 101)⟩,⟨⟨(R u79 Z813 79),(R u121 Z2936 121),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z3522,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),(R (R (R Z2408 u15 15) u39 39) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u79 Z2427 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z901,(R u121 Z2942 121),Z901,Z901⟩,⟨Z1339,Z3689,Z1339,Z1339⟩,Z1870⟩,⟨⟨(R (R (R (R Z322 u3 3) u5 5) u15 15) u39 39),Z2593,(R (R (R (R Z322 u3 3) u5 5) u15 15) u39 39),(R (R (R (R Z322 u3 3) u5 5) u15 15) u39 39)⟩,⟨Z992,(R u57 Z3106 57),Z992,Z992⟩,⟨(R u85 Z1481 85),Z3825,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u121 Z2106 121)⟩,⟨⟨Z495,Z2667,Z495,Z495⟩,⟨(R u21 Z1085 21),(R u128 Z3294 128),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1539,(R u33 Z4085 33),Z1539,Z1539⟩,Z2220⟩,⟨⟨(R (R u14 Z693 14) u142 142),(R u120 Z2837 120),(R (R u14 Z693 14) u142 142),(R (R u14 Z693 14) u142 142)⟩,⟨(R Z1206 u56 56),Z3328,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1758,Z4152,Z1758,Z1758⟩,Z2329⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,(R u121 Z2976 121),Z924,Z924⟩,⟨(R u27 Z1355 27),Z3696,(R u27 Z1355 27),(R u27 Z1355 27)⟩,Z2009⟩,⟨⟨Z369,(R (R (R (R Z2620 u35 35) u49 49) u59 59) u179 179),Z369,Z369⟩,⟨Z1036,(R u121 Z3144 121),Z1036,Z1036⟩,⟨Z1500,(R u33 Z3904 33),Z1500,Z1500⟩,(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),(R u120 Z2680 120),(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,⟨(R u21 Z1133 21),(R u128 (R u120 Z3299 120) 128),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u27 Z1560 27),(R u33 Z4099 33),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2251⟩,⟨⟨Z777,(R u120 Z2908 120),Z777,Z777⟩,⟨(R u120 Z1227 120),Z3384,(R u120 Z1227 120),(R u120 Z1227 120)⟩,Z1800,(R u14 Z2348 14)⟩⟩,⟨⟨⟨Z141,(R (R (R Z2563 u49 49) u58 58) u178 178),Z141,Z141⟩,⟨Z936,(R u121 Z2981 121),Z936,Z936⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z3756,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,(R (R (R Z2035 u38 38) u39 39) u56 56)⟩,⟨⟨(R u65 Z443 65),Z2647,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u14 Z1512 14),Z4067,(R u14 Z1512 14),(R u14 Z1512 14)⟩,Z2167⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z2753,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z1182,(R u128 (R u120 Z3304 120) 128),Z1182,Z1182⟩,⟨(R Z1601 u91 91),Z4112,(R Z1601 u91 91),(R Z1601 u91 91)⟩,Z2257⟩,⟨⟨(R u12 Z796 12),(R u121 Z2932 121),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u121 Z1268 121),Z3496,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z1818,Z2372⟩⟩,⟨⟨⟨Z173,Z2588,Z173,Z173⟩,⟨Z972,(R u121 Z3037 121),Z972,Z972⟩,⟨Z1447,Z3817,Z1447,Z1447⟩,(R u120 Z2054 120)⟩,⟨⟨Z459,Z2657,Z459,Z459⟩,⟨(R u21 Z1078 21),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u14 Z1516 14),Z4078,(R u14 Z1516 14),(R u14 Z1516 14)⟩,(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171)⟩,⟨⟨(R u79 Z656 79),(R u120 Z2793 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1194,(R u128 (R u120 Z3308 120) 128),Z1194,Z1194⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z4123,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,(R u101 Z2317 101)⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R u121 Z2937 121),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z3524,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,(R (R (R Z1844 u34 34) u44 44) u164 164),Z2414⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z2435,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R Z904 u2 2) u17 17),(R u121 Z2944 121),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1340,Z3690,Z1340,Z1340⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨⟨(R (R (R (R Z326 u3 3) u5 5) u15 15) u39 39),(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),(R (R (R (R Z326 u3 3) u5 5) u15 15) u39 39),(R (R (R (R Z326 u3 3) u5 5) u15 15) u39 39)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u57 Z3112 57),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u85 Z1487 85),Z3866,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨Z505,(R u120 Z2674 120),Z505,Z505⟩,⟨Z1129,(R u128 (R u120 Z3295 120) 128),Z1129,Z1129⟩,⟨Z1553,(R u33 Z4087 33),Z1553,Z1553⟩,Z2221⟩,⟨⟨(R (R u14 Z695 14) u142 142),(R u120 Z2838 120),(R (R u14 Z695 14) u142 142),(R (R u14 Z695 14) u142 142)⟩,⟨(R u120 Z1215 120),Z3372,(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z1796,Z2341⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2483,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,(R u121 Z2978 121),Z927,Z927⟩,⟨(R u27 Z1358 27),Z3750,(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2011⟩,⟨⟨(R Z374 u136 136),Z2641,(R Z374 u136 136),(R Z374 u136 136)⟩,⟨Z1037,(R Z3155 u117 117),Z1037,Z1037⟩,⟨(R u14 Z1503 14),(R u33 Z4020 33),(R u14 Z1503 14),(R u14 Z1503 14)⟩,Z2154⟩,⟨⟨(R u79 Z551 79),(R u120 Z2685 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u21 Z1142 21),(R u128 Z3300 128),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u27 Z1566 27),(R u33 Z4101 33),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2252⟩,⟨⟨(R u14 (R u12 Z789 12) 14),(R u57 Z2925 57),(R u14 (R u12 Z789 12) 14),(R u14 (R u12 Z789 12) 14)⟩,⟨Z1235,Z3446,Z1235,Z1235⟩,Z1808,Z2361⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u27 Z941 27),(R u121 Z2982 121),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1431,Z3757,Z1431,Z1431⟩,(R u120 Z2043 120)⟩,⟨⟨(R u65 Z449 65),Z2649,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 Z1066 85),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1513,Z4068,Z1513,Z1513⟩,Z2168⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2771,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1187,(R u128 (R u120 Z3305 120) 128),Z1187,Z1187⟩,⟨Z1606,Z4113,Z1606,Z1606⟩,Z2260⟩,⟨⟨(R u79 Z811 79),(R u121 Z2934 121),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨(R u121 Z1271 121),Z3517,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),(R Z2379 u78 78)⟩⟩,⟨⟨⟨Z177,Z2589,Z177,Z177⟩,⟨(R (R Z983 u81 81) u91 91),(R u121 Z3039 121),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u21 Z1449 21),Z3818,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u120 Z2057 120)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z2661,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u21 Z1079 21),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1079 21),(R u21 Z1079 21)⟩,⟨(R u14 Z1519 14),(R u33 Z4079 33),(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2217⟩,⟨⟨(R u79 Z657 79),Z2806,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1196,(R u128 Z3309 128),Z1196,Z1196⟩,⟨Z1749,Z4131,Z1749,Z1749⟩,(R u101 Z2320 101)⟩,⟨⟨Z883,(R u121 Z2938 121),Z883,Z883⟩,⟨Z1335,Z3525,Z1335,Z1335⟩,Z1865,(R u79 Z2415 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,(R u121 Z2945 121),Z920,Z920⟩,⟨(R u27 Z1352 27),Z3692,(R u27 Z1352 27),(R u27 Z1352 27)⟩,(R u101 Z1932 101)⟩,⟨⟨(R u79 Z331 79),(R (R (R Z2616 u49 49) u59 59) u179 179),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z3129 u45 45) u53 53),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u85 Z1490 85),Z3868,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z2676,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u21 Z1130 21),(R u128 Z3296 128),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u27 Z1554 27),(R u33 Z4089 33),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2222⟩,⟨⟨(R u79 Z772 79),(R u128 (R u120 Z2887 120) 128),(R u79 Z772 79),(R u79 Z772 79)⟩,⟨(R u120 Z1221 120),Z3380,(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z1797,(R u14 Z2342 14)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u121 Z2516 121),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z929,(R u121 Z2979 121),Z929,Z929⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z3752,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,Z2029⟩,⟨⟨Z404,Z2644,Z404,Z404⟩,⟨Z1038,Z3158,Z1038,Z1038⟩,⟨Z1504,(R u33 Z4036 33),Z1504,Z1504⟩,Z2164⟩,⟨⟨(R u79 Z556 79),(R u120 Z2686 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1154 u151 151),(R u128 (R u120 Z3301 120) 128),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u27 Z1571 27),Z4104,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2254⟩,⟨⟨(R u14 (R u12 Z790 12) 14),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R u14 (R u12 Z790 12) 14),(R u14 (R u12 Z790 12) 14)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3488,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z1809,Z2366⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R (R Z2566 u34 34) u49 49) u58 58) u178 178),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u27 Z945 27),(R u121 Z3028 121),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1443 u76 76) u91 91),Z3810,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,(R u120 Z2047 120)⟩,⟨⟨(R u65 Z450 65),Z2655,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3209,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u14 Z1514 14),Z4069,(R u14 Z1514 14),(R u14 Z1514 14)⟩,Z2170⟩,⟨⟨Z618,(R (R (R Z2777 u38 38) u53 53) u56 56),Z618,Z618⟩,⟨Z1188,(R u128 Z3306 128),Z1188,Z1188⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z4116,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,(R u101 Z2304 101)⟩,⟨⟨(R u79 Z812 79),(R u121 Z2935 121),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1288,Z3519,Z1288,Z1288⟩,(R (R (R (R Z1840 u34 34) u35 35) u44 44) u164 164),Z2382⟩⟩,⟨⟨⟨Z183,Z2590,Z183,Z183⟩,⟨Z989,Z3052,Z989,Z989⟩,⟨(R u21 Z1452 21),Z3820,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u121 Z2093 121)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z2662,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u21 Z1080 21),Z3263,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u14 Z1520 14),(R u33 Z4081 33),(R u14 Z1520 14),(R u14 Z1520 14)⟩,Z2218⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨Z1199,(R u128 (R u120 Z3310 120) 128),Z1199,Z1199⟩,⟨Z1752,Z4132,Z1752,Z1752⟩,(R u101 Z2322 101)⟩,⟨⟨Z896,(R u121 Z2940 121),Z896,Z896⟩,⟨Z1337,Z3545,Z1337,Z1337⟩,Z1868,(R u79 Z2421 79)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p284776 ok284776)
