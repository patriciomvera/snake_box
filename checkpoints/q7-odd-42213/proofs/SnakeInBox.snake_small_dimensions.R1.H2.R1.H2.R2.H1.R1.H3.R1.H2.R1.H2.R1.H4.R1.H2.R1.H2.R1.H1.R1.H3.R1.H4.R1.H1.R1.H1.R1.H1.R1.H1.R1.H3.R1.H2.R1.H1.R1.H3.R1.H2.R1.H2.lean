import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2756144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354526933016) (lf 57349) (lf 57349)) (lf 819750800968704134) (lf 1477237857751433224) (lf 16712114405)) (node (node (lf 112709673787525) (lf 117659824472116) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 6241820741) (lf 3457287)) (node (node (lf 100615582834835) (lf 16913358972) (lf 100615582834835) (lf 100615582834835)) (lf 4228358203) (lf 14832836817) (lf 3359035)) (node (lf 35736342749213) (lf 12819292319) (lf 136904835899561) (lf 3539301))) (node (node (node (lf 565253) (lf 15301640220) (lf 565253) (lf 565253)) (lf 1044928033423917192) (lf 1053962173398220994) (lf 2056315)) (node (node (lf 82209907429028706310520840) (lf 12885450816) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 97318390276241) (lf 118761685926038) (lf 3473689)) (node (lf 7895918115861830975622) (lf 33539064504349) (lf 59930162274341) (lf 3342661)) (node (lf 106113677861009) (lf 106115624206496) (lf 16980484325) (lf 3391859))) (node (node (node (lf 11208302727) (lf 10604077086) (lf 11208302727) (lf 11208302727)) (lf 4094042157) (lf 15906480269) (lf 68727732019261)) (node (node (lf 3556974611) (lf 15435874371) (lf 3556974611) (lf 3556974611)) (lf 12282405043) (lf 6376104027) (lf 3326245)) (node (lf 32437673631771) (lf 106115557187765) (lf 13208364209916567371814) (lf 3293521)) (node (lf 88253503491431971867082756) (lf 55531042086981) (lf 16040714415) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 100066832859176) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 1712209) (lf 8389599297)) (node (node (lf 10182981046451145162756) (lf 126458199326806) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 134153036538020) (lf 51132995575837) (lf 3326251)) (node (lf 1302559) (lf 11732417495893935570990) (lf 57731273498665) (lf 3211615)) (node (lf 56628003282983) (lf 56630687883271) (lf 1007715) (lf 117657408552976)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349643374616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 876621) (lf 16980549845)) (node (node (lf 17043571204103) (lf 136351522422836) (lf 17043571204103) (lf 17043571204103)) (lf 35737416622121) (lf 1098999269854716114) (lf 3326223)) (node (lf 118208171548823) (lf 8254873627) (lf 120960776274080) (lf 3326269)) (node (lf 18143888220177) (lf 4362592317) (lf 909419) (lf 3506535))) (node (node (node (lf 11074117765) (lf 16912449564) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 7315529805) (lf 13946297033705294348346)) (node (node (lf 7674638256168252833928) (lf 125357211287616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686289) (lf 14564384981) (lf 3326235)) (node (lf 1677910025) (lf 35738221977629) (lf 13134568226422339960868) (lf 3457353)) (node (lf 864779649745617040) (lf 581699) (lf 16980484269) (lf 3375481))) (node (node (node (lf 11208417415) (lf 12080021539) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 6376005711) (lf 139105067180221)) (node (node (lf 5704687635) (lf 16643981379) (lf 5704687635) (lf 5704687635)) (lf 12282388627) (lf 8255135771) (lf 3309863)) (node (lf 102815008776339) (lf 139101174472885) (lf 131407277777095) (lf 3473749)) (node (lf 95119098552453) (lf 117111747289221) (lf 16040960209) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 116559507521576) (lf 84122371432583) (lf 84122371432583)) (lf 3154436111) (lf 14027448465) (lf 3187075)) (node (node (lf 30238650343447) (lf 138552827412566) (lf 30238650343447) (lf 30238650343447)) (lf 34638307581975) (lf 105181121517887267174711324) (lf 3162419)) (node (lf 86441664369572614550798358) (lf 106115691405471) (lf 8121032805) (lf 3318163)) (node (lf 56628540203047) (lf 127008023044231) (lf 2056437) (lf 138548129792016)))) (node (node (node (node (lf 1204359) (lf 11274616860) (lf 1204359) (lf 1204359)) (lf 10920940888539839889416) (lf 12175328519692063703106) (lf 16443416757)) (node (node (lf 87420906365063) (lf 13087719478) (lf 87420906365063) (lf 87420906365063)) (lf 11215841098488869093392) (lf 1761367) (lf 3227925)) (node (lf 100615985488019) (lf 12685107355) (lf 120960776274080) (lf 3350935)) (node (lf 10625612834976808796176) (lf 11806208975238779502624) (lf 1958123) (lf 3309933))) (node (node (node (lf 1543577607) (lf 100066161770526) (lf 1543577607) (lf 1543577607)) (lf 10994736881380318609442) (lf 100344827939109294114897932) (lf 2056411)) (node (node (lf 417811) (lf 136352327729216) (lf 417811) (lf 417811)) (lf 7084346957107568115856) (lf 14564384921) (lf 3522847)) (node (lf 119307280507017) (lf 33538661785629) (lf 9003074085041039229092) (lf 3195211)) (node (lf 811043) (lf 1728707) (lf 1957999) (lf 3473785))) (node (node (node (lf 1122313) (lf 14227767331) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 5302181903) (lf 1139548161054572732)) (node (node (lf 3556974597) (lf 117661971955796) (lf 3556974597) (lf 3556974597)) (lf 3557187621) (lf 14698569883) (lf 3424553)) (node (lf 119859250970779) (lf 1135012671898730668) (lf 1071984270166999238) (lf 3408215)) (node (lf 125905424130181) (lf 1026932878448541828) (lf 16040730801) (lf 86871082516496))) (node (node (node (lf 92919001325701) (lf 11275165736) (lf 92919001325701) (lf 92919001325701)) (lf 91277957943850287122137102) (lf 14430150867) (lf 3260675)) (node (node (lf 47832447000599) (lf 136354743648356) (lf 47832447000599) (lf 47832447000599)) (lf 1396149973036613654) (lf 14832804045) (lf 3391797)) (node (lf 720663361889681550) (lf 106115691307167) (lf 15638257893) (lf 3228003)) (node (lf 88859811120685952352403462) (lf 1035945575395639430) (lf 2056419) (lf 92369177608216)))) (node (node (node (node (lf 73733) (lf 548892) (lf 73733) (lf 73733)) (lf 128104447385737) (lf 1695939) (lf 16712106216)) (node (node (lf 113810124955783) (lf 126456051843126) (lf 113810124955783) (lf 113810124955783)) (lf 106114751783057) (lf 188022327394326) (lf 3277079)) (node (lf 118208171532423) (lf 16845856923) (lf 15504023779) (lf 3506497)) (node (lf 10805829785) (lf 869299194305052832) (lf 68726792429645) (lf 3285391))) (node (node (node (lf 4765048839) (lf 116558836432926) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 14832738501) (lf 8389615725)) (node (node (lf 12013756563) (lf 14362001475) (lf 12013756563) (lf 12013756563)) (lf 3557187603) (lf 136903762026649) (lf 3195173)) (node (lf 118757524684936) (lf 95507501207548606221221916) (lf 9003074085041038983332) (lf 3342667)) (node (lf 29139809902597) (lf 6778626117) (lf 16040911055) (lf 3219847))) (node (node (node (lf 1677795335) (lf 1925155) (lf 1677795335) (lf 1677795335)) (lf 12684992653) (lf 16040730831) (lf 16779165886)) (node (node (lf 5704491013) (lf 15772319828) (lf 5704491013) (lf 5704491013)) (lf 1098981675319574692) (lf 68725718605909) (lf 3162411)) (node (lf 6241361947) (lf 35738356211759) (lf 1071983720075411622) (lf 3539287)) (node (lf 810742502202318980) (lf 6912860231) (lf 1071986469257216176) (lf 105562780467216))) (node (node (node (lf 756688309476966532) (lf 105565196386356) (lf 756688309476966532) (lf 756688309476966532)) (lf 12819226791) (lf 14430134419) (lf 3350935)) (node (node (lf 47832447049751) (lf 138553901154406) (lf 47832447049751) (lf 47832447049751)) (lf 104465887019158) (lf 1135028616763703500) (lf 3408183)) (node (lf 855771350710796430) (lf 12819325111) (lf 15638257833) (lf 3391845)) (node (lf 127005875314855) (lf 1477224662940811272) (lf 1859763) (lf 10201096216))))) (node (node (node (node (node (lf 155653) (lf 126454038577176) (lf 155653) (lf 155653)) (lf 1035927981531660455) (lf 647245) (lf 16712114389)) (node (node (lf 112711552868493) (lf 125356405981236) (lf 112711552868493) (lf 112711552868493)) (lf 16040452239) (lf 186923151433796) (lf 3244301)) (node (node (lf 118207768879251) (lf 138555109113976) (lf 118207768879251) (lf 118207768879251)) (lf 4094124083) (lf 14832836769) (lf 3391803)) (node (lf 18144022437905) (lf 12819226783) (lf 16712016041) (lf 3359079))) (node (node (node (lf 4630814725) (lf 15435874332) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957384) (lf 1679437) (lf 8389615707)) (node (node (lf 7674638247921714299016) (lf 13087801408) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686313) (lf 972895731106496662) (lf 3490073)) (node (lf 7896026205551422750854) (lf 68723570860085) (lf 13134568226422340206660) (lf 3375433)) (node (lf 10805780625) (lf 106115489988768) (lf 15906676941) (lf 3506547))) (node (node (node (lf 13355786375) (lf 136350046027806) (lf 13355786375) (lf 13355786375)) (lf 7315267629) (lf 8707854109071898083468) (lf 8389501021)) (node (node (lf 5704458259) (lf 15436636262) (lf 5704458259) (lf 5704458259)) (lf 12550840499) (lf 8255152219) (lf 3211559)) (node (lf 50029859676187) (lf 139101174472891) (lf 13208337187768711561254) (lf 3342673)) (node (lf 88255274378863047984037892) (lf 55531042021381) (lf 16040911055) (lf 3416479))) (node (node (node (lf 1677860873) (lf 105564391079976) (lf 1677860873) (lf 1677860873)) (lf 4228259887) (lf 5436448785) (lf 25770819704)) (node (node (lf 1237015) (lf 14362173526) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 68725718556701) (lf 3522863)) (node (lf 52231030448159) (lf 11732417495893935505438) (lf 8121032807) (lf 3244383)) (node (lf 30239321546759) (lf 127008023109831) (lf 1007667) (lf 125353990062096)))) (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 647235) (lf 16980549813)) (node (node (lf 25840603766799) (lf 138550545711156) (lf 25840603766799) (lf 25840603766799)) (lf 35737416605737) (lf 1098997070630109380) (lf 3522833)) (node (lf 100615582834823) (lf 94905178124558541550665754) (lf 14765719712) (lf 3211583)) (node (lf 35736342732825) (lf 35738356162593) (lf 876643) (lf 3539303))) (node (node (node (lf 13221798021) (lf 10603487262) (lf 13221798021) (lf 13221798021)) (lf 876589) (lf 6241755205) (lf 2072827)) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (lf 12953460905) (lf 136903762043093) (lf 3522845)) (node (lf 1261025489527685128) (lf 68723839311925) (lf 130307766132933) (lf 3490121)) (node (lf 303139) (lf 811075) (lf 15906480301) (lf 3408249))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 7449747535) (lf 139104127525053)) (node (node (lf 1946361861) (lf 16644595832) (lf 1946361861) (lf 1946361861)) (lf 837769598330101906) (lf 14832853203) (lf 3326247)) (node (lf 120409073901723) (lf 139101174472877) (lf 131407277777063) (lf 3490133)) (node (lf 125905692598437) (lf 125907840311429) (lf 16040960177) (lf 3342721))) (node (node (node (lf 92919001325703) (lf 117659019165736) (lf 92919001325703) (lf 92919001325703)) (lf 7449468967) (lf 1712333) (lf 3195139)) (node (node (lf 47830836387863) (lf 126459138850916) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973036711974) (lf 14832853205) (lf 3277107)) (node (lf 86441664369572614550798350) (lf 12953575611) (lf 66527500738601) (lf 3342687)) (node (lf 56628540137479) (lf 1035945575865442498) (lf 2007267) (lf 10200776728)))) (node (node (node (node (lf 1597575) (lf 12080021532) (lf 1597575) (lf 1597575)) (lf 10920940892388331929608) (lf 1695949) (lf 2039929)) (node (node (lf 96217938927759) (lf 116560447045686) (lf 96217938927759) (lf 96217938927759)) (lf 11215908654132681342992) (lf 52232641372183) (lf 3277077)) (node (lf 118208171532435) (lf 16845873339) (lf 1859683) (lf 3375425)) (node (lf 10625612834976674545680) (lf 106115691421857) (lf 1925347) (lf 3342701))) (node (node (node (lf 4764803079) (lf 105563719991326) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 14027432133) (lf 2056379)) (node (node (lf 1812127763) (lf 138551351017536) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 136903762043033) (lf 3211553)) (node (lf 87971199107208) (lf 68723570810925) (lf 8707908163813707907236) (lf 3244363)) (node (lf 1351717) (lf 1859779) (lf 1648378493627318350) (lf 3506553))) (node (node (node (lf 22541129293831) (lf 14362001443) (lf 22541129293831) (lf 22541129293831)) (lf 12684992677) (lf 7449862223) (lf 1139548160517701820)) (node (node (lf 5704458245) (lf 125358553464916) (lf 5704458245) (lf 5704458245)) (lf 4094074917) (lf 16846119067) (lf 3457321)) (node (lf 119859250946194) (lf 1135011022429913260) (lf 1071984270166999206) (lf 3424599)) (node (lf 99517413499013) (lf 1026937276495052932) (lf 15906709713) (lf 9663963152))) (node (node (node (lf 92919001391241) (lf 136350717116456) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 14698586323) (lf 3293443)) (node (node (lf 30238650327059) (lf 138553766936676) (lf 30238650327059) (lf 30238650327059)) (lf 11437260579116744491030) (lf 16980353237) (lf 3473717)) (node (lf 855771900802187414) (lf 12953575599) (lf 136904835916005) (lf 3309923)) (node (lf 100617059377319) (lf 5436399685) (lf 2056403) (lf 98966247473176)))) (node (node (node (node (lf 2483101701) (lf 1597468) (lf 2483101701) (lf 2483101701)) (lf 792726454291169416) (lf 1794255) (lf 16712106200)) (node (node (lf 783713206245908614) (lf 12214689846) (lf 783713206245908614) (lf 783713206245908614)) (lf 12953460911) (lf 1540282755446259734) (lf 3293463)) (node (lf 118209782210711) (lf 9224227824150620029082) (lf 1053968771944571074) (lf 3522881)) (node (lf 106113677910161) (lf 106115624304816) (lf 68726792429613) (lf 3342703))) (node (node (node (lf 79187223900077411688054791) (lf 117658348077086) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 128655344124076) (lf 15906480325) (lf 8389615709)) (node (node (lf 14161240211) (lf 14362894422) (lf 14161240211) (lf 14161240211)) (lf 3959873587) (lf 16711884953) (lf 3227941)) (node (lf 972865490711134344) (lf 95509714830349899919622172) (lf 1892455) (lf 3391821)) (node (lf 55528894308389) (lf 6778691653) (lf 16040911023) (lf 3309947))) (node (node (node (lf 2751537159) (lf 16643981347) (lf 2751537159) (lf 2751537159)) (lf 15906349229) (lf 16040714439) (lf 2048190)) (node (node (lf 5704687645) (lf 136353669906516) (lf 5704687645) (lf 5704687645)) (lf 134153036538034) (lf 51133398294557) (lf 3244331)) (node (lf 6241394717) (lf 35738356211743) (lf 1908841) (lf 3178845)) (node (lf 1026915284316102788) (lf 6912925767) (lf 130857723101360) (lf 9664225296))) (node (node (node (lf 42333143965709) (lf 12080144436) (lf 42333143965709) (lf 42333143965709)) (lf 11745419407) (lf 14698569875) (lf 3416479)) (node (node (lf 47832446984199) (lf 16643981419) (lf 47832446984199) (lf 47832446984199)) (lf 100617260679318) (lf 52232909938719) (lf 3473719)) (node (lf 1318945) (lf 12819325087) (lf 136904835915945) (lf 3424613)) (node (lf 127004935774343) (lf 12101532530699875680264) (lf 1728691) (lf 13087473688))))) (node (node (node (node (node (lf 548869) (lf 10201423896) (lf 548869) (lf 548869)) (lf 1035923583082487942) (lf 630851) (lf 16712114357)) (node (node (lf 94567664820356) (lf 126455917625396) (lf 94567664820356) (lf 94567664820356)) (lf 8781505959783715618958) (lf 9003002018649834406084) (lf 3211535)) (node (lf 87421443301511) (lf 8254890043) (lf 14832771233) (lf 3178813)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 1117020816129425576) (lf 3408231))) (node (node (node (lf 11074084997) (lf 876572) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 5436448837) (lf 8389615675)) (node (node (lf 7674638256168252850316) (lf 116561118134336) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 118761685827734) (lf 3522841)) (node (lf 1253401) (lf 68723570860061) (lf 13134568226422340206628) (lf 3408201)) (node (lf 12953329817) (lf 1597507) (lf 15906676909) (lf 3539315))) (node (node (node (lf 11208351879) (lf 138549069316126) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 1695823) (lf 68726792364093)) (node (node (lf 3557007379) (lf 1925187) (lf 3557007379) (lf 3557007379)) (lf 12148170899) (lf 6241869851) (lf 3227943)) (node (lf 10404368998033204142098) (lf 139100906021045) (lf 13208364209916567142438) (lf 3375445)) (node (lf 88255274414894044026257412) (lf 97926681115943859833552900) (lf 16040911023) (lf 3441021))) (node (node (node (lf 2751602697) (lf 11274838056) (lf 2751602697) (lf 2751602697)) (lf 7449485359) (lf 1513254010252525584) (lf 25770819648)) (node (node (lf 30238247673875) (lf 15772336214) (lf 30238247673875) (lf 30238247673875)) (lf 34638307680279) (lf 68725718491165) (lf 3178801)) (node (lf 34636696870935) (lf 11732412989545260630046) (lf 66527500754985) (lf 3277151)) (node (lf 56628540153895) (lf 118211393151111) (lf 811059) (lf 126453501706256)))) (node (node (node (node (lf 1204357) (lf 10603446300) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 745551) (lf 16443547861)) (node (node (lf 9961593105863934074886) (lf 105565330604086) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 26941055115281) (lf 1098999269653364932) (lf 3178773)) (node (lf 118207768879239) (lf 12819341499) (lf 14765654176) (lf 3244351)) (node (lf 35736342732817) (lf 4362575921) (lf 1007723) (lf 3178861))) (node (node (node (lf 882795696314450053) (lf 92369580261406) (lf 882795696314450053) (lf 882795696314450053)) (lf 483375) (lf 7315497029) (lf 16980599003)) (node (node (lf 188435) (lf 12885778496) (lf 188435) (lf 188435)) (lf 11879653521) (lf 119311441764505) (lf 3440927)) (node (lf 88520954929289) (lf 35738221912093) (lf 128108474179749) (lf 3539273)) (node (lf 319523) (lf 1614019) (lf 139104127590573) (lf 3424633))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 6375989319) (lf 1139548161054703836)) (node (node (lf 3557007385) (lf 16912449603) (lf 3557007385) (lf 3557007385)) (lf 1482805) (lf 16846135515) (lf 3375401)) (node (lf 102265185853586) (lf 139100905971885) (lf 128108608413863) (lf 3539285)) (node (lf 99517145063557) (lf 125908377182341) (lf 16040927441) (lf 83572547584016))) (node (node (node (lf 84122371432581) (lf 125355600674856) (lf 84122371432581) (lf 84122371432581)) (lf 4228243471) (lf 14027432081) (lf 3227907)) (node (node (lf 30238247673863) (lf 15301697636) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973036711958) (lf 16980353243) (lf 3309875)) (node (lf 86441664369572614550765582) (lf 106115691372719) (lf 7047258153) (lf 3514795)) (node (lf 88858040197222780681601030) (lf 963883583311200390) (lf 2007251) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 12214255644) (lf 1597587) (lf 1597587)) (lf 10920940892388331913224) (lf 1679555) (lf 25233924200)) (node (node (lf 113810124972175) (lf 117659958689846) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783081) (lf 188022797295686) (lf 3293461)) (node (lf 118209782145171) (lf 12819325083) (lf 6913040483) (lf 3408193)) (node (lf 88521357598865) (lf 106115691323553) (lf 2056427) (lf 3211631))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 14832771277) (lf 16846119099)) (node (node (lf 10403111059) (lf 14227767363) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 16711885013) (lf 3326241)) (node (lf 972865490711134344) (lf 68723570810909) (lf 9003056068993060733092) (lf 3260747)) (node (lf 29140078370853) (lf 1613893) (lf 1648378493627121710) (lf 3539321))) (node (node (node (lf 1140924423) (lf 15301640227) (lf 1140924423) (lf 1140924423)) (lf 11611185293) (lf 6375989263) (lf 1139544861982818492)) (node (node (lf 5704687641) (lf 126458065109076) (lf 5704687641) (lf 5704687641)) (lf 1387141674136125476) (lf 1126020867820241050) (lf 3506473)) (node (lf 981886983952621714) (lf 1564735) (lf 1044962122311188646) (lf 3473751)) (node (lf 125906229502117) (lf 1630279) (lf 130857723298000) (lf 92368640737296))) (node (node (node (lf 684626317392527492) (lf 138549740404776) (lf 684626317392527492) (lf 684626317392527492)) (lf 12819243183) (lf 14295916691) (lf 3318163)) (node (node (lf 47832446984211) (lf 15435915366) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 16980353229) (lf 3522869)) (node (lf 855771900802187406) (lf 12953575583) (lf 128108608659625) (lf 3342691)) (node (lf 127005338443943) (lf 4765294601) (lf 2056371) (lf 100065759117336)))) (node (node (node (node (lf 4630585349) (lf 14227767324) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957412) (lf 1925327) (lf 136905574121688)) (node (node (lf 927837190414786694) (lf 136351656640566) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702673) (lf 119311441649815) (lf 3375385)) (node (lf 118209782145159) (lf 1548349) (lf 1876069) (lf 3547567)) (node (lf 10805829777) (lf 106115624304800) (lf 13429720636300764741676) (lf 3482023))) (node (node (node (lf 9597689991) (lf 125354929586206) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 15906611405) (lf 8389615677)) (node (node (lf 945853788618670227) (lf 15301640259) (lf 945853788618670227) (lf 945853788618670227)) (lf 3691405331) (lf 1117012018962530456) (lf 3260709)) (node (lf 118757994471560) (lf 95509714816837451367415836) (lf 56631493189671) (lf 3178833)) (node (lf 55528088969221) (lf 5704818693) (lf 1958095) (lf 3342715))) (node (node (node (lf 1677795333) (lf 16912449571) (lf 1677795333) (lf 1677795333)) (lf 15906218125) (lf 13893165199) (lf 1949886)) (node (node (lf 5704687621) (lf 138552693194836) (lf 5704687621) (lf 5704687621)) (lf 134152566751396) (lf 68725718605853) (lf 3260715)) (node (lf 6241624093) (lf 34638576148511) (lf 66527500755045) (lf 3277149)) (node (lf 1368103) (lf 5839052807) (lf 130857454665904) (lf 13087408144))) (node (node (node (lf 9887797121270329483268) (lf 13087703092) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 8043744303020015894674) (lf 3547567)) (node (node (lf 84022336846697872777953286) (lf 16644923512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104465886920854) (lf 52232641437727) (lf 3506487)) (node (lf 18144022470681) (lf 105015642808479) (lf 16712016101) (lf 3457381)) (node (lf 127005875364007) (lf 1477237857080344584) (lf 1126034062429536434) (lf 116558433779736))))) (node (node (node (node (node (lf 155655) (lf 15771828248) (lf 155655) (lf 155655)) (lf 1035927981531652230) (lf 745549) (lf 16980549861)) (node (node (lf 1171471) (lf 12080472116) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 990910679573217476) (lf 3244303)) (node (lf 100615985504407) (lf 8254906427) (lf 14765719760) (lf 3244349)) (node (lf 35736342749201) (lf 1581121) (lf 893035) (lf 3457383))) (node (node (node (lf 13221568645) (lf 16643981340) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 6241787981) (lf 8255135803)) (node (node (lf 7674638256168252850312) (lf 117660629778496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460909) (lf 118211594469526) (lf 3244315)) (node (lf 2214797335) (lf 35738221977645) (lf 13134550210374361710628) (lf 3424585)) (node (lf 12953329809) (lf 565315) (lf 16980484301) (lf 3252619))) (node (node (node (lf 13355835527) (lf 11274616867) (lf 13355835527) (lf 13355835527)) (lf 3020201997) (lf 5436465223) (lf 14020088513050138345532)) (node (node (lf 5704491027) (lf 1597547) (lf 5704491027) (lf 5704491027)) (lf 12550856883) (lf 8255168603) (lf 3260711)) (node (lf 10404369013426501148690) (lf 106115557138605) (lf 13208364209366475784230) (lf 3391829)) (node (lf 99517413531813) (lf 125908377247941) (lf 16040960233) (lf 3506557))) (node (node (node (lf 2751668233) (lf 13087604776) (lf 2751668233) (lf 2751668233)) (lf 4228243495) (lf 1712335) (lf 3162371)) (node (node (lf 47830433718291) (lf 136353804124246) (lf 47830433718291) (lf 47830433718291)) (lf 30239992635415) (lf 12839492372788972978204) (lf 3309873)) (node (lf 86440483642843358226989070) (lf 106115691405495) (lf 7047274537) (lf 3293535)) (node (lf 56627600613383) (lf 127007486173319) (lf 203417839222834) (lf 136349106503696)))) (node (node (node (node (lf 1597573) (lf 286748) (lf 1597573) (lf 1597573)) (lf 10920940892388331929636) (lf 876635) (lf 16443547829)) (node (node (lf 9961593105864873598982) (lf 12214362166) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 35737416572945) (lf 1098999269854716100) (lf 3195157)) (node (lf 118209782161559) (lf 12685107379) (lf 14497218720) (lf 3326271)) (node (lf 35736342700049) (lf 4362477601) (lf 1941739) (lf 3244397))) (node (node (node (lf 1105927) (lf 98966650126366) (lf 1105927) (lf 1105927)) (lf 876603) (lf 7315628109) (lf 16980598971)) (node (node (lf 221203) (lf 15772155968) (lf 221203) (lf 221203)) (lf 12953460881) (lf 16711885015) (lf 3490079)) (node (lf 119307817394327) (lf 68723839311901) (lf 9003074085041039229124) (lf 3162443)) (node (lf 417827) (lf 1630403) (lf 9298226494919463764140) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 1597475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 7449731143) (lf 1139548161054703804)) (node (node (lf 5704491033) (lf 16913031292) (lf 5704491033) (lf 5704491033)) (lf 4094074931) (lf 14832853147) (lf 3408169)) (node (lf 119857371898002) (lf 864795044787683500) (lf 131407143297191) (lf 3359063)) (node (lf 125906229469349) (lf 954875284410613892) (lf 16040927409) (lf 9663905808))) (node (node (node (lf 92918464454789) (lf 126455112319016) (lf 92918464454789) (lf 92918464454789)) (lf 7449600047) (lf 1712273) (lf 3252619)) (node (node (lf 47830433718279) (lf 15772450916) (lf 47830433718279) (lf 47830433718279)) (lf 1396146124410372118) (lf 139103053766869) (lf 3375413)) (node (lf 105014166282391) (lf 12953575607) (lf 8121032745) (lf 3162467)) (node (lf 88859811084653856798556166) (lf 1035941177349128326) (lf 2007219) (lf 10200834072)))) (node (node (node (node (lf 106662426886276) (lf 12885426204) (lf 106662426886276) (lf 106662426886276)) (lf 97318121824421) (lf 1794253) (lf 136905574121688)) (node (node (lf 96217938911367) (lf 125356540198966) (lf 96217938911367) (lf 96217938911367)) (lf 11879702697) (lf 188022797295638) (lf 3211543)) (node (lf 100615985488007) (lf 12550824091) (lf 106993846205060452603936802) (lf 3440961)) (node (lf 106113677910169) (lf 106115557105825) (lf 1941613) (lf 3260783))) (node (node (node (lf 4764917767) (lf 13087522846) (lf 4764917767) (lf 4764917767)) (lf 1925293) (lf 15906513101) (lf 2072701)) (node (node (lf 14161207443) (lf 14228676692) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 14564368537) (lf 3178789)) (node (lf 118757994471574) (lf 68723570745373) (lf 9003074083391570215076) (lf 3293515)) (node (lf 55528357437477) (lf 5704884293) (lf 1958119) (lf 3187075))) (node (node (node (lf 22541666164743) (lf 15435874339) (lf 22541666164743) (lf 22541666164743)) (lf 15906218149) (lf 14027448519) (lf 2048238)) (node (node (lf 3557007365) (lf 14227955796) (lf 3557007365) (lf 3557007365)) (lf 103366241173668) (lf 1810525) (lf 3522857)) (node (lf 4093878299) (lf 35738356244535) (lf 1071984270166769830) (lf 3490135)) (node (lf 125906229436549) (lf 5839118407) (lf 130857723297968) (lf 98965710602256))) (node (node (node (lf 756683911430455428) (lf 100067638165556) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040468655) (lf 14698602707) (lf 3326211)) (node (node (lf 47830836371463) (lf 136354877866086) (lf 47830836371463) (lf 47830836371463)) (lf 104465887019174) (lf 139103053717709) (lf 3359031)) (node (lf 855771900802154638) (lf 105015911309471) (lf 16712016103) (lf 3375461)) (node (lf 100616656707719) (lf 1477237857751449668) (lf 1859795) (lf 105563317338136)))) (node (node (node (node (lf 303109) (lf 14362001436) (lf 303109) (lf 303109)) (lf 8560081976655523119240) (lf 1794243) (lf 16712007896)) (node (node (lf 927837191354310790) (lf 138550679928886) (lf 927837191354310790) (lf 927837191354310790)) (lf 106114751766697) (lf 118761685926086) (lf 3408153)) (node (lf 6715326495144419672198) (lf 35738222026805) (lf 55531981545509) (lf 3227973)) (node (lf 12953329823) (lf 869299194305052832) (lf 13429788191944845393964) (lf 3359091))) (node (node (node (lf 10134560903) (lf 126454441230366) (lf 10134560903) (lf 10134560903)) (lf 3288703013) (lf 14832738445) (lf 68727732019293)) (node (node (lf 1946361875) (lf 15302418532) (lf 1946361875) (lf 1946361875)) (lf 92484965266054652776169490) (lf 1794139) (lf 3309861)) (node (lf 17044376608787) (lf 95509714830349899516968988) (lf 13208364209916567371846) (lf 3211601)) (node (lf 55528894341157) (lf 6778560517) (lf 1958063) (lf 3375485))) (node (node (node (lf 2751537157) (lf 98967321215016) (lf 2751537157) (lf 2751537157)) (lf 1433647) (lf 1071971074416623758) (lf 16779165886)) (node (node (lf 10182836931263069306884) (lf 125358687682646) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 1098981675319574692) (lf 68725718556749) (lf 3309867)) (node (lf 85837127663781805736280076) (lf 34638307647519) (lf 7047274597) (lf 3342685)) (node (lf 30239724216359) (lf 56630687948871) (lf 129757943038128) (lf 116557896908816))) (node (node (node (lf 95117487743109) (lf 116560312827956) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 1744981) (lf 3383707)) (node (node (lf 87421443301523) (lf 16912449643) (lf 87421443301523) (lf 87421443301523)) (lf 855784546461073558) (lf 1576312102422429726) (lf 3522871)) (node (lf 18144022470673) (lf 12819292335) (lf 15638241449) (lf 3506533)) (node (lf 127005875298439) (lf 1477237857751449608) (lf 16980582645) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1252314c58d0c51 0x17bc170490587b6 0xb0417c42d785ae 0xdac1b9823a920f) (w 0x1de63e187789213 0x194e32a85e90ca5 0x1c8c32ac7c90e9d 0x24363e486f69217)) (q (w 0x1f0c3e0490f8d3a 0x14cc2f585388f83 0x14e62f986568a67 0x244623986090911) (w 0x121a489c6550d39 0x1222243c48f0bda 0x123e304864d0be6 0x3e448ac2b505d9))) (q (q (w 0x2466315864c922f 0x424250491b8c12 0x247e07c8498923b 0x220a363c7990d8d) (w 0x234a490c88b0b42 0x240a491c8dd0b42 0x2112492c6050c16 0x4ea493c8b3033e)) (q (w 0xdc411d49298332 0x145429f436986d2 0x24b631586509257 0x24be3a787c90e89) (w 0x24c6421819f1161 0x21a2499c7b90e61 0x182c4964935896e 0x179a49cc349126f)))) (q (q (q (w 0x185a3cfc67f0f3e 0xd34328493b8bfe 0xe0c11d493d8c56 0x250623884a0927f) (w 0x1d524a1c88110fe 0xbe24a2c7870f3a 0x1f0c3a349478702 0x132418481469293)) (q (w 0xc264a3888c828f 0x193a264c5ff0c35 0x1844244494b8c56 0x1a5e34b80fc929b) (w 0x8ea4a7c90d0e25 0xa7c11d4951838e 0x9b413482ea92a7 0x9b615583a284d3))) (q (q (w 0x222a37bc6f705d5 0x1a6a4aac6050bfe 0x182443f46758cea 0x1da439b469b8c16) (w 0x255e11884110dbe 0x25662c885bf0475 0x256e30585ff1111 0xb6a4aec1f705f5)) (q (w 0xaac1cd495f858a 0x258e2df85d692c3 0x259630583490ca1 0x259e0cb83750741) (w 0x1b8611886790dc1 0x20a24b4c4710911 0xdd40bb496b9272 0x25be2f2852692db))))) (q (q (q (q (w 0x8ea4b8c0f91059 0x1f0c3784973849a 0x232e465801692eb 0x25de3be879d0e91) (w 0x1d2a4bcc3790475 0x69443c497b8eda 0x25fe0d288a492fb 0x8924c0c1a5114d)) (q (w 0x194a4c1c1cf0556 0x1ebc3d649858b2e 0x261e4a487aa8f5b 0x26260cc84f30a15) (w 0x1ddc4c5c7c90f05 0x263e27a8506931b 0x24b236fc6df0461 0x143a4c8c60909e6))) (q (q (w 0x133c28549938332 0x265e2f7864c932b 0x25b24ccc2ab0741 0x20dc00b496d833e) (w 0x9e41398398906f 0x1bc43e186ce9337 0x1b443d787168de3 0x18d631a85fc933b)) (q (w 0x24ce20889330f29 0x195a393c7af0e4d 0x1943e6499f8c56 0x1b6c3d3866c9343) (w 0xd3411d49a38012 0x1b463d786d0934b 0xb724d2c3451349 0xad416a495192a2)))) (q (q (q (w 0x26a616082dc934f 0xb6a4d5c6030c31 0xad417549ad863a 0x26c60dd8526935f) (w 0x2f233bc6790ced 0x1d1c2414679858a 0x94c11d467b8cf6 0xb7416d83771367)) (q (w 0x1d5a4dac2c1120e 0x26e637e89b78eda 0x8ea4ddc1bb041d 0x18b42fe49bd858e) (w 0x27062ff8618937f 0x10824e1c3bb1151 0x17742eb84570b56 0x9442ea49c5875e))) (q (q (w 0x17a432b49c78bba 0x185a4e5c6191393 0x16ba4e6c6030956 0x8ea4e7c5d5138e) (w 0x26e417749d18c66 0x275622b85dc93a7 0x1b54395c76d0e55 0x1a9236ac21307fe)) (q (w 0xeec24146a58cfa 0x2766067881293af 0x224edc6050c31 0x1bda336c66f0cda) (w 0x9cc1cd466f8cfe 0x11842ea467f84f2 0x27762b683fc8def 0x27724efc4770c69)))))) (q (q (q (q (q (w 0xeec44149dd80ce 0x278e1dd889693c3 0xb624f2c02b07a5 0x19f436b49e78582) (w 0x1bfe33e86fe8daf 0x1bd24f4c1f50475 0x268c118467d8cfa 0x1b6e36d82308deb)) (q (w 0xff24d1c5e505d5 0x1ccc20849eb80ce 0x27b61a0823a8e67 0x16542fa831312a1) (w 0x27be3bc872492a3 0xb6a4f8c7790d9d 0x1e7439449f384a6 0x27624fac6a10e53))) (q (q (w 0x2e416549d981aa 0x19c03187d48597 0x27e62d6853093ef 0x22487c90f0255) (w 0x1b4a333c6690cce 0x244c24c46698f3a 0x244e4e984988da7 0x1f824e8c59513a1)) (q (w 0x3b409549d380c2 0x27ee1ad82f081db 0xbc24fec62b0cb1 0x3ac41849ff86aa) (w 0x280e1e685349403 0x281612d831306a1 0x281e0dd856d0421 0x17f24fac9f50255)))) (q (q (q (w 0x197a504c4750592 0x1dfc2944a0b86f6 0x1f243664a0d8eda 0xc6418b85fc941f) (w 0x284e3198a0a9423 0x126204ec27b0139 0x1872179c2f31372 0xd1c4f6461d8c0a)) (q (w 0x27b612983509373 0x272a50ac4bb0c3d 0x121a2a6c54f0a9a 0x11c4245454f876a) (w 0x285e3e487769397 0x28662ee84370bad 0x84a50dc27b013d 0xa644dc4a1d80ce))) (q (q (w 0x205250fc3a1073a 0x12d430d4a21819e 0x28962be86189447 0xb62513c4af0c35) (w 0x193c2fa8a29849a 0xa6c1d04a2b84a2 0x28be04980a6945b 0x50e0a0814312ad)) (q (w 0x1862518c6031445 0x18145134a338aee 0x28de16082da946b 0x196a51cc477093d) (w 0x24044dc4a3b86de 0xa9c11d49018692 0x28fe15383a2947b 0x1262184c3091065))))) (q (q (q (q (w 0x3ac1844a41928a 0x1f0c3c2430981c6 0x12c02682fa9487 0x291e4f783fc948b) (w 0xff2524c5770c3d 0x14642a9490b9216 0x293613c82049497 0x4ea527c4cf02a5)) (q (w 0x29145264a518082 0x43c25182fb05f2 0x4f401282dc8947 0x1db43c48542948b) (w 0x26e23abc7570bca 0x1d5c1794a4d8536 0xd1c51f42f38932 0x1dee3d7877a8eaf))) (q (q (w 0x193a51fc9770a45 0xa9c1b44a538b2e 0x1e1a52ac39d0746 0x290c3a347878f3a) (w 0x290e233850e8e8f 0x8123c1ca0f0f05 0xbdc17c82730216 0x22404586f4941f)) (q (w 0x5a40b68141027e 0xf542ac408b82fe 0x5062d88656827f 0xdbc32c854b05ed) (w 0x5fe506874a82db 0x152e0ee80e305f5 0x1df23a5c6430a51 0xc344f6477d8f3a)))) (q (q (q (w 0x29224f6c2dd05b6 0x9cc1d04a0d8976 0x29261a389b906d2 0xe741d182a506d1) (w 0xa640498284854b 0xd1c4dc8a4906d2 0x294c2944299854a 0xb8416d81b30bea)) (q (w 0xd9c1b68a3c9493 0x1ea251ec39d0746 0xdbc17b4a538caa 0x2966254894094af) (w 0xb5a52dc3b50a4d 0x1241004025804a 0x193a52ec27905ea 0x12c409d4a5f8b42))) (q (q (w 0x149c50b874e94c3 0x14541ed83bb0932 0x25ce13a8972942f 0xe8c16d82e10586) (w 0x298e013853485c3 0xb62516c9091459 0x1562532c5eb0bf2 0x195a533c5190b6e)) (q (w 0x17e416e4a698b6e 0x18444e54a6b8bd6 0x10de21b851094db 0x14da33bc6770011) (w 0x1942004a6f84a2 0x29ce0ff82fa94e3 0xe8c1d0836d1371 0x29de1ed82f294eb))))))) (q (q (q (q (q (q (w 0x5da53cc3db0a89 0x16dc1024a7b8126 0x29f632c82f70b7e 0xd424bcc37f12f1) (w 0x75c16e4a7f8472 0x5640b44a818c1e 0x1ebc3a286ad0906 0x125c3a787530f92)) (q (w 0x9f417b41698776 0x18ac1bf865904fb 0x241c13c82fa8e9f 0x14542a047538582) (w 0x27ce4f982dc8f5f 0x2a0e006800b0245 0x1c6a542c3130bf9 0x25e4483471b8e3a))) (q (q (w 0x2a2628a8542950f 0xdbc4834a8b87b6 0xb043a789a4951b 0x2a3e4e886588e9f) (w 0xe82548c6050c35 0x1222549c19f06d2 0x9dc4e84a9589e6 0xd2c1a1823a952f)) (q (w 0x8cc11c83529533 0x2a762fa86589537 0x2a6254fc5190aa1 0x9c2454aa18536) (w 0x1ac638e86b09547 0x27420bfc17f0905 0x2a9632e865b0b7e 0x2a9e47c832f1045)))) (q (q (q (w 0xbb4554c3550cb5 0x251a555c5e30c42 0x2a92556c2c1020e 0x24fe2db8a13127e) (w 0x2abe42280f9113d 0x28f653a8a4d1479 0x1934526c5f10a6d 0x8ec1bd865a94eb)) (q (w 0x163c3274ab193a2 0xe7416d82e10bea 0x3e444c42e18692 0xeec4794ab3907e) (w 0x286e0228a1a956b 0xfaa04ec0450139 0xebc1f743eb875e 0x146e1d9851a87df))) (q (q (w 0x11f21f6c3af07d9 0xeb41e7447d8762 0xf461d683d0879f 0xfc21e9c3ad07a5) (w 0x163c2d743f1875e 0x27961d689e48b5f 0xb2a4d4c6051351 0x192450242cb862e)) (q (w 0x19262568a6c862f 0x16722cfc5870b3d 0x6b40f6459d8b0e 0x7c60d681f083db) (w 0xafa0f7c1ad03dd 0xe9c1e242bf835e 0x7060d581c0878b 0x16ca2dac5890b69))))) (q (q (q (q (w 0x162c28b45b38b12 0x70e0d581c28a2f 0x24f20e2c1ab0389 0x181c4fc493d8c16) (w 0x280e3068a0293f3 0x2a2a502c6110915 0x3e44fd4a6d8abe 0x29d63038a749517)) (q (w 0x2712515c34d1455 0x17a44a84237846e 0xc26078830892a3 0xa62152c19b0549) (w 0x1d4c4da42998336 0x27163058a48936b 0x22339c6730011 0x19c4004466b8cd6))) (q (q (w 0xee340803a8013 0x8c2338c6d90461 0x1b8c13842318dba 0x1a0637582be84e3) (w 0xafa36cc6ed057d 0x1c0418542bf8dd2 0xc2e381830a8dbb 0x1042371c72f0821)) (q (w 0x1cd420846e98e62 0x1bb639b84108dd7 0x10c2208c7390821 0x1dc428b44318e76) (w 0x1c0e3ba85168e03 0x145a397c7730a2d 0x1e842f345178ede 0x1cd63d285e68e63)))) (q (q (q (w 0x18a22f3c7a30bcd 0x1eec31447378f7a 0x1b763e486dc8c53 0x10c2185c7c30615) (w 0x1f0c39844318f86 0xee3ce803a8e63 0x1aba351c76d0d45 0x1c7435546af8eda)) (q (w 0x1a2e38e868a8d57 0x19c2138c71d04e1 0x1edc15f46718f6e 0x1b8e3db86e2857f) (w 0x1a3a28bc7b70a2d 0x1ee435c468f8f72 0x19ae3dc866a8d73 0x1a42374c7b90dd1))) (q (q (w 0x1e9c35d46918f4e 0x1b163d386c48d77 0x1c0238ec7a70e3d 0x1e6435e47018f4e) (w 0x1c7e3cc87968d7b 0x8c2004c7990011 0x1e6437542318f32 0x1a563b486948dd7)) (q (w 0x1d9a39cc7690e81 0x1da4339473b8ed2 0x1bb63b486ec8ce7 0x1a22387c7110e1d) (w 0x1c4436046898e22 0x1aa638886a88d83 0x1c22365c7110d95 0x1c4435a47098e22)))))) (q (q (q (q (q (w 0x106620c80168d6b 0x5a1d8c3b1002d 0x213c00b43ad875a 0x1d0646380168e23) (w 0x5a1d2c3a5002d 0xecc00b43af875e 0x105620a80168767 0x5a20fc41f002d)) (q (w 0x22fc00b476790ce 0x1db645b80168ed3 0x5a3b7c8a3002d 0x22ec00b4771919e) (w 0x1dd644880168ee7 0x5a3cbc8c3002d 0x21f400b47998ff6 0x1e863ee80168f3b))) (q (q (w 0x108200bc81b002d 0x3c2104015802a 0x4e0098420801f 0x1c0a210c605146d) (w 0x6c439747038362 0x145e0d885168e5f 0x28aa380c1b10e01 0x157c50b47a38c16)) (q (w 0x4c00783b08f4b 0x1e9e23a85390b7a 0xd6c48b894f0721 0x1ee60dd85288f6f) (w 0x1eee0dd896f05a9 0x11cc2c785a70f4d 0x18242798489091e 0xca41958828891f)))) (q (q (q (w 0x25d43bc87ba8f4f 0x4c00a88ca8f77 0x232a3dec8fd001e 0xbb23e1c10b0202) (w 0x15523e4c35b01f2 0xa8c1a747dd83f2 0x194c32685df0c5e 0x1fee2bf86070b42)) (q (w 0x14c416185a506a1 0x183c53582d705ba 0x175240dc57f039e 0xb6a427c5a308d6) (w 0x17d431989f306a2 0x73c16282dc90cf 0x22464bc82f890fb 0x161c121842d12ad))) (q (q (w 0x2212451c5250a4e 0x16dc2eb48b787b6 0xa041c248bb8af2 0x22fe315899f0cb6) (w 0xee403d84630861 0x1bb203dc59909ca 0xb72218c4fd09f6 0x230e16084e5839a)) (q (w 0x15a444b48c78c16 0x23f62b488d2919f 0x141a433c5e910cd 0x15a4441494f88ce) (w 0x285e2b488f292df 0x27423dbc3290f6d 0x19642a985a503ea 0x15fc28c85b71176))))) (q (q (q (q (w 0x16dc0fc85529457 0x2a5e1278a969493 0xe841ce865b0cba 0xe8255cc375156f) (w 0xe7454c8aa106e6 0x180c255861a9543 0x7840f386f49577 0x2afe315865a957b)) (q (w 0xb6a170c60b05c1 0x2cc0a24ac18586 0x5160f287ae8167 0x2b0e0d681ab041d) (w 0x394562c2bd05d9 0x261626b898481cb 0x2b1e1b783751061 0xf42564c375157d))) (q (q (w 0x150a565c43b0056 0x2fc3394acd83ca 0x4c00a876e959f 0xeec2004ad1801e) (w 0x78c1774ad380ce 0x2b5e1ba839e95ab 0xce256cc0e905d9 0x19cc35f43398e0a)) (q (w 0x4644654705838a 0xe9c24141138226 0x2b762d4894a95b7 0x2afa56fc5a91211) (w 0x1e342cf4ae18702 0x90c2148ae38dc6 0x161c57144298b0e 0xa4c33886e495c7)))) (q (q (q (w 0x1b9601085288527 0x167a572c6e30e79 0x16dc4cf4ae78486 0xea41d389dc95d3) (w 0x2bb62c5852495d7 0xdbc1cd83471549 0x2bc62f2854295df 0x842579c26305d5)) (q (w 0x19ea57ac1ad0356 0x66c56b4af78782 0x2bee01b854295f3 0x1eba57ecae11065) (w 0x1ec2132c26504c2 0x185429287af8efa 0x240416b4aff8a2a 0x2c0e1a488289603))) (q (q (w 0x2c163058349146d 0x2bea583c36f0735 0x1eac30a4afb806a 0x1a8c3d986149613) (w 0x4ac35287b49617 0x16dc4fe4b0d8c2a 0x2c461aa82ea961f 0x17722c7c58f15bd)) (q (w 0x14542914adf8b6e 0x2c5603382109627 0x1852372c1bd0dc9 0xb0417d4b178f5a) (w 0x10ac21785289633 0x30c05f84e89637 0x1ccc375866d0eba 0xb7c2fa865089d3)))))))) (q (q (q (q (q (q (q (w 0x2b9c3708792963b 0x2c0c16b4b1f8b0e 0x10be21785229643 0x197258ec60b1639) (w 0x184446e4b238b6e 0x2c9e03383fe964b 0x2bb2594c59b0a51 0xac1d64aed8b0e)) (q (w 0x3b602b80ec9657 0x1da2596c01f0421 0x2cbe00780150026 0x1eca592c60b1649) (w 0x16dc2ab4b318e56 0x2cd614d823a9667 0x14a2457c8af15a1 0x109433d4ad18366))) (q (q (w 0x161c2c585228cf7 0x2ce62de899e966f 0x1ec630a87870f61 0x2b76305834d15b9) (w 0xa26144828b0dbd 0x2cee2dd81fd0aa5 0xdbc57782a71549 0x3c009877295df)) (q (w 0x2a92472c8e5002a 0x25e432d4b3d9212 0x84259fc62b15ba 0x1e0c1094b4183ba) (w 0xa6c4848a8e9687 0xefc1fe4a8f854e 0x2d1e0f28210968b 0x150a487c90f05e1)))) (q (q (q (w 0x14542b08145089e 0x10e41e8444f83ca 0x345a4c4890916 0x267c1408ab09697) (w 0x17f25a6cadd157e 0x164459f4b4f8c56 0x16a43274b51933e 0x47a5a9c23b134a)) (q (w 0x2d56250849f0096 0xf425abc3b507f9 0x1bfc3c54b59801e 0x19be33786cc96b7) (w 0x84c4cec99d0721 0x2bd44f8852696bb 0x243a4f8c1ab0362 0x150a5afc35b01d2))) (q (q (w 0x158428a81e51686 0x287c14089b89687 0xa660cd82a50532 0x195a152c2a71669) (w 0x24222c8c5910b2a 0x171432e459595ba 0xd1c4dc8b359212 0x2d8e1ea84a696c3)) (q (w 0x1de42914b6581c6 0x2da615783a296cf 0xbc228dc5930a35 0x11e41d8459381c6) (w 0x2744505823a96d7 0x273a505c2a9053a 0x13dc48d49cf8b7a 0xe0c32c4b6d8b4e))))) (q (q (q (q (w 0x1d3c2104b6f8b7e 0x282e50585dc8843 0x148a5b8c0e91075 0x22d22ccc3b90b32) (w 0xa5c11d4b7395b6 0x17662ec8a130546 0x1762509c43b07a1 0x7a417545d98b6e)) (q (w 0x7ac1774b7586b2 0x112c223853e96ef 0x17662bc85d88897 0xfda5bcc7950b69) (w 0xbda5bdc3a9074e 0x9240e04b7d83e6 0x29262bc8a4896ff 0x154a4fdc0e913f5))) (q (q (w 0xfba2a6c5510a9a 0x15262a48b8188b6 0x24225c1c4b30c35 0x12ec2644b858eae) (w 0x2e262d0864c970f 0xdbc5504b8b8c0e 0x2e3625d861a9543 0x24225c7c45707d9)) (q (w 0x2e462eb83a10b4a 0xff25c9c5b7151d 0x2e5e1ed8b958776 0x2e425ccc4b11239) (w 0x180430d4b918b6e 0x4e25cec4bb1737 0x12825cfc2fb0082 0x172c4a54ba1821e)))) (q (q (q (w 0x27f42df8a990736 0x2e8e2d486528b97 0x12825d2c06d0279 0x24241ce4ba788f2) (w 0x3e424b4ba98eae 0x2eb62b1886e9757 0x5061ed81410a7d 0x14d25d7c5b70aa1)) (q (w 0x27cc0ed4bb194d6 0x11cc24641db85ba 0x2ed630882da9767 0x2ede2d281d50a61) (w 0x5fa5dcc5a110d9 0x1464298417f8776 0x9f6140827c9777 0x172a5dec1dd14d9))) (q (q (w 0x2a7452b45cb8b2a 0x81254ec1fd0b8a 0x18045124bbf8092 0x2f0e4a285429783) (w 0x27425e2c3b50909 0x25e432e865b04fa 0x2f2649c8874978f 0x27425e5c6550931)) (q (w 0x812514c5f51452 0x1c8c1ff4bcd84e6 0x6b40d782ea979f 0x2f4e078849897a3) (w 0xfe45eac0630fb5 0xe9c1d4846108de 0x2f565ea812a97af 0xe8c1ce831512e5)))))) (q (q (q (q (q (w 0x2f6e48687a897b3 0x142a5eec6030911 0xc5432d4bdf834a 0xb6c1628b2a97c3) (w 0x12d42444b2b85ae 0x11841fc4be38c0a 0x33c40c4be58a1a 0x2f8c5f4c8b517cf)) (q (w 0x18625f1c4d1099e 0x12d45ee4beb8ab6 0x2f8c43d80d5116a 0x2f725f1c4cf09a2) (w 0x2f7626784d10972 0x186c5f184bb0ff1 0x2fbe06d881897db 0x21ea5f8c1990a15))) (q (q (w 0x2fb43028bf397de 0x2f8c3fc8bdd116a 0x2f8e1d48bd297bb 0x2f7a5f6c4e315b5) (w 0x16fc32e4bf58976 0x1974141817697ef 0x2fe65f788b48507 0x6942858bfb896e)) (q (w 0x260c45e4bfd899e 0x15bc2b4805110ca 0xea41fb83f90ab6 0x2fb440c43f9874e) (w 0x1c944a482e1119a 0x118425b88b507f2 0x694267850d0a16 0x253625b894c87f3)))) (q (q (q (w 0x23245fe83f910f5 0x2d8416b43f997ba 0x219445e88c1039e 0x18542b785690ac6) (w 0x22e45e986550f52 0x22d430884890952 0x134446283a917ce 0x1ea430a44d1899e)) (q (w 0x20625fec6551307 0x300643d8bff819a 0x223c1fc87f909a2 0x148a1fccbdd1192) (w 0x165c2d088bd0ad2 0x195a268c3ab074e 0xc4412d823b0b7e 0x134c46286510c9a))) (q (q (w 0x30164668c03899e 0x1282603c46f0a19 0x2fcc45a4c098962 0x3014304860b1817) (w 0x247c45c4c05919a 0x247a606c3a90962 0x19846024c0f8752 0x2f7446483f91142)) (q (w 0x23145fb8b5287f3 0x73c16b4bdd8c56 0x304633088cc980b 0x12c425080b5029d) (w 0x6640a74c139732 0x304c23c850b182b 0x24dc4664c138962 0x1bfc48b866110f6))))) (q (q (q (q (w 0x1d6424c4c1786b6 0x20d418880f9182e 0x22e41d4819902a2 0x15bc4324c139826) (w 0x14403883fd182f 0x3a60cc3a70752 0x2314286846b08ce 0xfe444788a11826)) (q (w 0x11ac23380149837 0x306c1d288c50a1a 0x223c1fc88a11826 0x230426885d89827) (w 0x15bc2b188cd10ca 0x303430a88350cc2 0x252432a877d0f56 0x22d456d87450e92))) (q (q (w 0x135c46284b70a02 0x14c410b85528bb3 0x181c28c85b71176 0x158c45e88651182) (w 0x18542ad85690ade 0x25243be87ab09a2 0x197210bcadb0e92 0x5418a84d18b7a)) (q (w 0x22d2606c14f02a2 0x198446684f3042e 0x13d4606421789ae 0x303c4978ada981b) (w 0x5400783a4981f 0x304a60ec4671837 0xe72609c8a1042e 0x307e0a98311062a)))) (q (q (q (w 0x307a52fc60714bd 0x2f6416b4c1f834a 0x30860d2813697b3 0x22f4611c60f10f9) (w 0xff414c856900ee 0x1d246078729106a 0x1442588adb1172 0x2fe443d8133026e)) (q (w 0x69460f800d016a 0x135c1d388c50752 0x1ebc2934299916a 0x219456dc56b0c2a) (w 0x307e25b813697f3 0x2d605a84b71841 0xfe460984b70531 0x1ca460c4c25911e))) (q (q (w 0x12640cb8755027a 0xe941d480e30246 0x65c0a741238922 0x307c61281229833) (w 0x223c14c80b51832 0x53a091c3f91826 0x22e425681370212 0xa6405a8c190246)) (q (w 0x2d644783f91826 0xe9c1d4856f07f9 0xa663bc8b088247 0x38c099805117c9) (w 0xea445c8499034a 0x1cac3d48655074e 0x259a584c4b10f66 0x170c2ac4be58556))))))) (q (q (q (q (q (q (w 0xeac1d48acc9833 0x3096258850a983f 0x309e0d284b70a15 0x143460ec46b1839) (w 0x304c1fc81a5118a 0xa5454940b5816a 0xc441a389b902a2 0x2f4a609c8c517b2)) (q (w 0x7345fc4c2997fa 0x2cd411d4bf9874a 0x307c46085191422 0x305c30a87a91316) (w 0x2846432888f118a 0x284259ac56f0c29 0x7540e783a50176 0x54205dc60f03ae))) (q (q (w 0x304c16d819f0622 0xeac1d38ada9423 0x28443088be895b7 0x22f405c8adb10ca) (w 0x6cc05d88bd17f2 0x2d43fc83ab074e 0x2a2446040b987f2 0x89410d857903ba)) (q (w 0xff443280510556 0x1ecc4c5872b15d6 0xea42b486150f52 0x54a05dc8bd074e) (w 0x183c16e82c3058a 0x2d43fc80b90176 0x15a461440b987f2 0x28461d484a91172)))) (q (q (q (w 0x21ec05a8bff0ff1 0xd2c32740b98172 0x129a327c6070c56 0x16b43274adb87de) (w 0x2fe62b188c08c9f 0x2e605c8c111141 0x54460683111259 0x2d4c1c18bdc97ff)) (q (w 0x23143158bff0292 0x300405c83f90c16 0x22f205ac0b50ff2 0x13cc3048a111712) (w 0x2afc18a81528293 0x2d605a80b907f2 0x1e0205cc62b16dd 0xea424c4a118cfa))) (q (q (w 0x2f7615a8ad89713 0x2ffe24484390915 0x12e4606c6030c35 0x219260bc8c91827) (w 0x159c60f4c2b983e 0x30ae2c18c2a985b 0x307218cc31917c1 0xc640a84be1918a)) (q (w 0xfe425d8be11326 0x27721fcc0b51192 0x1cc260ec7890e56 0x1cac1fe4c2f856a) (w 0x30ce27884869863 0x1fe261ac58310c9 0x2f4a600c3f91802 0xea461bc789136e))))) (q (q (q (q (w 0x15dc61588c09873 0x156c51a88b91872 0xfe43fc8c0113b6 0x2d644780b51192) (w 0x11bc41a819d0a1d 0xa3c37f87db13f6 0x307c0f28b430f16 0xfe645e855b0752)) (q (w 0x15f41fc85771181 0x5521fcc4af00ce 0x17cc23b865b06ea 0x4645aa41558632) (w 0xfe445081550942 0x49405a8011111e 0x12c25043f9895e 0xfe461a404b893e))) (q (q (w 0x10c60a813a87f3 0x4402584a508ee 0xfe43fc84b3021a 0xf94252413b816a) (w 0x300625784c887f3 0x185a615c4af0c3d 0x4ec6154c35895e 0x30e628c8bae8277)) (q (w 0x153261dc4d716e5 0x18642f58c3d8b6e 0x160c30c4c3f8aee 0x2194621c6051883) (w 0x21ec3aa8787185a 0x12d445a8be301aa 0x24a2622c4bb0ff2 0x20d4071886500d6)))) (q (q (q (w 0x247c5c48c2d0ff2 0x1d1432a898b17c6 0x31141d4847f16e6 0x305408281769253) (w 0x18c0954b898022 0x5ec0ce8bd4982b 0x1d643528a4317ab 0x1fe407883a917a6)) (q (w 0x54c04c83151712 0x22d42788013029e 0x231426b84cf1252 0x142a04ccc450022) (w 0x2f4c3ac86a517aa 0x1fe2494c3a901e2 0x532494c92917e2 0x2f5c2834b898632))) (q (q (w 0x24a45c44bd58e52 0x230462280110132 0x2d409d8c3f1172 0x134c0a94099911e) (w 0x252461d413b8c5e 0xc44601815289a7 0x1824279813b0ca2 0x2f62494c0b50022)) (q (w 0x69406d887b0692 0x206406787f9118a 0x4141c181769713 0x26940a680970332) (w 0x21ec00888c50622 0x194440c88b501b6 0x4ec06d887b0c16 0x2e2445082170022)))))) (q (q (q (q (q (w 0x22d440c80cf0ff2 0x26446480b51252 0x4ee2f98650812f 0x304210bc5f30095) (w 0x24a604c88c9012e 0x15bc30a8b310245 0x14403588651713 0x303c271881897b3)) (q (w 0x22d40998105106a 0x69425884b71172 0x6945ec813d17b2 0x2fc6278850a97b3) (w 0x143c2e8c5d1073d 0x54c1ba865d0622 0x300e008819f132a 0x18c0958bd50d41))) (q (q (w 0x133c4ca81a70fb6 0x20d440c814f02fa 0x44601883501d2 0x24a44508bd90ff2) (w 0x232405a8097119a 0x18520a7c88f0132 0x8d459e499597f2 0x26525eac8c5029a)) (q (w 0xdd432e87a90b6e 0x12a445c8bd30caa 0x11c25349958752 0x12f408c896d02aa) (w 0x2f645ea87f9132a 0x53c00888cd1192 0x26404b89291142 0x52204bc88f016a)))) (q (q (q (w 0x26633088cd0c56 0x206404c80cf1169 0xaac56f4099911e 0x15bc2b188651182) (w 0x1ea45eb86150ab6 0x2f4c3aa86550e52 0x2fa41d484a91172 0x26604c88a1111e)) (q (w 0x2d63d584d31611 0x2e4208cc34904d9 0x219446082ab118a 0x15a42b78563117a) (w 0x2d430a81a50ab6 0x66428640b5896e 0x247c5bd883508c2 0x1ea43d986550e56))) (q (q (w 0x12c445c83a90c2a 0x1fe405a88a10bb2 0x24620a4c88f0132 0x30440a7c6070b42) (w 0x5242b488bd0bb2 0x2643fc80b51142 0x168440d4099911e 0x69430781cf0a62)) (q (w 0x69433088a0816b 0x5560328b888293 0x134e43281a30fb6 0x19c5c440b5816a) (w 0x87402080748bb3 0x228415581a7044a 0x2f9c45a8a030cc2 0x73c29885a1119a))))) (q (q (q (q (w 0x2d43fc85d910ca 0x4c5f040b58c1e 0x26405a850a8bb3 0x134c0e782dc816b) (w 0x17e430780990a16 0x2f9c3fc44d3816a 0x122445a44d389a6 0x26405a85f709a6)) (q (w 0x68c28840b58c1e 0x19423087f90fb6 0x48e0918b7b00ce 0x219461687890e56) (w 0x156c2b8857f1182 0x2d604c888f016a 0x1852269c7b1183d 0x5243fc45f98ad6))) (q (q (w 0x1e4c232859f00c6 0x102c35f86c10e72 0x48c0e04405880a 0x9242308511080a) (w 0x149c2918b7b07fa 0x1eac3d987790e56 0x2d445e85690c2a 0xeac1d380050752)) (q (w 0x3042002c2cd0132 0x1eac4a48b7309e6 0x228205ac4d70c2a 0x5243fc80b50176) (w 0x149c27981b3119a 0x1eac4a4877916e6 0x135c1d583a70c2a 0x2ee00285690a3a)))) (q (q (q (w 0x175413b89a51295 0x183c46285a10bbe 0x2ec45e80b50ab6 0x2d660880050a0a) (w 0x5ec3da86a51829 0x177c2d28b3c8247 0xb0c18d4405918a 0xe5c15283951452)) (q (w 0x183c20288c50536 0x3a409186150ab6 0x69c3fc88350fb6 0x2d445081a5033e) (w 0x25c28280bb117a 0x306a05ac005111e 0x134c43240bb8026 0x156c2b8857f1182))) (q (q (w 0x87413c83a08247 0x73c13689b9052e 0x11bc3ed815510ca 0x2d404c88c50a1e) (w 0x1762091c88f0246 0x30420aac467118a 0x10d40aa429b89da 0x2d404c850e82ab)) (q (w 0x48c450829b02aa 0x5542874123800a 0xe8214dc29b0637 0xaac3ab83979212) (w 0x13ac18d4405918a 0x17e43d5894916e6 0xa6c450840510ca 0x26405a8123117a))))))))) (q (q (q (q (q (q (q (q (w 0x2ea002c00509ae 0x9d42ed40b5918a 0x48e08683f88177 0x302a14dc9870c29) (w 0x18c426a431b800a 0xc6c04b847307f3 0x2d42358506812f 0x25e04c8097129e)) (q (w 0x143c0a480cd0ff1 0x13cc2758155119a 0x1443d8099012e 0x1972002c8190636) (w 0x694287409788b2 0x5562c1861e8133 0x232218dc4770095 0x2fb2202c0050c36))) (q (q (w 0x180c605440b9292 0x232420284d38c0a 0x28cc4604405800a 0x35443d8605188a) (w 0x1fe444784af1172 0x101425a88b50976 0xb52002c0051192 0x18ac52f44058656)) (q (w 0x176610485848a0b 0xe923edc5bd0bb9 0x127a447c06b00e2 0x12b44b448c187de) (w 0x247e23b84a09233 0x223a494c62b1475 0x223e002810f174e 0xa9415582c7141d)))) (q (q (q (w 0x23141b783a11726 0x42c5cf496d800a 0xea45fe8498930f 0x14ca514c8b9132b) (w 0x6944b64b098b4a 0x195c2de80b492db 0x168432684f509da 0x198446686070c56)) (q (w 0x16d25b9c96d1142 0x17d432d4b7b84d6 0x2e461c089471713 0x2dce5b98bc11191) (w 0xbf25cfc2d10e61 0x134c5c64bd586de 0x19844b688a089a7 0x12125ebc4d31192))) (q (q (w 0x22d25ecc4f30c12 0x233440c8bd901b6 0x169c05a4be197ae 0x13cc48d8473129e) (w 0x23345f08bef116a 0x13cc48d40b597ae 0x2d65fd80b497c3 0x23145eb8b3f1199)) (q (w 0x2d600280b510f6 0xb725ebc1f905f5 0x9c09c4be98c22 0x68c447807697db) (w 0x43c5f68139026e 0x305a447c005016a 0x25b64b688a10cc2 0x19342d489791549))))) (q (q (q (q (w 0x14462862b09e6 0x23164b688cd0c12 0xb724b6c5771381 0xb725f7c2c10c1e) (w 0x28a25fcc2c10c16 0x15a45f6888f01c6 0x2c45e84d31192 0x2d44628b7307a6)) (q (w 0x1d442058818911f 0xea409980e30932 0x2dcc1e98027116a 0x23340a480b5118a) (w 0x1416082dd0c16 0x2dcc4f284d31192 0x12c445c80b5118a 0x231445a8bf3111e))) (q (q (w 0x5261c082fe816b 0x273a1e9c1cf17dd 0x1db2205c41308ce 0x2364009800f002a) (w 0x12841f48b6a89a7 0x2b437a488f894a 0xbac5ba82ef06ae 0x73c16182d8916b)) (q (w 0x231614a8952917b 0x88e0fa82970445 0x29b41ed820b07f9 0x18be31789b291b3) (w 0x7624a9c0cf102d 0x9ac0f649b38056 0x1f720f6c53f0a86 0x67c56b47dd8a32)))) (q (q (q (w 0x27960cf8ab8939f 0x28a606480dd0ced 0x3c00980150f31 0x25e44fe4ad7900e) (w 0x96c186823a96d7 0x12925b9c6510c9a 0x1f725bac10f0962 0x2b540e147dd8aea)) (q (w 0x1b6c33986bb01f6 0xe424c4bf38dbe 0x1ea437f865505de 0x1c425fdc0fb0f6a) (w 0x6bc2024c03858a 0x251424d44058356 0x1082605c3db14da 0x93c10d4c0f90b2))) (q (q (w 0x19c1dd89f09823 0x15ec2b9884710aa 0x29042a14c178ab6 0x305c42b83db1483) (w 0x28c42ad885310a2 0x6c40d689db144e 0x2df260bc0e30c0a 0x26e44f64b7d86da)) (q (w 0x1d4c607860510b2 0xb6c60b89070582 0x2e32607c6050582 0x303c3f78c178c0a) (w 0x6b41ed8542981f 0x6b458a4c1b8362 0x18442724b158356 0x307e1dd852689cb)))))) (q (q (q (q (q (w 0x216a616c1b10356 0x7f45254c3b8cc2 0x11bc0d180a69497 0x198459f885c988b) (w 0x303e607885b10b2 0x303e6078aef1099 0x252a623c0430949 0x2e0c42d4c498b4e)) (q (w 0x31362b788469897 0x215c0e785a11775 0x182c2b4856310aa 0xd1445f4bbb8ab6) (w 0x31465dd8c4c989f 0x2f44629c355157d 0x315e486898298ab 0x303c4258c5118aa))) (q (q (w 0x312e3058c4b18a3 0xbba62ac5fb05b9 0x6b462cc61517b6 0x66409b4c5b835e) (w 0x38c07c882b18bb 0x212a62fcc0f1096 0x132442d8c0f18b6 0x312e625885318be)) (q (w 0x312c2648bbb10b5 0x132442d8c4b189a 0x4c00a87109897 0x18845544c4d801e) (w 0x1eac37f873117a2 0x4ca62fc6150f6a 0x1b5c0cc8af500a2 0x38c07c87b51056)))) (q (q (q (w 0x212c2b78c5b0c2a 0x6bc62f4c61981e 0x31844238bbb0362 0x12ec42d8c0f1096) (w 0x2eee62584b110a6 0x312e17780f110a5 0x314442d860b17d5 0x216c305861897d7)) (q (w 0x3c41774c5f98a2 0x24345138c4a98c3 0x6b403382110d9a 0x303c42581ab035e) (w 0x216c5dd87ef0c16 0x30da5f5cbeb18a2 0x214c61bca6d07b6 0x15ec513885510ae))) (q (q (w 0x317c5f588470b02 0x2eec3f78c5110b6 0x182c607884b035a 0x2eee0ea89f88af7) (w 0x2e0a5f5c0f118b5 0x16c432e4c4b8c0a 0x317e0d283a098a3 0x318e0d881af0e61)) (q (w 0x3c44288c130fdd 0x1bfc3bc82ef185a 0x215c60d878b0f0a 0x6b42be88550aee) (w 0x156c607884b035e 0x3182632ca3510a6 0x276a630c1af035a 0x151c42b4c6598ca))))) (q (q (q (q (w 0x151a633c5b10b6e 0x196c2d885f316c6 0x151e0d881ad0cba 0x15ec42e8c651875) (w 0x4cc0d087d28af7 0x2bd4071805100ca 0x6b437f86d705de 0x212c2bd884d035e)) (q (w 0x6945d441a1981e 0x213442c8b6116c7 0x22f411d4b618af6 0x7d42d28c699372) (w 0x14640e7821d0a62 0x215442382ab0c1e 0x21642ad85690ade 0x15ec4268c6510b6))) (q (q (w 0x8740fa8c6898d7 0x213442c82ab0b4a 0x183c0e785310af6 0x2c5442385750a32) (w 0x1fbc30a87b50dae 0x319442d8c6b16c2 0xb640128c0298d3 0x8940fd81f51372)) (q (w 0x15ec4268859043a 0x15ec1cd884c9807 0x10c049807498db 0x16ec1118557050a) (w 0x73463689b903ea 0x184415585791806 0x31a442a8c2d10a2 0x2f4458a8355108e)))) (q (q (q (w 0x1bfc36b87791056 0x316c3da87ab01d2 0x213442c8c6b0c2a 0x216c5b087ef0af6) (w 0x10e607884b18ca 0x212a03ac0e3094d 0x319442d8c0f17d6 0x183c1a088bc850b)) (q (w 0x29ac5318710962b 0x894020860f10fa 0x2c54462857f043a 0x73c2bd884d10b2) (w 0xe640cd87d28e23 0x2b0c57a828700c2 0x3a43da882b0dae 0x15ec4268c5b0c2a))) (q (q (w 0x215c2b28c0f1096 0xe66632885b0086 0x1843e9819b14f5 0x26e441586d715ea) (w 0xe6407180e90f6a 0x213442c8c5b0c2a 0x1594607884b0af6 0x319442d804310ae)) (q (w 0x6820cdc711108e 0x216c02188570aca 0x159430a87b518ca 0x10c42b8711108e) (w 0x2f420d0cc6510b6 0x1fbc0cd835518ae 0x1594607884b0342 0x10c42b8711108e))))))) (q (q (q (q (q (q (w 0x151a0cdcc6510b6 0x2f44177835501c6 0x1ed43d486ff1316 0xa1442981af035a) (w 0x10c42b88550aba 0x303c4258c6510b6 0x21542ae86150336 0x216c02188570336)) (q (w 0x28b44dc404398ca 0x6940cdcba90eae 0x213402187ef10b2 0x24cc2da40438af6) (w 0xa161b789988343 0xe66085806b0265 0x101602184051091 0x6ac0d7863d05a9))) (q (q (w 0x25d463180431092 0x119c0fd83ec8a8f 0x2e4c2ee85510aa6 0x1464330884d0b6e) (w 0x15a442b884710aa 0x124442c85630ade 0x151c3d586150ab6 0x306c519885683f7)) (q (w 0x216c30185470f0a 0x21422a3c85103f6 0x156c0fd885b1356 0x36c40741fb8a8e) (w 0x7ec2a3c0431092 0x15ee18e839a83f7 0x15ea31ec97713ad 0x2b0c16a8355050e)))) (q (q (q (w 0x1bfc36b867d17a2 0x10c42481ab035e 0x1c462f9848c8af7 0x7ec42e84b71311) (w 0x3e4415854710a2 0x1f4e0d781ad05de 0x1fba415c5bf1531 0x4ec54a47d38fa6)) (q (w 0xc7430484b709e6 0x1f4c37c897505aa 0x151c42881ab035e 0x10c42481fb10ba) (w 0x2f7c426413b8fde 0x10c424880f0652 0x2afa3e9c4f3096e 0x24b448d825b12f2))) (q (q (w 0x215e279860910b2 0x151c42881fb10ba 0x212a09dc13b1096 0x1bbc4868c6110ae) (w 0x13cc496831d05aa 0x214430481ab035e 0x21240fd885d0a8e 0x30f209dc13b0086)) (q (w 0x30ac42941fb8aee 0x284420248578276 0x180c428855b185a 0x17fc42e860110aa) (w 0x15b4616440590ae 0x3545c187ee8c07 0x2124202813b10a6 0x2aec42844058086))))) (q (q (q (q (w 0x4ec429840510af 0x214c2c18c2a880b 0x19c4f8485b8276 0x21543f783bb0ada) (w 0x186430f86010966 0x216c423813b10a6 0x10c06a884890fb 0x17b42f784a29237)) (q (w 0x246c3f784b31706 0x180c3c0857b1096 0x156c2be857710aa 0x213409d885310fa) (w 0x215c42d8847080a 0x3132202c13b10a6 0xc744c244a390b2 0x43c177884a8af7))) (q (q (w 0x214c0d781ad01c6 0x151c42846038276 0x6ac2a3c2d50fa6 0x1f4e0d780431092) (w 0x319a423c355161d 0x1bbc1ea86571316 0x6b431587d3094a 0x6b609d88530362)) (q (w 0x180c37c89750a8d 0x21240d581af035a 0x4ec42984b10086 0x6b6066880e8357) (w 0x10c42481ab0fde 0x6be237850e8357 0x6ac42e41b18346 0x6ac2028c3a8357)))) (q (q (q (w 0x195c2db83ee8357 0x18c4202ca390636 0x143c521846b0946 0x6ac42681a50962) (w 0x212209dc13b10a6 0x4ec3f78043035a 0x2d605a87f88087 0x1c0209dc3ab0e5d)) (q (w 0xeac38141ab8756 0xeae1d58516835b 0x2d2251c5ff1295 0x184448c451797c6) (w 0x180e2ae8a888a8f 0x2be2380caeb0169 0x15e41114703855e 0x1cbe30788bc8447))) (q (q (w 0x1eda3e9c4ef1221 0x18ac43347b78302 0x1fe62ae8afe8fdf 0x102a407c6111695) (w 0x15b4569440b883a 0x21263058b52883b 0x203a0a2c5610289 0x137c57b480f88ea)) (q (w 0x19ee213867a9097 0x172a426c37f1539 0x15ac47545cb8c16 0x14544d848518aca) (w 0x10c0658ace90a7 0x215e2b78bac90ab 0x50242cc0671341 0x195a0a0c7850bd2)))))) (q (q (q (q (q (w 0x1bd242dc5e90b86 0x98c18080ad15f6 0x26bc177820f05aa 0xad437f86d70cfa) (w 0xb5237ac04303ca 0x19f437a820f0482 0x1bd60f282b50dae 0x994137866f041d)) (q (w 0x19be0a281e50ac2 0x8457d80ad0ce5 0x1de4486852705de 0x1415a86cf0d9a) (w 0x15840dd851505c6 0x1bd242ec04303ca 0x1bd617180050032 0x10b457386230e69))) (q (q (w 0x1e0429385251146 0x2174108820f0dea 0x1436f86710f1a 0x7942b0844f05c6) (w 0x6ec15a866f0a2a 0x19be02181450b12 0x1cd242ec6270e69 0x21742168ae30c4a)) (q (w 0x149c29282430cde 0xb8c00286f50f02 0x83c0a28589089e 0x14540f285610422) (w 0x1bd64a987f68cdf 0x270239ac5ff171a 0x1cd4452485d8b06 0x1df446c85268e6b)))) (q (q (q (w 0x1d143a4898b0e52 0x194a433c51513ae 0x11841ff487d8876 0x1cd42ff8a229147) (w 0xf6c07384988e6b 0x23664d18540917b 0x2ffc015852d07a1 0x24461ed853e8a5b)) (q (w 0x23bc59749198a2a 0x24ce27684f51237 0x16fc12d8b731549 0x24cc496864d133e) (w 0x23be31588ef1672 0x2112499c4b10361 0x222c405889f155a 0x26163b084fe92ef))) (q (q (w 0xf6c24c49898dd2 0x29b45ad82ee9333 0x268e23b84a69343 0xbba4d8c4d90905) (w 0x37a4f8c0f5057a 0x284602186670d1a 0xf5c24a844907fd 0x298e11f81c4945b)) (q (w 0x1c1253dc28d08c9 0x8fc06980d50186 0x10c03382130422 0x2a2608181368e0b) (w 0x302a54acbfd092d 0x69409e4a9d81c6 0xaac10d4ac3896e 0x3d407d8a10959f))))) (q (q (q (q (w 0x12a45ec4ad381e2 0x2bae611880e95cf 0x125a57ac03f188d 0x3a57bc0eb09f6) (w 0x123257cc46d08d2 0x4aa2f5c5eb0bee 0x22a57fc0eb030a 0x10c0a1408b8086)) (q (w 0x2af60218abc8287 0x22333c0430ccd 0x10c33540098086 0x19de02186768cd7) (w 0x19ca336c0430cd9 0x10c36f46738086 0x1b8602186e08dbf 0x19c236dc0430db5))) (q (q (w 0x10c11846718086 0x255e02189568463 0xa4a144c0430511 0x10c27442938086) (w 0x2c7e0218b1e89d3 0x28a245ac0431169 0x10c5f94a298086 0x202425688e68087)) (q (w 0x12ac25c87fe965f 0x19cc35f44ab965e 0x180462041c38386 0x2cbe33b84108973) (w 0x201e56e88071679 0x262c17785e50a81 0x2d2e3da87a90dfe 0xdd43fa89170fd9)))) (q (q (q (w 0x12825a9c35506de 0x21f25b0c479022a 0x20ac4fe487d8872 0x265e2fa89969057) (w 0x3545d4c0cd1039 0x155e4f48556975b 0x4d2523ca470a45 0x250257ac10d15ea)) (q (w 0xfbc2524941821e 0x7c0e1488f911e 0x9441cf41c385aa 0x28a40d6425184b6) (w 0x1a5a5e8c3db07ba 0x8e41a746978cd6 0x2b45084bd98466 0xbe40f989bc97c7))) (q (q (w 0x10f421b49bd85fa 0x2fae1db8b2e886f 0xf5c24180d9018e 0x77409f4bf387ba) (w 0xad407882ec827f 0x300e62b891697fb 0x852605c5710aa5 0x3e41794c0f8376)) (q (w 0x306e0f289ae85e7 0x30ae0f280e905e1 0x84a616c1830255 0x2efc17c4c3b83ca) (w 0x25144824bbf85ee 0x1bc416a490594da 0x1bc60dd82b5042a 0x30f629889b30a5d)))))))) (q (q (q (q (q (q (q (w 0x1cca528c04914a1 0x19b450884db09c2 0x313632a8bd2988f 0x11c45734c5b8f52) (w 0x13cc304896895cf 0x1c40e6822092d3 0xadc15c8abc98c3 0x214e1dd885298c7)) (q (w 0x31961f080fb0931 0xbaa633c3810cb5 0x1bfc4c58af195e2 0x1854529849498d3) (w 0x31ae0d982d494a7 0x2662636c56710cd 0x19cc3644c6f8caa 0x27bc1fb4c7183da))) (q (q (w 0x6ec16a49ef8a46 0x11e02383ee98e7 0x2dfe2938b7f0a45 0x26c263ac2b705a9) (w 0x19c43c64c778776 0x31e633982888f1b 0x31ee0db828b0429 0x149a572cae508c9)) (q (w 0x180a1e1c1bd0786 0x100263ec1e707c2 0x78c3364c7f80ce 0x3bc33b4c818db6) (w 0xd5432e4c8381ce 0x321e0198bd2990b 0xb5a644c0390ced 0x11bc2ed4c8b863a)))) (q (q (q (w 0x323e03283fe991b 0x89410d8579040d 0x7740d9821a9923 0x19b43c7859e9927) (w 0xe41094c958a46 0x125401b8be2992f 0x18543d48655152a 0x113424c4c99816a)) (q (w 0x19dc1f084989937 0x10bc2414c9d9906 0x52440643c18782 0x1a043cf442f902a) (w 0x150264fc58d045e 0x6746034ca18b6a 0x1bac3ae84e69947 0x1d7620684e68dd7))) (q (q (w 0x2cfe2c88b3f10e9 0x1ecc3958067172d 0x15c64b4b978c2a 0x325e64186770932) (w 0x8b4133833d0721 0x4a463d821303e2 0x7740a4422d824e 0x4a40758213106a)) (q (w 0x144ca82c101c6 0x99e30a87b50dae 0x1364260822d092d 0x19ac20887070d86) (w 0x27741ee83d70cda 0xeec4eb867b166e 0xb341338c97083a 0x25243da86d70e36))))) (q (q (q (q (w 0x1ea432a87ab0ef2 0x33c30a87b30e56 0x1972116c0c301a6 0xcf62db82678702) (w 0x327a41ac89f108a 0x1d0c2324c9f8b16 0x27741ee83d70cee 0x1eac20e83bb0cf6)) (q (w 0x34c30a87b30e56 0x1c04116828f0186 0x8b630a87b30e56 0x19ec59b84c109d1) (w 0x10741dd89d707ba 0x1cac3d587791292 0x13a622680d30f66 0x1042116cb970459))) (q (q (w 0x329633b870198ee 0x8b4653c0cf1021 0x27c42c48b2e845b 0x3292654c1e5028a) (w 0xeec274867b166e 0x1eac3bc8949083a 0x34c22687b30e56 0xe2c10944e98186)) (q (w 0x3b40f1805705e2 0x1b5c35286ff09d2 0x125c5e985170f6a 0x18543d4865501e2) (w 0x205a076c22d194e 0x2a3440b422d8692 0x2bf4446438b902a 0x85413081f08a2f)))) (q (q (q (w 0x8b416b467b8422 0x38c067838a95fb 0x295a652c0ed152a 0x11343714cab8092) (w 0x32be01c8210995b 0x32c607780570932 0x126436181290cf5 0x1b5c65884e90cd6)) (q (w 0x34c3d486550f6a 0xafc19c4cb38186 0x147c323879f0606 0x130426384830a42) (w 0x1eac3e089490f52 0xc0e1ee8498857f 0xce62088c830cee 0x22b406987a90caa))) (q (q (w 0x6dc15f87ab1096 0x185406780c31966 0x1124593451f859a 0x1ecc395851f089a) (w 0x33c57e88b30c2a 0x2e5c0768cb30366 0x277228fc615194a 0x120459b8339089a)) (q (w 0x226a19cc0c301a6 0xce44eb452195de 0x1ea432a87791292 0x1eac42587b30e56) (w 0x6dc0d98b21057e 0x185406780c31966 0x32945cb851f059a 0xf7427440ed81da)))))) (q (q (q (q (q (w 0x1954078849717a6 0x2f9c07686150f52 0xafe1ba8b0e81db 0x7c2076c0ed194d) (w 0x298c0e28213044e 0xd941c841f18cf6 0x7141148227048a 0xd241d1433994c6)) (q (w 0x13a61c3838a86cb 0x1b0c35f83db03e1 0x34c094866b0ce6 0x3c407380ef0752) (w 0x3b41668a95092a 0x1ea432a87b50dae 0x112420843a98c2a 0x320c0048c9f164e))) (q (q (w 0x124c07380f1074e 0x2ce05986dc81cf 0x1ecc395848107f9 0xea424981290c2a) (w 0x85414784648a3f 0x103459388170672 0x1c2c24980eb01ce 0x19ac33986bf0e7e)) (q (w 0x39e16680f101de 0x19ac3b080eb09fd 0x39c201840701de 0x1ea4076851f0906) (w 0x25243da86d70e36 0x18543d9872b0f56 0x30c06980cf0752 0x13a2073c129024e)))) (q (q (q (w 0x33c07380f101c6 0x32c2073c0cf1032 0x1b0464b867714c6 0x4a63b584fe824f) (w 0x34c0618995024e 0xb3407687b50dae 0x19540738499089a 0x18541d484c10f52)) (q (w 0x113426084fe8673 0x18a43cf44078932 0x147e26f841089d3 0x205c385c06715fd) (w 0x1ed406786a50672 0x1afc0f843398c2a 0x206633586730d86 0x126403383db07ba))) (q (q (w 0x195406980c3132a 0x18543da86d70f52 0x182c3078ab493bb 0x92412282dd0c8e) (w 0x1b7c14482150366 0x1e7c0ef82b30576 0xf740d686730e0a 0x103c263806707b6)) (q (w 0x1f044a989dd09fe 0x1dac1d48499089a 0x30c0738995024e 0x1b5c3d4865501a6) (w 0x120c16680ed0f6a 0x18543d589490672 0x2bf61db841093bb 0x1b5c4ca8127115a))))) (q (q (q (q (w 0x252424182cd0f6a 0x1ea432a8af70f56 0xce44ee870b0c2a 0x34c3da86a501da) (w 0x39c24c844d0186 0xea430a87a90caa 0x49c3b584068673 0x195406980c3132a)) (q (w 0x18543da86d70f52 0x91c0504407859a 0xaec36f828d042a 0x13fc20784c70f3e) (w 0x6440f881df011e 0x1a1435986c30d7e 0x6b433586730e0a 0xf6c1f983dd0256))) (q (q (w 0x1a94203848300ce 0x33c3d589490d16 0x49c3b58499089a 0x195406980c3132a) (w 0x18543da86d70f52 0x227a0c8c387059a 0x5ec284428d9272 0x31fc25e812b08c2)) (q (w 0x184c26b848100ce 0x1a94092849108fe 0x18543d9872b0f6a 0x14261b7839c880f) (w 0x1a161088a630425 0x120c1db88250821 0x25240c88af7080e 0x126422680cf0f56)))) (q (q (q (w 0x34c0618995024e 0x1ed436b87a90caa 0x39c19c82cd0c2a 0x39e65380ed0752) (w 0x222a076c947105d 0x49e43b882f15c2 0x1e720c8cc070fad 0x92c2cf4339802a)) (q (w 0xea64f084828497 0x1b62203c40f09cd 0x4c19c46b38ce6 0x39c4ec4339801e) (w 0x223449e8a8681cf 0x2a1a36cc5911166 0x1b2c0f847058b22 0x26561d581ad0d6e))) (q (q (w 0x2776445814f1105 0x2c861de83d7165d 0x21da5cbca8d0519 0x20825cbcb9717aa) (w 0x201c4054bd5829e 0xdbc17c48078fe6 0x31fe4b5881697cf 0x5a2aac1ff0aa9)) (q (w 0xdb411d4c978216 0x32962c882f906ce 0x194c58e859715a1 0x136c2708b2e95a3) (w 0x645964b1d81b2 0x6400f8214965b 0x6400f8b409963 0x138c1608c9905f6))))))) (q (q (q (q (q (q (w 0x38c26b86d9111a 0x18543da86d7152a 0xf5c58e822c8db3 0x22b426b860b125a) (w 0x14342308400845b 0x138c64c80191683 0x20cc0cc822d1166 0x2d43fb86d91756)) (q (w 0x1cac056848109ae 0x195424a80370f66 0x8b654a86150f52 0x227a36ccb191029) (w 0x77436c4cb39632 0x326400c801f0422 0x1ed436b8a9501c6 0xf5c58e46d98c2a))) (q (q (w 0x1b6406c8009193e 0x125401b80ad016a 0x2a5430a87a90caa 0x32d60cc8c068db3) (w 0x32de3f5880d0f9e 0x32d64228cb50fd1 0x32e62c6858b0f3d 0x32de658828f196d)) (q (w 0x1ed436b84d71932 0x1ea432a86d91756 0x2cdc4764cbb8c2a 0x135c0a783d7163a) (w 0x32f601b80ad0902 0x1b6c0db83df0359 0x32e4107879f163a 0xd6417282e90c52)))) (q (q (q (w 0x5740ad839106ae 0x19b433b84e309b6 0xdc05680d90ce6 0x1eac3bc8cbc82bb) (w 0x18543d48655092a 0x202a172c0b5152a 0x57414782e5196a 0x1b645d58cbb09c6)) (q (w 0x135c07380b5045a 0x1ed436b871b152a 0x18543d48655092a 0xb960d282e082bb) (w 0x85226dcb050fea 0xeec40c46d98486 0x2c7440948198042 0xf5c1ed88190906))) (q (q (w 0x38c05a813300a2 0x1eac4a487b50dae 0x1ea432a8495006e 0x2b444387f30c2a) (w 0x146445b4cbb952a 0x6940994cbd8a6e 0x1ee42bd87ba997f 0xf6c33d457b8906)) (q (w 0x3302661c3f51983 0x202c0d2813300a2 0x13e048804e9983 0x23e4048c5711871) (w 0x2b8441e4cc591e6 0x1bb409d4cc7912e 0x13a2664c3d707b6 0x13a61eb8cc90dda))))) (q (q (q (q (w 0x18846628b8b1041 0x36c1ed8bd10f3e 0x6ec168866107aa 0x135c05a86150f52) (w 0x299e53388f8998b 0x7745ea8cc991e6 0x198415b8289041e 0xc7c2618736856f)) (q (w 0x2f4415b82d50f3e 0x1b5c3d480db07b6 0xf5430a87b50cfa 0x32406e86731452) (w 0xade05a866109ae 0x2c6c294824b0f75 0x1eac3bc8cc5056e 0xdc51487930c2a))) (q (q (w 0x92e3308481016a 0x19841258409080d 0xdc514875f01b6 0x16445b5424b816a) (w 0x101e2c88978856f 0x102626f84d90e65 0x19b41eb89798cca 0x32406e8a290f96)) (q (w 0x225c5f388a896d7 0x209405a8b6a97cf 0x92e01b80db0496 0x208a5b5c6611991) (w 0x181c2d085370a32 0x2dac1da8821198b 0x189c144821303ba 0x2f441db87330f3e)))) (q (q (q (w 0x36c1eb83db07ea 0x18543da86d70f52 0x19b416881b307aa 0xdc06e80c90ce6) (w 0x25241258483016a 0x1b5c66186150f56 0xdc33586c30f6a 0x120c05a80c901ba)) (q (w 0x18543d589490496 0x120c1dd80db104a 0x1ea432a84950496 0x18543d58949152a) (w 0x1e7c311866496d7 0xf5c5e883b70e66 0x3243368cc985a2 0xdc51487cb01ba))) (q (q (w 0x12541258483016a 0x252454a87a90caa 0x2dac41286150f56 0x1b0c6614b6b81b6) (w 0xdc3da86d70cd6 0x2a543d48655092a 0x18543d589490906 0x32406e8b6b016a)) (q (w 0x1ea432a84950496 0x31d25b5c615152a 0xeec5b54c758646 0x195424a824b0906) (w 0x25240738a950f52 0x2772125c6150f56 0x57a5b5c4d702ba 0xcb4123839102ca)))))) (q (q (q (q (q (w 0x330c0c081c514c6 0x19ac33986c30d7e 0x120c0108be30d2e 0x92c07380b516d6) (w 0x1c6c0568661070e 0x25243da86ab0dae 0x195424a80370f56 0x59654a86150f52)) (q (w 0xf7c0b588471109 0x56458e888b08a2 0x2b407380b502ba 0x125401b87b50d62) (w 0x2a5430a87a90caa 0x240c08c9f13ae 0x2d400f8be30d2e 0x19841c3824b01ce))) (q (q (w 0xdc3d58949015a 0x18543d48655092a 0x1f5a196c165152a 0x144143828f188a) (w 0x77450d8211041e 0x2ce444285b70ab2 0x149c57085130a2a 0x12043f988771116)) (q (w 0xe1c12580e702ba 0x1de43da86d70cc2 0x195424a83d50f56 0xcb40b286150f52) (w 0x1eac4a4816513ae 0x11440b5415d8c2a 0x56e0ad8159163a 0x16444418a3d112d)))) (q (q (q (w 0x5ae3118bf282cb 0x19dc3e586650c8e 0xfd440c432d816a 0x56c19643df87b6) (w 0x89c122824906c2 0x1afc64f81c50452 0x19b433980090e1a 0x2d400f8be30d2e)) (q (w 0x25243da86b1015a 0x125401b87ab0f82 0x2a5430a87a90caa 0x1b143e5897882b7) (w 0xf5c1ed867b0d96 0xd865cb8816865b 0xcb2116c22d10f1 0x2d464c88250032))) (q (q (w 0x125401b87b50dae 0x2a5430a87a90caa 0x25f465d432d82b6 0x201c3618cc109b6) (w 0xcb406c84e30cd6 0x2b407180b5045a 0x125401b87b50dae 0x2a5430a87a90caa)) (q (w 0x1f2c332415b82b6 0x18941928646865b 0x56c1ef8482864b 0x1ed436b80ad016a) (w 0x125401b87ab1292 0x2a5430a87a90caa 0x19dc271832c82b7 0xdc05680b517c6))))) (q (q (q (q (w 0x2a543d48655092a 0x7741b040378c2a 0x7c37282110c86 0x135c01b80d90032) (w 0x1ed436b8a9501c6 0x56c30a87ab0ef2 0x1eac4a4815b13ae 0x57412580e70c2a)) (q (w 0x56e201875c806f 0x5764d7820b0801 0x1cdc2738357084e 0x6ec5e8879f0986) (w 0x92e240875f056a 0xcb610781df0db5 0xb541c68327063e 0x9a41384361856a))) (q (q (w 0x10c144835903be 0x1e7c1db8b210c4e 0x16cc1258bd10906 0x252437f83d707b6) (w 0x32e43d9872b0f56 0x19dc3cd86730f52 0xad430a87b501b6 0x22d2125c1b50376)) (q (w 0x92c1b0426983ca 0x1ed433e86d70cc2 0x18543d482b51972 0xc1439b424b8cda) (w 0x25e2228c4c306c3 0xad465c80e7016a 0xf5c3e586150f52 0x90418286da8b67)))) (q (q (q (w 0x85416a879f03be 0xfd4664813b0422 0xf6c2d9848313ae 0x25243da867d0dae) (w 0x1ea415a8cb90f56 0x1f2c339866d0c2a 0x39c05a824b0cee 0x181c32585368497)) (q (w 0x3ec07a824a8b67 0xc7c144832c8497 0xc7e15a82d5064e 0x572193c20b135d) (w 0x139c39b8427060e 0x36c3af84810986 0x26bc131821282bb 0x1044313804303be))) (q (q (w 0x57424183f5076e 0x5761eb82b5036a 0x120c12083f50429 0xb5418284510676) (w 0x57606d82b502ba 0x10243118afd0905 0x32e45e8879f02ba 0x5761eb8707056a)) (q (w 0x1f8a120c0dd0495 0x53c65a424b980e 0x184c125850b097a 0x23ac49f883c8497) (w 0x2e441f43058b22 0x32f42d98519134a 0x16443038a5f0b42 0xc141ea8a67065b)))))))))) (q (q (w 0xe44310817b0496 0xba417386650f3e 0xfcc050821303ba 0x2c7424183b507ea) (w 0x8ac1228247011e 0x714531823d044e 0x1ea4248847f0366 0x1a2c36b871b01f2)) (w 0x18543d589490f6a 0x19b434386770f96 0x19cc09d83d70d7e 0x23e1ed80fb01ea)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,80273342496796),(18,103366240837765),(27,415984427043277268429660667945),(29,128450951049373550557331463),(33,28317776298909169624835092882556359134184931999748),(35,126457663250575),(37,118761685926023),(39,59847953106111429574983815),(58,118211594469399),(61,15385147562957692182545),(69,389300641935207681905832873525591345864708),(71,760208340719792596186512355786644578316902760331750858756),(72,15504023750),(75,14027448510),(76,118761216024729),(78,113260906021007),(89,562193327914918579519153949902667639914519),(90,548888),(92,16979976351),(93,1071986467646464175),(114,1396149973036507155),(115,6198651001501764984857),(118,6752319076777224208414),(137,9150553421901131186296),(140,1139516820744904864),(145,972895730904801415),(147,810716106271916062),(148,1837520880809918494),(157,222108194734179),(159,1071983720074371111),(160,15348794508416570376279),(161,2150128559605231334346751075393563),(162,13208364209366676987945),(163,1270082716897075218),(164,824256599485046934),(167,16980418780),(170,16711876777),(173,1567320846287626268),(174,93413868217139715783536983575766466803273419357285622758247848112160608763908),(178,8412584580307279593524),(180,2048756128993477166661839752503318),(181,56494725426624670650230898230787850269),(182,9224421502574499651762),(191,3984965149814021595172),(200,990890884805853200),(205,128655813943456),(208,33551602609416438540681262),(213,218259904036963),(214,224307217989731),(215,14496825489),(216,14496768145),(224,10773132750418941878276),(225,51177306242105847302383458256748167174),(226,10773348927599370608644),(237,9003038028203050729604),(246,7261830578286269596025549368918022),(247,10847144907794660253702),(248,3300910509964962717898521519793856967237222404),(253,16711999714),(267,138003206561927),(273,127005338443912),(278,261356964478320346410344166521689858187288),(280,1806001728584532012),(283,8781695134059420057773),(288,27916242340563100627303239591154491415),(296,1067459227310989472),(306,13208337187768912715823),(307,15973408927),(308,421967749342159461738282148311800379129860),(310,106115489931424),(312,130870278536229392593764366),(318,131403921899695),(321,855780147206545558),(322,106115154387104),(324,14905446628855839596585),(326,8117436687227991064630),(329,32038895664264827462058000),(332,23958855784),(333,22885113960),(338,128655813984433),(347,139104194322604),(351,139103724642463),(357,100067639189659),(363,12617949348),(368,139101174407328),(370,139101174407321),(377,257522661221262928768196198431),(385,188022327001095),(386,1026915279886385182),(388,7084351412871190749207),(389,126035017979635242799349786),(395,138004615659709),(396,1532059),(397,120411020517511),(399,549962107977742960760864975076935606804516),(402,14020088505352482938909),(403,93694038664126020339408905),(406,344407298344077031622976164445010954453022),(412,8634058124478226268212),(414,15503646879),(432,1837536825943212093),(434,1139516820744962208),(436,1053948428495978655),(453,815234000221552668),(459,1053948427489345696),(460,824251651280019591),(466,80273342496835),(468,12544812889799756783668),(469,213861857525859),(470,108311694327940),(471,109411205955716),(472,116008275722372),(473,124804368744580),(480,107606942200102012205047885),(481,107598235323386772274356229),(482,11953940565911115702276),(487,116561924366468),(488,125358017388676),(489,125906363785385),(495,3300651861304249970133699562129378503901200390),(501,126458200178887),(502,117661570228358),(503,126457663250566),(504,126458200121478),(508,120960977617050),(514,1126020317863141582),(515,12819292332),(516,119688268305299409180672066),(517,138554036224207),(520,15053020595190753755202),(522,112709740839044),(524,113809252466820),(526,12101519022650443505689),(527,120406322233476),(528,1139547610627367093),(532,37480722203630075017445425),(535,6567788570245740085276),(536,122407650373614628820762655),(539,130306625085600),(549,13208337187768711651407),(551,13208332683068297371689),(574,981902380739747986),(579,120960776315076),(583,16980312277),(593,139104932954300),(597,977398225181523992),(604,16711983273),(612,16980582616),(616,1695934),(617,981901280825409620),(621,1139516820743962648),(626,959366238378991749),(628,562167075337508041036500018590694557302834),(642,16980418748),(644,106115490046112),(651,1139516263136411678),(653,15436906723),(655,1010196854899861889354893475906),(656,106115019661366),(662,73753072152125359902990501),(665,1062977070777794724),(668,1949907),(675,990910129817165977),(676,131407277514886),(677,100617259638807),(678,1121527164670107874),(679,120960776314949),(682,8560329705973257527431),(683,589330189420618157237992784041),(701,69293230659983334979308758093034594345),(711,139104127295679),(712,235),(713,1396198901773951014),(714,1139539361538760885),(716,13134644787616005505101),(718,1639370194458083372),(719,1639378441399271468),(727,1135037413527748780),(730,201218077605934),(741,139103925969077),(744,8818485025670910410912),(748,1117020816129425449),(755,235303676428338),(757,124809335447748),(764,206716307021865),(769,13208413748962578186278),(782,136904768684213),(788,1819522427433730106),(791,9335183033459048562853),(794,9003029041896664555698),(798,196269604307029),(804,968391031027835033),(807,139103590424749),(809,139104060407996),(810,3383639),(819,1751936540138848260),(820,3481897),(821,1769950938648330244),(822,1787965337157812228),(823,7261835529744121302002566739337252),(824,1751958533056086060),(825,1823994134176776196),(826,3318039),(827,1842008532686258180),(828,945855437886111891),(829,6004321182859828938078344638955526),(830,3547445),(831,106115489980583),(832,14757656497436332810258),(834,6004316231099598000573751083728900),(836,3350799),(839,3219733),(840,3252501),(842,3318037),(843,163424406791147737239764647940),(845,139104663273524),(849,3514649),(850,3547417),(852,3350811),(853,3547421),(855,3514655),(856,3547423),(857,163425616602537183589726994436),(858,3350817),(860,3219749),(861,3252517),(862,3285285),(864,3350821),(866,3252519),(867,3285287),(869,3350823),(872,3449129),(873,154487222747158),(874,31435023104310517017395208),(875,3547433),(876,89464532510089730620424200),(877,1783483730447679532),(878,124826092160020613624643610),(879,1819512527466643500),(880,1842030525603495980),(881,14352044320389790793794),(882,13134568226422339739653),(884,14499618272979467206722),(885,307041169708493860410606764060),(886,14942340130748496445506),(888,257522055762161382530610438152),(890,105563317510208),(891,130857723297873),(895,3547447),(896,8276064955299438619168494907392066),(897,106115489849489),(898,100617462055062),(900,3350845),(901,10330568530181809758233),(903,3350847),(904,1130537661654278340),(909,3547457),(910,3252549),(911,3285359),(915,3449161),(916,3481929),(917,3514697),(919,1031427681311695017),(920,229256362475570),(921,14610298737421724516418),(922,139104932593728),(923,1837536825943212090),(924,3318097),(925,3318111),(928,80273342496875),(931,2941269),(933,107599010100150316762169380),(935,1139539361270259893),(937,100617462079638),(939,106115020202144),(947,756685010740740136),(948,1026900988382969956),(950,954843394345042004),(951,864771401797632064),(952,1134987379439861884),(953,963850593599782998),(954,819735405523927094),(956,3416421),(957,3449189),(958,3481957),(961,2941225),(963,3481959),(966,1643872141999194156),(971,1035908187637710950),(972,684627416702812184),(974,810728206269186100),(975,227057339220018),(976,657604719426961424),(977,139100369068205),(978,3800484190580992409622),(979,138542827675701),(982,3449209),(983,3088741),(984,24093073512),(987,26296534901074886576562205),(988,107598382910851808959569961),(989,126034354072493372836585513),(990,1117012568181407864),(992,3416445),(993,9150409303414520447096),(996,11437373174605322534943),(1001,139102919524565),(1005,127557309161648),(1006,1040457421293019305),(1015,16845897909),(1020,544994935452770340),(1021,76473007690317334391980201),(1027,869278299288141848),(1031,1026939476591943827),(1037,1135033013065130153),(1045,1139539361538752701),(1050,1135034108012314654),(1051,711649014467035166),(1060,9335178529859219923118),(1061,1878069770868924493),(1062,127006546518191),(1063,130857454837965),(1064,1035953266741813289),(1065,107598235332395620796637225),(1066,1823994134915129350),(1067,126455112474729),(1068,83572547723273),(1069,16443564239),(1070,16980582569),(1075,257522661737870855769774653481),(1086,139101979844796),(1095,7969961827022176043140),(1096,1053942930065424534),(1105,1477295583722520584),(1111,981897982156210240),(1115,1035926876180766772),(1117,129757875667113),(1118,1540287703248216083),(1119,1139516271324741790),(1120,8486475169637500305542),(1121,1098978926540431493),(1122,1053948428160475305),(1123,1139511323186765957),(1125,1116972980930379896),(1127,1026920778719633462),(1132,886458763938104537795170590758),(1138,981902380337037398),(1143,139104597344356),(1150,1026937271394050132),(1152,869298644079460476),(1154,463926293265309734),(1155,104465887043734),(1156,128655814025388),(1157,1544791851490902024),(1158,3383607),(1159,18740379517029239962648584),(1160,13208364209916567371863),(1161,3210048751039303434262),(1162,1396149973036736534),(1163,11437373172956055117855),(1164,13208364209916567396439),(1165,1026940575633997924),(1166,972895731106177177),(1167,120411020517526),(1168,1067452076055625780),(1169,1067469668241670228),(1170,134702322122872),(1171,1134995625105424414),(1172,16980123831),(1173,13208364209916567396422),(1174,139104597278908),(1175,2810197),(1176,1116981226327506974),(1177,14429659281),(1178,977373488384475176),(1179,139102986404021),(1180,139102986444981),(1181,139104932921560),(1182,139102986346669),(1183,128658364006559),(1184,972895731307700377),(1185,7969804170244597121076),(1186,2941271),(1187,100617260621974),(1188,3416405),(1189,139104597409980),(1190,990909030104211609),(1191,14765719759),(1192,1130507422466949289),(1193,105558821044249),(1194,136905640345652),(1195,262470492037476332793191841836),(1196,16040542380),(1197,139104663568436),(1198,824256599686299783),(1199,134153036538003),(1200,106115624304809),(1201,129757942775983),(1202,1139548159443738805),(1203,106114684543129),(1204,139102718189781),(1205,990898033041309724),(1206,16980582631),(1207,1026919679208005684),(1208,6198817625339981004823),(1209,1053947328648847525),(1210,3416373),(1211,9297717489193711812632),(1213,3514709),(1214,810736453880905780),(1215,954851641956925504),(1216,963858841211682880),(1217,27649843304),(1218,1765463286771990558),(1219,972878136772599943),(1220,32040039506528530462162974),(1221,3383655),(1222,2941285),(1223,139102718132429),(1224,16980287676),(1225,118761215746201),(1226,402911604467389742150217262020350516969476),(1227,139104060407987),(1228,188023401275414),(1229,869298093920936096),(1230,10957658747848140128288),(1231,2072814),(1232,31133566489222998084861974),(1233,120410953269398),(1234,1139539361270243502),(1235,1387141674270367780),(1236,136901480063140),(1237,16712007893),(1238,134152566751293),(1239,1396149973036736550),(1240,1531292598890307652),(1241,887308094182588581),(1242,9003065050900527833238),(1243,3514711),(1244,1053948428361834670),(1245,89464348029142593159110694),(1246,8633932011042128601238),(1247,9335151503865624019122),(1248,16980582632),(1249,1026926273861558336),(1250,107603732844979536310083652),(1251,130857454665901),(1252,2007278),(1253,1098997070764351684),(1254,136904768676053),(1255,106115489988767),(1256,16845750444),(1257,7895855029175781105673),(1258,1071984268556165296),(1259,186923755470933),(1260,12080291865),(1261,16712007861),(1262,990890882390327348),(1263,9003029041897000100018),(1264,1026919676791791668),(1265,1026920776303419446),(1266,1581215),(1267,1098981675453816996),(1268,8634116660276118233255),(1269,12101532525202183102489),(1270,9298257997024627957938),(1271,32644834507279763107266628),(1272,1396163716931960851),(1273,134152566751405),(1274,1481701871268839432),(1275,92368640614409),(1276,9335097462319832473764),(1277,11437274089914821238809),(1278,16980492478),(1279,1396220891536605206),(1280,6715326459403781218327),(1281,8560320698775009263749),(1282,972894631594852533),(1283,10920927384338228887560),(1284,9224471039422963835027),(1285,8781704148955860033681),(1286,16711999641),(1287,69520245214845787398537369),(1288,19949194611139032089935876),(1289,130307430326404),(1290,16712007833),(1291,1135032458745421929),(1292,130857454641328),(1293,113260906135695),(1294,10920940892388331929625),(1295,8633945525689905315985),(1296,100061262823449),(1297,16712106197),(1298,16712106213),(1299,16712106199),(1300,1842018981268332550),(1301,1040457420756091049),(1302,12619050184275554590728),(1303,62870636662092569238446216),(1304,2040021),(1305,16712106215),(1306,16711868597),(1307,134153036554421),(1308,120411020517574),(1309,16778797239),(1310,1053948427959181472),(1311,12581165904211053658180),(1312,31435871780660139646042134),(1313,14497210528),(1314,73752444805181622010978437),(1315,32644834507279762436161544),(1316,127008761110697),(1317,8781695141208258961583),(1318,9261364533069014925476),(1319,121508518387858),(1320,972869339471618183),(1321,544992735825420358),(1322,1053948428294553759),(1323,106115154460838),(1324,14430150806),(1325,13134969046789176180772),(1326,105014636109975),(1327,139105000005820),(1328,968361891083763848),(1330,124807187701924),(1332,2048231),(1333,15235195044),(1334,1612345298226176038),(1335,73752924623199418436657316),(1336,12101532530699741241361),(1337,1040432131183132807),(1338,9335115476717939490980),(1339,31435871731106798842986518),(1340,13208364209916567281702),(1341,101552757571491347288137769),(1342,9224227821401236897926),(1343,1135012671898640556),(1344,125906229543045),(1345,963870386419851397),(1346,9003029036947452944562),(1347,1053942930266751126),(1348,972895727750684819),(1349,11437373174605322436639),(1350,106115154485398),(1351,130857588760753),(1352,16711876789),(1353,1053948427489345695),(1354,544992735825420310),(1355,138004749852849),(1356,1139539361538744494),(1357,138551150149807),(1358,5571380636553549897766),(1359,1071984270167023814),(1360,1139539361538695328),(1361,9002984002601855557765),(1362,1556652),(1363,1135033556780195901),(1364,2048063),(1365,170432557146134),(1366,100617461948569),(1367,9297978755151536250903),(1368,128654538801311),(1369,8486322015906839584791),(1370,1135032458745126981),(1371,12953567392),(1372,12953321631),(1373,16711868629),(1374,2150190453584585897409895756611588),(1375,2072766),(1376,134153036587189),(1377,117110941622408),(1378,1396149973036482579),(1379,106115690315806),(1380,16980123807),(1381,130307430326437),(1382,108202698242201285109932073),(1383,869287647956467848),(1384,881489780646695549698407440452),(1385,26296571794562482897608708),(1386,11437229051169969717255),(1387,981897982155882520),(1388,11437260579116744433689),(1389,8486470663288824971398),(1390,16980025517),(1391,127558852673712),(1392,16980041887),(1393,37480722203628425615786028),(1394,32039854998555396720312336),(1395,139102651064516),(1396,2072807),(1397,972894629648474259),(1398,1603340298196131876),(1399,12953510069),(1400,886458763716739087169086742566),(1401,11437229051170506792998),(1402,972895727750684807),(1403,1540281106178498585),(1404,1053962173599064197),(1405,13208337187768711176199),(1407,10330568530181138620424),(1408,869294245563105404),(1409,869298644079050780),(1410,139101174423733),(1411,106115490046128),(1412,1044961020786090148),(1413,18858582120),(1414,4464580457792821968904),(1415,16980435134),(1416,1396220891536703526),(1417,13134568226422474448964),(1418,1031430430090764457),(1419,28253823080),(1420,100617462005910),(1421,13134550210374026240036),(1422,262471398990104467994314948614),(1423,37480722140567033904218156),(1424,17614096576441723279861470218716069894),(1425,1892542),(1426,134702322122836),(1427,12101532530699875459097),(1428,107599010100150315084259364),(1429,1098986623591686278),(1430,1333122667058085893),(1431,262470492037476332790507159556),(1432,3088713),(1433,127558852591782),(1434,25233924137),(1435,1603340298196131908),(1436,2072783),(1437,1044962122311065775),(1438,15705055404),(1439,824258248886419496),(1440,12102054992239397470216),(1441,31133566412661804285370376),(1442,12101532542244747280389),(1443,89464348038150891455676424),(1444,9003038047446853369988),(1445,113945317250806005604073494),(1446,139103925870751),(1447,1139544861311647922),(1448,16980041909),(1449,93698872323617310477033496),(1450,65289927304997658451706002),(1451,1477288986652753928),(1452,8634103167071704154309),(1453,2941239),(1454,2109531549725444853037173026586632),(1455,19647073881740212246355976),(1456,118761685704851),(1457,1053948428294725785),(1458,118211593429015),(1459,15385071003414905503812),(1460,106115489857681),(1461,2141100229414999055984869009296975270150307881),(1462,16980287693),(1463,16778649759),(1464,7895918079571503816727),(1465,76473782561669116780339374),(1466,118210789040281),(1467,11437445226701466550279),(1468,215511728767022),(1469,201218077605927),(1470,869295345343258793),(1471,7221260807318735326679160785797124),(1472,131407076188294),(1473,136905573982361),(1474,1053948428496052384),(1475,16980582553),(1476,1556659),(1477,139105000005852),(1478,16712106137),(1479,117661771554950),(1480,12282224790),(1481,128658364178609),(1482,12101532542245754421256),(1484,118211594150041),(1485,16711983320),(1486,16711983257),(1487,1878068121399894053),(1488,972895731106373785),(1489,139102986404013),(1490,972865490711093381),(1491,118761685434515),(1492,116553870123033),(1493,1540282755446136863),(1494,14227513369),(1495,127558852821190),(1496,9003056068991047344292),(1497,1098999270056042692),(1498,117110606307506),(1499,9003056068993060610221),(1500,1139541009127735336),(1501,9335097462319832539309),(1502,1612380482732597335),(1503,8486358058452854882472),(1504,2040037),(1505,12654934865557425012774),(1506,9003002018649834405957),(1507,128655142830252),(1508,8117436686677362835496),(1509,227054990180374),(1510,1035925232349929606),(1511,1855540226450571272),(1512,30226798337552225449558069),(1513,1540278906014588953),(1514,139102985682972),(1515,1040432131183288470),(1516,105565801316527),(1517,3088695),(1518,11437260579116945760281),(1519,120960776151193),(1520,16980476117),(1522,106114214781081),(1523,8412517020815310979126),(1524,117110136520868),(1525,2150158272886700103058918511525892),(1526,972885831676248197),(1527,125906363785380),(1528,118761551667360),(1530,136903963189401),(1531,1556655),(1532,139100503318692),(1533,1697904891965882375),(1534,11437373172956055117849),(1535,1098997070630109389),(1536,16980582615),(1537,36573843357957120254713887),(1538,125906699329705),(1539,14765260945),(1540,118211594100886),(1541,1071983720276967590),(1542,16711876821),(1543,89464348029142593159110664),(1544,6973648475517619568776),(1545,16711852185),(1546,1261025489527685137),(1547,16711590041),(1548,1040455772629680294),(1549,11437445230550093045801),(1550,13245217146973293191193),(1551,13134550210374361849892),(1552,118760209064086),(1553,125906229469331),(1554,120960708771993),(1555,120960574824601),(1556,4464580488032411901977),(1557,93695551328666361425813529),(1558,10330316306611169271816),(1559,1878068121399910453),(1560,1932101419444764680),(1561,118761551667396),(1562,136905574121687),(1563,3800484190578979160089),(1564,127558852845766),(1565,89464348038150891925479432),(1566,604186074354943536044875022504),(1567,2040039),(1568,16712106153),(1569,16711590057),(1570,792717656788680840),(1571,17614157418716658088526420750473674756),(1572,139104597156028),(1573,136903627546777),(1574,1860034479557894169),(1575,9334917296341552373918),(1576,1556591),(1577,2072639),(1578,134154580041892),(1579,20871848040),(1580,4464580470438883541014),(1581,1697904892972556313),(1582,118757927362710),(1583,106115624206489),(1584,8560104494653659881605),(1585,2150190453584401461496005454520324),(1586,1540287703248461831),(1587,16778715295),(1588,1072180899449401205105204060198),(1589,1387199398966370354),(1590,31133566511758590756814889),(1591,227056064061462),(1592,487301631484059930168359232224634370834436),(1593,11363649245956354228265),(1594,1387177408666705956),(1595,1531292599561445461),(1596,2150098845719447346883892655210500),(1597,89464348029149190027550728),(1598,108203325431501441642864647),(1599,990891432145846300),(1600,17613609726801645310645872814238875652),(1601,15089828501747556081668),(1602,1949759),(1603,12617964789823162097671),(1604,15089756444154457636868),(1605,12148047933),(1606,130857722839185),(1607,12101532530699875459089),(1608,55012618830098828113281158),(1609,792726452276879397),(1610,3969701442674456415904330652360672586038820868),(1611,6752197464743610449948),(1612,299612925046751734498288926724),(1613,1540283305202147350),(1614,1012738319093439244299231444996),(1616,906280311455140562511805661222),(1617,14765252753),(1618,869295345343234198),(1619,92364681314329),(1620,32704555890997843541900107150508521062232009785348),(1621,869295345343062151),(1622,117571947095157761389420610),(1623,89464347894028006462652423),(1624,1333122667527872517),(1625,9297974255951700525110),(1626,9298149889188596793360),(1627,6004137967732649584183362055241733),(1628,27716837426),(1631,106113140965512),(1633,49187399129983185816229653616429137926),(1634,9335083933374847172636),(1635,1139536056761630750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756144,get4 s2756144 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756144 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9c2418cb91639 0x28610a820f07ea 0xb9c0af81470f3d 0xfd41db821100fa) (w 0xa3c1c78b6b0906 0x1aac07c8387071a 0x4ec33686a70d06 0x23c05083db0ce6)) (q (w 0x12541208c9907ae 0x1b5c3d589490caa 0x1ea407a80fb0f6a 0x2d401b8a950c2a) (w 0x19dc3e5866501ce 0xdc54a80f501f6 0x199203ec0e7016a 0x23c050807d0516))) (q (q (w 0x1eac4a487b50dae 0x19dc3e582411932 0x3d407380b501f6 0x195424a83d7152a) (w 0x1f601b86150f52 0xb9c65c816b0f3d 0x138c24183f50d0a 0x1ed436b813b00fa)) (q (w 0x90464c87ab1292 0x2d407a86730d7e 0xf6c54a80fb01ce 0x18543d48655092a) (w 0x2cdc58e407d806e 0x1f4047c3bb13ae 0x3ec07a80b507ae 0x32643d587791292)))) (q (q (q (w 0x195424a824101ce 0xdc54a86150f52 0x2861c38b6a80fb 0xe8a0a3c9cf0fd9) (w 0xf5c047415f834a 0x840508482811f 0x195424a824100fa 0x1eac4a48a950f52)) (q (w 0x1432050c0370c2a 0x1fac050822d034a 0x120c26b80d901ce 0x1254120807d0042) (w 0x252454a87a90caa 0x28601b86150f56 0x1cfc3128a7b0dc1 0x6ac20886e90f3e))) (q (q (w 0x109c050840909b2 0x2d41eb840108c2 0x32c43d9872b01ce 0x1eac4a480210906) (w 0xb9c65c81e503be 0x1ed436b80190422 0x195424a807d003e 0xdc30a87a9152a)) (q (w 0x1194147833e8143 0x131438487390dba 0x2c7c21487930f22 0x2ca0b5c2430b3e) (w 0x1c0432289570d52 0xf5c200816b18ee 0x2c6c2f082430906 0x32e405083c30dca))))) (q (q (q (q (w 0x120c0ef82e905ce 0x7c65880d90422 0x90403e80190042 0x1de432a872b092a) (w 0x1ecc07c86d71292 0x2a543da87ab0f52 0x39c05a80370c2a 0x22cc0a788a8806f)) (q (w 0x204a03ec9dd12ca 0xafc41740a18716 0x16441cb40b3910a 0x1fa42308c8e82d7) (w 0x331a113cc070a1a 0x114102422b829e 0x17d42df85b705fe 0x2f52116c65b0cba))) (q (q (w 0x2faa120c0db09ae 0x209406480dd01ee 0x91627d84fd01b6 0x91e1db83dd1641) (w 0x32427d82450932 0x92e06d8825048b 0x144c2d8853f1989 0x6cc23085370bb6)) (q (w 0x84c10883ff050e 0x124c34b80350062 0xafe2d08607016a 0x1e7c36182d11985) (w 0x2f441ee84c70cd6 0x92c15f8499048e 0x3744c58655016a 0x36c41283b50192)))) (q (q (q (w 0x90424180db1042 0xe0411681768483 0x36c414422d820e 0x1ed436b82410497) (w 0x1cac3d487ab1292 0x39c01b86150f66 0xafe0cc880c8483 0x126419dc033195d)) (q (w 0x13ec2088a2901ee 0x25242bd433f89fa 0x18543d583bb0ef2 0xe3601882108717) (w 0xe321c5c38b0495 0xcee19d8499006a 0xffa120c38b0481 0x11342248357064e))) (q (q (w 0x131c3b584ff0e6e 0x6d413481ad0f3e 0x1b5c37f87c9063e 0x1ea465c87b30e56) (w 0x32433686731452 0x37405a82b517f6 0x9a630a87b50cfa 0x306c2a2826f0b69)) (q (w 0x1e7c5e8813b03ca 0xad44c5840d098e 0xc1c39b431f8f36 0x26bc2a281ad0f3e) (w 0x1e7a193c2b51316 0x82c0d682d506c2 0x114c1ff832703ca 0xad427f844d0892)))))) (q (q (q (q (q (w 0x28a418f83278ed6 0x32e412280c90ce6 0xd8605a8655056a 0xc9c07c815d0931) (w 0x3243368a290caa 0x9a41b084830982 0x1eac4a486d70dfe 0xdc3d487b30e56)) (q (w 0x2fec3da867d01ba 0x2d41208615056a 0x1304273415d81ce 0x36c0dd89d71636) (w 0x57405a8a290ebe 0x39c12082b517f6 0x1eac3bc8949006e 0xc41ff415d8c2a))) (q (q (w 0xc622684490932 0xcfc34b8cc30931 0x12043238587085a 0x19ac36182cf0bc6) (w 0x32406e82d10676 0x1a5c64d4241816a 0xcec336833f0812 0x137c05a80c901ba)) (q (w 0x904241882504d3 0x1f043da86d705a2 0x252406d87a90caa 0x1e7a120c6150f56) (w 0x12641238bd1098e 0x195405a82450d2e 0xb3e65c80c901ba 0xc9e28c85b71815)))) (q (q (q (w 0x18543d48241059d 0x196c5638816859f 0x144c2cb85370bd2 0x13ec263879f0c8e) (w 0x1ba41228984867f 0x195465c80b50062 0x1f04410833f076e 0x1eac06d87b30e56)) (q (w 0xb4c33081b3076a 0x1ed436b86550676 0x1ea41208481059e 0x39c01b815d0c2a) (w 0x3f607e8498859f 0x104434c844d09fa 0x37405a8a290012 0x16c1fe40098192))) (q (q (w 0x137c004833f87ba 0x32e416784830982 0x195401b80e70482 0x5743d9872b0f52) (w 0x2630a87ab1292 0x6ec576826913ad 0x1b5c01b80e70012 0x1eac3bc89490f6a)) (q (w 0x57430a87a90caa 0x9060f285448013 0x9a6226844907ed 0x1ecc39584810812) (w 0x32433687a91972 0x37405a82b517f6 0x1bfc18f42cf8c2a 0x1ed406e80c90ce6))))) (q (q (q (q (w 0x1ea415a8bfb1452 0x2aa4138431f8c2a 0x6d4106820b0086 0x19f437f80b505aa) (w 0x10e2298455056a 0x77c4d78263041d 0x10c16983330dbe 0x6b43cf86210c4a)) (q (w 0x112422983ff0482 0x91418f8129089a 0x28a433982cf0906 0xdc07380b50192) (w 0x262c32a86d70dfe 0x25240ae87b30e56 0x32e43da80dd0f56 0x185415a8bfb0f52))) (q (q (w 0x98c4d740438012 0x19cc36f81df1376 0xb5406483230666 0x32e45fd80430376) (w 0x57400482b501ba 0x1ea437f86d70cfa 0x39c05a86150f6a 0x26641fa81f08013)) (q (w 0x2d4444d40438932 0x29d45ec862e8253 0x248430386530c9a 0x12620aec5911106) (w 0x6d602d8685006a 0xc437686bf07ba 0x24a443c420b8002 0x135c4ee420d90ee)))) (q (q (q (w 0x31c19f8b1c84c7 0xb3e24086eb04e3 0x2d45ea84e10252 0x1cac27e84c109ae) (w 0x8ac30a82630f66 0x42c3b8422b89ae 0x27cc543810104c7 0x227c30782c11502)) (q (w 0x1644445880b11e6 0x13d459c833885a7 0xc7e2c889dd09da 0x13ec27e820b165d) (w 0x1afc36480428667 0x10c41058043815a 0xedc27d80210666 0xb4c05a81290673))) (q (q (w 0x19543da86d7063e 0x120c3d9872b0f52 0x1eac4a482d30456 0xf7c24c422b8c2a) (w 0xd8601080b50d2e 0x49c5a88b4d1061 0x8ae115859105a6 0x82c376804306c1)) (q (w 0x10e05a8021076e 0x1acc5f781b30675 0x8bc65c88ed0162 0x2c72105c655016a) (w 0x39c115422f818e 0x20ca115c009006e 0x23b21c5c7f7155a 0x267a1c6c8f5064e))))))) (q (q (q (q (q (q (w 0xc121c7c9a50b8a 0x1944326825b1716 0x14ba1cbc60b0c56 0x9041cb43df8ae2) (w 0x103622683f388a6 0x22aa214c0f51589 0x182c49c892d071e 0x1134113438f8b22)) (q (w 0x23fc3d9872b1312 0x2212113c8450332 0x2f52216c883064e 0x91c24184d7045e) (w 0x7740f181e5071a 0x2d41ad8a8b0852 0x1eac4a487b50dfe 0x1ea432a80f90932))) (q (q (w 0x31c123438d8c2a 0x204a228c8871026 0x114424182cf09c2 0x13a2228c0b5110e) (w 0xccc058842906ba 0x195407c849909f6 0x16445b144558042 0x11561db8454898b)) (q (w 0x1ecc39586ff016a 0x18543da86d70f52 0x201417288ac89cf 0x24e4270881689d3) (w 0x139c24184d7059e 0x2d41c6845109d2 0x1ecc39587ab1292 0x3e424c84fb09fa)))) (q (q (q (w 0xe3630a87a90caa 0x7740f2832711f1 0x1bfc22a44519516 0x1ecc39587b50dae) (w 0x115647f86150f52 0xb3c2708b030989 0x114445984550906 0x23fc445880b11e6)) (q (w 0x2d427e84fb071a 0x1eac4a487b50dfe 0xb3e30a87b30e56 0x78c24c80330d09) (w 0xe3635c866b01f6 0xe5a228c009063d 0x6cc19644559332 0x1b7c10a823d060a))) (q (q (w 0x1a1415d81df0512 0x19cc0d686b70f3e 0xed405a86770cce 0x10a2196c62b0042) (w 0x18ac22a832d1552 0xf743da86d70dfe 0x18543d486551332 0x2b7449f432d87ea)) (q (w 0x103c249832c88ab 0x2c4432e432d898e 0x9042a185b10bca 0x2dbc55844e783ca) (w 0xb7c11e8345117e 0xa2410781b3038a 0x1e7c15982bb05ce 0x262c17184e7035a))))) (q (q (q (q (w 0x19cc33b860b070e 0x2d405686670d6e 0x1bfc2c8862b0042 0x3ec00487b50dae) (w 0x18543d486550932 0x103c263832d01ce 0xcb6004803701ce 0x2c465c83b71311)) (q (w 0xcb427f8761071a 0x2401b80e7016a 0x1ea432a87b50dae 0x20da196c0210c2a) (w 0x3c00a879708aa 0x164427a84ed0026 0x1134229840d0482 0x1ea44c5832d088a))) (q (q (w 0x2411582cf0c2a 0xcb622880e7006e 0xbc42f283591941 0x1c7c1cb81e505de) (w 0x113424984ff0eca 0x1ea44c587b50dfe 0xe5e26084d70c2a 0x1d841c680d9196d)) (q (w 0x135c3da86d709fe 0xe5c24c80ad0982 0xb3c3d589490906 0x18543d48655016a) (w 0x120c26b839707e6 0x262c3d58949065a 0x8ac16786150f52 0x114407380370012)))) (q (q (q (w 0xe5e0ee8326865b 0xfd433386b70d0a 0x18543da86d707ba 0xe5c4f843f391e6) (w 0x18543da86ff07e6 0x266447c439791e6 0x1ea432a8493072e 0x15c429a43978c2a)) (q (w 0xb9c144820f0366 0x6b428c879f0576 0x23cc30788ff11f2 0x131c27383f39116) (w 0x19dc339876109fe 0x126405680fb071a 0x1b5c37f80b5072e 0x1ea44c586550f6a))) (q (q (w 0xed419682cf0c2a 0xdc004822b0042 0x188432b439781ce 0x19dc33985b707e6) (w 0x126412080ad11f2 0xe5c22684530062 0x1b5c05a83b50042 0x1ea44c586550f6a)) (q (w 0xcb430a87b30e56 0x39c01b80090456 0x109c5388cb4872f 0x120c26b84c1044e) (w 0x2d4196880b072e 0x1ecc39587ab1292 0x2411582cf0c2a 0x22aa196c0e7006e)))))) (q (q (q (q (q (w 0xc9c1cbc80305ca 0x1b6c11e842d060a 0x1a1415d81dd03be 0x199c0d686b70f3e) (w 0xf741fa86770cda 0x1d8427f840f098e 0xc1632a80b5071a 0x841828c530851)) (q (w 0xc1632a84931332 0xe5a059c0b310f1 0xc1427380b315d2 0x2b2443c40b39316) (w 0xb9456b4305905e 0xe3c27684f5115e 0x111422684e7060a 0xf7a059c98b0166))) (q (q (w 0x164448442e58a32 0x8ee2c8823a860b 0x26d21b4c59106d1 0x16444dc43978b22) (w 0xfce2c88a5487bf 0x25ca206c5911479 0x1644549440f8b22 0x11562c88a9888a3)) (q (w 0x2ac2273c5911349 0x16443a744e98b22 0x15ee2c88a1e8a7f 0x3a2d9c5911121) (w 0x1644009400f8b22 0x562c880148027 0x2a3a2f0c5911699 0x164442445e38b22)))) (q (q (q (w 0x18be2c88b3c8c4f 0x2e12322c59116b1 0x16442e5464b8b22 0xa962c882a48b97) (w 0x1082332c5911415 0x16440cd44218b22 0x16562c885948337 0x2a82341c5911725)) (q (w 0x16445e346878b22 0x1a662c88b728d17 0x2be2353c5911189 0x16444de46a98b22) (w 0x155e2c885568d57 0x20aa359c59113d1 0x135c03e45918b22 0x1bfc059862b0906))) (q (q (w 0x1eac4a487b50dae 0xcb416786150f52 0xdc00486370456 0x1e7a03ec20901ce) (w 0x9bc17540b38576 0x9042a185b50bca 0x2cb406f426f83ca 0x2ba447a45b593e2)) (q (w 0x167419286808d73 0x1a543c9879f01be 0x1b0435e823f0756 0x1a1410986b70d7e) (w 0xf7402d8499006a 0x8432a833b000e 0x16342638042806b 0xdc0738031006a))))) (q (q (q (q (w 0x1b5c104822b0012 0x19543d587c10f6a 0x18543d9872b0f52 0xfd44ca40318902) (w 0x2b405884990f3e 0x82400480e706c2 0x1ea432a87b50dae 0x10c26380210c2a)) (q (w 0x8240738009006e 0x1ea432a87b50dae 0xc430a87b30e56 0x2d40568696806b) (w 0x221c105889a8087 0xd40218c9a8417 0x82c32a80370062 0x1ea43da86d70042))) (q (q (w 0x82407380090c2a 0xf7c16b4031876e 0x82c19c8030806b 0x1b5c01b80b50042) (w 0x1cac3d486550f6a 0x39c00486150f66 0x11340da40318412 0x1a3434986e30d7a)) (q (w 0x1c00080df0416 0x2622000c655016a 0x2d40218499089a 0x113407e40438caa) (w 0x1b0c36486e90cea 0xc00c801f0cf6 0x432a80b50086 0x183c08383968007)))) (q (q (q (w 0x221c476889b1082 0x2052001c003100a 0x642021c81715de 0x10c07ec7f312fa) (w 0x10e26b81f100ca 0x10c00c801f0cf5 0x209420486bb0d8a 0x137c000800309fa)) (q (w 0xc424184e30982 0x1eac3d486d71292 0x2411586150f6a 0x82401b80e7016a) (w 0xe07d83028003 0xc630a87a90caa 0x16dc2b8846f0cc9 0x22a441988ab0fb2))) (q (q (w 0x12f40cf81ae8087 0x10c65f87ed0f9a 0x184c23f84910087 0xb9c342805100ca) (w 0x1b5c00480e701c6 0x6d610486150f6a 0xcdc32382490db1 0xfd434281df0dbe)) (q (w 0x1e7c15d81b50932 0x6b420886b7098e 0xc433b86670ce6 0x19543d587c1006e) (w 0x18543da86d70f52 0x82407380b50012 0x1440328042836b 0x113424c80e3145a)))))))) (q (q (q (q (q (q (q (w 0x124423f80c7036a 0x82401b80e70c26 0x1ecc39587a90caa 0x8424080010c2a) (w 0xc042ce86468087 0x1c3c3c783630452 0x131c3cf81ad0356 0x27c421481df1312)) (q (w 0x11340188a110162 0xdc0218ad30932 0x82407380b50012 0x1eac3e087b50dfe) (w 0x430a87a90caa 0x1312018c0210902 0x221c4568647063a 0xc42c3858d100a))) (q (q (w 0x1f04104800901ce 0xc624086150f56 0x19741ce85c51201 0x23e4422892706ea) (w 0xc4021c88b1166 0xc603e82090012 0xc20d6c0ff0ee1 0x9dc1ef4031876e)) (q (w 0x6d60d284c50742 0x7c60588aab0f3d 0x2d421883330276 0x1cac3da86d70dfe) (w 0xdc00480210f66 0xc407c820901ce 0x430a87a90caa 0xacc30789ac8043)))) (q (q (q (w 0x221c65c88ed0c8e 0x1f043d485870b1a 0xedc010413b8f56 0x120401b82cf0276) (w 0x2400086150062 0x10a010c20901ce 0x130405a898909be 0x824004803701ce)) (q (w 0x2524010848300fa 0xfda018c6150f56 0x1ecc39584490042 0x82401b8031089a) (w 0x189405940318c2a 0x32c453d84008087 0x7c406f40b38032 0x77c02186df0166))) (q (q (w 0x1a440d5873d0b6a 0x137c20484310dc6 0x3e427e82cf09c6 0x39c05a80090062) (w 0x1ea43da86d70dfe 0x120c26087b30e56 0x18543d589490042 0x610480370002)) (q (w 0x23fc018c4e31049 0x252401084830002 0x603e86150f56 0x2ec2010c38b1119) (w 0x83c32e81b30b9e 0x5941d0860f050e 0x18543da86d70012 0x2ce0d28ac70412))))) (q (q (q (q (w 0x2405981e706c1 0x1ed436b820901ce 0xed406387a90caa 0x1eac4a484e30906) (w 0x2bbc3fa40b38c2a 0x2ce10480e70166 0x5960d2819f0fd9 0x39c00080b30041)) (q (w 0x25f411640218412 0x843f98877105e 0xce4104800901ce 0xdc07380b50012) (w 0x19543da86d70412 0x120c3d9872b0f52 0x18543d5894909c6 0x192c0da865c8043))) (q (q (w 0x205c3f580b3834a 0xe842fa8a0e8357 0x25f41b781b59476 0x6ac3f9887710f2) (w 0x82400480e70042 0x2662010c0010a76 0x9ba0d5c13301c6 0x1e541ed824108a6)) (q (w 0x1b5c5968037071a 0x82400480e7016a 0x27c43d486551316 0x1ed437f800103ca) (w 0x2662010c6150042 0xc409d41f181f2 0x82400486150042 0x1a1402881aa8043)))) (q (q (q (w 0x2cb463286670d6e 0x1bfc36b865513e2 0x79430a87b50f52 0x8ac40582cf124e) (w 0x2401b80010042 0x1f410480e7016a 0x86007879c8003 0xc640a8aad1019)) (q (w 0x203ec3590dbd 0x4104832d0cc2 0x1eac4a489d68003 0x40d5c6150277) (w 0x64c04681668417 0xd601a8816811b 0x97c2df8c850119 0x28201ac0fd006a))) (q (q (w 0x141c28684bd025e 0x1ad401a8a7108c2 0x113438089890d12 0x1c05680af0932) (w 0x2d4309849108fe 0x1ac426f80370982 0x1ea432a89490f6a 0x14a40d987b30e56)) (q (w 0x1eac3bc84810c86 0x82c26b84e30c2a 0x82407380090002 0xd419f8a10806b) (w 0x2d424086430dca 0x1ecc39587ab0ef2 0x410584e30c2a 0xd610480e70012)))))) (q (q (q (q (q (w 0xd444385211159 0xd633082090012 0x2364ab835d1311 0xeec04681b71651) (w 0x10a424c81df089a 0x39c05a80f513e2 0x212c3bc87b50dfe 0x17e43d486550f56)) (q (w 0xdc2608001006a 0xeec000408d8412 0x82c3bc874a8143 0x42fc87ab0142) (w 0x1264656868c8143 0x28400f8ad301be 0xdc10584c1011a 0x82407380b50012))) (q (q (w 0x1ea432a87ab1096 0xd600080350bf2 0x275a046ca691155 0x1eac4a4803509c6) (w 0x191a01ac0010bf2 0x6cc41284e31916 0x161c2c6888715da 0x1de41048009006a)) (q (w 0x42fc87ab0f82 0x49c26d8516806b 0x213447c40a192ee 0x2b626d8b01113e) (w 0x2b4057c20d1115 0x22cc5fc888c815b 0x31f40d980ad10f2 0x13ec399866d0676)))) (q (q (q (w 0x28605a80a109fa 0x282056c53f126d 0x31fc27080c701b2 0x1b5c32a898b015e) (w 0x135c30a87b50f52 0x2400080350416 0x28610480e7006e 0x13f424c83dd045d)) (q (w 0x138449c822701f2 0xdc26080b512d6 0x2842fc87a90caa 0x135c07388070002) (w 0x82400480350416 0x278453880fc818f 0x694063850d08c2 0x1cac28e80e7100e))) (q (q (w 0x135c00085f90f66 0x82400480350416 0xf041e18ca8818f 0x2d428a844f18fa) (w 0x1ed437f820901ce 0x262c3d587791292 0x3f600085f90f52 0x31c43c838f1165)) (q (w 0x3f426b80350012 0xdc10584c10142 0x543ba40a18412 0x2b43fa40c7801e) (w 0x20a20c9c7f31016 0x2d4240833f045e 0x18543d9872b01ce 0x82401b84fd006a))))) (q (q (q (q (w 0x2401a820b12ee 0xfda106c20901ce 0x262422684490776 0x58445f4229816a) (w 0x24b427083450452 0x130426b8387102a 0x24f438242298c16 0x2b4114422b81c6)) (q (w 0x1ecc3958001041a 0x82c26b80a10c2a 0x83610480e7006e 0xf0428a85b71109) (w 0x9c2114c7791292 0x267c11486eb13c2 0x834445812709fa 0x147407380b50012))) (q (q (w 0x1cac3d580350002 0x82c26086150f66 0x1dc2106c209006e 0x8c43b24229802a) (w 0xbb427f835906ae 0x6dc2f28ad30f92 0x1bac58d83c1037a 0x407380b50012)) (q (w 0x25243da86ff006a 0x28430a87ab0ef2 0x82401b84c1041a 0x100c27e8226845b) (w 0x17941e1866c8463 0x2a2c3e4842903c6 0x1384113873306b6 0x135c2608231045a)))) (q (q (q (w 0x2d401b880b0416 0x1bfc01a800101ce 0x18543d587790f6a 0x89e10682090142) (w 0x1e5a118c5c3133d 0x9be00780150026 0x8b421481e31639 0x2d427e835b1516)) (q (w 0x18543da86ff01ce 0xdc105820d0142 0xe0c27441e38412 0x9c649e8abf045b) (w 0xb3e3f982778fda 0x172432e838309cd 0x193449681990a1a 0xd1445f862b0c16))) (q (q (w 0xb8c1c3860b125a 0x82c26b81e3059e 0x24050820d044e 0x2212050c20901ce) (w 0x130407e80a115d2 0xdc00482270416 0x4a201bc20d0412 0x1ea44c586b9028a)) (q (w 0x221c2c480010c2a 0xdc47f82090012 0x39c3f84001806a 0xf7c1ce40098002) (w 0xe741a086a6806b 0x1fb40b283750742 0x17a44f340378fee 0x1a2c51d81c7068e))))))) (q (q (q (q (q (q (w 0x69c0d740a18582 0x7e42bc8b3281cf 0x4940b2819a81fb 0x6be15a8bfa8253) (w 0x22aa0f1cbe5105d 0x82e2d885b71232 0x71c16b89510cad 0x19741c1837b0476)) (q (w 0x275c3a2898b0416 0x28a2105c00110c6 0xd1c182420d835e 0xb3e1d083a3044f) (w 0xa7c1ef83050739 0x69414ac2cf052a 0xc064978998859f 0x73c2bf860f1761))) (q (q (w 0x30141a3862e8607 0x2082199c801065b 0x2419980cf065a 0x1694182432d8356) (w 0xcde06d87ea8667 0xcee19683398fe6 0x8600a80130041 0xcb619689d90675)) (q (w 0xcee42f80db1021 0xd8619680010166 0x87445d806b040d 0x72c2d28363844a) (w 0xaac441857f060a 0xd8a1c5c37306de 0x20840e585a50afe 0xdcc1b782ab060a)))) (q (q (q (w 0x6941d0838b01b6 0xcb41b080b30556 0x72c58440b38356 0x36c40b432d8afe) (w 0xed4181887906c3 0x218c3d589490906 0x2cc0d588a90002 0xd8e2038aa48167)) (q (w 0x2582059c0b30c29 0x1d9a1c6c3490b2a 0xe821cbc00f002a 0xd2c1a183050d4e) (w 0xf0e0d283ab84da 0x20321fac97d0755 0x1a9a0cbc3ab032e 0xeae1d1839d06ce))) (q (q (w 0x139c201c38317ed 0x131616188be88a7 0xd1427380b9117d 0xb0c4ac865e898f) (w 0x3543fa44db8bea 0x7b657d81ec8a2f 0x2bfc33b80330931 0x1262290c0c301d6)) (q (w 0x3e454584291912 0x14a64c4841106b6 0x14fe09980511459 0x8a600780130451) (w 0x120c1da83031569 0x21d430a87ab1292 0x163605980010cc2 0xd640f7c53d03dd))))) (q (q (q (q (w 0xd6624982ed05de 0x124e2de822d0cb9 0x1634330824b1115 0x1484208453d8166) (w 0x3f447c45219312 0x180a07ec3d507b6 0x196a2c6c92b16f6 0x63c3e7459593fe)) (q (w 0x15fc2d085328b6b 0xd5c31487308b93 0x2c4214849906b2 0x2d406f8ad3000e) (w 0x13f427d8528800f 0x37e28a85268163 0x13121acc4c71389 0x301416e84e70172))) (q (q (w 0x225c05cc1cf0c16 0x131e1c3800110c2 0x25c2141c3830505 0x21bc32e89990706) (w 0x297c2738ae90b7e 0x23ba294c86d0c56 0x1954294860b0172 0x6ac26386150f52)) (q (w 0x14f405983870002 0xce2059c53d16a2 0x36c40a433993b2 0x2082263c0b310ee) (w 0x120c4f080db13ae 0x2cc30a87ab1292 0x147431b831e8a53 0x17e629480b30a7a)))) (q (q (q (w 0x31aa301c0011021 0x180c52f85c9063a 0x14a42fc82b501b6 0x19f429e862b098e) (w 0x252424183b50f6a 0x2462263c6150f56 0x14744f084830e8e 0x18dc18f85b7110a)) (q (w 0x91440645298b62 0x252432a848301b6 0x14a430a87ab0f52 0x49405a8ae1133e) (w 0x14f405984c70672 0x20545e987ea8167 0x113430a87a90caa 0x137c00284c11312))) (q (q (w 0x195429042458166 0x1ed43d480d30d4a 0x1405984c10c2a 0x321c33b44c789fa) (w 0x3e409580c301a6 0xe4069866c8a43 0x14840b1842905e2 0x1ea437f86a50caa)) (q (w 0x3e461486150f6a 0x104440a87eb02c7 0x137c12284fd0e66 0x91600280b30982) (w 0x20a2290c0630fd1 0x33c4054245848a 0x916059824509c6 0x135c12282711061)))))) (q (q (q (q (q (w 0xc33645298166 0x1d8c32a80d30186 0x113430a84ff0f52 0x2cc26087eb1852) (w 0x113461482768a7b 0x14a429e84e11312 0x1405984c109ae 0x13842634277848a)) (q (w 0x24e43fa8815111a 0x131e05984d7048a 0x1f242f283c117a9 0x1bfc4a4877912a6) (w 0x1bac30a87b50f56 0x24e431b84c10fd6 0x14a627e80b309ae 0x1bfc32a80d90161))) (q (q (w 0x2c630a87b50f52 0x1ccc20881630fee 0x13f4263852909c2 0x135c122893904ee) (w 0x58e00280b30982 0x20542718271113d 0x91605984d71062 0x1c13bc0190801)) (q (w 0x1ecc37f86550e56 0x18543da87ab0f52 0x1cec34786c718fe 0x109c21587610eca) (w 0x44c484ff09be 0x1405984c109ae 0x1e0b18245024a 0x44088295102d)))) (q (q (q (w 0x20b215fc661057e 0xfda263c87504e2 0x3ec07a8667077a 0x1ecc32a872b0932) (w 0x56c3ad86150f52 0x1c2268449057e 0x9140b180050166 0x182c627892c800f)) (q (w 0x6940cc8845048b 0xef65e48862857f 0x113424c80e30a7d 0x1ea432a87b30e56) (w 0x13844c482bf0c2a 0x130426b800709c6 0x1e0b180050166 0x205a15fc4e30c05))) (q (q (w 0x138c0d2844d8cc2 0x14a414a844c8a53 0x58c05984e3057e 0x227c1468244857f) (w 0x1c0b080b309ae 0xe4117428d857e 0x19544088a8b0932 0x18543da87a90dfe)) (q (w 0x2cc26b8001077a 0x1f221dec0f909fa 0x25243bc83c10bca 0x1ed43d58bd50dfe) (w 0x1bac40b88290c2a 0x91445943c189ae 0x138405881a5048b 0x130426b81a50782))))) (q (q (q (q (w 0x1427e81610166 0xe413b8a108783 0x1cac54584290932 0x1ea43d986ff0caa) (w 0x31fc1ad86150f6a 0x135c37584270856 0x9de07c8125000a 0x138405882950489)) (q (w 0xa341de83c104ee 0x1c0b084fd057e 0x130426b800502c6 0x28422640078166) (w 0x2cc27180070c06 0x2c660882d68143 0xbdc0968407038e 0x2c20b1c2c105f6))) (q (q (w 0x21d2058c1c700e2 0x20a2122c001015a 0x64c0678277815a 0xbd432d419385c6) (w 0x149c06c81c0851b 0x2ad453687850ef2 0x14541468705047a 0x58c0ee81f911f2)) (q (w 0x6943f783d30002 0x1afc09282e305a6 0x91413b84e10862 0x4940568977016a) (w 0x2cc26b80a10326 0x1dc20b1c00705c6 0xbdc08084070162 0x30c2058c2c105f6)))) (q (q (q (w 0xf6c099878900a2 0x7e447c828d14da 0x1fbc1dd80b103ba 0x49417182d30732) (w 0x64c0568163052a 0x135c00380a1048a 0x28619c80078166 0x204a058c66110f1)) (q (w 0x58e00380b309c6 0x8ba0c9c3f510f1 0xeec0ae42458006 0x204c1228269076a) (w 0x1ecc395838710f6 0x64c30a87a90caa 0x58c445800110be 0x1c05080b309ae))) (q (q (w 0x3dc04481668143 0x1ab207bc22f02b2 0x120407b85230ef6 0x5664a4814081ef) (w 0x29a4442851501ed 0x8f4315887b0b3e 0x138444586071106 0x1384218879101ef)) (q (w 0x5ec0d188130fae 0x6420aec4fd10f6 0x604218879101ee 0xce40ae881309c2) (w 0xd541bf84070d32 0x49c31584fd0cb6 0x21dc0b1888b015e 0x135c003887b0142))))))))) (q (q (q (q (q (q (q (q (w 0xa8c11d40078166 0x65c40b40a1852e 0x28a43b540af9052 0x1d7a07bc4c109fe) (w 0x6bc07b815b041a 0x1fac06a800682bb 0x6460cf883082c7 0x58e00380db02c5)) (q (w 0x27420c9c1a5102d 0x28ec1d08a9b053e 0x18dc40b836f0756 0x20544088007059a) (w 0x58e0b181930002 0x58c4148929102d 0xcc07b4163902a 0x1cac134840107ee))) (q (q (w 0x29a441140338f66 0x181c410891901ef 0x2afc2d8837f0d32 0x1984414862b133e) (w 0x18543d4898b102a 0x58e05984d702c6 0x58e0b180db000d 0x112430a84810065)) (q (w 0x130417180051312 0x2cc003816309be 0x13f410684108067 0x185417180050982) (w 0x58c059803309be 0x7bc3cf4033800e 0x83433587370d86 0xd7c1ae80dd0192)))) (q (q (q (w 0x3e448b82ef0932 0x1304000803302ba 0x1415a81af0166 0x19543da86ff05c6) (w 0x1c0b186150f52 0x279a003c00701b6 0x8ea019c60f039e 0xe42059c37d06ee)) (q (w 0x201c3fb415d850e 0x65e546830882c7 0x2a320f7c0f11529 0x21844318a9501c6) (w 0x21e2106c00110be 0x916459888d16a2 0x1aaa13bc45b0cad 0x4c00b428d880e))) (q (q (w 0x1fd214fc00f002a 0x1c54a42bf9442 0x38c16081968613 0xa540758190832f) (w 0x6463fa888d10ee 0x38c54681970fed 0xdbc5c480ec832f 0x65c3f9887901d6)) (q (w 0x2418480e30322 0xc0c4eb880081db 0x1fac2718483076a 0xdc5d587511292) (w 0x3b40f787f302c6 0x21da004c0070012 0x22a201bc88d059e 0xf4c16780ed93ae))))) (q (q (q (q (w 0xdc24b87511292 0x5642414191841a 0x27cc5f389c30a2a 0x22ac483840707a6) (w 0x38c54682c117ae 0x64610680370322 0xdc4be828510f1 0x138c1224037841a)) (q (w 0xdc0c882cf102e 0xa0c01a4037841a 0x38c07c882d06ea 0x218c42f8a95034a) (w 0xc0c07640358002 0x25241678483076a 0x22a2076c4970ea2 0x1ac3b78c230416))) (q (q (w 0x20cc0cc813300e2 0x3b407180f90252 0x4a62e289fc81db 0x270a0c8c4e3102d) (w 0x14541c741978172 0x182c32685970a46 0x22a2105c4d70c56 0x22cc0cb820b0172)) (q (w 0x1d443bc82cf0322 0x1c07682e3092e 0x182c27386508173 0x22cc0cbc62b0323) (w 0x664141881709c6 0x2e407180f91066 0xd407684d7059e 0x2e60038009006e)))) (q (q (q (w 0xe2c4a4851d0751 0xaac5d583a10ea2 0x222c40984e303c6 0x2e44be887907ea) (w 0x1c0048037006a 0x3ac2f088308013 0x202a01ac7f5113e 0x251c5a8884501d6)) (q (w 0x2a5407180350582 0xd600380090cc2 0x2a540758661024d 0x2400380350fe6) (w 0x19842f0880a806b 0x2a5407c87ed0fe6 0x1c01a81ef0012 0xde160895c806b))) (q (q (w 0x38c09980511681 0xed418189e28173 0xf4c5a88ab481db 0x2cfc43040ed81da) (w 0x15d429a41e38002 0x2262105ca6b03df 0x227c31583db14d2 0x8345a880fc841b)) (q (w 0x120c3a28655092a 0x2ee207ec1e301da 0xa0c273894b13ae 0x21d4416860b0332) (w 0x9164eb883c83c7 0xf6c53581ef11f1 0xed455a860f039e 0x73c1058ab283df)))))) (q (q (q (q (q (w 0x182c2f0824507b6 0x12541da81e303de 0x1ea44a486550906 0xb8c07c86150f56) (w 0x454a80e301fa 0x1c00480350cc2 0x222c4eb831e81fb 0x3f430a87ab1292)) (q (w 0x2a5207ec0090cc2 0x443088750456 0x82e131889e83c7 0x8ae3c489b70929) (w 0x7740fc890511f1 0x49444f82d31966 0x225c3bc8358848b 0x83424a8b8b0ea2))) (q (q (w 0x78c5a8862b01da 0x135c0f18387048a 0x198407e8a9501c6 0x3b601a80070012) (w 0x135c26381ef0171 0x2e655781990002 0x1784406808f1079 0x49405a862b1716)) (q (w 0x1cac24a80b909ae 0x3ec4a487790caa 0x1ea43d980f901ea 0xb8c30a8a950f56) (w 0x2401a866101da 0x8ba047c0fd000e 0x8ac53640b987ae 0xbec0ee8885116e)))) (q (q (q (w 0xa8c4ee89971176 0x217c43b828d0b52 0x2a54071888b0002 0x198407e84d7011e) (w 0x204a004c0070012 0x1ea432a84950172 0x2a5400480fb0c2a 0x49405a80fd011e)) (q (w 0x1cc2004c007006a 0x35419b40358986 0x208a05cc009011f 0x10244eb88210fba) (w 0xf6c1eb83dd0cda 0x294c09280b507aa 0x1c00088151022 0x2406d80dd0192))) (q (q (w 0x188c39840ed8172 0x120c4eb824717a2 0x195424a83d70812 0x6bc3d587a90cda) (w 0x1c07682b50c2a 0x3740648125016a 0x3b614d80b90012 0x20544148687102d)) (q (w 0x2bc40840fd8326 0x3b407e8a9501f2 0x24003800101b6 0x170c45740af8172) (w 0x3b621384648173 0x20a431583db01ed 0x195424a866101b6 0x2bc00386150f52))))) (q (q (q (q (w 0x4c1cb40078012 0x2be00980c68013 0x31e1b683670475 0x23d207bc4670a19) (w 0x16240ee81f90a82 0x33c40240fd8b16 0x22b414a81a5104a 0x221c00088710cc2)) (q (w 0x244447a4193800e 0x6be3d48a691316 0x18ac2c585890c2a 0x64e003819311fe) (w 0xad430a8cb90f51 0x23fc31581ae83c7 0x162c2c486610c2a 0x1ec407e41af800e))) (q (q (w 0x78c44d88ad14ae 0x6bc4568a3b0bea 0x78c44d800110e2 0x3172000c0070326) (w 0x4444654007820e 0x251453640fd822e 0x33c40441939332 0x5644eb41af904e)) (q (w 0x78e3e1870482b3 0x1fb20f7cc3f1109 0xf7a106c80d019e 0x7340f1422b96fa) (w 0xb041154245838e 0x91e2dd85528457 0x2f4a131c9c713a1 0x324c0c942839786)))) (q (q (q (w 0xa5c11188f70f4a 0x155c5c785dc8447 0x8643d288f70b76 0x232c16282dd0366) (w 0xa5c111807100d6 0x86624884e7068a 0x232a111c30113ad 0x18dc40d428d8082)) (q (w 0x16842bf85308537 0x29944fc823a85a7 0x89413984e70e5e 0x114c16b43018442) (w 0xc2625d81548607 0xc7e038806b0ee1 0xd141a48303117d 0x64623430385ae))) (q (q (w 0x12541fe89d704d2 0x1dfc32a872b12f6 0x149c07a80fb0eee 0xeec28a83db0f4a) (w 0xc060e783008033 0x24641fb85b10ded 0x71c11d433787b6 0xd6616d82d70586)) (q (w 0x221445b890b1331 0xd7e51f848286bb 0xe00183dd1215 0x2afc4cf82810d31) (w 0xdb6271882686cf 0x41b68b511205 0x56628a815886db 0xb744788a4911ee))))))) (q (q (q (q (q (q (w 0x412283d314d6 0x2274404836d0582 0x6ba122cc430002 0x1a721b6c001024a) (w 0x310c1b6437798de 0x190c5b34245848a 0x14540ac814106fb 0x29a447b41598776)) (q (w 0x179c1738a6c8717 0x1d144bd86391316 0x138c4eb822306be 0x23dc1dd8515104e) (w 0x42bf857911e2 0x165c1af42e7848a 0x262c1dd8515066e 0x275c3a487290e8a))) (q (q (w 0x23dc3f78a68866f 0x23c441384e3066e 0xb9c14d83870002 0x18c3f3429b870e) (w 0x22c416781ae85cf 0x86214dc0010536 0x1ac1d94219869a 0x15fc18082d300e2)) (q (w 0xe2a167c1cf1846 0x24dc26b83018446 0x18ac16788f10432 0x3e42f088428433) (w 0x448189250432 0xd341b68808869b 0x2a0c5f6434d8002 0x91414d834c86bf)))) (q (q (q (w 0xa6e1be8750848b 0x2212122cc430489 0x220c61f8c4102b2 0x222c00088890972) (w 0xa6c4cc4159848a 0x1f5a14dc5150446 0x2174444434d80c6 0x1acc123436d8002)) (q (w 0xdb40ac437d8476 0x13d40104159848a 0x2e7c3a8424589da 0xdb628a89990f4a) (w 0x1de439882d10a4d 0x112c5148410872f 0x1c943c283f715f6 0x14541b683db072e))) (q (q (w 0x6b21b6c3bb02b2 0x9cc10341ad820a 0xe663c6859c872f 0x209a1d4c63f0a45) (w 0x56400083ab81b6 0xf0623387bc877b 0xea21e9c0d502b1 0x13640a0836d0ef2)) (q (w 0xeec19b851509be 0x180461f88011006 0xef418485831882 0x1f2219bc3d3016a) (w 0x354405436d856a 0x56418483370753 0x138c3f54337877a 0xf5e06d882087a7))))) (q (q (q (q (w 0x1ef2053c095014d 0x1f21fac4ed09ea 0xe0c4fe407d86ae 0x16b44a544018b8a) (w 0x10ae0a5823a884f 0x196a218c2470475 0x21741de444d8d32 0x16c44cf4337866e)) (q (w 0x1b5c4c5866e88cb 0x6ec29287810eee 0xc12240c2b50a2a 0xc1455f44978c9e) (w 0x178a261c64f0983 0x18f43dc44c78b9e 0x252c496859709ae 0x2e1c04744d98776))) (q (q (w 0x220c4f0886689ff 0xb8428189368a53 0x1e8c1b4453d8692 0x58a1b2c365073a) (w 0x58e27f8637170e 0x30da1b4c4ed0011 0x13fe442887703ca 0x14fe17b867f177d)) (q (w 0x58e0b185cb13b1 0xe0c273842709d1 0x58c39a4427957e 0x15060cf882c82c7) (w 0x26cc1e7834b10f9 0x15c429785310056 0xae28c86070b42 0xb842abc3ab1111)))) (q (q (q (w 0x58c0008809034a 0x130e26188f08aeb 0x16dc587858f0bad 0x163e2ad858b8d06) (w 0x167e0b188f70aea 0x75c2d6c87d079d 0x1684298852f0b93 0x156c2b688f10a32)) (q (w 0x179e2d885d68b97 0x15d42ad858b1005 0x16ee2dd84548bf3 0xd0c22a82a512c5) (w 0x156c42885a114be 0xf0c43743438c56 0x15d42fc858f0686 0x15ac42f43438b3e))) (q (q (w 0xd242e445759106 0x168401585310a5e 0x215c43686070a32 0x16b4297402b8ab6) (w 0x146416985a103a2 0x1e1c337458f8c0e 0xad40dd86fb0cd2 0x13643bc81408b3f)) (q (w 0x5062b3851510a6 0x5041ce849711e1 0x9b44394141834a 0x20241a181a50282) (w 0x135c433414182c6 0x9b62b383bb126e 0x9b6136850511e1 0x5642af82cf11e1)))))) (q (q (q (q (q (w 0x256c444826d10e6 0x58c40483430282 0x5041a485568283 0x158c000414182c6) (w 0x4a20a0c3430282 0x4a622a834b060a 0x175a136c1bb11e1 0x2484155858f0b76)) (q (w 0x156c31b896f110a 0x275c26b8ad08687 0x13661dd89490ef2 0x10740bd84610a1d) (w 0x136434f87250256 0x494248847f097a 0x23da20ec0f100ce 0x136630585670b96))) (q (q (w 0x130a2c7c0d51111 0x163c1a484d9083a 0xe34439441d88fe 0x163c582889d083a) (w 0xd0a20ec14102c6 0x15bc015856301aa 0x11fc20e80010ad2 0x15a4015838d0282)) (q (w 0x11fc20e80010ade 0x175c31680b88057 0x94c126887d14be 0x14642988c3d0a5e) (w 0x22a445586070b42 0x156c104856b0aca 0x10cc21c87fa8173 0xb4c29781d1079e)))) (q (q (q (w 0x22ac2d086070a32 0x156c2b485631152 0x22c400080b910c6 0x2e6015847f02c6) (w 0x4315855d0119 0x23601581631162 0x14c428c85631155 0x16842b78863039e)) (q (w 0x42ad808d1152 0x182c0b1802b1162 0x93c2eb402b8172 0xa74517408d8b52) (w 0x5062e382b68173 0x5020aec15d0bb5 0x17fc30c84a30b52 0x15b40dd817e8283))) (q (q (w 0x165c1ea89ee82c7 0x17742eb8b3308c2 0xc3411d827504f2 0x16dc5878513011a) (w 0x200a046c57703f6 0x2cec11d417f970e 0x56c03280ec83a3 0xf6c43383fd07ee)) (q (w 0x1d7c4e0857702fe 0x2d419f8a290e86 0x1eec06a80db0e4a 0xc7431b856d0776) (w 0x3b62ff814111de 0x19442cb84d702c5 0x5062ff862b0946 0x28a43e586370cc5))))) (q (q (q (q (w 0xc743dd8725067e 0x3b400283bb0282 0x17fc47740ed8ada 0x23449640ed81da) (w 0x2ce4075824506ba 0x19c2ff8637024e 0x27841718b870fe6 0x3252046c8830ada)) (q (w 0x3ec07a84e10ef2 0x29b40c98ad30f0a 0x14540f281b7037a 0x221427f85290032) (w 0x15b404688771466 0x221c43d888313c2 0x28942ff863701da 0x3543f840198bfe))) (q (q (w 0x155c00c885f170e 0x15e02b812a8033 0x14da046c30d069d 0x16c10940ed84a6) (w 0x50603488ca824f 0x13920adc5ff1891 0x12b44a041638582 0x64e1608a8082ff)) (q (w 0x2c7a0fdc4a912d1 0x159461d42b78486 0xcfe2b6885285a7 0x12021a1c2c10989) (w 0x6ec337435d8ac2 0x10762af8918871b 0x31b2167c607059d 0xdec31344818776)))) (q (q (q (w 0x128e26b848086f7 0xbca261cb8d1001 0x19a41c642f386b6 0x31a43a244c59316) (w 0xdec58744d98e9a 0x23c21bdc62b0802 0xdec16788f70abe 0x3e407888431012)) (q (w 0x1f9a167cb51113a 0x244a200c28f0362 0xa0e07882830bca 0x78a270c279064d) (w 0x78e160819313e6 0x14642b985c30a99 0xe02d800289ff 0x29da294cca70fe1))) (q (q (w 0x5122abc1e50ace 0x165437d878708ca 0x3c4410882303ca 0x8322c7c62b019e) (w 0xf6c26b82f304e2 0x200c2b6848103ca 0xafc4b6858f0986 0x17fc5c385290842)) (q (w 0x5423e42f38056 0x56c16184ed0bfa 0x1714273823b125a 0x15cc27f854d1776) (w 0x56e31585ff0a32 0x130e41180cf1005 0xd6c07c855702b6 0x14a415f8427041a)))))))) (q (q (q (q (q (q (w 0xac2ff847f0922 0xbcc2108b9d05e6 0x36c411415b8032 0x9c425188f6841b) (w 0x56c478887306f6 0x13f411742f38032 0x3e41ad830102d2 0xc17988430302)) (q (w 0x232447d856d0776 0xac41388f110e6 0x645a8889d0c56 0x1e1c578400382b6) (w 0xae3ac87550dfe 0x16f42ed82750cb9 0x252c1fa84e708ce 0xc2d08607029e))) (q (q (w 0x2174001c01902b6 0x6444483ab0033 0xef4167821882b7 0x6bc0ad860b0006) (w 0x15a443640038032 0x8dc1be40198ade 0x15a4000415b8142 0x158c47541698006)) (q (w 0x457481690433 0x2ce413741698006 0x158c0a784ed09ea 0x2ba40b480030002) (w 0x5a62b188848007 0xbfa10cc5690431 0xf545ab40b38166 0xb3e094892c845f)))) (q (q (q (w 0x134a179c09502ed 0x8ea17fc4ed09ea 0xcc436f430184ea 0x10cc1e8437b8642) (w 0xef6147821486fb 0xf1c00980150759 0xec42464421879a 0x4c0078645002a)) (q (w 0x15e0778056884f 0x2802077c18f1829 0x13dc01044a381e2 0x1a3407044ef89de) (w 0x2b52070c0b50cce 0x153c3dd44f781f6 0x31406b867289ff 0xad4639437b86f6))) (q (q (w 0xd2c18285908a53 0x15940f28c588a9b 0x11322a7c0f1056a 0x1852226c62b0c12) (w 0x93c2ed45579696 0x3c43f645738b52 0x8d41c2458f81f2 0x77454e45918466)) (q (w 0x31ca2cac2f705f2 0x1bfc33e8c1b0712 0x1e0c5034389856a 0x27d41ff45a994da) (w 0x10ee21d84868b5b 0x24b22ddcb5b0289 0x153630484f30a9a 0x11322e2c5a117c1))))) (q (q (q (q (w 0x24b42a684f317b2 0x29b2226c4f30c12 0x2b2c18145c783ca 0x2ce42138473091a) (w 0x2f845b684f30c12 0x2b627980ac8607 0x149a181c44d0606 0xefe2b681bd077e)) (q (w 0x29b2181c5c50605 0x19544c5849b0a96 0xdd4268442787b6 0x126e1b9865c889b) (w 0x62460a45c18b82 0x7941ed82828313 0xe243c585c68b8b 0x172653488d48713))) (q (q (w 0x262c2e484650839 0xc31586150f52 0x234c46d85690606 0xd9a232c0030606) (w 0x17fc3158b3905fe 0x119623280030606 0x236a2e2c5670b89 0x170422a45c99782)) (q (w 0x181c0a7894b05fe 0xc0c00184650b42 0x9d4313808c88ab 0x19742ed8573061a) (w 0x252c17f84670b7a 0x1154491862b029e 0x147400183030c6e 0x224a046c4650c0e)))) (q (q (q (w 0x271c203414f9252 0xef603283bc88ab 0x5d214ec29d0475 0x107447a4465812a) (w 0x9ac5bc45738b12 0x15cc20e8a6d0dd2 0xfdc00e83c484d7 0xf6c62d401d87fe)) (q (w 0x34406086768ae7 0x172e1ed89ea8183 0x1c822a0c54110c5 0x32c09583c51906) (w 0x22dc62d45f98316 0x188e02e8b448c07 0x18961ed88bd18e1 0x262c5e582e90a89))) (q (q (w 0x3ac0be812a85d3 0x154c02683ec8c4f 0xdec63946298aa2 0x19544c586248c73) (w 0x154411b823a8c4b 0x17c431886331676 0xdbc2db86830cb2 0x127c02585488c7b)) (q (w 0x187c2f485ed0cae 0x1916257861b0c7f 0x193e23884a9093d 0x2a7a32fc5ff1705) (w 0x17b424f45b98b72 0x24ac4c68aec8cc7 0x16262c485610376 0x382332c1df1901)))))) (q (q (q (w 0x19b4399840909ba 0x112424a40e1816a 0xc54154823a8813 0xbcc04a8171188a) (w 0x2560d184670172 0x154c2a8804d0401 0x11441a082a48173 0x24ea0b8c75707e6)) (q (w 0xc562ff864d0ba6 0x10121f9c04b07dd 0x2c4a224c62d0836 0x237c53488e10532) (w 0x182c32685971716 0x15a41dd80db1102 0x2e2c224881f11be 0xa6600184ed0c5a))) (q (q (w 0xa64202831511cd 0x141c316841b0006 0x234468429989da 0x112414c87d3062b) (w 0x12345c58a128533 0x1934202c14d001a 0x112630486510622 0xd3c22483710cb5)) (w 0x1354188825b0476 0x182423986510c9a 0x234276862d11a2 0x69f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,1491011),(3,118759538024601),(4,981897982156013608),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,80273342496796),(12,125355600846953),(14,812186592599971418776158175302),(16,981897982156111924),(18,103366240837765),(21,103669226418631032005124134),(24,815235648817709084),(25,1031427681043259561),(26,1878054926925127730),(27,824258248953741447),(29,128450951049373550557331463),(33,1860055372157902903),(35,126457663250575),(37,118761685926023),(39,59847953106111429574983815),(43,10330568516987066195975),(58,118211594469399),(61,15385147562957692182545),(62,14905446628856175190060),(69,389300641935207681905832873525591345864708),(70,2072663),(71,10201243701),(72,15504023750),(74,7637668202979213320328),(75,14027448510),(76,118761216024729),(78,113260906021007),(80,12483698857),(83,62871780364728738858016904),(86,139102516601013),(87,981897982156128310),(88,864790092891234356),(89,6752310066280509202582),(90,548888),(92,71939646596776408078729384),(93,1071986467646464175),(96,1842008535035224070),(99,106115691372716),(111,13134550211474074664996),(112,2535563671855190644014079054757892),(114,1396149973036507155),(115,14497095825),(118,73753182891143743202107565),(119,1261043631469543441),(123,14765645984),(126,9150409306713055330424),(137,9150553421901131186296),(140,1139516820744904864),(145,972895730904801415),(147,10920940892388331929607),(148,139103724642493),(157,207264720584789),(159,1071983720074371111),(160,74959046177398833338679416),(161,2150128559605231334346751075393563),(162,13208364209366676987945),(163,7121289985949056614424),(164,824256599485046934),(167,1139527266909978678),(170,16711876777),(172,761165517469425716),(173,589329584920792354773838282921),(174,792353564936710433623025090592),(175,106115489988761),(177,959367338091946117),(178,106113676853272),(180,1035926878462746676),(181,106114684649632),(182,9224421502574499651762),(184,106115020095647),(191,118211795673241),(196,1261023840260243473),(200,1139548159443640494),(201,125906363785349),(203,139102986346670),(205,12953493664),(208,33551602609416438540681262),(213,544992736295223381),(214,9297875169613139968124),(215,136349643374677),(216,14496768145),(218,69520355926838175222464665),(224,10773132750418941878276),(225,51177306242105847302383458256748167174),(226,10773348927599370608644),(232,8560329705972452221100),(237,9003038028203050729604),(241,74962403858639911222714488),(246,7261830578286269596025549368918039),(247,136901278089268),(248,1540287703248461855),(253,16980304085),(261,76167972019532010070442038),(262,126450682994741),(267,138003206561927),(268,126459139006569),(273,3800484193329906098198),(275,106115691421877),(276,1135026966690889852),(277,869298644213735593),(278,12819202207),(279,1477290092405784584),(280,16980435151),(283,8781695134059420057773),(285,12483674284),(288,108202919607636518030991401),(290,1139532215585505332),(291,1044962122311000230),(293,138546787295285),(296,1067459227310989472),(305,1130534363924660398),(306,13208337187768912715823),(307,15973408927),(308,1477237858758156356),(309,7261672121658935789450960589914178),(310,9150611947249232846885),(311,1035947774888738918),(312,139102986346655),(315,16778911943),(318,131403921899695),(321,31435871731111196889497625),(322,106115154387104),(324,14905446628855839596585),(326,9150337241971252297848),(329,32038895664264827462058000),(330,106115020169376),(332,16980336856),(333,309516445693139239664316088342),(334,102266461061265),(335,119860593524764),(338,12953534641),(347,4575283464424686755886),(351,100065759371318),(357,100067639189659),(359,1139544861647274177),(361,89464975227449398050234376),(363,12617949348),(368,139101174407328),(370,1099008066954502340),(371,1116971880478351369),(372,1022571721747150195295640870967),(377,7637807818416556523665),(383,1139532215988371540),(384,105015844151468),(385,2072789),(386,12953575596),(388,16711491737),(389,126035017979635242799349786),(394,139102583947348),(395,138004615659709),(396,1532059),(397,120411020517511),(399,9297920205609078169724),(402,14020088505352482938909),(403,15504023718),(406,125907236135081),(409,130307497402559),(411,761166618121920597),(412,12080840789),(413,98967321485352),(414,15503646879),(415,13134545706773861802025),(417,1139516270989172894),(422,810727101253754889),(423,1139531116610748500),(428,1098981675319541929),(430,3984960646211910934569),(431,65289890352962715876794501),(432,105558821044277),(433,1499308),(434,9334921799391356649631),(435,139105000128732),(436,9335047910078071242792),(438,11437373174605322559519),(443,154488296628246),(445,32038969464754120205508614),(446,125358352932996),(452,31133566489228495978668073),(453,137455597453414),(454,886454532439467932373360197673),(455,1139531664151330880),(459,1035927981732978822),(460,32947139744644019507281964),(466,80273342496835),(468,1134990677303271477),(469,136347495604277),(470,108311694327940),(471,109411205955716),(472,116008275722372),(473,124804368744580),(478,10920940901734180749329),(479,1603336999258103813),(480,1117012568382734456),(481,139101174309017),(482,11953940565911115702276),(487,116561924366468),(488,125358017388676),(489,684615869078872088),(491,125351037149237),(495,106115557138606),(501,126458200178887),(502,117661570228358),(503,126457663250566),(504,126458200121478),(505,8486475169637500305607),(506,1139547059999326328),(508,120960977617050),(512,74961370498663569405911081),(513,1433759),(514,42041906573285253541793400637598449819),(515,12819292332),(516,1540278906752983110),(517,138554036224207),(518,106115154485408),(519,105015844151461),(520,15053020595190753755202),(522,112709740839044),(524,113809252466820),(526,1612349146651205719),(527,120406322233476),(528,1031444175731146949),(531,124828343185238805283848279),(532,1396163717401862163),(533,986383987449782427),(534,810739199237718068),(535,6567788570245740085276),(536,8560329705972452130982),(539,130306625085600),(541,1067474072463122637),(549,13208337187768711651407),(550,13893116063),(551,13208332683068297371689),(553,139100905971871),(554,1071984268623208631),(562,7637807818416556556433),(574,981902380739747986),(576,3800484193329906098217),(579,120960776315076),(583,16980312277),(585,13892944031),(587,139103590424767),(589,15973490863),(593,819741999438700567),(597,977398225181523992),(604,16711983273),(608,16980123820),(609,126454038577237),(610,1052373858783932617113202999337),(611,15637946545),(612,16980582616),(616,1695934),(617,981901280825409620),(620,103064763508823717417771046),(621,104465752809644),(624,127008962502831),(626,959366238378991749),(627,139100905971886),(628,11678351519),(631,9335047913926496256052),(635,11437373169107428777991),(639,8458309563629885174702225714749481),(642,16980418748),(644,106115490046112),(651,819738700769837109),(653,15436906723),(655,1010196854899861889354893475906),(656,1134986279256268809),(660,11363649245956488470569),(662,73753072152125359902990501),(665,1062977070777794724),(668,1949907),(670,139102785118389),(671,69520355926840925008314536),(672,756693252379574302),(675,990910129817165977),(676,131407277514886),(677,100617259638807),(678,16980287681),(679,36573806464465124410597401),(682,8560329705973257527431),(683,36574064795469738422878230),(697,1697913690206429209),(698,8412526037911579992116),(701,869299193835159697),(708,3948067158065498464297),(709,139103792062657),(710,906280312082334367367880622150),(711,711652309847171095),(712,864796144030818462),(713,1396198901773951014),(714,57430728741723228793978967),(716,13134644787616005505101),(718,1639370194458083372),(719,11474338740137988890665),(724,31133566489221897969254408),(726,31435023104301719850500104),(727,1135037413527748780),(729,100617260728470),(730,648554082684076057),(732,1044962122512588998),(733,11474370266437979136041),(736,13893116079),(738,463918594066292761),(739,13208332683068834242601),(740,125908309442644),(741,99135754595085518851350553),(744,8818485025670910410912),(748,1117020816129425449),(752,16980025503),(753,15973490865),(755,129757942775919),(757,124809335447748),(764,381132868066176022943822649314865534148616),(769,113949744811648471483711513),(782,136904768684213),(785,12101532542244747419653),(786,562163752206666397268236379221797839618052),(787,10330568511489306730504),(788,8781695141208057888974),(791,1581228),(794,9003029041896664555698),(796,51177428023221085351112044226535464966),(798,127558852550839),(799,136905641099479),(802,2040023),(804,968391031027835033),(805,106115691356320),(807,14430150854),(809,139104060407996),(810,3383639),(815,139104932782233),(817,134704671678662),(818,2150098843603716459575852614696964),(819,1751936540138848260),(820,3481897),(824,1751958533056086060),(825,1823994134176776196),(827,1842008532686258180),(828,945855437886111891),(830,3547445),(833,15503728817),(834,6004316231099598000573751083728900),(835,139101174423712),(837,12282380460),(844,9335178535359059845294),(845,139104663273524),(849,3514649),(850,3547417),(852,119860794368133),(855,3514655),(856,3547423),(857,1040433780048076967),(869,3350823),(872,3449129),(873,154487222747158),(874,31435023104310517017395208),(875,3547433),(879,1819512527466643500),(888,257522055762161382530610438152),(890,105563317510208),(895,3547447),(897,106115489849489),(898,100617462055062),(901,10330568530181809758233),(904,1130537661654278340),(909,3547457),(910,3252549),(915,3449161),(916,3481929),(917,3514697),(919,1031427681311695017),(920,229256362475570),(921,14610298737421724516418),(928,80273342496875),(937,100617462079638),(939,106115020202144),(948,1026900988382969956),(950,954843394345042004),(951,864771401797632064),(952,1134987379439861884),(953,963850593599782998),(954,819735405523927094),(956,3416421),(957,3449189),(958,3481957),(961,2941225),(963,3481959),(971,1035908187637710950),(972,684627416702812184),(974,810728206269186100),(976,657604719426961424),(979,138542827675701),(982,3449209),(983,3088741),(987,26296534901074886576562205),(988,107598382910851808959569961),(989,126034354072493372836585513),(990,1117012568181407864),(992,3416445),(993,9150409303414520447096),(996,11437373174605322534943),(1005,127557309161648),(1015,16845897909),(1020,544994935452770340),(1027,869278299288141848),(1031,1026939476591943827),(1037,1135033013065130153),(1050,1135034108012314654),(1051,711649014467035166),(1062,127006546518191),(1063,130857454837965),(1066,1823994134915129350),(1067,126455112474729),(1068,83572547723273),(1069,16443564239),(1070,16980582569),(1095,7969961827022176043140),(1105,1477295583722520584),(1111,981897982156210240),(1115,1035926876180766772),(1117,129757875667113),(1118,1540287703248216083),(1119,1139516271324741790),(1120,8486475169637500305542),(1121,1098978926540431493),(1123,1139511323186765957),(1125,1116972980930379896),(1127,1026920778719633462),(1132,886458763938104537795170590758),(1138,981902380337037398),(1150,1026937271394050132),(1155,104465887043734),(1158,3383607),(1159,18740379517029239962648584),(1161,3210048751039303434262),(1162,1396149973036736534),(1163,11437373172956055117855),(1165,1026940575633997924),(1166,972895731106177177),(1167,120411020517526),(1170,134702322122872),(1172,16980123831),(1176,1116981226327506974),(1177,14429659281),(1178,977373488384475176),(1179,139102986404021),(1180,139102986444981),(1185,7969804170244597121076),(1188,3416405),(1190,990909030104211609),(1191,14765719759),(1192,1130507422466949289),(1194,136905640345652),(1199,134153036538003),(1200,106115624304809),(1202,1139548159443738805),(1203,106114684543129),(1207,1026919679208005684),(1210,3416373),(1213,3514709),(1214,810736453880905780),(1215,954851641956925504),(1216,963858841211682880),(1217,27649843304),(1219,972878136772599943),(1221,3383655),(1222,2941285),(1223,139102718132429),(1224,16980287676),(1225,118761215746201),(1229,869298093920936096),(1230,10957658747848140128288),(1231,2072814),(1232,31133566489222998084861974),(1233,120410953269398),(1235,1387141674270367780),(1236,136901480063140),(1237,16712007893),(1240,1531292598890307652),(1245,89464348029142593159110694),(1247,9335151503865624019122),(1249,1026926273861558336),(1251,130857454665901),(1252,2007278),(1253,1098997070764351684),(1254,136904768676053),(1255,106115489988767),(1256,16845750444),(1257,7895855029175781105673),(1258,1071984268556165296),(1259,186923755470933),(1260,12080291865),(1261,16712007861),(1263,9003029041897000100018),(1266,1581215),(1267,1098981675453816996),(1270,9298257997024627957938),(1273,134152566751405),(1275,92368640614409),(1277,11437274089914821238809),(1281,8560320698775009263749),(1282,972894631594852533),(1284,9224471039422963835027),(1286,16711999641),(1290,16712007833),(1291,1135032458745421929),(1292,130857454641328),(1293,113260906135695),(1294,10920940892388331929625),(1297,16712106197),(1299,16712106199),(1301,1040457420756091049),(1304,2040021),(1306,16711868597),(1307,134153036554421),(1308,120411020517574),(1309,16778797239),(1312,31435871780660139646042134),(1313,14497210528),(1314,73752444805181622010978437),(1315,32644834507279762436161544),(1317,8781695141208258961583),(1318,9261364533069014925476),(1319,121508518387858),(1320,972869339471618183),(1323,106115154460838),(1324,14430150806),(1325,13134969046789176180772),(1326,105014636109975),(1327,139105000005820),(1328,968361891083763848),(1332,2048231),(1333,15235195044),(1334,1612345298226176038),(1335,73752924623199418436657316),(1336,12101532530699741241361),(1337,1040432131183132807),(1340,13208364209916567281702),(1342,9224227821401236897926),(1343,1135012671898640556),(1344,125906229543045),(1345,963870386419851397),(1346,9003029036947452944562),(1348,972895727750684819),(1349,11437373174605322436639),(1350,106115154485398),(1352,16711876789),(1355,138004749852849),(1357,138551150149807),(1361,9002984002601855557765),(1362,1556652),(1363,1135033556780195901),(1366,100617461948569),(1371,12953567392),(1372,12953321631),(1373,16711868629),(1374,2150190453584585897409895756611588),(1375,2072766),(1376,134153036587189),(1377,117110941622408),(1380,16980123807),(1382,108202698242201285109932073),(1383,869287647956467848),(1385,26296571794562482897608708),(1388,11437260579116744433689),(1389,8486470663288824971398),(1390,16980025517),(1391,127558852673712),(1392,16980041887),(1393,37480722203628425615786028),(1394,32039854998555396720312336),(1395,139102651064516),(1396,2072807),(1397,972894629648474259),(1399,12953510069),(1401,11437229051170506792998),(1402,972895727750684807),(1403,1540281106178498585),(1405,13208337187768711176199),(1407,10330568530181138620424),(1411,106115490046128),(1413,18858582120),(1414,4464580457792821968904),(1415,16980435134),(1417,13134568226422474448964),(1418,1031430430090764457),(1419,28253823080),(1420,100617462005910),(1425,1892542),(1426,134702322122836),(1427,12101532530699875459097),(1429,1098986623591686278),(1432,3088713),(1434,25233924137),(1436,2072783),(1441,31133566412661804285370376),(1443,89464348038150891455676424),(1444,9003038047446853369988),(1447,1139544861311647922),(1448,16980041909),(1449,93698872323617310477033496),(1450,65289927304997658451706002),(1451,1477288986652753928),(1453,2941239),(1454,2109531549725444853037173026586632),(1455,19647073881740212246355976),(1456,118761685704851),(1458,118211593429015),(1460,106115489857681),(1462,16980287693),(1464,7895918079571503816727),(1466,118210789040281),(1467,11437445226701466550279),(1471,7221260807318735326679160785797124),(1472,131407076188294),(1473,136905573982361),(1477,139105000005852),(1478,16712106137),(1480,12282224790),(1482,12101532542245754421256),(1484,118211594150041),(1485,16711983320),(1486,16711983257),(1488,972895731106373785),(1489,139102986404013),(1490,972865490711093381),(1491,118761685434515),(1492,116553870123033),(1494,14227513369),(1495,127558852821190),(1497,1098999270056042692),(1498,117110606307506),(1499,9003056068993060610221),(1502,1612380482732597335),(1503,8486358058452854882472),(1504,2040037),(1506,9003002018649834405957),(1509,227054990180374),(1510,1035925232349929606),(1511,1855540226450571272),(1517,3088695),(1518,11437260579116945760281),(1519,120960776151193),(1520,16980476117),(1524,117110136520868),(1528,118761551667360),(1530,136903963189401),(1531,1556655),(1534,11437373172956055117849),(1535,1098997070630109389),(1536,16980582615),(1537,36573843357957120254713887),(1538,125906699329705),(1539,14765260945),(1540,118211594100886),(1542,16711876821),(1543,89464348029142593159110664),(1545,16711852185),(1547,16711590041),(1548,1040455772629680294),(1549,11437445230550093045801),(1550,13245217146973293191193),(1551,13134550210374361849892),(1552,118760209064086),(1553,125906229469331),(1554,120960708771993),(1555,120960574824601),(1556,4464580488032411901977),(1557,93695551328666361425813529),(1558,10330316306611169271816),(1559,1878068121399910453),(1560,1932101419444764680),(1561,118761551667396),(1562,136905574121687),(1564,127558852845766),(1567,2040039),(1568,16712106153),(1569,16711590057),(1570,792717656788680840),(1572,139104597156028),(1573,136903627546777),(1574,1860034479557894169),(1576,1556591),(1578,134154580041892),(1579,20871848040),(1581,1697904892972556313),(1583,106115624206489),(1584,8560104494653659881605),(1585,2150190453584401461496005454520324),(1586,1540287703248461831),(1587,16778715295),(1591,227056064061462),(1593,11363649245956354228265),(1594,1387177408666705956),(1596,2150098845719447346883892655210500),(1597,89464348029149190027550728),(1606,130857722839185),(1608,55012618830098828113281158),(1611,6752197464743610449948),(1614,1012738319093439244299231444996),(1617,14765252753),(1618,869295345343234198),(1621,869295345343062151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756144 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b427684530ca1 0x234423984d5080a 0x19443268345011a 0x18b431b834f164a) (w 0x33434d434589da 0x2afc4cf82810d32 0xd1425487fd103a 0xd1614c84ed0c5a)) (q (w 0xd1425b84b10629 0xd2c5d143458532 0x21fc00188808697 0xdc603187de869f) (w 0x176a202c3bb1625 0x184616444988b6 0x239c2b588de88a3 0xc269445390d6))) (q (q (w 0x1dc09e44dd91ca 0x127c2fb85588ba7 0x174c521800e8bff 0x12c40d28137021a) (w 0xfba2e9c4ed09ea 0xbc2316c4570026 0x694612465198ae 0x19b623580208cd7)) (q (w 0x12c40d285d30a15 0xebc1d8849e8ba7 0x4c33ac0150cdf 0x13d425884690d52) (w 0x12c404c446989da 0x19ac23485d28cf7 0x47a1e1c3c30cf6 0xf8c2a844698016)))) (q (q (q (w 0xf8414145d38b86 0xaa405443e183d6 0x24402683268cd7 0x108427884848cff) (w 0x17bc2fd8bfe8d03 0x75c5358a028d13 0x1a3e18883508d1b 0x5b2348c5fb093d)) (q (w 0x93c11d89d1061e 0xdbc42683a1073a 0x1944ce821482db 0x1fc3354215851e) (w 0x1f7c23781a300da 0x29f41aa8407042a 0x156c2f485ef0376 0x55430f861b10d2))) (q (q (w 0xca4080810b0eda 0x20740c08c1710fe 0x2f0446981071072 0xb1c15241078976) (w 0xa145df83a102ab 0x25fc1b785091536 0x229461f8c170c6e 0x4bc343430f820e)) (q (w 0x229418788dd0992 0x261c1024107820e 0x17bc17c82fb04f2 0x41c25d83090c36) (w 0x2ea43fe4107987e 0x4aa187c107025f 0x100c5df437786ee 0xddc0c288390702))))) (q (q (q (q (w 0x21a40338aef114a 0x21fc16086051882 0x14ec08387fd061e 0x17be2fa82f8861f) (w 0x38c0758b911071 0xc3e08387fd061e 0xc3c335cc3f11a9 0xd661ef8358861f)) (q (w 0x143a349c08d1101 0x19843b746958962 0x112c1ec83f68d2f 0x1a662b2861487b3) (w 0x19742f985bd15b5 0x115c1f746a78cb6 0x1bbc26286f28d53 0x67c28744c5856a))) (q (q (w 0x128424f811f0d52 0x1ab621a850a8d57 0x197235ac4eb0a15 0xfbc355845b06de) (w 0x12c408484a48d57 0xb043058b4e8d73 0x30c06986728d77 0x34e25484848187)) (q (w 0xe72242c5ef1475 0xe7632e83a1152e 0x1542126c24d14dd 0x17c4318863302b6) (w 0x56e53485b70af2 0x2a322f7c6111765 0xda35ec2c11956 0xeec46840378216)))) (q (q (q (w 0x16431246c1896e 0xf8c2dc405980ba 0x16e62be89cc80bb 0x244a296c52d0915) (w 0x8ea312c1e507b6 0x18b2361cca5058e 0x142c28784eb09e2 0x1b1e22d84a48d8b)) (q (w 0x2c32364c067168d 0xf8c24f46d980ce 0x1b7623a8a048db7 0xa922f7c4eb0bdd) (w 0x167c17746e19582 0xf12177c2b503ca 0x12cc30e43c5884a 0x1876155821c8b3f))) (q (q (w 0x131615a84c518e5 0x82371c3c71865 0x120444246e589d6 0x2202375c8830dd3) (w 0x195c24085490cc6 0x2e3451885e910fe 0x2c5ce88830976 0x2214184885f142a)) (q (w 0x195a2a4c4d7141a 0x173401086ed8c62 0x1bbe4a7850708d6 0x152625d8a150a92) (w 0x187a2bbc5770dd1 0x1e72374c4bb0dde 0x17b4250804b0206 0x15262a484bb1706)))))) (q (q (q (q (q (w 0x22042408c1310fd 0x221437484d70a92 0x217c5ce8883141a 0x23444545498612) (w 0x129448685928dd3 0x22022c9c3d50d9a 0x8ea374cabb0dd2 0x30041a746ef8502)) (q (w 0x150a1a7c88b0dd2 0x150e28a8567183a 0x2e02336c4670cd9 0x30ac41746e98096) (w 0x2e6a379c35506ea 0x138c2bb46f7895e 0x220c518881310fe 0xd3c2c1857d10be))) (q (q (w 0x177412d86ee8aef 0x2962377c30d0bbe 0x2fc437247018236 0x1b96254850b1486) (w 0xce2383c06505a5 0xaec3324709834a 0x25e04b850e8e1b 0x22220aac1550735)) (q (w 0x38c4a1470f8c8a 0x220c2af81ee8e3f 0x1baa0f7c4b902b2 0x7bc42f8bc1187e) (w 0x204c444834f09c6 0x12d4387888110fe 0x15dc30f41ef9112 0x7bc38788811112)))) (q (q (q (w 0x15de2cb85e683df 0x1594442855b0c79 0x8022f3c1ef0002 0x10b433f85b70936) (w 0x15d42b288850bce 0x8240f780010ad6 0xe1c4be8694885b 0x221438387d68937)) (q (w 0x7bc1438683055e 0x2204235849a8aeb 0x15dc20245e7885a 0x8244428585028a) (w 0x15c42eb45778a3a 0x1d417845d78b6e 0x176c1aa86310c5a 0x1d632e86570a72))) (q (q (w 0x8407183d51345 0x16c42de85570a8a 0x175c44281e500ea 0x19b203ac56f0b4a) (w 0x15dc534849b0c62 0x179c31780751106 0x1b5c3bc898b0aea 0x1ed43d587a90dfe)) (q (w 0x184c43b856f0c2a 0x1d6216888103de 0x1d41b7810f0909 0x161203ac42d1102) (w 0x3b62ef843901da 0x1c24235850d073e 0x18c42de80210b56 0x28ec32e85e90be2))))) (q (q (q (q (w 0x184c104836f06c6 0x1c241d0442d83de 0x1bfc21688770de6 0x1d43f986990f6a) (w 0x18ba216c1ef110a 0x204a216c42d054e 0x20bc0748b0d02fa 0x19741b7837510ee)) (q (w 0x10b42db856f00ce 0x1d60f780750fe6 0x82216c97d0dc9 0x1222242c60d0d02) (w 0x1b6c306848509d6 0x11c4254816912de 0x10842d182e4890b 0x28e418d83ee8937))) (q (q (w 0x151631684a487df 0x12dc440800110fd 0x18341e845758962 0x15de24384890866) (w 0x175e23884ad093d 0x179e048867f07d9 0x222a340c16912de 0x56c42f46958cc2)) (q (w 0x1bce0b4856f0dd7 0x29a2383c4eb0cd9 0x1aa2266c66d099a 0x19b451c84cb0096) (w 0x127a265c4cd0a02 0x1c1c43f44cd8a72 0x1bcc26588810002 0x115c26644cb83de)))) (q (q (q (w 0x2bec5bb445988b2 0x1762b8805c8a03 0x91414c866d0a0d 0x18dc1a788890aea) (w 0x222444185690aeb 0x142a1a7c637069e 0x3232383c50f0996 0xa3c5a14709855e)) (q (w 0x1cd62a488888e1f 0x10b639a86610859 0x18242448b3909dd 0x12b4238842d1116) (w 0x13be2788020885b 0x16b2372c17b0dc9 0x11841ea87f300c6 0x38c28381a70fae))) (q (q (w 0x12a4250864f0e0e 0x7bc242842d08e2 0x18ac1b3442d8dca 0x13ba2d6c60906cf) (w 0x12c409744ef89d6 0x134c34d846b0a0e 0x2ce417f834506ce 0x198446e808d11a2)) (q (w 0x195c31980a0825f 0x111c20442ff8bba 0xc3412783008813 0x111e066881e8603) (w 0x1b96440869b8ffe 0x62606681890fad 0x110a135c53b04d5 0x18d2040c3c90102))))))) (q (q (q (q (q (q (w 0xc3416d447b88f6 0x2dc48346358582 0x28da05bc60f0c6a 0x146405b85fd0626) (w 0x8ea05bc60f0582 0x183c28c81fd176e 0x96c16f41fd816e 0x18d630781d50a62)) (q (w 0x146405b81fd0862 0x11f454240b78582 0x169420d82df0476 0x2c0eb853107da) (w 0x292c0ff83af0c1e 0xb0428c85530aa2 0x18d20fec5b7016e 0x2eda218c2c10a32))) (q (q (w 0x280c1d6447d8c1e 0x7fc1d781d70a6a 0x183c28c85530aa2 0x7f62db81fd016e) (w 0x1552298c3af175d 0x277c0e843e987d2 0x75c29a83cb001e 0x183c1608431075e)) (q (w 0xf8c28c83e9016e 0x26fa05bc1fd1872 0xf2c29b41d188ee 0x2da0fec60f03ae) (w 0x61440640b78ae2 0xfa60858a728797 0x10c616089f30b65 0x11de3fe80030ffd)))) (q (q (q (w 0x22022aac4210a5d 0x18d643f88890002 0x239a2aac60d0aa9 0x306239ac8db0006) (w 0x220ffc1ff07ce 0xd921f3c4eb09e2 0x218a1b2c19f0692 0x13c43de473782b6)) (q (w 0x18444af473989d6 0x1cf63188a3a8e77 0x2e52360c4b10d81 0x159c2e5473f8ad2) (w 0x1bbe18086ee8b97 0x78a1c6c2b50719 0x159c36441e38c1e 0x1d0e30782de8d93))) (q (q (w 0xfc202cc06700b1 0xe9c2fc46ab8d56 0x17e62b188f8874f 0x18723a3c5631131) (w 0x11f40e78b150d66 0xebc048461d8a32 0x54009800f0d67 0x1d3e3188a688e97)) (q (w 0x15ae479856b10e9 0x154a3a8c68315bd 0x9ce2f889d104e6 0x11ac3a585691235) (w 0x16dc3a789c708ce 0x9c11245538ab6 0x72c2ef846b079e 0x86415185a5065a))))) (q (q (q (q (w 0xcb62ad855310ae 0x197400c84e113a1 0xf3e2db815b14d2 0x4a270c46708bd) (w 0xbfc233846b0dda 0xcb41e788570ab6 0x9ba17fc47f0002 0xab404d45538ac6)) (q (w 0x119c22f85dd04fe 0x9fc376855284ff 0x8b417f83f1109e 0x215c2ad84910cba) (w 0x11fc19683cf0432 0x158c411427f8002 0xfc600080db05ff 0x215c1f8872f02d1))) (q (q (w 0x8ec18683cf0432 0x11fc196827f0b7e 0x11fc1968aa50002 0x15bc43a427f8002) (w 0xfc61198a7e879f 0xbda22fc23f0a49 0x9fc4534553818e 0x83a397c8b1114a)) (q (w 0x1ab4287474b95e6 0x104c10b88c08d5b 0x23441447558be6 0xffc1e283fc8eb3) (w 0x237413f88e88eb7 0x1d7e25b84b10ebb 0x8a230dc9550c35 0x2aec46e476188d6)))) (q (q (q (w 0xfce1f986628ec7 0x186a3b2c56d181d 0x237230dc4bb0496 0x20a230dc61b1462) (w 0x186c4058767819e 0x1dae25a88dd0c37 0x1dac30d8c0d11b9 0x39418387308c37)) (q (w 0x1adc33886670576 0x2c4c00f824916fe 0x7e3bc851501be 0xada06fc75f0279) (w 0x149c29282610772 0xc740d988f30722 0x23745da8be91036 0x415985e50576))) (q (q (w 0xd6c47482ed05e2 0xe1c3b8820b021a 0x1de43da86ff0e36 0x296a072c0e30f56) (w 0x23745f486dd0366 0x23a43e480010bca 0x308c081889f11e6 0x21140728101058a)) (q (w 0x1bfc06f817b0332 0x222c3d587790f6a 0x2a243ae40df8ebe 0x1d7c096831f15d6) (w 0xc4c2e7865881cb 0x86c127830106a2 0xe1c0e682d718c2 0xa1c2bc82248493)))))) (q (q (q (q (q (w 0x81c48687130722 0x77418e83f105e2 0x2c0e6824905ae 0x926459889f06b6) (w 0xacc540856b0c29 0x1c5c48687ad05da 0xb5c18e83910e26 0x1e0c107426186b6)) (q (w 0x23e42d881e5028a 0x15ac3f78a690cae 0x9840d981d711e6 0x227c1248875051e) (w 0x38c13f88e9021e 0x21140d187e902f6 0x4f40d288b30332 0x66409e42498ebe))) (q (q (w 0x9fc48142618ebe 0xccc51542b38c36 0x196a15bc2ab1176 0x40410543078c62) (w 0x2c94620420b9186 0x82c44f43338566 0x285c06f86148417 0xb34459881b01ca)) (q (w 0xb8c54183331206 0x12441598b250416 0xee60728ac281bf 0xb0c1f880a11921) (w 0x1c40e684e505ae 0xee406f81ad020a 0x2c9446e820b05c6 0x28619989030566)))) (q (q (q (w 0x19e439d89f30d1d 0x4e206fc475058a 0x2c9406f831f0ebe 0x237405083331206) (w 0x1d7c61040df8566 0xccc48180a101be 0x2a8c2fd8a448143 0x269a0d6c1ad01bf)) (q (w 0x1a43b8420b86f6 0x40c3b8406980da 0x13ac4a64333821a 0x2840ed437b88e6) (w 0x151c24388e90792 0x184427886890dc6 0x9d415841db896e 0x177429585ae8563))) (q (q (w 0x164424582b10bb6 0x16f40d8865d0a72 0x18441718467096e 0x5841bd81db0452) (w 0x42c4f68a7c8563 0xac444f84310582 0x4da158c7ef0c22 0x18440cc8261035a)) (q (w 0x6b630d8903096e 0xac40d2864b012d 0xdec0ed8229096e 0x127a04bc1ad108a) (w 0x6941f8895104ee 0x4f20d6c0a111d2 0x2cac0d6813701ca 0x23a432484710246))))) (q (q (q (q (w 0x76c11480970142 0x186c25b837b1206 0x17b462a40978c22 0x1dc412481388143) (w 0x39604b88dd063e 0x23a407281030941 0x28404b88dd0566 0x237415988e90962)) (q (w 0x11e460440a1812e 0x2840e683330ee2 0x25c46e82b311d2 0x1ac25881388143) (w 0xacc47480a1021a 0x167a050c09711ba 0x23a405089030b06 0x28604b88dd0566))) (q (q (w 0x3962588103174d 0x143c521874f0ec1 0xd6c17881e511f2 0x23a425888751166) (w 0x1ed437f819b0566 0x43c422889f0c2a 0x2841e780e30212 0x25c46e82b311d2)) (q (w 0x17cc3638656835b 0x23a425881ad0942 0x76e04b88dd0566 0x1dc39f81fd11e5) (w 0x4d457a805100d2 0x12842fb80e50142 0x8a421b84a507aa 0x12c40d6891f03b6)))) (q (q (q (w 0x25c46e82b311d2 0x23e2034c7b30e56 0x17cc034869914d2 0x23a425881ad0942) (w 0x21d404b88dd0566 0x312c48140698142 0xacc474806900ef 0x23a2034c09711ba)) (q (w 0x25c46e82b300ee 0xccc096824880ef 0x25c46e82b311d2 0x196a03bc07700d2) (w 0x12842f985fb13da 0x237415988e900ee 0x1dc25085ed012e 0x237415988e90962))) (q (q (w 0x1a603481a5012e 0x16ba03bc0cf103d 0x222204bc25d0882 0x121a050c5490de6) (w 0x9f45df41358792 0x76e154829c835b 0xfca0f7c61303dd 0x30c36f41fd8bda)) (q (w 0x9262b78b268187 0x222a12ec5710c79 0xdbc43c866115d2 0x9860f788891646) (w 0x9f640980cf10fd 0x9143f9829d8b5a 0x222c59c81690aea 0x7bc44482610cc2)))))))) (q (q (q (q (q (q (q (w 0xc7e25b87068563 0xf5445b864f1101 0x222413081688773 0x1344277416983de) (w 0xa1442f807510fe 0xa16158887906de 0x2d8410b86ab093d 0x16f42f984ef0c6a)) (q (w 0x694281865d1476 0x5a41b78261050a 0xa160f782b110f2 0x21e40d2833910fd) (w 0x2d5c22143398562 0x18c5e580210e46 0xee412d82590b7a 0xdbc13083630cba))) (q (q (w 0x1f5c39e866d02d2 0x3ac1558b07034e 0xa1419c842d1102 0x67c41781a50fe6) (w 0x2c32130c2b110f2 0x21fc216888101d6 0x98442f807500c2 0x69c3f9882f0fae)) (q (w 0x5a40bd81a5033e 0x7bc44482b110f2 0x19b4142850d050a 0x1d615888790e7a) (w 0x9fc44084b10e0d 0x7bc444831f10fe 0x222c59c857482d3 0x7bc44480a10cc2)))) (q (q (q (w 0x2c444440a190f2 0x91414e40b183de 0x16f405087f31116 0x267c34a40a18162) (w 0x7bc44488790142 0x1d430188768143 0x204c35281888163 0x185438f81a70f6a)) (q (w 0x124424284a90e0e 0x62623f81ef1112 0x191c043815702cd 0xf5435887c109c2) (w 0x185462d87b50f56 0x18841aa859702fa 0x19742ed882f0ab6 0x204c2f185dd0cae))) (q (q (w 0x132c27785bd089a 0x7bc44480a109ae 0x21e03a887701e2 0x69c2ad834d1619) (w 0x14342f185dd02f6 0x222405084670b7a 0x19c375415783de 0x22040788b0d0162)) (q (w 0x21dc30a80a10312 0x59e0f7888900ea 0x842ed85ab02d5 0x1a0c3a785b70cda) (w 0x18540b3817b0162 0x1a4c445808702ae 0x220407881ef1112 0x1d443b80a10312))))) (q (q (q (q (w 0x7bc34088888043 0x3c404381570042 0x222c03a88771102 0x8605081890d26) (w 0x9f203ac32d0c5d 0x25f40b440218042 0x843f980a1070e 0x18c0c18b0c8043)) (q (w 0x11e22e8046810f 0x2861a4860b0dc1 0x77c37f86d70e95 0x13c452188e48163) (w 0xeec3dc4157984e 0x840b3c59711be 0x2afc1c78653092e 0x4a44c888d109da))) (q (q (w 0x181c0b3416991c2 0x24e416786530042 0x1de40b484dd09ea 0x8c443586150f56) (w 0x2384094899111a2 0x23842c5855b0af2 0xd42414129870e 0xf640df82d115c6)) (q (w 0xeec2028c1f069e 0x193446884bd0c16 0x11ac2d38b6d0a22 0x18dc45c88e50846) (w 0x252446f85150c56 0x36c40f40358ef2 0x182c0b4c02102cf 0xd1420285970c9a)))) (q (q (q (w 0x18ac30980f7006a 0x1ea44c587ab0ef2 0x237c30a87b30e56 0x2ce447240358ac6) (w 0xd40c1c4ed09ea 0x62618085da806b 0x23942de84670cba 0x168452f84ed09ea)) (q (w 0x194a0dfc62b1716 0x11ac27a85a70312 0x1d3c2db823111ca 0x6fc01a88e1161e) (w 0x6260cd8020806b 0x275a0efc46b0a19 0x12dc58988d10c86 0x1de422387ff0d82))) (q (q (w 0x8430a87ab1292 0x1984453850b052a 0x23842ae803511d2 0x3dc47288df0e9e) (w 0x9940d041ef83be 0x84c2cc8145089e 0x1ea436b87791316 0x79403287b50f56)) (q (w 0x15740f7886b0d32 0x238444a87e10a2a 0x12fc3a7873d180e 0x238c0ef80f711ca) (w 0x23a433088a71172 0x29c207bc8df006a 0x51643586991662 0x51414a80db0041)))))) (q (q (q (q (q (w 0x2344470881f0776 0x1f842b484eb0e9e 0x119c21a846f11ca 0x12dc3ff414588c2) (w 0x68640f80cd0a1e 0x5140d0816711a1 0x198445388df01ee 0x229c0c4803511d2)) (q (w 0x3de01a88e90cc2 0x23820a2c19b02d1 0x15c405c41679646 0x1b9205cc5b70a32) (w 0x5a6206825d036a 0xa1c15789d305a5 0x6862758bde8337 0x51446884b702ae))) (q (q (w 0xd44748661114e 0x55e1ef8020828b 0x1b5c0cd869b073e 0x5a434c88950f6a) (w 0x2c8c47087ff10d6 0x5a414a86e482d3 0x1a620b4c65d0b7e 0x2e44708c2b17b6)) (q (w 0x1f820cdc89510d6 0x11bc2b181b5810e 0xadc2bf88e10bbe 0xa942d280e90336) (w 0xdac18288951076 0xd541b9836f06ea 0x3dc0a287ff02d2 0xd44748661114e)))) (q (q (q (w 0x3de2b18128806b 0x20ec07481a70369 0xd40d287ff033e 0x3de07b8929112a) (w 0x75403084531619 0x18441ac82d710d6 0x3a406788d10dca 0xdcc1b78305112a)) (q (w 0x1ffc0bd86130726 0x20ec40f83871302 0xd40d387e1033e 0x3a42b180868253) (w 0x67c41d81a70fc2 0xd41c389810ffe 0x38c54686e4828b 0x21ac0308565161a))) (q (q (w 0x8ac37240618ffe 0x225403082ab160e 0xe1c4c0817b028a 0x59c01a81a70fc2) (w 0x60c49b40618252 0x13b427a88e48253 0x8b413884d1028b 0x2c5c38b416795ba)) (q (w 0x5ec094831d0722 0xd457488e10ac6 0x23a40b3883b06b6 0x4a603088a70cc2) (w 0x6fc46f84d70355 0x23a457488e10ac6 0x5a603088a70cc2 0x165c30a87af0809))))) (q (q (q (q (w 0x237c31581690c9a 0x2ba44708563037e 0x229c33088e90c16 0x3cc339416980c2) (w 0x19c415d82ed0a02 0x8c0e086b70d7e 0x262c2928523047e 0x1eac3d486ff0ef2)) (q (w 0x97c30a85150f6a 0x13cc5f081970b2e 0x238c104816911a2 0x158c0df88df1172) (w 0x20ec1ad8ae911c2 0x229c33088e902ce 0x5a6010812900c2 0x68c3ff8c5713f5))) (q (q (w 0x21ac14781e50fc2 0x23842b1812902d2 0x59c41d803515d2 0x229c33088e90042) (w 0xd8c44a403580c2 0x23a40108add006a 0xd603088a70cc2 0x4a659c814506cd)) (q (w 0x234440f80db0069 0x198447481290c12 0x8201ac061114e 0x1dc46841298692) (w 0x59e30d8902828b 0x5a628c857108f9 0x1ad20c1c1e50aad 0x17b4218419b8952)))) (q (q (q (w 0x6d6189823a8357 0x8209ac4f10269 0x4b406f41bf8fde 0x1c3206fc6110262) (w 0xacc46e412d857a 0x9e4103413191d2 0x7be046880a83bf 0x14fa115c2b90e61)) (q (w 0x10f42d7415582aa 0x207c13f881c8463 0x239413f84d2848b 0x97e206802084bb) (w 0x986020803f05f9 0x996470827f11a9 0x1432138caef0041 0x13c4283427d833e))) (q (q (w 0x5b60b6863c850b 0x202a14ac36f0741 0x1a0c5e6429d80d2 0xac652b839b12c2) (w 0x5207bc08d01ed 0xf8c26642b788f6 0xc40f42b98b86 0x276c01042bd903a)) (q (w 0xb4618788d0859f 0xb7a169c25b0b5d 0x2a44010430f858a 0x28544d587fc863f) (w 0xbb409682f08673 0x22ba1a2c2e3000a 0x170c32e434988d6 0x2c427b8638869b))))))) (q (q (q (q (q (q (w 0xb8c00286ff0cfa 0x15ea1a7c1bb056a 0x5d2113cb69044e 0x2dc20bac0930706) (w 0x3c1d8435981e2 0x17d429682de86d7 0xd1216fc6570a72 0x4c1b54345921a)) (q (w 0x4aa15bc2b706d7 0x9dc0fe437186e2 0x141a1c1c5e90cc6 0xe3e20d841309f2) (w 0xcea1c9c18b0b69 0x8219dc4bb1522 0x33c4344227844e 0x9aa1dcc8111462))) (q (q (w 0xcec43443c98b32 0xcee1dc87f11826 0x1ad45f88a430011 0xf3e1c385410773) (w 0xf7e2ad863d10ad 0x21a16dc2db0041 0xf6c45143f381d6 0x2c8c1f3886f0a1a)) (q (w 0x20b42a08375089a 0x18543d9872b07e6 0x21cc254886b070e 0x1fc44fb87d50676) (w 0x2c8a206c47f126a 0xf7c19380b904f2 0x204200cc8570032 0x2e61ba882d0c4e)))) (q (q (q (w 0x19641f385e90e21 0x1e401380b909a2 0x2a40528051007a 0x1d443848571012e) (w 0x23449a87f10b6e 0x103415781a708de 0x6430a87b50d4a 0x21cc23f84a910d6)) (q (w 0xf9c28640278676 0x316c430836f09a2 0x69c013886f07b6 0x6430a840d08de) (w 0x12a449a886b0fe2 0x9e23f833b10e6 0x215c01ec0e9010d 0xf3c39e874f10c2))) (q (q (w 0x6943f880e70faa 0xcec43980270772 0x21ac00c83f28173 0x1fc407387d5079e) (w 0x21cc01383b9034a 0x16dc11b40198676 0xa9c043855b10ae 0x11c424f862f01c6)) (q (w 0x1fc405c801914b2 0x39c3ea83b9034a 0xcec4398027079e 0x218457789d88033) (w 0x21a4317832d007a 0x9e00c833b10e6 0x17a42f880ed0011 0x1344591839f04a2))))) (q (q (q (q (w 0xa9c39e836f1476 0xcec603846f0c5e 0x7ac061403d834e 0xc9c437408783d2) (w 0x275c04381dd10da 0xd5456c82f10576 0x1eac37f89490742 0x218407486150f6a)) (q (w 0x69c60384d7007a 0x21c443280270faa 0x18bc19682a7047a 0x6419d887310d2) (w 0x20b42a08ab8804f 0x28e2013c387004e 0x243a7831b0d52 0x69433d8a4308d6))) (q (q (w 0x21ac01387f10962 0x21cc00c886904fe 0x11ac4c740198676 0xa6459c8009004f) (w 0xcec439866110ea 0x6600c88628013 0x6444ec40098012 0xda201ec62b10d2)) (q (w 0xa0459c803d09ea 0x12c43f8899f157e 0x62004c0090952 0x2443540198cc2) (w 0x21cc00c8875011a 0x2ec32c40098676 0x241c01040198b7e 0x21e20d83ee807b)))) (q (q (q (w 0x293205cc2c50041 0x183424d40bb8bd2 0x39e25b81348187 0x19ea076c381060d) (w 0x74c010413588b2 0x71e0e380208323 0x820e9c2d90041 0xd04010423785ba)) (q (w 0xabe1a3802084a3 0x82162c2d70041 0x182c01042d78c0a 0xb76308802085b3) (w 0x8218dc60f0041 0xb0401041cd839a 0xcee16683528583 0x82161c2c30041))) (q (q (w 0x75401041cf839e 0x75e0eb802083ab 0x820ecc2cd03b1 0x279c0104341924a) (w 0xd4e4d48020868f 0x82165c2cd0595 0x2a3401043698eae 0x960128020873f)) (q (w 0x821dccaad0041 0x192401043cf940a 0xf9e4f9802087bf 0x821f9c9ed0041) (w 0x1c14010440d89ce 0x10de3a98020885b 0x82220ca810041 0xb3454d444794d6)))))) (q (q (q (q (q (w 0x11364638020859b 0x82170c2e10041 0x1784010444f96a2 0x1176407802088a7) (w 0x8223cc9650041 0x2fa4010447b9896 0x58e0b18020890b 0x820c9c1930041)) (q (w 0xd0c01044979632 0x126e26d80208687 0x82019c0330041 0xc401041198232) (w 0x12f629e80208063 0x8225fcc050041 0x2b401041e383c6 0x132e5da8020815b))) (q (q (w 0x82266c7430041 0x1a340104197832e 0x5c60b8802089a7 0x8226dcc170041) (w 0xdc01044e58bde 0x139e51a8020806f 0x82277c73b0041 0x1aec01044f78d7a)) (q (w 0x2de05b802089f3 0x821b2c3650041 0x10c401045018c3a 0x140e62180208863) (w 0x8223ec47d0041 0x1a4010437b86f6 0xa7614e802080d3 0x820d5c1ab0041)))) (q (q (q (w 0x37c010430f861e 0x286050802081bf 0x820b4c1690041 0xd4473402185be) (w 0x144633588da85bf 0x14ca291c4b1010d 0x10ce2d185df0866 0x149e288800311c1)) (q (w 0x14ae31982c30bf9 0x19ca267c4cf02a1 0x2b32093c665024e 0x14f64c582eb0bca) (w 0x14fe3da87a90dfe 0xce2121c24308bd 0xce62c18503175a 0xcd4262445f91b6))) (q (q (w 0x12cc26488dd103a 0x11ee61f88d508f6 0x235407482ef09cd 0x11ec3fe42ef987e) (w 0x2f0446942ef85de 0xce443482ef08f7 0xe00182b285df 0x176c28781db0351)) (q (w 0xf8c45785ab08d6 0x8d42f88559093a 0xd8c534865d14ba 0x46c2db874f02b6) (w 0x13c427588ae82b7 0x2e8408781aa8567 0x12760f2853e8673 0x262c1aa8c510481))))) (q (q (q (q (w 0x209a24ec7a9093a 0x55c1cd4245848a 0xdbc1ce8a3a8993 0x9fc44e81af034a) (w 0x266c34382cc873b 0x31e06386c305fa 0x31c284824f0529 0x227447381a5021e)) (q (w 0x10d45ef40c7873a 0x36c46842958cf6 0x239c40f84db1826 0x552281c035073b) (w 0x28c40a2415592c2 0x1ffc01a88e70a13 0x67c0b8453f8a06 0x128c1ac889482e3))) (q (q (w 0xd660468034833f 0x11ce23a847306d5 0x15062d281d50a65 0x3022a3c08d11cd) (w 0x12c45d0405780ae 0x55c2e8850c8183 0xfbe25783ee8a93 0x127c28387550c59)) (q (w 0x106c1f745578be6 0x7541b143ef987e 0x277c27a82b68837 0x22fc1b3851b0a56) (w 0x114c16c83430b6e 0xade59c899f089e 0x3da227c00d08d1 0x23429f40f78786)))) (q (q (q (w 0xd2e1a584c08787 0x30041facb3907ea 0x23c3fe43c38786 0x3dc260cbad08d3) (w 0x7ec03040f78786 0x1861e180f7011a 0x3de03081a505c1 0x15bc00484bf11f9)) (q (w 0x4ac0bd82e08787 0xb863fe800900ce 0x4640bd81a706e1 0x3dc58587fd05c2) (w 0xc5427388db0786 0x20e208cc0610252 0x1ff408c80e906ca 0x4662a6806101ee))) (q (q (w 0xb862f986db0aad 0x169c025800f0ce9 0x11e432985f305c2 0xb8614c80610252) (w 0x3c00a811f111d 0x4a416d43158026 0xd9603080b905b2 0x10641f2869105b5)) (q (w 0x18416c812906ca 0xa6417084f5062a 0x2b3a1b2c2e301ee 0x25840e6802503be) (w 0x17742ed85a10b0a 0x129436383e30142 0x119c1b2800b089e 0x3dc09482e3062a))))))))) (q (q (q (q (q (q (q (q (w 0x13d414c806109ce 0x12f2005cac905c2 0x2082005c00b00c2 0x1b7a012c801019e) (w 0x1861718005024e 0x2c23b80cf0579 0x2e07b811908fe 0x28642e808d05bd)) (q (w 0x3de0468a3111cd 0x51461f85c50a4d 0x2407b873508ee 0x2341ce40a18142) (w 0x2861ac80a101ef 0x7208cc3db0481 0x763998ae50e3a 0x1012019c0330011))) (q (q (w 0x9fc44a41278abe 0x14243ff41299126 0xff20efc613073a 0x65417940398072) (w 0xaf611280088483 0x1e5c00485010ed1 0x156c2b1856f0ad2 0xbce0d2818885c3)) (q (w 0x22155c2ab0011 0x2e411b41cf839e 0xd665ad8acc862b 0x232a1b2cba50fcd) (w 0xb6a081c103021a 0x22086c5e90bea 0x160c004406b80d6 0xdc606d82f285b7)))) (q (q (q (w 0x208a1e1c4c71429 0x221f2cc3f06e2 0x2082202c2b50c4a 0x3e411184050972) (w 0x2fd426b82f3101a 0x10160d28ab706ea 0x1012184c3090011 0x20521f2c3e506e2)) (q (w 0xf941e183a106de 0x1b521b8c371034a 0x18fc5c143c383ca 0xdc41ce83e58966) (w 0x12cc48e43718c26 0xdc432f8762880b 0x11dc609813088ef 0xd7e1af83d088f3))) (q (q (w 0x11e4309847701ed 0x184c1b8845e81ef 0x2c4149806087a3 0x17c03283230dae) (w 0x16a4262878b01ea 0x157c15a85c71342 0xd742cd81bb03ca 0x20e42f6840480c3)) (q (w 0x184c1ce82ef1706 0xbbe1b881071126 0xe1c1e880610011 0x144446b80f705e6) (w 0xbbc08388930c26 0x304c1b8847b06e2 0x3de2d285da80c3 0x2752110c2210011))))) (q (q (q (q (w 0x2442db85e70d06 0x43c21642ef8ae2 0x4d625881348647 0xd7640183b9107d) (w 0x6b21b8c6611011 0x186432e855b066e 0xb0413f880905ae 0x288a0d6c381100a)) (q (w 0x6b43fe837105ba 0x2b8414e811b0ffe 0x1faa0d6c381007a 0x6b60d687ed0302) (w 0x207c19bc10f14c1 0x20ea1b8c81d02b2 0x60441c8159066e 0x894242855b06e2))) (q (q (w 0x5ec16082a1038e 0x138c111415980e6 0x58c14e883d1072 0x20ec41b844d0326) (w 0xc8c01b818106ba 0x564216810101c6 0x912112c1ad0772 0x3112150c1cd06a6)) (q (w 0x1cc20c82ad1436 0xcdc0b182a0866f 0x10b417b8101044a 0xb040ac84070646) (w 0x5660d680370772 0x4cc1a9810f0489 0x5ec0e6816300e2 0x1e840c3883682c7)))) (q (q (q (w 0xb5c16e8244844b 0x40409b84b10862 0xee40bd8163044a 0x6043e84037806e) (w 0xee40ac8037031a 0x9fc4214037835a 0x12dc25d883b1072 0x8140268a5116ea)) (q (w 0x1361dc8437092e 0x158441c80011085 0x2e9441e84b70976 0x40441d88370326) (w 0x1f44026810f0216 0x5ec0c6818106ba 0xdc00481ad0772 0x1361dc880c8003))) (q (q (w 0x325a0acc3651195 0x37c3ef41638202 0x37e09e8163174a 0x9fc3f08ba50ee5) (w 0x43c18f815901be 0x91206fc1010216 0x61c06f84b70976 0x43c0bd8001009a)) (q (w 0x1040994001835a 0x421b8497040a 0x60bd81ad006e 0x61440683810079) (w 0x129a01bc0010316 0x54c232403d8a72 0x91427884eb053e 0x10611a819106a6)))))) (q (q (q (q (q (w 0x13611c8a4f02e9 0xe04026804109d1 0x45c0888ca3002e 0xdc1c9880d0236) (w 0x5ec00081850316 0x1fb201bc33d0003 0x1faa020c18b0302 0x37a020c0410796)) (q (w 0x6040c38245096e 0x1040008c3f02f6 0x12dc5d2404d806e 0x63413f87d11072) (w 0xc4421883b106e 0x134018c04102f6 0xb8c02083e90202 0xdc0008c3f0582))) (q (q (w 0x1340878040809b 0xcf40204037806e 0x60401840418002 0x2f416e84b1048a) (w 0xb8c0d58431026e 0xb041f483b9187e 0x5ec00080370082 0xc43a781508063)) (q (w 0x1041dc842d046a 0x1f7a000c001006e 0xc63f087e704fe 0x6144044037831a) (w 0x62c40440419086 0x315c5ee404d904e 0x233c177874681bf 0x43e06688148217)))) (q (q (q (w 0x1dd2088c4eb184d 0x1dc208bc9290016 0xeb4573411b811a 0x46e08d87730ee2) (w 0x19bc25880d50f31 0x106420a841f09ba 0x4ce3b8811b0eda 0x201a0a8c01506d5)) (q (w 0xb74187415985e6 0x30e20980c282c7 0x154a0bac4b10529 0x161c1cc41878582) (w 0x6462ae858c8317 0x17a41f381b50219 0x157c14d410d8bea 0x220c9c3bb0006))) (q (q (w 0x72400441ab8546 0x6d60e38008835b 0x220e3c5810011 0x15e400441c98afe) (w 0x8e61568008844b 0x2214ac2970011 0x1c4004407380e6 0x1be037800880e3)) (q (w 0x220e6c1cd0011 0x7d400441f383e6 0x7e60fc800883eb 0x220e5c1cb0011) (w 0x87400441f783ee 0x86e10d8008843b 0x80a004c21f0011 0x82410042038412))))) (q (q (q (q (w 0x81610482048403 0x1e20ecc20903b1 0xb7401040798412 0x4cc00582b68043) (w 0x105420c841f09ba 0x1dd208dc11b0ee2 0xecc08d820989f2 0x46e3b881330762)) (q (w 0x31e208bc1170ee1 0xbc417580f30576 0x114c41b40f386b6 0x84402f805b01e6) (w 0xe943a081e5041e 0x1b5c37f85370366 0x45c3b786150f6a 0x232c17287970392))) (q (q (w 0x1684297855b0afa 0x1dc416c83b3075a 0xecc104811b0266 0x3ce3b883b10266) (w 0x36c00b41178cc2 0x73c29a411b8eda 0x12c433741338636 0x87e17986968413)) (q (w 0x69c0528703013d 0x1dbc04b82d30b7e 0x18dc33085df0bba 0x11bc20c841501e6) (w 0x7243068534813f 0x29b44c68c1e814b 0x190411542978a2a 0x29b46318abd05aa)))) (q (q (q (w 0x1dd42cd817f0ee6 0xefc1c687f918ea 0x3cc3a083a50376 0x552115c5150ef2) (w 0xc3419d415586de 0xaac0d283a30742 0x2940e586610ede 0x3cc31b83b3075a)) (q (w 0x3cc1558696814b 0x300c1b787748397 0xdd441b429b86aa 0x193c3b9429b8536) (w 0x1dbc0d283a10536 0xebc2b481cb022e 0x19ba052c0a50ed2 0x3ca0e5c773095a))) (q (q (w 0x12dc245429b8d2e 0xa7e1d6860d0762 0x8ac3ba816d0f2d 0x1eac36b867d069e) (w 0x15bc3a086150f6a 0xa7c3b481cb014a 0x262c00b829b034a 0x72e13c820082db)) (q (w 0x2942b7816d1305 0x5b616084ca814b 0x29607980a5043d 0x972099c1c90265) (w 0x105420f84190412 0x12ec46540a5814a 0x294465831f014a 0x824609811a8413))))))) (q (q (q (q (q (q (w 0x14c2052c0a51196 0x5a08dc2250766 0x8260528799019a 0xeec0c9854b0a85) (w 0x1dd41608bc10ed2 0x2943cc82090b8a 0x87e61f879707b6 0x82410f82db059d)) (q (w 0x8ae16d8618843f 0x1db212ec2db0c3d 0x1dba10fc21f1462 0x87c465429b84e2) (w 0xb5c5138772843f 0x87e465821f0412 0x2c3433082e10edd 0x3cc10480a50f32))) (q (q (w 0x16dc353429f843e 0xa7c07182a18cba 0x45c10f429f86aa 0x1dbc1ba82a0822f) (w 0x38c0748837022e 0xa7c0528799121e 0x7c1dd876c822f 0x1eac07186ff14b2)) (q (w 0x185458687690f6a 0x7a40f585630266 0xeb43a083a503ca 0x82405287990766) (w 0x156200fc117043e 0x7c3cb85b7075e 0x7e08b81dd0766 0x82407986610535)))) (q (q (q (w 0x7ae3ba8117843e 0xda40b5401f803e 0x18c15587a1034e 0x7c330876f00ce) (w 0x824052879901e6 0x5f400b401f843e 0x20da00bc0a50f32 0x82400f801702e2)) (q (w 0x5e079821f0d2e 0x5c3b9827f043d 0x157408d8796803f 0x31320b5c21f0ade) (w 0x32743cd417187b6 0x22f41ed898b0322 0xffc225829b8caa 0xf6c311817100b2))) (q (q (w 0x1ecc395898b074a 0x1ea408d87970a2a 0x2943cc816b0c2a 0x46e10f80170ee6) (w 0x2a42db80970bb5 0x29431b80790bb2 0x1dbc0d3846f0c26 0x27c10f80f30cc2)) (q (w 0xb741d8852b054a 0x8241d9801f0eda 0x1da408d86610ede 0x2a9203cc21f01e6) (w 0x20dc1ba89cf055e 0xa9403c87a108a2 0xb741d983b10a56 0x1a94104801f0eda))))) (q (q (q (q (w 0x46c0b586150f6a 0x1dcc0f580f10ed2 0x1dbc0528799002e 0x7e10f80f30cc2) (w 0x1dd42e286b30f2d 0x1dcc00f8133022e 0x2943cc8209002e 0x74a00fc3ad0766)) (q (w 0x804112407985ba 0x16dc2f885510ab2 0x30fc47a409794d2 0x184455409f91f6) (w 0x8ea052cc3f1006 0x842054c1ab052a 0x1c94367805b0072 0x4c007821e8073))) (q (q (w 0x1ab452183ef002a 0x14ca02dc4af0c26 0x34a079c5a3078e 0x105c06140d388e2) (w 0x45e2f585548187 0x105c209855b0b46 0x177a08dc4f1078e 0x2f2a0b5c2ab0392)) (q (w 0x5aa0b8c3db01d6 0x2120b5c46b0b46 0x17ac29b40858052 0x216306808503d7) (w 0x96441380cd068d 0x11ac221808504aa 0x20240b585c5113a 0x34c47388f7096e)))) (q (q (q (w 0x12d427883c70c1a 0x18340f540858b46 0x8040ec825e8403 0x11b404084430106) (w 0x22742d18085034e 0x34c473816b0b8a 0x202427883c70c1a 0x21625a88f7096e)) (q (w 0x210c07181dd0165 0x1b5c385812b0422 0x1c843ad872d0d4a 0xbc06580bf0cee) (w 0xb0424684750762 0x147423f81b303b2 0x22c41ed88c90236 0x171444e8067010a))) (q (q (w 0x239c47b84b71012 0x13c41e3860d01a6 0x13441381eb096a 0x183404084430106) (w 0x21445884f1078e 0x168c23684b5096e 0x6a405d8c66805f 0x110c286836304aa)) (q (w 0x2274017846b0b46 0x23dc25b88090b8a 0xf1c30680d311ce 0xbe25a808509e2) (w 0x104c2d181c9022d 0xbc27883c7082e 0xa40ec402f8186 0x168c29b844304aa)))))) (q (q (q (q (q (w 0x3fc00f402988d6 0x81417b4081820a 0x5b44c383f307e2 0x20e16e82f30582) (w 0xf7a042c3cd1395 0x73416240b3879a 0xaf41cb8220817f 0x18040e386188187)) (q (w 0xbf40f9823a8197 0x34e2d98407058e 0x1cac070c3d901c1 0x115c22440ff9316) (w 0x8440298292820b 0x82c06286651376 0x6ec05883310642 0x19f406b86d70a52))) (q (q (w 0x13dc1584053856a 0x61a058c36f0582 0x45e157815703e6 0x193420684350031) (w 0xb6431585a71892 0x46e0da83048033 0x5b62de84590bb9 0xb120c3c5730c29)) (q (w 0x128208dc39b0236 0x91a0e3c4ad0666 0x23620ecc22503ea 0x262c3da86ff03ca) (w 0x5400b41eb8f52 0x13d4276800f0026 0x16fc0478196802f 0xd9c0fe84b1133e)))) (q (q (q (w 0x2ce400b862b14d2 0x208a0f9c08d006a 0x7cc09741f5819e 0x17fc13d809a83e7) (w 0x12c40d881230d72 0x53a091c3e309c2 0x1fda005c8a50016 0x7f4258834b01aa)) (q (w 0x29a400b8367032e 0x18ac4cf82811672 0x2c0468035157e 0x1764054400b83e6) (w 0x127a0a7c5d50bb6 0x7ec0054197820a 0x1d82005c08d006a 0x12c42918507129e))) (q (q (w 0x16940d585de83e7 0x19843b341fb8392 0x7cc0fec80b0016 0x7ce0058661025e) (w 0x148c283894f0691 0x7cc45286f50962 0x1984125806883e7 0x198409781fd0016)) (q (w 0x119c1c7412f8016 0x7240e7853283fb 0x82e02588c08403 0x14dc20d81eb1119) (w 0x16c41aa89c30402 0x17dc29c865b0906 0x1eac4a4820b0be6 0xd8421c843d0c2a))))) (q (q (q (q (w 0x148c1c181fd115e 0x2c0f984d70962 0x4bc4558563114a 0x7ce09788a50dea) (w 0x7cc09886610e5d 0x4120f9c00b0c26 0x272c13a83cd0462 0x71c100c591070a)) (q (w 0x18cc0b7847102fe 0x1e20e3c45b0cae 0x1774082852d062e 0x6a440581db019a) (w 0x115c1c18829038e 0x290c52c84d102de 0x195c31985f5129e 0x11c4105864f08b6))) (q (q (w 0x71e00581f30952 0x3940bf8201003d 0x5bc4a784710096 0x12a45218a5909a2) (w 0x193c22d86570c66 0x41418b802081cb 0x1fdc0ed80cd0bba 0x198440b80e50352)) (q (w 0x195c0b78633038e 0x290c22b845b09a2 0x2964327820b0706 0x7cc00584710952) (w 0xfdc2398bc4838f 0x253c283846108d6 0xa1c07b83628403 0x21146018391113e)))) (q (q (q (w 0x16f40c6899306aa 0x8a43ac846709a2 0x80427584f10f4e 0xf6c25b81b10fd2) (w 0x1cac3da871b11f2 0x1a401a86150f66 0x183400581c70cc2 0x7b424c406983e6)) (q (w 0x1e6c42286cb03e2 0x102c0c889930bb2 0x13c4114844508ce 0x184c4e4820109d6) (w 0x19541ed81f3096e 0x16c428a87b30e56 0x262c03488f3083a 0xd42fc86150f52))) (q (q (w 0x2c33088f9038e 0x11ac239848880d3 0x7b64a781918a0e 0x534006837d090d) (w 0x13540f6860d0632 0x11ac45784730c62 0x253c28585070332 0xed4618400d896e)) (q (w 0x2cd4032824d0f66 0x195c0fd80f70be2 0x2724601888d06c6 0x73c37782c4829b) (w 0x20c44641ed8392 0x5340f68699093a 0x158c0e3803507b6 0xd540d887d91156)))))))) (q (q (q (q (q (q (w 0x12dc00589931066 0x13ec1e4408383e6 0x1f144c584270ef6 0x18842cb86470f7e) (w 0xde432b814f0bea 0x184c19a8c03111a 0xd542b18125016a 0x53645588a90a2a)) (q (w 0xf3c1af82c107e5 0x27244198083029a 0x16f440b89930a72 0x13c4222846709a2) (w 0x12dc00684d70566 0xd400588b303e6 0xf12006c069038e 0x172c02b80d10e42))) (q (q (w 0x14340fd817b0492 0xffa02bc51d07b6 0x1a6230846f0a42 0x172c21283a70eb1) (w 0x1a40fd80670492 0x1a94395889f06c6 0x18543da87b30ae6 0xd41ed81f308fe)) (q (w 0x2c33088f9038e 0x61c01a40698a3a 0x2c33088f9038e 0x2ec26884208107) (w 0x2ee076838118ce 0x2bfc2d882671089 0x1a944c58059083a 0x185428a87b50f52)))) (q (q (q (w 0x71c01a806911e6 0x20c44f88f9119a 0x17e40f786610016 0xd4006800b0cc2) (w 0x18c3ec4069838e 0x15c230846f07fe 0x1a94395888d06c6 0x18543da87b30ae6)) (q (w 0x1fdc45081f308fe 0x71c01a83db001a 0x15e03488ab0ac6 0x20e2b181871119) (w 0x14340fd817b0db1 0x18c5e58bce81a3 0x344230846f0fb2 0x75405d883301d6))) (q (q (w 0x158c1ed81f300ae 0x1fdc04183630b4a 0x71c01a800d1156 0x334266405780d2) (w 0x195c207824f0bea 0x13442de881701ee 0x7cc02b82b308ce 0x1fdc0418363046a)) (q (w 0x71c01a800d1156 0x102414d405780d2 0x164395862307fe 0xf6c3d487b30caa) (w 0x185402cc5150ac6 0x158c45080571152 0x22ac3fb808305c6 0x71c01a800d00d2))))) (q (q (q (q (w 0x1744278228801b 0x9e413140578ae2 0xc9c02b83ed08ae 0x1d3c2b8867f0122) (w 0x15e2db865d14d2 0x2c3407880eb1069 0xd4314822500ce 0x12dc254817b1016)) (q (w 0x13c423585070a1a 0x4bc2db874f0452 0x343308a690be2 0x12a415c40698016) (w 0x17943d38c728107 0x76c2ed85970a4a 0x16dc0dd83bd0fd2 0x119c4798a690c66))) (q (q (w 0x1de43da867d0dae 0x102c11286150f56 0x2c006806900ae 0xf9c24940918cc2) (w 0xa740338aff108a 0x18543da86a50122 0x102c1128083006a 0x16dc4e4812f00d2)) (q (w 0x198402b8a690bea 0x15c50b800b001a 0x15e330800d0016 0x1bd2034c571109d) (w 0x1cbc45285070962 0x246309846b00ae 0x36c180840f03a5 0x24421e88170bb6)))) (q (q (q (w 0x22943a788af08d6 0x17d42db89c90cba 0x3402b8a690c66 0x1140ad80968123) (w 0x156427084a704f2 0x17c404883e30246 0x1cbc53485390cba 0x15c00686130b6e)) (q (w 0x223419e8832808b 0x19c58680f101d6 0x12a40bd87f7006a 0x11ac283850d096e) (w 0x1143a782b3115e 0x15c00687370ade 0x2b7c4e382728123 0xfc401040d18b6e))) (q (q (w 0x2284446838500a6 0x18cc2db865d115a 0x205c2b786150f6a 0x3442b888a90e6e) (w 0x264c02b800d14d2 0x12dc005809108ce 0x8bc2704123808a 0x7fc1bf809b0916)) (q (w 0x6c43ec80650246 0x197429c84b71326 0x29a42f885b71392 0x18543d9872b08ce) (w 0x11404887370ade 0x43204dc057001a 0xcf4201888d00a6 0x1fdc03386271066)))))) (q (q (q (q (q (w 0x3442b888a90136 0x18543da86a5102e 0x2442338083006a 0x3453487370ade) (w 0x11402b88ad1142 0x2c1d488dc801b 0x60c5b2849c808b 0x227c06f884480a7)) (q (w 0x69c11340579016 0x170408686568123 0x12a4327820b08b6 0x1ba432e409b88e2) (w 0x37e23884a90c9e 0x1160068c5f0089 0x19ec0ba85230a89 0x245402b80e30962))) (q (q (w 0x1bfc022835506ea 0x17e444f86150f6a 0x34155800b0262 0x540098208808b) (w 0x30bc3d54057801e 0x1fd440086150a2a 0x354449410d9006 0x5ac5d6810c8247)) (q (w 0x18c410584b100ae 0x3432d85f30c42 0x316c3fe412f89a2 0x4a413f83db0c2a) (w 0x317c097803504ca 0x3403a800d0556 0x4d4291805680eb 0x5360068469025f)))) (q (q (q (w 0x20e20a7c5171125 0x1ed437f8ad901aa 0x56e0a782b50c2a 0xdd41aa812f029a) (w 0x3403a8305065a 0x185431d813a829b 0x56c3fe810d1002 0x1140a6817502d6)) (q (w 0xc14196837506aa 0x20e2022c00d00ea 0xd4094827f1806 0xdd41968045021b) (w 0x3403a8355060a 0x196c3188056808b 0x3a441f407589a2 0xdd460d82ed1006))) (q (q (w 0x1ed437f807506aa 0x4bc0a782b50c2a 0x1d6022856f001a 0x16c432d85f300a5) (w 0x33441140538cba 0xd54029412f9006 0x1ed437f812f1836 0x1d40ba814f0c2a)) (q (w 0x1d6022856f001a 0x4ee30a83db0939 0x1d401a82650252 0x1322022c0450ade) (w 0xabc162407597ee 0x1140068305036a 0x3402282ab00ea 0x177407b85d8829b))))) (q (q (q (q (w 0xf20a7c4670b7a 0xbc41ea85b101c6 0x1bfc0f2849d03d6 0xafc449403d8f6a) (w 0x56e006804505e6 0x14c0bac4c311a9 0x15bc00682f30c2a 0xd5401e817480a7)) (q (w 0x15bc0ad861500a6 0x3402282f3029a 0xf6c2b18c28807b 0x994094827f0ffa) (w 0x114179803d006a 0x3dc5a4403d801a 0x16f409a8395089e 0x1b1418283750d52))) (q (q (w 0x37c1c1804b0416 0x11c42548a590c9e 0x15a022c03d001a 0x6945f881111486) (w 0x10ba029c4b705e6 0x77407180eb019a 0xb2c2d88a791796 0x11cc27583f90cba)) (q (w 0xf6c44b816b00ae 0x143fa889900b2 0x18543d4898b09a2 0x3401e8053006a) (w 0x8f40e14111808a 0x51c0a5831d0676 0x2f2c48b84290b1e 0xad41ed841d05d2)))) (q (q (q (w 0x15cc4c5865518ca 0x1ea400682ab0016 0xfe43da867d0dfe 0x19742d8847309d6) (w 0x4a609784d100ae 0x4bc30a8c6f0f51 0x13c4235827d0b1e 0x1430a81110252)) (q (w 0xf40298045006a 0x3344014111801a 0x14c08882ff0ac6 0x43a088c00d007a) (w 0x1ed437f8b5317fa 0xd5402280350c2a 0x18c6164129801a 0x158c401883f0fca))) (q (w 0x245423786fd0d46 0x42c10c858f03f6 0xd5418283750252 0x3401e80530222) (w 0x85c045006a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,100609676443681),(1,8322211925),(2,1491011),(3,118759538024601),(4,8560081975006121230376),(5,2072697),(6,1572985),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,139103053734094),(12,16980222004),(14,446468079780833628190824606195619277062160),(15,9798992004),(16,8781699636560475422772),(18,125354526933077),(19,16980312269),(20,604183958513357737618859008041),(21,103669226418631032005124134),(23,1031443625975324792),(24,1117010369560313872),(25,1031427681042202664),(26,14362288214),(27,74961296977412846721966109),(28,15348159481073740578823),(29,128450951049373550557331463),(30,126458065764473),(32,9150296712871999447073),(33,1860055372157902903),(34,126458267091065),(35,15436669071),(37,118761685926023),(38,1116976278525190177),(39,59847953106111429574983815),(41,14295769241),(43,119860593524789),(44,933443363427704260386192015385),(45,16711868576),(46,127008962699471),(48,16711688345),(52,130857387729101),(53,84121834545192),(55,79723788017704),(56,84121834528808),(57,84122371432488),(58,106115624206388),(59,117653516230681),(60,959370086669647924),(61,15385147562957692182545),(62,14905446628856175190060),(64,87421443301508),(65,127008023158991),(66,9003042551046614982789),(67,126458535805143),(69,389300641935207681905832873525591345864708),(70,2072663),(71,10201243701),(72,12953198644),(74,7637668202979213320328),(75,1040440377788973190),(76,118761216024729),(77,1035946126090969140),(78,113260906021007),(79,8053940326),(80,16980295735),(82,136896043286552),(83,62871780364728738858016904),(84,12483698728),(86,139102516600884),(87,981897982156128310),(88,106115490046004),(89,8449577176787116400692),(90,548888),(91,127008962437172),(92,12013690932),(93,8707894644215846830239),(95,103363018915880),(96,118211594346649),(97,70126183859667699789512744),(99,74960521948436180108754997),(101,16711983144),(104,138004280434896),(105,100616857894952),(111,126458267345086),(112,267917366293711336718677490948565858301919954787680260),(114,76171329615220640033800345),(115,117111746928773),(118,14698340511),(119,1261043631469543441),(121,1044961021927202980),(123,1071982619355644077),(126,9150409306713055330424),(127,321053638041412640022970799063141983885994336731578372),(129,9150553418602596302968),(130,129756265242800),(131,1121512867729973332),(133,1035927977973948456),(134,529902416597908811101919232053),(135,100059182440473),(137,9150553421901131186296),(139,869298644212678696),(140,108202919607636519171842089),(141,869298093987102760),(145,954863180184985625),(147,1603340847884836949),(148,69520282103816037780488245),(150,262463237633895815541051154436),(151,126454038577205),(152,138552828133500),(153,1031448572635545640),(157,4464580496829645774889),(159,1071983720074371111),(160,74959046177398833338679416),(161,2150128559605231334346751075393563),(162,117661971955737),(164,824256599485046934),(167,9150621002285498867753),(168,119860929085644),(170,126456790745271),(171,106115557081140),(172,106111194005528),(174,792353564936710433623025090592),(175,106115489988761),(177,959370085729984564),(178,106113676853272),(179,16912449656),(180,127008962355252),(181,125907840278568),(182,1044953875235856560),(184,1860043276791570457),(191,118211795673241),(193,36574064795469738422902806),(196,12953321524),(197,4021840609816753848364),(200,1098999269854716110),(201,463926292795531286),(203,8707836098522014933168),(205,120410953392288),(207,963870386418819095),(208,986407079945707673),(213,11879686184),(214,95118829854760),(215,136349643374677),(216,14496768145),(218,95118829191208),(223,16845897780),(224,10773132750418941878276),(225,51177306242105847302383458256748167174),(226,10773348927599370608644),(228,15638241320),(229,860287595594170409),(230,90718635196456),(231,125905154768936),(232,9335151503865624060082),(233,1098981675118133300),(234,125905692565556),(235,125905155432500),(236,127008761045032),(237,12483698833),(239,16711860310),(241,9150616485490188025908),(250,126450682994713),(251,100616522227752),(252,127005875298344),(253,125908041441320),(254,138552962351311),(257,1035927981531652137),(258,1035923583015108649),(260,80273342496821),(261,1035946675981140174),(262,126450682994741),(266,257511175503594338563137994769),(267,138003206561927),(268,126459139006569),(269,792724804889280552),(270,1044931881714614312),(272,1044926384022028328),(273,3800484193329906098198),(274,15638257704),(277,16712106024),(278,12819202207),(280,1135037413527888044),(283,134152365310004),(284,11879456808),(285,12483674284),(288,7637807817866398056593),(289,13134550210374361554989),(290,136353804877852),(292,12101609091893540757529),(294,9003042556542897758381),(296,106115557187636),(302,16711876648),(304,104465886683271),(306,1035945576267456614),(308,1477237858758156356),(309,886396201694835028218805321794),(310,9150611947249232846885),(311,1035947774888738918),(312,12953509940),(315,16778911943),(318,120960239280287),(319,8120885333),(321,31435871731111196889497625),(322,118761551691981),(324,14905446628855839596585),(326,9150337241971252297848),(331,31435871794170939534786596),(332,16980336856),(334,138546787024920),(338,12953534641),(341,12953460776),(343,106115557072948),(350,1044931881580167208),(352,12282388532),(353,12550823988),(354,12617809972),(358,138551150108725),(359,16712007732),(360,1121513969188003924),(361,1135037413527748797),(363,16712114228),(364,16980549684),(366,16443416628),(367,16644751446),(371,1116971880478351369),(372,1022571721747150195295640870967),(377,12953264180),(384,12819341489),(385,2072789),(386,12953575596),(387,1794238),(388,16711360552),(389,126035017979635242799349786),(394,134151425646644),(397,16443547700),(399,16711876660),(402,14020088505352482938909),(403,15504023718),(406,116559843369065),(412,972895729294188596),(413,1135011022429847605),(414,15503646879),(415,13134545706773861802025),(416,134698496884788),(417,1139516270854783028),(418,1022570511271587882051303555076),(419,1098981675453677620),(422,15503843518),(428,93997819861729392307134505),(433,1499308),(435,16980541660),(438,11437373174605322559519),(443,3800421109945612812296),(445,120410818682932),(449,134705611210967),(452,31133566489228495978668073),(453,137455597453414),(462,117658012811350),(463,106115154231348),(469,136347495604277),(479,1603336999258103813),(480,1117012568382734456),(481,257522660963008507887502041096),(489,684615869078872088),(491,125351037149237),(496,3837386685925652897799),(498,16711868569),(499,134152365383732),(501,126458200178887),(505,9298257997024627933236),(506,139104865493112),(508,120960977617050),(512,74961370498663569405911081),(513,1433759),(515,12819292332),(516,188022327484495),(517,138554036224207),(518,139100905914420),(520,15053020595190753755202),(528,1031444175731146949),(533,986383987449782427),(537,1044961021390094500),(541,1067474072463122637),(544,125906027847732),(547,15235055668),(551,819742003801809029),(552,10330361345906179227665),(553,16979845172),(554,1071984268623208631),(558,1026939476591665204),(569,117112150016204),(574,1044961022799355956),(576,3800484193329906098217),(583,16980312277),(587,100616455241780),(589,104465618534452),(593,819741999438700567),(597,977398225181523992),(608,14228324405),(609,126454038577237),(613,117110606282804),(615,121508518412443),(616,1695934),(617,1044961021926613044),(620,103064763508823717417771046),(621,16711360564),(626,120410819035188),(628,11678351519),(631,117110606028852),(635,106115154108468),(639,8458309563629885174702225714749481),(641,14362550358),(642,16980418748),(648,116556286443604),(653,15436906723),(655,1010196854899861889354893475906),(657,126458535796889),(661,1099002567986733108),(668,1949907),(670,8377402720568368475406257415856166),(671,1753174),(672,1044961020786090036),(675,139104865665144),(676,72241435158665718756802612),(679,36573806464465124410597401),(699,8117540287063797670020),(708,3948067158065498464297),(711,711652309847171095),(712,864796144030818462),(713,89770712068139015456874534),(714,57430728741723228793978967),(718,1639370194458083372),(732,136904567349461),(733,11474370266437979136041),(738,463918594066292761),(739,13208332683068834242601),(740,125908309442644),(741,12101528030948404568089),(745,1044962122311327951),(747,118211795796121),(748,1117020816129425449),(755,127008962691278),(786,3800421122591674408982),(787,10330568511489306730504),(791,1581228),(802,2040023),(807,14430150854),(808,4464580474287509782550),(810,3383639),(820,3481897),(824,1751958533056086060),(825,1823994134176776196),(827,1842008532686258180),(829,118211460210841),(831,15504023687),(834,6004316231099598000573751083728900),(837,12282380460),(839,1135012671898615963),(844,206716307038249),(849,3514649),(850,3547417),(852,126457864577158),(854,14497194144),(855,3514655),(858,120411020501152),(865,869295345074798742),(868,10920936392636995239961),(872,3449129),(873,154487222747158),(877,1040450275608510671),(881,125908578640077),(886,1949915),(887,127557309030589),(888,257522055762161382530610438152),(891,16711983319),(895,3547447),(896,118211795673247),(901,10330568530181809758233),(903,255046176052570540550318596104),(909,3547457),(915,3449161),(916,3481929),(917,3514697),(919,1117010369560707136),(922,1139547059529613432),(924,1117014217918627960),(926,14698422455),(935,1892571),(946,10920927384338698674184),(956,3416421),(958,3481957),(963,3481959),(987,26296534901074886576562205),(989,126034354072493372836585513),(990,1117012568181407864),(992,3416445),(993,9150409303414520447096),(996,11437373174605322534943),(1005,127557309161648),(1066,1823994134915129350),(1068,83572547723273),(1069,16443564239),(1125,1116972980930379896),(1158,3383607),(1167,120411020517526),(1176,1116981226327506974),(1177,14429659281),(1191,14765719759),(1203,106114684543129),(1210,3416373),(1213,3514709),(1221,3383655),(1225,118761215746201),(1232,31133566489222998084861974),(1235,1387141674270367780),(1240,1531292598890307652),(1251,130857454665901),(1252,2007278),(1259,186923755470933),(1263,9003029041897000100018),(1266,1581215),(1277,11437274089914821238809),(1284,9224471039422963835027),(1292,130857454641328),(1294,10920940892388331929625),(1304,2040021),(1309,16778797239),(1312,31435871780660139646042134),(1313,14497210528),(1315,32644834507279762436161544),(1323,106115154460838),(1324,14430150806),(1332,2048231),(1334,1612345298226176038),(1349,11437373174605322436639),(1363,1135033556780195901),(1382,108202698242201285109932073),(1385,26296571794562482897608708),(1391,127558852673712),(1403,1540281106178498585),(1407,10330568530181138620424),(1413,18858582120),(1414,4464580457792821968904),(1425,1892542),(1434,25233924137),(1436,2072783),(1441,31133566412661804285370376),(1444,9003038047446853369988),(1449,93698872323617310477033496),(1450,65289927304997658451706002),(1454,2109531549725444853037173026586632),(1455,19647073881740212246355976),(1472,131407076188294),(1484,118211594150041),(1485,16711983320),(1486,16711983257),(1494,14227513369),(1502,1612380482732597335),(1504,2040037),(1509,227054990180374),(1528,118761551667360),(1531,1556655),(1535,1098997070630109389),(1539,14765260945),(1551,13134550210374361849892),(1562,136905574121687),(1567,2040039),(1576,1556591),(1583,106115624206489),(1585,2150190453584401461496005454520324),(1597,89464348029149190027550728),(1617,14765252753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756144 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3408582ab00e9 0xc14157811a80eb 0x34155810b00ea 0x2fc40d0805680eb) (w 0x1fd2085c4b7034a 0x3401e810b021e 0x44608c8802821f 0x16c4088854f025d)) (q (w 0x18543d4898b0cba 0x15bc00684d10216 0xd401e84d1021e 0x42a087c075008a) (w 0xc1409482a7029e 0xf40068613021e 0x1392087c0750ade 0x2bdc00e4111876a))) (q (q (w 0x9f441884a308a2 0x102408880af09e2 0x172c124842508c2 0x16435286550e56) (w 0xf6c3da87a90f66 0x226c3fa88990d32 0x15bc01e847f000a 0x3408782f300ea)) (q (w 0x200a00ec045006a 0x60a02cc56f0276 0x1522057c0f118a2 0x2c345fb865d02f6) (w 0x2bc137806709d6 0x16407884d10ade 0x208a088c00d05e6 0x20fc0338b0d02fa)))) (q (q (q (w 0x13c4235827d015e 0x7402c80f10222 0x1d42b7803d09a2 0xd4006810f05e6) (w 0x794328403d808a 0x446275850c815f 0x20fc03386271045 0x1642c78b0b015e)) (q (w 0xdd4153814f003a 0xbcc01e8355060a 0xd403a856f021e 0x760068613008a) (w 0x54009800f003d 0x2864009c467001f 0x1d3c11282ab15be 0x2c8c00e40158b6e))) (q (q (w 0x156402484a6807b 0x17c42db8539012e 0x16ac2ed404594d2 0x1d6007805988d6) (w 0xa9c086804507c6 0xc141ba8373065a 0x1d3c006803d06aa 0x74a022c01d0b6e)) (q (w 0x176c53482570bea 0x16dc233885b012f 0xa9c03a82af054e 0x34022803d060a) (w 0xf600e85b70e9e 0x2c32022c4b70131 0x1bfc42c8b530946 0xe8c3da817b034e))))) (q (q (q (q (w 0x156c16980450c2a 0x2b7c2ed80f7006a 0x2c02b84670106 0xdd400a85b70e9e) (w 0xf45918305054e 0x25a01ec00d003a 0xf4233885b055e 0xc141538059001e)) (q (w 0x743a785b71646 0x38c5e5401d801a 0x2cd41ed86c30f52 0x99416682ab054e) (w 0x19ec0aa83a1006a 0x3c235800b034a 0x7439e836f09a2 0xd8a005c4c1001a))) (q (q (w 0x168c2ec403d854e 0xa942df8a190bb6 0x2c4128811702ae 0xff402a8676808b) (w 0x13f439180d70822 0xf6c2ca8bcb09f6 0x1fac3e681651002 0x15e05a88051006)) (q (w 0x33458680630f9d 0xed409080ab00ae 0x295c22180e30092 0x17d42d5825905f2) (w 0x9f42118a3b0c5e 0x1cf4268800f08d6 0x69c0bd836f006a 0x13c4085816b001a)))) (q (q (q (w 0x1cf41b784d1001e 0xe6c1d08219001a 0x11400580df02d6 0x1cf4268800f08d6) (w 0x3400e836f0c26 0x13c41e38028806b 0x177a014c5f10bd2 0x18bc01485ab0bb2)) (q (w 0x3c23580451476 0xd439e836f09a2 0x3c23580450016 0xdbc309873d09a2) (w 0x7401e800d003a 0x741b78b23001a 0x2fc4007400b801a 0x1ad4521800e801b))) (q (q (w 0x66c006401d8d5a 0x822006c4a91486 0x127a014c06b00e2 0x19742f982171702) (w 0x9c00740358cb6 0xd9c59c8016804f 0x1344183800e802f 0x3c23387da807b)) (q (w 0x1160e481cf0866 0x1261aa8c5105d1 0x15e17a83010435 0x3442e9846b001d) (w 0x1663a78a690be2 0x2ce400c86ed001d 0x25e16189de80eb 0x1fd204cc4b10671)))))) (q (q (q (q (q (w 0x72a055c88d05e6 0x9a057c3270cfe 0x2002013cb390532 0x16fc20640b185e6) (w 0x22a203ac50500ea 0x1a400740b18162 0x54a034c5b70e9e 0x2d22008c1790022)) (q (w 0x96c2c8815f089e 0x5b408281c90462 0x5bc32b86330152 0xe0c06f85bd129e) (w 0x296418184710416 0x2d6006864f0952 0x28a07bc22500b1 0x6a45a4807f00de))) (q (q (w 0xdbc0bf80a903f6 0x2d41bc84070702 0x11c06f8383001a 0x3dc327804b0d52) (w 0x212023c4a908e2 0x12b45ff406f8c1a 0x2022042c2dd08e2 0x21a051c827019a)) (q (w 0x253c235800f0e9e 0xf4c3fe40b58a0e 0xaf40358206819b 0x1a447840df843a) (w 0x41606d88da81ef 0x28c45881a5001a 0x12c4013410b904e 0x11c08240278146)))) (q (q (q (w 0x3941054047904e 0xe1c23880270706 0x41405184b10216 0x1bc444e4027904e) (w 0x304032828f11e2 0x14e43f3855b0ae2 0x9c2db893300b2 0x28c0858329008e)) (q (w 0x31c46d4027904e 0x1660838892808f 0x9a060c0d511a9 0xbc37140278c8a) (w 0x31e31887bc805f 0x10aa036c06d0281 0x5dc0b987bd0126 0x23c2049c1950482))) (q (q (w 0x72427180f90446 0x23dc06f88db1086 0x94c00a805312ce 0x239c41382cd0676) (w 0xfd4481889d004e 0xaac0af8c5f061a 0xf0206fc8b10146 0x264c072cbf10d6a)) (q (w 0x28c083c199096e 0xee0ee803a8217 0x241ee808900aa 0x2628e81c90386) (w 0x8741ee80890075 0xee28e81c90386 0x1ec2f4826b0715 0xec46488f11692))))) (q (q (q (q (w 0x1f9c04584fb09fa 0xa4038807308ea 0xad447d88c900a2 0x3e41ad80a3096e) (w 0x1abc37d8787050e 0x6cc06b80c50dfa 0x1be44ba89a7047e 0xca4046890306da)) (q (w 0x37c08588430f6e 0xee01388e7113a 0x77447889a111ed 0xaf410d8009044a) (w 0x28c46481a30fce 0x6cc37d80f9056a 0xdb437c8975134e 0x227406f802711ce))) (q (q (w 0x24072850e8013 0x269c062823f0076 0x1edc37c828712ea 0xca4085884306da) (w 0x227406f802711ce 0x2641380a3096e 0x2401dc3ab11b5 0x1e25b80068013)) (q (w 0x15605184b70271 0xbd426880c70cb5 0xd8c0d581ad0436 0x2402a87c301ce) (w 0x15dc28340558146 0x2f40698235099e 0x1c423a81010592 0x12dc00380550052)))) (q (q (q (w 0x1e01d80a30012 0x1eda004c3db0785 0x1c01388e70802 0x22c40838843096e) (w 0x227441380a300a6 0x262b380088053 0x11a014c0290075 0xa417180a300a6)) (q (w 0x28c25b81048077 0x13fc3674047904e 0x18340c840538eca 0x209c194805311e2) (w 0x22c4003828f00ca 0x414029c94f0076 0x1c2b38827008e 0x1562798734808f))) (q (q (w 0x318c0c581430615 0xfec109846303c2 0x1f0439386d10c8e 0x1c5c0dd81b9076a) (w 0x18842ec824d0e2a 0x53c1c882150be2 0x195c4e489c7047a 0x13442de836306aa)) (q (w 0x1ce4421844508ce 0x28c47d88c9020e 0x239c1ed83290052 0x1c14780650ace) (w 0x209c01d88b1031a 0x11c02a890309ae 0x209c082802711ee 0x15625b81b0808f))))))) (q (q (q (q (q (q (w 0x11c039c7e7020a 0x3da023c8270146 0x1c029894f0ada 0x14e05184b7008e) (w 0x156c2b8826d0429 0x1344534835501a2 0x604194800708ce 0xa4023833d1086)) (q (w 0x1e413803b1162 0x36c46d873900a5 0x209c0398827000e 0x18445640078146) (w 0x1844544029900a 0x184452403b9002 0xe743ff40478ffa 0x16602c87fc80a7))) (q (q (w 0x2eb2030c0270a7d 0x1ce003825d096a 0x30203dc4b50039 0x2260038c3f1462) (w 0x2242e28a310245 0x1860398061000e 0xb42039ca31000d 0x1c03080271462)) (q (w 0x16f422a406181aa 0x2e6c469408989a2 0x235402c80470712 0x12ec0138053187e) (w 0x1c03087fd0612 0x2f04003404780e6 0x1c184808e80b3 0x79c07f4073808e)))) (q (q (q (w 0x37414b87770efe 0xcfc28a84df0192 0xec24083bb0376 0xa4052856700b2) (w 0x14c0238003000e 0xa6013806100e6 0x83201dc08f008d 0x1660038047187e)) (q (w 0x12ec0238b9b07ad 0x382003c0070076 0xe426f87250f0a 0x162406480dd0f76) (w 0xeec0dd85150902 0x1641ed8567000e 0xc03980290656 0x9c0308053008e))) (q (q (w 0x9e1ba865c800f 0x4a003c00b000d 0xb4c0cb401388d6 0x2240574029801e) (w 0x179c2b88467069a 0xee0688a688073 0x72023c06908ce 0x3a00ec4b70332)) (q (w 0x1665218bf10222 0x25a030c00700e9 0x4cc210823b000e 0x14640b4805d03b2) (w 0x240a02ec0070636 0x151c030800b0b72 0x1a65e0800b1206 0x2022039c5030ffd))))) (q (q (q (q (w 0x11f41a840758016 0x8dc16180070392 0x18dc18d8447058a 0x22c2044c1cf00d2) (w 0xbcc044408b8016 0x4fc1784089800e 0x40c250408f9796 0x14c25584710166)) (q (w 0xe447b4097800e 0x7942b38b5c8147 0x23dc1978065051e 0xe441387e702f6) (w 0xbc3de81b11486 0x1a41ad84b706f6 0x1c24882f31162 0x1941478008805f))) (q (q (w 0x1a6486853c8013 0x25c01781071085 0xbe03a80890016 0x232c35486ef02c5) (w 0x17401e804b0c9e 0x11c40e781c901e6 0x2c47384a900de 0x1c18a405d800e)) (q (w 0xaf4146821c8113 0x2240e482ab09a6 0x22c4003831b039e 0xb0c1888078812f) (w 0x8ec39c847307f2 0x17742df85bd008a 0x1f9c11c846f03f6 0xf6c5e5869d01de)))) (q (q (q (w 0x3cc017805d01e2 0x1c00581c9039e 0x11402388f6808b 0x2c04b800b0392) (w 0x1b240d98088808b 0xd5417886fb0cd2 0x44c08f81e509a2 0x2964025820b01c6)) (q (w 0x494171831b0a76 0x1bc2388045005e 0x1c00588e70952 0x1b6c39c84888097) (w 0x11c4254804b11ee 0x1c005831b11ce 0x23dc24880388097 0x114017804b0b8a))) (q (q (w 0x1c048402f8016 0x88418082608073 0x1160e481f7043a 0x1bc08a811d003d) (w 0x2272025c4a914b2 0x1c005802f03c6 0x232a02ec00b1012 0xcc0448441008a)) (q (w 0x2274160831b039e 0xce003800b005e 0xbc44e804b11cd 0x1b4c38540458016) (w 0x210a025c3db01d6 0x7542d2804b0176 0x11402e803306c6 0xbc44e80b711ee)))))) (q (q (q (q (q (w 0x1a72025c0070016 0x3f4421862702e2 0x22c44138441073e 0xcc03380450096) (w 0x227405b88f70582 0x1c02e800b005e 0x18942f28a40805f 0xff2019c3db03ca)) (q (w 0x1b3402f82110046 0x15f416740238e46 0x30a017c007005e 0x229a022c01f00e2) (w 0x12e00387ff05e6 0x77a02ec007059d 0x2e743fe405f8006 0x2c46d406f805e))) (q (q (w 0x1be017806f00f3 0x8da048c00703a5 0x1c05c4097800e 0x2ce00381c0815f) (w 0xb6205bc00705ad 0x1c16e40b9800e 0x2f6003831a8177 0xb0a060c0070581)) (q (w 0x1c0e240c3800e 0x31e00381d6818b 0xd1a064c0070681 0x1c1f340d1800e) (w 0x35600383f281a7 0x114a06bc007037d 0x1c22e40db800e 0x37e003827081bb)))) (q (q (q (w 0x2b4a070c0070311 0x1c0ac40e5800e 0x3ce003868481cf 0xd0a07bc007092d) (w 0x1c24d40fd800e 0x40600381e281ff 0xc7a056c0070159 0x1c26d4103800e)) (q (w 0x41e00384ca820b 0x13da085c00709dd 0x1c23e410d800e 0x446003829c821f) (w 0x82089c00706f5 0x1c2954021800e 0x4660038540822b 0xbca08dc007039d))) (q (q (w 0x1c0e6411d800e 0x60038000823f 0x62090c0070369 0x1c05f4019800e) (w 0x45e0038116817f 0x26a058c0070161 0x1c055409b800e 0x21600380848157)) (q (w 0x1d2003c0070131 0x18408840998dee 0xc34189865a80c3 0xaf405480c30122) (w 0x2f4044804500d6 0x1160e4811b0a76 0x72405e8c3500e9 0x32c404406b808a))))) (q (q (q (q (w 0x11403587ff04fe 0xcbc5ae404580de 0xd54147818d00ca 0x24cc01a87e7104e) (w 0x12c400588b10ace 0x4740f2853b07ca 0x1184004803080d7 0x3e442189930362)) (q (w 0xbc5cd85670066 0x1fc11680928013 0x7c063802d087e 0x1b404a83eb009e) (w 0x1a2016c199180e 0x1674192403183ca 0x13e3c8828b0512 0x8f4347822d02e5))) (q (q (w 0x83c0d980c50122 0x1f9c01680af009e 0x1efc36680f300ca 0xedc33986bf0062) (w 0x136424180d9076a 0x18dc29d80bd0a3a 0xf6c47d811d03ca 0x3d407d80e309c6)) (q (w 0xcc07c88430332 0xc44048402d8ace 0x83c11d80ff0366 0x19cc03e8289047a) (w 0x1240b986cd0046 0x80c016835506ae 0x3d442181990806 0xcc07180fb01f2)))) (q (q (q (w 0x23ec122856707b6 0x14ec05e80090976 0x14005805303ca 0x184022806b005e) (w 0x2e74397400980de 0xbc08e806b0012 0x264004c04500c2 0x19dc134851e805b)) (q (w 0x8c24a89b10906 0x262c01584d90e56 0x196c56683550f12 0x43c1da85f10a26) (w 0x79420184e90232 0x3d407d83db0afa 0xcc2c785670066 0x1ffc13f88090ace))) (q (q (w 0x1140048805005a 0x26030806f000a 0x2447b8571008d 0x1d2011c00b173a) (w 0x240118803187e 0x8e0d788da8013 0xae092802f0016 0x2342016c6f70012)) (q (w 0x33c12240318b8a 0x11601780cb11b6 0x11e47385c50145 0x1442024c02f0289) (w 0x30fc02485c503ea 0xb40058045008e 0x239a004c009005e 0x2f0444e402d8b8a)))))))) (q (q (q (q (q (q (w 0x236a004c0090016 0x17c39a40458c8a 0x2c2e440478262 0x2c00381af005e) (w 0x1e2024cbc10012 0x404404402f805e 0x124039802f04fe 0x265e0802b0012)) (q (w 0xae452811d0ff9 0xbe045811d00e9 0x12605d811f012d 0x13e08580bf003d) (w 0xbc2030c2430521 0x127c07183d506b2 0x2d22034c1e50942 0x2c478406b8bf6))) (q (q (w 0x4f4038808080db 0x164c5a1406f826e 0x11c406e8b5480e3 0x1c450e40738012) (w 0x19c0ce87df051e 0x1444257805b03ca 0x31ec096405b91b6 0x1f6092802280e3)) (q (w 0x1be0cc84b700dd 0xa5c27181bd01c9 0x291a03fc1930902 0x47440440818c86) (w 0x1adc059408b9162 0x45c02740938ce2 0x1b6004806c809f 0x2408380bf00d5)))) (q (q (q (w 0x3c07e81d080d7 0xe1c05c8b390032 0x239c481853b0a36 0x2c48180db0012) (w 0x660058903011a 0x175c06b8277001d 0x17ec06a4085810a 0xe0c0fe80350416)) (q (w 0x239c2588523010a 0x14ec1c3800b1012 0x82042c0190c6e 0x104c054840b0052) (w 0x12a4238864f08b6 0x45410580870012 0x146c05d84710952 0x239c00c86370a76))) (q (q (w 0x2c03e80090016 0x8c421d4021810a 0xa600482d304b6 0x4c2de87390a0d) (w 0x2f2c389801302ba 0xa407c835b0302 0x44c037806b1086 0x227431b80bb096e)) (q (w 0x209c19783db1012 0xa600c80210016 0x7a400d859b0125 0x29b41fe8c1f024e) (w 0x262c02187290efa 0x138c24187450e92 0x209c01480790776 0x6428a855f07b6))))) (q (q (q (q (w 0x227447d802100da 0x1b9c030401b8016 0x209c19788550722 0x1c4c34e877701de) (w 0x140c2835b1796 0x3c41f080190a2a 0x6c1ed828303d2 0x2274036855f0042)) (q (w 0x18c1bb40198016 0x4940264029831e 0x1ce402880a68087 0x8e46518377033a) (w 0xa43f3804308de 0x64c03c80191086 0x2c44e801b01e2 0x282200cc06d0042))) (q (q (w 0x6e05d801f01ae 0x101c090805701a1 0x7dc17d82f7007e 0x30405d80490036) (w 0x3dc4c58bbc8037 0x64c4eb80e30e8a 0xc478882709c6 0x2c00d80790042)) (q (w 0xe1c29d851b0032 0x4c01d40038012 0xc47b82250e9e 0xfc02b40038016) (w 0x2ec0448091003e 0x2dc11540198182 0x239a001c003003f 0x3a4173809b06ee)))) (q (q (q (w 0x540bd893111ee 0x22c444e80e10072 0x1e4001800b0116 0x101c0908018802b) (w 0x1240fc82f705f6 0x43402740198182 0x5400c851b0036 0x22a00ac00900f2)) (q (w 0x11fc005800300fa 0x22c2001c01f002a 0x40c2ec401581be 0x13ac00780830816) (w 0x12ac00b80b509e2 0xc05d800b00a6 0x4143fe400f8012 0x6f41a2401980f2))) (q (q (w 0xe4410a8713036e 0x3e41ad8827065e 0x210c0bd856d051e 0x23c444e89030fce) (w 0x123c009805911f6 0x12dc0828055003a 0x6e00480030226 0x6743e688590e1d)) (q (w 0x1bfc54587ed00f6 0x7942e383db0f16 0x1fd44048c3f1006 0x3c005801b1002) (w 0x3e00480030032 0x2ec06080d306c5 0x23a007c00f0032 0x29a432e85f106aa)))))) (q (q (q (q (q (w 0x28c401740198b6e 0xf2007c00f0056 0x3403984f102de 0x6e52c84a9016a) (w 0x6200ec1250a7e 0x4ac00cc69d121a 0x49447b8041003f 0xc2e280f100ce)) (q (w 0xefc2ad80708043 0x243433487c90bca 0x1a7c34e86a10ef2 0x23ac0c28b5f15fe) (w 0x30fc25a8617107e 0x27c05d80670042 0x8600480030b8a 0x49447b804d003d))) (q (q (w 0x1734142401f81e2 0xe441aa865d007a 0x1f94351828f0e32 0x2a9c0bd819d0256) (w 0x30fc25a861700f6 0x17140508021003e 0xc05d806701e2 0x7c518889c803f)) (q (w 0x494005801b003a 0x16c42dd401d800a 0x1a441c853913f6 0x12bc01a835500b6) (w 0x30fc2af851503ca 0x144446988930062 0x3c00e80790016 0x53a00ec0090006)))) (q (q (q (w 0x6a439c82a90106 0x12a438080b5001a 0x360018a3106c6 0x52404e80110409) (w 0x8cc11a838101da 0x1ce41b188431946 0xddc20580e301d6 0x30403388f70bb2)) (q (w 0x240018a31015a 0x95c12d80908023 0xcbc1c882870bb6 0x2ec00080c1104e) (w 0x16dc05681671462 0xd54203874f0026 0x2bfc35187191646 0x239c008833d1086))) (q (q (w 0x494518800b001a 0x41c3800f00ce 0xb42000c003003a 0x4006c0790c8a) (w 0xb447b4001803a 0x460018a31113a 0x210c41380190c4d 0x2274458802701e2)) (q (w 0x2c0088c3f0b6e 0x19c092801b0a7e 0x11401840118006 0x4400585111126) (w 0x3e0018001001e 0x34518800b0029 0x11fc000c001001e 0x240c0648016801b))))) (q (q (q (q (w 0xd44048400f8016 0x27242fa86330b22 0x23dc2db8a690cba 0x6cc368821303ca) (w 0xd6c1c882150e2e 0x18dc478856d02c2 0x6341478065113a 0x209c19789330fce)) (q (w 0xc007800b1162 0x11ac0a840118012 0x4245cc8993123e 0x12c40fe80111086) (w 0x3400786370016 0x3e000800b035e 0x2c00780070045 0xdc1c84007801a))) (q (q (w 0x165c2ed828703b6 0x188431983550c8e 0x1c6c3e380130cba 0x25ec3a785b714d2) (w 0x120424188f70e9a 0xeec023832f09c6 0x3416f800b11e2 0x91400480030002)) (q (w 0x3400580071162 0x14a007c645000f 0x1c007861300ee 0x41400340118002) (w 0xb8c002807e8027 0xc000856103ca 0x1c0828024800b 0x120200ac0010012)))) (q (q (q (w 0x1c007805f019a 0x400880150026 0x202009c00d0006 0x12041ed83bb00ce) (w 0x1584003800f00be 0x4400980150a2a 0x130a007c0010006 0x1c61f800f020a)) (q (w 0x3e1c380078002 0x12a008c11d000d 0x1d40528645000a 0x1c00780b101ce) (w 0x1f4002c0090022 0x7d2004c00d0016 0x67c2ad853f0066 0x30fc32289e500ba))) (q (q (w 0x417180050012 0x1a2a000c0070006 0x43452b82050466 0x1d40558c3f0182) (w 0x400380110006 0x37c44e4005801e 0x2600080070016 0x1914004400b987e)) (w 0x22640cf83768013 0x2794070817b01be 0x24002853f00ce 0xc003800b0002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h28 h36 h41 h44 h58 h59 h64 h78 h81 h92 h111 h112 h120 h123 h127
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3932,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z983 u81 81),(R (R u36 Z1844 36) u44 44),(R u121 Z2974 121)⟩,⟨⟨Z286,Z4040,Z286,Z286⟩,(R u85 Z1170 85),(R u10 Z2135 10),Z3345⟩,⟨⟨Z541,Z4159,Z541,Z541⟩,(R u21 Z1449 21),(R u112 Z2472 112),Z3589⟩,⟨Z780,(R u127 Z1598 127),Z2688,Z3783⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z3953 u78 78),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R Z1039 u92 92),(R u101 (R Z1904 u69 69) 101),Z3105⟩,⟨⟨Z376,Z4065,Z376,Z376⟩,Z1220,(R (R Z2219 u111 111) u123 123),Z3436⟩,⟨Z560,Z1506,Z2560,Z3641⟩,⟨Z820,(R (R Z1657 u92 92) u128 128),(R u120 Z2790 120),Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3975,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1078 21),(R u101 Z1941 101),Z3167⟩,⟨⟨(R u10 Z462 10),Z4089,(R u10 Z462 10),(R u10 Z462 10)⟩,(R u121 Z1265 121),(R u37 Z2278 37),Z3496⟩,⟨Z621,Z1527,(R Z2616 u59 59),Z3694⟩,⟨Z904,Z1729,(R u120 Z2842 120),Z3874⟩⟩,⟨⟨⟨Z158,Z4018,Z158,Z158⟩,(R u21 Z1130 21),Z2011,(R u64 Z3277 64)⟩,⟨⟨(R u10 Z481 10),Z4126,(R u10 Z481 10),(R u10 Z481 10)⟩,(R (R Z1340 u74 74) u92 92),Z2347,Z3525⟩,⟨Z724,(R Z1575 u63 63),Z2651,Z3752⟩,⟨Z943,Z1785,(R u57 Z2923 57),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3937,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,(R u37 Z1876 37),(R u121 Z2978 121)⟩,⟨⟨Z305,Z4047,Z305,Z305⟩,Z1187,(R Z2166 u74 74),Z3390⟩,⟨Z545,(R u21 Z1467 21),(R u112 (R Z2483 u111 111) 112),Z3604⟩,⟨Z788,(R u64 Z1610 64),(R u37 (R u21 Z2716 21) 37),Z3791⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3959 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),(R u37 Z1908 37),(R Z3129 u63 63)⟩,⟨⟨Z405,Z4071,Z405,Z405⟩,(R u120 Z1224 120),(R u112 Z2250 112),Z3449⟩,⟨(R u10 Z567 10),Z1512,(R Z2567 u58 58),Z3656⟩,⟨(R Z824 u78 78),(R u37 (R u1 Z1672 1) 37),(R u120 Z2794 120),Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z3193⟩,⟨⟨(R u10 Z469 10),Z4097,(R u10 Z469 10),(R u10 Z469 10)⟩,(R u121 Z1277 121),(R u37 Z2296 37),Z3505⟩,⟨Z656,Z1539,Z2626,Z3712⟩,⟨Z921,Z1756,(R u120 Z2888 120),Z3881⟩⟩,⟨⟨⟨Z172,Z4023,Z172,Z172⟩,(R u21 Z1141 21),(R u112 Z2046 112),Z3318⟩,⟨⟨Z518,Z4131,Z518,Z518⟩,Z1358,Z2354,Z3553⟩,⟨Z747,Z1582,(R u36 Z2661 36),Z3756⟩,⟨Z954,Z1811,(R u121 Z2931 121),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3943 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1013 u28 28),(R u37 (R Z1888 u5 5) 37),(R u121 Z2982 121)⟩,⟨⟨Z331,Z4052,Z331,Z331⟩,(R Z1205 u56 56),Z2170,Z3415⟩,⟨Z550,(R u85 Z1481 85),(R (R u112 Z2487 112) u128 128),Z3613⟩,⟨(R Z801 u48 48),(R Z1627 u28 28),(R u101 (R u85 Z2742 85) 101),Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3965,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1931,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4076,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,Z1229,(R u112 Z2256 112),Z3467⟩,⟨Z600,Z1517,Z2589,Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),Z2806,Z3862⟩⟩,⟨⟨⟨Z141,Z3995,Z141,Z141⟩,(R u85 Z1106 85),(R u37 Z1971 37),(R Z3207 u128 128)⟩,⟨⟨(R u10 Z473 10),Z4114,(R u10 Z473 10),(R u10 Z473 10)⟩,(R u10 Z1296 10),(R u101 Z2320 101),Z3510⟩,⟨(R (R Z668 u69 69) u78 78),(R Z1550 u78 78),(R Z2641 u123 123),Z3718⟩,⟨Z925,(R Z1761 u100 100),(R u120 Z2895 120),Z3897⟩⟩,⟨⟨⟨Z181,Z4028,Z181,Z181⟩,Z1154,(R u121 Z2093 121),Z3323⟩,⟨⟨Z522,Z4145,Z522,Z522⟩,(R (R Z1366 u28 28) u59 59),(R u112 Z2366 112),Z3564⟩,⟨(R Z772 u111 111),Z1587,(R u120 Z2674 120),Z3769⟩,⟨Z962,(R Z1815 u100 100),(R u121 Z2939 121),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z3947 u78 78),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1031,(R u101 Z1894 101),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨Z344,Z4058,Z344,Z344⟩,Z1216,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3427⟩,⟨Z556,(R u85 Z1493 85),(R u121 Z2516 121),Z3618⟩,⟨(R u112 Z810 112),(R Z1653 u92 92),Z2770,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3970,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u64 Z3160 64)⟩,⟨⟨(R u65 Z449 65),Z4083,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1245 57),Z2265,Z3489⟩,⟨(R (R Z615 u74 74) u92 92),Z1521,Z2593,Z3670⟩,⟨Z897,(R u36 Z1724 36),(R u120 Z2838 120),Z3868⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4006,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1110 85),(R u101 Z1987 101),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨(R u10 Z477 10),Z4119,(R u10 Z477 10),(R u10 Z477 10)⟩,(R Z1336 u92 92),Z2335,Z3517⟩,⟨(R u10 Z678 10),Z1558,(R Z2646 u123 123),Z3724⟩,⟨(R Z930 u81 81),(R u36 Z1771 36),(R u120 Z2908 120),Z3903⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4035,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z3328⟩,⟨⟨Z531,Z4152,Z531,Z531⟩,(R (R Z1390 u92 92) u123 123),(R Z2380 u78 78),Z3574⟩,⟨(R Z776 u111 111),(R u127 Z1592 127),(R u120 Z2680 120),Z3776⟩,⟨Z971,(R (R u36 Z1840 36) u44 44),(R u121 Z2943 121),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3933,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z984 u81 81),(R u37 Z1873 37),(R u121 Z2975 121)⟩,⟨⟨Z289,Z4042,Z289,Z289⟩,(R u85 Z1171 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3375⟩,⟨⟨Z542,Z4165,Z542,Z542⟩,(R u21 Z1452 21),(R u112 Z2474 112),Z3591⟩,⟨Z782,(R u127 Z1599 127),(R u120 Z2691 120),Z3784⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3954 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1040 u92 92),Z1905,(R u57 Z3111 57)⟩,⟨⟨Z402,Z4066,Z402,Z402⟩,(R u120 Z1221 120),(R Z2220 u123 123),Z3437⟩,⟨Z564,Z1507,(R Z2562 u58 58),Z3652⟩,⟨(R u112 Z821 112),(R (R Z1658 u92 92) u128 128),(R u120 Z2791 120),Z3840⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3978,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1080 21),Z1957,(R u64 Z3172 64)⟩,⟨⟨(R u10 Z463 10),Z4090,(R u10 Z463 10),(R u10 Z463 10)⟩,(R u121 Z1268 121),(R u37 Z2284 37),Z3500⟩,⟨Z622,Z1530,(R Z2618 u59 59),Z3696⟩,⟨Z906,Z1732,(R u127 Z2849 127),Z3875⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4019,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1131 21),(R u36 Z2024 36),(R u64 (R (R (R Z3285 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,Z1341,Z2348,Z3543⟩,⟨Z734,(R Z1577 u63 63),(R u36 Z2655 36),Z3753⟩,⟨Z944,Z1808,(R u57 Z2925 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3938,(R u65 Z19 65),(R u65 Z19 65)⟩,Z992,(R u37 Z1878 37),(R u121 Z2979 121)⟩,⟨⟨Z308,Z4048,Z308,Z308⟩,Z1193,(R Z2167 u74 74),Z3399⟩,⟨Z546,Z1470,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3608⟩,⟨Z789,Z1614,(R u37 (R u21 Z2719 21) 37),Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3961,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1048 21),(R u37 Z1910 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,(R u120 Z1226 120),Z2252,Z3458⟩,⟨(R (R Z590 u28 28) u44 44),Z1513,Z2579,Z3658⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R u120 Z2795 120),Z3859⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),(R u37 Z1961 37),Z3204⟩,⟨⟨(R u10 Z470 10),Z4098,(R u10 Z470 10),(R u10 Z470 10)⟩,(R Z1282 u81 81),(R u101 Z2307 101),Z3506⟩,⟨Z660,Z1541,Z2627,Z3713⟩,⟨Z922,Z1757,(R u120 Z2889 120),Z3892⟩⟩,⟨⟨⟨Z175,Z4024,Z175,Z175⟩,(R u21 Z1142 21),(R u120 (R u112 Z2051 112) 120),Z3319⟩,⟨⟨Z519,Z4141,Z519,Z519⟩,(R (R Z1363 u28 28) u59 59),(R u112 Z2356 112),Z3559⟩,⟨Z748,(R u127 Z1583 127),Z2662,Z3757⟩,⟨Z956,(R Z1812 u100 100),(R u121 Z2932 121),(R Z3918 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3944 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1014 u28 28),(R u101 Z1889 101),Z3052⟩,⟨⟨Z334,Z4054,Z334,Z334⟩,(R Z1206 u56 56),Z2188,Z3417⟩,⟨Z551,(R u85 Z1482 85),Z2488,Z3614⟩,⟨(R Z803 u48 48),Z1635,(R u101 (R u85 Z2745 85) 101),Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3966,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),(R u101 Z1932 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u1 Z417 1),Z4077,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,Z2259,Z3470⟩,⟨(R (R Z612 u74 74) u92 92),Z1518,Z2590,Z3665⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),(R (R Z2827 u56 56) u63 63),Z3863⟩⟩,⟨⟨⟨Z147,Z3997,Z147,Z147⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R Z3208 u128 128)⟩,⟨⟨(R u10 Z474 10),Z4116,(R u10 Z474 10),(R u10 Z474 10)⟩,(R u10 Z1305 10),(R u101 Z2322 101),Z3512⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1551 u78 78),(R Z2642 u123 123),Z3719⟩,⟨Z926,(R Z1762 u100 100),(R u120 Z2897 120),Z3898⟩⟩,⟨⟨⟨Z184,Z4031,Z184,Z184⟩,(R u85 Z1156 85),(R u121 Z2096 121),Z3325⟩,⟨⟨Z524,Z4146,Z524,Z524⟩,(R Z1367 u59 59),(R u112 Z2367 112),Z3568⟩,⟨(R Z773 u111 111),(R u127 Z1588 127),Z2675,Z3773⟩,⟨Z967,(R u36 Z1819 36),(R u121 Z2940 121),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3948 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1036 u92 92),(R u101 Z1895 101),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z347 u69 69),Z4059,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u120 Z1217 120),(R (R Z2195 u44 44) u59 59),Z3428⟩,⟨Z557,Z1496,(R Z2537 u81 81),Z3619⟩,⟨Z811,(R (R Z1654 u92 92) u128 128),Z2771,Z3825⟩⟩,⟨⟨⟨Z113,Z3971,Z113,Z113⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1937 101),(R u64 Z3161 64)⟩,⟨⟨(R u65 Z450 65),Z4084,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1248 57),(R u112 Z2268 112),Z3491⟩,⟨(R Z616 u92 92),Z1524,Z2594,Z3672⟩,⟨Z898,(R u36 Z1726 36),(R u120 Z2839 120),Z3871⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4011,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1111 85),(R u101 Z1996 101),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R u10 Z478 10),Z4121,(R u10 Z478 10),(R u10 Z478 10)⟩,(R (R Z1337 u74 74) u92 92),Z2336,Z3521⟩,⟨(R u10 Z684 10),Z1559,Z2647,Z3742⟩,⟨(R Z932 u81 81),(R u36 Z1773 36),(R (R u120 Z2909 120) u128 128),Z3904⟩⟩,⟨⟨⟨Z262,Z4036,Z262,Z262⟩,(R u85 Z1167 85),(R u121 Z2109 121),Z3331⟩,⟨⟨Z532,Z4156,Z532,Z532⟩,(R (R Z1391 u92 92) u123 123),Z2395,Z3577⟩,⟨Z777,(R u127 Z1595 127),Z2682,Z3778⟩,⟨Z972,(R u36 Z1841 36),(R u121 Z2944 121),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3934,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z985 u81 81),(R u37 Z1874 37),(R u121 Z2976 121)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4043,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1180,Z2164,Z3384⟩,⟨Z543,(R u21 Z1456 21),(R u112 Z2476 112),Z3598⟩,⟨Z783,Z1600,(R Z2697 u100 100),Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3955 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1041 u92 92),(R u37 Z1906 37),(R u57 Z3112 57)⟩,⟨⟨Z403,Z4068,Z403,Z403⟩,Z1222,(R (R Z2221 u111 111) u123 123),Z3439⟩,⟨Z565,Z1510,(R Z2563 u58 58),Z3653⟩,⟨(R u112 Z822 112),Z1659,(R u120 Z2792 120),Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3979,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),Z1958,Z3178⟩,⟨⟨(R u10 Z465 10),Z4092,(R u10 Z465 10),(R u10 Z465 10)⟩,(R u121 Z1271 121),(R u37 Z2285 37),Z3501⟩,⟨(R Z640 u5 5),Z1533,(R Z2619 u59 59),Z3707⟩,⟨Z908,Z1737,(R u127 Z2850 127),Z3876⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4020,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1133 21),(R (R Z2035 u48 48) u56 56),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z515,Z4128,Z515,Z515⟩,Z1353,Z2349,Z3545⟩,⟨Z736,(R Z1579 u63 63),Z2656,Z3754⟩,⟨Z945,Z1809,(R u57 Z2927 57),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3940 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,(R u37 Z1879 37),(R u121 Z2980 121)⟩,⟨⟨(R Z323 u5 5),Z4050,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1194,(R Z2168 u74 74),Z3412⟩,⟨Z547,(R u85 Z1475 85),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3609⟩,⟨Z791,(R u64 Z1621 64),(R u37 (R u21 Z2720 21) 37),Z3810⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3963,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1050 21),(R u37 Z1911 37),(R u121 Z3137 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4073,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u120 Z1227 120),Z2253,Z3463⟩,⟨Z596,Z1514,Z2583,Z3660⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2797,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),(R u37 Z1969 37),(R Z3205 u128 128)⟩,⟨⟨(R u10 Z471 10),Z4099,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1288,(R u101 Z2310 101),Z3508⟩,⟨(R (R Z665 u69 69) u78 78),Z1544,Z2630,Z3715⟩,⟨Z923,Z1758,(R u120 Z2891 120),Z3895⟩⟩,⟨⟨⟨Z178,Z4026,Z178,Z178⟩,(R u21 Z1143 21),(R u112 Z2052 112),Z3321⟩,⟨⟨Z520,Z4142,Z520,Z520⟩,(R (R Z1364 u28 28) u59 59),(R u112 Z2358 112),Z3560⟩,⟨Z749,Z1584,(R u36 Z2663 36),Z3763⟩,⟨Z957,(R Z1813 u100 100),(R u121 Z2933 121),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3945 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1015 u28 28),(R u101 Z1890 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z335,Z4055,Z335,Z335⟩,Z1213,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3418⟩,⟨Z554,(R u85 Z1487 85),(R u57 Z2490 57),Z3615⟩,⟨Z808,Z1640,(R u101 (R u85 Z2746 85) 101),Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3967,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R u101 Z1933 101),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z443 65),Z4081,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1239 57),(R u112 Z2261 112),Z3475⟩,⟨(R Z613 u74 74),Z1519,Z2591,Z3666⟩,⟨Z894,Z1712,(R (R Z2830 u56 56) u63 63),Z3864⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4001,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1108 85),(R u37 Z1973 37),(R Z3210 u128 128)⟩,⟨⟨(R u10 Z475 10),Z4117,(R u10 Z475 10),(R u10 Z475 10)⟩,(R (R Z1310 u28 28) u58 58),(R Z2325 u111 111),Z3514⟩,⟨(R Z670 u69 69),Z1553,(R Z2644 u123 123),Z3721⟩,⟨Z927,Z1765,(R (R u120 Z2906 120) u128 128),Z3900⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4032,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1157 85),(R u121 Z2100 121),Z3326⟩,⟨⟨Z528,Z4148,Z528,Z528⟩,Z1384,(R u112 Z2369 112),Z3570⟩,⟨(R Z774 u111 111),(R u127 Z1589 127),Z2677,Z3774⟩,⟨Z969,(R u36 Z1822 36),(R u121 Z2941 121),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3950 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1037 u92 92),(R u101 Z1896 101),(R (R Z3102 u92 92) u123 123)⟩,⟨⟨(R Z349 u69 69),Z4062,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1218 120),Z2205,Z3432⟩,⟨Z558,Z1500,Z2541,Z3620⟩,⟨(R u112 Z812 112),(R (R Z1655 u92 92) u128 128),(R Z2776 u56 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3973,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R u101 Z1939 101),(R u64 Z3162 64)⟩,⟨⟨(R Z455 u74 74),Z4087,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u57 Z1251 57),(R Z2273 u100 100),Z3493⟩,⟨(R (R Z617 u74 74) u92 92),Z1525,Z2610,Z3689⟩,⟨Z899,(R u36 Z1727 36),(R u127 (R u120 Z2840 120) 127),Z3872⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4013,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1112 85),(R u101 Z1997 101),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R u10 Z479 10),Z4122,(R u10 Z479 10),(R u10 Z479 10)⟩,(R (R Z1338 u74 74) u92 92),Z2339,Z3522⟩,⟨(R u10 Z690 10),Z1565,Z2649,Z3746⟩,⟨Z936,(R u36 Z1774 36),(R (R u120 Z2910 120) u128 128),Z3905⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4037,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1168 85),Z2112,Z3339⟩,⟨⟨Z533,Z4157,Z533,Z533⟩,(R (R Z1392 u92 92) u123 123),Z2400,Z3578⟩,⟨Z778,Z1596,(R u120 Z2684 120),Z3780⟩,⟨Z980,(R (R u36 Z1842 36) u44 44),(R (R u121 Z2945 121) u123 123),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3935,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z988 u81 81),(R u37 Z1875 37),(R u121 Z2977 121)⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,Z1182,(R Z2165 u74 74),Z3385⟩,⟨Z544,(R u21 Z1462 21),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3601⟩,⟨Z785,Z1606,(R u37 (R u21 Z2710 21) 37),Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3958 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u37 Z1907 37),(R u57 Z3124 57)⟩,⟨⟨Z404,Z4069,Z404,Z404⟩,(R u120 Z1223 120),(R (R Z2222 u111 111) u123 123),Z3445⟩,⟨(R u10 Z566 10),Z1511,(R Z2565 u58 58),Z3654⟩,⟨(R u112 Z823 112),(R u37 (R u1 Z1666 1) 37),(R u120 Z2793 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3981,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1082 21),(R u37 Z1959 37),(R Z3183 u58 58)⟩,⟨⟨(R u10 Z466 10),Z4093,(R u10 Z466 10),(R u10 Z466 10)⟩,(R u121 Z1274 121),(R u37 Z2290 37),Z3503⟩,⟨(R Z644 u5 5),Z1537,(R Z2620 u59 59),Z3708⟩,⟨Z920,Z1755,(R u120 Z2886 120),Z3878⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4021,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1140 21),(R u120 (R u112 Z2045 112) 120),Z3317⟩,⟨⟨Z516,Z4130,Z516,Z516⟩,Z1355,(R Z2353 u48 48),Z3550⟩,⟨Z745,Z1580,(R u36 Z2657 36),Z3755⟩,⟨Z946,Z1810,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3941 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1011 u28 28),(R u37 Z1885 37),(R u121 Z2981 121)⟩,⟨⟨(R Z326 u5 5),Z4051,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1199,(R Z2169 u74 74),Z3413⟩,⟨Z548,(R u85 Z1478 85),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3612⟩,⟨Z794,(R u64 Z1626 64),(R u101 (R u85 Z2736 85) 101),Z3813⟩⟩,⟨⟨⟨Z88,Z3964,Z88,Z88⟩,(R u21 Z1057 21),(R u37 Z1913 37),(R u121 Z3138 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4074,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u120 Z1228 120),(R u112 Z2255 112),Z3465⟩,⟨Z598,Z1516,Z2588,Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),Z2804,Z3861⟩⟩,⟨⟨⟨Z139,Z3990,Z139,Z139⟩,(R u85 Z1104 85),(R u37 Z1970 37),(R Z3206 u128 128)⟩,⟨⟨(R u10 Z472 10),Z4100,(R u10 Z472 10),(R u10 Z472 10)⟩,(R u10 Z1294 10),(R u101 Z2311 101),Z3509⟩,⟨(R (R Z666 u69 69) u78 78),(R Z1547 u78 78),Z2639,Z3716⟩,⟨Z924,(R Z1760 u100 100),(R u120 Z2892 120),(R Z3896 u78 78)⟩⟩,⟨⟨⟨Z179,Z4027,Z179,Z179⟩,(R u21 Z1144 21),(R u120 (R u112 Z2057 112) 120),Z3322⟩,⟨⟨Z521,Z4143,Z521,Z521⟩,(R (R Z1365 u28 28) u59 59),Z2361,Z3563⟩,⟨Z756,(R u127 Z1586 127),(R u36 Z2667 36),Z3765⟩,⟨Z959,(R Z1814 u100 100),(R u121 Z2934 121),Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z3946 u78 78),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1016,(R u101 Z1891 101),(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z343,Z4057,Z343,Z343⟩,(R u120 Z1215 120),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3424⟩,⟨Z555,(R u85 Z1490 85),Z2511,Z3616⟩,⟨Z809,Z1646,Z2753,Z3822⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3968,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1064 85),(R u101 Z1934 101),Z3158⟩,⟨⟨(R u65 Z447 65),Z4082,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1242 57),(R u112 Z2262 112),Z3488⟩,⟨(R (R Z614 u74 74) u92 92),Z1520,Z2592,Z3668⟩,⟨Z896,(R u36 Z1723 36),(R u127 (R u120 Z2837 120) 127),Z3866⟩⟩,⟨⟨⟨Z149,Z4003,Z149,Z149⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R u10 Z476 10),Z4118,(R u10 Z476 10),(R u10 Z476 10)⟩,(R (R Z1335 u74 74) u92 92),Z2329,Z3515⟩,⟨(R u10 Z677 10),Z1554,(R Z2645 u123 123),Z3722⟩,⟨Z929,(R u36 Z1770 36),(R (R u120 Z2907 120) u128 128),Z3901⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4034,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1159 85),(R u121 Z2102 121),Z3327⟩,⟨⟨Z530,Z4151,Z530,Z530⟩,(R (R Z1389 u92 92) u123 123),Z2372,Z3572⟩,⟨(R Z775 u111 111),Z1591,(R u120 Z2678 120),Z3775⟩,⟨Z970,(R (R u36 Z1839 36) u44 44),(R u121 Z2942 121),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z3951 u78 78),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1038,(R u101 Z1898 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z352 u69 69),Z4063,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1219,(R (R Z2217 u111 111) u123 123),Z3433⟩,⟨Z559,Z1501,Z2551,Z3635⟩,⟨(R u112 Z813 112),(R Z1656 u128 128),(R Z2777 u56 56),Z3833⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3974,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1077 21),(R u101 Z1940 101),Z3166⟩,⟨⟨(R u10 Z460 10),Z4088,(R u10 Z460 10),(R u10 Z460 10)⟩,Z1256,Z2276,Z3495⟩,⟨Z619,Z1526,(R Z2615 u59 59),Z3690⟩,⟨Z901,(R u36 Z1728 36),(R u127 (R u120 Z2841 120) 127),Z3873⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4017,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1129,(R Z2009 u111 111),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨(R u10 Z480 10),Z4125,(R u10 Z480 10),(R u10 Z480 10)⟩,(R Z1339 u74 74),Z2346,Z3524⟩,⟨Z695,Z1570,(R u36 Z2650 36),Z3749⟩,⟨Z941,Z1782,(R (R u120 Z2911 120) u128 128),Z3907⟩⟩,⟨⟨⟨Z285,Z4039,Z285,Z285⟩,(R u85 Z1169 85),Z2117,Z3341⟩,⟨⟨Z539,Z4158,Z539,Z539⟩,(R Z1393 u123 123),(R (R Z2406 u48 48) u63 63),Z3579⟩,⟨Z779,(R u127 Z1597 127),(R u120 Z2686 120),Z3782⟩,⟨Z982,(R (R u36 Z1843 36) u44 44),(R u121 Z2973 121),Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
