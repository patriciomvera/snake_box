import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2639791 : Store4 := (node (node (node (node (node (lf 57349) (lf 91882494649641645491191824) (lf 59380406698052) (lf 3187075)) (node (lf 1207006484530044932) (lf 35738221977645) (lf 139104127590605) (lf 1207006484530044932)) (node (lf 12550627475) (lf 125907840311429) (lf 1024123) (lf 12550627475)) (node (lf 26391030841380) (lf 5436416017) (lf 3227941) (lf 26391030841380))) (node (node (lf 11074183301) (lf 3557187603) (lf 56631426072614) (lf 131951596797976)) (node (lf 3422740499) (lf 1564735) (lf 131407076245678) (lf 3422740499)) (node (lf 106113677861009) (lf 13893165191) (lf 139105067180253) (lf 106113677861009)) (node (lf 1532077) (lf 1794259) (lf 3244337) (lf 1532077))) (node (node (lf 13356032135) (lf 103366241173652) (lf 136904835915945) (lf 116560447045686)) (node (lf 1237015) (lf 1581121) (lf 9445818463007429755056) (lf 1237015)) (node (lf 125906229502117) (lf 1044949476249731208) (lf 141303956250817) (lf 125906229502117)) (node (lf 15906349229) (lf 16510501014) (lf 3162439) (lf 15906349229))) (node (node (lf 79791760605864921497911300) (lf 9076653868811560468630) (lf 1941613) (lf 125358553464916)) (node (lf 1237127) (lf 46734412161093) (lf 1859763) (lf 1237127)) (node (lf 100617059377319) (lf 15906513101) (lf 3227913) (lf 100617059377319)) (node (lf 8781505959783715618958) (lf 138553297895628) (lf 3178845) (lf 8781505959783715618958)))) (node (node (node (lf 1106053) (lf 132504104607919) (lf 128108474179749) (lf 105562780467216)) (node (lf 11745239183) (lf 11658630518499585720364) (lf 1957999) (lf 11745239183)) (node (lf 10805797015) (lf 1026937276964839556) (lf 16980598971) (lf 10805797015)) (node (lf 128104447385737) (lf 132505178595529) (lf 3211559) (lf 128104447385737))) (node (node (lf 2617319431) (lf 12550840499) (lf 9076870068535266394278) (lf 1474612)) (node (lf 14161191059) (lf 4362592311) (lf 62129789829200) (lf 14161191059)) (node (lf 29139809902597) (lf 1646665) (lf 1153060609606910140) (lf 29139809902597)) (node (lf 4094042157) (lf 50583239802948) (lf 3178813) (lf 4094042157))) (node (node (lf 40133852209159) (lf 1499191) (lf 132506789388457) (lf 138550679928886)) (node (lf 1252030384766599174) (lf 35738289143840) (lf 811091) (lf 1252030384766599174)) (node (lf 1368103) (lf 1794255) (lf 141303889133760) (lf 1368103)) (node (lf 7449485359) (lf 16846119067) (lf 3342663) (lf 7449485359))) (node (node (lf 92919001325703) (lf 8254890043) (lf 68727060930637) (lf 126459138850916)) (node (lf 18143619768329) (lf 55530236715013) (lf 2040055) (lf 18143619768329)) (node (lf 127005875314855) (lf 15906611405) (lf 3195149) (lf 127005875314855)) (node (lf 35737416622097) (lf 6241787937) (lf 3228003) (lf 35737416622097)))) (node (node (node (lf 2483101701) (lf 106114751766673) (lf 1062975421309026468) (lf 131951059927056)) (node (lf 44533509529617) (lf 106115557187765) (lf 7449927727) (lf 44533509529617)) (node (lf 35736342700049) (lf 179227241013254) (lf 68727732019293) (lf 35736342700049)) (node (lf 1044928033423917192) (lf 132505178546321) (lf 3162411) (lf 1044928033423917192))) (node (node (lf 4765048839) (lf 12550824083) (lf 132506789404901) (lf 1736788)) (node (lf 117108257235091) (lf 11732417495893935570990) (lf 141303419363565) (lf 117108257235091)) (node (lf 55528894275589) (lf 43985364615176) (lf 1007727) (lf 55528894275589)) (node (lf 7315365933) (lf 121510330671253) (lf 3211583) (lf 7315365933))) (node (node (lf 22541666164741) (lf 34088551858198) (lf 136905372803273) (lf 126456722931776)) (node (lf 10268893319) (lf 141300197728433) (lf 2056439) (lf 10268893319)) (node (lf 56628540153895) (lf 6241787981) (lf 3227907) (lf 56628540153895)) (node (lf 4228243471) (lf 8389369941) (lf 3260747) (lf 4228243471))) (node (node (lf 110510650499205) (lf 16845889723) (lf 13429734148748914294828) (lf 138553901154406)) (node (lf 2147688456) (lf 11953940561512800755716) (lf 2023607) (lf 2147688456)) (node (lf 819750800968704134) (lf 13893165199) (lf 3277079) (lf 819750800968704134)) (node (lf 62125695672361) (lf 194620404039779) (lf 3195245) (lf 62125695672361)))) (node (node (node (lf 11074084997) (lf 132504104607889) (lf 61029808365607) (lf 109961363914776)) (node (lf 7674638256168252850312) (lf 139101174472885) (lf 132507191861423) (lf 7674638256168252850312)) (node (lf 1297071879269580816) (lf 15503794375) (lf 68727664771132) (lf 1297071879269580816)) (node (lf 483373) (lf 185823102918674) (lf 3309867) (lf 483373))) (node (node (lf 11208351879) (lf 3557179428) (lf 136905372803303) (lf 2031736)) (node (lf 117110136316053) (lf 12953575607) (lf 9445818464107210014928) (lf 117110136316053)) (node (lf 125905692598437) (lf 1044949476249747652) (lf 8188182590) (lf 125905692598437)) (node (lf 15906250925) (lf 990909030104334484) (lf 3195205) (lf 15906250925))) (node (node (lf 40133852274697) (lf 1107989974220161190) (lf 9150666052579048063176) (lf 125357748158536)) (node (lf 10268893319) (lf 9445602264933595480224) (lf 2056419) (lf 10268893319)) (node (lf 56628540137479) (lf 7315628109) (lf 3318163) (lf 56628540137479)) (node (lf 12819226791) (lf 139103053766869) (lf 3162451) (lf 12819226791))) (node (node (lf 110511187435657) (lf 1548349) (lf 132507057823949) (lf 110511187435657)) (node (lf 84122707067016) (lf 125908377215173) (lf 17181909238) (lf 84122707067016)) (node (lf 26940786663461) (lf 62127843418185) (lf 3277083) (lf 26940786663461)) (node (lf 62125695639569) (lf 59930162520133) (lf 3285391) (lf 62125695639569))))) (node (node (node (node (lf 155653) (lf 106114751783081) (lf 59380406698020) (lf 3219847)) (node (lf 112161729912964) (lf 68723839311925) (lf 139104127590573) (lf 112161729912964)) (node (lf 14698111123) (lf 125908377182341) (lf 8389615675) (lf 14698111123)) (node (lf 22542538801160) (lf 62127843385361) (lf 3309861) (lf 22542538801160))) (node (node (lf 13221666949) (lf 3959873587) (lf 60480052314150) (lf 136349643374616)) (node (lf 5570224147) (lf 35738356244535) (lf 1974385) (lf 5570224147)) (node (lf 1351717) (lf 127007486173319) (lf 139105067180221) (lf 1351717)) (node (lf 12483674284) (lf 1728659) (lf 3260721) (lf 12483674284))) (node (node (lf 7305658333200028598407) (lf 99517749035156) (lf 128108608430249) (lf 125356540198966)) (node (lf 30238247673875) (lf 35738356162593) (lf 1007715) (lf 30238247673875)) (node (lf 125906229436549) (lf 2703436) (lf 141304157634800) (lf 125906229436549)) (node (lf 1433647) (lf 135254024700054) (lf 3211591) (lf 1433647))) (node (node (lf 84122371432583) (lf 4228358203) (lf 68727060930661) (lf 126458065109076)) (node (lf 1499287) (lf 55530505183301) (lf 1728691) (lf 1499287)) (node (lf 96218610196615) (lf 14027432077) (lf 3293449) (lf 96218610196615)) (node (lf 1450033) (lf 761937) (lf 3318163) (lf 1450033)))) (node (node (node (lf 1204357) (lf 132503030849681) (lf 1062977070778040516) (lf 109960827043856)) (node (lf 13892722831) (lf 11658900736126696767532) (lf 7584211047) (lf 13892722831)) (node (lf 104464343318670) (lf 1630279) (lf 16846119099) (lf 104464343318670)) (node (lf 792726454291169416) (lf 132505178595473) (lf 3227943) (lf 792726454291169416))) (node (node (lf 4764803079) (lf 12148170899) (lf 9076843046387410583718) (lf 1490998)) (node (lf 14161207443) (lf 4362592303) (lf 62129789829168) (lf 14161207443)) (node (lf 55528894308389) (lf 43985364631620) (lf 1153060609606779068) (lf 55528894308389)) (node (lf 7315267629) (lf 6174711890) (lf 3277117) (lf 7315267629))) (node (node (lf 40134925950983) (lf 30239992635415) (lf 136904835899593) (lf 109964048269376)) (node (lf 10268893331) (lf 35738289045536) (lf 811059) (lf 10268893331)) (node (lf 30239724216359) (lf 14631420108) (lf 3162371) (lf 30239724216359)) (node (lf 4228243495) (lf 1126020867820241050) (lf 3162443) (lf 4228243495))) (node (node (lf 110511187370119) (lf 4501284810151336230938) (lf 68727060930605) (lf 131956697071716)) (node (lf 2147688470) (lf 55531042086981) (lf 16712130743) (lf 2147688470)) (node (lf 127004935774343) (lf 14027448519) (lf 3211535) (lf 127004935774343)) (node (lf 62126769446959) (lf 6174670880) (lf 3309923) (lf 62126769446959)))) (node (node (node (lf 4630585349) (lf 132504104607917) (lf 1062977070777794724) (lf 138548129792016)) (node (lf 2951623176328392572936) (lf 139101174472891) (lf 1648379043718676526) (lf 2951623176328392572936)) (node (lf 2214797329) (lf 13893181639) (lf 68726792364093) (lf 2214797329)) (node (lf 1044931881915957384) (lf 1080978823360118984) (lf 3195179) (lf 1044931881915957384))) (node (node (lf 10134560903) (lf 1482805) (lf 136904835916005) (lf 1867876)) (node (lf 117110136283283) (lf 106115691405495) (lf 141303419347153) (lf 117110136283283)) (node (lf 10773348923201055662084) (lf 114912455614661) (lf 8255299647) (lf 10773348923201055662084)) (node (lf 11879686309) (lf 120960574963908) (lf 3277119) (lf 11879686309))) (node (node (lf 40133852209157) (lf 30239925518358) (lf 136905372803241) (lf 131954281152576)) (node (lf 12282175639) (lf 869299194305052832) (lf 2023651) (lf 12282175639)) (node (lf 56627600613383) (lf 7315529805) (lf 3252619) (lf 56627600613383)) (node (lf 7449600047) (lf 8389369933) (lf 3293515) (lf 7449600047))) (node (node (lf 92919001325701) (lf 12550824091) (lf 13429788193594314162220) (lf 138554572243056)) (node (lf 720660063086346376) (lf 11953940565911115702276) (lf 2039929) (lf 720660063086346376)) (node (lf 1035923583082487942) (lf 16040714383) (lf 3293463) (lf 1035923583082487942)) (node (lf 62126769446957) (lf 15504023779) (lf 3309933) (lf 62126769446957)))) (node (node (node (lf 13221568645) (lf 1466419) (lf 61029808136231) (lf 116558433779736)) (node (lf 7674638256168252833928) (lf 139101174472877) (lf 131407143362735) (lf 7674638256168252833928)) (node (lf 10805780625) (lf 13490512007) (lf 563017030879117372) (lf 10805780625)) (node (lf 483375) (lf 1745107) (lf 3326251) (lf 483375))) (node (node (lf 13355835527) (lf 4026966052) (lf 132506789404873) (lf 2064508)) (node (lf 117110136283269) (lf 12953575599) (lf 9445818464107210014896) (lf 117110136283269)) (node (lf 99517145063557) (lf 936859236700815496) (lf 141304224751857) (lf 99517145063557)) (node (lf 12684992677) (lf 120960574849172) (lf 3227973) (lf 12684992677))) (node (node (lf 40134926016521) (lf 1107989974220161174) (lf 8855486620552901755048) (lf 126457259802696)) (node (lf 12282175639) (lf 1153027620231053472) (lf 2056403) (lf 12282175639)) (node (lf 10846928735012546469894) (lf 6241755149) (lf 3326211) (lf 10846928735012546469894)) (node (lf 11745419407) (lf 139103053717709) (lf 3277139) (lf 11745419407))) (node (node (lf 110512261177481) (lf 35738222026805) (lf 132507057823917) (lf 110512261177481)) (node (lf 87971199107208) (lf 117111478853765) (lf 16712122600) (lf 87971199107208)) (node (lf 22542605918217) (lf 7583965261) (lf 3326235) (lf 22542605918217)) (node (lf 62126769446929) (lf 59930162520101) (lf 3309935) (lf 62126769446929))))) (node (node (node (node (lf 155655) (lf 132503030849705) (lf 55531914428452) (lf 1179664)) (node (lf 148437156880390) (lf 68723839311917) (lf 130307497500845) (lf 148437156880390)) (node (lf 14698373275) (lf 954875284611965060) (lf 1007675) (lf 14698373275)) (node (lf 26391030841352) (lf 7583965201) (lf 3326245) (lf 26391030841352))) (node (node (lf 13221798021) (lf 3691405331) (lf 128108608413863) (lf 138548666662936)) (node (lf 369322658980085779) (lf 4362592315) (lf 62129856946225) (lf 369322658980085779)) (node (lf 29140078370853) (lf 15503777927) (lf 141304224522429) (lf 29140078370853)) (node (lf 1417261) (lf 1744981) (lf 3309873) (lf 1417261))) (node (node (lf 1122313) (lf 846776247694688404) (lf 136905372803301) (lf 126456051843126)) (node (lf 30238247673863) (lf 35738221944865) (lf 1007699) (lf 30238247673863)) (node (lf 810742502202318980) (lf 1695949) (lf 141304157634752) (lf 810742502202318980)) (node (lf 3288719399) (lf 16510402710) (lf 3227975) (lf 3288719399))) (node (node (lf 92918464454791) (lf 4094124083) (lf 62129722662989) (lf 131955623329876)) (node (lf 12282159239) (lf 55531042054213) (lf 1126035161941164210) (lf 12282159239)) (node (lf 127005338443943) (lf 14832738501) (lf 3326217) (lf 127005338443943)) (node (lf 35737416622121) (lf 761889) (lf 3162467) (lf 35737416622121)))) (node (node (node (lf 1204359) (lf 106114751766697) (lf 1062977070778040484) (lf 116557896908816)) (node (lf 927837190414786694) (lf 11658900734477227950124) (lf 62129856897071) (lf 927837190414786694)) (node (lf 104464343285902) (lf 56629748359175) (lf 138555311210682) (lf 104464343285902)) (node (lf 1044931881915957412) (lf 132505178579145) (lf 3309863) (lf 1044931881915957412))) (node (node (lf 2617434119) (lf 12550856883) (lf 9076870068535266164902) (lf 1572928)) (node (lf 7748434236364146507923) (lf 4228341815) (lf 62129789599792) (lf 7748434236364146507923)) (node (lf 55528088969221) (lf 40136872591368) (lf 1139548160517701820) (lf 55528088969221)) (node (lf 4094009381) (lf 5704925252) (lf 3309885) (lf 4094009381))) (node (node (lf 13745036271621) (lf 34638307581975) (lf 136904835899561) (lf 116561118134336)) (node (lf 100615582834835) (lf 35738154827808) (lf 679987) (lf 100615582834835)) (node (lf 56628003282983) (lf 1679437) (lf 3187075) (lf 56628003282983)) (node (lf 3154436111) (lf 1810525) (lf 3195211) (lf 3154436111))) (node (node (lf 110512261111943) (lf 12819341499) (lf 68726792429645) (lf 138553766936676)) (node (lf 1677901832) (lf 55531042021381) (lf 2023655) (lf 1677901832)) (node (lf 127005875364007) (lf 16040730831) (lf 3211543) (lf 127005875364007)) (node (lf 62125695688721) (lf 1859683) (lf 3342691) (lf 62125695688721)))) (node (node (node (lf 4630814725) (lf 106114751733905) (lf 1892455) (lf 1245208)) (node (lf 6493974569610265067656) (lf 139100906021045) (lf 132507192058063) (lf 6493974569610265067656)) (node (lf 4362346521) (lf 127007486189767) (lf 68727664902236) (lf 4362346521)) (node (lf 1044931881915941000) (lf 1728595) (lf 3244331) (lf 1044931881915941000))) (node (node (lf 11208302727) (lf 32988906012708) (lf 128108608659657) (lf 1884262)) (node (lf 99516071190661) (lf 12953575611) (lf 132507057660081) (lf 99516071190661)) (node (lf 10773348927599370608644) (lf 110514274869385) (lf 1007679) (lf 10773348927599370608644)) (node (lf 12685025453) (lf 120960574963860) (lf 3350935) (lf 12685025453))) (node (node (lf 40134925950981) (lf 34088551759894) (lf 132506789159081) (lf 138551351017536)) (node (lf 1253527) (lf 1153027620231151792) (lf 2023635) (lf 1253527)) (node (lf 30239724199943) (lf 6241755205) (lf 3260675) (lf 30239724199943)) (node (lf 4058562945784431820814) (lf 68725718556749) (lf 3342667) (lf 4058562945784431820814))) (node (node (lf 110511187370117) (lf 16845856923) (lf 13429788191944442740780) (lf 110511187370117)) (node (lf 720660063086346376) (lf 117111747322053) (lf 140754200477928) (lf 720660063086346376)) (node (lf 1035927981531652230) (lf 1712209) (lf 3326231) (lf 1035927981531652230)) (node (lf 35737416572945) (lf 15436906723) (lf 3342701) (lf 35737416572945)))) (node (node (node (lf 11074117765) (lf 3691421747) (lf 60480052543558) (lf 125354526933016)) (node (lf 1204243) (lf 139100905971885) (lf 131957436235982) (lf 1204243)) (node (lf 12953329817) (lf 127007083520135) (lf 68726725247036) (lf 12953329817)) (node (lf 163831125229612) (lf 14698586323) (lf 3178801) (lf 163831125229612))) (node (node (lf 11208417415) (lf 103915996881045) (lf 132506789404841) (lf 105565330604086)) (node (lf 810731505810817156) (lf 12819325111) (lf 8892402629997261095088) (lf 810731505810817156)) (node (lf 125906229469349) (lf 1044945627757707400) (lf 141304224751809) (lf 125906229469349)) (node (lf 11611185293) (lf 16510501062) (lf 3293509) (lf 11611185293))) (node (node (lf 40134926082057) (lf 1107986125593821334) (lf 9150666052579047833768) (lf 131954818023496)) (node (lf 1237139) (lf 1153027620096835744) (lf 2056371) (lf 1237139)) (node (lf 10847144907794660253702) (lf 3984911095072614285324) (lf 3350935) (lf 10847144907794660253702)) (node (lf 16040452263) (lf 138553297944788) (lf 3293523) (lf 16040452263))) (node (node (lf 110512261243017) (lf 68723839311931) (lf 139104396091565) (lf 110512261243017)) (node (lf 87971199090824) (lf 125907571875973) (lf 17181909224) (lf 87971199090824)) (node (lf 26940786663433) (lf 5436448785) (lf 3178785) (lf 26940786663433)) (node (lf 91880723694654925561987088) (lf 55531981545509) (lf 3342703) (lf 91880723694654925561987088))))) (node (node (node (node (lf 141838207991812) (lf 106114751783057) (lf 59380406452260) (lf 100065222246416)) (node (lf 9731956871) (lf 68723570810925) (lf 1135039063399170220) (lf 9731956871)) (node (lf 119859250946194) (lf 1026932878649892996) (lf 16980599003) (lf 119859250946194)) (node (lf 26391030824968) (lf 12396716465226405969936) (lf 3162407) (lf 26391030824968))) (node (node (lf 1543577607) (lf 12282405043) (lf 9076870068535266394310) (lf 1376296)) (node (lf 10134659219) (lf 35738356211759) (lf 62129856716849) (lf 10134659219)) (node (lf 55528357437477) (lf 1035941177416278150) (lf 1153060609606910172) (lf 55528357437477)) (node (lf 3288703013) (lf 51132995625029) (lf 3326257) (lf 3288703013))) (node (node (lf 22541666164743) (lf 103366241058964) (lf 132506789388489) (lf 131953610063926)) (node (lf 1252013892092182534) (lf 35738289143856) (lf 1007667) (lf 1252013892092182534)) (node (lf 1026915284316102788) (lf 1794253) (lf 141304157569216) (lf 1026915284316102788)) (node (lf 4228259887) (lf 135254024700054) (lf 3293511) (lf 4228259887))) (node (node (lf 110510650499207) (lf 4094124059) (lf 62129722662957) (lf 138552693194836)) (node (lf 1253401) (lf 46734143692805) (lf 16712130791) (lf 1253401)) (node (lf 100616656707719) (lf 15906480325) (lf 3178765) (lf 100616656707719)) (node (lf 62125695688745) (lf 663585) (lf 3195235) (lf 62125695688745)))) (node (node (node (lf 9798992004) (lf 132503030833321) (lf 1044961022799544484) (lf 126453501706256)) (node (lf 26940249612297) (lf 11658900736126696718380) (lf 7584210991) (lf 26940249612297)) (node (lf 1318945) (lf 179225227747334) (lf 2072701) (lf 1318945)) (node (lf 8560081976655523119240) (lf 132505178579089) (lf 3326247) (lf 8560081976655523119240))) (node (node (lf 4764917767) (lf 12282388627) (lf 9076870067985174806694) (lf 1638472)) (node (lf 99516071190675) (lf 4228309039) (lf 62129655382064) (lf 99516071190675)) (node (lf 55528894341157) (lf 43985364631560) (lf 1153060608667254972) (lf 55528894341157)) (node (lf 7315234853) (lf 6174711876) (lf 3326269) (lf 7315234853))) (node (node (lf 40133315338245) (lf 34088551858214) (lf 128108474212521) (lf 125357211287616)) (node (lf 10268893331) (lf 106115691421857) (lf 67076786634802) (lf 10268893331)) (node (lf 30239321546759) (lf 5436448837) (lf 3195139) (lf 30239321546759)) (node (lf 7449468967) (lf 6241820749) (lf 3244363) (lf 7449468967))) (node (node (lf 84122371432581) (lf 16845873339) (lf 68726792429613) (lf 131956831289446)) (node (lf 17593863946248) (lf 11953868503918762827780) (lf 16577781943) (lf 17593863946248)) (node (lf 127005875298439) (lf 16040714439) (lf 3227927) (lf 127005875298439)) (node (lf 35737416605737) (lf 6913040483) (lf 3178861) (lf 35737416605737)))) (node (node (node (lf 10000343173) (lf 132504104607913) (lf 61029808365639) (lf 105563317338136)) (node (lf 7674566190327676371080) (lf 106115557138605) (lf 132507192058031) (lf 7674566190327676371080)) (node (lf 4362346513) (lf 113812943986823) (lf 68727664902204) (lf 4362346513)) (node (lf 385069) (lf 5704933395) (lf 3260715) (lf 385069))) (node (node (lf 13355786375) (lf 4026966066) (lf 128108608659625) (lf 1966192)) (node (lf 117108257235077) (lf 106115691372719) (lf 141303419314385) (lf 117108257235077)) (node (lf 99517413531813) (lf 128107132035271) (lf 909375) (lf 99517413531813)) (node (lf 11879686285) (lf 117112082825364) (lf 3178821) (lf 11879686285))) (node (node (lf 22541666230281) (lf 855784546461073558) (lf 136904835670185) (lf 116561655005256)) (node (lf 100615582834823) (lf 1153027620231151776) (lf 2023603) (lf 100615582834823)) (node (lf 56628540203047) (lf 7315497029) (lf 3293443) (lf 56628540203047)) (node (lf 11879702695) (lf 1567320846287667276) (lf 3211601) (lf 11879702695))) (node (node (lf 110512261111941) (lf 9224227824150620029082) (lf 139104396091621) (lf 110512261111941)) (node (lf 87971199107220) (lf 125907840344261) (lf 140754200477928) (lf 87971199107220)) (node (lf 1384489) (lf 5436448841) (lf 3244315) (lf 1384489)) (node (lf 62126769446953) (lf 1876069) (lf 3211631) (lf 62126769446953)))) (node (node (node (lf 13221601413) (lf 3959857203) (lf 60480052543526) (lf 126454038577176)) (node (lf 1812127763) (lf 1135012671898730668) (lf 131957436039342) (lf 1812127763)) (node (lf 12953329809) (lf 15503843527) (lf 141304224768221) (lf 12953329809)) (node (lf 1433773) (lf 14295916691) (lf 3211569) (lf 1433773))) (node (node (lf 13355901063) (lf 103366241173668) (lf 136904835915977) (lf 109963377180726)) (node (lf 954846693886673028) (lf 12819292335) (lf 9445818464107209818288) (lf 954846693886673028)) (node (lf 125905424130181) (lf 1044949476249747592) (lf 141304224686273) (lf 125905424130181)) (node (lf 15906218149) (lf 14094483606) (lf 3342661) (lf 15906218149))) (node (node (lf 79790579942186610048679940) (lf 1107989974220062870) (lf 9150666052578913616040) (lf 138551887888456)) (node (lf 12282159251) (lf 1613893) (lf 1859795) (lf 12282159251)) (node (lf 10847144912193109417990) (lf 14027432133) (lf 3178761) (lf 10847144912193109417990)) (node (lf 16040583343) (lf 138553297944780) (lf 3342675) (lf 16040583343))) (node (node (lf 1206988890464952324) (lf 68723570860085) (lf 132507057627309) (lf 1206988890464952324)) (node (lf 18924920850) (lf 125908377247941) (lf 2056315) (lf 18924920850)) (node (lf 26940786647049) (lf 7583965257) (lf 3178789) (lf 26940786647049)) (node (lf 91882494582086001678942224) (lf 59930162274341) (lf 3252619) (lf 91882494582086001678942224))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x95e12b84d704bd 0xea212fc22704b5 0x3a33ac515098a 0x8da33bc06b00ea) (w 0x1440034679843a 0x52c127467b808e 0x1654099819d055e 0x15442a685530afe)) (q (w 0x14e233ec0070a96 0x164077467f8916 0x1a0e10e82508d03 0x3a342c5010a31) (w 0x32e065868781a2 0xefe1df84d50789 0xf1605d82fb076d 0x1344293468989b6))) (q (q (w 0xad415d81a28d17 0x1a3e08e80fa8d1b 0x1732348c0b90769 0x180c2c946938c06) (w 0x1a5e26484048d2b 0x186430e844b0c45 0x1a6e18c842a8d33 0xf0a34ec4f104b5)) (q (w 0xbd41d9469f8632 0x1a86280853885eb 0x18c2351c31b077d 0x68a352c6290172) (w 0x87411c46a7841a 0x93a355c0110d53 0xb2a0e6c1d1039a 0x11dc29741d18552)))) (q (q (q (w 0x15662ac85728d5b 0x12b22b9c4dd0a51 0x178c2e946af8916 0x1ac60ce83430b32) (w 0x13e2359c4e909f1 0x8ac12046b589d6 0x2cc00746b78166 0x1aee10b82d48d73)) (q (w 0x166a35ec31b001d 0xed22cdc19d0aba 0x132c20246bf8736 0x15be2ff856e8d83) (w 0xcfa361c2270481 0x15d2362c33d06be 0xc6c1e145758aba 0x1b260b082568d8f))) (q (q (w 0x118c365c48b0951 0x1b3e1e886248d9b 0x1012368c4e30785 0x118429746d387de) (w 0x1354271825c8dab 0x1b6628383ca8daf 0x67236dc4cd0759 0x13c412e45998b32)) (q (w 0x35c066800e8dbb 0x1b7e05d86b8819b 0xb22370c12b0475 0x2c400746e38552) (w 0x7dc16546e5816e 0x1e407d46e78552 0x1bae28085168dd3 0x1a12376c3cd0a31))))) (q (q (q (q (w 0xaa412746ef8506 0xed2379c21d0de3 0x103a28fc4e50a3e 0x142c27246f585f2) (w 0x1be626682368def 0x17da37dc0a7001d 0x124c349c3430d26 0x1bfe2ff85508dfb)) (q (w 0x102c20781bf090d 0xa5414e81a28e03 0x1c37f85ce8e07 0x9c428646ff8686) (w 0x1c1e10e82348e0b 0x100a384c5ff0b9d 0x89c121470b8986 0x1c3e240840a8e1b))) (q (q (w 0x93a388c4cb049d 0x4ac2024713843a 0x156e2ae855a8e2b 0x15761d484c90801) (w 0x90415e81bb0345 0x1c5e113825f0486 0x143238cc4930a71 0x6021e4c4e50792)) (q (w 0x8b40d1450d8256 0x1c7628085148e37 0xea238fc50709c9 0x118c3234721899a) (w 0xdfc1f547238c86 0x1c9e02e832e8e4b 0x1cae185872986fe 0x145a396c46b0a2d)))) (q (q (q (w 0x118428a472f894a 0xeaa399c40d0e63 0xa0c28c4735898a 0x67239bc50107a2) (w 0x15442a985958b2a 0x15440034739800e 0x13341d5473b8aa6 0x7640eb82d48e7b)) (q (w 0x1cf639e82388e7f 0xc123a0c05d0c5d 0xe8437b474386be 0x1d1601281448def) (w 0x17f2196c05d0659 0x30407547478b36 0x17dc301854e8e93 0x14523a5c493000e))) (q (q (w 0x1d04313474d86ae 0x1c6e38d825a8e9f 0x89c11f475182da 0x1d5602e81848ea7) (w 0xcba3abc2a10a71 0x5043a9475986fe 0x1d761b383048eb7 0x14523afc4c7046d)) (q (w 0xd0a3b0c3ab098a 0xa440d145cf8b9e 0x1d96172832a8ec7 0x1d9e1d484c50a31) (w 0x8e23b4c0250609 0x6ec120476b8db6 0x1dbe27384fa8edb 0x14ec27b4771884a)))))) (q (q (q (q (q (w 0x1dd608a862c8ee7 0x1dde1bf83850c15 0x15462a985510cf5 0x1a2a9c3cf0751) (w 0x3142a5c54d0a96 0x19ee06280ee8a9b 0x94a3bcc22d04ed 0xf641a5477b843a)) (q (w 0xc0c207477d87b6 0x1e06012800e8eff 0x60a3c1c05d01dd 0x131c28c47858256) (w 0x1743c24787846e 0x146e280851a8f0b 0x102a3c4c1f70c6d 0xd8c1c947458e8a))) (q (q (w 0x3ea1b1c099012a 0x94a3c5c0790236 0x3541e0478d8182 0x1e461e885188f1f) (w 0x164e30185930339 0x18c23c9c7470925 0xe6c1e0479587a2 0x9d413984e48f2f)) (q (w 0x11ac143851684e7 0x2360ed808c84eb 0x10320edc2970ec5 0xe6c1db476388c2) (w 0x1e6e08782c88f33 0x1e7611c84cb0805 0xb6c16b820703b5 0x13740d9823e8f3f)))) (q (q (q (w 0x2620dcc1b90a52 0x1a542c447a18112 0xe841de4695833a 0xb9434b83ac8f47) (w 0x1e9e06f800e8f4b 0x10043d4c4c30a29 0x1eb616f84108f57 0x16e23d7c3ef083d)) (q (w 0x1ec62eb85b98c06 0x6841148147047d 0xfc020825c8f67 0xdbe1b7849e8f6b) (w 0x13ea3dbc4910d61 0x54421147b9887e 0x1ef6245841c8f77 0x10723dfc48b0955))) (q (q (w 0x84c34647c18986 0x145a3e1c2d705ba 0xc2c21747c588c6 0x524060825c8f8f) (w 0x3ec00b80f68f93 0x139c21984fa8f97 0x1f361c183308867 0x76c34681d705b5)) (q (w 0x84434647cf852e 0x7823e8c2d705ba 0x1f3c34682070112 0x7863e8829703b6) (w 0xacc15b82130345 0x10823e7c2d705ba 0x11dc29447d38616 0x1f5e01b842a8fab))))) (q (q (q (q (w 0x8fa3ecc0b9076d 0x138412147db89c2 0x1f7e1cd87d88fbb 0x10aa2adc55b000d) (w 0x1f861f9843109da 0x9723f1c05b0661 0x21c04c47e582de 0x1fa60a182428fcf)) (q (w 0x9723f5c1dd04b1 0x1fb6113825f03b2 0xcfa3f7c4ef04bd 0x1db412147f1863a) (w 0x118427f85288edb 0x1c5e3f687168fe7 0x1fd614d82930345 0x16ea3fbc3f3084d))) (q (q (w 0x16ee17883430e12 0x149c384c4d90821 0x740de81468ff3 0xe601c808c803b) (w 0x13ea046c4eb04bd 0x139c3dc41bd89d2 0x6e614e81b88f73 0x1f423a8c4ef0ea1)) (q (w 0x47c0f047d1823e 0x155e2ab800683c3 0x1a2a7c54f000d 0x16440ce40078aaa) (w 0x6762cb819c8aab 0xd0a2c8c5cb0685 0x17441a145978b9a 0x17362e983428b97)))) (q (q (q (w 0xe621a1c5d50685 0x176c1cc45d18bba 0x17562ef83988ba7 0xfc21ccc5d90731) (w 0x17b41f845d98bd2 0x17762f383f08bb7 0xfc22efc5eb07e1 0x18042c343f18bca)) (q (w 0x170630085c08b0f 0x16422aac6010aa9 0x18041cc45918c02 0xfc630083f08733) (w 0x17c22b4c6030ad1 0x180c2a745e58c06 0x165e30185968a9f 0x15822eec6030bb9))) (q (q (w 0x17fc2c045618bfe 0x162e2ff858a8b03 0x17622e2c5ff0b89 0x17e42d145d98bfe) (w 0x1e2fc80068b47 0x172a0cec5f90339 0x178c2b145cb8bf2 0x16f62f185bc8ac7)) (q (w 0x155a2e3c5e30b8d 0x178c2e645578bc6 0x17462f185d08b9b 0x15ea2c2c5b50b09) (w 0x16d42c7457b8b6a 0x15962da85648b1f 0x169a2d7c5b50b5d 0x1d4412b45a78b6a))))))) (q (q (q (q (q (q (w 0x178e095879c8b6b 0x179e09586c10469 0x17a6110821f0e71 0x17ae11d82370252) (w 0x90c3b68019028d 0x17c6277842a8bdb 0x6ac2fcc3570d61 0xb2a2ffc403080a)) (q (w 0x35c00741fb83f6 0x180e09582348c03 0x14e23a8c2b705b5 0x13fc217879d8912) (w 0x45439247fb89b2 0x1ffe010823e8ffb 0xbba3d9c7b30452 0x10042c8812d0b6e))) (q (q (w 0x7dc16648018806 0x1ea63d484029007 0xcc2402c3970dfd 0xa64316480786fe) (w 0x1d3c17288069013 0xfaa405c6310c5e 0x1b6c11b480d86f6 0x48c0a48180901f)) (q (w 0x2046113875304b2 0x1ece11487b30481 0x81e10882070345 0x740c380450135) (w 0x1cea00ec1770246 0x88c2ff48138186 0x54420f48158996 0x117a40bc3ef0916)))) (q (q (q (w 0x166222fc42f0632 0x9341568181024e 0xdec1a14819855e 0x12bc23283429037) (w 0x30c2ad881d9036 0x3c40758051008e 0x14ce29984ce903f 0x20860c2824d01d9)) (q (w 0x1734411c4650951 0xab42cc83e70a6e 0x3b40be8254904b 0x14dc4118342904f) (w 0x20a6156859b1036 0x206c29c85050b35 0x9340c244a7894e 0x30c37f482b81de))) (q (q (w 0xfb422f8428905b 0x5dc0a481790806 0x4b4111873888bf 0x117a417c183049e) (w 0x117e2518489094a 0x1fce25487f30a71 0x198c22fc4ed08bd 0x100a418c66102a2)) (q (w 0x30c265882f02fe 0x20c412a824f018a 0x7c40f38661094a 0x20c629b84ac905f) (w 0x20ce2aa85a90519 0xdec41ac8050755 0x11c418883787d2 0x20da41cc82100a2))))) (q (q (q (q (w 0x181a41bc051008e 0x13c4408483b840e 0xb4c41c883b1023 0x5dc08781130f66) (w 0x207c319483b8542 0x1ece3d98206903f 0x11c06185571031 0x206641580eb00a2)) (q (w 0x15c2415c83b103d 0x18aa41dc0c9000e 0x18c441582a11022 0x4b423286fe9057) (w 0x17342f98474907b 0x20fe1ab83ae88eb 0x30c41e8475079e 0x6140d7814f01da))) (q (q (w 0xeaa41ec50f030e 0x944266884187ca 0xf9c257883d01d2 0x210e07f826a907b) (w 0x16642bc828f0a0a 0x92c2ab80070b5a 0x53c0a580ed0186 0x61c0c28127025a)) (q (w 0x20d22bcc50f0466 0x3aa41ac051008e 0x11c2ad48458186 0x2114078884780a2) (w 0x212e1e783429093 0x213e40d884d87d6 0x30c12848519092 0x52c2cd855b0446)))) (q (q (q (w 0x6140968127029e 0x8941284853830e 0x211c42948558186 0x20f4428484790aa) (w 0xf94390826a907b 0xa3c282800501fe 0x163c2d7859b02be 0x11941ff83430af6)) (q (w 0xae44084721835e 0x612429c6431023 0x20d4390c1870e42 0x123c429846507ca) (w 0xf9c25784ad0916 0x20d6160850f0466 0x215e07182b904b5 0xeaa42cc4f1044e))) (q (q (w 0xdec42dc80507c6 0x14c41fc84ce90bb 0xeb442984af095a 0x3ac050885d0146) (w 0x3c402880470ab6 0x20ac41e8835109e 0x11c42d43f98c62 0x20ae1bd80f100a2)) (q (w 0x1f260c087c901d5 0xfac25783cd0da9 0x20d61fe84ce8dab 0xeb241cc8391079) (w 0x11941ff883d900a 0x440238837095e 0x57a41bc181030a 0xd0c390858f008e)))))) (q (q (q (q (q (w 0x12bc245848f08ca 0x98415083e70fe6 0x89c07188370292 0x193c41c863d09e2) (w 0x1c862878233022a 0x1524390882b0da9 0xfe61fc86310946 0x3a36ac3cf1019)) (q (w 0x81c1694721810e 0x43c11486050fe7 0x3a415c2a10226 0x20e6070883781ba) (w 0xc6419d83c305f6 0xfd61cd84e507ea 0x13b4427c8170c69 0x18bc410804507ea))) (q (q (w 0x2621fac37f06ea 0x114390c0b30e42 0x1a2416c88210a3e 0x1424302862f040e) (w 0x20ac1fa84d109b2 0xa841cd8113021e 0x18cc418837f06ea 0xfd4423881c87eb)) (q (w 0x204431543f58c66 0x3a1fac77507ea 0x135c11583c101c2 0x100c09682ee8a3f) (w 0x48c3e446898802 0x17841eb47c98ea6 0x89c3e443d78b22 0x207c31545e189e2)))) (q (q (q (w 0xfd61fc83f50bc2 0x20ca1fcc0bb001d 0x54421047c98362 0xbd61ed82f49023) (w 0x12ba3dec3ef0f79 0xcc40c3881d87fe 0x18b240fc05d06fe 0xa643ba8279059a)) (q (w 0x131c12743f587ea 0x9440bc88149057 0x20561e380c104aa 0x2054423c3190c69) (w 0x18d2429c81703ce 0x79c412885309da 0x210242dc81703e2 0xcc2420c85b072a))) (q (q (w 0x202a42dc05d05ca 0x210631981771082 0x18aa3f3c0670fcd 0x217e3ba885d90b2) (w 0xbb440248419082 0x3141d583af05d6 0x18c442083f490c3 0x218e15c82d29083)) (q (w 0x18b4432c1e30c56 0x2164303486783ee 0x21ae0fc8869823e 0x219c43581f70c59) (w 0x210431883f510a2 0x21061fa81f71012 0x214c18587290c5d 0x79c0f88825102a))))) (q (q (q (q (w 0x214e40b863509da 0x18aa409c0c51025 0x18cc1cd886310a6 0xfd40f1810f0eea) (w 0x38c3cb48539082 0x174078486389e2 0x211e423862e90cf 0x79c40b8829102a)) (q (w 0x2ec35e486b83e2 0x19641da83bd0166 0xf341cd886710d6 0x5fc203486b87d6) (w 0xecc16f886d81e2 0x1184254848b0cd2 0xe6c26884ed0a5a 0x21ae1f583cd10d6))) (q (q (w 0x206c25382ad0b35 0x7c40f3886b10df 0x3c06086a290d7 0xed405980bb01d6) (w 0x2196435886490e3 0x7dc439c8630c79 0xe6c3a483c090eb 0x219443588748e93)) (q (w 0x2196429884107ea 0x21ac0fc886910e9 0x21041fa885310ca 0x1d24276865090a7) (w 0x1dd443a81f7102e 0x210442982990c9e 0x1a8a1fac3f503ee 0x2106007874981c2)))) (q (q (q (w 0x1c8c429c3d10e39 0x2182391c6410c92 0x14e2413c82707ca 0xf442808515094a) (w 0xb72413c8270cda 0x128c2a181e3021e 0x78c43482dc90c3 0x129c41784a890cb)) (q (w 0x199c33084631052 0x7e4430886510a2 0x128c2a181f103ce 0x78c15c82da894f) (w 0x1f12414c1f910d2 0x20be33386610a02 0x20a625188290e45 0x214441388250c65))) (q (q (w 0x129c13c882f1052 0x128c2a181f103ce 0x20962318852894f 0x129c32a864f0c9a) (w 0x16a414444a783ee 0x9a4413c5550513 0x9a42cd881a9053 0x20be28e851507d6)) (q (w 0x1ea623183d10f51 0xa22253c3f5094d 0x14541bd82690b22 0x118c09384af0a3a) (w 0x18cc144c3d10f52 0xfd431d82c10466 0x130c4004861894e 0x20041f185149003)))))))) (q (q (q (q (q (q (q (w 0x118c40f84af06f6 0x21843338661103f 0x193a430c4a707ea 0x20ba432c1150512) (w 0x49c25582cb03a6 0xf443d484630512 0x8cc31d88650c66 0xdec0e986b08513)) (q (w 0x12bc255827d050a 0x118c08a82cd0596 0xa2433386610c9a 0xa261fa84a710c2) (w 0x129e28e88290a29 0x79c0f8846307ca 0x1ea631d823303ee 0x20a60fb885d10e5))) (q (q (w 0xfbc127845f0c69 0x1f14344822304c6 0x173440085b70b32 0xf4c1d284a90b22) (w 0x79c0f88463105e 0x7c40f3886e88bf 0x1ea4433882908be 0xa241fa86330c76)) (q (w 0x1b1e07086c688bf 0x61c203805105dd 0x1f1628185188f53 0x117c31d881f0c65) (w 0xa261fa8289074a 0x1e9a1fac4630e39 0x72429c445f81ca 0x13fc3ce4801838e)))) (q (q (q (w 0x14a425f82a10f3b 0xa6440fc39105b2 0x18dc3ba86050a7e 0x11840f1810f0226) (w 0x11cc2c885ee9053 0xfac430c353105f 0x2194414863a90cb 0x122425f48298356)) (q (w 0x1a3439a847d0a72 0xa641c882d90542 0x18dc3ba86050a7e 0x60a435c10f0226) (w 0x21be02380ef005a 0x21261a1884910b9 0x21ce1c385970bad 0x212443981f50c59))) (q (q (w 0xca40f1886b07d6 0xa24414855d05d6 0x17942cf48298c76 0x6ac1a9820108e6) (w 0x18bc1f3885a9093 0x21860d5886090d7 0x18ba432c1ab10c9 0x21ac432855d05ca)) (q (w 0x207a414c2891052 0x43c31b86050a7e 0xb6240fc2990226 0x18dc29f847d0d1a) (w 0x1dd40878299103e 0xcba432c63b103f 0x20041f388150616 0x11f429484d109fe))))) (q (q (q (q (w 0x14fc16c82a10d1a 0x18bc3a786370736 0x5dc14c885f0c62 0x1d3e3ba810f03c6) (w 0x200240ac1ab105d 0x20ae0e381c51056 0x60c1f780310621 0x8040cc81a70bfe)) (q (w 0x165c2cf85c31056 0xf9c198832f05c6 0x21ae2aa859c8bff 0x17fc32448758402) (w 0x197c32a805d10b2 0x45408988650e9e 0x17fe41481e30512 0x11f4294879d097d))) (q (q (w 0x14fc16c82a10d1a 0xab4127474f8c8e 0x69c0bc88750f3b 0xd3c20084070996) (w 0x5e4127486590e6 0x21de20084070996 0x2126415884910c9 0xb041ba81e30e9e)) (q (w 0x21e4424886890f3 0x212614c82c110b2 0x21e627683190779 0xd2a43dc1ab08e5) (w 0x88c3ce487d8626 0x21fe02b80f08f3b 0x21b2440c17f01e1 0xca4439834f06a6)))) (q (q (q (w 0x5f4129486d90fe 0x144078488381de 0x30c062854f110b 0x21ec34484cb1106) (w 0xe1c2eb85b90bca 0xfac144886c8b73 0x21a43a745e58bfe 0x219c43946898532)) (q (w 0x1d3c1bb88488e9f 0xd2a424c3eb10fe 0x196c2838869863e 0xf1c1f683ef09ca) (w 0xd3c27882270802 0x21841cd80e3069a 0x219c32b88730c7e 0xd3c43b486d8512))) (q (q (w 0x192c43988610552 0x21b6144886d10ce 0x21b40fa83810c95 0x20a414485e51092) (w 0x21922f2c5ff07d6 0xddc3a7484990fe 0x192441588490702 0x1d3e43082c110b2)) (q (w 0x16e2424c8630c91 0xaa443b834f10ce 0x1d3c32a81f51092 0x10822dcc66710c2) (w 0xf1422f474f8996 0x16e2424c39b0f2e 0x20a42ff83eb0bca 0x169c1a145b98512)))))) (q (q (q (q (q (w 0x20040d4846d0402 0x179628086850a2a 0x1ac22ffc1150226 0x6a440085e504fa) (w 0x140428a846d0d0a 0x14722f2c28910fe 0xbac2ae451d8352 0x9f43e2455d88da)) (q (w 0x11b41a787aa9053 0x1ec63d883868f57 0x16e414485ff0bc9 0x179601784208b73) (w 0x20122ffc3ef0805 0x21861d583af05d6 0x1792432c2990c75 0x1cec2d045e5805a))) (q (q (w 0xbbe1a782ee90db 0x101a43bc3ef0801 0x14e243dc35506b2 0x80424981990562) (w 0x16cc2d385fb1002 0x172c1a185cd0986 0x21ec40a85ff0806 0xf9443f83e51102)) (q (w 0x153a2d9c2890b72 0x3bc2cf80c50186 0x69c0bf812d0402 0x22144168882910f) (w 0x21ec40a84030996 0xd6c040482d90de 0x15ac2b380850126 0x314061854f0a96)))) (q (q (q (w 0x5fc096888701de 0xf941f1882d034e 0x16e414485b31056 0x2161ac88148103) (w 0x1c62049c1151101 0x1ac42cb82a50bee 0x21ec20185ff0986 0xa24042809306b7)) (q (w 0x2040f781e50b72 0x2161ac84008103 0x1792049c319084d 0xe6c1dc456787de) (w 0x57c2cb85888773 0x11bc0d485168ad7 0x167443f82008b67 0x20041e983e50b22))) (q (q (w 0xb22100c5010b66 0x1ac428985f7854a 0x80408a888106b6 0x14042d9880107a6) (w 0x14441fd84ce8403 0x14461c0833086b7 0x16ce237870b0b65 0xa242dc82010101)) (q (w 0x11c33d40818c66 0x14760d5851c8403 0xb3416582630d61 0xb3414282cb0556) (w 0x98c41945b987a6 0x16fa33dc2cb059a 0x17fc3d4815f0b1e 0x60443d886f10ce))))) (q (q (q (q (w 0xb3433d81270362 0x4b402881868b7f 0x199c424865e825b 0xe6c34f467b89e2) (w 0x1c6615582ca8e17 0xaa411985b90b7e 0x21bc2b545b98596 0x49c0d881810bfe)) (q (w 0xf3c1e882631066 0xb3416582ab0466 0x3aa2b5c0810b72 0xa340938181049a) (w 0x211410080070b56 0x4b42dc83d10ad6 0x8cc16682cb04c6 0x217431640078102))) (q (q (w 0xa36278825e849b 0x21c2003c0070499 0x17431786310736 0x15ae1e6824d81e2) (w 0x221442282010dfd 0x15ac1e780070b57 0xf1439083b4800f 0x18c41c882190736)) (q (w 0x15ae31b862f0c0a 0x19c1cd86b90769 0x18bc302863100e2 0xf9400340718ad6) (w 0x15ae0718260800f 0xf022dcc2ab0b25 0x11c43045bf89c6 0x1c8644280f10d73)))) (q (q (q (w 0x3043d4c30b077d 0x1c860038720902b 0x1c4316424d849a 0xffc1f3833080e3) (w 0x1740c385010a2a 0x30c3a58538905b 0x217c0a8814b1042 0x3b4016852b09fe)) (q (w 0x219431d86370a7e 0x174096882d030a 0x43c08a811300e2 0x204003824d0eea) (w 0x4b435c40718512 0x21261ff83ae8e97 0x49c0c2814b094e 0x1d2c42f84a7830e))) (q (q (w 0x15e242ec1150466 0x18ec35c885f1042 0x1c408a812d10ba 0x1c60038081049a) (w 0xb2c41482850b71 0x175c040862d059a 0x1c1f587ab070e 0x3c402e80570512)) (q (w 0xbbc1a787b0849b 0x101c0e587c885df 0x20ca1c3c2630302 0x98c1c381270556) (w 0xb2c078805705de 0xfac0968233059a 0xc4c41c83be870f 0xf6c1ec834b078a))))))) (q (q (q (q (q (q (w 0x193432586550736 0x1c40408289070e 0x936433824d000e 0x1eac1c3c05710e5) (w 0x93a2bcc0f107d6 0x101c265817b1032 0xbbc43983530802 0x1a22177c12d00ae)) (q (w 0x192432386070432 0x178402b837505de 0x19ec17786488b73 0x14e2177c5b90532) (w 0xbbc07845b98a0a 0x93443383eb0af2 0x1c8400380810512 0x912177c775049b))) (q (q (w 0xcea28fc39b0a3e 0xec4007831b00ce 0xf1400e851f0166 0x18bc30287b30722) (w 0x761cd81770a86 0x12fc16c84890ead 0x18bc30283910432 0x1454230801d0c6e)) (q (w 0x207a00ec50f0a02 0x18dc31786050432 0x43c00e80678c76 0x1a14432401d8226) (w 0x1d2c253451f84f2 0x454119885f0c62 0x147c089801d00ce 0x13fc1478842803b)))) (q (q (q (w 0x16a42bb85950496 0x152c39d80ed0a52 0xa84346885508fa 0x86431d853f05b2) (w 0x181408a810f0466 0x53c0a586370226 0x48c09387530c56 0x1740c38185105a)) (q (w 0xbbc096851f003a 0xa240038071049a 0xd4c33a40078102 0x17cc238401d869e) (w 0x1c60d880678b9a 0x17da003c0070c65 0x7bc2cc408184fa 0x5b4214412783ca))) (q (q (w 0xadc16a412d892e 0x93623685148497 0xc6c144c0e50785 0xaf40d1428f89e2) (w 0xbbe284852c857b 0x1082253c1510305 0x5441f780c5061e 0x15de15685988a3f)) (q (w 0x173c2e2851f01dd 0x15e61cd88788a3f 0xd2a2ebc5c70b31 0xc1a2f0c389071a) (w 0x17de1da83b706ca 0xf7a33dc00b0166 0x142429443df8692 0x1c0c23e85288d13))))) (q (q (q (q (w 0x1d04078447d8346 0x1ae640985ce8a53 0x1bc2390c1a90d61 0x88c1274741898e) (w 0xf3c1bb83ea8e97 0xe4e1b583928eaf 0x7843cf81df03b5 0xfaa0f0c11f0fa2)) (q (w 0x1e7e1e7837d86fa 0x1eae10982090345 0x3043d8c30b078d 0x1f2617283ae8f67) (w 0x20661e384df0855 0x1b3240fc3d10c91 0x26c30246cd86fe 0xe4c168801f0036))) (q (q (w 0x1e041b28247060e 0xc941fc83b70d7e 0x7e1cd867b0a82 0xef204dc0e107f1) (w 0xe6c0de845b003e 0x18ca00fc54109d2 0x150400f86371016 0x43c00381770eea)) (q (w 0x182a00fc5290226 0x7c35942d183c2 0xe6c1e2401f800e 0xfe618c83be8727) (w 0x1e5a294c3130779 0x1b1c007460b81ba 0x202e1cd83930c16 0x208636283090679)))) (q (q (q (w 0x13a43058393001d 0x182e274839b0d8e 0xce2416c8510c6d 0xce2421c33f0036) (w 0x182c00343098612 0x2cc1db485d803e 0x21c605f870c90df 0x21c40a380bf0ed9)) (q (w 0x9740b9800d0012 0x39c11380e30fda 0x13a427d843f02ee 0x2fe42e801f000e) (w 0x6020a3c7ff0481 0x20b432347ff82a2 0x114442e80bf0cca 0x7c00384e909f6))) (q (q (w 0x214440b8662905b 0x217405f843f0c56 0x7c00384e909f6 0x7443214851905a) (w 0x2fc41681f710a2 0x194c40b8650905b 0x2fc416864f0c7a 0x13a427d8451087e)) (q (w 0x19fa05fc007003e 0xe8c007482d8a02 0x202c42c872290a3 0x2fc27c853d0a82) (w 0x1c8e00f800709d2 0xfac12683870a3d 0x19bc33983d10a02 0x198a126c66b0cca)))))) (q (q (q (q (q (w 0xe1e40b8671104a 0x132c185878d077d 0x122c0a8841f0846 0x182c12683870cd2) (w 0x150429e843f0e46 0x13a405f84f909f6 0x2fe003801f0652 0x18cc42f884f0c6d)) (q (w 0x13e427d8541087e 0x13a400f80bf0eea 0x21c04a4007800e 0x2561d88244803f) (w 0x100205fc0590a21 0xef2126c2e308da 0xc418743878616 0xbc42de85f2887f))) (q (q (w 0x55c127451188e2 0x94a2f9c2a70a3f 0x155c409815982b2 0xeba305c5990b2a) (w 0xa0c28b472385da 0xf841a383dc8f1b 0x15542f7847087bb 0x13f62a084fc87c3)) (q (w 0x1ac007480b88a2 0x1ae07b80fb015e 0x209603a80b501f9 0x1d42293c4770a4d) (w 0x1f3c14987f50f56 0x1f9627787e48f9f 0x1f5a376c2790dd9 0x118420047d7806a)))) (q (q (q (w 0x217606d83c0909f 0x3f23e7c53f0f9d 0x14f427c485f80de 0x13e629d84f890e3) (w 0x13ea439c6d70785 0xe141f5487b8896 0x13a41d183c09103 0x46c06880fa9107)) (q (w 0x16dc178406380c6 0x120c29640d18a96 0x84610882d285e3 0x11ee23d81410819) (w 0x10322a5c395078d 0x111427b45b787e6 0x1fae0ef87ea910f 0x221a444c39b0785))) (q (q (w 0xf40b948878a76 0x223629e86b29117 0x221a447c1af105d 0xeca345c4770d16) (w 0xb9420248918736 0x1fce08f87f29127 0xed244ac2a904a1 0x3aa44bc3b30046)) (q (w 0x1cbc29c4899822a 0xc5618a84268e5f 0xf0a44dc4ed0125 0x47407b489d89da) (w 0x1a7e276869e913f 0xc22450c2f9076d 0x13a41e043099086 0xed41b283b69147))))) (q (q (q (q (w 0x7d60fa82ca914b 0xf02453c21d099d 0xefa01fc3bd007e 0xfa190c0e10642) (w 0xf1a454c4e90736 0x11dc20648ab81c2 0xbd61cd82f4915b 0x1a8a344c4770d11)) (q (w 0xe7c45046a381b2 0x22c615482c6915f 0x10b627683190859 0x2252396c2850e59) (w 0x70424348b3843a 0x110622084fa916b 0x1a7a45bc1f70959 0x1f42f648b98746))) (q (q (w 0x111c17c83388bdb 0x104a45dc3130712 0x3641df48bd8246 0x230619383bc917f) (w 0x2242461c0b90d7d 0xe841e048c585f2 0x22be05888ae918f 0x982464c461095d)) (q (w 0x2e412148cb89e2 0x6c01180f8919b 0x234627584fa919f 0x1dca469c4f10f2d) (w 0x13ac43d48d58872 0x23661e6852c91af 0x3e246dc10f01f5 0x40413b45ed8bda)))) (q (q (q (w 0xf0419288508203 0x1a9a13bc4ed077e 0x13bc12c46a78406 0x23761ac834290a3) (w 0x1ac2385c4ed0e15 0x56a46fc2ad055e 0x238620e8421039e 0x95a3b3c3d10ecd)) (q (w 0xe601c88e381a6 0x14622f4c5e9046d 0xf3434248e5850e 0x23a6271824291cf) (w 0x24a475c39b1141 0xd5c195409387e6 0x23be2e585d291db 0x102a478c38107d5))) (q (q (w 0x33c45c48f386c2 0x228e1cd88a29173 0x1572345c53b0d15 0x29c04d455d87aa) (w 0x1fee26887fa8137 0xf7a2d9c1a70b65 0xe7c33d43df868a 0x761ea801c8cf7)) (q (w 0x1c5247ac12b0d51 0x4c411c471587de 0x54c023818291ef 0x23ee229877291f3) (w 0x1da247ec05d01d9 0x102c206876986ca 0x93a345c4770d16 0x107a47fc26304ca))))))))) (q (q (q (q (q (q (q (q (w 0x7240e387118e22 0x9420483069203 0x240e26483aa8813 0x132417184650801) (w 0x4d60d38134920b 0x3da42fc0b510bd 0x3f2483c0cf015e 0xb9c4024909823a)) (q (w 0x144c23483ab075e 0x7140e784ac9217 0x12b40d58474921b 0xa1428c490f8952) (w 0x93c01680c69223 0x1041df491384a2 0xdc1df4915807a 0xc643d149178066))) (q (q (w 0x87c11b47a389da 0x1dce27487729233 0x57248dc4e909f1 0x24a48ec5570b1a) (w 0x6cc25e4093886a 0x155c2c141b3837e 0x162c0ad491f8266 0xdfc256415b8b2a)) (q (w 0x94c265841e9243 0x249615787129247 0x4ac11c492782ae 0x64c00c818c9253) (w 0x36448b80f49257 0x234e06d88d2925b 0x124a497c2e50759 0x2d43f444938392)))) (q (q (q (w 0x24ce17086fe9263 0x1cf23e3c1490f8d 0x52421749358256 0x22ae19288aa926f) (w 0x3f249cc0db04b9 0x1c4a49dc0fb014e 0x122c490493d82a2 0x21ee274887a927f)) (q (w 0x13a4454839b1181 0x25063d484229183 0x6124a1c46b0d61 0xc2c3de494582a2) (w 0x964445825a928f 0x252601183049117 0x133a3a2c7450819 0x14d4267494b8bb2))) (q (q (w 0x1b5e36b83c08a6b 0x166a4a6c22704b1 0x212c4a7c27b0502 0x254e0a8850c92a3) (w 0x1d3e0a8874f0de1 0xb2a4aac2e50e29 0x16042ca4957822a 0x256e26b823e92b3)) (q (w 0x17fa4aec05d030d 0x544379495f8256 0x258e154882c92c3 0x8ea4b2c5570b19) (w 0x119435849678246 0x1f2c13b496988ce 0xe541d5496b81aa 0xee01d832692db))))) (q (q (q (q (w 0x1f224b7c8130b29 0x156c2ea497187a2 0x25ce10f82348bab 0x20ea3cec79d10e9) (w 0xd541f549758442 0xfaa4bbc3770662 0x2161bb82e3010a 0x21b24bcc81301d5)) (q (w 0x21b60ff80530092 0x24624bdc2a50b71 0x174198497d84fe 0x16540a7873a92ff) (w 0x26060fb82c6829f 0x260e281827f0a2d 0x11ac46f49858d62 0x26260f982c6930f))) (q (q (w 0x262e25681ab0951 0xb22171c2e30655 0xd44254498d8542 0x5724c7c4690a2a) (w 0xa942cc46958d2a 0x1f0433f49918556 0x264e282867e8f83 0x108a4cac4ed0f2d)) (q (w 0x130c20f49978292 0x15542d4828a9333 0xdf61e9837c9337 0x26760e581d3083d) (w 0xb1c38981790469 0x26860d884ae933f 0x7d234bc2e50d2d 0x540c341f5822e)))) (q (q (q (w 0x61c0e2815e9347 0x11c07649a58306 0x26a615086a0934f 0x14e24d5c143001d) (w 0x4d40c249ad8552 0x144c11d41358306 0x9a613484ce8a27 0x10aa4d1c0131345)) (q (w 0xadc0d149af82de 0x26ce12d89b18566 0x8ea4d2c5891349 0x61a4dac1250502) (w 0xafc15e49b78356 0x874092867c857b 0x19f62418410857f 0x10a15fc12b057d))) (q (q (w 0x17342ef49b9810e 0x11dc22384128bbf 0x25ce13f89729377 0xeac1d6835501a1) (w 0x26f609486a881a3 0x1ab413c89670ff1 0xe408647f988ee 0xd0c1ab84ae8073)) (q (w 0x16f42c149679036 0xfcc218840a8b7b 0x27061118268937f 0x16624e1c1f7095d) (w 0x72c35049c5854e 0x47c30249c7839e 0xacc35349c98c5a 0x1d424e5c2dd05ae)))))) (q (q (q (q (q (w 0x272c14987f50d4e 0x9ec14085988ea3 0x273608d86049397 0x1d4a4e7c27d0591) (w 0x123425649d1827a 0xa9c0f582ca93a7 0x27560e5815c854f 0x24ca4ebc7030ea5)) (q (w 0x69c166493385ce 0x276e247853893b3 0xb1a4eec11501e1 0xb1a4efc5390926) (w 0x14fc16a49e19002 0x27960d6813293c7 0x11021a8c3510655 0x125c21449e789d6))) (q (q (w 0x23c608b88f093d3 0x27ae207875d0819 0x1d72220c4e70881 0x1d76207840d0046) (w 0x27b626984d70486 0x107a4f7c3d10755 0x250a246c48d02ae 0x73c29c494388d2)) (q (w 0x27ce486891c93e3 0x11e623c82f70825 0x3b24f0c2ab13c1 0x5440749f58092) (w 0x27e6141867893ef 0x5d23dac7b5001d 0x113427d49fb83ae 0x27fe1fe83ac93fb)))) (q (q (q (w 0x1302440c1131101 0x24ec3004a01871a 0x45c0fd460181f6 0x8e4140813283f7) (w 0x2240d1493b846e 0x25664ac81329407 0x68a151c2a31389 0x984270822d13d2)) (q (w 0x266a4e2c4ef057a 0x281e1318a05835a 0x21c215fc129057d 0xe043f1487189d6) (w 0xa6614c86289413 0x1ae41280cb00d5 0x972412c11310fd 0x1cfc445487f814e))) (q (q (w 0x112c27a473f84b2 0xbf40a1840e89eb 0xd2c1c484c09417 0x102c28387ab05ee) (w 0x1a9e3538192941b 0x1f5434484d91419 0x342506c44708ee 0x279433c4a0f8442)) (q (w 0x1a243d54a118d52 0x1c3e17b870e9427 0xc52105c20b0f41 0x25843154315892a) (w 0x142409681a28f43 0x10c42db412d89b2 0x28562ab89ca8b6f 0x219a50bc8d70c55))))) (q (q (q (q (w 0x87c3584a19822a 0x287602587589437 0x8d250fc1eb1395 0x842074a21824a) (w 0x288e03a82fd01ea 0x24a512c04b0309 0x89c498409389da 0x11e622384789263)) (q (w 0x206218ac43b0629 0x13c436b481989da 0x1a2e222868a8daf 0x16e20abc1571201) (w 0x139c46a4901855a 0x221c269868a91ab 0x205e40b86368d17 0x109a3c5c78b0c1d))) (q (q (w 0x164078488786d6 0x12aa088c111144f 0x4a411c4a298362 0x28b608a86149457) (w 0x1d0a517c9990cfd 0x6ec3a243338666 0xf2a0ddc3f30b6e 0x9ec11b4105820a)) (q (w 0x1d0e11082388797 0xeea0afc02902bd 0xc0c3bf80218042 0x28ce0b681a29463) (w 0x26441648a1f0595 0x22e045810c943f 0x28d60d781a7095d 0xb2416681f31321)))) (q (q (q (w 0x23dc17486c0946f 0x4c20246c18262 0x28dc0cb89ca880b 0x276411d4a1f943e) (w 0xbfc1a549d98502 0x26962a789a485ff 0x49a51bc7d7001d 0x28e616682c9054a)) (q (w 0x28ee157814b0e25 0xc8c21783730085 0xc8e4d885b48087 0x180a3d6c4610f59) (w 0xe741d94a3d843a 0x5441294a3f87b2 0x4743e74a41843a 0x11dc21881ba9487))) (q (q (w 0xb8e1bb82e28377 0x21d204ac0950821 0x29c05e4a45838a 0x292610487f4948f) (w 0x292e13c821b0c05 0x18aa526c1e50595 0xaac5264a439486 0x57e0af8180949b)) (q (w 0x2142404c8090c51 0x10d4317485182de 0x122c0a88922949f 0xb240f982a29247) (w 0x14fc3164a51859a 0x295611687f294a7 0x201a0d0c1a10fe5 0x16d2174c05505d2))))))) (q (q (q (q (q (q (w 0x11720d0c2b90342 0x48c208841307e6 0x12bc0c382df08c2 0xca40fc805b0fc6) (w 0x1fce031800e8fc7 0x101607881310809 0x102a51fca3f0695 0xce21afc36106be)) (q (w 0x1f4a1b0c341006e 0x87c1e547d38292 0x10bc1b9810a8797 0x94408381490542) (w 0x1384115822904a6 0x1de2083c4d70436 0x9e43cd410b8566 0x1de6277894c8567))) (q (q (w 0x1e6e0a183030821 0x61a4a6c86b03fd 0x7dc40389c307fe 0x45c3024a5786fe) (w 0x224e095889294b3 0xef252dc0bb0fd1 0x3040764a5d8736 0x1fde24a87f694bf)) (q (w 0xeaa530c843001d 0x12840d946f98df2 0x67e0cf8345071a 0x53a0d9c0110301) (w 0x11843c6414f8296 0x11c61ab8470868b 0x10a4213804102e1 0x3bc3d9832e94c7)))) (q (q (q (w 0x14c10e89748f67 0x3ac0788237004e 0xb3c36487f492eb 0x1b261728876859f) (w 0x21de1f98a33085d 0x13b41de84df085d 0x7bc14282cc9467 0x299e14d868c94cb)) (q (w 0x40234ec2b90d39 0x2882080c5090526 0x136c1e04509850e 0x1f743bf4a2189a2) (w 0x4c4024a698286 0x3c41d783ab004e 0xac2104a6b81d6 0x10862b380ef0052))) (q (q (w 0xe8c11780df0159 0xe0e1c187e2815b 0x1eaa2b3c37b1045 0xa0c16347e3845a) (w 0x29b62a086b49047 0x48c26383450825 0xd16141823b046e 0x224e44984c9125d)) (q (w 0x16da2ebc5d7061d 0xd541a84a6f88ee 0x1206240841086a3 0xa2a538c3970755) (w 0xc9a539c84b0b5e 0x9e4473432786d6 0x21ae43581fc86d7 0x19d617084690ce9))))) (q (q (q (q (w 0x10fe20f843f0839 0x22c2473c4610e39 0x1cbe28082a90e5e 0x13c407182b904c1) (w 0x29de06a83be94eb 0x127a1eac3d50ce9 0x19d6215842703ba 0x173c53cc5c5087d)) (q (w 0x118e23185e294f7 0xeda380c8f30e01 0x2e412048f3816e 0x229420483b694fb) (w 0xea634b83a88813 0x8234bc31f0fed 0x7dc4114021804a 0x208e06e88c68fef))) (q (q (w 0x3ba253c05d094d 0xb32077c049005a 0x17c253fc1b10356 0xe7c43745f187e6) (w 0x53e13f814e90df 0x1dca479c2fb11e5 0x69c11d445188a2 0x741f54a818352)) (q (w 0x11fc500401d87a2 0x2a0e06783c29403 0xe941e686a50769 0xc9e19383be8d4b) (w 0x982542c5c50b9d 0x10740a4830b0da2 0x1b5453d46d1883e 0x29e653c859494f7)))) (q (q (q (w 0x201241cc83904ed 0x69c2ff4a87879e 0xcc2544c4670f7e 0x1f8c16a4a8b80a6) (w 0xab415788268fc7 0x2a3e1bf84a8951b 0x12ba275c4eb10ad 0x9cc1e4485783e2)) (q (w 0x8243fa8a1284e7 0x1a5e27686968793 0x284e02980490e75 0x2a3242ec4f110b9) (w 0x13a452e4a8d8552 0x1f0624587c094bb 0x14aa0acc5e502b1 0x226c26d852d0962))) (q (q (w 0x14fc1e444b189be 0xef4185841c8793 0x10aa26dc3950992 0xc641f9843503ba) (w 0x77624e849f09da 0x154a108c2110b69 0x10c434b449d85c2 0xcc401583108aa7)) (q (w 0xc9444e432b8656 0x227608a86e28d2f 0x13c411780df04b9 0x22a437d88a29523) (w 0x101e0d684068df7 0xb2a451c99d0a71 0x44c3404a938352 0x2a5618183b88d03)))))) (q (q (q (q (q (w 0xe6c44b86fb0d7d 0x2a5e15481f48df7 0x1a3a0efc1df093d 0x131c284449f81aa) (w 0x1aac078472d8e5a 0x61424489369533 0x15aa49bc1f7116e 0xefc271830b132e)) (q (w 0x26ba2b5c0e30782 0x1d4a18ec4ef063a 0xfcc0a0840d0382 0xfcc0a089eb086a) (w 0x9b613686c2932f 0x2a413680ab0fdd 0x1b0c05387ee8153 0x2a4272826f04e2))) (q (q (w 0x2a611383f309de 0x70412280b3132d 0x5b40d18141081a 0x2a4005822707e6) (w 0x2c113887e8017 0x70412240ab89de 0x68a0e0c141081a 0x10a405581c10fd6)) (q (w 0xfcc27780a90016 0xc74007400b844e 0x70420780230eba 0x2c11383f30282) (w 0x50c3bf800e8153 0xfcc00580ab801e 0x13bc19289ae8383 0xa5424a848684db)))) (q (q (q (w 0xc04122840d0696 0xfcc00780230f02 0x9bc4d5840e84df 0x5b405481a30dee) (w 0x89c277842b084e 0xfcc13681c10016 0x27a4291848684df 0xe840d184e502da)) (q (w 0xc04122834b0dee 0x50c207840d0eba 0x89c27780a9001e 0xfcc13681c10016) (w 0x2e137831f0632 0x2a600584310c6d 0x12020e0c3a10e3d 0x9be0a1834b0602))) (q (q (w 0x9bc138ca91001d 0x89c1f984ef0382 0xc7c192800b084a 0x2c2128778863b) (w 0x120424282bc8903 0x50c1808410890b 0xe8c38284e48603 0x13bc2428301001e)) (q (w 0xd1c192822707e6 0x1042180c481063a 0x1fa40a38023116a 0x13bc54887b50286) (w 0x1094218822707e6 0xc0618e83010016 0xe6c18080df078d 0xda445a431d89de))))) (q (q (q (q (w 0x50c3cd82450a42 0x13bc1444347952a 0xd1e05d83468513 0xa241a3831d001d) (w 0xfcc277839b09ca 0xc040058431044e 0xc763f588768513 0x1b0c3b6829103b6)) (q (w 0xd1e180822709de 0x1d6a1b4c3db0a59 0x1f92208c9b103b6 0x1fac20840d781ae) (w 0x5bc217822710a2 0x5be18083f309de 0x13bc3f787ed0821 0x76c14b831c884b))) (q (q (w 0x29c00781470522 0x13bc1a3816f084a 0x1f92053c301044e 0x12244d4416f81ca) (w 0xe8c13980ac8523 0x2b61f9822709de 0x89c49880d7001d 0x9ce072800e81af)) (q (w 0xc7605682270fd2 0x232c0a487550c29 0x91413c82c70542 0x9821a3c1f7044e) (w 0x524021842f03be 0x61c0c0800f008a 0xfcc27781230286 0xc040058431044e)))) (q (q (q (w 0x2b406b831d068e 0x2a021c0a903ee 0x189a021c043149e 0x10c00580ad886e) (w 0x10bc14882608087 0x199c30d87550292 0x6060fb84ef0cae 0xb1c0d7890b08e9)) (q (w 0x98424482a10956 0xb40a48379085e 0x3b43aa895d126e 0x7dc11384ef00ba) (w 0x89c0c0862f0c2a 0x35e05780d68303 0xfcc1fb81810c4d 0x2a41448301086a))) (q (q (w 0x10c06b800b086e 0x29c316400b81c6 0x5b44eb400b8016 0x126c381823e8087) (w 0x50c1378043085e 0x13bc0e080e5001e 0x2c180822707e6 0x50433e400b81be)) (q (w 0xc0400583be8087 0x72425286fc8017 0x1e341ac82c70a72 0x29e14186850a02) (w 0x29ba054c38d0681 0x35e23b89bf0ed2 0x145c4ef83590d25 0x10320b6c5010d0a)))))))) (q (q (q (q (q (q (q (w 0x94a0c0c477088e 0x1d1a0e0c25113aa 0x145a0efc4931056 0x98614282c70356) (w 0xd4438e835311d9 0xa2605d8a6884df 0x402148c0e30d39 0xe8c5414101856a)) (q (w 0xade15b8410856b 0x4b2163c53f1419 0x34c0d0412d89a2 0xc0617283a88343) (w 0x41a18ec4f10da1 0x5dc1c141078692 0x10a40eb8a62868f 0x177c26741d7897a))) (q (q (w 0x1bac0d787068693 0x150427b4353850e 0x124422855a8707 0x9621d1c0f100a6) (w 0x98c12842599362 0x10d434d43a984ca 0x1f52208c4ed07e6 0x109629f84770e12)) (q (w 0x50c09e833303ad 0x16dc1f984ed084e 0x19120ebc431137e 0x74c211433389e2) (w 0x1f2c00744238396 0x10de4da8474885f 0x89c05a80af0f69 0xeac1cb89328903)))) (q (q (q (w 0x89c36e4485875e 0x13962a386b2892b 0x1fea290ca991429 0xf34295850710d2) (w 0x128c40d854907d6 0x165c2fe834d0926 0x5240ae85890b1e 0x18ec41988ff12f6)) (q (w 0x6a413c82c109e6 0x20ac44c80c50a42 0x2274154885503a2 0x1452290c415022a) (w 0x77c358894307a6 0x148428086a104fa 0x6a4154882b082a 0x18d444e811503a2))) (q (q (w 0x24bc1ac880483bf 0x244a290c2e5075e 0xe5c1a188df0aea 0x4843744523899a) (w 0x14ae3f5888a8243 0x150606083950781 0xd0a2a3c4cb1021 0x29fc37543a38746)) (q (w 0x163e1e688e68ab7 0x86610c83910fcd 0x177e1bb82e112fd 0x1272235c46b10ad) (w 0xc2c2a5449d898a 0x952262c765125e 0xaa40a8874f102a 0x19f601a81748bfb))))) (q (q (q (q (w 0x28ca349c0c513e9 0x6ac435469b8292 0xea34ec4a9095a 0x2bc120403b86e2) (w 0x76c31443718456 0x1b0e1aa874c83b7 0xaa40a887410a71 0x182e061860a8da3)) (q (w 0x11ee1f9843108f5 0x141411182ad04d5 0x135626a871684d7 0x1a5a36ec6c30d61) (w 0x89c46646e981b2 0x18bc40586368e0b 0x28ec02b88748e13 0x254c47f81b10306))) (q (q (w 0x1c5202bc95f147a 0x4ac02b471f85be 0xafc354405782a2 0xab406180c5057f) (w 0x1d060a887131482 0x204a28fc2af0a3d 0x20ac0ea47479532 0x1d3613f87c483ab)) (q (w 0x9441d481cb1409 0xd5c28841cb84a6 0x541ff851084a3 0x14463548761075e) (w 0xce23adc1551249 0x16fc1484317862e 0x1cfe3f1873e8ed3 0x22f23b6c2131401)))) (q (q (q (w 0xcc12b477985be 0x231c1a54781806a 0xebc36180668f37 0x1cf40d8812b0f6b) (w 0x1d8628087610a32 0xf0223ec47d0c51 0x6bc11d47c592da 0x18a23f1c2870dd6)) (q (w 0x13c439f47e590b2 0x18dc29f82b90d76 0x16d4084810a8d77 0x1f3c16a82130f56) (w 0x1db41a541098a7e 0x1364283812d062a 0x1aec21d84ef0212 0x18dc317853f0572))) (q (q (w 0x18cc37086268213 0x42e3f2810904f2 0x12ec26984e10a55 0x111c23b81bb0e8a) (w 0x1f94119862f0216 0x82414d82b90a7e 0x42e31b81090fea 0x1a9c495806d0f4d)) (q (w 0x11543a882cf02c2 0x1fd414982090216 0x18dc29f862f0212 0x42e1e987b68213) (w 0x4b62c985b10561 0x28e20ddc53d09ed 0x18aa104ca4d1396 0x173450f421393ce)))))) (q (q (q (q (q (w 0xb3e07086968563 0x166a109c2130c4d 0x10cc3194315850a 0x277402386fe89ef) (w 0x18ca295c115110a 0xcba2d8c62f1126 0xdfc1c3c05d070e 0x138c3b883c28d2f)) (q (w 0x1dc41df46a784ae 0x185235dc62b0dae 0x1aee31586bb01b6 0x1a9a02dc05b1399) (w 0x38c27384eb0572 0x295c32646a78c56 0x1bfe273879700ba 0x139c37f87970cad))) (q (q (w 0x1c31446ff8f72 0x19641cd86968e7f 0x1ee427386ff0cc2 0x193c50c865889cf) (w 0x1d161bf885a8dff 0x119411c82210a55 0x1c314812b0bc6 0x139c37f87450c96)) (q (w 0x10cc3dc86bb0c6e 0x18ac07186a70426 0x87c13d86028427 0x3be07789a489cf) (w 0x2342295c5cd0411 0x84e31582130872 0x91221cc4390edd 0x2612353c22b0166)))) (q (q (q (w 0x52440c46bb84ea 0x1d1606782768dff 0x9da3a8c21d133d 0xa1c0a742778d0e) (w 0x1a1e3a28276829f 0x18ea3a2c11d12d5 0x1d14316476d911a 0x1f5c3f847458c2a)) (q (w 0x1dc616084e48edf 0x18ec21c850f0e8a 0x16e02d80fc8873 0x3f621c88d50c6d) (w 0x13dc52b804500b5 0x224c318405b8e8a 0x189c02d80fc8873 0x1b9202dc62f0882))) (q (q (w 0x18ba07ec39b0dd2 0x1a1c05a86290872 0x110431384f700b6 0x16e30a805b01fa) (w 0x3f63108a2d0dcd 0x20a02dc7b900b5 0x25e04c8097036e 0x16c21980070c4d)) (q (w 0x1ce2003c6290882 0x293442a8201110a 0xeba02dc2a90102 0x24a431341b785c2) (w 0x1c109821d0882 0xfd4319400789ee 0x10ce14385948427 0x43c07880591391))))) (q (q (q (q (w 0x18d221cc2d30582 0x1c31a444192c6 0x1cce091873289ef 0x18ac31a89630c6d) (w 0x119c09785fe8e73 0x4161d08104825f 0x1d160a08297047d 0x18a23d3c0d5113d)) (q (w 0x14c0764147828e 0x1ee61898a768f57 0xb5a3e7c837077d 0x8e216bc2db1492) (w 0x1f5e26584c913fe 0x9bc3c880710e39 0x2642038c50107a2 0xbfc4df455b8ab6))) (q (q (w 0x23431447e588ee 0x8ae1158628811b 0x71c4ec8a1b046d 0x12b23f3c2c9059a) (w 0xb2a3f4c48f1002 0x6bc3df47eb9062 0x1b0c1bc8330835f 0x4de09b862886f3)) (q (w 0x18a211fc23f0c51 0x97c31442438486 0x906120862884bf 0x18a214bc2970c51) (w 0x91431440b98172 0x91e1238628848b 0x18a205ec2330179 0x2cc31440af815e)))) (q (q (q (w 0x2d605a86288167 0x18a205dc0bb0c51 0x89c314413b8276 0x8a61148628844f) (w 0x18a214ac2950c51 0x504314413d827a 0x50e0a186288283 0x18a20a2c2330289)) (q (w 0xa74314423d847a 0x1a463488628853b 0x18a23a9c7530c51 0x1c3431447178e2e) (w 0x1efe3ec86288e1b 0x18a23ecc7df0c51 0x1c0c31441b98372 0x1f7e3f686288e07))) (q (q (w 0x18a23edc7db0c51 0xa3431447dd8fba 0x19ee33d8628851b 0x18a21e2c3c50c51) (w 0x1b7c31447ed90ca 0x7860f086288dbf 0x18a2168c2d10c51 0x17b4314409b8136)) (q (w 0xe4e1c986288bdb 0x18a23f7c8c30c51 0x217c31447f1920e 0x202e4ad86288ff7) (w 0x18a2408c9310c51 0x27b4314483193a2 0x1ae0358628908b 0x18a2428ca0b0c51))))))) (q (q (q (q (q (q (w 0x254314485794fa 0x41e0838628812b 0x291a144c2890c51 0x21bc31442338466) (w 0x1ade35b862890b3 0x18a215bc2b70c51 0x296c31440ab8156 0x10e021862890b7)) (q (w 0x18a2005c00b0c51 0x125431441d783ae 0x217e4748628892b 0x18a2240c4810c51) (w 0x135431447058e0a 0x1a9e353862889ab 0x18a21b8c3710c51 0x1d14314447b88f6))) (q (q (w 0xbb436d88f68c53 0x4c008876a85db 0x1b6e06289a68027 0x8ea3a2c81301d9) (w 0x13cc1a3486593ee 0x1f1c19743478946 0x49411d47c7830a 0x94c51d896e90d3)) (q (w 0xf44399486b843a 0xab443547338d52 0x21ae09481250e26 0x12ac13188010e41) (w 0x14044c786a10dd6 0x2ac26f88a08e43 0xce41a080370dbe 0x9f418a40ab90b2)))) (q (q (q (w 0xce60608796862b 0xd063cb88970465 0x9122a3c547049d 0x10941b284dd1292) (w 0x14fc35687d5058e 0x77404943658532 0x217406d84d490df 0x21fe26b824290ef)) (q (w 0xf441d786c30a21 0x5442a345118a02 0xc0609583008a8f 0x17d2445c125136d) (w 0x11ce239828b0b5e 0xeac1d783570a45 0x17d60fb893e8b5f 0x250a449c047030d))) (q (q (w 0x299c3e1489f8fd2 0x1c4a16bc53f05ae 0x12b40e7c1cf03a6 0x89406341d383ce) (w 0x151c3788255005e 0x16543c9856f02a2 0x201449747c38552 0x230e0f389d2917b)) (q (w 0x23cc45786a3001d 0xa4431546a38736 0x104c27081230d52 0xf3438e84610816) (w 0x18ec22383450c5a 0xd1617c88bb0efa 0x137c1cf8a310179 0xbe41a283b30776))))) (q (q (q (q (w 0xc5a05ec4470d46 0x3a18bc34b0712 0xd1617c80bd10b2 0xc5e18b838d06c1) (w 0xe7e42884df0789 0xe7c17c83170689 0xfa18bc447017a 0x111c1cf800f09a6)) (q (w 0xe7417c80bd10b2 0xb743ba403f862e 0x12cc30a83eb021e 0x1bd4205823d096a) (w 0xf341b08375007e 0xe7400788a10766 0x2f442c839f062e 0xfe22386a305f2))) (q (q (w 0x3a05ec45f0519 0x8f647583930166 0x1ac216ec55b0591 0xb341e981ab0102) (w 0x1a143c6811513c2 0x56a0d5c5010506 0x69c38342838062 0xd16289873c862f)) (q (w 0x103416f81230ed5 0x1eb41d743618816 0xe762e1832a86eb 0x122c3f4890d1331) (w 0xeee54982c8873f 0x1c41e2c30d0909 0x13c42b5407187a2 0x130c2e1843e88bf)))) (q (q (q (w 0x10fe2dc85390b26 0x71640081c51331 0xea412a8155104d 0xb43414155818a) (w 0xd3c53543a98e26 0x122c26d434f875e 0x12d62458a7a8967 0x14b21cec5970739)) (q (w 0x136e27f84c3109e 0xcaa203c1b1080d 0x165c36485c307c6 0x221a289c3cf105e) (w 0x129c31a455b86da 0x8406684d48ad7 0x8638280b90d22 0x33615789f10e25))) (q (q (w 0x82644285570411 0x1e6226ac48b145d 0x20c43134017802e 0x29e15480a68b2f) (w 0x7022a6c0c30a99 0x15343bd80ed0052 0x706508857f0b0e 0x15de15783530aed)) (q (w 0x18ea2c3c81f0c81 0x8740e046918f2a 0x1bd647c82088383 0x81e103811f05b5) (w 0xb6e256837b0561 0x1c16064800300c1 0xb7418a88010e31 0x45c1be85cd0686)))))) (q (q (q (q (q (w 0x65431341178a02 0x36448b80fa832b 0x2f615b80bc81f7 0x90a09ec13d0c4d) (w 0xb7605782b78456 0x2082146c9b10519 0x3ec00743158d7a 0x1e9a07dc11d0fe2)) (q (w 0x189a07dc0fb016a 0x1a4313437d93fa 0x1f2c48b800e80d3 0x47406a849f1106) (w 0x33e06788828e33 0x189a1dec9470779 0x22e400741918322 0x16e613185b88ed7))) (q (q (w 0xb3415281ef0b35 0xa96526894f0592 0x61a166c7931359 0x11a4365415f82be) (w 0x3cc0378a588d97 0x1be069810f016a 0x1bc05787f314b1 0x28b408780d301ee)) (q (w 0x3ce1d4848480df 0xfaa07bc30b0a8d 0x1484364454786b2 0x115622a86268f1b) (w 0x4023d6c8fb0c4d 0x1b7c31841018462 0x41628581048463 0x18b2285c0071181)))) (q (q (q (w 0x47c10c47f181f6 0x1fce11382588433 0x250a0e2c1c90389 0x6c423941c9891e) (w 0x10861f7842088e7 0x189a229c4530c4d 0x83c313420d841a 0x4de09b8626841f)) (q (w 0x189a101c2030c4d 0x85c3134215842a 0x11362268626842f 0x189a22bc4570c4d) (w 0x113c31344498892 0x10f621e8626889f 0x189a221c4430c4d 0x1ec3134205840a))) (q (q (w 0x1f603e862680f7 0x189a039c0730c4d 0x1b4313406580ca 0x4ee09d862680db) (w 0x189a0b0c1610c4d 0x594313416382c6 0x5ae0b5862682cb 0x189a0b4c1690c4d)) (q (w 0x4fc31341398272 0x1de03b8626827f 0x189a0c4c1890c4d 0x634313416782ce) (w 0x62e0c58626831b 0x189a0c9c1930c4d 0x5dc0b8418f831e 0x5ce0bb817282e3))))) (q (q (q (q (w 0x11720a2c1770289 0x5dc22d445d82ee 0xa1c44586ea82ef 0x189e09e840e88b7) (w 0x103c20581bf0289 0x207e10b8192837f 0xcf2215c1690855 0x1244451482180fa)) (q (w 0x192c351864c904f 0x89c42b482f8c9e 0x213e22486269063 0x95a215c4ef0855) (w 0x291242bc2b902d2 0x16ce0c381830b66 0x63a42cc8011299 0x9c2441c169087a))) (q (q (w 0x133450740198032 0x221e278893884e3 0x62a445c54d0395 0x1fa435848a182d2) (w 0x228e28083d307c6 0x1c30f87190ca1 0x83c10281a2915f 0x1f422a833e9177)) (q (w 0x18043c0800e867f 0x1e0614089888c03 0x7741b6876f14c1 0x13b4049843507e6) (w 0xbc07641dd8632 0x5a4443402f8056 0x230648a81728edf 0x1dfa463c44d0379)))) (q (q (q (w 0x1dfe05683f3027e 0x232e18d80331111 0x1e6222bc45709f5 0x1bb412048cd8606) (w 0x5dc0de4241876a 0x25020bbc00714da 0x1bb624586d70292 0xee1df803b0219)) (q (w 0x22ea0a2c19f0289 0x64e4438193045a 0x2a617b84470151 0x7720cfc7a90f81) (w 0xc0c3ec41dd9172 0x2d409d8246845b 0x13a44a38888816b 0x234607186ec910f))) (q (q (w 0x5a01bc0371111 0xcc01b40178036 0x8ac09e82428037 0x7640b940378cf6) (w 0x8bc06f8a9104b6 0x76603486e482e7 0x19ee0ca89fb0321 0x1c3246ac20f0329)) (q (w 0x1cbc0b6470d827a 0x54354416d8552 0x62416e800e91d3 0x1d2a0c4c06900e6) (w 0xa8e0f781270546 0x17c23a5c35907c1 0x7a2f8c169015a 0x1244350401f80ca)))))))))) (q (q (q (q (q (q (w 0x267435848eb8556 0x14041f787b70a72 0x76c0b087f28f6f 0x223c3694297852e) (w 0xb9c48f46d38d92 0x68c09b81948fe7 0x62a447c163006a 0x3c23e81630036)) (q (w 0x8fc05d84dd0452 0xa64353880b048e 0x5944f4401b842e 0x544388447d887a) (w 0x9e416f880e8e23 0x75a3fcc6ad0ff2 0x104a407c4770016 0x632476c449027a))) (q (q (w 0x4e4206488f911e 0x1cc00741398906 0x4dc3a9448380d2 0x59c07284948ea7) (w 0x59e14e875281cb 0x15fa14ec1a91341 0x182a24aca111116 0x87424a460b93b2)) (q (w 0x1f3224ac6a90cf2 0x1aac403404f809e 0x1d1c07546ab91d2 0x108418788e08e8f) (w 0x4dc46a442187de 0x1f3616f83ae8ea7 0x2356230888b8826 0x19ea3b1c3ed0ec5)))) (q (q (q (w 0x652020c1910082 0x2562470c21500f6 0x19e4354897d050e 0x208417e876a91e7) (w 0x10440b583190886 0x1aac1bf89f28ed7 0x1dbe113876e9043 0x1d741b388b5048d)) (q (w 0x2b409e840d081e 0x8a412148f987e6 0x4f423e875d0346 0x23ee21e83f308f6) (w 0x26e2483c229047d 0xc940b5806501c2 0x5ae1b388b481c3 0xeba0a9c1531449))) (q (q (w 0x2872192c2390ef2 0x140c3c84779861a 0x10d4387450384fe 0x6c423a470f87e6) (w 0xdd4429490b8956 0x1f6c3ae437587a2 0x1bde11486f6922b 0xe5e1128397099d)) (q (w 0x1802406c3d31019 0x6cc0c246018f96 0xa1403788028367 0x1bc165472d8e5a) (w 0x36c12f47cb8fee 0x1d9c238851a84bf 0x2124429447187a2 0x6c428a451b87a2))))) (q (q (q (q (w 0x741a147678a32 0x166c2f78471058a 0x761e888290aaa 0x11c62ab80c31131) (w 0xf4428e81e50039 0x14763a28594803b 0xd9c33c827906d1 0x22621b4c3db0766)) (q (w 0x45410e85f30c16 0xf6e02c886c8767 0x2a6433c827b0765 0x4fc0ca43b3822a) (w 0x208203bc077089e 0x155e42a87130752 0x1dea1ebc3d707d5 0x2e445245ef9026))) (q (q (w 0x239403345f38736 0xac4316460b8e3a 0x1fde31887458eae 0x1ef4027830d0f19) (w 0x262c48781fd05ca 0x169c245839f1242 0xdfc3ab884b0c6a 0xfac3fb82c10c62)) (q (w 0x1e541f5404f86fe 0x1e3631b837f009e 0x2b41f9813f0eb9 0x1d143b286331212) (w 0xae4471413f86fe 0x4fc31847bd82d2 0xf1c241800f0616 0x1b6406a88ab0206)))) (q (q (q (w 0xdfc1f583cd0d22 0x18dc3c684ed0742 0x5a443941038c2a 0x4fe18f84ed01b6) (w 0x229c21380ad0c85 0xe5426f84890a62 0x13141e3890f0bb2 0xf441e785cf01aa)) (q (w 0xe86276841506fe 0xb2416581c5129d 0x2792213c9d91322 0x1aa433c892f05ce) (w 0xe8431844c58656 0xc7c1bf83eb027e 0xfac3ca804f0c2a 0x40c1a5863706fe))) (q (q (w 0x4cc3a141038c5e 0x12414e8a13117a 0x25d42e785850026 0xdfc36a884d01e2) (w 0x284c4f28742827f 0x4c2e788bd0b02 0x13c43b443a18092 0x173c32588130c56)) (q (w 0x4c060865d0562 0x197407586d501e2 0xc7c3cd46d98cae 0x1e5402783bf09da) (w 0x18dc07580c10e4a 0xe5a081c1030db2 0x1ef431543978832 0x1d141d38615098a)))))) (q (q (q (q (q (w 0xdfc20a832b07d6 0x16042e2804f0c62 0xdfc1f585cf0f2a 0x13e081834d0c6e) (w 0x18dc027813f0c61 0x131c42c404f8c5e 0xb9416581e91276 0x264413d89cb05ce)) (q (w 0x109c4ec87e70656 0x572081c7570686 0x240448983a9072e 0x237c0cd850511fe) (w 0x1aa433c81ad0516 0x4cc39e41e9843a 0x19e21cbc7c913b2 0x25d21d3c6a9140a))) (q (q (w 0xe8607887570742 0x18b40f48a430c29 0xfac08186910f2a 0x16b42c685830946) (w 0x17142e585710b9a 0xe5a081c7570b9e 0x121400085cd0b06 0x47416b40018eae)) (q (w 0x273416b862c83d3 0x14044b8860a872f 0x18541cb863a884f 0xe041f18001084e) (w 0x13c3ab84a30206 0x631786310742 0x9e416288c90a5d 0x23c1708806809f)))) (q (q (q (w 0x262c256869d11be 0xcaa047c2ad055e 0x15dc03882e10b8e 0x153a038c42712e2) (w 0x244c2b683af11d2 0x40e538821d0752 0xcc417382e50929 0xfa41e881cb01d2)) (q (w 0x1aa433c821d022a 0xebc3e487f2872f 0x1e0434a43a194e2 0x19fc04f8820884f) (w 0xaa4282827b04d6 0x87444a86f3005a 0xab42458556805b 0x5843fa409f9202))) (q (q (w 0x13c407187c4892b 0x131600083e50c56 0x13c42b8c0e30b7d 0x40a2dfc2910b07) (w 0x408a82a907ca 0xf94000460b898a 0x18dc0f4863a8db3 0x14dc1f3808f00e2)) (q (w 0x1b6431681030c5e 0x185400084c50c16 0x1a4c0d683a080e3 0x19e411c862f072e) (w 0x4262821d00e2 0x15441e40018c62 0xb7c1828331069a 0x96206840b004a))))) (q (q (q (w 0x5f419882e108e9 0x118401283ed083e 0x122c4908a8f1316 0x961bf83f70ef2) (w 0x156280837f113d 0xf44281871d0ec2 0x23e2dc899a80e3 0x18ea012c50f0049)) (q (w 0x117431a802500e2 0x4317863709e6 0x18bc4aa8632804b 0x9600080250c6a) (w 0x12c08c81f70f8d 0x164424284890afa 0xfdc1f581b7121e 0x10da025c37f07e6))) (q (q (w 0xdfc4e1804b079e 0x219a025c34707ee 0x18b4038804b0eea 0xa6c0d0404b89da) (w 0x46606d83230c76 0x185439480e30f51 0xd1c302804b0232 0x401280710c56)) (q (w 0x18bc31b80010b62 0xf94152884a804b 0x121416281528097 0x14aa038c3eb0df2) (w 0x12c038837707ce 0xe3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,116561654751272),(3,2040039),(5,127008962437172),(9,46732801024005),(11,14295310469),(12,824250002347991174),(13,633901773564495342406163922984),(14,37783064384036368992837673),(15,6493974569610130808872),(16,990909028292042804),(18,72543371497151454964531253),(22,34154847921514450843508776),(23,4764934151),(27,7859213776699468972072),(28,62266690297148115134890128),(29,1035937878209986710),(31,132506520821961),(32,70126183936238790938525736),(33,9335083949869669654580),(37,418881498952146985),(39,633901772789281669218575032353),(42,563012083143745594),(43,277329702366310821784260517913),(45,37781330187408915464192025),(49,10268844167),(50,79723788034088),(51,504463088360718380),(52,84121834545192),(53,110511657263156),(54,110510113611816),(55,100609676443681),(56,3800412125289031049257),(57,84121834528808),(59,1031434827398684712),(61,110510650499112),(62,110511187370024),(64,68723839295520),(66,454917443602161696),(69,932349587208978577),(70,1121500773102043188),(71,4575287961427445661740),(73,130857387729097),(74,4787215711312250152694669764755508),(75,62871669612198455084646532),(77,117108123017268),(79,34154847894490653921706009),(83,563006032876855349),(84,1085493418036633736),(85,70126147105815334437290036),(86,128108608659496),(87,84122639949876),(89,117107988783156),(90,846760851511083048),(92,117108257234996),(93,117107988668468),(94,1031430429821927476),(95,40136738021393),(101,10268893316),(102,67073900716079),(103,16711360659),(104,30226281806193013062418436),(107,76473450461726246140805320),(112,127003324899368),(114,100614374064168),(119,138847336004556071919163742092154506379268),(121,3394583755667219603509),(123,896272954856759337),(125,12953264180),(126,8855121738261764317208),(128,139101174456467),(129,3394583749619435872280),(130,14765744315),(131,571990867366727629550089830422),(132,1139516820878655560),(133,4612185974617116459052),(136,40136536694801),(139,8389140497),(144,905329638242435217),(147,1819489987478298665),(150,2361467000100808409132),(151,508963389520125997),(154,88255274414892394825711620),(155,95118829191208),(156,9335097462319832473640),(157,90718635196456),(158,125905154768936),(159,34155290679397717350023193),(160,125905692565556),(161,125905155432500),(162,4888635188179079686844482884902953),(163,103366039478324),(167,309503447969474753250602401796),(170,158475065629483205501621837831),(171,56628540219439),(172,463924641380319239),(173,17531416839961858464342022),(175,88859811120687052333850660),(176,100617059360808),(177,96218475716648),(178,127005338427432),(179,1139511322648936488),(180,127005875298344),(181,1135039063399112893),(182,563006032876896311),(183,127005875388551),(184,819750800901324841),(185,9076834012794574651433),(187,9187505479386513465385),(192,9335137994716479037604),(196,1049422835011190824),(197,792724804889280552),(198,1044931881714614312),(199,8560081975006121230376),(200,1044926384022028328),(201,72846340745281610550673448),(202,1044931881580167208),(206,220455974060076),(207,82470956228670),(213,68723839246361),(215,508963385963290661),(217,26391030841349),(220,1153060604707446836),(221,1139547611433074881),(222,2040040),(223,70126147164355527891656745),(224,30831297996714905113403396),(226,6912614447),(228,563012083278258234),(229,37479061866044756433608726),(230,30239925592079),(231,61026586763311),(232,35737819283488),(233,4169324478868675223593),(234,4058562949632722518030),(235,596759038729724023150413791284),(236,959350843269783592),(237,106115557081140),(238,1080990919531503769),(239,4464571468737522499609),(240,140750441553972),(250,35738288988177),(253,62126769553425),(256,247720521641435143),(257,106114751782952),(258,132503030849576),(259,1153027620231135377),(260,19647000108274715887550470),(261,8892267488468502978696),(262,106114751766568),(263,132503030833192),(264,571986635831251618216702820497),(265,125352715100252),(266,106114751537192),(267,132504104607784),(268,1085478024068079751),(275,12282388532),(276,12550823988),(277,12013690932),(278,1031441422924947508),(280,81922609545268),(281,684630166488514613),(286,1031441426146181172),(287,103366039732276),(288,64383048328712067486793780),(289,97867541938228),(290,846774597487591476),(291,103365100077108),(293,9445602263833748308143),(294,563005485335814217),(296,33853944789817235360546820),(299,104465886920854),(300,9076667379610442629286),(303,1107989974219956276),(304,563017027993190445),(308,441397847553171506),(309,32989308706842),(310,1044962122311065735),(311,68724644716614),(312,30226281761146573642842116),(313,100615448576132),(314,563017031214342189),(315,127003861860484),(321,21460573363691889757585447),(324,1044961021926613044),(326,869295344940400692),(327,115462211297415),(328,12953510066),(330,139100906020916),(331,9076667382909312073768),(332,139101174472756),(334,62127776178221),(337,14905261975772955222054),(338,1842007985279541280),(339,508942495712141344),(344,508948543697231904),(345,103914653884478),(346,135253219025043),(347,90169886793780),(350,12819292332),(351,2140070039669623111686),(355,9335137994714801250492),(358,302091223272010553594334265388),(359,15503868039),(360,9445633791772468871184),(363,139104395731104),(365,4169459592355054485536),(366,90170222338100),(369,55530505183302),(372,508962288129351685),(374,55531041890309),(375,1139540462862303419),(376,9335178527112722612397),(378,139102516781257),(383,1031444175731146949),(384,3726656680789191073833),(388,70126110207823587592184006),(394,70126110207819735408640132),(395,270246217769164845),(398,7010586989212193316962),(400,1695879),(402,71335183677888220447023154),(403,1035942826683318406),(405,1468229558985105476),(406,328801260268757017),(409,135805121904694),(412,16510525463),(415,8892267502764704342056),(416,74357055433074305999740981),(417,3342412),(418,563009882509713444),(420,4501464976128207323186),(423,414377900398346265),(424,51132458672198),(425,68723168157741),(429,37782953708079925550268453),(431,1044961022799651021),(432,8707908163813706997813),(433,594273485916183036342977020040),(434,76473450452709699157786676),(436,76473782422044333184573493),(437,14832607357),(439,131957435981998),(440,103364361871412),(442,1031448570488660053),(444,4612235519709502054408),(446,136905708314664),(449,1121531563320606913),(451,9076743884172211593241),(457,117111478329396),(460,213860649426962),(462,459411147557773380),(463,62129319837743),(465,342313707545821209),(467,4575080792545649139758),(468,34088551882759),(473,463906499438485529),(476,120960574849172),(477,35738289020960),(478,1108000964638204005),(479,1622166),(482,463921344858890311),(484,1139543212245393585),(485,4362559541),(490,563012081533165641),(491,558492538651639840),(493,2271810629665761341916591599796233),(494,16913244372),(495,16913244367),(496,33853944789819433645621292),(504,213861857525859),(506,68727060865116),(508,15503794326),(514,3726683684792017559557),(515,55529901105197),(516,8597142120531425009812),(520,127008962584742),(528,6612793470667110783476897851637785),(529,56629546967087),(530,76473450452700903064961188),(531,18777414407192454772514008457195872262),(533,8560329705973257527336),(534,1071984270166794406),(535,720660063086329990),(537,14610384289870383587374),(540,7121298999746992087065),(542,132506789404712),(543,4058747606564300242988),(544,1035896641355784247),(545,128108608430120),(548,132506789388328),(550,136904835899432),(551,128108474212392),(552,139104932995273),(553,136905372803112),(554,132506789158952),(555,136905708085288),(557,562979093499682824),(558,9150666052579047833641),(559,104465886462055),(561,563012082606710825),(565,563012081197359145),(568,14942155463918763425796),(569,37480832969660160476160058),(570,558506283889164332),(572,1085493418036633764),(573,1085494519158644788),(574,9076883578784056729640),(576,9076694401206528942132),(577,84122438541352),(578,50583239729158),(582,508963389318815791),(585,1648379043718676529),(586,9334921799941246738472),(590,67625669992521),(591,12953264264),(595,3800358072196287201305),(600,626470506219363903182328111292),(601,135247514361939),(602,4169428085301752430624),(618,62129319690278),(621,9335043396577402855492),(626,138555177173184),(627,454899300452180009),(629,136902151168178),(634,1153058410315161801),(635,2039910),(636,139104933036273),(638,136905372795073),(644,562979093835259945),(645,136903493533896),(646,454892702644117542),(648,37783064316475227085643820),(649,307042983392384702180693147692),(653,68726255427621),(654,17531453733450004876558340),(655,56628540227631),(656,4021845118365189849092),(657,3136320333084828729368),(659,9445872513900143747292),(660,135254024773833),(665,499953440211329074),(666,53881573204018),(672,16509460503),(675,59928753053728),(677,135253219000403),(678,1751930493294796804),(679,216055242866692),(680,1787951593732325385),(681,132506655170767),(682,213858904293420),(683,279805279180400003349775450137),(684,3318039),(685,9076843046387410673871),(686,68726255427661),(688,3252489),(689,3318025),(690,3350793),(691,62129789771853),(692,3219725),(693,8485831066918513311769),(695,3252503),(696,16510279859),(697,1153060608666992819),(698,3350807),(699,1819522973162725429),(700,15503892681),(701,3350811),(704,3252517),(705,1499315),(706,3350821),(707,1135023666544484406),(709,3252519),(711,15906611325),(712,3186764),(713,216057927548972),(714,217707194990636),(715,1031427681042202664),(716,222105241501740),(717,224854020571180),(721,3285297),(723,3350833),(725,342303811001647129),(727,4021804585967335866392),(729,2535578529552997117917126090424328),(730,1040435979809554582),(731,1085497268072390820),(732,7382474811),(733,450401749011308548),(734,2662693),(735,1581239),(736,3187015),(738,3252551),(739,3318087),(741,3285068),(742,3317836),(743,3244108),(744,222656742449170),(745,219907963379730),(746,378347999639683076),(747,2656650934076643311622),(748,218259904036963),(749,224307217989731),(750,216060880781411),(751,382848304423444505),(752,132505782591689),(753,59380406329385),(754,56631425687559),(755,454900949786730537),(756,2213848004917117108228),(757,2213848004917117394950),(758,68916188110876350577016884),(759,14646962521644497838084),(760,1040457421293019176),(761,117111746928692),(762,508963387641176105),(763,8412674679794329354372),(764,490930296427233324),(766,56629211357225),(767,59380540940324),(768,7010586994712637522066),(769,454896551270432809),(787,8560320698773867495464),(788,1031430429486719028),(826,74357793388417197140459718),(827,110511187443849),(828,4026982453),(829,70126183859667699789512744),(830,1035927981531652233),(831,67077793439806),(832,40133852315665),(833,34088551882774),(834,8389361724),(835,15503401092),(836,9445872508951535780027),(837,9335174030110769184968),(838,12953575596),(839,106113140965512),(840,16913170525),(841,40135865606151),(842,30829748429675369062522886),(843,9076743902314153451545),(844,8596867351469420511256),(845,130857387474983),(846,279807697290302658488111005712),(847,127007687516310),(848,8389509182),(849,125908377215129),(850,959382179619250228),(851,959370085729984564),(852,3691421732),(853,508946893758701573),(854,9445872508951536042172),(855,62129319837744),(856,41785334546476),(857,2097401),(858,17181909175),(859,117110606028852),(860,342303809927831556),(861,37783433377477283461636142),(862,110514274451588),(863,14765695124),(864,55530236583941),(865,68727664648261),(866,1044947826982305928),(867,135254024724615),(868,486445391383535689),(869,563012082741149773),(870,563012082741321801),(871,1134990675222896664),(872,495452588222111785),(873,307042983466207707272751685700),(874,62128111853600),(875,12282282134),(877,30239321432071),(878,4612235495518970953772),(879,117107988676660),(880,55529364168745),(881,35738154885152),(882,117108257235078),(883,508942495712092192),(884,127007687123079),(885,8389492796),(886,100615381196903),(887,68725651284021),(888,35737819299878),(889,35737819324454),(890,255035295092896613544600215570),(891,1108009767845453876),(892,50583239622709),(893,16711909589),(894,504464188006563886),(895,1044962120431747111),(896,76171182117838041390915780),(897,139100905914420),(898,5639163523918564240222398923743238),(899,32989040255012),(900,136902150586440),(901,127007888842902),(902,1031424929914322984),(903,1139537714687353033),(904,495452588020785193),(905,34088551882790),(906,463926291520200745),(907,1107986123714625588),(908,16711688345),(909,9076653868811292082326),(910,8389492828),(911,887265758219247657),(912,68727060938860),(913,55531511914501),(914,62128581582880),(915,360328107062009881),(916,508946894765236249),(917,896278453152981017),(918,6752071343057886617641),(919,563012080190849079),(920,130300517498972),(921,574473397570080723419498209333),(922,8255144021),(923,68725181521973),(924,1080990366620950593),(925,218254266122244),(926,50583239565348),(927,125347815563289),(928,463901001746030617),(929,3557064723),(931,1787959292192882713),(932,1646727),(933,33853944789828779494457388),(934,68725651234869),(935,463909248888660009),(936,2398355985748178935849),(937,8892375573758436868136),(938,328789163828887577),(939,46734412161056),(940,62127306489864),(941,30240126918663),(942,70126147164364328548991125),(943,8254881845),(944,4612190472168892964905),(945,1044961018638082147),(946,454910296977907782),(947,68727664771117),(949,1040457421494100008),(950,16711688316),(951,1040432129504608296),(952,138555177173057),(953,139104932995304),(954,12885172249),(955,109960827379793),(957,30240126844950),(958,139103053717710),(959,1040457422299242536),(961,328785314934104086),(962,3726571094801937383449),(963,68725651243061),(964,131945757810729),(965,8486407581554201903120),(967,16510501017),(968,68727664713788),(969,4132570628148563394604),(970,14228103261),(971,16510525590),(972,14295793812),(973,135253756313750),(974,277317913642401565425711497232),(975,46734411825169),(976,819711761392771113),(977,15503941833),(978,55531042054180),(979,12953264276),(981,40133852315653),(982,1139547611433148456),(983,60480052568102),(984,135254024306759),(985,74356685899138756767850504),(986,309521886191404934766688641068),(987,4612149944719445016620),(988,13893181593),(989,495452588557656105),(991,959382182505422900),(992,62129319755838),(993,2271904717944893080676665372516376),(996,55531511914569),(997,55312968442330208312623145),(998,13221199957),(999,13288652932),(1000,140750441906321),(1001,109412614987874),(1002,9445872513900143747260),(1003,55531981676597),(1004,117111142948916),(1005,124807187562548),(1006,124805576818740),(1007,1107986125392363572),(1008,1085494519158849702),(1009,8389042221),(1010,76473450461726245939486926),(1012,67077793251375),(1013,508950742720446496),(1014,106115556671540),(1015,120960574496820),(1016,10268180532),(1020,77380587593330983256629301),(1021,720660062750679092),(1022,508957340327223321),(1023,463901001410486308),(1024,8187682863),(1026,382851603159367684),(1027,62127306473480),(1028,139100905013300),(1029,135802303840308),(1030,68727060668448),(1031,76473450493252543580897332),(1032,1031424930250530868),(1033,1787959290313760772),(1034,581655),(1035,1080920542196195369),(1036,1044962120431878294),(1037,27381342289),(1038,4169419068205819101221),(1039,8892375584755567099944),(1041,16510574739),(1042,2751668241),(1043,67077122310191),(1044,68725651284027),(1045,3691388975),(1046,68727060881470),(1047,7084238830028674629696),(1048,959370087005102132),(1049,4575067281746565644332),(1050,4501460462632102674469),(1051,10134536324),(1052,1892484),(1053,243207025469734916),(1055,59929558425677),(1056,13490077828),(1057,1044949476249747589),(1058,74659729681894429093560372),(1059,13355499592),(1061,27381178453),(1063,8892362092100639424552),(1064,8560320698774203703348),(1065,8389492821),(1066,34088551653395),(1067,1040437629076815912),(1068,36876369830154420143587344),(1069,1031441424602669108),(1070,14094360729),(1071,116009483796532),(1072,454914145603600388),(1073,1745079),(1074,46733271146501),(1075,40134926139417),(1076,32988905971753),(1077,2029380561430840123417),(1079,1080990919531544777),(1080,139104932602039),(1082,33852284393686771224117264),(1083,100615582810164),(1084,15503868105),(1085,16711983305),(1086,119860459282631),(1087,135800693096500),(1088,62128581189649),(1089,72846303851798961427906600),(1090,22542136057861),(1091,9187437897898942849125),(1092,135254226026646),(1093,8707908163809546305621),(1094,16980582593),(1095,70124560519167615516966952),(1096,14765695172),(1097,216195324518277127),(1099,120960574963845),(1101,1071984270166999241),(1102,35738154885145),(1104,8523220017553651859496),(1105,563012082069880876),(1108,16711852167),(1109,135255434084487),(1110,9335137996365948010660),(1111,136896043286552),(1112,35738154885168),(1113,35737819324438),(1114,1135039063399170237),(1115,508967236401635369),(1116,127007083143315),(1117,132503634845736),(1119,13288808583),(1120,126455515504681),(1121,508963388110790697),(1122,125908847075529),(1123,16711983144),(1125,1108002619811504263),(1126,125908376780933),(1127,108312164221061),(1128,12281847911),(1129,14295687321),(1130,8560320664683168890965),(1131,136904567234743),(1132,1139548160517439581),(1133,84122706968609),(1134,27381309533),(1135,41785670164524),(1136,8560194579840212541480),(1139,15905824860),(1140,37936842579973),(1141,68726389481519),(1142,8892393618947298459688),(1143,46185059024914),(1144,50582434357265),(1145,37782621459499023270739972),(1146,55529028624425),(1147,55528894382085),(1148,623994323872435739229776412712),(1149,609139345632466079588280598568),(1150,40134926082070),(1151,33539064520742),(1152,7382458423),(1153,6644531285),(1154,508962288800735305),(1155,103366643712052),(1157,37480869867665102467473456),(1158,62127776063527),(1159,4575301497517712736332),(1160,563017029805154349),(1161,10256668958399333072914),(1162,574473397053909695616869638196),(1164,4027015221),(1165,16980582641),(1166,30829305680793252013326340),(1168,62129789542448),(1169,508963386433019926),(1171,56628540252207),(1172,55528894382121),(1174,87971199090823),(1178,454914145603985449),(1181,88255274473445787856863236),(1182,463904850171043881),(1183,62129319780400),(1185,563012083143622702),(1186,463901001410486280),(1187,109408991109221),(1189,14647264289761727758386),(1192,3431477239416525070382),(1195,35738289045529),(1196,30225285519868054475153412),(1198,328789163828871193),(1199,486445391383273513),(1200,463906499438485545),(1201,563012082741026871),(1202,162179173105668),(1203,224307955933232),(1204,508966688055050286),(1209,68723436593188),(1211,42336096878600),(1212,1787959290783539204),(1213,7382507579),(1214,8389091381),(1215,360328106927792153),(1216,508942496182009897),(1217,68726724976693),(1219,4612194985113765273655),(1221,62129789599789),(1222,105007723020320),(1223,563017031214809165),(1224,222105711403052),(1225,62129319690299),(1226,15503892630),(1229,4575080794195117850668),(1233,37936372719621),(1238,67077591801911),(1241,9076667379610442629270),(1242,35737685041193),(1245,9335137994714801275044),(1246,30240126869509),(1247,1085497268072390852),(1248,441397847553171511),(1249,508966136890007593),(1250,72846340961463739788607638),(1251,8388993063),(1252,10805051408),(1253,1819489987679658030),(1254,10805780496),(1255,562985691710447648),(1260,35737685041184),(1261,67077793103919),(1265,9335137974922853712048),(1271,8389304402),(1276,68723839262773),(1281,102266125295759),(1283,4575080795294830805029),(1284,40136738152465),(1289,1787969185918369801),(1290,19647295310230786880356356),(1291,136904567234614),(1292,40136536825881),(1295,1819516376227160096),(1296,2056342),(1297,574473397570423017886463475845),(1299,40134322102289),(1300,508967235126427693),(1301,29140413915141),(1302,10201079841),(1306,62127776047141),(1307,74357498236005664011919492),(1309,30240126918697),(1310,454896551404675113),(1311,1139527817539190980),(1312,463901001746030614),(1317,851278742642139177),(1318,35737282355232),(1320,14905478154053365456928),(1321,141304224686144),(1322,7121298999747462717585),(1323,4169419064357259911176),(1326,16711852230),(1327,10133643272),(1330,562985690569449504),(1335,1139543212379906212),(1336,6174711827),(1337,37480131885292371185188908),(1338,106115154460838),(1339,1622169),(1340,33249260510073836265652268),(1344,3557171245),(1346,2678860),(1347,418881500159721476),(1348,62129320009773),(1349,360328106927661061),(1350,283760315320401964),(1351,62129789829193),(1355,35737819226129),(1356,247727118711201797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2639791,get4 s2639791 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2639791 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9428984070bcd 0x14fc3fc411987a2 0x464319804b0c5a 0x128c00083cd0d22) (w 0x1f344df4119804a 0x18cc23b80710c6a 0x9418087370c76 0x18b2038c0010232)) (q (w 0x9e431d8633084a 0x1be43b082df0246 0xc0403883af0e7a 0x401284a30232) (w 0x11d425740258c5e 0xe9c14e88ff02f2 0xdfc0e986790d52 0xea4402834880e3))) (q (q (w 0xe9c28282ad127a 0xf3c1e889bd043a 0xb8403841199476 0x152038c301075e) (w 0x156038871d0e9a 0x2852038c8f50231 0x28ec15487510752 0xd5c43585228233)) (q (w 0xe9c3f18853029e 0x19e435483af0756 0x26f453881191476 0x940258070829f) (w 0x15431b40718002 0x1564de8a710232 0x1c407982ad029d 0x963178001004a)))) (q (q (q (w 0x1c624781e71241 0x3ce11b8a070471 0x260c13f860300cd 0x53e1e98199043e) (w 0xd2a0a9c5e50191 0x12ec26c849906be 0x13a43d641798982 0x264406a819e82fb)) (q (w 0x231c319812f0b9a 0x18dc0038635079e 0x28b4158419982fa 0x5f41e786370332) (w 0x221a0ccc6390c62 0x2c4319800f01b2 0x2c60038635118e 0x18da0cfc2330f2d))) (q (q (w 0x225c0be819f0162 0x13a40cc839b0d7e 0x1032058c3cd0c72 0x1dc431c417d815a) (w 0x114c0de40b18162 0x2c605886390333 0x18c20cfc2bd0e35 0xf341e886390df6)) (q (w 0x10c423b83608343 0x10ec25841b787e6 0x7a627b863883a7 0x5342cd881b116d) (w 0x122c273812f0a1a 0x285c319412f83ee 0x17d409789610c5e 0x7a431c80b10c6e))))) (q (q (q (q (w 0xc0622287728467 0xc163b984450c65 0x19b4191c4450379 0x23d43154305860a) (w 0x22421a3c53b0d6a 0xc141a386670e3e 0x18e40d080b1079a 0x1e820d0c23303d2)) (q (w 0xe94348853b0d6a 0x18e40f482330342 0x340b940b18162 0x1afa006c4e9000e) (w 0x5ce274839b0682 0x11dc0bc41a1879a 0x223431641798a4e 0x257c30f41e98162))) (q (q (w 0x1992119c61d000e 0x186a182c67307a2 0xa1c43443418d9e 0x7b60f684ac868f) (w 0x18e40f481a10d21 0x5e628381788343 0x13b4455877f001d 0xb9c54541e98736)) (q (w 0x1c64058862c85cf 0x18b2058c1a10c72 0x2241b141a18e32 0x1a34080808b0346) (w 0xfcc3bf8139001e 0x752044c215015a 0x73615781cd121a 0xb520eac48d14f1)))) (q (q (q (w 0x38c15c8257092a 0xd3613f843285ab 0xebc28a82e100cd 0x1334515825085c3) (w 0x1cd41d583af0a2a 0x1a4c06182be84a3 0xafe3c3827f11fa 0x35434781d90f4d)) (q (w 0x11fc10784bc83b3 0x64c0b0819f0942 0x1ee406a845500fa 0x1d40a2416189e2) (w 0x1d622380a908f2 0xcfa054c1f9127d 0x1ac20a2c3890626 0x250a0c9c74d07aa))) (q (q (w 0x240434e419f84fe 0x874079893c83f3 0xae452a84ea8627 0x1e1c322833f84f2) (w 0x1944338860f057e 0xcfc32442bf800e 0x195430983130df2 0xdfc41282bf1186)) (q (w 0x5340e281848627 0x121426485e4829b 0x1b34319433f8756 0x18dc3b684e906fa) (w 0x1c921afc63909ee 0x18dc1af80b10eea 0x25ec141435f8c2a 0xdfc274838686c7)))))) (q (q (q (q (q (w 0x1b6c242437d8736 0xefa1c3c6450cc6 0x54412980c10e56 0x15041d54253843a) (w 0xe1c129864111fa 0x194419f80ec84a7 0x45412988710c9a 0x174274800701e2)) (q (w 0x64a129c63706fa 0xeac2668239024a 0x45415f88c30626 0x174318882501e2) (w 0x18dc1be837f04a6 0x18e4058835f0c2a 0x13a41de41938c5e 0xfd433442538736))) (q (q (w 0xc4e150803a857f 0x13dc31b82530c65 0x236a129c639118e 0x120c1f5833f81aa) (w 0x64c058837f019e 0x1f24335435f8c72 0x2c4129835f0cca 0x1bb2129c639118e)) (q (w 0x94c317435f81b6 0x35408d803a84a7 0x24f405482a10c12 0x3c06c83c086fb) (w 0xdf61be8650870f 0x19441be835f0c79 0x13da1bec719000e 0x18ea1bec37d0bea)))) (q (q (q (w 0xdf412943898dde 0xdf631b86390326 0x1ddc08d8063085d 0x258431f80db0d5e) (w 0x7dc003865b019e 0xdf432e87190c96 0x64e31c819304a6 0x1922129c4e908ad)) (q (w 0x1df40b9437d89d6 0x5ce1cd84e90a52 0xe5e31c82530325 0x29021d0c74109ed) (w 0x119c4cd43398672 0xab41578233147a 0x13ec49e84f50d32 0x187c30b86250a7a))) (q (q (w 0x18e427480070742 0xe5c0c983290c6e 0x1c19c86348467 0x24d4334433989d2) (w 0xef6003844b0743 0xbdc00788230695 0x1454230841305fa 0x48c26f85290d8e)) (q (w 0x140427486a90e66 0x1c33183a1077a 0x18e405883390e82 0xbde11983970326) (w 0xce62e6881b0d95 0x249c15685990b36 0xbdc30f893d0a12 0x87431b8639000e))))) (q (q (q (q (w 0xafa119c233072e 0x1914438867110f6 0x193a15fc0070ca2 0xbde336864310e2) (w 0xcea19bc33714b9 0x5c17d8337128e 0xa3c27d800d001e 0x18dc27481730c92)) (q (w 0x3643d82f70736 0x193200bc9350c81 0x15c41be428f926a 0x13a400b828f10e2) (w 0xafc006887b05ee 0x21ec109400d8c6e 0x2c4119800d0c6e 0x361cb81930c72))) (q (q (w 0x7dc4b089570c3d 0x24f433742338552 0x8ce00382a90466 0x19243218173002d) (w 0x117a00bc6ef10f6 0x122c29c82a10916 0x122c261831c82e7 0x5cc0fb82cb0542)) (q (w 0x5c27b80e3145a 0xe5c05886370466 0x3600686390326 0x18f406d86ed0c6d) (w 0x22bc43d864f102e 0x5e38c825301ce 0x94c27b88d70f41 0x18e40c9800d002e)))) (q (q (q (w 0x2584097864282e7 0x5c12984f706be 0x18e40c9800d02e6 0x18e40cc800d8c6e) (w 0x63433e8194802f 0x18542518056825f 0x13dc00b800d0c66 0x15e0068639088a)) (q (w 0x111400b81770c55 0x13f402b800d0c72 0x5e3168639001a 0x15e31c891b0019) (w 0x5c02b80b10711 0xca4384862c802f 0x5c31c800d0946 0x5ce228863a80af))) (q (q (w 0x5c05880570dde 0xe2200bc639001a 0x5c0d084e909f2 0x360588639001a) (w 0x10a200bc3f302f9 0x15e1f98169015a 0x266a058c1691389 0xae401c4177853a)) (q (w 0x834243403981a6 0x1882069c195081a 0x19e20bec6530e32 0xdfc36586bb033e) (w 0x17aa0c9c501124e 0xdfc461850104ea 0x82c0ba419f861a 0x5e42934175831e))))))) (q (q (q (q (q (q (w 0x63e3a186f482f3 0x181402280dd0111 0x201c0f482cf1392 0xfcc20782df017e) (w 0x18dc3168635015a 0x2562044c39b0652 0x23bc1ad41a1855e 0x87434286eb07a6)) (q (w 0x27c0d0420b8e0e 0x4320d0c5570d56 0x374080811f1406 0x1a3405f81e90c22) (w 0xfcc207813905be 0x6843378653015a 0x87411c81ad0246 0xa740d08238817f))) (q (q (w 0x2fc339810186fe 0x174c26740bf843a 0x67447985d90006 0x140406683530b2a) (w 0x2fc13f83a5043a 0x2fc080866a817f 0x57447f40bf843a 0x153c14585890336)) (q (w 0x72c2a680c30b52 0x1a542f74101835a 0x9fc066834d021b 0x23dc0d681010a02) (w 0x4e610e86930472 0x4342ca40bf817e 0x8740e781cc821b 0x16641e985cc8343)))) (q (q (q (w 0x18520e6c27f07ea 0x205fc679017e 0x1a5205fc0bf0652 0x1bcc0e8882b0752) (w 0xa0413d81150552 0x109a0e7c1150dc6 0xb437981a10752 0x73c310837f0552)) (q (w 0x27c0bb402d817e 0x87428f819306fe 0x2fe13785cc813f 0x5de40989770b9d) (w 0xecc33c809f0c6d 0x87428f83a6813f 0x28a20c9c48b1202 0x27c01641cf8352))) (q (q (w 0xbc064402d8c2a 0x88450980ed065e 0x27e2b7837f046e 0x16520f4c1fd12cd) (w 0x7f4257409f813e 0xcac41d83ff0d02 0x153c2e1859f06fe 0xfc41cc84ce841b)) (q (w 0x27a119c1330afe 0x1d7c3f4409f9232 0x15a137c37f013e 0x18d4319862b09de) (w 0x15c233840280af 0x122451a82350996 0x8d61bf826f1316 0x4cc18885c10afd))))) (q (q (q (q (w 0x1c941eb805306a2 0x201a137c37f01e2 0xcaa13ac053002a 0x17042d0811303d2) (w 0x15fc2c2858104de 0xe941198133000a 0x123c1bf83290002 0x17220f4c23904ea)) (q (w 0x12bc18881fd0b4e 0x289c1eb846505c6 0x4fe247837f027e 0x3b440380a31069) (w 0x7f440e832a8467 0x17342e785a50b8a 0x8cc07480a5120a 0xdfc106813f0226))) (q (q (w 0x29611c8275091e 0x4fe024802f065d 0x99413380a503d1 0x8d414e899b0a0a) (w 0x296247837f027e 0xd342e286dd0655 0x123c052850104fe 0x2961bf8235053a)) (q (w 0xd5c2bf85c10655 0xe7209fc4750266 0x9d409f856707fe 0x266c3f484c70472) (w 0x16e4547837f053a 0x1a843f4812c827f 0x2942dc813f0a02 0x2961bf8235053a)))) (q (q (q (w 0x18da09fc0e310ad 0xcaa052c02d014a 0x287c15885c706aa 0x18dc08a837f0ffa) (w 0x12419740a5814a 0xe7c04f41e9861a 0x27e1bf848b1316 0x16e44cd812d1059)) (q (w 0x122c1cf898b013e 0xac204fc63706fe 0x122c3fe8a8f06b2 0x29404f8637022a) (w 0x1e0a016c615005a 0x81a04fc05d02ee 0x1f44149829b0d1a 0xe6c52f83c6814b))) (q (q (w 0x1741f280550c62 0x1aac04f87290616 0x18ac016863509da 0x5de012863080ab) (w 0xa6c1084207801a 0x181415c80e30b6a 0x219c089810f0c6a 0x15602a802d0c76)) (q (w 0x11ac1bc897d0d61 0x1741bf80550a02 0x156316802d00e2 0x1c610e8a2b013d) (w 0xb450c80550c6d 0x87c2dc860280ab 0x262c1ab86b108ea 0x230c403848b151e)))))) (q (q (q (q (q (w 0x67a106c05d06fe 0x6ac416812d04c6 0x11ac46187290e82 0xb402a820d06fe) (w 0x1eaa016c6150c6e 0xcca02ac0030192 0x30c08c419f89da 0x218c31541199166)) (q (w 0x1a4c143810c841b 0x4fc31542118cf2 0x25f428e413f8c6a 0x8d610e8a2b0467) (w 0x3c402480530bd1 0x2a040d7823a84c7 0x107a0d7c48b039e 0x132c10f841d0506))) (q (q (w 0x4ca0e7c08f046e 0x108c096405580aa 0x4ce4be882d0fc6 0x8d2132c2cf001d) (w 0x1e4c35042359476 0x44c0784267825a 0xe043d9426f80b2 0xe6c27682838226)) (q (w 0x14fc052428f80b2 0x18d414786050c76 0x77c31640a5805a 0xca4000800d014a) (w 0x13840b740a58c56 0x207c0c6801904da 0x660b4843d042e 0x83c058416f8c5a)))) (q (q (q (w 0x20ec3a181231106 0x11402480530182 0x10f412480f101d6 0xb431a816f022a) (w 0xc2c3f040a5814a 0xb7c0c1832d0292 0x11dc53789bf0246 0x23d432740b180ba)) (q (w 0x1c450c810f05ae 0x1c6052802d0c56 0x1e1402e888501dd 0x1f42077c12b0e86) (w 0x14fc3028a751496 0x52407781130eea 0xb405886330f0a 0xb405880710492))) (q (q (w 0x1c631d8635014a 0x133c2e980030421 0x9fc1a6819d0bb2 0x3341a9821d0cf2) (w 0x4e410540a58a02 0xe9405240ef8186 0x1a5401880be814b 0x1a0c3bd82ad0aee)) (q (w 0xd4c1d280a501de 0x428080cd014e 0x1baa018c0710652 0x18aa052c28708de) (w 0x5bc31a40318062 0x1c401680310356 0x17422d82348063 0x29e01880710c56))))) (q (q (q (q (w 0x140440089c70309 0x99c0a7874c817f 0x17405f845b0356 0x128c01880a70492) (w 0x18aa018c071005a 0x164141407193f2 0x1df40bc84a080b3 0x11dc25d84c106da)) (q (w 0x17544e040a78892 0x8dc36080ef90aa 0x56410e83a701e6 0x14fc053863307de) (w 0x87428f84150c76 0x43168217074a 0x29e018802d0652 0x85c29f82d50c55))) (q (q (w 0x29c316802d0c76 0x4e613f8678814f 0x23cc1f7824d0f6d 0x87428f83530f56) (w 0xfa41f0871c829f 0x23a447b833106ee 0x1d1c0a7881301d2 0xd4c10e851f0b2a)) (q (w 0x7a402a40e98272 0x173438e837708da 0x15642c086a10216 0x25f42cc8595025a) (w 0x54c07640558fc6 0x16642ca85591426 0x1d0c11c84cb104e 0x8dc13c82d28217)))) (q (q (q (w 0x209c35084cb0542 0x272408580550922 0x128c07482170a02 0x1f8c4be826f005a) (w 0x15631680a70062 0xfbc3d7853312ad 0x16042cf893b03fe 0x29e2ca859302b6)) (q (w 0x3a60e282ab12ad 0x9ec11080a3014d 0xecc08882631076 0x14c02489d901d6) (w 0x154074811501e2 0x12601684a30062 0x87c0e28a811335 0x4a4515895d0476))) (q (q (w 0x9a2029c867022a 0x494047899b082e 0x8843a180a3046e 0x1d0407680531076) (w 0x219c08a805d029a 0x106c3504053861a 0xd1c43a812d030a 0x5343a0805312fa)) (q (w 0x219c08a826f00ba 0x14c1f3872680a7 0xc401684a310ce 0x1aa2016c6150092) (w 0x22c2018c679035a 0x26ca024c281062e 0x14e27880df045e 0x143202ac5530fc9)))))))) (q (q (q (q (q (q (q (w 0x29e2808801138e 0x1a7425488dd1101 0x42e244805681bf 0xdec4cd867901be) (w 0x270206fc59b0d62 0xf942ee83af0ba2 0x2a6447485890b1a 0x1c4c1d4891d02ba)) (q (w 0x446156867910aa 0x44448c810b011d 0xdec23a40df81be 0x123c41581a10956) (w 0x18ac2f886328253 0x4a431a805706de 0x15e06f81c30946 0x23dc07983a90201))) (q (q (w 0x37e10e86a90cf2 0x4a64b4881b095d 0x10040fe83551101 0x166c35889690252) (w 0x8dc26585930b3e 0x1f5c26741299336 0x3241c280a307ae 0x3ac078802700c2)) (q (w 0x184076414f91ee 0x133c2e980050146 0xffc1fd83af000b 0xf941f381fd095e) (w 0x15bc2ce814f0226 0x173c2c885cb0ac2 0x226a076c23911ee 0xfb4450863f0886)))) (q (q (q (w 0xfac02283550802 0xff4002404581e2 0x158c03f835d05d6 0x167c2d285a30ad2) (w 0x11408983e503fa 0xdec23284af03c6 0x8e431a812301da 0x4a410f850511ee)) (q (w 0xb4244805701be 0x8dc10f8128800b 0x1602b8005011e 0x116075802701e1) (w 0x7b203fc4430859 0xc06440ed870a 0x16b414582368253 0x66c4ed85cd098e))) (q (q (w 0x132c1f38404829f 0x114030415391ee 0x173c1f3856101e2 0x71c256815302b7) (w 0x123c0768567029e 0x160168057000a 0x3ac07880450e09 0xdec2a384a880af)) (q (w 0x18aa085c10b0562 0x1fc317415382d2 0x1fe244863502a6 0x42c03f85670561) (w 0x14006811503be 0x4441d34005805a 0x4c4319407f81be 0x29bc03f875b0202))))) (q (q (q (q (w 0x87435486790246 0x30437f871281bf 0x197c0e582af0632 0x37c33c86a900fe) (w 0x18b203fc43d043a 0x1fc06fc62b0212 0x6432441018c6e 0x18d403f81010caa)) (q (w 0x66002802d0c6e 0x1fe0b480e31031 0x19bc32384430632 0x74c1e341018cba) (w 0x29c411b83cd04f2 0x4c060883b0442 0x18c407880eb008a 0x1922009c3190af2))) (q (q (w 0x18bc18c801300fe 0x40431a843d033e 0xb4006811503be 0xeba002c019000a) (w 0x7044748a9907ca 0x193408486408027 0x1fe016862e8033 0x18b2080c0310009)) (q (w 0x964316410b827e 0x18ac0b4842b09c2 0xc6422184ed034a 0x4544ec41118c6a) (w 0x404002807f0222 0x960128656800b 0x40610e8a2b0231 0x446208814910d5)))) (q (q (q (w 0x304061854b01a1 0x8dc08886610396 0xb447a86a90db6 0x874515831909da) (w 0x1fc00286350af2 0x29ca061c0050202 0x24d4068c23b043e 0x21bc319812b1252)) (q (w 0x38c15c811f0116 0x209425186310c0a 0x18ac316802d0212 0x14d44ab41018af2) (w 0x28c494817f0bb6 0x9c10482210e86 0x45415280eb01e2 0x18d403f80050202))) (q (q (w 0x1444b240278186 0x7c40c3815f1126 0x193a080c125032e 0x178c084c6430212) (w 0x640db823b0362 0x1d0c2bc81010c6e 0x18d403f89b5024a 0x9c0618005005a)) (q (w 0x34439e40058c76 0x3cc07740278472 0x4c410e8679074e 0x147c1f781590d52) (w 0xfc1d28633043a 0x83431781930c6e 0x218203fc02d000a 0x133c31982ed150e)))))) (q (q (q (q (q (w 0x23fc1d482c70832 0x3cc13c808f0a0a 0x8dc3168031074e 0x1410e851f0c62) (w 0x18bc03f81930c6e 0x73a018c005005a 0xc3a03fc48b035e 0x53c5428423005e)) (q (w 0x6bc03f839f06f6 0x2362017c005005a 0x136411b832504f2 0x9e4432407f86c2) (w 0xd541e685bb0a5a 0x1fc26683ad0756 0x42423b836109b2 0xbc06f40c38c6e))) (q (q (w 0x832017c031005a 0xc6002802f0e82 0x18c2012c0250019 0x242c11b40d18062) (w 0x1b5407884cb02fe 0x37e095848b096a 0x79c1cf837b1215 0x1be2047c48b011e)) (q (w 0x4ac06f808f07ca 0xbc06881af004e 0x422013c02d000a 0x23e31b80c3088e) (w 0x8ec175821f08e5 0x4ac38a89290bc6 0x940138019011e 0x1401780310e82)))) (q (q (q (w 0x108449d4019805a 0x15c064804d0442 0x15642e385810b16 0x1142cc85950ac6) (w 0xf2c4ec80eb01e2 0x641d980e9022a 0xb6a013c02d000a 0x1fa017c1f70916)) (q (w 0x111c23b804504e2 0xb431886370c66 0x63c095820d004a 0x454442802d005e) (w 0x9c00c800512c2 0x66154843e800b 0x1dea002c0050c75 0x43411988130052))) (q (q (w 0x9633c834d12fa 0xc47b85d31295 0x25f41a6819d004a 0x33433c821d0fc6) (w 0x73400940258a02 0x33433c87e3004a 0x1f8c01285110a02 0x1c72009c005005a)) (q (w 0x9635081c91146 0x114075856f0251 0x3b41f385cf02b6 0x4b424787e9131e) (w 0x1f8c4be8501004a 0x6ac009810a804f 0x1841194013800a 0x147c1f788f702b2))))) (q (q (q (q (w 0x5d2014c353043a 0x85c03d82190722 0x18cc01f864d0c1a 0x18dc28884550052) (w 0xce4091810f0226 0x1664354855f0e8e 0x10542aa85950b36 0xd4c10e851f0492)) (q (w 0x9c014c62f0272 0x95c3e98888804f 0x38c27882b907de 0xfc315862d0c66) (w 0x18bc01480270c6e 0xa601680050026 0x214c1a2851b0f69 0x1f8c01386310f2a))) (q (q (w 0xa40028501005a 0x4e00281ab0026 0x1aa4119817b10d5 0x9e3f189bd1476) (w 0x1d0c2d985510699 0x18cc09580a70dc2 0x6ac31b803f104a 0x4cc1a4402992fa)) (q (w 0x3ac18782210146 0x173c1f385c50e76 0x1fa40288047131e 0x9409680bf091e) (w 0x1404231897d0fc6 0x9c0d58029005f 0x1c542fc85fe8053 0x29c052897304ce)))) (q (q (q (w 0x1f8c12840318256 0x6ac018863107a2 0x4c01481ab005e 0x4c0138005005a) (w 0x1854016862f000a 0x21f419087ce800b 0xedc1ec877d05f6 0x19d2009c39b0d7e)) (q (w 0x20e426f88430ab6 0x9e18c84ed10f2 0x1eea014c0490031 0x1e3a016ca41102a) (w 0x14017c4ed0736 0xc243d185e08063 0xc643b5807d0d8a 0xc40008443000a))) (q (q (w 0xc40008443004e 0x11603e849e804f 0x11e06a87b90f35 0x2732028c0710c59) (w 0xed407a83cd11e2 0xc8451f4057800a 0x15c05b86e5060e 0x15e002839b0652)) (q (w 0x133c02b85310051 0x120c49d83f707de 0x244c04e80030146 0x272c2ca85590b02) (w 0x18ec1b486350a3e 0x30411b8a2104f6 0x87415480491166 0x18b400280e70736))))))) (q (q (q (q (q (q (w 0xe3158051004e 0x18c408189510cf1 0x87400280e70a3e 0x9c00186350552) (w 0x12001c62d0c56 0x7640004029808a 0xe00280030052 0x11c31b838d02c1)) (q (w 0x13c4013863506be 0x2013c003000a 0x9c002800311a6 0x18b44b086348003) (w 0xfe4001c0010c56 0xa013c00501aa 0x9c00681770062 0xc46980048007))) (q (q (w 0x9e42e8004801b 0xe54318804b0755 0x340008003004e 0xb400040038c5a) (w 0x3631b86350916 0x9e34180c107f1 0x18ca009c2f50025 0x127a014c00111ea)) (q (w 0x288c1df81bf066a 0x1d4223804709a6 0xc08e80d50002 0xa63158029000a) (w 0x36014800d0c55 0x28ec01389ef01e5 0x410e88f50cc2 0xc1ca870b0582)))) (q (q (q (w 0x1a7c33b86c5086a 0x11c18c88b901aa 0x34315800509da 0x340908038801b) (w 0x1406a811d0f72 0xc4c49e400d8006 0xa60068206804f 0x354000800d004d)) (q (w 0x18d40018005023a 0xa4002802f0c56 0xa4411786008003 0xc15c80db023a) (w 0x22b2000c001000a 0x409e84490fba 0x162fe86348007 0xc316800d8c56))) (q (q (w 0xf6407d80b900aa 0xe000863b0fde 0x4f401b887f070d 0x8b41cd86a30172) (w 0xad400740278002 0xa627686e9063e 0x304388810f0625 0xdfc491848b07d6)) (q (w 0x18f432586530ca2 0x3ec3f783cd001a 0x122c368400d8002 0x1a8c001800c805b) (w 0x1fbc3be8029004e 0x41cd822d0c76 0xe00080b910ee 0x18bc31b85f50c69))))) (q (q (q (q (w 0x7bc0d9854e801b 0x28406387c30ada 0x1bc412a830d0446 0x1b440a8874f0922) (w 0x437b40278552 0x11f442782ff0346 0x13b41f9847b0aa6 0x264c41940298002)) (q (w 0x4154889d03be 0x10d438080aa805f 0xc600083f305f2 0xde36f82b7001d) (w 0x22d406986b7146d 0x5c3bf862706ce 0x4f427683f3015a 0x1b419e40398002))) (q (q (w 0xbe411e844f0636 0x14fc00d40458002 0x12600186148037 0x12e07286df0e19) (w 0x18ba028c3b10489 0x1442964055808a 0x28b416440518002 0x14413c88090552)) (q (w 0x112445684d909c2 0x409e847711da 0x55c017863680a3 0x4540ef89570776) (w 0x18ec00180510552 0xdfc0fc40578092 0x22431b848b0a3e 0x8fc405821b00b2)))) (q (q (q (w 0xe6c09e862d0532 0x18ec00180510002 0x14602b804900aa 0x18ac025c0010095) (w 0xc843be405180a2 0x18ba02ac8c5047a 0x402a4057807e 0x18635c892280ab)) (q (w 0x1b61cd830304c9 0x20da02ac0550c5d 0x18ea038c08b059e 0x48c2b5405580aa) (w 0x1f542b984d9012a 0x18b429f82990d5a 0x1d600084771432 0x14402a8a190091))) (q (q (w 0x12fc1c5860680f7 0x5040d184990496 0x13643be8059012a 0x1f542b9852f09a2) (w 0x14fc1e482990d12 0x1fe00084770736 0x1d403f807b0c59 0x15402880490162)) (q (w 0x1e240e840758c76 0xd5c030407b822a 0x122c4038275151e 0x1fe02e84a70c6e) (w 0x50c06081070489 0xee43be80710116 0xf1a038c0010736 0x10c34680710136)))))) (q (q (q (q (q (w 0x201c08f830b05be 0x16431b86050e52 0x1fc31a84ed07e6 0xe6c03d862d1012) (w 0x18da021c00100ba 0x18ac27880598d2e 0x18ec03a80430736 0x10e02880550092)) (q (w 0x1b419680dd0f61 0x126276839b05be 0xe6c05980bb04c9 0x400d40518002) (w 0x112c465833c8037 0x13a417c823d0636 0x231c31c40558002 0x1d605d88cc80e3))) (q (q (w 0x187a038c04300e1 0xc0431080070bea 0x188c30b80550c32 0x1c431d80430006) (w 0x10e02186388007 0x196c46886e70c7d 0x154003864b0cba 0x13a43ba80590602)) (q (w 0xc02183010736 0x10a001c0710c76 0xe31d8003111a 0x10e00082950d11) (w 0x414c880b0375 0x62c01e80f880ab 0xc0c0da800f00d2 0xb743df8229053e)))) (q (q (q (w 0x2e4123885f0486 0x409e80030a1e 0x3ec30a403d8c2a 0xf6000803d00b3) (w 0x273449686a7001d 0x2e434281f504f2 0x1c6000839b0d4a 0x32c25c8995064d)) (q (w 0x11844e68409125a 0x1c740fa80710912 0x8b435180b90d42 0x4001839b0d4a) (w 0x72433740718552 0x1a1413e86870bfa 0x8b415486a10e3a 0x4001839b0d4a))) (q (q (w 0x143c2a2803d00e2 0xa8407b40718006 0x20e401d83bf0ca2 0x282406586090236) (w 0x20bc3ec822d05be 0xf41d283f700e2 0xee30a80010d46 0xec01ec00100b1)) (q (w 0x5c0b5840e8077 0x4f4001850f015a 0x273c42c40178002 0x255c08a8261022e) (w 0x197202cc5010552 0x1c82038c057008a 0x122c15682af1286 0x192a03dc003105a))))) (q (q (q (q (w 0x11432d81df0072 0x128c03d80030a1e 0x1a9c036404580e2 0xc02c862c80e3) (w 0x2cc121407b8076 0x58c01b407f8456 0x85c144818d025e 0x4f4124844900f6)) (q (w 0xde20a86370002 0xa601b80290c69 0x19bc0ef80390ca5 0xec001850f0052) (w 0x9bc34e4029806e 0x20b424582a9055a 0xde280837f0fd2 0x2b400b80710c4d))) (q (q (w 0x4f401b863507e6 0x11400084a30006 0x1d200bc03b0052 0x5c31c40298002) (w 0xde000807e802f 0x1d3c52680810bad 0x80453288670cb6 0x293404082cc8073)) (q (w 0x105453280458a02 0x18dc001803f0072 0x14643a585168073 0xb1412784c70446) (w 0x25140d381e50586 0x18d402e8151094e 0x52c3aa40718c5e 0x98413e82c50f26)))) (q (q (q (w 0x1404154816d135a 0xfc03884150c5e 0xe431b800307ee 0xfe22080028073) (w 0xc6001850f0061 0x1b43cc82cf0461 0x257409180370736 0x7dc01f80310c5e)) (q (w 0x5c1d280390946 0x18da018c0010076 0x69c3ce403780ae 0x5442538945029a) (w 0x16f4179403980ba 0x25fc00a86c3026a 0x129c4a280390122 0x4280805d02a2))) (q (q (w 0xc01b88670c6a 0xee200ac3f7074a 0x12402889bf0b1e 0x18dc01b80150006) (w 0x18bc3a4823c802b 0xa441c40378002 0x129c13a80608073 0x1c843b1841e807f)) (q (w 0x544253848b0246 0x117400180150c6a 0x5401b83290946 0xe401d80170062) (w 0xdac01040158c56 0x5430a80011062 0x1bc43340178006 0x20342e640218002))))))))) (q (q (q (q (q (q (q (w 0x7dc39687cb1322 0x4001806f0c6e 0x18b41c980bc8007 0x15c00180010c5e) (w 0x216c13940038096 0x18b4314828d00a6 0xc0108001044e 0xe00b80150096)) (q (w 0xe6c45488370781 0xe001802909d2 0x185200ac8d50e39 0x814447800f015e) (w 0x1f7438182950046 0x11dc45688ed0fb6 0x5e0008449027a 0x6541a581051175))) (q (q (w 0x4f40a2807d08f2 0xf1a010c0010892 0x8a4121875d09be 0x3640ca80411176) (w 0x4f442288fb00d2 0xc1ee80210892 0x1cc33d40238002 0x23ec0118029801e)) (q (w 0xb741ee8021108a 0x4224813d0006 0x186c1a080148043 0x112409e80030042) (w 0x5e00080170c76 0x1f40148041117d 0x4f416e876b089e 0x241c0d140218002)))) (q (q (q (w 0x6440dc81630e06 0x8e0008069032a 0x2d40c881650e05 0x8c007802900e6) (w 0x243a011c00105ba 0xdfc245867f093a 0xaa431786370c6a 0xc1fb86310c56)) (q (w 0x18ec0108023015a 0xb0400b8549027a 0x1cbc18240238002 0xa628786850b0e) (w 0x8c28788f90e71 0x400b80210006 0x214413b40178c2a 0x422383f31172))) (q (q (w 0x5622380148043 0x5409187ff0c69 0x195c0138662802b 0x23ac48887c28047) (w 0xf4441485010da2 0xc251863b0046 0x1c7414285ae8063 0x8c1e8803102da)) (q (w 0x8e001863b0946 0x1140eb83e511cd 0xaa44d682610912 0x105425180030a02) (w 0x8e31d80230002 0x198c3a7830b14ed 0x31c2ba85c88063 0x105c11285e5061e))))) (q (q (q (q (w 0x9c3a786f104aa 0x9e15481510da2 0xe625180378c6a 0x5201dc2ef0345) (w 0xfdc31d83d1003a 0xc01080310946 0x1af406c83c2802b 0x134c26f82fd001e)) (q (w 0x416e81811376 0x2a5c065878a803b 0x5400e81430bfa 0x5631580010042) (w 0x16dc01c401d8046 0x1c0c01d402188ee 0xdc06b880f092e 0x7423b80210282))) (q (q (w 0x400a80030946 0x5630a80170c56 0x5c07e81dd0009 0x20a40e44005802a) (w 0x761e8871d0d42 0x199418282e10cb9 0xa4130827d004a 0x18ec1fb82a90a02)) (q (w 0xc31840218006 0x13c1e685ae8047 0x961bf89c3053a 0x18dc0fb89810596) (w 0x842a480230c5e 0xb0400b80050552 0x1fc2002c62b002a 0x185400280158002)))) (q (q (q (w 0x122c1f1890e800b 0x544481841e802f 0x54424940218916 0x74409382a31202) (w 0x7fa014c5fb022a 0x3c40ae804d0916 0x17342c5873b0b4a 0x20cc48088ff0b9e)) (q (w 0x40d483d1079e 0xde1a783ea8063 0x215441580c50062 0xaa40e880eb0592) (w 0xe60118031822a 0x4540e881f70051 0xe4100888508e2 0xa6002862b022a))) (q (q (w 0x1ab201cc0030d21 0xf3401c880914a6 0x19a01cc0010052 0x14043b3871d107e) (w 0x8c25183f70c76 0xa4316403b8072 0x43c15d82d88083 0xdc000853f0532)) (q (w 0x14fc0a080430346 0xec02083650792 0xc00280230072 0x1f6c1ba40398002) (w 0x1e4413c8001027a 0xee011863b0a02 0x173c1d789a30e75 0x55431b8469094a)))))) (q (q (q (q (q (w 0x1d9c54688550d42 0x1e5428086850e3a 0x8c01c80290c76 0x401d8003000a) (w 0x62c01983c08077 0xce000813d02c6 0x1dc34684390c5d 0x68c1018033001e)) (q (w 0x138c115822905e2 0x18b411f880b09ba 0x409e83cd1012 0x18dc25986348067) (w 0xeac16f8627015a 0xa6440587db075e 0x409e80330c5a 0x24c244890e8067))) (q (q (w 0xf9404f404187ee 0x16aa021c37f05ce 0x5c31a804107d2 0xf3c31b80430c5e) (w 0x5c200bc50f07ee 0x126c4288097006a 0x1c3c21a837306da 0xfcc049886f0822)) (q (w 0x4010862f0c6a 0x122434d81348043 0xfc48785810c6a 0x177c17385cf0616) (w 0x8402e837f0eb2 0x143c1fb86051392 0xcc00b86371102 0xa401c80230076)))) (q (q (q (w 0x163158001000a 0x140409e87311115 0xa1402d40178002 0x5f2010c1150dc6) (w 0x18ec003891b001a 0xa6002887b118e 0x12019c87b0009 0x1dc40be40358646)) (q (w 0x14014850f006a 0xd60b980048053 0x18ea01cc915048d 0x1401a80030d16) (w 0x11141e88016806b 0xd431680210046 0x14014844509fa 0xe200bc6370c56))) (q (q (w 0x231a010c0010006 0x128c003887b001a 0x82006c005002e 0x86000813d089a) (w 0x5630a800d0029 0x1a14014c0010fd9 0x9e431680550d22 0xc226813d0042)) (q (w 0x1400680330002 0xce07f826a8043 0x432f853d05a1 0x1b2c4c384a8806b) (w 0x181201cc48b06fe 0x1fb4054853d0fa2 0x41e8862f0d22 0xd41e287288077))))) (q (q (q (q (w 0xc316803b1102 0x18ba001c02310f6 0xc28085390072 0x1c31a887b0916) (w 0x5400b80050042 0x91a001c62b001a 0x405940058002 0x5600080ba801b)) (q (w 0xa6200bc0010455 0x404640218002 0xd600087168047 0x1f6201cc00103b5) (w 0x4381403b8002 0x10600087de807f 0x1cfa021c0011065 0x40a340458002))) (q (q (w 0x12e00085ec8093 0x1fea027c0010725 0x440840518002 0x156000806a80a7) (w 0x1ada02bc0011519 0x4005405b8002 0x17600084808017 0x782030c0010461)) (q (w 0x405c40678002 0x1ae000815480d3 0xdc2036c0010279 0x409d40718002) (w 0x1be000806e80e7 0xb7203ac001026d 0x40c440778002 0x1fe000859680f7)))) (q (q (q (w 0x59a040c0010169 0x43a940898002 0x23600082408117 0xa5a047c00101c9) (w 0x42f940918002 0x256000876e8127 0x1352000c00104bd 0x25e24587c106c6)) (q (w 0x3ac060898d04b5 0x1bc03f82790b06 0x1dc007409b8006 0x1854001806d00a6) (w 0x18b2029c003011e 0xc03f84f10122 0x13c404d805280db 0xefa029c06d0006))) (q (q (w 0x104460405d80ba 0x14c27880e30dae 0x2102001c0030016 0x2e009800d009e) (w 0x17dc02384d70095 0xec04980d5119e 0x1854001839b00d2 0x10ec03c86c4801b)) (q (w 0x4e27680470632 0x18ea01dc00d0c61 0x2c001804500b2 0x197c1ed80f08083) (w 0x215441581a900b2 0x45402289570592 0x2702023c0030552 0x10c1f7808511de))))))) (q (q (q (q (q (q (w 0x20ac0ef86330c5e 0x22740e883bb10aa 0xc1548115008a 0x18ac02080470a1e) (w 0x18b4318803b0c72 0x16c024800e8077 0xec43186308083 0x122c0f980188077)) (q (w 0xaa40ef82a712ae 0x18ac0018115008a 0xbc4b181de8033 0x1fac0f981eb0c56) (w 0x11408a801906fe 0x18e4001803b001a 0x218c006c62d0c62 0x198c0fb80948033))) (q (q (w 0xa8403784d50596 0x36c12e81490002 0x198a000c4f10b06 0xa840a4816909aa) (w 0x114071825b04ba 0x6432680010c36 0x342c1803b09e2 0x1c418a40018006)) (q (w 0x1154001807d0102 0x10c37e8900801b 0xbe00186328033 0x3602a82b30019) (w 0x1d5c41586d30031 0xaa416582c90776 0xf943e4401985ca 0x3400cc62f0032)))) (q (q (q (w 0x3615483a5005e 0xf4448885af0a29 0x4006803b8a02 0x3631586150c6e) (w 0x4e30280130c69 0x2a5c0098019005d 0x9c01d86150c6e 0x36315800d0002)) (q (w 0x159402f80110f49 0x1d94403884b0056 0xdfc31982e50f92 0x7ec4e680550c5e) (w 0xefa008c0030552 0x4e06a8329108e 0x6600180250cb1 0x270c3b2802b0a41))) (q (q (w 0x18bc1bf8a5705d2 0xb2c31d80130032 0x7dc4c0802d003a 0x3425185490022) (w 0x18ac30a80010552 0x114018862a801b 0x18b4000800d0006 0x173c035873a801b)) (q (w 0x1a142ae876700ae 0x2152008c7230a02 0x1a143b3801100ae 0xf941d140118a02) (w 0x17401a4013879e 0x38c30a84f10033 0x2243488036803b 0x114071825b057a))))) (q (q (q (q (w 0x13c42c183a5003a 0xc006806f0002 0x85c4f140018c5a 0x1d4346400d8042) (w 0x6e00d800d003b 0x3c002c0730009 0x23c0488040804b 0x18ea013c58309e2)) (q (w 0x1d4097400b8016 0x1164015c2bb0d1a 0x181410a80e105a6 0x18bc160826f1392) (w 0x184012402d8006 0x16c31d801b005a 0x1200dc0270052 0x6a002c00f002a))) (q (q (w 0x18c4000803d0016 0x3c00b808c8017 0x1404027874900c2 0x22c04140158736) (w 0x150c04c84b7071e 0x8540438065003e 0x9bc4e4860500ce 0x92004c2c10012)) (q (w 0x2154019401780b6 0xd0c46f86b10af6 0x1bac0e183d308de 0x5c13c80390a32) (w 0x54317800900c2 0x9c28086330c56 0x2c31880030a1e 0x12004c001007a)))) (q (q (q (w 0x11401e400580b6 0x185200ac0010017 0x540044017808a 0x115401540098006) (w 0xb4a006c217001a 0x5610a88e1003a 0x4200dc03d0001 0x24040ea401187a2)) (q (w 0x18ca00ec48b1512 0xc160863b0022 0x18d41f7801c8023 0x9240068637005e) (w 0x1344bc400d8652 0x44c3cf85cf01e2 0x18144e48014803b 0x3422182c1003a))) (q (q (w 0x6c00080110042 0x4c3e4400d8012 0x6c006802f0c5e 0x16fc31540098012) (w 0x2a004c0010012 0x600480010006 0x8a004c2e509b5 0x664000400b857a)) (q (w 0x12006c00109ca 0x1acc45486fb0a4a 0x19fa002c001001a 0x14e2008c52d09fe) (w 0x122c39283cd0012 0x4e129862e8013 0x240435840158002 0x70c01f401b8916)))))) (q (q (q (w 0x11841e680110036 0xaa4364846708ca 0x25a008c6310e4a 0x17344c8892103d6) (w 0xb94200846508ce 0x1ec19f80110c62 0x18dc24583ef037a 0x5430a84e90f5a)) (q (w 0x40068005005e 0x4600080070c6a 0x2e04480e30015 0x173452882790011) (w 0x100423281150552 0x18aa004c3ef05ca 0x4c31880090016 0x13a43d6802f0c6e))) (q (q (w 0x1400380110c6a 0x163168001001a 0x142a003c4530705 0x18da004c6fb07be) (w 0x22003c4e9000e 0x18ea004c00104a6 0x1c00486910426 0x22340018001000a)) (q (w 0x3a002c0050002 0x18144e6806300a2 0x36c00c4007952e 0x33c27480070c56) (w 0xc00b40078c5a 0xf40008005000e 0x18005008a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h28 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h112 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u48 := (R (R (R Z3952 u14 14) u78 78) u112 112)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u45 := (R u63 (R u48 (R u47 Z2385 47) 48) 63)
  have u43 := (R u63 (R u48 (R u47 Z2388 47) 48) 63)
  have u39 := (R u63 (R u48 (R u47 Z2390 47) 48) 63)
  have u15 := (R u63 (R u48 (R u47 Z2392 47) 48) 63)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u79 := (R (R (R Z3940 u14 14) u15 15) u78 78)
  have u107 := (R (R (R Z3951 u14 14) u43 43) u78 78)
  have good : Claims4 f s2639791 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1206,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3866⟩,⟨(R (R Z272 u5 5) u14 14),Z1511,Z2796,(R (R Z272 u5 5) u14 14)⟩,⟨(R u79 Z656 79),Z1757,(R u63 (R u57 Z3106 57) 63),(R u79 Z656 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u48 Z2029 48),Z3491,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3936⟩,⟨(R u1 Z420 1),Z1553,(R (R Z2858 u117 117) u127 127),(R u1 Z420 1)⟩,⟨Z820,(R u107 Z1809 107),Z3192,Z820⟩,⟨(R u85 Z1062 85),(R u121 (R u107 Z2102 107) 121),Z3547,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1337 u92 92) u122 122),Z2682,Z4054⟩,⟨Z512,Z1606,Z2911,Z512⟩,⟨Z927,(R Z1870 u108 108),Z3308,Z927⟩,⟨(R u85 Z1111 85),(R (R (R u107 Z2219 107) u108 108) u111 111),Z3642,(R u85 Z1111 85)⟩⟩,⟨⟨Z164,Z1393,Z2753,Z4116⟩,⟨(R u107 (R u79 Z556 79) 107),Z1723,(R u121 Z2943 121),(R u107 (R u79 Z556 79) 107)⟩,⟨Z967,(R u101 Z1934 101),Z3353,Z967⟩,⟨Z1180,(R (R Z2381 u78 78) u112 112),Z3742,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1217,Z2583,Z3903⟩,⟨(R u79 Z334 79),(R Z1521 u14 14),Z2806,(R u79 Z334 79)⟩,⟨(R u79 Z751 79),(R Z1763 u97 97),(R u121 Z3138 121),(R u79 Z751 79)⟩,⟨Z1031,Z2043,Z3500,Z1031⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1268 121),Z2642,(R (R Z3944 u14 14) u78 78)⟩,⟨(R u65 Z441 65),(R u63 Z1560 63),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z441 65)⟩,⟨Z897,Z1818,(R Z3206 u122 122),Z897⟩,⟨(R u21 Z1078 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3598,(R u21 Z1078 21)⟩⟩,⟨⟨Z150,Z1341,Z2686,Z4063⟩,⟨(R (R Z538 u15 15) u43 43),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2926 57),(R (R Z538 u15 15) u43 43)⟩,⟨Z936,(R u101 Z1895 101),(R (R Z3315 u112 112) u127 127),Z936⟩,⟨(R u21 Z1133 21),(R u101 Z2322 101),Z3651,(R u21 Z1133 21)⟩⟩,⟨⟨Z175,(R u21 Z1456 21),Z2767,Z4141⟩,⟨Z570,Z1728,(R u121 (R u107 Z3028 107) 121),Z570⟩,⟨Z971,(R u101 Z1939 101),Z3373,Z971⟩,⟨Z1190,(R u48 Z2450 48),Z3769,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1222,(R Z2592 u122 122),Z3914⟩,⟨Z373,Z1527,(R u63 Z2824 63),Z373⟩,⟨Z794,(R (R (R Z1791 u33 33) u39 39) u43 43),Z3166,Z794⟩,⟨(R Z1039 u92 92),Z2056,Z3517,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1280 121),Z2674,(R (R Z3950 u14 14) u78 78)⟩,⟨Z489,(R Z1574 u15 15),Z2887,Z489⟩,⟨Z903,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u63 (R u47 Z3225 47) 63),Z903⟩,⟨(R u21 Z1085 21),Z2161,Z3608,(R u21 Z1085 21)⟩⟩,⟨⟨Z155,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2690,Z4072⟩,⟨(R u79 Z543 79),Z1647,(R u121 Z2935 121),(R u79 Z543 79)⟩,⟨Z945,(R u37 Z1907 37),Z3321,Z945⟩,⟨(R u21 Z1143 21),(R u48 Z2341 48),Z3666,(R u21 Z1143 21)⟩⟩,⟨⟨Z180,(R u85 Z1488 85),(R Z2776 u53 53),Z4152⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1735 u33 33),(R u121 (R u107 Z3041 107) 121),(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R Z983 u81 81),(R u101 Z1997 101),Z3427,(R Z983 u81 81)⟩,⟨Z1195,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3811,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1228,Z2607,Z3928⟩,⟨Z404,Z1539,Z2842,Z404⟩,⟨(R (R Z798 u14 14) u15 15),(R u107 Z1799 107),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z798 u14 14) u15 15)⟩,⟨(R u21 Z1046 21),(R (R (R Z2086 u33 33) u43 43) u45 45),Z3524,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2678,(R (R Z3958 u14 14) u78 78)⟩,⟨Z501,(R u79 Z1585 79),Z2906,Z501⟩,⟨Z922,(R Z1865 u108 108),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z922⟩,⟨(R u85 Z1106 85),(R Z2168 u122 122),Z3633,(R u85 Z1106 85)⟩⟩,⟨⟨Z159,(R Z1389 u92 92),Z2694,Z4106⟩,⟨(R u107 Z547 107),Z1656,(R u121 Z2939 121),(R u107 Z547 107)⟩,⟨Z956,(R u37 Z1913 37),Z3326,Z956⟩,⟨(R u85 Z1166 85),Z2361,Z3697,(R u85 Z1166 85)⟩⟩,⟨⟨Z185,Z1500,Z2791,Z185⟩,⟨(R (R Z615 u92 92) u108 108),Z1752,(R (R (R Z3101 u92 92) u108 108) u122 122),(R (R Z615 u92 92) u108 108)⟩,⟨Z990,Z2023,Z3446,Z990⟩,⟨Z1201,Z2547,Z3823,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1213,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3868⟩,⟨(R (R Z298 u69 69) u78 78),Z1513,Z2797,(R (R Z298 u69 69) u78 78)⟩,⟨(R u79 Z657 79),Z1758,(R u57 Z3112 57),(R u79 Z657 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2030,Z3495,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1248 57),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3937⟩,⟨(R u1 Z421 1),Z1554,Z2859,(R u1 Z421 1)⟩,⟨Z883,Z1810,Z3193,Z883⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 (R u107 Z2106 107) 121),Z3548,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z139,(R (R Z1338 u92 92) u122 122),Z2683,Z4057⟩,⟨Z515,Z1614,(R u57 Z2923 57),Z515⟩,⟨Z929,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45) u53 53),(R (R Z3311 u112 112) u127 127),Z929⟩,⟨Z1129,(R (R u107 Z2220 107) u108 108),Z3644,Z1129⟩⟩,⟨⟨Z172,(R u21 Z1449 21),Z2764,Z4117⟩,⟨(R u107 (R u79 Z557 79) 107),Z1724,(R u121 Z2944 121),(R u107 (R u79 Z557 79) 107)⟩,⟨Z968,(R u101 Z1935 101),Z3357,Z968⟩,⟨Z1182,(R u48 (R u47 Z2437 47) 48),Z3756,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1218,(R Z2588 u122 122),Z3906⟩,⟨(R u79 Z335 79),(R Z1524 u14 14),(R u63 Z2811 63),(R u79 Z335 79)⟩,⟨(R (R u79 Z774 79) u111 111),Z1765,(R u121 Z3150 121),(R (R u79 Z774 79) u111 111)⟩,⟨(R Z1036 u92 92),Z2047,Z3501,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1271 121),Z2644,(R (R Z3945 u14 14) u78 78)⟩,⟨(R u65 Z447 65),(R u63 Z1562 63),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z447 65)⟩,⟨Z898,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z3207 u122 122),Z898⟩,⟨(R u21 Z1080 21),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3602,(R u21 Z1080 21)⟩⟩,⟨⟨Z151,Z1355,Z2687,Z4067⟩,⟨(R u79 Z539 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2927 57),(R u79 Z539 79)⟩,⟨Z941,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3317,Z941⟩,⟨(R u21 Z1140 21),(R Z2325 u111 111),Z3661,(R u21 Z1140 21)⟩⟩,⟨⟨Z176,(R Z1470 u157 157),Z2768,Z4144⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1729,(R u121 Z3029 121),(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z972,(R u101 Z1985 101),Z3384,Z972⟩,⟨Z1191,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3773,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1223,(R Z2593 u122 122),Z3916⟩,⟨(R Z375 u136 136),Z1530,(R (R Z2829 u39 39) u53 53),(R Z375 u136 136)⟩,⟨(R u48 Z795 48),(R u107 Z1796 107),Z3178,(R u48 Z795 48)⟩,⟨(R Z1040 u92 92),(R Z2058 u112 112),Z3519,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),Z1288,Z2675,(R (R Z3953 u14 14) u78 78)⟩,⟨Z495,Z1580,Z2899,Z495⟩,⟨(R Z906 u17 17),Z1845,(R u63 Z3226 63),(R Z906 u17 17)⟩,⟨(R u85 Z1103 85),(R (R Z2164 u108 108) u122 122),Z3610,(R u85 Z1103 85)⟩⟩,⟨⟨Z156,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2691,Z4075⟩,⟨(R u79 Z544 79),(R Z1653 u92 92),(R u121 Z2936 121),(R u79 Z544 79)⟩,⟨Z946,(R u37 Z1908 37),Z3322,Z946⟩,⟨(R u21 Z1144 21),(R u48 Z2343 48),Z3668,(R u21 Z1144 21)⟩⟩,⟨⟨Z181,(R u85 Z1490 85),(R Z2777 u53 53),Z4163⟩,⟨(R Z612 u92 92),(R Z1737 u33 33),Z3052,(R Z612 u92 92)⟩,⟨(R Z985 u81 81),(R u101 Z2000 101),Z3428,(R Z985 u81 81)⟩,⟨Z1197,(R u121 Z2516 121),Z3816,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1235,Z2613,Z3929⟩,⟨Z405,Z1541,Z2851,Z405⟩,⟨(R u79 Z808 79),(R u107 Z1800 107),(R (R Z3182 u64 64) u190 190),(R u79 Z808 79)⟩,⟨(R u21 Z1050 21),(R u121 (R u107 Z2093 107) 121),Z3525,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2679,(R (R Z3959 u14 14) u78 78)⟩,⟨Z505,(R u79 Z1587 79),Z2907,Z505⟩,⟨Z923,(R Z1866 u108 108),Z3301,Z923⟩,⟨(R u85 Z1107 85),(R (R Z2169 u108 108) u122 122),Z3635,(R u85 Z1107 85)⟩⟩,⟨⟨Z160,(R Z1390 u92 92),Z2696,Z4107⟩,⟨(R u107 Z548 107),(R Z1657 u92 92),(R u121 Z2940 121),(R u107 Z548 107)⟩,⟨(R Z957 u17 17),(R u37 Z1914 37),Z3327,(R Z957 u17 17)⟩,⟨(R u85 Z1167 85),Z2372,Z3703,(R u85 Z1167 85)⟩⟩,⟨⟨Z186,Z1501,Z2792,Z186⟩,⟨(R (R Z616 u92 92) u108 108),Z1753,(R (R (R Z3102 u92 92) u108 108) u122 122),(R (R Z616 u92 92) u108 108)⟩,⟨Z992,(R u48 Z2025 48),Z3449,Z992⟩,⟨Z1202,Z2548,Z3824,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1215,(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z3896 u14 14) u78 78)⟩,⟨(R (R (R Z326 u5 5) u15 15) u39 39),Z1515,Z2798,(R (R (R Z326 u5 5) u15 15) u39 39)⟩,⟨(R u79 Z660 79),(R Z1760 u97 97),(R u63 (R u57 Z3118 57) 63),(R u79 Z660 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u48 Z2031 48),Z3496,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),Z2630,Z3938⟩,⟨(R (R Z429 u10 10) u137 137),(R u63 Z1557 63),Z2863,(R (R Z429 u10 10) u137 137)⟩,⟨Z894,(R u107 Z1811 107),Z3200,Z894⟩,⟨Z1076,Z2117,Z3550,Z1076⟩⟩,⟨⟨Z141,(R Z1339 u122 122),Z2684,Z4058⟩,⟨Z520,Z1620,(R u57 Z2924 57),Z520⟩,⟨(R Z930 u81 81),(R u101 Z1889 101),(R (R Z3313 u112 112) u127 127),(R Z930 u81 81)⟩,⟨(R u21 Z1130 21),(R (R (R u107 Z2221 107) u108 108) u111 111),Z3645,(R u21 Z1130 21)⟩⟩,⟨⟨Z173,(R u21 Z1452 21),Z2765,Z4120⟩,⟨(R u107 Z558 107),Z1726,(R (R u121 Z2945 121) u122 122),(R u107 Z558 107)⟩,⟨Z969,(R u101 Z1936 101),Z3359,Z969⟩,⟨Z1187,(R u48 (R u47 Z2439 47) 48),Z3765,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1219,(R Z2589 u122 122),Z3907⟩,⟨(R Z349 u69 69),(R Z1525 u14 14),Z2813,(R Z349 u69 69)⟩,⟨(R (R u79 Z775 79) u111 111),Z1775,(R (R Z3155 u117 117) u127 127),(R (R u79 Z775 79) u111 111)⟩,⟨(R Z1037 u92 92),Z2049,Z3505,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1274 121),Z2645,(R (R Z3946 u14 14) u78 78)⟩,⟨Z455,(R u63 Z1566 63),(R (R (R Z2884 u52 52) u64 64) u184 184),Z455⟩,⟨Z899,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z3209 u122 122),Z899⟩,⟨(R u21 Z1081 21),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3603,(R u21 Z1081 21)⟩⟩,⟨⟨Z152,Z1358,Z2688,Z4068⟩,⟨Z541,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2928 57),Z541⟩,⟨Z943,Z1905,Z3318,Z943⟩,⟨(R u21 Z1141 21),Z2329,Z3663,(R u21 Z1141 21)⟩⟩,⟨⟨Z177,(R u85 Z1475 85),Z2770,Z4146⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1732,(R u121 (R u107 Z3039 107) 121),(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z980,(R u101 Z1987 101),Z3424,Z980⟩,⟨Z1192,Z2488,Z3774,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1225,Z2594,(R (R Z3918 u14 14) u78 78)⟩,⟨Z400,Z1533,Z2838,Z400⟩,⟨(R u48 Z796 48),Z1797,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u48 Z796 48)⟩,⟨(R Z1041 u92 92),Z2064,Z3521,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2676,(R (R Z3954 u14 14) u78 78)⟩,⟨Z499,(R u79 Z1582 79),Z2901,Z499⟩,⟨(R Z908 u17 17),Z1848,(R u63 (R u47 Z3227 47) 63),(R Z908 u17 17)⟩,⟨(R u85 Z1104 85),(R (R Z2166 u108 108) u122 122),Z3613,(R u85 Z1104 85)⟩⟩,⟨⟨Z157,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2692,Z4077⟩,⟨(R u107 (R u79 Z545 79) 107),(R Z1654 u92 92),(R u121 Z2937 121),(R u107 (R u79 Z545 79) 107)⟩,⟨Z953,(R u37 Z1910 37),Z3323,Z953⟩,⟨(R Z1154 u151 151),Z2346,Z3670,(R Z1154 u151 151)⟩⟩,⟨⟨Z182,(R u85 Z1493 85),(R Z2778 u53 53),Z182⟩,⟨(R Z613 u108 108),Z1749,(R (R Z3099 u108 108) u122 122),(R Z613 u108 108)⟩,⟨(R Z988 u81 81),Z2011,Z3430,(R Z988 u81 81)⟩,⟨Z1199,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3817,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1239 57),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3932⟩,⟨Z406,Z1544,(R (R Z2853 u117 117) u127 127),Z406⟩,⟨(R u79 Z809 79),Z1801,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z809 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2096 121),Z3545,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z128 65),Z1331,Z2680,Z4050⟩,⟨(R Z506 u78 78),(R u79 Z1591 79),Z2908,(R Z506 u78 78)⟩,⟨Z924,(R Z1868 u108 108),Z3303,Z924⟩,⟨(R u85 Z1108 85),(R (R (R u107 Z2217 107) u108 108) u111 111),Z3639,(R u85 Z1108 85)⟩⟩,⟨⟨Z161,(R Z1391 u92 92),Z2698,Z4110⟩,⟨(R u107 (R u79 Z551 79) 107),(R Z1658 u92 92),(R u121 Z2941 121),(R u107 (R u79 Z551 79) 107)⟩,⟨(R Z959 u17 17),(R Z1931 u166 166),Z3328,(R Z959 u17 17)⟩,⟨(R u85 Z1168 85),(R (R Z2378 u78 78) u112 112),Z3704,(R u85 Z1168 85)⟩⟩,⟨⟨Z187,Z1504,Z2794,Z187⟩,⟨(R (R Z617 u92 92) u108 108),Z1754,(R (R (R Z3104 u92 92) u108 108) u122 122),(R (R Z617 u92 92) u108 108)⟩,⟨Z995,(R u48 Z2026 48),Z3469,Z995⟩,⟨Z1203,Z2551,Z3825,Z1203⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1216,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3902⟩,⟨(R u79 Z331 79),Z1518,(R Z2803 u117 117),(R u79 Z331 79)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1761 u97 97),(R u121 Z3137 121),(R (R Z669 u69 69) u78 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2034 u39 39),Z3498,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1265 121),Z2641,(R (R Z3943 u14 14) u78 78)⟩,⟨(R u65 Z434 65),Z1558,Z2869,(R u65 Z434 65)⟩,⟨Z896,(R Z1814 u97 97),(R Z3205 u122 122),Z896⟩,⟨(R u21 Z1077 21),Z2122,Z3551,(R u21 Z1077 21)⟩⟩,⟨⟨Z149,(R (R Z1340 u92 92) u122 122),Z2685,Z4061⟩,⟨(R (R Z534 u15 15) u43 43),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2925 57),(R (R Z534 u15 15) u43 43)⟩,⟨(R Z932 u81 81),(R u101 Z1891 101),(R (R Z3314 u112 112) u127 127),(R Z932 u81 81)⟩,⟨(R u21 Z1131 21),(R (R u107 Z2222 107) u111 111),Z3649,(R u21 Z1131 21)⟩⟩,⟨⟨Z174,(R u21 Z1455 21),Z2766,Z4122⟩,⟨Z565,Z1727,(R u121 Z3027 121),Z565⟩,⟨Z970,(R u101 Z1937 101),Z3372,Z970⟩,⟨Z1189,(R u48 (R u47 Z2444 47) 48),Z3767,Z1189⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1221,(R Z2591 u122 122),Z3911⟩,⟨Z370,(R Z1526 u14 14),(R u63 Z2815 63),Z370⟩,⟨Z777,(R (R (R Z1787 u33 33) u39 39) u43 43),Z3158,Z777⟩,⟨Z1038,Z2053,Z3506,Z1038⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1277 121),Z2646,(R (R Z3949 u14 14) u78 78)⟩,⟨Z488,(R u63 Z1571 63),(R (R (R Z2885 u52 52) u64 64) u184 184),Z488⟩,⟨Z901,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z3210 u122 122),Z901⟩,⟨(R u21 Z1083 21),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3604,(R u21 Z1083 21)⟩⟩,⟨⟨Z154,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2689,Z4071⟩,⟨(R u107 Z542 107),Z1635,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u107 Z542 107)⟩,⟨Z944,(R u37 Z1906 37),Z3319,Z944⟩,⟨(R u21 Z1142 21),(R u48 Z2340 48),Z3665,(R u21 Z1142 21)⟩⟩,⟨⟨Z178,(R u85 Z1482 85),Z2771,Z4150⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1734 u33 33),(R u121 Z3040 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z982,(R u101 Z1996 101),Z3425,Z982⟩,⟨Z1193,(R u57 Z2490 57),Z3810,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1226,Z2606,Z3925⟩,⟨Z401,Z1537,Z2839,Z401⟩,⟨(R u48 Z797 48),Z1798,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u48 Z797 48)⟩,⟨(R u21 Z1044 21),(R u57 Z2074 57),Z3522,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2677,(R (R Z3957 u14 14) u78 78)⟩,⟨Z500,Z1584,Z2902,Z500⟩,⟨Z920,Z1850,(R u63 (R u47 Z3231 47) 63),Z920⟩,⟨(R u85 Z1105 85),(R (R Z2167 u108 108) u122 122),Z3632,(R u85 Z1105 85)⟩⟩,⟨⟨Z158,(R Z1388 u92 92),Z2693,Z4103⟩,⟨Z546,(R Z1655 u92 92),(R u121 Z2938 121),Z546⟩,⟨Z954,(R u37 Z1911 37),Z3325,Z954⟩,⟨(R u85 Z1156 85),(R (R Z2354 u14 14) u45 45),Z3690,(R u85 Z1156 85)⟩⟩,⟨⟨Z183,Z1496,Z2790,Z183⟩,⟨(R (R Z614 u92 92) u108 108),Z1750,(R (R Z3100 u92 92) u122 122),(R (R Z614 u92 92) u108 108)⟩,⟨Z989,(R u48 Z2022 48),Z3445,Z989⟩,⟨Z1200,Z2541,Z3820,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z1242 57),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3933⟩,⟨(R u1 Z417 1),(R Z1550 u78 78),(R (R Z2856 u117 117) u127 127),(R u1 Z417 1)⟩,⟨(R u79 Z811 79),(R u107 Z1808 107),Z3187,(R u79 Z811 79)⟩,⟨(R u85 Z1060 85),(R u121 Z2100 121),Z3546,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1336 u92 92) u122 122),Z2681,Z4053⟩,⟨(R Z507 u78 78),(R u79 Z1596 79),Z2909,(R Z507 u78 78)⟩,⟨Z925,(R Z1869 u108 108),Z3305,Z925⟩,⟨(R u85 Z1109 85),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3641,(R u85 Z1109 85)⟩⟩,⟨⟨Z162,(R Z1392 u92 92),Z2699,Z4112⟩,⟨(R u107 Z554 107),Z1712,(R u121 Z2942 121),(R u107 Z554 107)⟩,⟨(R Z962 u17 17),(R u101 Z1932 101),Z3351,(R Z962 u17 17)⟩,⟨(R u85 Z1170 85),(R (R Z2379 u78 78) u112 112),Z3706,(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z1507,Z2795,(R (R Z268 u5 5) u14 14)⟩,⟨(R (R (R (R Z640 u5 5) u14 14) u15 15) u45 45),Z1755,Z3105,(R (R (R (R Z640 u5 5) u14 14) u15 15) u45 45)⟩,⟨Z1001,(R u48 Z2028 48),Z3488,Z1001⟩,⟨Z1205,Z2560,Z3854,Z1205⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
