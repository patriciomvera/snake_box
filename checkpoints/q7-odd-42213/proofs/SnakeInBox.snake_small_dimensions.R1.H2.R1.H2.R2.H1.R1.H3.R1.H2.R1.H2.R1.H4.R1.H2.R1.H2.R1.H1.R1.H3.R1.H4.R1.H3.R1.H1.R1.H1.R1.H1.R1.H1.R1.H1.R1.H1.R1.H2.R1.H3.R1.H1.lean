import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657408552976) (lf 57349) (lf 57349)) (lf 128105521160359) (lf 8707854109071898083468) (lf 136904835915945)) (node (node (lf 110512261111941) (lf 125357748158536) (lf 110512261111941) (lf 110512261111941)) (lf 11879702697) (lf 121510330671253) (lf 1007667)) (node (lf 117110136283283) (lf 68723570860085) (lf 53332555816989) (lf 2089087)) (node (lf 8117288054694580748428) (lf 47833655336967) (lf 53332690051153) (lf 3211569))) (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 16040845519) (lf 1639370194458083372)) (node (node (lf 44533509398543) (lf 138552827412566) (lf 44533509398543) (lf 44533509398543)) (lf 33538661834789) (lf 135804653068487) (lf 17114800375)) (node (lf 5838675991) (lf 139100905971885) (lf 123709890978005) (lf 17249067257)) (node (lf 55528357437477) (lf 963883583378350214) (lf 9445746396616225063072) (lf 3162439))) (node (node (node (lf 13355786375) (lf 98967321215016) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 123709085556937) (lf 1648378493358686254)) (node (node (lf 10134659219) (lf 139654889193596) (lf 10134659219) (lf 10134659219)) (lf 103915996881045) (lf 119311441666201) (lf 2056315)) (node (lf 88520954912905) (lf 4161241136) (lf 8265136760400524181660) (lf 3178761)) (node (lf 810742502202318980) (lf 119311039013063) (lf 128108474179749) (lf 3178845))) (node (node (node (lf 40133852274697) (lf 126455917625396) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 14430150867) (lf 17248936145)) (node (lf 46731190542357) (lf 8254890043) (lf 9150593986187708924056) (lf 68727732019293)) (node (lf 120409073885339) (lf 11953940565911115702276) (lf 69825364418639) (lf 3227941)) (node (lf 1384489) (lf 1679437) (lf 127008828350631) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 136349106503696) (lf 1106053) (lf 1106053)) (lf 128105521160357) (lf 7449747535) (lf 15638241449)) (node (node (lf 110512261243017) (lf 139651399532616) (lf 110512261243017) (lf 110512261243017)) (lf 11879653521) (lf 990909030104334484) (lf 67076786634802)) (node (lf 99516071190661) (lf 8389107765) (lf 53332555767885) (lf 69827176415294)) (node (lf 4228079639) (lf 12027664488512367419398) (lf 6510313552) (lf 3309875))) (node (node (node (lf 11074183301) (lf 92369446043676) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 53331750412361) (lf 15906676909)) (node (node (lf 6493974569610265067656) (lf 136354475212896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32988906012708) (lf 9076798002144061571222) (lf 17114783959)) (node (lf 118207768879251) (lf 1135011022429847708) (lf 121510733455517) (lf 141304224751841)) (node (lf 55528894341157) (lf 1646665) (lf 15504023779) (lf 3342663))) (node (node (node (lf 13355901063) (lf 123156577386536) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 14027432081) (lf 16040911023)) (node (lf 10403111059) (lf 846776247694688404) (lf 123709622493337) (lf 8523833435)) (node (lf 6789122479188201341064) (lf 507952) (lf 53332690034775) (lf 3244303)) (node (lf 25841275035655) (lf 7969930299079227113608) (lf 1044961022799544484) (lf 3293533))) (node (node (node (lf 79791760533807327459983364) (lf 1638472) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226767) (lf 14430134419) (lf 17248919729)) (node (lf 29139004465157) (lf 12819341499) (lf 6376087635) (lf 68727664902204)) (node (lf 33537051025429) (lf 125908377215173) (lf 123710025195735) (lf 3162407)) (node (lf 26940786647049) (lf 6241755205) (lf 8781695141208057757862) (lf 3252619)))) (node (node (node (node (lf 1409359877) (lf 92369177608216) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 5302181903) (lf 16712016073)) (node (node (lf 112711552966797) (lf 126458065109076) (lf 112711552966797) (lf 112711552966797)) (lf 3557187603) (lf 52232641372183) (lf 2023603)) (node (lf 117108525670533) (lf 68723570810925) (lf 53332555702301) (lf 9445881521099734106302)) (node (lf 51681207468046) (lf 113812943986823) (lf 141302345474209) (lf 3277117))) (node (node (node (lf 1543577607) (lf 116558702215196) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 53331750363153) (lf 139104127590605)) (node (node (lf 7674638256168252833928) (lf 136354743648356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916265447603) (lf 123709622509781) (lf 136905775325369)) (node (lf 1253401) (lf 516143) (lf 123709890928797) (lf 3187075)) (node (lf 10773348927599370608644) (lf 43985364631620) (lf 59930162520101) (lf 3260747))) (node (node (node (lf 13745036271623) (lf 138549740404776) (lf 13745036271623) (lf 13745036271623)) (lf 7449485359) (lf 15101206673) (lf 140203773452495)) (node (lf 1220629) (lf 136901614280857) (lf 136904298930377) (lf 17114833147)) (node (lf 7969822190145161576584) (lf 55530505183301) (lf 69825498701911) (lf 3195157)) (node (lf 1324114368627269638) (lf 8560262142083443753096) (lf 61029808365639) (lf 3309923))) (node (node (node (lf 92918464454791) (lf 1867876) (lf 92918464454791) (lf 92918464454791)) (lf 3288719401) (lf 51132995510293) (lf 1153052362330144976)) (node (lf 83417800140907063963435012) (lf 12819325107) (lf 16846135515) (lf 139105067180221)) (node (lf 88521223397525) (lf 125908377182341) (lf 140202833862863) (lf 3326247)) (node (lf 26391030841352) (lf 6241755149) (lf 15638257893) (lf 3342715)))) (node (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 16040730831) (lf 9150634525732254580904)) (node (node (lf 9961593105863934074886) (lf 123159664394326) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12148170899) (lf 51682885550102) (lf 1859795)) (node (lf 1237015) (lf 103916399665309) (lf 68725718556701) (lf 9408965512754617893054)) (node (lf 123705863905425) (lf 127008023109831) (lf 8302034753247350751392) (lf 3227973))) (node (node (node (lf 4764917767) (lf 126454307012636) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 14027448521) (lf 1135037413527748780)) (node (node (lf 5570207763) (lf 138553901154406) (lf 5570207763) (lf 5570207763)) (lf 103915996995733) (lf 123709622509769) (lf 1153058410315186360)) (node (lf 1677901832) (lf 8523341871) (lf 139103053717709) (lf 3260675)) (node (lf 125906229469349) (lf 114912455614661) (lf 59380406698020) (lf 3211601))) (node (node (node (lf 13745036271621) (lf 116560312827956) (lf 13745036271621) (lf 13745036271621)) (lf 7449600047) (lf 6107603027) (lf 16040960233)) (node (lf 46731190509587) (lf 136351858360472) (lf 9150593986187843240136) (lf 17114816699)) (node (lf 6107144219) (lf 55531042086981) (lf 8523620447) (lf 3326229)) (node (lf 127005338427527) (lf 1695949) (lf 60480052543526) (lf 3244397))) (node (node (node (lf 110512261111943) (lf 2080894) (lf 110512261111943) (lf 110512261111943)) (lf 26941055115281) (lf 50583239688212) (lf 1153052362061512880)) (node (lf 99516071190675) (lf 1548349) (lf 9224371956933029675162) (lf 1153060609606910140)) (node (lf 121508719763613) (lf 1630279) (lf 1008928926708973774) (lf 3260715)) (node (lf 92919941079177) (lf 14832738501) (lf 16712016103) (lf 98965710602256))))) (node (node (node (node (node (lf 155653) (lf 123154966773776) (lf 155653) (lf 155653)) (lf 101716705222821) (lf 1695823) (lf 128108608430249)) (node (node (lf 92919001391241) (lf 126457259802696) (lf 92919001391241) (lf 92919001391241)) (lf 11879702673) (lf 990910679573217476) (lf 811091)) (node (lf 86321931657349) (lf 68723570860061) (lf 68725718605909) (lf 69826438225983)) (node (lf 8117414157133615939732) (lf 56629748359175) (lf 53332622934096) (lf 3244337))) (node (node (node (lf 13221568645) (lf 136349643374616) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 14966972559) (lf 1639378441399271468)) (node (node (lf 360314359609671692) (lf 139652339056726) (lf 360314359609671692) (lf 360314359609671692)) (lf 33538661834773) (lf 135804653068439) (lf 16712130791)) (node (lf 47830433718279) (lf 139100905971869) (lf 139103322218715) (lf 141304358969569)) (node (lf 29139809902597) (lf 1035941177416278150) (lf 1859683) (lf 3211591))) (node (node (node (lf 10134610055) (lf 1376296) (lf 10134610055) (lf 10134610055)) (lf 15906218149) (lf 14027432137) (lf 1648386740299874350)) (node (lf 10403094675) (lf 846777897163571364) (lf 136903762043033) (lf 8523849851)) (node (lf 101715631349909) (lf 4161241136) (lf 9298167940976811278492) (lf 3211529)) (node (lf 1026915284316102788) (lf 114912455614601) (lf 130307497435301) (lf 3195229))) (node (node (node (lf 40134926016521) (lf 136351522422836) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 14698586323) (lf 15906709713)) (node (lf 29138736029701) (lf 4228341811) (lf 6376104027) (lf 68727731888189)) (node (lf 102265051635858) (lf 117111747322053) (lf 6376054863) (lf 3260709)) (node (lf 26940786663461) (lf 5436448837) (lf 131407143297191) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 138548129792016) (lf 1204357) (lf 1204357)) (lf 101716705222793) (lf 5436465167) (lf 136904835899593)) (node (node (lf 6198790635083801870468) (lf 117661971955796) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 797232803100295312) (lf 990910679573102740) (lf 2056439)) (node (lf 117108257235077) (lf 4094009373) (lf 68725987057749) (lf 69826371108926)) (node (lf 6375858199) (lf 12027736546106405347334) (lf 123710025212065) (lf 3178813))) (node (node (node (lf 13221666949) (lf 98966515908636) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 53331750412305) (lf 16980484301)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32988906012692) (lf 9076770979996205891734) (lf 16577781975)) (node (lf 118207768879239) (lf 1564735) (lf 139103053766813) (lf 17249050849)) (node (lf 55528894275589) (lf 44535120453701) (lf 15436906723) (lf 3162443))) (node (node (node (lf 13356032135) (lf 125355600674856) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 15101206729) (lf 17114718415)) (node (lf 12013723795) (lf 846777897163456660) (lf 136903762026697) (lf 8523833403)) (node (lf 7969714099905612644488) (lf 491568) (lf 69825498701915) (lf 3293455)) (node (lf 56628003282983) (lf 8560226109437932765320) (lf 1062975421309026468) (lf 3342685))) (node (node (node (lf 79791760605864921497911300) (lf 1736788) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040583343) (lf 14698569875) (lf 15906513073)) (node (lf 46731190509573) (lf 12685107379) (lf 8255168603) (lf 68727664771132)) (node (lf 51129237069845) (lf 117111478853765) (lf 140202833862875) (lf 3211559)) (node (lf 216195324652584968) (lf 7315497029) (lf 9076843046387410583718) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 98966247473176) (lf 2483101701) (lf 2483101701)) (lf 8560118005452542083208) (lf 7449862223) (lf 16712016041)) (node (node (lf 918828891648401540) (lf 136353669906516) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959840787) (lf 51682885648454) (lf 2056419)) (node (lf 117110136348821) (lf 68723570810909) (lf 68725987057693) (lf 9445881521099733975230)) (node (lf 88521223381137) (lf 127008023060679) (lf 123709622460577) (lf 3350935))) (node (node (node (lf 2617319431) (lf 117658213859356) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 12396576851988690042896) (lf 139104127590573)) (node (node (lf 1543675923) (lf 138553766936676) (lf 1543675923) (lf 1543675923)) (lf 101716973740197) (lf 119311441764553) (lf 141303956185273)) (node (lf 13745439023113) (lf 8523341871) (lf 139103322218701) (lf 3195139)) (node (lf 99517413531813) (lf 40136872591368) (lf 55531981545509) (lf 3293515))) (node (node (node (lf 22541666164743) (lf 139649252048936) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 8265082710607389065360) (lf 140203773452463)) (node (lf 15944596496403) (lf 136901614182553) (lf 123709622395033) (lf 16980599003)) (node (lf 7969822190145161560200) (lf 55531042054213) (lf 6510338135) (lf 3227925)) (node (lf 96218610196615) (lf 647245) (lf 56631493189671) (lf 3342691))) (node (node (node (lf 110510650499207) (lf 1884262) (lf 110510650499207) (lf 110510650499207)) (lf 26941189333009) (lf 50583239802948) (lf 1153052362330144944)) (node (lf 83418980732527781374738436) (lf 12819325083) (lf 14967070931) (lf 141304224522429)) (node (lf 103914654638235) (lf 954875284611965060) (lf 140202699612375) (lf 3162411)) (node (lf 26391030824968) (lf 14027432133) (lf 136904835916005) (lf 83572547584016)))) (node (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (lf 483373) (lf 14966972615) (lf 1941613)) (node (node (lf 113809185431687) (lf 125358687682646) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 119311441748167) (lf 1859763)) (node (lf 1677910035) (lf 139100906021045) (lf 68725718491165) (lf 141304359002361)) (node (lf 88521156264080) (lf 118211393151111) (lf 9445746397716005191840) (lf 3260741))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 15101206735) (lf 1957999)) (node (node (lf 3422740499) (lf 139653412798566) (lf 3422740499) (lf 3422740499)) (lf 103916265447589) (lf 136904298930391) (lf 1153058410315055288)) (node (lf 1677885448) (lf 12819316910) (lf 121510330736797) (lf 3293443)) (node (lf 125905424130181) (lf 119310502125765) (lf 55531914428452) (lf 3244369))) (node (node (node (lf 22541666164741) (lf 117659824472116) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 5704933395) (lf 17248936173)) (node (lf 46732801122323) (lf 4228358203) (lf 8265118743802991411352) (lf 16846119099)) (node (lf 10404369013426366930962) (lf 55531042021381) (lf 69825364451415) (lf 3293467)) (node (lf 95668787273862) (lf 1794253) (lf 56631426072614) (lf 3309933))) (node (node (node (lf 84122371432581) (lf 116561655005256) (lf 84122371432581) (lf 84122371432581)) (lf 3288702993) (lf 117112149942421) (lf 1153051262549885104)) (node (lf 117108257235091) (lf 4094124085) (lf 1810525) (lf 1153060609606779068)) (node (lf 103914386137229) (lf 47834058006599) (lf 1144037465621479630) (lf 3309867)) (node (lf 101716705222823) (lf 15906480325) (lf 15638257865) (lf 1179664))))) (node (node (node (node (node (lf 155655) (lf 125353990062096) (lf 155655) (lf 155655)) (lf 97318121808009) (lf 5436465223) (lf 16712016101)) (node (node (lf 110511187435657) (lf 136352864600136) (lf 110511187435657) (lf 110511187435657)) (lf 11879686313) (lf 990910679573217428) (lf 811059)) (node (lf 99516339658901) (lf 4094074925) (lf 51133398294557) (lf 69827176546398)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 6510329948) (lf 3326257))) (node (node (node (lf 11074117765) (lf 138548666662936) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 8781650092566125265038) (lf 16980484325)) (node (node (lf 360314359609671688) (lf 125359358771296) (lf 360314359609671688) (lf 360314359609671688)) (lf 29140480991253) (lf 9076798002144061571270) (lf 16712130775)) (node (lf 5838659603) (lf 139100905906333) (lf 123709890977949) (lf 17249067233)) (node (lf 55528894308389) (lf 1035945575462789254) (lf 6913040483) (lf 3227975))) (node (node (node (lf 13355835527) (lf 109962437656616) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 15101206733) (lf 17114718439)) (node (lf 12013707411) (lf 846777897163571348) (lf 123709622493385) (lf 8389615707)) (node (lf 119307817394325) (lf 507964) (lf 9298154428528259072156) (lf 3227913)) (node (lf 1026919682631049348) (lf 119311039013061) (lf 1062977070778040516) (lf 3244381))) (node (node (node (lf 40134926082057) (lf 138550545711156) (lf 40134926082057) (lf 40134926082057)) (lf 11745419407) (lf 14295916691) (lf 15906709681)) (node (lf 46730922074117) (lf 8254906427) (lf 8255152219) (lf 68726792364093)) (node (lf 119859250946194) (lf 125907840344261) (lf 8523604055) (lf 3309861)) (node (lf 22542605918217) (lf 6241787981) (lf 9076870068535266394310) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 139647641436176) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 6375989319) (lf 136904835899561)) (node (node (lf 86321394720901) (lf 123159530176596) (lf 86321394720901) (lf 86321394720901)) (lf 1466419) (lf 1761367) (lf 2023651)) (node (lf 117110136316053) (lf 8389107757) (lf 53332555767837) (lf 140203773386943)) (node (lf 34086605471758) (lf 118211393167559) (lf 123710025113761) (lf 3195197))) (node (node (node (lf 13221798021) (lf 1277980) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 53331750395977) (lf 16980484269)) (node (node (lf 7674638247921714299016) (lf 139653010145376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 29140413874196) (lf 9076798002144061472918) (lf 1144050661371723990)) (node (lf 83573018345606) (lf 516155) (lf 123709890928845) (lf 17249018081)) (node (lf 10773132750418941878276) (lf 40136939708425) (lf 1876069) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 126455112319016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 123709085524113) (lf 17114718383)) (node (lf 14161207443) (lf 101716973658265) (lf 119311307448473) (lf 8255135803)) (node (lf 7969822190145161576596) (lf 1613893) (lf 6510338139) (lf 3326223)) (node (lf 56627600613383) (lf 8560262138234951729288) (lf 1062977070777794724) (lf 3318163))) (node (node (node (lf 79791760605869319544422404) (lf 1753174) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 8781505959783715618958) (lf 1744981) (lf 17248886961)) (node (lf 46732801187861) (lf 12685107355) (lf 4501428942933745877018) (lf 563017030879117372)) (node (lf 51129237020685) (lf 125907571875973) (lf 123710025162959) (lf 3227943)) (node (lf 26391030841380) (lf 5167947789) (lf 9076870068535266164902) (lf 3219847)))) (node (node (node (node (lf 4630585349) (lf 1245208) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123400) (lf 14027448519) (lf 15638012073)) (node (node (lf 918828892453707908) (lf 138552693194836) (lf 918828892453707908) (lf 918828892453707908)) (lf 1378133375302656018) (lf 51682885648406) (lf 2056403)) (node (lf 117110136283269) (lf 68723570745373) (lf 68725718556749) (lf 9445881521099197104318)) (node (lf 123705863938201) (lf 118210990497927) (lf 141302345375905) (lf 3178821))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 12396644407632502292496) (lf 130307497500845)) (node (node (lf 1812111379) (lf 139653278580836) (lf 1812111379) (lf 1812111379)) (lf 101716973740181) (lf 136903762043093) (lf 141303956054201)) (node (lf 1677901844) (lf 1040447) (lf 123709890863261) (lf 3227907)) (node (lf 125905692598437) (lf 43985364631560) (lf 59930162274341) (lf 3342667))) (node (node (node (lf 40133852209159) (lf 1474612) (lf 40133852209159) (lf 40133852209159)) (lf 3154436111) (lf 1728595) (lf 131407143362735)) (node (lf 29138736029715) (lf 101716906541208) (lf 136904298930329) (lf 16980598971)) (node (lf 1946378259) (lf 46734143692805) (lf 69825498701903) (lf 3277077)) (node (lf 127005338443943) (lf 745551) (lf 61029808136231) (lf 3178861))) (node (node (node (lf 92919001325703) (lf 2031736) (lf 92919001325703) (lf 92919001325703)) (lf 3288719377) (lf 50583239802900) (lf 1071986469257216176)) (node (lf 83418980840616371454885892) (lf 16845889723) (lf 16846151899) (lf 139104127525053)) (node (lf 103914654638229) (lf 1026932878649892996) (lf 140202699579599) (lf 3195179)) (node (lf 97318121824421) (lf 14832771277) (lf 128108608659657) (lf 85771570872336)))) (node (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (lf 483375) (lf 16040714439) (lf 68726792429645)) (node (node (lf 113811198713999) (lf 126458199326806) (lf 113811198713999) (lf 113811198713999)) (lf 102266662445202) (lf 122610110881991) (lf 1728691)) (node (lf 47830433718291) (lf 139100906021021) (lf 105181121531399715726917660) (lf 17249067261)) (node (lf 1351717) (lf 127007486173319) (lf 9445746397716005126304) (lf 3293509))) (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 123709085573265) (lf 69826438291535)) (node (node (lf 5570224147) (lf 138555109113976) (lf 5570224147) (lf 5570224147)) (lf 103916265447573) (lf 123709622509721) (lf 1121531562716496056)) (node (lf 101715631349911) (lf 17047216314) (lf 139103053717661) (lf 3326211)) (node (lf 125906229502117) (lf 128106595147973) (lf 59380406452260) (lf 3293521))) (node (node (node (lf 40133852209157) (lf 123157382692916) (lf 40133852209157) (lf 40133852209157)) (lf 12819243183) (lf 6107619411) (lf 16040960209)) (node (lf 15944596496389) (lf 4094124083) (lf 9150593986187843240088) (lf 1144052860663316666)) (node (lf 102814874558611) (lf 11953868503918762827780) (lf 6376087639) (lf 3326235)) (node (lf 126455112851590) (lf 1794255) (lf 60480052314150) (lf 3342701))) (node (node (node (lf 92919001325701) (lf 117661166649416) (lf 92919001325701) (lf 92919001325701)) (lf 3288670225) (lf 121510599237829) (lf 1007715)) (node (lf 99516339626131) (lf 4094124061) (lf 53332555817045) (lf 1139548160517701820)) (node (lf 121508719730829) (lf 56630151028807) (lf 1144036915530088654) (lf 3326251)) (node (lf 97318121824393) (lf 13758931085) (lf 15638257833) (lf 109960827043856))))) (node (node (node (node (node (lf 141838207991812) (lf 126453501706256) (lf 141838207991812) (lf 141838207991812)) (lf 101716168319113) (lf 6376005711) (lf 15638241481)) (node (node (lf 110512261177481) (lf 138551887888456) (lf 110512261177481) (lf 110512261177481)) (lf 11879686289) (lf 972894631594852500) (lf 679987)) (node (lf 117108525703317) (lf 4094074909) (lf 68725718605853) (lf 69827176546366)) (node (lf 8117414157133615890572) (lf 56630687883271) (lf 6510329936) (lf 3227955))) (node (node (node (lf 13221601413) (lf 139648178307096) (lf 13221601413) (lf 13221601413)) (lf 12483674284) (lf 1712209) (lf 15906676941)) (node (node (lf 97317584773257) (lf 126458870415456) (lf 97317584773257) (lf 97317584773257)) (lf 33538661720085) (lf 8191327264458147414166) (lf 17114783975)) (node (lf 5838659591) (lf 851282596235411612) (lf 139103053766869) (lf 17249050873)) (node (lf 55528088969221) (lf 1035945575865442438) (lf 194620404039779) (lf 3293511))) (node (node (node (lf 11208417415) (lf 117659019165736) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 123709085556881) (lf 16040911055)) (node (lf 14161191059) (lf 828761849185206420) (lf 136904298930389) (lf 8389615675)) (node (lf 119307280490633) (lf 4161241136) (lf 1826911) (lf 3326217)) (node (lf 1368103) (lf 8560262142083443769540) (lf 1062977070778040484) (lf 3277149))) (node (node (node (lf 79790579942186610048679940) (lf 139650057355316) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452263) (lf 14698602707) (lf 17248919761)) (node (lf 46732801155093) (lf 4501284810151336230938) (lf 6241869851) (lf 68727664902236)) (node (lf 1286173) (lf 112713432342661) (lf 8523604047) (lf 3326245)) (node (lf 26940786663433) (lf 7315529805) (lf 9076870068535266394278) (lf 3342703)))) (node (node (node (node (lf 9798992004) (lf 85772107743256) (lf 9798992004) (lf 9798992004)) (lf 8560118009301034123428) (lf 7449731143) (lf 128108474212521)) (node (node (lf 112710479126669) (lf 125358553464916) (lf 112710479126669) (lf 112710479126669)) (lf 3959857203) (lf 52232641470535) (lf 2023635)) (node (lf 99516339626117) (lf 8389107741) (lf 68725987057741) (lf 9445881521099734106334)) (node (lf 51678791516174) (lf 127007486189767) (lf 123709890896033) (lf 3244349))) (node (node (node (lf 1105927) (lf 109961632350236) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 53331750395921) (lf 15906480301)) (node (node (lf 7674638256168252850316) (lf 126459138850916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32988905898004) (lf 9076798001593970114710) (lf 2039929)) (node (lf 117657878806662) (lf 8523341883) (lf 139103322218709) (lf 3162371)) (node (lf 10773348923201055662084) (lf 44535120453641) (lf 59930162520133) (lf 3244363))) (node (node (node (lf 1122313) (lf 136350717116456) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 14027399313) (lf 16040714415)) (node (lf 7748434236364146507923) (lf 136901614280873) (lf 136903762026649) (lf 13946306041455445753914)) (node (lf 7969822186296669536392) (lf 46734412161093) (lf 53332690001999) (lf 3178773)) (node (lf 1324083581899038726) (lf 8560262142083443769480) (lf 1892455) (lf 3162467))) (node (node (node (lf 84122371432583) (lf 1835104) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 51132995624981) (lf 17248690353)) (node (lf 46732801122309) (lf 16845873339) (lf 14967087323) (lf 68726725247036)) (node (lf 270231922305826828) (lf 125908377247941) (lf 140202833862871) (lf 3309863)) (node (lf 22542538801160) (lf 7315628109) (lf 9076870067985174806694) (lf 3309947)))) (node (node (node (node (lf 4630618117) (lf 109961363914776) (lf 4630618117) (lf 4630618117)) (lf 8560118009301034107016) (lf 14966989007) (lf 136904835670185)) (node (node (lf 3154255887) (lf 139652204838996) (lf 3154255887) (lf 3154255887)) (lf 12550840499) (lf 47834259308566) (lf 2056371)) (node (lf 6641530511650192507012) (lf 95509714816837451367415836) (lf 51132995575837) (lf 9445881518900173848766)) (node (lf 123705863938193) (lf 127007083520135) (lf 9445746397716005191888) (lf 3195205))) (node (node (node (lf 2617434119) (lf 125354795368476) (lf 2617434119) (lf 2617434119)) (lf 3984766962290204639244) (lf 123709085573321) (lf 139104127393965)) (node (node (lf 3422724115) (lf 136354877866086) (lf 3422724115) (lf 3422724115)) (lf 103915996995749) (lf 119311441764505) (lf 1153058410315186392)) (node (lf 13745371906056) (lf 8523341883) (lf 139103322218653) (lf 3252619)) (node (lf 99517145063557) (lf 43985364615176) (lf 59380406698052) (lf 3178833))) (node (node (node (lf 40134925950983) (lf 109963242962996) (lf 40134925950983) (lf 40134925950983)) (lf 7449468967) (lf 5839167571) (lf 1144045712428351662)) (node (lf 46730922074131) (lf 136351858458792) (lf 136903761928345) (lf 17114816731)) (node (lf 3959660571) (lf 55530236715013) (lf 6510338127) (lf 3293461)) (node (lf 127004935774343) (lf 181425459019852) (lf 60480052543558) (lf 3195245))) (node (node (node (lf 110511187370119) (lf 2064508) (lf 110511187370119) (lf 110511187370119)) (lf 3288703017) (lf 46734747664404) (lf 1153052362329948336)) (node (lf 86321931657363) (lf 16845856923) (lf 16846119067) (lf 1153060609606910172)) (node (lf 103914654638221) (lf 1026937276964839556) (lf 9371954918371161194702) (lf 3244331)) (node (lf 101716168335525) (lf 15906513101) (lf 128108608659625) (lf 92368640737296)))) (node (node (node (node (lf 10000343173) (lf 125354526933016) (lf 10000343173) (lf 10000343173)) (lf 163831125229612) (lf 13893165199) (lf 68726792429613)) (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 119311441649815) (lf 1126035161941164210)) (node (lf 1677910023) (lf 103915996946589) (lf 105181121517887267174711324) (lf 141304359002337)) (node (lf 29140078370853) (lf 127008023044231) (lf 9445746397715736690848) (lf 3342661))) (node (node (node (lf 11208302727) (lf 139648446742556) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 14027448465) (lf 69826438291503)) (node (node (lf 3025491222364862709779) (lf 139654620758136) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 101716973625493) (lf 136903762043081) (lf 1153058409375531192)) (node (lf 101715094462601) (lf 4228358193) (lf 139103053652125) (lf 3350935)) (node (lf 125906229436549) (lf 110514274869385) (lf 130307766132933) (lf 3342673))) (node (node (node (lf 22541666230281) (lf 125356405981236) (lf 22541666230281) (lf 22541666230281)) (lf 11879702671) (lf 5839151123) (lf 17248936169)) (node (lf 29139004497941) (lf 4094124059) (lf 9150593986187843141784) (lf 2072701)) (node (lf 120407060603027) (lf 11953940561512800755716) (lf 8523604059) (lf 3178789)) (node (lf 126455515504774) (lf 14631420108) (lf 128108608413863) (lf 3211631))) (node (node (node (lf 110511187370117) (lf 123158724870216) (lf 110511187370117) (lf 110511187370117)) (lf 11215841098488869093392) (lf 119311307415701) (lf 1007699)) (node (lf 117108525670547) (lf 8389107771) (lf 68725987057755) (lf 1153060608667254972)) (node (lf 6936696433977169445004) (lf 56630687899719) (lf 1843297) (lf 3178801)) (node (lf 101716168335497) (lf 15906611405) (lf 136904835915977) (lf 116557896908816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x124a461c37f0925 0xb2a462c3850a9e 0x1c22463c10f036e 0x115c24a48c98d86) (w 0x1b9c33f84729197 0x233e33f8708919b 0x1262468c3fd0125 0x39c15548d38aa6)) (q (w 0x1aa42ba84a491ab 0x23661bf849891af 0x61246dc50f0b09 0x2b246ec3fd07f2) (w 0x26e1ef80950136 0x237e34786950e1d 0x1214312802b06e9 0x118c36986f70906))) (q (q (w 0x5c4061816291c3 0x61c176816491c7 0x3fc00741818302 0x120c242802b11cb) (w 0x1bdc34a848491cf 0x23ae36886f691d3 0x12a2476c45708e9 0x1b0c37548ef8d52)) (q (w 0x129c34784ac91e3 0x12b62b6838d094f 0x454479c36b090d 0x234e09088d291eb) (w 0x217a47bc71b11d5 0x1bda47cc8650c4a 0x16942eb48fb8d16 0x133c26b887a91fb)))) (q (q (q (w 0x2214266889291ff 0x132c40c48ff91fe 0x23fe47f8823102e 0x240626b84d510fd) (w 0x240445484d31109 0x241608684849207 0x23aa483c6170d7d 0x214442589098c4a)) (q (w 0x1fb43d6490b90a6 0x243e2258596921b 0x2232488c6d10df5 0x21ea489c87f099a) (w 0x244e48984d30992 0x16ea48ac71b0d6d 0x183c40f49178d06 0x246e30785c49233))) (q (q (w 0x12aa48ec3930bd5 0x19fc382491f8726 0x248e1b184829243 0x249644484d31159) (w 0x129a493c6d10df1 0x13344354929872a 0xb3c483492b90d2 0x24be38f8910925b)) (q (w 0x89a498c6110d7d 0x43441849338366 0x1a4416249359056 0x24e61b1848a926f) (w 0x21aa49dc44b0b41 0x16ea49ec855021a 0x189437f493f8cfa 0x1dec3e687b29283))))) (q (q (q (q (w 0x89a4a1c21f07ae 0xa6416249458c9a 0x2526080800e928f 0x3a4a5c6170d79) (w 0xbe437d494d872a 0x1df24a8c4fb129f 0x12123bec21f0e7e 0x1a142dd495388c2)) (q (w 0x255e19186fa92ab 0x21624acc6d5044d 0x24d649a8105020e 0xf7a4adc53d0909) (w 0x210a4aec5290a76 0xf3a4afc855059a 0x1bfa4b0c3cd07e6 0x259629f89638c56))) (q (q (w 0xd8c29d80ff0915 0x25a62a8858692cf 0x25ae29e86d112ad 0x25b6350871b0d71) (w 0x1bfa4b7c2cf0d71 0x115c23b49718c36 0x24a62b4892892e7 0x19c24bac6c90e11)) (q (w 0x1b4c27c49778c4a 0x25ee299859692f3 0xf7a4bec4fb0df5 0x1a1c23b497f8a56) (w 0x1dee3bd821e9303 0x255a4c1c6a10d75 0x107432b49858a6e 0x26261fd8670930f)))) (q (q (q (w 0x13bc4c5c3f907bd 0x167c2d0841b131b 0x11ac0af84f8931f 0x2646467849482bf) (w 0x264e28983130dd5 0xaba473c95d11cd 0x4544a44995834a 0x266628986ea932f)) (q (w 0xca41e880210591 0xd8c245853907ea 0x118c23283df001e 0x13c434f499b8d3a) (w 0x3c1ef8299133b 0x121c242836b06c6 0x24e24cdc9971336 0x118c1ef899f8a76))) (q (q (w 0x268e31c86749343 0x269608580fb001d 0xd2a042c0850295 0x13c1e849a784de) (w 0x263424249a9884e 0xb4442c498d890e 0xb4442a49ab9032 0x23c24d7c815135b)) (q (w 0xda42e449b18612 0x26d636d869e9367 0xd8c4dbc44307a1 0x239c08989a09373) (w 0x76c11082251336 0x268634086ea9337 0x132c35e82cf1335 0x26ee34382aa9337)))))) (q (q (q (q (q (w 0x1ada4dec5510925 0x15442c249bf8e4e 0x270e18486ea9383 0x24361eb890d0fbd) (w 0xc3c1a549c58c82 0x272639086b6938f 0x9bc4e5c3350691 0x76c0fd8678939b)) (q (w 0x2746368870e939f 0x1cd24e9c0630fe5 0x1c3bb89d58fd2 0x2766190822693af) (w 0x27624edc1a503d9 0xcd446449d98636 0x277e1bc83b093bb 0xf5c00389d50f5d))) (q (q (w 0x278630d86e893ab 0x1eba4f1c933058d 0x19f42dc49e58fd2 0x27a617c86e893cf) (w 0x89a4f5c4571379 0xc9411349ed852e 0x14fc4bf49ef863a 0x27c60d285ba92ff)) (q (w 0x85a39ec73f0e79 0xb3c0dc85c70cd2 0x27ce06884788e7f 0xa5c34f82ef0585) (w 0x27d610b8285044e 0x11cc4fbc6830b6d 0x27ee30d86e693f3 0x251a4fec04b03b5)))) (q (q (q (w 0x1b0c373494781fa 0x2806369869e93ff 0x1434501c0ed08e9 0xf7c31b8226940b) (w 0x1bfc37d86d30daa 0x26f231bc97f13de 0x186c3394a0786f2 0x19e2504c6c30dce)) (q (w 0x28361d08a0b8782 0xaaa507c49d0d6d 0x39c23a4a118612 0x285628585849427) (w 0x76c50bc25b0cf1 0x286e2a38a149433 0x19cc20a862f07bd 0x89c0fd8a1d8cf2))) (q (q (w 0x1b6413186b903b6 0x286c38787170dae 0x178c2ef804b0d46 0x19e411e86709437) (w 0x1b64131833a943f 0xe8420d870f0e2e 0x12c44586b70996 0x288e50787169443)) (q (w 0xcec17a8a0f0e1d 0x283e5108a2304c6 0x15e2510c4b50d6d 0x1c5c388841b0dae) (w 0x106c2798578944b 0xbd4178870f0d3e 0x123451282630676 0x177c2bf86a3141e))))) (q (q (q (q (w 0x18e2178c5e10bc6 0x76a17ac671143e 0xbc2279c25b03f6 0x1b6411342f19436) (w 0x286e184834a941f 0x19e24e7ca17139d 0x28961d08a17882a 0x76c12d8a279416)) (q (w 0x48409c4a298096 0x28b64d386789457 0x2104517c0651455 0x1a8c51486b69463) (w 0x2222519c5df0bc6 0x7ec5134a35945e 0x1adc2f1804b1466 0x21aa519c5df0d46))) (q (q (w 0x1a8c5198a379442 0x1941da4a338bbe 0x28ee08c81389473 0x177c3518a330d71) (w 0x28f61a984729467 0x162251fc0e11055 0x28244334a41884e 0x1a8c35c82cf03f6)) (q (w 0x282628585e30bbe 0x21e2521c9fb0b8d 0x2824522c50b1362 0x1cdc39a80069413) (w 0x69452188b48e6b 0xaac1578681033a 0x177c429850b0612 0x39c1788a090bc2)))) (q (q (q (w 0x11e239bca33102a 0xd4c4174a4786a6 0x142c4e14a49906e 0x1cde39b86c31466) (w 0x3c36e84f7019d 0xacc15f81bf0d3e 0x76c16a84f7844a 0x4ea525c6b90dbe)) (q (w 0xfdc31c4a4d80ca 0x88412d86730cf2 0x294636f8a4f83b6 0x171a529c0650765) (w 0x1b0c373861b1496 0x186c1a688cc9497 0x13dc52ac5c70b92 0x1b7c525886703b6))) (q (q (w 0x15642c244f78a16 0x126c24f84f694af 0x15fc35186b709b6 0x29441d4846d0bc2) (w 0xbc45198a090e6e 0x1ae402585df0bc6 0x1baa27bc5df0d46 0x2824527473785f2)) (q (w 0x1b7c02582f11466 0x4e2527c5df0bc6 0xf0450c4a5180be 0x1adc2f1804b1112) (w 0x171250cc5df0d46 0x136c1dd8a5993f6 0x1b0c285846d0afe 0x127c24d8a4a94b7))))))) (q (q (q (q (q (q (w 0x1adc5278a1914b6 0x28cc2858a0909ee 0x177c02586a305e2 0xfcc1b942f18bc2) (w 0x171c33a81bf09ef 0x2962504c6e70c36 0x1b0c16a8a090d86 0x26d2504c50b08da)) (q (w 0x96c0ed4a1988ce 0xd4c42f4a099412 0xde45294a3390ae 0x293e3be87e69497) (w 0x292e4348a4b1085 0x21a252cc1190269 0x292c52dc87106a6 0x178c2ef804b1412))) (q (q (w 0x282640a83930bc2 0x2824525c2cf10a9 0x282628586c31386 0xd2252ec3eb0dcd) (w 0x290433a4a5f84de 0x142c4e188549483 0x7f44fa4a618d86 0xa6400741f583ea)) (q (w 0x298e16288c713eb 0x75428581f51481 0x76c12d8a4083eb 0x298435e849b03ea) (w 0x178c2ef804b0d46 0x89a0fac50b0bc2 0x27ec0fa4a4183aa 0x7d628586c31412)))) (q (q (q (w 0xdca4ebc9d7043d 0x17240118a0987f6 0x29860dc873f0b8e 0x1a7c36e822503b5) (w 0xdcc234829907b6 0x17142e3802d001e 0x171c0dc87210096 0x1a7c36086e694cb)) (q (w 0x6fc00784690532 0x1622533c61b0096 0x2b44068a698862 0x96c39086671112) (w 0x8c01381db04ca 0x299c2e483fb06e6 0x1b7c0258a6514c2 0x39c34082aa94c3))) (q (q (w 0x142c4e1c9c30612 0x299e390886694cb 0x1a8c0fa8a6114ca 0x11b440a85e10bbe) (w 0x2986178850b0726 0x29ae28589c31029 0x16da3bbc777043d 0x291c45a4a6d8cfa)) (q (w 0x142c1c987211112 0x1ebe3d783d694df 0x298417881f514dd 0xc7c18c822694df) (w 0x298e1678a6314e3 0xb2c16281b713e9 0x29c4390883e93eb 0x1a5c17789e294e7))))) (q (q (q (q (w 0xb3c53989f493c7 0x2032539c04b03aa 0x19fc3754a758862 0x294a53cc47314ef) (w 0x22d44298a7b86a6 0xde453987211112 0x299c07080d10726 0x29845358a6f03ea)) (q (w 0x11e20fac81505e2 0x2302530c35301ce 0xcea533c7210e4e 0x13c09d42238446) (w 0x29ce31285c694df 0xab253ec23f0589 0x1c9c33c4a7f81ce 0x11e43128a5a9503))) (q (q (w 0x20b40fd850d0ce6 0x39c39386370d72 0x20541c9839903aa 0x2a0e35185df0bc6) (w 0x3843128a3308f1 0x7ec41586730a1a 0x2a0c39386b90c6e 0xe4c2f185df0d46)) (q (w 0x18de0ea88150732 0x177c31b872712dd 0x39c51f46378d46 0x28fe31985c69467) (w 0x26fa541c7270d71 0x1a8c541449b8936 0x2a1e0708478950b 0x13ec4bf8a5b105a)))) (q (q (q (w 0x1a7c16a82b10df6 0x18ac31283df0da6 0x178c35186b50ce6 0x76c12d83990726) (w 0x205431b8a850096 0x1c2231bc5df0bc2 0x18dc4df4a858d02 0x1a8c24d85df0d46)) (q (w 0x1cbc003449b8bbe 0x39c09d46378e62 0x7d424d88768e5f 0x126e286847483eb) (w 0x228440a837911a5 0x14342c2473183ea 0x2a2e39088789513 0xbc4436837913d6))) (q (q (w 0xd12398c1f50e62 0xc3c3754a8d861e 0x298e53181da951f 0x1cc2548c0d10269) (w 0x1b4438847318e4e 0x2a5617c834a9527 0x1ae42f1804b139d 0x1cc435b84db0782)) (q (w 0x11b40fa85df0d46 0x115c24b41f58afe 0x1cc6286882c8783 0x222c4e7c4cb0741) (w 0x178c0258a17146e 0x177c35186b703ea 0x285c2468a28942f 0x1adc2f1825b03aa)))))) (q (q (q (q (q (w 0x293a50bc5df0d46 0x1c2412c8641065e 0x28dc5134a298e0a 0x7d42f1804b03f6) (w 0x177c35186b90d6e 0x285e0258a1703b6 0x4e251bc1a503dd 0xcd41a24a4f809e)) (q (w 0x1a8c1c7899a952f 0x266e2f085df0096 0x285a54cc4cb0d79 0x8c0074a178e4e) (w 0x85c34e82990912 0x27d40d9823b058e 0x11940074a9b932e 0xb1c34f81b7153b))) (q (q (w 0x150c54d89ed132e 0xe841ec83dd14c6 0x1af44f184b50996 0x1a8c0ea82cf13ea) (w 0x12c4cb85e10bbe 0x1b74390871693c7 0xf7450b85e30d46 0x27b602583a10836)) (q (w 0x268c4fac3710b91 0x1a7c2328a63801e 0x1a8c15882bb13da 0x285c2f085e30bbe) (w 0x96c13182250442 0x266c1d0841507b2 0xa6453149ed8096 0xf644cb82c714c7)))) (q (q (q (w 0x268a54dc3a1082a 0x2a860078a9f837e 0x10541ec869f08ca 0x27b454d82b70742) (w 0x285c110825b1336 0x12c2ef85e30bc2 0x1c8436e42b78d46 0x1a8c4f686b9056e)) (q (w 0xf741128a170bbe 0xade025899b0742 0x12d423088e70651 0x285c02582b70732) (w 0x4b215bc2250442 0xf7c278869f0532 0x121424384a907f2 0xe6425a8461131a))) (q (q (w 0x12c4cb85e10d46 0x177c35a8a268dbb 0x2a8235ac04b0bc6 0x263616282cb0532) (w 0x19d2159c2b314c5 0x70c23284870b86 0xacc1648a9f001e 0x178c2ef898d0d6a)) (q (w 0x285c4f189970bc2 0xadc12d82210afe 0x1b741d0841507b2 0x19d2159c04b1336) (w 0xacc0ed42b7934e 0x285c025857f13c6 0x7d60fa886a8567 0xc2437442b38566))))) (q (q (q (q (w 0x1ad6071813a8bc3 0x20b236ec30913c1 0x21dc18488e71332 0x239e25a804b08c2) (w 0xe6447386c310ed 0x21b20fac1f5142e 0x20541bc81f511a6 0x239e4d082aa83eb)) (q (w 0x2a2a4c6c0df1421 0x19409c41f583ea 0x264e36189929333 0x4ea4cdc3710915) (w 0x265441b49e181be 0x27b60328a3693c7 0x211e423855110a5 0x2152508ca3110ad))) (q (q (w 0x21da0fac2b303ea 0x7d650b81f505e2 0xace35b8a21139d 0x2252055c07b0155) (w 0x133c35e42f18e4e 0x285e13e89ca939f 0x26fa513c4d70d79 0x7d42ef86a30986)) (q (w 0x1a8c1698a829463 0x2a02531c1f50bbe 0x177c53181db04b6 0x28c41d084150bc6) (w 0x135c4df4a318096 0x7d451885df0d46 0x3b41554a3190ee 0x2a6e18482a894c7)))) (q (q (q (w 0x273a54fc3350e11 0x11842544aa185a6 0x28c42ac89dc9547 0x23405549dd90f2) (w 0x2ae0448152811b 0x2772518c119092d 0x9f41a549dd8e42 0x2a9e16886bc954b)) (q (w 0x1ae2554c9ad0d79 0x12c35181db05a6 0x2aae4ee81f50bbe 0x1ada556c6831379) (w 0x135c5124aaf899e 0x96c02586b70986 0x178c0fa89dd1556 0x1ada0fac6a30bbe))) (q (q (w 0x288c38b841b141a 0x12c27981db04c6 0x1b5c50e8a0e93bb 0x287626886b6941b) (w 0x2834387841b0742 0x177c27989dd03aa 0x21bc02585e30d46 0x15bc4374a2383ea)) (q (w 0x2894506870e944b 0x13cc4ee81d51446 0x178c2ef804b0d46 0x177c35186b903ea) (w 0x178e35186b68bbf 0xaba2efc5df10f1 0x1cb445649dd833a 0x2a9a506c5df03ea)))))))) (q (q (q (q (q (q (q (w 0xd342454a2389aa 0x177c3908a0c944b 0x283623084868bbf 0x1baa54fc565153d) (w 0x1a142dc4aab8a32 0x23b2559c2ad1563 0x2ade0768ab58a32 0x2ae633c83f70ce5)) (q (w 0x126255dc4b50d79 0x175a55ec37f0aca 0x20b255fc4970d06 0x8e41614ac181c2) (w 0x2b0e11e86f90d2e 0x250a562c51908e9 0x1aea0acc15702b2 0x1cb435c4ac7898e))) (q (q (w 0x2b2e2b684a49593 0x2b3623385690949 0x2b3e032805f0ff9 0x1ee43cbc7ed0f2d) (w 0x2aae3618aaa95a3 0x2b4e31e863f1285 0x168256ac6830bb5 0x2b662998ad78882)) (q (w 0x1be256dc61f0dd9 0x10ec2cf4add8c36 0xc5618a8ada95bf 0x2b6e21d856d0b3d) (w 0x2b862b485250b35 0x2b8e35185f30d79 0x67434b8add0b79 0x2a8a56ec2cb058a)))) (q (q (q (w 0xd342dd4aa38962 0x2b9e31286f895cb 0x121a574c37f092d 0x1a4c3884aeb821a) (w 0x2bbe34d82c295db 0x2baa578c69b058d 0xfdc2d04af388c2 0x1cf639e800695eb)) (q (w 0x17aa57bc569094d 0x2be62d485f10d56 0x2ba257dc063076d 0x8941944afd88ae) (w 0x2c062d285d895ff 0x23ba53eca7d058d 0x240974b038ade 0xc3c5554b058016))) (q (q (w 0x16462c88152960f 0xdfc584c5a50bb5 0x2c3636086fc9617 0xf3a587c6c3153d) (w 0x1212588c44b0bf6 0x3b45624b138a5e 0x2c5e2d485e4962b 0x24c258cc6c30e0d)) (q (w 0xe5c5884b1b89a2 0x2c761878aa49623 0x2c7e43b830f1059 0x1c5c389864d141d) (w 0x22e418788389643 0x221c187882e9647 0xf5c4f28798964b 0x1a4c2e549e586be))))) (q (q (q (q (w 0x1a2c38b4b278dee 0xa6409747158e2a 0x9412081c28e2f 0x234601388d09653) (w 0x2882256c4b90959 0x1a9455d4a218d4a 0x2bce25b8af29577 0x23258dc72d1635)) (q (w 0x48455e408d8326 0x2b0e1908ac2957b 0x1a595c5130b09 0x1ccc003473b8e76) (w 0x1e39c80068e67 0x87a39cc773043d 0x1de410f47738eea 0x1dd63c38294843f))) (q (q (w 0xf5a14ac7890529 0x1eb41eb47798f56 0x1e263d883d68f0f 0xf5a3d5c7b307ad) (w 0x1f4c2d343d78f6a 0x1ec63e885a68f5b 0x1b3a2d3c7cf0b4d 0x1fbc36747b38fe2)) (q (w 0x1da63f587688d9f 0x1ce23d0c7eb0f41 0x1fac3bc47398fd6 0x169e3f585a68ef3) (w 0x1e323a8c7ed0ea1 0x1fb43e1478d8fda 0x1f0e3f687d68f6b 0x1dca399c7ed0e65)))) (q (q (q (w 0x1fb43c347738fda 0x1d163f487448f0f 0x1d823a9c7e90ea5 0x1fa43b647618fd2) (w 0x1e663f487988edb 0x1dd23d2c7e90f49 0x1f8c3b147758fd2 0x1e6e3f1879a8ec7)) (q (w 0x87a003c7e3000d 0x1f8c3c4421f8fc6 0x1d2e3e6874a8f13 0x1d6a3abc7cd0ead) (w 0x1f343ce475b8f9a 0x1e9e3e687a68f3b 0x1f223dec7cd0f79 0x1f3439d47c98f9a))) (q (q (w 0x1eae3e687aa8e77 0x1d9a3a6c7930e99 0x1e4c3ae47678f26 0x1dc63c987708ebb) (w 0x1d623a3c7930e8d 0x1e4c3c247598f26 0x1e4e1ed88e08f0b 0x26a39fc60d0e7d)) (q (w 0x694559409b8012 0x237c32583de8f9b 0x1bbc30d85ca8f9f 0x1f4e0d285bc8fa3) (w 0x1f5e0d289550551 0x1f3c3f1c57107bd 0x121447484630c56 0xdac00747cf8a5e)))))) (q (q (q (q (q (w 0x121424584650fd3 0xc2441e47eb8a5e 0xa3c4eb47ed860e 0xaac0d187ef8522) (w 0xda41e847f1855e 0x2ace22588e18c0e 0xb1c53e80210385 0x112c1b683d0965b)) (q (w 0x18a41944b2f8c0e 0x2cc616385c7052e 0x2cce31384450ce1 0xb123f1c56b0fc5) (w 0x1a5c36c8a7d0652 0x6e414c82c6966b 0x2ce6183834a966f 0x112c59dc615079d))) (q (q (w 0x2cfe1838a96967b 0x16ec11783eb1285 0x9ac19d4b418b72 0x2d0e36889d10e26) (w 0x126422f83810e69 0x15743d54b45892a 0xd4c4444b478ac6 0xcd443c4b49916a)) (q (w 0x2d360db82c69697 0x20ae184830f1055 0x15c45a7c43b0b2d 0x2d4e54e890496a3) (w 0x12225aac4fb0b09 0xa41614b57869a 0x116c22c89d496b3 0x2a1e2868a8696b7)))) (q (q (q (w 0x16ea5aec0e10275 0x34434182cb033a 0xaaa5afc47908e6 0x8f44ac4b619302) (w 0x1aea11ec6ff0df6 0x275a4acc6a5096a 0x1c4a5b1c1cb039a 0x90c0e14b658da2)) (q (w 0x1a5c16182c50052 0x2c25b3c6ff0df6 0x152c4ba4b69809e 0x2dae06e813a92eb) (w 0x11ca5b6c54d0b09 0x152c2c24b6f89fa 0x2d925b9c4fd16e3 0x13ec4b84b758d52))) (q (q (w 0x2de627e8b6c96ef 0x35c5bdc11b0269 0x2dfe2b983de96fb 0x1e425c0c6d50df5) (w 0x1d523c8c317043e 0x14045b84b83800e 0xff61fe809496e3 0x16dc2dc81a706b9)) (q (w 0x2e1e0168374970b 0x44c2424b8987f6 0x2e361ff86fa9717 0x248a5c7c38d11ad) (w 0x34c39d4b918a72 0x1941a983b69727 0x2e5e27d8474972b 0x2e66029811f0271))))) (q (q (q (q (w 0x12125cdc50b0b11 0x16c1ae4b9d8966 0x1baa5cfc1f30b7a 0xc0e1818ba18d8e) (w 0x2e8e12782510e0d 0x2e9612782510e15 0x4e40f780370c6d 0x17c07280d70b6a)) (q (w 0x1164219847508e6 0x1f543ed87790f7a 0x16141f384070c46 0x47c4ea4ba78b12) (w 0x2eae3c387b89753 0x2eac5d6c27d0865 0x2ec616c82ca975f 0x14c09c803703dd))) (q (q (w 0x101c5bc8bae9767 0x2ebe1ac85890b0a 0x2ed63bc87d50c45 0x28f25dbc22f07ce) (w 0x8bc5db8ba708b2 0x2e9e2c48585080e 0x2e9c4fc8353175d 0x2ebe02d81ee974f)) (q (w 0x16f25dbc22f1769 0x2eac2194bb98036 0x1aac1c984a49777 0x2efe1178622977b) (w 0x149c5e0c38d07bd 0x12cc5c88485094e 0x1e7a5e1c86b08c2 0x6c5e2c35d0e7a)))) (q (q (q (w 0x118425984a8978f 0x34408c8bc29793 0x16f40f4813b0272 0xea45dd83e307ce) (w 0x101c2a3854b04fa 0x2f2e38e89d09787 0x21cc43c86ab0c8a 0x2e145e7c5a5179b)) (q (w 0x1ee43cb87c3177e 0xea420385470866 0x2f4e0c5834497a3 0xf8c1f38bcf0b6d) (w 0x4ea5e7c54717a2 0x9f45e74bd18036 0x16142c48ba71786 0x8bc2a68bb4974f))) (q (q (w 0x2f3e38e8b749787 0x6742de835713a9 0x47c1a282f91762 0x2f0c2a681310316) (w 0x4ec09c80d10166 0x7844348065085a 0x16242c28ba7080e 0x2f0e3208706974f)) (q (w 0x19da5d3cba710ed 0x1a225eac7070c76 0x8b43774bd78b4a 0x27e25edc61f17b3) (w 0x2e825eec61d06b2 0x29b43734ba185fe 0x250a5efc61d07c6 0x2f7c2038be18a9a))))))) (q (q (q (q (q (q (w 0x10ca5efcba10b12 0x9c45ef4ad195a2 0x2e0c07a4bdb97b6 0x2e9e5ed8ba69707) (w 0x16125edc19d1761 0x2f3443b4ba7974e 0x2f7e01c85da979b 0x2f8e128824d1601)) (q (w 0x2f9602d80e50275 0x2d6a5f3c5a50b71 0x2fa623a847906b2 0x10345f5c4130bad) (w 0x2f4602d8bd097db 0x4ec09c80b30e79 0x2f7a5f7c1e9034e 0x1cd43c14bdf806e))) (q (q (w 0x2fc61f1835c8f07 0x16da5f9c6450cf1 0x69c5dc4bf58b4a 0x18dc5f78bae9773) (w 0x1eba5d7c7d50fba 0x2e645f74bf78852 0xfa41f785bc97df 0x35c069851e97f3)) (q (w 0x1e2439a87c717f7 0x11845ce4bfd8f5e 0x2e1423885b697ff 0xb2434b86fa970b) (w 0x300e1f78bb69803 0x1424288875501e9 0xd141978943043e 0x3440598bb105f2)))) (q (q (q (w 0x7a40d381390276 0x78414f8131033a 0x1554271827704e2 0xcbc3ef8bc2980b) (w 0x2f9c33e89430f0e 0x300c6028bf90b72 0x9c45d384e30aaa 0x1df43ee4bc384ee)) (q (w 0x3d2603cbbf180b 0x1c12604c4fd0a02 0x10a42048b850cfa 0x1d543cf8c091286) (w 0xcbc603821f0efa 0x2cc5d882f9068a 0x69c09c813b01a2 0xa7c098819d03d2))) (q (q (w 0xf9413b827103c2 0xcbc4ba421f8b0e 0x28a25c2cc071806 0x2e142dc8be70cfa) (w 0x19f460385b8970b 0x10243858705065e 0x161c10f83e5170a 0x9dc1388ba71786)) (q (w 0xcbc3658708843f 0x2f0e08f8b82970b 0x302e05985090a22 0x138c6018bb91751) (w 0x11c45e34ba98166 0x2ff45bd873c9807 0x16da606c4e307ae 0x1f1428f4c0f87de))))) (q (q (q (q (w 0x300c1ae80d30f32 0x2ea409d4c0388e2 0xe4c2f24ba98272 0x2f7a608c6450bf6) (w 0x155c5d44c138b4a 0x1e1a5d4c1e9174e 0x10cc3dc87511812 0x305638e88788ea3)) (q (w 0x1c3aa8c0907ad 0x69c14f8b9917de 0x7a409c813b0166 0xd1416f8190800f) (w 0x2e6439a8777065a 0x161c003840b17df 0x9dc1388ba71752 0x4e409d80b3034e))) (q (q (w 0x4e409d8c0b03d2 0x2e9c14f81e9034e 0x2ea65fc8c0c800f 0x1f0c1ae8bbf0b79) (w 0x10cc06b87b90f2e 0x2ecc5d485870ea2 0x16c032813517f2 0x1f245fd47518272)) (q (w 0x16f45df87db175e 0x79c3a883d51806 0x4e409a806500b6 0x1e1a3a8cbf91766) (w 0x2efc2de8bf109fa 0x10cc3dc87970f86 0x2f9c0e8479797f2 0x1ccc3ee876b177e)))) (q (q (q (w 0x7bc09d80b30e7a 0x2ea43cb8586975f 0x5be17e816e8f2f 0xcac5d4c2f90689) (w 0x2c245e64bfb8df6 0x2fba5e6c547081a 0x161c2058c038236 0x1940f38797179a)) (q (w 0x2fe45d98277175e 0xa7c13e82710ea2 0x1f543b481d083cf 0x16f42dd8bbf0b4a) (w 0x79c02d8bd103de 0x2e9c0038bb317f2 0x1bda003c271043e 0x102438241e78c36))) (q (q (w 0x1ba210fc5550b0e 0x1d3a3a8c61f045a 0xcbc1a247978ef2 0x1b842d88688975f) (w 0x29b653686e88b63 0x4e409d80b31785 0x144c14f81e9034e 0x2cc5c14bc38a16)) (q (w 0x30262058586979b 0x1cf41eb855717de 0x302e016800e97df 0x2fba606c6e50b79) (w 0x2ecc27f850f0236 0x1dac196877297df 0x169437281d1068a 0x2f440f785bb0b7a)))))) (q (q (q (q (q (w 0x2f465d98bef00b6 0x2fbe4358bff10d1 0x2ffe17f832d0689 0x155c2c3840b031d) (w 0x2d40c7cbff1286 0x4e409a805b1706 0x13fc287829f17a2 0x9dc5d9850b0a26)) (q (w 0x2e9c0038bc304e2 0x2e9e21883b6800f 0x1d4630f89e70ea1 0x23d424283951291) (w 0x252623084b30956 0x1940688b9d1101 0x2e762308139026a 0x2eca003c00710e1))) (q (q (w 0x1ddc39d87610362 0x8bc5ec4bc38ef6 0x2e7c0d38c0297a3 0x62c2c384290816) (w 0xb6c4a187390f2a 0x1c62205c34b0692 0xcc42054bd98c8a 0xcc40c7440b8692)) (q (w 0x16c0298b83016a 0xa7c2058139026a 0x1b941a5830d0692 0xd2c28784ff0a26) (w 0x7443b8879e816b 0x16c0f9418f973e 0x34c5bd440b834e 0x1dec3c5873b062e)))) (q (q (q (w 0x1940c7478b8e72 0x7b40f98bf917ce 0x2e643c581a1046a 0x102c1a5834905b6) (w 0x1184259891e831f 0x2dee19883488f17 0x2d614f80b5031e 0x7443b5811b0e65)) (q (w 0x2f9c23881351766 0x68411a81ed0b7a 0x142c20582db0f22 0x1bea0c7c29f0a1a) (w 0x63a3c8c6d10e3a 0x2d41a583490662 0x44c5f740b5800e 0x2f6a0c7c82d10d6))) (q (q (w 0x2e7e09d81f301a2 0x2ece23081130911 0xd2409c818b0b09 0x4c45cf4bdb80ca) (w 0x1cd43dd4b9f83c2 0x17c5f4843301ae 0xf9c4fc47bb80a6 0x2a545cf49f987c6)) (q (w 0x101c4fc8be50f76 0x2d6a3ddc5890b0a 0x4e40f88473006e 0x3941db89f90852) (w 0x2a5603283530276 0x2b425f7c7e10c81 0x742568cbf107c6 0x94c3bb85a50eda))))) (q (q (q (q (w 0x8d41a481ed0b76 0x2b445d8819d0b7a 0x2e7c09a805f01a2 0xd2419682f90316) (w 0x102c0f081310696 0x16240038b99080e 0x2d45ed80b50b0a 0x1b2c3834ad1800e)) (q (w 0x121c1fc854297b7 0x305e32589d09807 0x2d40038a950f75 0x4644a440b595a2) (w 0xcc45e147bb973a 0xa7c1868be516fa 0x25261a5834905b6 0x22cc35487bb111e))) (q (q (w 0x1eee1a582f90f22 0x14a429d8b8f07bd 0x20dc44784610966 0x25263dd89c71292) (w 0x151c4a48bcf1165 0x22043dd84fb0b0a 0xd2c17c8b9f00ca 0x2d400383490656)) (q (w 0x1eec19a88b48f77 0x1e05a80070692 0x2d61f183e71199 0x1eee3d587db0c41) (w 0x275a466c7e70c81 0x25265f28b9916fa 0x2a5613b827117fe 0x2762568c6c50dd5)))) (q (q (q (w 0x1e4438e89d10c9a 0x2e7e17f8bae973b 0x2ebe13882770ef5 0x2ec608983231761) (w 0x21b25e1c3330691 0xc8c3c84007800e 0x306e21485869833 0x1c6260ec065076d)) (q (w 0x11842574c1f8d26 0x308e17e83449843 0x250a612c34d0765 0x5a42764c27970a) (w 0x30ae22c84729853 0xeca616c3350e15 0x16942dd4c2f86ae 0x17ec3228ab89863))) (q (q (w 0x12cc2308bbc9867 0x17941338226977b 0x18b434986d50bd6 0xf3a61ac6ff0df6) (w 0x30e62fd8c378726 0x30ee21c844307bd 0xdd261ec5591429 0x30fe242848707f2)) (q (w 0x1be2620c00b0202 0x31040964c438daa 0x12d425484a50092 0xd22622c6a508c2) (w 0x1944344a95952a 0x31262ac88c0988f 0x1be2625c6490bd9 0x313611389d90c5a))))))))) (q (q (q (q (q (q (q (q (w 0x12a425280490259 0x21dc61e8878989f 0x1eaa628c7270e42 0xedc2a68557085a) (w 0x21dc1148a150ef6 0xcb41988b751642 0xf7a5bac32b1696 0x192c4bf4c538a7e)) (q (w 0x2a5443b89d1173a 0x31445ba8b5d105a 0x1cd254ac0070d4a 0x2e665cc8b7d17ca) (w 0x10a421689750f5e 0x21e42ac8b9d8b0e 0x296c6288b75152a 0x1a940988c4510d6))) (q (q (w 0x2a560038c4710d2 0x120a5bac1c903e1 0x23741ef4c4596aa 0x2cac41648dd8226) (w 0x1b640b288dd18ab 0x249c43b48dd8d3e 0x121415a82bd11ba 0x31141ef83fb07f2)) (q (w 0x256451085f90b56 0x1a9439085730aea 0x118425a8c410a8e 0x315e62a887691bb) (w 0x106c004812d0955 0x13bc1fc857b06ea 0x311462b8113090a 0x118462085470afe)))) (q (q (q (w 0x151c3608708988b 0x108c0ee826c98af 0x13bc1ba83df0012 0x121c31586650cb2) (w 0xac415a86f90df6 0xa5c19e8c4d12b2 0x17e42d58c570d3e 0x2d2c62287271442)) (q (w 0x1a9409888dd10f2 0x121a0eec4b508c2 0x1e42136c4851316 0xc8c2b9857518a6) (w 0x21e45a58b9c8563 0x151c50a88770562 0x7744358b5d105a 0x1c0f08869152a))) (q (q (w 0x1a4c2f341dd988e 0x17e439086450e1e 0x1c3c34985e48563 0x17e4158864503ea) (w 0x144c54742b18e42 0x15542a587aa867b 0x196622c8b6e8a97 0x1622332c27103e1)) (q (w 0x121246ec509085a 0x28824c5c461096a 0x1b0c19e4a8f8e42 0x1c9c1918964952b) (w 0x2e7638d892696df 0x12ba622c42f0b11 0x21da623c11906f2 0xbe453c4c4d8a16))))) (q (q (q (q (w 0x90c31c4b5f96be 0x5e405386750592 0xb24594817e814f 0x5f414180ae82ff) (w 0x324053817f14e2 0x2a2c00340a78532 0x1cc053800e815f 0xf3c2bd84210846)) (q (w 0x14ec5e084a50956 0x20b40c781130a52 0x118447a846d0752 0x1a940f0857f089e) (w 0x21da053c7fb097e 0x2bc053886b187a 0x77435987270e42 0x25740c740a7800e))) (q (q (w 0x21da057c46d105a 0x1c9c545817d952a 0x23d2053c007014e 0xddc1e6417f88c2) (w 0x99c0ed442392c2 0xf3a54ac5eb0bca 0x1a039c073089e 0xf40454c3d8e42)) (q (w 0xe3421c84ab079e 0x1a940f08131015e 0x12fc0bf84610752 0x22c393817c8117) (w 0x3144435408b90f2 0x1acc0ee8c3d0116 0x22e053809f000e 0x27e1e78023078d)))) (q (q (q (w 0x121a053c377078d 0x2d6416240af8202 0x22c30886bc82fb 0x77400384bf0d4a) (w 0x1ace5c68b9c8117 0x20b25acc03d0791 0x13ec2868b8d92ae 0x22c30886b6987b)) (q (w 0x1c35281dd097e 0x22e234800e800f 0xbd20eec6c30e09 0x14e44754c518c96) (w 0x1c4364c538c56 0x44c53882c4800f 0x272635089c898af 0x4e25d3c061174d))) (q (q (w 0x9d45bd4c5980aa 0x3176186834a98b7 0x2faa62fcbe30691 0x18742db4c6186fa) (w 0xfec1ba4c6386a2 0x319e1be83b098cb 0x1f6a5f6cbed0b0d 0x31a6310835f0f3a)) (q (w 0x175a635c22b04fd 0x2fb4636c409080a 0x934580887297db 0x1f7c3214c6f84a2) (w 0x2d7e1a98b5e98e3 0xd2a639c6450ce9 0x31de1868c7584f6 0x1bba63cc5570b0d)))))) (q (q (q (q (q (w 0x15cc2524c7b8c36 0x31fe11981ac98fb 0x11e2608c6a91821 0x179a640c35b01ca) (w 0x1a8438085e50bbe 0x320e20e83a28bbf 0x321635284c30d75 0x70a643c7d50c41)) (q (w 0x132c4984c8986d2 0x322e21885869263 0x1aea646c1050589 0x1c8c4c14c8f8e52) (w 0x324620d83a69307 0x1894649c72b0ded 0x325e297848a992b 0x19ea64cc6250ded))) (q (q (w 0x13544c14c9b8c4e 0x327e30d85b6993b 0x3286081807b02a5 0x3a651c7270d75) (w 0x154c2c24ca580ee 0x12a420d83a2994f 0xb42e081c29953 0x53401e81529957)) (q (w 0x32261b58c88995b 0x32be31b879506bd 0x171a56acad51185 0x1ae2658c629037a) (w 0x17e435c4cb38d46 0x17940fa85e6996b 0x32de2a9858683eb 0x27aa65cc5a90b8d)))) (q (q (q (w 0x10a43cb4cbb86fe 0x32f630286b88f2f 0x16a42e24cbf8e42 0x11842554cc18be6) (w 0x331607e800e9987 0x32f2644cc890915 0x16a40fa4cc78e4e 0x1ae2664c6a30be6)) (q (w 0x2ed2665c6a30be6 0x48c39e4ccd8466 0xf5c5a28ccf823a 0x23ec6634cd18f5e) (w 0xe4c1e348fb8c4a 0x11842414cd3897e 0x32ae53e8caa99ab 0x169466bc3530b75))) (q (q (w 0x13141b4848299b3 0x32262628c8899b7 0xb1a66ec4b112a5 0x14bc37f4c899912) (w 0x3386225867a99bf 0x1612662c10f1989 0xd2a671c4ff0a92 0x167a5e8c30d17a2)) (q (w 0x339e25c8ce58896 0x33a627184e908e9 0x1212675c5a90d3d 0xd22676c4830056) (w 0xa646054cef84fa 0x4d2678c2cb058a 0x1cb42cb4cf381be 0x33de2a88a8899eb))))) (q (q (q (q (w 0x165a67cc4c91209 0x122a67dc44b0972 0x167267ec11106d6 0x34063958cff88a2) (w 0x1a9c328838f0bc9 0xb340dc82ca9a07 0x1a9c322870e9a0b 0x342618483449a0f)) (q (w 0x1c52685c4270b31 0x343e3258d0d8ae2 0x702688c6ab0955 0x1aac48f4d138486) (w 0x34562e18488923f 0x1bf268bc369090d 0x27c0534d198a7a 0x112c25c862b014f))) (q (q (w 0x18c437e4d1b99c2 0x252e169894a9a3b 0x167a68fc7291309 0x106c2554d21887a) (w 0x12d42544d238952 0x18444e44d258d4a 0x298e1838a629a4f 0x121a694c4c71625)) (q (w 0x1212695c48507f2 0x18ec2eb4c039806 0xbdc17987129a5b 0x34be2fc86b685ef) (w 0x17cc2f14d318d46 0x34ce296848a8bc7 0x34d639186a10d6d 0x34de25280490951)))) (q (q (q (w 0x129a69cc0990321 0x12d469b439b8736 0xdca69dc6a508c2 0x119c1ef4d3d92ca) (w 0x258425584a7082e 0x11c35284bf079e 0x1cb435b4d3f807e 0x12aa6a0c6a50976)) (q (w 0x18d40e04d43808e 0xac635182b09a8b 0x1ada6a3c2bb0b8d 0x23a464b868f0b7e) (w 0x189431583749a93 0x252e26b894a9a97 0x2e426a6c77f04fd 0x256a6a7c4610966))) (q (q (w 0x118425b8d51820e 0x355621c83d09aa7 0x1a5437d4d5786ee 0xb1410482c89ab3) (w 0x1a2c34a8d369ab7 0x357e0b986fa9abb 0x166257acaf50dfd 0xd941e44d618882)) (q (w 0xda42454d638882 0xf7a6b3c10d1acb 0x165a494c4ad1252 0x11942424d698ade) (w 0x310e3128c429ad7 0xe6a6b6c25d0ced 0x35be2b6839b8256 0x24a2597c07f165d))))))) (q (q (q (q (q (q (w 0x1dc09583951ac6 0x358e2328d169253 0x13e26b8c56912f1 0x1c526b9c56b0dae) (w 0x1bda6bac4170832 0xfcc1fb84830d2a 0x1aac1c985ec9aef 0x35ee13e83409af3)) (q (w 0x1af26bec4671a6d 0xc243774d7f8c02 0x247e234891e9b03 0x1a9454a8d3f0bd5) (w 0x34fe2d485ff0726 0x1ac634886b10589 0x2c26c1c1071315 0x2502058c449011e))) (q (q (w 0xc8c5734d858646 0x10e433c4d878da2 0x19ec20c86729b13 0x4ec4d485889b17) (w 0x36361b483c69353 0x363e1c684390c0e 0x19ca6c8c19d0b99 0x78430c4d938c9e)) (q (w 0x365e1c783ce9b2b 0x19e26ccc32b1a11 0xe8c2524d9b8c96 0x359e2668d669b3b) (w 0x254e08684b712a5 0x12a266ac36919a9 0x1a642e24d9f88ce 0x172468985c49b43)))) (q (q (q (w 0x112c1e84d138d32 0x369618383449b47 0x5326d3c0fb1ac5 0x1cac4a04da9832a) (w 0x189438e86f69b57 0x95c3214dad8da2 0x36c638d86ba9b5f 0x79a6d9c4cf0d75)) (q (w 0x1ae20f3c5b709f6 0x9f40f94db58e42 0x36e629784829b6f 0x36ee297871f11d5) (w 0x15ea6dec10d058d 0x17e45414dbf87b6 0x6e407c82c69b83 0x305e2b88c169b87))) (q (q (w 0x1dba6e2c2e50685 0x17226e3c4350f7a 0x10ec628447f88fe 0x22a628c72507b2) (w 0x1aac25384a9073e 0x6e414b82c28117 0x192414086729b93 0x8526e5c6ff13de)) (q (w 0x289a6e6c1d50502 0x1041d34a278d46 0x373e1e383d1083a 0xf5a6e8c6a70bc9) (w 0x1e2a6e9c3ef09c6 0x1a9c2f6478b8d56 0x131c35b4dd58c8a 0x376601681c09baf))))) (q (q (q (q (w 0x171c6edc5c5047e 0x250437b86931bbb 0x73a6efc7270c4a 0x37862eb85db04ae) (w 0x378e06d80ef0e79 0x35c26f2c50b14f1 0xf7a6b8c52308ce 0x89a220c4370882)) (q (w 0x1bec37b824705d2 0x31415a829c9bcf 0x1fbe3f782aa856b 0x31f6354846718f9) (w 0x172a6f4c3110dd5 0x14b449145cb8c6a 0xaa411986ee8c6b 0x1eac36743118622))) (q (q (w 0x37ae2a888ca9247 0x26462b283351321 0x2d326f6c4fb11e1 0x12cc0bf4b4d822a) (w 0x37be090899082ff 0x16e26f8c2f9152d 0x248424a4df38c36 0x37d602f813a9243)) (q (w 0x254a6fbc62b124d 0x78416c4df98a5e 0x11842598d169bf7 0x19143538a929bfb) (w 0x380621385869bff 0x3212701c00906e9 0x184c6da4c8585a2 0x260e25d89829c0b)))) (q (q (q (w 0x1c126d9c2d11b65 0x23b2703c6c30aa2 0x18843744e098a16 0x312e0ea8c4a9c17) (w 0x3622706c3ab0b05 0x132c6934d898c96 0x28c61bc8a309c1f 0x24ea2efc6450bbd)) (q (w 0xbe44b8493b89a6 0x2ae26980aa9c23 0x1222709c5370df5 0x3445124e158d2a) (w 0x385e044814a944b 0x13242978d591625 0x386e20b85a09c33 0x147a70ec6c90d11))) (q (q (w 0x13142d04e1f87ca 0x19fc4de4e218896 0x32d2711c21f080a 0x17e42ef4cb58e42) (w 0x2dde17c8b768bbf 0xdca48fc129123d 0x111433d4e25805a 0x14cc57a4e278c56)) (q (w 0x664228859e95eb 0x11842588b129c53 0x38b65aa89409c57 0x37fa692c4611a49) (w 0x1a846d84dff8e3a 0x33562598cd49b63 0x32d26d3c4cd1b4d 0x130448f4cb58d4e)))))) (q (q (q (q (q (w 0x2ace2628ab2923f 0x7d25a8c72516a1 0xfd46bb41f58d46 0x23ee39388fa9aef) (w 0x361a597c4d3165d 0x17f46e64d878e3a 0x289e2ff8a269b9b 0x370a6c7c4b31b1d)) (q (w 0x17f46254dc3859a 0x1e4e29387929897 0x2cd23f5c4c50fd5 0x14545ee4b358da2) (w 0x1ace36886b297bb 0x1f3a494c4c11251 0x8ac3a847cf8e4a 0x2f663538bd88ea3))) (q (q (w 0x346a644ca7d1911 0x17f46e54d1b8e56 0x17a434685ec9b97 0x17b63508cbe8bd3) (w 0x310265fc2991b85 0x1c6c3594c4188ca 0x27e61f289f88d67 0x2d26e1c6051bbd)) (q (w 0xac21140b58a2a 0x14241eb4ddf879a 0x16944f84e2f89fa 0x37606e8b9293e3) (w 0x34525c9c5371b09 0x1bec37f8c010d2a 0x345608983230a7a 0xf1433c864f07bd)))) (q (q (q (w 0x70c1ba82090406 0xb14113802d07f6 0x1b4c12184850912 0x1bfc34a86970daa) (w 0x44c19189571802 0x274c40b42098a7a 0x2ddc3e943c5959e 0x7b24e9c7d7147a)) (q (w 0x6ac1564acf97c6 0x38c622b8a3c9b0b 0x38ce0e6805303dd 0x33fa71ac71f13a1) (w 0x2e5c37b4cff8e4a 0x61400581649c6f 0x255a594cb290386 0x2a0a71cc6d30a56))) (q (q (w 0xfec37f4e3b8c26 0x2bac6558dbc9c7b 0x43435d868f0d22 0x3892655c4cf05a2) (w 0x17142e38e3f87f2 0x38ba720c62511f6 0x28f4721c4771bc6 0x117c08e84969c8b)) (q (w 0x17041ba4e4786fe 0xdfc2eb45c1805a 0xc8437f4e498b4a 0x14cc1ef4e4b8c5a) (w 0x165a727c5231c9b 0x38a2728c44b098a 0x3232729c56f097a 0x47424a4c8d859a))))) (q (q (q (q (w 0x395e1c289d49cab 0x39664658493023a 0x265c24483bb0909 0x145452e84728777) (w 0x18dc3a780f09cb7 0x397e11581b09cbb 0x228a730c3750911 0x229a731c5590aa6)) (q (w 0x8cc3114e658b4a 0x399e34185bb0b6e 0x274270dce1b0b35 0x14d42ce4e698e36) (w 0x12c46dc4e6b888a 0x10dc2b8859c9b73 0x39be18686ea9cdb 0x39c601e8041094d))) (q (q (w 0x39ce35583931599 0x39d6364855b0e09 0x39de090855d0929 0x235273cc7a90715) (w 0x10f41ef48d5851e 0x1a642444e7b888e 0x161c1f285849cfb 0x26fe35289be9cff)) (q (w 0x3a0613784270cf5 0x328a741c4291285 0x12dc44f4ca38d4a 0x133c40d4e859046) (w 0x2062742ce85096a 0x1252743c88b0986 0x1e243e34e898232 0x73a746ce1f1d17)))) (q (q (q (w 0x2cc5ef873b0ede 0x3a461c185da9d1f 0x3a4e5dd827b1285 0x3a1a74ac5871cfe) (w 0xaa2743c6af1d0a 0x22410b4e97834a 0x5940c24e998c2e 0x960058029004a)) (q (w 0x59612182390ce9 0x1ac0c2c6370e81 0x6bc39d87648e83 0x1ae435088789d37) (w 0x1ddc3b681ce9d3b 0x39a63508e689d3f 0x1c2a750c87910ee 0x13944914ea38ac2))) (q (q (w 0x1612491c68917d2 0x22ea752c54909fa 0x19c2753c6a10d46 0x2852754c62b0886) (w 0x10144ea4eab8aa2 0x10a41bd83b09d5b 0x3ac6312867a9d5f 0x150271ec3f91c79)) (q (w 0x3ace37c86ff0da6 0x17a275ac1a50559 0x6474d4eb79482 0x124a74dc2a90556) (w 0x1eb275cc56106f6 0x3aee1bf83811bc6 0xc9a75ec1210269 0x17aa75fc221044a)))))))) (q (q (q (q (q (q (q (w 0x3b0635581d7073e 0x3972761c4c10109 0x15243d74ec58166 0x9443204ec78a9e) (w 0x146407688e69d93 0x3b361a789d49d97 0xdac08584cd0915 0x3b4602083a09d9f)) (q (w 0x1792769c5f10bcd 0xe2a76ac5e70096 0x2b4a76bc7af0f4a 0x3b6638388c90abe) (w 0x1c4276dc0e7026d 0x1cf473c4edd8d4e 0x171c6ec85c49cf3 0xac061800e9bb3))) (q (q (w 0x36e62308db88187 0x3b7e297846119d9 0x11e2572cae50911 0x8d42dc4ee1854e) (w 0xc143be4ee38462 0xa445b14ee585f6 0xc344a14ee7851e 0x3bae1a989f09dd3)) (q (w 0x1a256ac37f15a9 0x8c41a54185830a 0x1b1428186e69ddb 0x3bc634882c29ddf) (w 0x7b2779c06503e5 0x12c6a14ef596c6 0x3bde2628b3c9a87 0xe8a77cc04b03bd)))) (q (q (q (w 0x1b0c3744efb8096 0x3bfe08682c49dfb 0x3c066f0873b0edd 0x11ca781c5510b05) (w 0x39c5b04f0588ae 0x3c2634388c29e0f 0x2d7a785c35308ed 0x31fc2db4f0d8a16)) (q (w 0xa3c1544c7f8b76 0x155431e87049e1f 0x39c1a98b609e23 0x30ae2818c2a9e27) (w 0x17540f74f1586a6 0x68413b81f29e2f 0x2eae5d584349e33 0x3c6e0d3835b0b75))) (q (q (w 0x3c760e683871611 0x9fc02e80550f05 0x2f6e1978bda8f07 0x3c7e09d805b0e75) (w 0x1cd2790c44d0b31 0x138c3734f2388be 0xbe437f4f258d8a 0xccc197877a9e4f)) (q (w 0x3cae20783d69e53 0x3a0a4cdc1111335 0x25d413b82711cfe 0x3cb619a89cb196e) (w 0x250a797c67d0bb1 0x143c62244098812 0x94c12c85d8988b 0x3a460e68e909e63))))) (q (q (q (q (w 0x3cce62d842b1285 0x245a79ac4270791 0x281248bca3d06a6 0x1cd2502ca630d0e) (w 0x48c09b4f3781de 0xec0f84f3980a6 0x3cf61c580351e77 0x3cfe1a5830b1e51)) (q (w 0x124c7a0c0391d89 0x7ca7a1c4571196 0x2d927a2c011034e 0x8c43bd4f478e3e) (w 0x7cc39d825305b6 0x48c1a4834b03e2 0x3bb40d84f498266 0xe1c24b4eed83da))) (q (q (w 0xf027a5cccf0e7a 0x7341c381f10062 0x1e747948ea28783 0xd0a7a6c35f13ca) (w 0x3d3e14a82e305ba 0xd642398dd30b6d 0x125c20684eb0f5e 0x39422b8f491196)) (q (w 0x1cd47a7868901ae 0x39422b8f4b0e76 0xf062d283c101ae 0x11ca7a8c72b1309) (w 0x190a607c359181e 0x78c5808b09081e 0x1f743f38bbf17ce 0x156c5c24f5397c6)))) (q (q (q (w 0x2c0431e877b07ae 0x3d4c5df8be703c6 0x9dc7a5873b0fba 0x3945dfcf1d04e2) (w 0x115c2d28c0f01ae 0x78c2098b009eab 0x140c2dd87af1cb2 0x115c3bd8ba108e2)) (q (w 0x1cec2d2827104ee 0x3d5e06b80e50e6a 0x169478e8c0f1eaa 0xe145f54f5588ae) (w 0x6845694beb9cb2 0x1eba7accb0103da 0x2fae22b873517d6 0x3d6e3c487c70a39))) (q (q (w 0xf341e5844b09b9 0x3d7e1ea851c9ebb 0x3d5414f83c11d79 0x14c79d4f559d7a) (w 0x3cee667873d092e 0xc5e12983170681 0x3c640f881d1043a 0x10341c54f198266)) (q (w 0x103479e4f61892e 0x3d2422b88cb092e 0x39422b8f3b0f52 0x3c644654f4981ae) (w 0x1e3c3b5850309c6 0xdec39a873307ae 0x28f44fc8a530702 0x3cec7a48b9506a6)))))) (q (q (q (q (q (w 0x394070829f08ae 0x484465478f81ae 0x3c640908f609e33 0x39422b873d0f52) (w 0x14c09c4f4981ae 0x3d247b1c1231ec3 0x2b462818ad09e93 0xdec39e87bf0869)) (q (w 0xd4c4fc8a530702 0x35c0728f49172a 0x2ff23c7c78f04fa 0x28f41c089f909c6) (w 0x10340728457172a 0x3d967b087349e93 0x1e3e75e8f550f1d 0xf046078f57177d))) (q (q (w 0x39422b85a51e3a 0x13f43d743c181ae 0x124c73f8585080a 0x16225dfc4570b0e) (w 0x3b1c7aace2f13f2 0x333c39a8bbf0a9e 0x19473c4f578246 0x125c09c854f00a6)) (q (w 0xf0422b8f571196 0x35c072829f0f1e 0x39dc1eb43c19d7a 0x303c0908497070a) (w 0x1e3e22b85a51e96 0x1ea41eb8f150715 0x3da66f788529ecf 0xc8c29b8f6b925e)))) (q (q (q (w 0x3d9e39e8f669edb 0x28aa7b7c61f0dd1 0x21445ee8f67006a 0x232c24b840d1eda) (w 0x115c424878f0242 0x38441480d701ca 0x11ca1e0c3c11d7a 0x1cf471783d706b2)) (q (w 0xd42a785490f1f 0x3d5c09c88cb092e 0x3af407280d70782 0x27e47b343c188ae) (w 0x103473c8b951e92 0xa527a4c0d701ca 0x9340e842e385c6 0x7ca7abc1ef03e6))) (q (q (w 0xec0f74f6780be 0x48c02984971edb 0x3dce3e0851c9ee3 0x86e0d8821b0529) (w 0x1bf637e86c10e09 0x22b45c9c72b1725 0x361c43c4f75916a 0x382a7bbc871105a)) (q (w 0x250c3ea8e0b8d8e 0x1ba27bcc5030ef2 0x8640e84f7b8d8e 0x3d5c72f81b103e2) (w 0x28e420383d69efb 0x124408e8ccf195e 0x1de47bc8f729473 0xfa45f28a389eff))))) (q (q (q (q (w 0x3c646748f3908ea 0x4d422b84770782 0x382e17f8e0a9473 0x3cec39e8e5f1ee1) (w 0xb7c0c64f398ece 0x2ebc04c832d068a 0x1b3c344418d84e2 0x3d3c16d85d305bf)) (q (w 0x6341a583491dda 0x1d2439d8e790eca 0x28ac5cc805300be 0xf5c28a83e5183a) (w 0x39406b8f39092e 0x15942388457053e 0x3c6424b840d09c6 0x115c1e08a390242))) (q (q (w 0x1dac3b28f7c983b 0x20fa79dc7330e76 0x3d727b8c8c11eea 0x2f443d94f5d8c0e) (w 0xb6c2e98b630d12 0xd2c1a48eed1e9e 0x1d2402f8e77031a 0x1cec3b28f391732)) (q (w 0x115c24b80531cf2 0x19414f80d701ca 0xf0460e85651456 0x48424b840d1472) (w 0x7c251ccf1908ae 0x32ba60ec1ef1cbe 0x4ea7bac015075a 0x3d744224f81802a)))) (q (q (q (w 0xd34515804f075a 0x4c4246846d0d5e 0x125c1bc83c11096 0xf0651c84570242) (w 0xf5c39e80350271 0x3d762718497081a 0x145442883231ed5 0xf0423984fb1eba)) (q (w 0x20a406b80e51092 0x4844658ebd01c2 0x16221e0ca3908ae 0xf5c717847307c6) (w 0x152409c80350e7a 0x3af406b80e50782 0x232c22b8497081a 0x3cfc1a443c18242))) (q (q (w 0x3cfe5c28a39975e 0x6947aec307055d 0x17562ea870a9ed7 0x3e0e0ee840f1285) (w 0x1cf27c2c3851285 0x3e1e73b83d71ec6 0x303c2d28f611e91 0x48424b840d1f0e)) (q (w 0x1bda7a4c0d708ae 0x219c38f86d111f2 0x28cc42e85370aca 0x23e60738f4910ca) (w 0x2f443b28b631dd9 0x1d2439d838b031a 0x194029805f0a2a 0x2ffc24b83d71732))))))) (q (q (q (q (q (q (w 0x4842b18e771456 0x35c0738f390f52 0x3c647a488f908ae 0x1d265f28ebd0782) (w 0x39447cc735177d 0x232c08e81231d7a 0x3c6620285869ddb 0x154c7764f399c5e)) (q (w 0x6a415747498e92 0x13947954eed860a 0x1cec79487090e16 0x232412c8f829e57) (w 0x39c75e4f4983ba 0xf043a488411ec3 0x3e0e2728a9e8783 0x3dba7c3c7ab1e7d))) (q (q (w 0x3e1c7b94f6f861a 0x1cac49d4f738ef2 0x103c19a8ea29f0f 0x115c24983e91ee6) (w 0x2ec5eb838a9d47 0xf5c3d7873d0f4a 0xe40ee86c3081e 0x11d41f48f831d46)) (q (w 0xd4c1ad88cb0926 0x3d3a5ebc45708ee 0x2ec39d873d1ea6 0xc5a751c5a50d12) (w 0x7b40e8821d0432 0x16cc7ab806904fa 0x1a243c687710e8e 0xe2c05d87a30f52)))) (q (q (q (w 0xc5e01c8ea31cf2 0x141428183e90926 0xf0422b83d509ca 0x16ce1a9835b1196) (w 0x2c023a3c3c11029 0x190c5f3878d83c6 0xb941a18ea3976e 0x1a24491821d05fa)) (q (w 0x2ec1c5851d0b4a 0x1cf43d287c10fbe 0xf5c3d787790f0e 0xd6c01c847507d2) (w 0x87622b847706a6 0xb962fd844b078d 0xd3452d887309a6 0x3d4e5d783409e9f))) (q (q (w 0x115c24983791e9d 0x1d1c10e83850b5a 0x2f5c23a84770b66 0x21bc22b84931196) (w 0xf5c092873c843b 0x22ea7a7c039070a 0xd344928b4905ca 0x20e27b9c3530b5a)) (q (w 0x134c49d82e5032a 0x3d3c7b988690e4a 0xde41f4834d09f6 0x115c249835306b6) (w 0x2ad443785b31196 0x11d45eb8747043a 0x1a2210ec45708ee 0x139473a838b0ba2))))) (q (q (q (q (w 0x3cfc28e45b387aa 0x1e643d087c50b66 0xd7c05d87950f3a 0x124c01c83e9195e) (w 0x1d7c3b68f7c8ba3 0x19ea3d0c7790f5e 0x24223e2c6250c0e 0x4946574bd78e3e)) (q (w 0x3dce3b88f7c9e9f 0xdec1d6837f0f41 0x3e262b583de9f07 0x27941d6837f1ef9) (w 0x3e2e1eb87710ece 0x5400e8f171dad 0x7742078f8b06aa 0x1d7c7b94f178a06))) (q (q (w 0x17423d6c5a70f5a 0xfa454f84e51f06 0x115c46584930072 0x7442d98f848ba3) (w 0x1dcc3b587770eea 0x2e1413b8baf0f4e 0x740f981ef049a 0x17440018355002a)) (q (w 0x115c249803907d2 0xe41f48f171196 0x16ce46584570926 0x174601c83e91e9d) (w 0x1eb434484e50f41 0xdfc3bacf3b0176 0x17462e8837b075a 0x1e8601c83e908ae)))) (q (q (q (w 0x217a3d6cf7710ed 0x2f5e432886717ae 0x6423d6c5050f59 0x147404c8159065a) (w 0xf5c4a187c10e9a 0x2f5c42e40998ef2 0xcb40ab819097af 0x1dac3da87730a3a)) (q (w 0x26420883851eae 0x7bc12680390f5a 0x2f5c0f9827704fa 0x232c3d08015003a) (w 0x115c24983e909f6 0xbfc7bf40998b66 0x3dea0abc5031286 0x382c3b945b385fe))) (q (q (w 0xe147ab876b0f86 0x7bc126827702ae 0xfa400a801d03e6 0xe41f484570ba2) (w 0xd541bd89d48ba3 0x26455a85d08f43 0x115c249847508ee 0x3caa04cc21d1196)) (q (w 0x3c644a1421d8e7a 0x250a2e8cb8504e2 0x17423d6c3850396 0x3b8c1a545d184ee) (w 0x13f42d28f590f5a 0x382e78c8ed68f87 0xe45c285d10f86 0x13f446584570926)))))) (q (q (q (q (q (w 0x3a8a2e8c35307d2 0x9c43d58ed70fca 0x21e438e8b8c8f87 0x32da3f2c8790da2) (w 0x1f0e3e18b8d880a 0xc5c36782e11b89 0xe43e18b8d0f56 0xb861708688862f)) (q (w 0x115c24983e9062d 0x143428584fd1196 0xf042e8835306b6 0xdec1d68774862f) (w 0xfa422b88c306aa 0x2eb40f945d18072 0x1edc00a801d196e 0x13f41f4877913ca))) (q (q (w 0xc5c2e88b8d0d9f 0x26446584570926 0x26622b847508ee 0x3ac282851713a9) (w 0x4400c81f2862f 0x3d5c19a85d48ba3 0x9c413b87770eda 0x4400c85d103de)) (q (w 0x1c7c4c245d58072 0x1dd6368886f105a 0x2eac1db47c390f2 0x1c9449d886906f6) (w 0x21e4437882d032a 0x205443b85150a06 0x442e8827d0f86 0x124c23884fb1e86)))) (q (q (q (w 0x28c03447c388ae 0xcb40e88baf03e2 0xdec1c281910662 0x1dac18b84050822) (w 0x5ac399873b0e86 0x2cc3e180eb02da 0x232c22b84930072 0x5ae2fd8dd48147)) (q (w 0x1b44407871d12ad 0x1f0e3f2887682db 0x3cfa3f2c76b1ead 0xd3c1eb4b8d8e76) (w 0x9ce13987769757 0x2eb60cf8305055d 0xabc0f9833f1509 0x2a1600a801d055a))) (q (q (w 0xc140f682570eed 0xcd41a1870b054e 0x36c39a873b175e 0x2a1410e4dc581de) (w 0x87623b8bad07d2 0xe42ea8b8d1d89 0xf0404c8b850166 0x175646584570926)) (q (w 0x2a160cf822d055d 0x2a165428ba50eed 0x1c2420786c907ad 0x3b8c7ba4b8d8e16) (w 0xab415781f30d0a 0x2e3419c8777033e 0x2e32542cb85150a 0x3a8e138833f0efa))))) (q (q (q (q (w 0x1c2c364840f1eb5 0x7440f84f178e12 0x1db41af83ad06fe 0xccc79487770f3a) (w 0x3a8e5318ea31e2e 0x38726e2cb851b89 0xd4c1a787a11d76 0x3cea70ec0db08ae)) (q (w 0xf1a795c01b06a6 0x3cee269844b0c0e 0x1f3415782350c45 0xfa45424f3f834a) (w 0x1cf439a847508ee 0x232c22b84930072 0x1f4c5bb87d6950b 0xdfc7ab4b7788e6))) (q (q (w 0xa445424f4f875a 0x11dc0d2835b055a 0x2e147514f5988ae 0xfa446584930072) (w 0xaac22b847508ee 0x140c1808f489d47 0x2a1414882ab1d46 0x124c0d181a5033e)) (q (w 0x115c23a847707d2 0xab4148821c9d47 0x124c01c8ea3043b 0x3a8e22b84751196) (w 0x124c75180391b89 0x37162ea88cb08ae 0x1ddc3d6876d1ead 0x230c4f24ea383de)))) (q (q (q (w 0xb6c38448c5918a 0x95c38542db8d96 0xeb45d281f11e52 0x13f476b87ab1286) (w 0x3d3216dc2db0a12 0x231416d840f06f6 0x67c54282910556 0x232c24980390346)) (q (w 0x3d6428484fd08ee 0x11d410e845708ea 0x232c22b84930072 0x378c79c8584843b) (w 0x115c2498039043a 0x8766e285d51196 0xb6e43c890914b5 0x17c432285a91ba1))) (q (q (w 0x2ebc19883428bab 0xa3c15086cb8eee 0x1e843d884e50d12 0x1cd439d8caf06fe) (w 0xfa422b81a3034a 0x6140f942a18072 0x1dac5d78c5b1e9e 0x1cd4399873b0eee)) (q (w 0x139c69c48c58072 0xcfc751874b07aa 0x7cc1268baf04fa 0xa3c462801503de) (w 0x2eb415082ad055e 0x11d423b803907d2 0xa8646584570926 0x1de43cd837b06bd)))))))))) (q (q (q (q (q (w 0xfa428e87c10f8e 0xdfc3d587b087ab 0xe142d3474b86f6 0x1d2c1af89e50f2a) (w 0xfa41ea86e30d12 0x1d2c3d582de87ab 0x49415042df86f6 0xa861e080991196)) (q (w 0x169e39d87350d95 0x139c2d3832d05cd 0x67c07780db09ca 0x24ea365c2a7054a) (w 0x13943d9479b832a 0x1ece154868905f6 0x2a1628a85030f5d 0x20da139c27904e5))) (q (q (w 0x20ba13cc8a50a6e 0x173269cc87f0a6e 0x169a6e2c6250c0e 0xa3c1518baf046e) (w 0x6140f742378e76 0x1cd43bb8273049a 0x169e1808f0e84e7 0x3a8e19683310eed)) (q (w 0x25c12a818503e1 0xbf40b487770322 0x25e39a8ea30682 0x5a64348f3b10e1) (w 0x6161bf83ad1e55 0xd0c1f281e9076d 0xa9c3658ea30a3a 0x378c3e580ed033e)))) (q (q (q (w 0xcc40e8425588e2 0xa8c5d781ed0686 0x9543d986cb851e 0x3aec1bf8de308ae) (w 0x1ece751834484ab 0x3c3e39a819f054e 0x3cae01c80b301de 0xd2a1e9c3d31ebd)) (q (w 0x7b42e986890546 0xbec14782e69e93 0x3d2413b8baf1d46 0x1cec39a84e509ce) (w 0xbec5d78ef485cf 0xfbc11b82a9060a 0x1cec173851d07e2 0x95479583d31cf2))) (q (q (w 0x1cec39a80ed08ae 0x1ccc3b58de30f96 0x956059803901de 0x18841a18f7b175d) (w 0x1b2c15442e79d46 0xf5c1c282e7033e 0x9541848ad10a2a 0x378c3ee873b0e6a)) (q (w 0xe407787330ed6 0xc1431142558166 0x1f4c3eb8bf90612 0x1f742388255034a) (w 0x3d4a12ac0391bc6 0x1a243d08ea30d9a 0x3d3c0cf82a5054e 0x1cd422b8ebb069e))))) (q (q (w 0x3bc399876b0e76 0xfc60598f0e85cf 0x139e18282fb1189 0xfb41f882370552) (w 0x3bc1738caf07d6 0x3d2211bc0390166 0x1a0414786cb175e 0x8dc0d284e70552)) (q (w 0x1cec22b825508e6 0xe407787330ed6 0xa8410e83c10166 0x8de46584570926) (w 0x3d5c13e83e51b8d 0x4400c85d1076e 0x61423983171e86 0x61622b837b06fe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8412530502476195242009),(18,66498963705999737574629509),(57,8560262138234951311495),(66,65289410570967669760229521),(69,8523395679932774531204),(70,7674552683927042113669),(75,127958133987899538596381950775707886993412),(76,415984426674310860656351715348),(77,4422080338314117699579800034803847),(79,8560262142083443769477),(81,246385370939037142761162885275928913707029),(83,574473094970082798742581878982),(85,68009493773195773224362132),(87,7969952822025031950483),(88,7563957791726800871560),(90,68725181653069),(97,108312298430598),(110,1823973793681547270),(171,20771215912812273885561248037040652316),(172,2878034374362090676251),(175,9224371956933029240979),(178,1071984268623061157),(180,8301926653657925582920),(181,1148544912062988454),(182,77078356043825340945235992),(183,265728322678456332),(190,846777897163571333),(191,968391031363379333),(192,66498963579883003948712076),(194,1070563730156510823393953303364177243230322694),(198,1000337157113324024009681141766),(199,8117535765863527415836),(238,69827377872990),(243,77380587633793002971570244),(250,9187550532977523703905),(260,9445872501803636400285),(269,1000343807017002160010809196548),(270,50779570441796385361272873),(271,69827176439887),(273,12819218605),(283,415984426748129363250307833897),(286,9445872497403912134830),(310,8043753310768959438996),(313,11964228463152678199797037170249744388),(316,9335079443514820132892),(330,1819486138784964626),(336,50779348959266462482374676),(344,1148554809681100897),(345,633900564823228747904940826758),(346,102266997989525),(347,1071986469257216060),(365,77380587498739441855012933),(367,171522917990551467650971406959234030977074),(368,441397847553171506),(369,1819488887564034066),(370,8523409190730717511876),(376,1157562007659970644),(378,77380550686333686760734924),(379,9445881518899099820187),(385,68725651234845),(392,563000534513369133),(394,4612235513113438691357),(395,28110661603829374198628358),(414,68727664812061),(461,8191327264457945718919),(477,66498779337646440900370566),(480,756671263690891289),(482,900803498021822473),(489,12839492374438441771036),(490,1115167943809529880737083957033292312701272068),(491,224306412503116),(510,887303695062114436),(516,33551012273072582468943916),(517,454889953395154949),(529,574473094970082794893887996036),(544,123709689569481),(575,70126147164367078200475797),(589,436895898602283028),(595,999917878962077846),(598,1013428127551529110),(633,101716705206406),(635,954878033391034500),(677,1824027674583752780),(712,636369190424472543453699539080),(723,68723436593188),(728,37782953708079925550268453),(729,8389492795),(736,1049450876786745509),(741,8449626711987856973988),(744,26391030702085),(746,140203236565190),(751,140204444541154),(752,68727664902197),(753,1153058409308528856),(756,1071984270166769830),(758,140204444524728),(794,8302007727800893153481),(795,213856219611140),(812,53332421550148),(818,25841275027464),(856,9187591057124946780308),(857,1148557009912176828),(858,29138735923205),(871,2028481148843523828525863444979753),(878,130300517498933),(894,76473265944723366846775390),(906,1153061708313116862),(907,963869838073323654),(919,46732801155080),(920,85768417288277),(921,216055242866692),(922,218254266122244),(923,103912238432348),(924,213858904293420),(925,222652312633348),(926,224851335888900),(927,77682671420237203461447816),(928,21762140573662811898560516),(930,3252489),(931,756688308402839637),(932,6198650992155781570585),(933,30226798351064124178899015),(934,3350799),(936,68726255132717),(937,3252501),(939,3318037),(940,3350805),(941,3318043),(942,3350811),(944,3252517),(945,3285285),(947,3350821),(948,3186983),(950,3252519),(952,3350823),(953,216057927548972),(954,1148557005347880988),(955,217707194990636),(956,213861052039244),(957,222105241501740),(958,224854020571180),(961,1480737233094692327419541605974025),(962,3350833),(963,216060075294796),(964,220458121805900),(965,1040449725718405270),(966,4058747622506346389541),(967,2048763557540407333751741470523396),(968,140204712886460),(969,9445872496856035664072),(971,10219933115482406223945),(972,3252549),(973,9445746396615218012313),(974,3318085),(976,1825632291587963895034968969199622),(978,3252551),(979,3318087),(981,222657145061452),(982,2089311044680134223620899460161575),(983,217709342736460),(984,222108194734179),(985,26575601708),(986,3219805),(989,4021840617514677665836),(990,3318097),(993,990891432280555548),(994,9445872502353056833712),(996,3318109),(998,486444288650321940),(999,9408979012007151444116),(1000,69219341984054532276715580),(1001,486444289657053225),(1003,454900949786730537),(1009,140202833862860),(1010,14462706743492684611590),(1012,959377234770149510),(1013,9335065928324669931654),(1014,138548934582325),(1015,18135842856281024290144260),(1016,18135842856281025699545094),(1045,98966516506685),(1059,9371909852130196578344),(1121,463922444504809545),(1123,6936804533563372576901),(1124,69827377741886),(1125,51682885672982),(1126,1837529677708247086),(1127,69825297276990),(1128,108313439240333),(1129,53332152991769),(1130,382838957635182617),(1131,9408812373322977894598),(1132,463922444504735766),(1133,68725987065933),(1134,53332018831433),(1135,1153061708313116883),(1136,8449581680390435315848),(1137,102265387180181),(1138,959353042293014660),(1139,563000534983155732),(1140,77380587570808037050065044),(1141,1153061709319864540),(1142,50583374045204),(1143,9408839395470833500310),(1144,69827377725500),(1145,7969952822025367224453),(1146,7969952822025367494789),(1147,1148557009912430812),(1148,29319919505400512915750916),(1149,1139547610292125880),(1150,60480052568134),(1151,977347095474798616),(1152,1121515614495309896),(1153,977365239832772680),(1154,8117540287063797440665),(1155,9445854480807251869865),(1156,1153061709319807196),(1157,77379369779402714337017896),(1158,201766424133708),(1159,9445746397716005191881),(1160,1153061709319733436),(1161,977365238222061640),(1162,9408979025203304399064),(1163,454914145604149284),(1164,8597088054792686436376),(1165,8707894651363880632489),(1166,74357498236005668642955430),(1167,1040449724912705683),(1168,572017632124526614),(1169,11510708177673530382704159784512483238466725920772),(1170,9371923354684687646792),(1171,1153061709319864508),(1172,8449622213886123122823),(1173,119307279958088),(1174,9445854480807251845289),(1175,1148557008301686972),(1176,1153058408100339896),(1177,837769048171552933),(1178,689132662241525788),(1179,1112492474403037332),(1180,8117540287063462060180),(1181,9445746396615218036889),(1182,84122639433780),(1183,67626743660580),(1184,1153060608197492924),(1185,3320765255823988736044),(1186,140203773083820),(1187,846777897163399315),(1188,3136207726600731828249),(1189,1121531560635736217),(1190,968384434159108228),(1191,1153060609606778941),(1192,1153060609605738557),(1193,990910129817165977),(1194,55529901023268),(1195,9445872513898734067869),(1196,1153058408234655928),(1197,9335025395928627650708),(1198,121510330744989),(1199,101715093651496),(1200,8560262140434176327816),(1201,1153060607593390268),(1202,1153060606586618013),(1203,7969952819276588228755),(1204,69825498636368),(1205,9445881522746786488477),(1206,1148557009912398008),(1207,9445854497302006636713),(1208,1153060607593250925),(1209,47834460618772),(1210,69825498669118),(1211,9445872507302470000848),(1212,9335052421375286984858),(1213,77380587521269540660576461),(1214,1153060609606516829),(1215,139103053660317),(1216,46733808001044),(1217,1148554809278390456),(1218,9445872513899069612189),(1219,1144045712428294318),(1220,9445804950007913750725),(1221,1121517267924459668),(1222,562979093835128857),(1223,77379554463061318557016224),(1224,8523538454),(1225,572025878662783005),(1226,454896551270359060),(1227,117110136283270),(1228,40134926082070),(1229,8449599696438547423365),(1230,9076816019291618558130),(1231,7969952819276588228756),(1232,68725651243059),(1233,623993719446414914264226988204),(1234,117108257235078),(1235,1450044),(1236,574469467639149514019320307732),(1237,9187433413538822389784),(1238,136901614051380),(1239,136901613223960),(1240,69827377725493),(1241,8560320698775009566884),(1242,9076816018191502762162),(1243,8560262140434176311432),(1244,8560262144832491298952),(1245,45633759518740),(1246,572010484829143110),(1247,1139547610493419735),(1248,69825498677335),(1249,563000536660877337),(1250,4095636601008770613294),(1251,8389001245),(1252,140204444549336),(1253,1040432),(1254,1450111),(1255,9187586561773334364313),(1256,9445881522749001547998),(1257,5192923286723219292046818753814569),(1258,3320765255821304053764),(1259,2140029502323630850052),(1260,139100905971886),(1261,454892702644117542),(1262,90713736257556),(1263,109406776270916),(1264,29139004497928),(1265,68914527372429977790414868),(1266,30226466255621554296102916),(1267,67627213692964),(1268,103912238432364),(1269,572010484829167686),(1270,3726571094801937383449),(1271,139100905914525),(1272,463926291520200745),(1273,81919790981188),(1274,8560320698775009263749),(1275,59380406575172),(1276,55531042119757),(1277,130300517498972),(1278,109413085282471),(1279,69827377856604),(1280,9335160511064878760114),(1281,414377900465627165),(1282,53332018634781),(1283,896286151345365074),(1284,1067469673342738564),(1285,77380034150469776979845296),(1286,972895731307806868),(1287,140204578291884),(1288,7379508369781562966041),(1289,414377900465627161),(1290,68725987065941),(1291,8523161617),(1292,9076816018191838306482),(1293,8389042224),(1294,9445854497302006997193),(1295,1153052362061512877),(1296,1153058409375523029),(1297,9187586561774139646105),(1298,990910679572062229),(1299,1121523314298650777),(1300,4686022489958167199788),(1301,5838675976),(1302,1153052362061512764),(1303,47833655091225),(1304,109411541114962),(1305,810733700538114069),(1306,9371846778644997677081),(1307,454892702174330888),(1308,1819524072338694173),(1309,10133643272),(1310,454914145604223049),(1311,9335097462319832473764),(1312,1040433780048076967),(1313,70126147164337935236415580),(1314,1143983031339098165),(1315,454914145604149268),(1316,8412616103304641421340),(1317,136901614182452),(1318,40134926082068),(1319,9194119190),(1320,22541666271249),(1321,328801260268757017),(1322,70126147164337935236169813),(1323,8523620444),(1324,10133643284),(1325,125357748035653),(1326,563017029805252677),(1327,1450046),(1328,3726656680789191073817),(1329,46732801359901),(1330,563003285439946777),(1331,141303955308668),(1332,53332488560657),(1333,684615869347307573),(1334,563009333827764284),(1335,9194119188),(1336,103915996954781),(1337,1139538264443338916),(1338,9371594577066536345673),(1339,68725651431484),(1340,563000536661000252),(1341,3726625148994528288793),(1342,828761849185280148),(1343,382835108740366361),(1344,9335174028461703037104),(1345,1139547611433074872),(1346,1783494178157273166),(1347,436895897662758937),(1348,53332622876701),(1349,17249017982),(1350,8389115933),(1351,1148554809748152533),(1352,9999425558),(1353,9445881522749001547966),(1354,74357498236005667501834374),(1355,1040444),(1356,9187586561773334503608),(1357,68723033915428),(1358,117112149426308),(1359,8523825239),(1360,9187586561773334241433),(1361,9076811516241478590614),(1362,4026867729),(1363,9187586561773535666329),(1364,9187586561773535436852),(1365,572025877857533981),(1366,572011585011900486),(1367,9445854497302006898841),(1368,59380406312996),(1369,1031448024021803144),(1370,562997787881611284),(1371,562997787881807901),(1372,1153052362061488304),(1373,1121523864994226360),(1374,572013783363952665),(1375,495452589698629654),(1376,85767611424789),(1377,9445872477612233072813),(1378,562996688168656916),(1379,9445854497301537136824),(1380,1121531562716569784),(1381,74357239914028594649227462),(1382,9076811514592278274246),(1383,3800484168587807080484),(1384,68725584339004),(1385,38387490413869084560539692),(1386,463922444504735782),(1387,77379554481080115515695264),(1388,77380587521266241387438240),(1389,9445746394417134690464),(1390,633901771609009859605614600260),(1391,9445746397715736682656),(1392,77379554476576516559077533),(1393,1121523316177961144),(1394,66498779337617297264885796),(1395,1153060609606852796),(1396,463918595878494230),(1397,7969952822025031950489),(1398,9445881518900173889726),(1399,1022420481855627428),(1400,1022418282630906004),(1401,968391031027835033),(1402,77380587521266241387331744),(1403,8302021240249378193558),(1404,1040457422433992870),(1405,360328106927792145),(1406,463918596079820822),(1407,1135011021691650204),(1408,60480052568102),(1409,9408852906269715611798),(1410,14362534021),(1411,69827377668125),(1412,56631627399206),(1413,463926292795432998),(1414,1139540462862303355),(1415,8523849815),(1416,8523409190730717003911),(1417,9335065929974743187604),(1418,562996688168853533),(1419,9076870068535266418886),(1420,69827377872958),(1421,136904298799288),(1422,68722228437009),(1423,16912711741),(1424,9445881518899099844780),(1425,1135033560404377661),(1426,1135017067729715261),(1427,77380587570812985120686244),(1428,37887460549781589250162963966414004372),(1429,68725987065885),(1430,68915560935102388437680265),(1431,1031448023216103557),(1432,41875387953297746459218692323755131028),(1433,9445804950009323200717),(1434,9408969982265559056532),(1435,8449437547607555735699),(1436,3557163037),(1437,7969930299079226892424),(1438,8302007721203017785480),(1439,8523259933),(1440,250093509938992619872183500836),(1441,9445881522749001416890),(1442,14647138180724011745284),(1443,222657480679500),(1444,9371972920119111884869),(1445,2080831),(1446,7859141737249454235781),(1447,9445746397716005191887),(1448,1148541614803321039),(1449,66498890031610683836121220),(1450,14831853662),(1451,990909030103941189),(1452,65289669010057028514799751),(1453,3136320334185749331972),(1454,46731190542344),(1455,55617265986633109827395657),(1456,382843355748802580),(1457,31131979875570177766735876),(1458,9445881522749001416894),(1459,633901773084911518939671339176),(1460,7674638256168252833801),(1461,15944596389893),(1462,6510313563),(1463,1139547608681193629),(1464,69825498669085),(1465,69825498669141),(1466,216198623388565511),(1467,633901768398830479985848262697),(1468,6510305365),(1469,393263),(1470,5704458259),(1471,1148540514956067020),(1472,1153060607593251003),(1473,25389360799403214108672004),(1474,8523595835),(1475,1026932878649893029),(1476,1067478469435760805),(1477,8117540287063797440669),(1478,15053115172981817532478),(1479,9408812373322977894601),(1480,9335025395928628043977),(1481,1139536614907093149),(1482,3726625152843020312601),(1483,121501739794452),(1484,218258762702873),(1485,68725986992208),(1486,1148557009912430780),(1487,8523849787),(1488,8389361723),(1489,69827176046639),(1490,69825296998447),(1491,436889300592959505),(1492,1548350),(1493,15052948534847936733253),(1494,29140078370836),(1495,222105241526313),(1496,626472621138346745410595561624),(1497,8117535783463230546077),(1498,4575283472122610548780),(1499,4575283472122610548785),(1500,486444287844851717),(1501,3320778767723590647824),(1502,1040453574143418569),(1503,1783478785061609557),(1504,981902929958609095),(1505,8523218991),(1506,25390246441303524050518020),(1507,25390246441303524251942918),(1508,9076798001594171465878),(1509,1148557009711120606),(1510,25389360799404313821626372),(1511,1148557008100319422),(1512,8389361709),(1513,6375833623),(1514,77379960255384546129690686),(1515,66497561474192869528698932),(1516,1148555359436914878),(1517,8523726907),(1518,68726255427661),(1519,56631425687559),(1520,29319956358351318570876972),(1521,56631627227183),(1522,46731995848709),(1523,59380540940324),(1524,30528771529027799841030148),(1525,17115798344727454071571910245534973956),(1526,56631426293839),(1527,1783486482179801134),(1528,11953868506667541897220),(1529,9445881511203122577584),(1530,59380540940356),(1531,14610258205025279508553),(1532,55531578957860),(1533,1153060609606779071),(1534,2515249074903823188992562502352900),(1535,1024059),(1536,77380587498732848476881044),(1537,623989487689483388551901184148),(1538,200664764760108),(1539,37480722140567033904218156),(1540,53332622827535),(1541,108312969494662),(1542,4612140933121606918180),(1543,454917444139106381),(1544,1148544913740849353),(1545,56631627014151),(1546,17249050750),(1547,9445881522749001441487),(1548,1148557007965823133),(1549,53332622827593),(1550,88255274414892394825711620),(1551,9408947493957323702462),(1552,9076798001594171441302),(1553,4161232925),(1554,108306794856456),(1555,38386863166017186210103340),(1556,302085782737004513073710735381),(1557,68725584339012),(1558,8523726942),(1559,454903699236519941),(1560,56631627382820),(1561,9445881510651621875888),(1562,633901773749048372430659698876),(1563,70126220906306276918108296),(1564,8523368657784785150088),(1565,14631444681),(1566,77380587633836983369572437),(1567,68916741670855888258367620),(1568,8412688192242479177875),(1569,1153060608197230779),(1570,68725986926609),(1571,9076798001593969074199),(1572,1144052852139499615),(1573,1108012515215138985),(1574,138544975421525),(1575,74357129233564152391467154),(1576,9408974512256620175567),(1577,1153061709319676109),(1578,85770296369246),(1579,7859141737249454276765),(1580,40133852315655),(1581,385041),(1582,8389001261),(1583,56631627333679),(1584,463924644064911433),(1585,563005485335814217),(1586,1067478469435760772),(1587,463914747386470468),(1588,32946918275626545650696196),(1589,11215841098488600633360),(1590,56631426162767),(1591,126450615590959),(1592,1765480330611507246),(1593,9408902454662783434928),(1594,4026900497),(1595,8388976657),(1596,6510215247),(1597,130300517253180),(1598,1148538315999994054),(1599,88255311515560969450618884),(1600,454914145603756037),(1601,1076486768202145926),(1602,1153058408234393753),(1603,1747456585514975276),(1604,4564086918821627727067571132104852),(1605,53332622778385),(1606,6936791021115223023769),(1607,9335174032859279851704),(1608,1035950524204638342),(1609,1139548160517742812),(1610,1139548160047980764),(1611,9335065929974743072916),(1612,1153060609606852828),(1613,9445777926760882086064),(1614,1148554809278136473),(1615,130298906689604),(1616,65288783381671362860032133),(1617,1139547609419669688),(1618,905307647540011140),(1619,6510313559),(1620,4990042280206309504225034221305990),(1621,77380439983340797851664537),(1622,7969822190145161560199),(1623,30225949719762040749342724),(1624,1044961022799421613),(1625,1153058409375654072),(1626,140204444541112),(1627,6510272592),(1628,1062977070912282788),(1629,4685936918815998386249),(1630,1153058410315161784),(1631,1031423831812808851),(1632,1121526065091354820),(1633,9076770979996407218326),(1634,99516339626118),(1635,1139547611433050296),(1636,1121527164602982497),(1637,1153058409308528824),(1638,4575283472122610548773),(1639,1842020078028251140),(1640,232759931426677612220204130308),(1641,75264192600710592740270276),(1642,1031445275377049801),(1643,454917444139032612),(1644,463926292661215268),(1645,8449622216635707965641),(1646,1013430876867567764),(1647,9445872506202488479932),(1648,9445795942809799827632),(1649,68725987041367),(1650,9445746397715736633504),(1651,9445746397715669524640),(1652,52232909922324),(1653,9224480049372071608498),(1654,990910679573217413),(1655,4161085457),(1656,7268863942938726662278),(1657,29139004497942),(1658,9187491980684071469264),(1659,572010484829167645),(1660,8302025742199402438809),(1661,9445746397716005183689),(1662,8117540287063193264261),(1663,9408852909568585629841),(1664,9335065933273747423377),(1665,9408884439714182586569),(1666,8449455562006065258644),(1667,1153061709118496990),(1668,8389115957),(1669,8302034753247350358097),(1670,9445881514501254799550),(1671,1153061707440578750),(1672,8523368657784919343254),(1673,70126147096801536703266948),(1674,9445872502353392214173),(1675,8449581680390569533588),(1676,9335178530960543547549),(1677,5132024102819174754963721633185968),(1678,9335178527112722751676),(1679,9335178538108174377117),(1680,77379554490087314904318097),(1681,9076770979996205965462),(1682,1121518367436087446),(1683,140204444418249),(1684,9335174021313602404500),(1685,972894631594926228),(1686,131398552535110),(1687,1153058410315178200),(1688,140754200355032),(1689,8302007727800557535380),(1690,1148554809748234456),(1691,9076798002144061571207),(1692,9335047906772287815708),(1693,1121518367436087431),(1694,633901772494525641536488841348),(1695,9187519006129790722216),(1696,136904768757975),(1697,9076770979996205637767),(1698,71637304344289428509073540),(1699,71335183677961894706487477),(1700,42540427931310390674857142852433633428),(1701,1139541011276013700),(1702,14314894102872073764880),(1703,1139528917520589001),(1704,9335025395928627650713),(1705,1139528917520195737),(1706,8560262141533687939208),(1707,4706083593994918282795631124742276),(1708,1153060607593439420),(1709,8597029514596345782420),(1710,1130525566757953671),(1711,77380587633858428141805723),(1712,68010268698602297154412704),(1713,8449581680389965119635),(1714,8449599696438547783828),(1715,8449599694788474871961),(1716,77380661308244735987212496),(1717,990910679572709523),(1718,9445804952206936891567),(1719,8302007728900203028615),(1720,1139534415481462938),(1721,9408852908469007302810),(1722,1153061706366836926),(1723,9445872495206566863053),(1724,8781695141207319584934),(1725,34088887328785),(1726,9076798003793396162695),(1727,9187586561223779877033),(1728,68726725247029),(1729,9187469458837173674137),(1730,454892702778163205),(1731,1148557008569802909),(1732,9445881511201511907504),(1733,1153051262549876912),(1734,70126147119328882568274118),(1735,1031442526463713481),(1736,1062977070777794597),(1737,9445795942808591663279),(1738,9150634525732254580777),(1739,70126220906302428560302216),(1740,12818817077),(1741,9445881511201579065520),(1742,4990042282019735149658621567631494),(1743,9076798003793396162710),(1744,1062977070777917636),(1745,8560302678878136598664),(1746,4161183773),(1747,1031441426146336915),(1748,68010047175511386971357332),(1749,1139536614907412668),(1750,140204712960220),(1751,1648386740299874343),(1752,1148557009912266936),(1753,9445854497300731568281),(1754,1148554810687815864),(1755,22542404427784),(1756,1139534415213011140),(1757,1148557009039925461),(1758,7859141737249454194841),(1759,1144037465621381325),(1760,1139547611433066680),(1761,9335174023513095176360),(1762,1139536613296603300),(1764,8449455565305607004329),(1765,77380587570814084632092829),(1766,1040432680737775752),(1767,591805464962424588981524570308),(1768,9408911461862038323398),(1769,1837528577726980174),(1770,1148545463832068262),(1771,9445854497302006997205),(1772,71335183677961894102401192),(1773,584377824689863841435209760933),(1774,71335183677961894706446504),(1775,574473094970082794893888102536),(1776,10847149439983603220486),(1777,1842018980395655174),(1778,563003285440069692),(1779,9445872513898734149806),(1780,563017029805056045),(1781,572010484829167638),(1782,121504558719036),(1783,8523538457),(1784,1548415),(1785,130298906689572),(1786,22541666254865),(1787,1153061709319610556),(1788,9335065929424987136153),(1789,136351858229289),(1790,1031442526463664276),(1791,140204712976574),(1792,14026547294),(1793,1026932878649892999),(1794,1148554810687422633),(1795,572025879535558743),(1796,563003285574426644),(1797,252569087933736482447041290246),(1798,3579091739247060246597),(1799,140204444393673),(1800,1153060607592603709),(1801,9445872513899069669533),(1802,1130524467044843668),(1803,65289410611503914898604180),(1804,77380587521264590978752660),(1805,9445746396616225054880),(1806,21103259213192929372145870189560504326),(1807,105181121517887267174752284),(1808,9445746396616023679136),(1809,572010484829134927),(1810,954875284611965093),(1811,9445872504003465158832),(1812,9445746397715736240273),(1813,1139534415213011092),(1814,9445872502351713804382),(1815,1837521980522930254),(1816,454914145738465353),(1817,463893304023654407),(1818,9408979023553500029150),(1819,77380587633867219133939732),(1820,1153060607526084765),(1821,1139547611432681641),(1822,1153060606586691772),(1823,995412079304810661),(1824,626472924070994128540024766648),(1825,240188478282985644044327493638),(1826,2048763556029139360751868812107782),(1827,463918595274121235),(1828,495452590638293065),(1829,1153060607593193645),(1830,1139534415615705294),(1831,139103322218702),(1832,9445746397716005167305),(1833,9445881507353757687953),(1834,423386199231766547),(1835,255042852133805447216663412740),(1836,17115717215089039464917264092310323204),(1837,563017029335531597),(1838,15717068780756244143063044),(1839,10773348927599706152964),(1840,564567156693471053444235296900),(1841,139652338819167),(1842,1035951066376331360),(1843,13429788187545255379012),(1844,1148557009912447198),(1845,9445746397714998100125),(1846,77380661308244735383117984),(1847,68727664771117),(1848,999917878961578119),(1849,8523409192380991725769),(1850,69826371084375),(1851,50033618206745),(1852,30830486416546749686530052),(1853,123709689569425),(1854,1022438075987951764),(1855,6510329933),(1856,1153051262548844593),(1857,240187571441019956135555612716),(1858,977398225181523992),(1859,1121515609998917656),(1860,83019436843090),(1861,191870819483724),(1862,307037240588872628475169177628),(1863,255045268472649515252393877508),(1864,463924642588205063),(1865,222853690697250034379311685678),(1866,240188780698889970741001199662),(1867,454896551270432809),(1868,75263048690887397167366297),(1869,247606143699950350403966746630),(1870,1153058409375268990),(1871,2140029502325107515398),(1872,1121527163998158972),(1873,26575626284),(1874,53332421566549),(1875,136905774579814),(1876,9445872507302469804233),(1877,572025878663061589),(1878,27203819656181702929203204),(1879,436896997912944708),(1880,9445872504003733618864),(1881,633901773380077451713015414940),(1882,454892702778335252),(1883,71939646596761015184359593),(1884,572004986935435337),(1886,5838675988),(1887,103915929854108),(1888,8560329705974398263431),(1889,64987179116064012466552977),(1890,15717068780757343856017412),(1891,1783478785128718412),(1892,1648378493358686257),(1893,562996686692458525),(1894,222854899623056136557652131844),(1895,990909029500002437),(1896,963883583378350217),(1897,9076870067985376362662),(1898,9076870068535266394247),(1899,30830929165428868883472390),(1900,314474553411819013518439956524),(1901,382835107062530056),(1902,9445881521099197178046),(1903,9335065929974877429893),(1904,3394583752918373408805),(1905,55531914371117),(1906,224854221955118),(1907,31131795439656287464644612),(1908,37782252628212985899728942),(1909,3800484189480675614761),(1910,55528894341140),(1911,68726725238869),(1912,1112492474403037348),(1913,328789163828871193),(1915,8301994210404135673992),(1916,126457193283751),(1917,1035941177416278183),(1918,69827377856572),(1919,7859159753297432559769),(1920,31133455732189113677299716),(1921,572010485164728400),(1922,50583374045252),(1923,382843355748802585),(1924,463922444504735795),(1925,454910297112125460),(1926,55617265986633110162939977),(1928,572024229798355023),(1929,3726625148993857298457),(1930,563005484866117705),(1931,2576173057811192995662985037332508),(1932,53332622827591),(1933,454917444138770437),(1934,463926292795170823),(1935,14942047361034696671238),(1936,68010268698602296885641361),(1937,1787976886391980036),(1938,68726725271643),(1939,1153060608667254845),(1940,222109872152620),(1942,38386973864500974577991721),(1943,67627347927078),(1944,56631426015279),(1945,29319771904421380357455889),(1946,7969898772232433369169),(1947,14647097629632178044934),(1948,15052980064994137382983),(1949,8449622206189340754073),(1950,98531217785703672605704233),(1951,110016824832366882230444052),(1952,21460351885657318893985796),(1953,232759024658408804971605827588),(1954,454889953395122181),(1955,9408979023552627589310),(1957,123616465476733266517180420),(1960,1139548159779184797),(1962,15052998081041377378381),(1963,10847144905045612494854),(1965,37480242601799905253621788),(1966,29139474292756),(1968,47834460495897),(1969,47831507476487),(1970,14646899455855478063108),(1971,216195324518277137),(1972,1144006670167638041),(1973,454892702174257172),(1974,319778115947659271),(1975,68727664844845),(1976,76773467834405364932804636),(1980,2535548816574977482903601574953004),(1982,5963751411287831749918539980521476),(1984,37934829043717),(1987,9335065932172960727193),(1988,1148541615004565708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c7518c23175d 0xd2a04bc73b0e6a 0x25c12ac2770616 0x124c01c80b31e86) (w 0x21204bc8cb08ae 0x215c3fc84d30332 0x9f4051885d1026 0x25c00d85d108e6)) (q (w 0x34410e83c1030a 0xe415080b30232 0x8dc46584570926 0xf5c3b881d0812f) (w 0x32ba051c37b06fe 0x61623a847707d2 0x1bba0e8cbab08e5 0x1b14614423787d6))) (q (q (w 0xa8628c845715a2 0x115c72183ab0b0d 0x11ca173c37b0072 0xb9e22b82e71c1a) (w 0xa4416f82e10555 0xb7e22b874b0f42 0x14247178de308ee 0xb861bd845709fa)) (q (w 0x115c46582e70925 0x124c78c86ce85cf 0x23e21f6c2e708ae 0x124c01c80b301de) (w 0x139e46583f188ae 0x115c1f686cb88ee 0x32bc1f1858287db 0x11d423980b301de)))) (q (q (q (w 0x115c249803907da 0xb9e04b82e71196 0x219c42f8dad10c9 0x13ec10e87c307db) (w 0xb9c04b850d0a16 0x124c00d8f40843b 0xb9e22b88cb08e6 0x87604b821d0b09)) (q (w 0xa4439e87dd1e7d 0xab4284850b06b6 0x139c0d2847508ee 0x25c24988cb0072) (w 0x2eda273c21d08ae 0x3d0c7a28bb91e32 0xf0427e85090a1a 0x139c04c821d012e))) (q (q (w 0x25a366c4570926 0x3ab2366c6cd0b0a 0xb9c2c1835b0542 0x1b342858bdd08e6) (w 0x232c05984930072 0x87404b83c108ae 0x147204bc4e70132 0x1cf43e381a31eba)) (q (w 0x49409383d70f12 0x36b443840998ac6 0xb7a150c4fb043b 0x22cc79d88870702) (w 0xde415088ab104a 0xfa46748099092e 0x115c23b834d08ea 0x277459340998aa6))))) (q (q (q (q (w 0x36ac39582df85f2 0xb7c4a044e78c4a 0x154c45642df8c4a 0x26446088b509ce) (w 0x11d423b84fb069a 0x6746e2409988ae 0xa3c1a782a91a72 0x1cf439d8baf07ae)) (q (w 0x3bc0c581270682 0x158c076834d01b6 0xe043d0418b8aba 0xba44a24341869e) (w 0x8fc3468b2113a2 0x18943038dc50b8a 0x125a28ec6d115ce 0x115c2ae818b0682))) (q (q (w 0xbe428e8d3901b6 0xd34368854715ce 0x1c74438890901da 0x115c15084730aa6) (w 0x125c0938de28317 0x115c1a7834107ae 0x134c67242a181b6 0x158c2ae82a08d9b)) (q (w 0x202c2138afa8543 0x11cc27d8cff0b3a 0x65436688870542 0x20f42a384570e4a) (w 0x154c45546cd81da 0x62c366c8250d9a 0x62e1e080970132 0x10ec367c6d307bd)))) (q (q (q (w 0x654735859d1926 0x22b23a5c5370e56 0x20fc312874b1cc6 0x62c41388c1116a) (w 0xf04246809901da 0xf4a04cc0970a8e 0xc1c3ed854f0f92 0xabc5fc8623176a)) (q (w 0x11d43e68ce9175a 0x1e6a0c5c1a508ae 0xd47b646238a6e 0x378c3a5c127092e) (w 0x115c2b1855d07ae 0x2ddc0d283590ee3 0x62c36684570e3a 0x2d22366c3c1012e))) (q (q (w 0x16b43958b770c46 0x15243a5878e8c47 0x20fc31188ad0a9e 0x36c36688271182) (w 0x6940c580ed01de 0x25c1e084570132 0x62e79483448133 0x26604c8565012d)) (q (w 0xed2311c127092d 0xa4439e46cd80ae 0x1f34156835b1ba6 0x158c0d2847508ee) (w 0x191476e478988ae 0x2eb431b8c868f1f 0xaac14882af0346 0x15c5d78b748f43)))))) (q (q (q (q (q (w 0x1f0e4f287ab1286 0x7c43ea82710e71 0x125c01880370c42 0x1e843e1c7c3081a) (w 0x68c340828f0dd2 0xc245d682af0556 0x11d423b8ce90a2a 0xfac3b841a388ae)) (q (w 0xa8c34084710dda 0x14543b842a3854a 0xa9415184730ddb 0x1882151c1a308ae) (w 0xc2418886ef07d6 0x191476947a18fba 0x1e823e3c6a70b52 0x68c23882a31bc6))) (q (q (w 0x1bbc1f587c28547 0x1e8622b8ba115a2 0x1f0e07782a113c9 0x1d2c0cf82a70f41) (w 0x3bc22b84710546 0xa8e04b80990346 0x1e866f1856307ad 0x1f561c080570765)) (q (w 0xd2c28a82711ef1 0x67c15385630ff3 0x68c15184730dda 0x68e22b8099012e) (w 0x2f743a587710f11 0x25c22b81a3034a 0xeb47be40998132 0x2ec0d1c49715d2)))) (q (q (q (w 0xd1205dc35f0e7a 0xc14a82e305ba 0x1d943b787950176 0x33a43d5877907ae) (w 0x115c23a847707d2 0x1d9410d42958ac6 0x103420386cc8437 0x86c3ce87ab06be)) (q (w 0xa5400280010e96 0x11d423b8ce907d2 0x86e04c809708ae 0x2fe0aa8125017d) (w 0x9dc5d7815902dd 0x3d5c0f781f30396 0x1cf400e8015002e 0xf5c7ad876f017e))) (q (q (w 0x22b200bc3e90f56 0x5a05fc71d0e56 0x25c674821b0ac6 0x5e22b847508ee) (w 0x27940aac3810c45 0x1e743b241598002 0xed460e835f02df 0x101c24b8031006e)) (q (w 0x125a10dc001081a 0xe0402b8c1d006e 0x86c3d589e50eca 0xfa400b80578002) (w 0x115c23a847719d2 0x25c2a98099012e 0x86e27d8bd6802f 0x397c24b83871e79))))) (q (q (q (q (w 0xc5c3a587d5024e 0x1d943d180d901d6 0x115c3d587871eb6 0x8747b8429588e2) (w 0xa8c28b82948547 0x86c2b184e309f6 0x158c02b89d48437 0x1cac48742958aba)) (q (w 0x209c4568889124a 0x36414a834f043a 0x21dc00d84570546 0x1dbc0d142a38a8e) (w 0x15c4f280b30eca 0x158c00d8295168e 0x147443441a38aba 0x19c216ec71d10e2))) (q (q (w 0x112c79d83df083a 0x148c312872b0c0e 0x209c45a88ad1112 0x68c1f0834f05ba) (w 0x21dc2a384570546 0x86c2398855069a 0x171210dc45710ee 0x1cac43742a38d26)) (q (w 0xb8e06c831685bb 0x25c1e085650435 0x25c2a980170132 0x1a9c3298e34802f) (w 0xc5e2f885c48437 0x38d21d6c011076d 0xc5a28ec6a70c8a 0xf941d643178b52)))) (q (q (q (w 0xdc0188c1c875b 0x1de43b1840d092e 0x4078874f0eaa 0x154c04b4623800a) (w 0xfac0d146cd83c2 0x146418784730dde 0x78404c809708ae 0x1d560938ec48ddb)) (q (w 0xd3440a816910dd 0xd3c3aa849706f2 0x1d2404c80970346 0x11cc00d86ed0d9a) (w 0xd2a0b4c45703c2 0x1d563fc81a384ee 0x1a240f685d30f61 0xc343718baf0362))) (q (q (w 0x1eac3b0875505fe 0x2dc24b840d150a 0x26422b8e5d1d8a 0x78404b84e30e92) (w 0x158c0ab41b18a2a 0x17440abc27104ee 0x138c28a86230362 0x26404b845702d2)) (q (w 0x1bb436681e10e92 0x2ec1ea849682d3 0x1d943b781250f32 0x2d1c14a87af07ae) (w 0x1d5202bc0570ac6 0x11dc04c80570ac6 0x2ad4704809719d2 0x115c0b484750a2a))))))) (q (q (q (q (q (q (w 0x55c0f9405783c2 0x2ad4704801d002a 0x5a423a851508ee 0x15c22b81e1012e) (w 0x125a00bc1e1002e 0x2b3a02bc1f10062 0x3b5c4a180bb8f5a 0x1d2c7628497081a)) (q (w 0x1bbc36385b50c3e 0x26404b8ad10dd6 0x28f45ee81e10e92 0x5c22b847306b6) (w 0x1a2405b8e5c82af 0x3c942da85af0e96 0x16947ab416989d6 0x400880191e36))) (q (q (w 0x2ec3bd41b181e2 0x1b8430f86890526 0x7c205dc5a50b72 0x1d145d78c5b00d2) (w 0x1eb43d787ab1286 0x125c20680699dae 0x15a0f8c0050166 0x1ce45d7840d0392)) (q (w 0x39743a787570ef2 0xc340b481f101e2 0x11cc5d0815706b6 0x1d2422b88ed147a) (w 0x5c5ee8099012e 0x16cc034405783c2 0x3b5c05d81a10b6a 0x138c3d58125092e)))) (q (q (q (w 0x1d2422b8563000a 0x15c0f08bdd012e 0x1a600b835306b6 0x16d479e85b3175d) (w 0x49c78e874b092e 0x1ebc3d587a50e6a 0xd6c1a980690ac6 0x138c00b8bdd08ae)) (q (w 0x1a60f0809700ae 0x169405d85b10b6d 0xd0c12980a28177 0x1b94031818d03da) (w 0x1db43d585bd1eae 0x3b5c1eb874d0f5e 0x2dea051c4e3081a 0x29b417f8943175e))) (q (q (w 0x2ec05181a10b62 0x2dc24b840d0f56 0x28e27180050166 0x2ee3a9876d0361) (w 0x28c05d85631509 0x26422b806908ee 0x15c00b8bdd0e92 0x1dda02bc1e1012e)) (q (w 0x1cd41a481ed04a6 0x16d430f874b04e6 0x11cc37780d901d6 0xc3c1818ab5147a) (w 0x1d2422b80570a32 0x11da02bc1e1002e 0x15c43b406985c6 0x28e38f890e80af))))) (q (q (q (q (w 0x1cd478e851d10e5 0x1b342a3877501b2 0x158c3d7835b08ea 0x5c22b847306b2) (w 0x21e40f080970aba 0x215402b86cd10de 0x25c2b281e10132 0x134c05140bb83c2)) (q (w 0x21cc2d285b714b6 0xc6c30d8b430d4e 0x1c7c368892f0dee 0x13ec2d6854710f2) (w 0x205400b805710de 0x1d2404b86cd0176 0x78404c885503c2 0x15e68087fa802f))) (q (q (w 0x78404b8565002d 0x25e31d8678802f 0x26604486151b45 0x22459e8a31029d) (w 0x18a42e340bb89a6 0x1f420abc609036a 0x6e41658af105f2 0x1a4414b8b4282d3)) (q (w 0x6860738814831b 0x2f443bd41b190aa 0x2f7c6f041c99742 0xd2c127834483db) (w 0x360443b41c98392 0xd424b41f190aa 0x35c66781390e7a 0x5a4438427388ae)))) (q (q (q (w 0x1a04154416990ee 0x9cc1f183d68527 0x115c239801b0b12 0x9cc40a429591da) (w 0x191417a430387ae 0x6c2b1830287ab 0x1574476845708e6 0x16b405d8a5a8607)) (q (w 0x5c421886f02d2 0x11cc1a688ed01a2 0x1cec0e440bb88ae 0xc0c2a980ba8393) (w 0xd3406881688177 0x210c22b847306b2 0x2ee47680170176 0xa7c00b895f0605))) (q (q (w 0x1a6c2e440bb8176 0x6e430782f90592 0x21c443486ef1086 0x2ec1ac834f07d6) (w 0xd3447680d1002e 0x2ee43b845708e6 0x17342eb85f710e5 0x1f0c438840d0826)) (q (w 0x19f4154819d0b6a 0x186c3758ad10d02 0x210c42a81f10612 0x11cc1a68475002e) (w 0x7c20b4c4570176 0x2ec239816907d6 0x134c70b40bb88ae 0x3a6c115834282d3)))))) (q (q (q (q (q (w 0x8ac1a541f18552 0xbec182877a8607 0x2ee05d8876881b 0x2172275c27307ad) (w 0x1baa28ec81d01ce 0x16c62da85af8526 0x2cf22e9c0d111d9 0xa52311c4d30112)) (q (w 0x2ea14ac54f0a92 0x115c23a80e10eea 0xa5643c8815052a 0x210a366c6250b99) (w 0xde424b46e1802e 0x53c2c781190792 0x134c04480ab0146 0x115c437887914b6))) (q (q (w 0x344051c2cd069a 0x1b842a980bb0a8e 0x2622c7c2950b5a 0x163c476409989a6) (w 0xb1a2c7c45708e6 0x1bb60dc86e3831a 0x257c438871f0ba6 0x5c43c884310de)) (q (w 0x151c2a9858f053e 0x204a14ac2950176 0x163e519880f01da 0x11d23a2c0e7103d) (w 0x1d2622b82950362 0x166c26982a110d1 0x1c7c41681950a6e 0x151c42a886f01da)))) (q (q (q (w 0x115c14a847508e6 0x21e42a980bb0e92 0xa564f789108177 0x9ca150c61519c1) (w 0x394275427381ca 0x158c05d84e31d7a 0x2ec28a881509d7 0x145c275474990ee)) (q (w 0x2ec3a488150eea 0x1d261ad847689d7 0x21ba275c55309d5 0xbcc19d474d8aa6) (w 0x191453887150306 0x21cc35387251896 0x46424b8ae906f2 0x414055886908ae))) (q (q (w 0x60e0ca80171086 0xedc21387250b39 0x1d40078cbf14b6 0x60c0a4804f00fa) (w 0x4140ca80ab10d2 0x5c421895f105a 0x2ec27d85470a32 0x35d2055c74d09d6)) (q (w 0xfdc10683df04ba 0x165c0c1cd7303a6 0x51416088e3001e 0x50607c81090282) (w 0x28c0a2c19d1861 0x210c37682c710e2 0x1a9c439818d002e 0x13ec497831b1686))))) (q (q (q (q (w 0x28e38f85470176 0x58c2ce80750305 0x4241608141001e 0x2d0c34780a301f2) (w 0x59c37b831b13b2 0x1b443ba871f125e 0x5c421895f10ee 0x154c05d84fb0a8e)) (q (w 0x28e055874d09d6 0x2ae04484d3029d 0x4e20a0c71f0529 0x28c42a405180a2) (w 0x5662da81588147 0x60e05d850b10dd 0xa561408285044d 0x248a179c12119e5))) (q (q (w 0x1cd414882ab05f6 0x13ae23b835b0b4a 0x1c746078d071cc9 0x13ec22b86d1043a) (w 0x138c2a385631eb6 0x154c0c188ab0176 0x8ac19889428307 0xabc1a58345051e)) (q (w 0x87618380ed14c6 0x138c2b181830a2e 0x28a0c1c0a30176 0x872376c8151ec2) (w 0x654416421d8ac6 0x3346b983de8e9b 0x4bc4b084370192 0x134c0b48603079e)))) (q (q (q (w 0xe1c43488730112 0x49c24b83790702 0x123406887a1005e 0x56439e40cd88ae) (w 0x1a04148801d0dd2 0x33423b82ab055e 0x1454184856307ae 0x1d3427184fb08ae)) (q (w 0x2ec05181830dda 0xb6a066c0171086 0x21ca097c87709f6 0xec41bf81410436) (w 0x134c2138869025e 0x21dc38f859b0b3a 0x1d3427d8547019a 0x20b405d81830dda))) (q (q (w 0x28c271821c819b 0x28e05d80cd0a2e 0x21e205dc5a51bc1 0x3e0423b40a38146) (w 0x33622b8273199e 0x4be409816d1049 0x4bc066c0cd1e71 0x142c28688cb0926)) (q (w 0x28c22b858509f6 0x161c0278f34825f 0x13ac48c41418276 0xeac40b8ed7078e) (w 0x38bc6f18973069a 0x161c5df8427080a 0x11b4357848d09ba 0x115c24983790afe)))))))) (q (q (q (q (q (q (q (w 0xb820acc50909fa 0x5642c2416d86a6 0x115c24980390e8e 0x28c0978a151196) (w 0x5640668a1282b3 0x115c09788cb0926 0x10842bc40cd8146 0x23aa097cb651526)) (q (w 0x5b472241598c5a 0x27620b6c2e106f6 0x3aa437c867b04c2 0x5b20c1c62b0886) (w 0x5620b6c50b08ae 0x306442a421d8e3a 0x142c27d8877105a 0x9ce05185850a1a))) (q (q (w 0x2241a68e010795 0xfc423b88690c2a 0x5b422b849306f2 0x115c24988cb0072) (w 0x334051858504e6 0x8fc37f40cd8dc2 0x9ce560881482db 0xb6e46581211029)) (q (w 0xb6a170cbe3068d 0x331440742db8146 0xfc603c83ca8703 0xc3c05980eb0391) (w 0x11d4173845708ea 0x115c24980390262 0x7f433c41c99196 0x5242fe86451baa)))) (q (q (q (w 0xedc0ca8873084e 0xde4434882d06fe 0x4442187250156 0x4c406884711d8a) (w 0x5c4af85190072 0x17dc2f241498232 0x2bc453886a70ca6 0xdfc0dc8d0510e6)) (q (w 0x2ac4348a5b105a 0x7f600b884306f2 0x11dc0fe81051059 0x5c22b895f0292) (w 0x3a0a4c5190232 0x20c03e8805197e 0x52443741fd80ea 0x72446584570926))) (q (q (w 0x17dc2e4414990aa 0xdfc0dc887315e2 0x7261a6886914b6 0x2ac22b84730926) (w 0x174c08c801712be 0xb6c43788cb0dc2 0x262173c0a3019a 0xb9c42a4437869a)) (q (w 0x112c30a867885cf 0xdec0e4806889d7 0x1dd443481270926 0x1b8422b80ab10ee) (w 0xb9c43788cb0232 0x257c05180cd0292 0x124a0e4c01705b6 0x83412f804d06f2))))) (q (q (q (q (w 0x2764007807503a6 0x42443b892f0582 0x232c08c81c901f2 0x5c22b895f0dc2) (w 0x524173886f09f6 0x13605180cd05b6 0x115c1bd834100d1 0x13442a40698a0a)) (q (w 0x1ba42da8184809b 0x1a04148801d0682 0x115c15582af08ee 0x334437414995a2) (w 0x3a6c17d877a8393 0xd045428472841b 0x3a8a173c45706f6 0x145e1a5834504f6))) (q (q (w 0x1fdc0ca84d30109 0x1fd2042c829108a 0x21a22e9c1950332 0x145c04285d302d2) (w 0x1cd417380d10232 0x2b440a480db01de 0x5c22b8b150612 0x103428b41498072)) (q (w 0x7544f742e798b6 0x17dc2d4892f0bd6 0x10d22e9c6a70a6e 0x4c403383b707ca) (w 0x21c452d8a3d05ce 0xdfc1bd88730ba6 0x115c43b882d10d2 0x1cec0768379002e)))) (q (q (q (w 0x1d0c6f187bf0e6a 0x5a406d80ef0e66 0x46400b88430e9a 0xe407680d10292) (w 0x28c46584570926 0x33402681c905b6 0x1dec13a80a4819b 0x3bb403684050822)) (q (w 0x1cd40c287430f5e 0xabc00e87330e76 0xc1c2828069051e 0x20a43fb812514c6) (w 0x11dc23a83e90072 0x264524406d88ae 0x11d427d883d09ce 0x65422b8477069a))) (q (q (w 0x61477687b2814b 0xabc1a0801d0e6a 0x298c18385050522 0x6540cc806d014a) (w 0x52401c8131002e 0x1b622b847708ea 0x39b42cd8ad91f11 0x21dc434871f09a6)) (q (w 0x115c23a84fb014b 0x296c2e988728823 0xea41bf8877105a 0x115c23b83790822) (w 0xa441a080a48823 0x1b842088a630a0a 0x232c249814900da 0x13ec0e482db0146)))))) (q (q (q (q (q (w 0x115c066847708ea 0xf5a026c879009a 0x2dcc73f8ccf080a 0x1b62a880e50b0e) (w 0x364171873d03a1 0xd5476640a381d6 0x3362b2804c814b 0x36606b80e50e79)) (q (w 0xeda075cb0f0099 0xeb478b41c987ca 0x29405184731d8a 0xe454f83350d92) (w 0x232c05980eb0926 0x4c402684571d72 0x24fc0fe40a3819a 0x642c38431153e))) (q (q (w 0x13647628471029e 0x28c2bf8cf70b0a 0x464357848d08da 0x33446584930072) (w 0xea437082cd0262 0x3c5a051c04d08ae 0x2c3c19a812500d2 0xeac2c380698072)) (q (w 0x28c476847707d2 0x33446584570926 0x1a424940a3809a 0x115c23b83e91196) (w 0x1a602680d111da 0x1a40e8ccf71059 0x13406680a3020a 0x21bc055886880d3)))) (q (q (q (w 0x46437080a3859a 0x2ae06688cb00d2 0xd1c17c8d0510e1 0x6442dd80a105b7) (w 0xcd40ad84330cfa 0x1e1c3ae87b9153e 0x642c384051c5e 0x142427e8ec508e2)) (q (w 0x2cc0558cf70b0a 0x115c2498039170a 0x4c402680cd1196 0x28a050c0690dc2) (w 0x3b8c1a340a38232 0x1c2c31f8ad31d2a 0x3a5416d40ab8b4a 0xcd438580ab0c7e))) (q (q (w 0x13f42c384051dae 0x23b423b83e90146 0x124c01c8b850142 0x13406688cb08ae) (w 0x2202050c0690dc2 0x5442698877192a 0x188c3fe40a3859a 0x7f41bc80a30332)) (q (w 0xc2c1a3827b10de 0x1cf476b835b15a6 0x1c2c78b8b8d081e 0xcd409286c10d92) (w 0x4645c28b0f153e 0x232c22b84930072 0x7441f484fb009a 0x34408288ed08ee))))) (q (q (q (q (w 0x33437080690142 0x2052034c04d08ae 0x2154034804d1bde 0x1c1c764834280d3) (w 0xa7c28e84768143 0x1cac21d859c8147 0x7465d183428157 0x7265c680670391)) (q (w 0x5a4434833505ce 0x1cd439e81950e86 0xe441687330e76 0x34406d80ed01de) (w 0x232c08c84770926 0x1a4026801708ae 0x21ba0fec131019a 0x1a422b81fd0d96))) (q (q (w 0x18fc10641fd819a 0xedc0f8838b060a 0x2e3403383e5181e 0xb9c340867d0e16) (w 0x1f041e98a9f066a 0x1cd439e87430f46 0xe439986370e76 0x39c06d80ed01de)) (q (w 0x115c46584770926 0x334034804d002e 0x3ce2033c57f01d6 0x36c07780390e7a) (w 0x115c46584770926 0x28a0f8c0cd00d2 0x115c0fe81f100ce 0xcd478b406780d2)))) (q (q (q (w 0x189415140a387d2 0x28a0fecc990c12 0x115c249804d167e 0x28a106c069019a) (w 0x1a40268b3f0afe 0x3ac06684570926 0x32dc10640a380ce 0x33422b84930756)) (q (w 0x3ae03380eb041b 0x3ca413dcad30e15 0xb8e1828a9685b7 0xe141f487ab05b6) (w 0x10dc03342db9c16 0xb6a1a3c0eb10d2 0xe427e83e9170a 0x21bc465849305b7))) (q (q (w 0x13422b80eb068e 0x3ae03380cd00d2 0x13f41a0814110d1 0xde4051886f09ba) (w 0x2054465811d0926 0x19c1a6847101d6 0x1abc22b848d08da 0x6242764067819a)) (q (w 0x38740528b8d0d02 0x36c239834f1d72 0x11d424980391bc6 0x6540b440a388ae) (w 0x3ac2c2886e81d7 0x3b441680a310d2 0x232c476811901a2 0x284c40a80cd009a))))))) (q (q (q (q (q (q (w 0x19e22b806900ce 0xcd417387430391 0x378c39a873b0e66 0x83423b80db01de) (w 0xf04034804d0292 0x115c24980390e8e 0x33400b80671196 0x20a40ca8f8681d7)) (q (w 0x1340a48851167e 0x115c249874700d2 0x211427d80cd1196 0x3ae033801701d6) (w 0x1cec05182e70109 0x36c07680ef0e6a 0x134075847501a2 0xe408c874700d2))) (q (q (w 0x19c46584570926 0x6ba042c0cd002e 0xab4051c2ab0462 0x38bc148876701d7) (w 0x3ae41aa83530682 0xb6c23884fd08ae 0x232c249804d03e2 0x115c0428849019a)) (q (w 0x161400b806700d2 0x5c03380851092 0xf941d84017819a 0x19e2688906809b) (w 0x1a60ca84d50299 0x115c465806d0925 0x21630986bc80db 0x154c50a40cd89b6)))) (q (q (q (w 0x5263948e128283 0x28fa0b4c6011965 0x19242f34189836a 0x7c614082168393) (w 0x83639584510b41 0x171a16dc6c1153d 0x23b2173c6250c12 0x28fc113434189f6)) (q (w 0xe2e00b8874868f 0x27646e48aef068d 0xd1e109821704b6 0x1a41638cad0e2d) (w 0x1a626a8105032a 0x184c1d6c72d0d7d 0xe2c208c4d50783 0x21bc2858e30886b))) (q (q (w 0x10d621a887710d2 0x230a0f8c61303e1 0x1a8470244378a8e 0x20bc67b887e89b3) (w 0x1f403a800e89bb 0x171c2858c7a89db 0x1a457882f910de 0x21c430681b91a0a)) (q (w 0x10d41c58105091a 0x34145788b3080d3 0x2b12282c1b90c1a 0x21c4416850501a2) (w 0x2c1c45a45d388ae 0x1a42e94653906e 0xb2a034c4350716 0x1cfa2e9c10514e2))))) (q (q (q (q (w 0x135451186bf0d1a 0x126c45546cb8c1a 0x20f428280d10d96 0x85c109825b0ba6) (w 0x18340dc8cbf09da 0x115c21a80691166 0xf646ab40698716 0x85402583a7086b)) (q (w 0x29c40db82810846 0x2240828c8d058e 0x96c77c8dde8a0b 0x185c74c8213058e) (w 0x1a8c34884d70112 0x169443946cb9296 0x16541e8834d0b76 0x3a9a370c6a309ae))) (q (q (w 0x16ec2d288a7137a 0x1b8433783d1069a 0x194c35184d708ae 0xd341e846538d42) (w 0x169445585bb0b2a 0x22cc46088b919ee 0x8540a88653107a 0x10d41d3804b0092)) (q (w 0x6740db842306f2 0x1afc39f85050d96 0x1a3434886a10d46 0x185c4a5808909ae) (w 0xe2c246846d00d2 0xb1c3488e3a8093 0x51c0f889d880d3 0x3bc430987270d7e)))) (q (q (q (w 0x122034c0691c76 0x21ca0a3c38b1c76 0x33dc45341f199b2 0x3a9c41c84110847) (w 0xe2c351819d19b2 0x10d602489370646 0x33dc43f89010781 0xc8c21a8889105e)) (q (w 0x1a40a386a1126e 0x22220a3c38b0092 0x108c41c443589ba 0x10d43518cd91d4e) (w 0x4142088e3b0d42 0x124034819d028e 0x26f445240698716 0x1a8445a84570822))) (q (q (w 0x38ec35188af06fe 0x1241c580691102 0x51e0dc834680d3 0x183465f834789da) (w 0x1a6024838b00d2 0x185c26b87270d7d 0x1261c5804900d2 0xe2c396861312dd)) (q (w 0x108e3098ac880d3 0x123423680690199 0x3c2a066c0490716 0x344434843588ae) (w 0x21c40668691058e 0x1a8c0ce81f0819b 0x1a4066886903e3 0x212034c8710716)))))) (q (q (q (q (q (w 0x136c066838b03e2 0x124236848d00d2 0x2b72034c87110d2 0x1a8c6bf40858646) (w 0xb1c3488422819b 0xac50441f18372 0x108a015c5c90b8e 0x18340f8802b0d1a)) (q (w 0xb1a0f8c46d0372 0x108e34686910056 0x108c35e81f109b5 0x11b4034860d0372) (w 0x1a6024838b091a 0x20920f8c38b1636 0x7c4024881d1d56 0x137426c882689bb))) (q (q (w 0x38ea26ec0490716 0xfc2276c323126e 0xf7c1c083910872 0x2dbc71c893706ee) (w 0x231c30b87271c76 0x11b467b880f0646 0x1a8438d896e8703 0x13741c0882707e3)) (q (w 0x1a430b8049103a 0x21ba1c0c1f10716 0x24ca26ec8771d56 0x141616282cb052e) (w 0x7c426e459594e2 0x185c5458e9c83e3 0x7c61c5806903e2 0x137606884ed04e5)))) (q (q (q (w 0x154428487491cb1 0x3af2276c4571d4a 0x1241c081f109ba 0x1ca403340498716) (w 0xe0659b800e80cf 0x3f600780fd1059 0xe0407e8cf710f1 0x1e4040806710de)) (q (w 0x1240f8814707e2 0x1261c580690c2e 0x1494033c53507bd 0x126024885480d3) (w 0x28aa0a3c1e708e5 0xb3c43a41e780c2 0x3402024c0170092 0x2ea437d41f1832e))) (q (q (w 0x21521f8c6d10703 0x18241a340498092 0xd942e64347997e 0x41404244dd8c4e) (w 0x194e2778540810b 0x722337c4d7120d 0x1b54365c2271482 0xa942dd46e18d26)) (q (w 0x742152c68908ee 0x10541d341d18666 0x2d82376c3cd07a2 0x1a342e44717803a) (w 0x4d409184ec8e7f 0x13b62c2804901ce 0x250a3a3c25b03bd 0x1af23a4c5150a06))))) (q (q (q (q (w 0x301431047538c1a 0x1d5e39a8ea28eab 0x19ea3aec4450b41 0xb4c20847618886) (w 0xe2c3b1c8150823 0x1dc47b080488ee3 0x19be169866e8ee3 0x5044374775902a)) (q (w 0x1e5616981688f13 0x1e223d0ca6510dd 0x13b23b8c8770ee2 0x32d443c44ed8aa2) (w 0xe1c72b478990e6 0x1eb646188b6870f 0x13ec29b8a031075 0x27bc14a8d928f63))) (q (q (w 0xa546c547b3863a 0x182431287b31886 0x1ee607384348f67 0x18c41b282a30ded) (w 0x1efe00982ae8547 0x1f0e1c587270ee1 0x30d23b1c76310dd 0xe2a3e8cc4b13de)) (q (w 0x12407387f58ec6 0x5a465d88728fef 0x1f0c1c582d302d3 0x32ec41047f98fee) (w 0x136c30986b70d46 0x123423683a90ff2 0x12407387c30716 0x21a23fbc7f70afe)))) (q (q (q (w 0x1fdc3e1838b0cde 0x19be02480e7102a 0x1fd63378ebd0fe9 0x82c1738e2706ed) (w 0x2cf404f83c7040e 0x189471b42e78896 0x1adc3dc868b10e2 0x5a416984db102a)) (q (w 0x115c246846d0c26 0xe2c33787c30092 0xea43fa857f0ee2 0x19be3ba886882d3) (w 0x13ec3518a070fa1 0x184c22b85510b0a 0xa8c3678c988eeb 0x21cc27688710f66))) (q (q (w 0x184c434882d0eea 0x19bc2c284fb19ee 0x1dc41c587c302d2 0x51a0b4c7f50aa2) (w 0x379a0a3c2a50d82 0x2d94328821b1c9e 0x21bc75088730da2 0x86e75386df10f2)) (q (w 0x115c1a985a5028d 0x1247b08762828f 0x1e5443942a38716 0x180443942a5902a) (w 0xa9409884db0d6e 0xea4246846d1d4e 0xb4c70242a58afe 0x13b643c88150d42))))))))) (q (q (q (q (q (q (q (q (w 0x1a84438860d0d6d 0x4c426d8879028e 0xa8c2bf82a509da 0x124246846d0752) (w 0x5a43e187710716 0x1f0c337838a828f 0x27bc37d4147828e 0x1247b0814682d3)) (q (w 0x1bfc30d87d28093 0x17fc26b86b6828f 0x32cc43942a38d46 0x17e430288ae854b) (w 0x1806302887089db 0x19be2d281a50b71 0x1b44388842116c9 0x135c30586be8d9f))) (q (q (w 0x1dc62ff8a1c8ec7 0x1bec35984ef07bd 0x38443e647758da2 0x182c50e4795855e) (w 0x1ee632385e88f67 0x2401f83770795 0x1fd636986fa8f87 0x1fde43784d110d1)) (q (w 0x1fe61b681bf0b91 0x19ea405c0470bd5 0x18944a08eb307ea 0x1f1622587c490a3) (w 0x1ee20c2c2910309 0x18ac33d47b9871e 0xa8c16a8cb2918b 0x7d432482268547)))) (q (q (q (w 0x232e31686930daa 0x89a471c64707bd 0x17ec44248f98c5a 0x154403649018bf2) (w 0xa8e48082a280db 0x2406316823b0ce5 0x21d2483ca97117d 0xe2a151c8690546)) (q (w 0x19ca151c2a30e4e 0x2f9c439438b84b6 0x1be430d8871034a 0x135c16a49198e4e) (w 0x246434586b90d6e 0xa8c43486110e4e 0x193c33842a390aa 0x99e133838a9233))) (q (q (w 0x4c416a896d10f1 0xb544b688268717 0x24964e488789247 0x2494499c4d710d1) (w 0x21a21c5c38b1246 0xa8c6f8838b0c22 0x142478d8bea8547 0x3a942c28123023a)) (q (w 0xab21c5c5a5026a 0xa8c43a49238522 0x1a346ee8ae68547 0x181439386250d16) (w 0x331c49982d4924b 0x181439389250d6e 0x8e42e342a38546 0xa8c43a42399bb2))))) (q (q (q (q (w 0x3bac45d42a39086 0x38c441b4933916a 0x25161bf89bc927f 0x252e22b8f0b10e1) (w 0x1c9c465897d1479 0x259447181f49197 0x1be441f86930da6 0x115c43888cb124e)) (q (w 0x232e4a580ed0e4e 0x28f449984fb1221 0x238e393887108ae 0xd4c2de48cb9196) (w 0xd4c3eb4911834a 0x258617c88711297 0x258446585f911c5 0x1bfc27d8a3c9197))) (q (q (w 0x1c9c22b89110c36 0x232e4658df110e2 0x974471cc9f0ce5 0x168c48082e9044e) (w 0x17e42ef86451bfe 0x232c42a49018e4e 0xf141d948cb8546 0x258617c894a9223)) (q (w 0x1a2c37d84fb1c61 0x1c9c40a84d50d6e 0x21bc22b8f0b01ce 0x13ec29b893e92e7) (w 0x198c3a685a0927f 0x205426a893f0dfe 0x39c393886f12e6 0x198e22b8f0b01da)))) (q (q (q (w 0x198c3a6c2f90fad 0x21c415188cb06a6 0x232e4b885b68cc7 0x3892331c66310a9) (w 0x1a4c2e285c71c7a 0x1814312872715ce 0xf7c20b8670927f 0x14fc2958b430c9a)) (q (w 0x21e441689ef063a 0x3b439386050c4a 0xbe427d88ed152e 0x370c23683a9127e) (w 0xa8c3318855124a 0x1f5472246639086 0x1f561a984571d5e 0x1cac1a98961028d))) (q (q (w 0x20ec3ea88a90a6e 0x1f5622b8f0b01da 0x8fc0168d3d10a1 0x37642e285c70472) (w 0x214631285f10b52 0x115c492c5531185 0x22c442888b71152 0x213c23683a90faa)) (q (w 0x2146151866310c6 0x14fc33a863b0df9 0xc94016837307e6 0x37642e285c70472) (w 0xea423685f10b52 0x20ec3d685510c4a 0x213c3ea88b119ee 0x1c7445f855110c6)))))) (q (q (q (q (q (w 0xa8c33188a910a2 0x1ec44a0423988ae 0x1cac3ea88b108ae 0x139e1a684e686e7) (w 0x22dc1bf85650925 0x22fc3498dd90be2 0x14dc19289091932 0x1f54458862508ae)) (q (w 0x213c11c83730e56 0x1bf6151866310c6 0x2d823d6c5f11971 0xc9c11f8b27069a) (w 0x18941a08c990daa 0xbe439587d51162 0x218c41d80ed06e6 0x198c42782390dfa))) (q (q (w 0x1a8c3b842398546 0x18c429f86f6847f 0x13540ca85a08547 0xdce17483268683) (w 0x28fa29fc6c1129d 0xff20b6c63302da 0x12e47394027804e 0x198e2588ede87fb)) (q (w 0x1ee226ec60709b9 0x1c7c60b46fd8bf6 0x1ec63928e528ee3 0x1f123dcc72b1c4d) (w 0x8bc60347c58e56 0x214622e8e768fab 0x39021a3c2cd068d 0x1f1468d49098c0a)))) (q (q (q (w 0x1f462fe87d0929f 0xdd2173c72b05cd 0x1afc2df8ced1262 0x131c347848307f6) (w 0x2b1c345852f0dee 0x345410445bf8e52 0x25861898eca8413 0xb9a4b8c35313a5)) (q (w 0x1a8c6e042e78c2a 0xe3c5cb8c3492e7 0x299c5b78e3907be 0x17fc35184570dbe) (w 0x8fa4bec3231112 0xb4451349d38e52 0x126c4be883e93ab 0x115c44489d3115a))) (q (q (w 0x1bf43e184f28937 0x15e421c838f1b12 0x17e44e48d0709b6 0x13bc359871b0da2) (w 0x1c6c3688d070df6 0x9745058dd48d67 0x136c35989d904c6 0x17e44e486451bfe)) (q (w 0x123423682d10e36 0x1acc11f88688d67 0x126e24d871b12e6 0x1ace2d485df10f1) (w 0xb444b9449b8936 0x11b426d8d2e8f87 0x1dd24bec6a3091a 0x296c10d87711202))))) (q (q (q (q (w 0xea435185cf10e2 0xea44be857f0e36 0x177a10dc7c30e36 0x126c43c821b0b52) (w 0x1844541421b8472 0xc8c08289368937 0x331c34689088eeb 0x240675e88148f87)) (q (w 0x13ec2868957105d 0x36c448184d711da 0x1c6c368890105a2 0x2ba2481c23910f2) (w 0x1802484c4570242 0x25b44378c3d1c62 0x242440a89af193a 0x1c6c368829f10e6))) (q (q (w 0x8e410d890310f2 0x21a44ea89008437 0xc8c3938e2c9207 0xe2e2a8838b10e2) (w 0x21cc1c58a891059 0x126a1c5c5511206 0x26bc67b882d0eea 0x21a414f838b102a)) (q (w 0x3af44d78b1a8717 0xa7c434838b10de 0x1dd613082268717 0xb44481c4d70d7d) (w 0x8e41c5821a9213 0x1c9c30889088717 0xe2e1c58842926f 0x25cc437894510e5)))) (q (q (q (w 0x293414f89af08ae 0x1afc21a860092db 0x25b4394881509aa 0x210c526829f135e) (w 0x12411c821b0716 0x1bfc36a88f88437 0x19e21c5c9ef0df6 0x393c6d648f98c9e)) (q (w 0xb4c40a496d8ee2 0x2756030813a92fb 0xf3a10dc21b10e9 0x35ec40449dd80ee) (w 0x38bc4e049e585f2 0x280e0728ccf10f2 0xf2a036c06d10f1 0x1b44d74a07949e))) (q (q (w 0x1b61d487f7053e 0x126c358832304e5 0x86c11c806d01a2 0x8401683d080db) (w 0x1be4164862d0386 0x1a2c348843915ce 0x2dbc71c86b707be 0xc8c06887270c22)) (q (w 0x1b411c88151582 0x2ba445d406d8436 0x34c45018deb1112 0x2dbc71c83df0806) (w 0x205456084570e4e 0x21bc246846d09b6 0x1b610d806d0472 0x1ac603689370471))))))) (q (q (q (q (q (q (w 0x296c71880850e61 0x1c9c042c86910e2 0x21bc23682d10f86 0x21d403686b10472) (w 0x21a461e8e3080db 0x123426d89c90c02 0x1ac638d86d108da 0x26bc09085530929)) (q (w 0xa7c22b86b10936 0x1ac603682390d42 0x1c6c6d884d70109 0x1ac416885ed05a2) (w 0x1b643a806d0472 0x150412e84ef0e29 0x189430381830ce6 0x27643268d871932))) (q (q (w 0x21638e86d115ce 0x21ba0c1c07b0295 0x90c594406d80da 0x38e437f8c010daa) (w 0x1ca429b8d1f0646 0x344036823904e6 0x2c140e145418436 0x2cb41638a7d029e)) (q (w 0xb4426a8c8f0d22 0x86c068848d0a82 0x9ca2a0c23900da 0x8e4036821b1726) (w 0x1d8c3e1421b8a82 0x11b42a0821b05a2 0x1b611c806d0e52 0x86e6f3825d0cf1)))) (q (q (q (w 0xcea11cc0ed1059 0x1b443a454185d2 0x1ac63938d3080db 0x1b237cc6a11229) (w 0x2764282406d8092 0xee61dc84f68a0b 0x112c4ec864d0ce1 0x1b4438e808515ce)) (q (w 0x5c03640858c4a 0x13de34581c880db 0x1d8e2d48ddb0f59 0x24564ec8b81044d) (w 0x3ada49bc0870335 0x8943248dcd1da2 0x282626586b69407 0x161a505c2fb0fa9))) (q (q (w 0x29344424a13875e 0x1e560d28794943b 0x1fba513c11d0269 0x28c677682af0356) (w 0x28ce37d853d105d 0x274e44989d31119 0x28ce17c83071465 0x28fe293853907bd)) (q (w 0x292607f846512b5 0x1a8c2ff8a0913a5 0x293e324867893a7 0xdc44fa80290915) (w 0x2a2622e89bc94db 0x17421483af19a2 0x2b0617d8bae956b 0x26ca564c40f1cf1))))) (q (q (q (q (w 0x89a567c5a90bea 0x1f542dc4ad984ba 0x14bc29b883095bb 0xa242288a4e95f7) (w 0x1dea582c72b0716 0x255217ec2fd0616 0x6ae0d58d8506ae 0x18ac5c886951925)) (q (w 0x2c1e14782aa92ab 0xc0e1828303055d 0x21fa58ac5ff1531 0x14f40b449d393a6) (w 0x2ca61c5882c82d3 0x15f2596c4c51ac9 0x394437e895b08c6 0xf7a598c52f098a))) (q (q (w 0x28bc4424b3786de 0x2d142078bee9693 0x1f92207c4991242 0xf8c1d947e58e66) (w 0x1940298ac896cb 0x2b2609c84991242 0x233a5b7c12318b1 0x103c490849504b2)) (q (w 0xdd400482b2881f 0x18945408e7d082a 0xace14081c90c56 0x28b2467c1a51ead) (w 0x754159492185f2 0x17e43518dcb0fa2 0xe2c32486b10996 0xace16a87270a7a)))) (q (q (q (w 0x294a3e8c4c70d61 0xcbc5d74a2d869a 0x2dce1a583451503 0x3e225bac15f07bd) (w 0x2dde68387710c56 0x2dee36886a71b76 0x2e0605f883f106a 0x214c40685fd1609)) (q (w 0x28ac582c06500c2 0x240406f8b810a7a 0x37bc05f8b7b1bde 0xe2c0ec8b30971b) (w 0x2dec29e88890fd6 0x12345c0886f171a 0x2fc48080df01a2 0x2fe036886b1bde))) (q (q (w 0x39fc01a840517f9 0x214465381390b0e 0x1234731812111a6 0x20b429e83809663) (w 0x1b4438e8dff0656 0x38c06f86df1662 0x1b443580bf1202 0xace1598972817f)) (q (w 0xe061ec83db0af1 0x21646dd871f16ed 0x219c35386d100da 0x329a42cc0bf1bde) (w 0x1c741f8490189f6 0x2fc4338dff0656 0x216442e89011bde 0xbb419343f1817e)))))) (q (q (q (q (q (w 0x17bc10085e490b3 0x3ca100c68b0d26 0x2d123a7c6370e9e 0x2fda42ec735024e) (w 0x2cc673f858716e2 0x20525bbc6870551 0x2cfc41643f187e2 0x2e0659f882896f7)) (q (w 0x2a5c17c82db0df5 0x2e3622283de85b7 0x24ec2d08e1b0f26 0x24ee39584c90a5e) (w 0x21e449d819516f5 0x20ea5cbc3f11723 0x2ac474b4ba9967e 0x1bdc452861b034a))) (q (q (w 0x3445ab4ab19932 0xaba5abc7950fae 0x28960d287d7144a 0x21ba466c77d1199) (w 0x2a7a5cbc855172e 0x21aa5d5ce970d02 0x345a5dfc06d172e 0x18941b486071b42)) (q (w 0x2fae65586be97af 0x2fbe1578291178d 0x2fde29384630905 0x1d8e31285f10ec5) (w 0x3016406843f0ced 0xaa415580191d1d 0x230c24c86870d06 0x2b92603c37f15aa)))) (q (q (q (w 0x26a572c4550d06 0x230c434409b8082 0x3afc6a8845510e6 0x2abc30882e90676) (w 0x151c26786b10d42 0x19bc4214c0f9cd2 0x2154309860110e6 0x192c6078b9d0c36)) (q (w 0x18443c9812f07be 0x12342678aaf0d62 0x19be62986a10afe 0x2c07f8c650911) (w 0x1a7c175829d064e 0x149c231815911d6 0x126c2f685ab07be 0x1a8436882d512e6))) (q (q (w 0x1a7a24dc66f18a6 0x5642d5832705d6 0x4bc29384631b5a 0x3afc2a086d11bfe) (w 0x12240058c64825f 0x2a214ec2b5053a 0xacc768817b02ea 0xa7434f85ab1d6e)) (q (w 0x15e4134845308c6 0xa045a18a930cf2 0xc746d688eb0c9a 0x4bc29e838b064a) (w 0x126c30984d91412 0x314c337857f091a 0xf7a054c6d10d42 0x2a437d812f8a4e))))) (q (q (q (q (w 0x19da054cc530da2 0x21a20bdc62d0476 0xace421829d945e 0x19e43098611102a) (w 0x19bc174833b04ba 0x39a420b86a10d9e 0x20b2054c0a90c96 0x884111425d860e)) (q (w 0xad63088a088447 0x1712175c69315cd 0xc9631288fb08fa 0x32640fe86d3166d) (w 0x2cdc3698c9883fb 0x3324660864708fa 0x205220bc6b10c4a 0x2faa229c6a11b66))) (q (q (w 0x209a23ec4cf05a2 0xaca229c47d08a6 0xace22986a1056a 0x126e5ab86951561) (w 0x186c244834d0fa5 0x1bec37f84d98d2a 0x1e54068849b05f2 0x1a146f98c928937)) (q (w 0x14bc5ab8e970d2a 0x136437d4541834a 0x3442a082f919be 0xb7a26cc52f0f2a) (w 0x21c22a0c48901a2 0x341a2bcc84309b2 0x186410d47d38ad6 0x192c26286a70e2a)))) (q (q (q (w 0x14bc5a887710ae2 0xcd46bd421b8876 0x24ee49d81991012 0x43426487cf10f1) (w 0x1b8a558c81512e7 0x118c2b584891712 0x86c3e784c507be 0x36ec62986d10a5e)) (q (w 0x48409882d91522 0x2c4c2628a348437 0x151c72888888dc7 0x48409c849500ca) (w 0x3af2548c52f08aa 0x2a443718b5781a2 0x22fa10dc21b10a6 0x38643e782f91276))) (q (q (w 0x1b8e427810d0992 0x18ac6448b87058d 0x2c4c4748c970d3a 0x364c113493b8a5e) (w 0x1a4c36a8189052a 0xf7a548c6090c4a 0x1e4c4748b878c56 0x2e2662983de91d3)) (q (w 0x15f45cec4450b2d 0x13243c98b8907be 0x1f8c43c4b898a5e 0x2e24728809906c6) (w 0x266297848d102a 0x5cc43481e700ad 0x15ac6b982ed064e 0x14bc0ac892f08c6)))))))) (q (q (q (q (q (q (w 0x22ea02bcc5307be 0x20fc24c8b0506fe 0x151c17981211456 0x7c40f3880c960b) (w 0x2c1427c82ed064e 0x118c64986fb0c5a 0x79e433852f0da6 0x17f431d8e491175)) (q (w 0x1b5414a87b90cee 0xf7c31584451926 0x15c45a888903ce 0x121202bc0990a5e) (w 0x79e297846316ae 0x58c00581011cc1 0x314c1ef84631ae6 0x392c48a82250412))) (q (q (w 0x43447443278a5e 0x21e2316c52f0992 0x2d5c4134327864e 0xf7c2318cf9090a) (w 0x185427587b90c9a 0x24541408327098a 0x21e2193c52f1c96 0x23a629784c916a2)) (q (w 0x5d41d28e030911 0x379c1348373084a 0x1a3c35387150156 0x1dc432581590ae2) (w 0xf6429786d1125e 0x7c44064b578876 0xbcc515883f00c2 0x2d5c4448867160a)))) (q (q (q (w 0x23a440a852f091a 0x1a745a6837491d3 0x33e408682cd192e 0xe92166c52f0992) (w 0x66c13484250136 0xf642b887150156 0x2454327843b07ba 0x13a45a2409b9c96)) (q (w 0x1f843c38ccf1e96 0xd4432187df0fce 0x16dc72388fd06ae 0x209c45d85a506fe) (w 0x17f404d88b51112 0x193c33b86790c36 0x123448a824b0502 0xb34725843b0806))) (q (q (w 0xf6429788e90412 0x8f44f7819a8137 0x13ac31182810512 0x388472884210836) (w 0x7f204dc52f0136 0x354442c41fd9522 0x24bc2318d7319f2 0xdca11ec4c90a5e)) (q (w 0x10646ba88df19f2 0x132470d8597032a 0xe742f742698ae2 0x45a0ecc65503b2) (w 0x1a4c6a342cd8182 0x326447d89411b86 0x34a21abc6050c4a 0xe76263852f1a92))))) (q (q (q (q (w 0x2f9c1a88ee31769 0x16940d289f11d2e 0x13a67258914874b 0x190a1aec3eb06b9) (w 0x230c3ef81cb18c2 0x2f1c3998b0b1c92 0xabc34380b70036 0x186c49382f91d2e)) (q (w 0x3c744f88be707d6 0x1694380806d034a 0x9722f7c8711086 0x1b4417c86fb0a7a) (w 0x2ebc3a5873a8c47 0x1a1c14782910036 0x69474b87d7055e 0x188c1a188430cab))) (q (q (w 0x17bc4398dff0656 0xbe43c845ef90e2 0x25c580462389f6 0x2f9c1a581e304de) (w 0x23ac37d861b05f2 0x32dc2c2842709f6 0x186442186d10aa6 0x25e357886f0b9e)) (q (w 0x218433c864d1229 0xcac1378dff0c32 0x1bec17c83450696 0x161421384fb02b2) (w 0x1b443578553196e 0x21c42f7886f012e 0x117431e83a4812f 0x5664618e490d0e)))) (q (q (q (w 0x28ca1d2c5511e59 0x2eac54f83a50d82 0x21e44218551170a 0x19541a145ef812e) (w 0x56472483070e06 0x2efc29e88a7106a 0x212443f849b115a 0xa7c04b86df0bde)) (q (w 0x15445c283a482b3 0x220442588b5074b 0x56604b8159114a 0x10b424dc5110b11) (w 0x195613883488bdf 0x21665b887ab1471 0x23a642083a510cd 0x16f42dc83ab1559))) (q (q (w 0xbf41a587d50456 0x392c48a824b1286 0x161421484fb0f56 0x2e145b885ef0b0e) (w 0x1b7c42988471052 0xcb45d743ab891a 0x92c17e83450696 0x14043d58e4b122a)) (q (w 0x161c2c2842909f6 0x123441f8e630bde 0xeac1d282090756 0x25c0ac88e90412) (w 0x161c7118858874b 0x2e144178e7f0757 0x215c44482090aa2 0x56404b83a5108a)))))) (q (q (q (q (w 0x18e0318db6874b 0xd2a1d2c3a510dd 0x2ebc125884585fa 0x10a427d87ab09d2) (w 0x39fc2c3858516e2 0x8242a88837170a 0x2204425885f116a 0x25c0ac83a5114a)) (q (w 0x52c2328ca4812f 0x13ec0a34159890a 0x1b473f8585178e 0x51c5e3874c828f) (w 0x2b9424a874b0166 0x161427d879501a2 0x51e0d2806d1cfe 0x5662668ecf02b1))) (q (q (w 0x1e5437b80d11c29 0x210c2a98146874b 0x27723a6c0970752 0x16945f64795899a) (w 0x20b428088731776 0x39fc195827d1bfe 0x32dc1a2834b0b0a 0xbe442a82090aa6)) (q (w 0x21e448086d10df6 0x1d3404b88430752 0x2a7c29e853e8e9b 0xea40a38b81152e) (w 0xc2c63a41478aa2 0xc2e7118bbb1286 0x39fc27d84e90496 0x20a45b885870b0a)))) (q (q (q (w 0x2e141d488410412 0x1b2454f453f8aa2 0x2164414ce8d0d93 0x161c2c28e7f1c46) (w 0x15445c2806d0dbe 0x25c3a681470a7e 0x2dc4185409790e2 0x15445c285871cfe)) (q (w 0x25e04b886e828f 0xc2e06e8a271e3d 0x2b2229fcbaf1089 0x140008f1d0246) (w 0x165c2853f0616 0xcbc381878d1681 0xc2e2d2834b068a 0x2f9c24881e51611))) (q (q (w 0x37430d81350276 0xc2c17c82fd0dfe 0x142ad85611e3a 0x14fe19986548617) (w 0x2dda2adc36307bd 0x398c56a88c303ca 0x22ec444837f0766 0x9bc33b4561891a)) (q (w 0x18ec2c3834b084e 0x158432ac5510e0a 0x15041a683691086 0x18946d6829f0ec6) (w 0xbe464c86c10d2a 0x5619282 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,314467298823811583527534960665),(3,8412530502476195242009),(11,8120885333),(18,66498963705999737574629509),(19,108313439338637),(21,70126147164364328548991125),(36,11342110805),(38,418877101442646084),(40,13745371881479),(43,348491185187354211584136312548354664939607),(49,40134926172177),(51,1013431426824650909),(52,123709890871453),(54,16979255381),(57,8560262138234951311495),(66,77078356097894928780697781),(69,8523395679932774531204),(70,7674552683927042113669),(75,633901773084929547081001934935),(76,5192923324204642625082327059587096),(77,5192923325111779743197158968377431),(79,8560262142083443769477),(80,110621398517228526578942012),(81,722987208043732520057752944644),(82,27203967239142594794635270),(83,574473094970082798742581878982),(84,5192928284428608701015334098575447),(85,9335065933273747808416),(87,7969952822025031950483),(88,7563957791726800871560),(90,68725181653069),(93,10847149441632870662150),(95,9335092916379678318617),(97,108312298430598),(102,1121523315305283753),(108,1842018978516606982),(110,1823973793681547270),(117,88255274419400942389723140),(126,815233455163998236),(151,1139532216055480524),(160,68725987008597),(162,90716622331972),(163,4685909891719669071901),(164,9335178538108174434461),(170,47834259333127),(171,125909249401001),(172,66498779297091501178405012),(175,9224371956933029240979),(178,1071984268623061157),(180,9445872513898264248477),(181,1148544912062988454),(182,77380587552798587014054061),(183,2662693),(189,9445872507300859060397),(190,846777897163571333),(191,968391031363379333),(192,66498963579883003948712076),(193,65287897906426778783719557),(194,2028451434957481429006789376000004),(196,9335097462319832473769),(197,222109872128044),(198,9445881522747390468275),(199,8117535765863527415836),(208,83568588398613),(209,4026900521),(213,454903698095767557),(216,98966247743509),(228,9076843046387410395302),(232,69827176136751),(236,9076838540037728886919),(238,69827377872990),(243,76472860111865544543232025),(246,10847149439983603220503),(248,9335065933273747398801),(250,9187550532977523703905),(254,77380587638366979531382953),(256,9261337508720391168169),(260,1153060607123431581),(262,9335065932173967360145),(269,348491185593009834924441060994875667439641),(270,140204712886445),(271,69827176439887),(273,1564845),(283,563000536124137532),(284,85767611654165),(286,77078356066364233897836697),(287,1153058409308496073),(298,3020234781),(302,10469482549),(307,1153051262549614759),(308,5192928275965058052566550930882713),(310,8043753310768959438996),(313,85772108210197),(316,9335079443514820132892),(317,314467903286734918135088365612),(329,67623992074276),(330,12483698857),(334,109957001584665),(336,9445795938959898312873),(337,9445872513899338244253),(338,1153058409375268966),(344,1148554809681100897),(345,633902378322553048303303376983),(346,1153058410315030729),(347,1071986469257216060),(358,6641530511650326749316),(365,1153060607592751191),(366,17249050720),(367,77380587539282838314983444),(368,463926291117604911),(369,8523259949),(370,8523409190730717511876),(371,5132009246631676910779277793239209),(373,1153060608197550268),(376,1157562007659970644),(377,47832312815641),(378,77380550686333686760734924),(379,9445881518899099820187),(382,222105442828317),(385,3557138452),(389,348491185024852265257888649984681353388057),(392,563000534513369133),(394,4612235513113438691357),(395,129757876101316),(402,626472924070994128540360417464),(403,42540427879315699656266629269276311639),(414,68727664812061),(416,77380439947315850935247001),(419,1139536611954204825),(427,9445872513349582553256),(430,11953981098307493601284),(441,860291444757594268),(448,123160269340877),(451,31133160660864922755940356),(453,1153060607593136285),(461,8191327264457945718919),(462,77380587629359780612186260),(466,5192923327529446914979628344320041),(469,314466089897991985392175620125),(470,1121523865665339576),(476,954878033323925636),(477,66498779337646440900370566),(480,1121520016770400425),(482,900803498021822473),(489,12839492374438441771036),(490,633902378433319108630298624204),(491,224306412503116),(502,8117378109642684268596),(504,1139537711398584407),(510,1040455223679312073),(516,33551012273072582468943916),(517,454889953395154949),(518,222105442885678),(519,38387158331941711673212932),(520,136904298537113),(523,77380587629360880392249441),(529,611612505554079163135789801636),(538,454911396825079828),(539,1004359347591594057),(544,123709689569481),(553,77380439893251212245450776),(574,9445854479156642119833),(575,70126147164367078200475797),(589,53331683287069),(595,999917878962077846),(598,1013428127551529110),(620,77380587521264585139462185),(622,125907840344228),(627,76473007712841921343168532),(628,1153060607593193646),(629,9445804946159153053865),(630,136904834859108),(633,101716705206406),(635,9261310487124505911462),(642,9334881263145949929620),(651,26575601681),(654,8264952076524132671509),(671,8523210793),(672,633901773121805020832730742837),(677,1824027674583752780),(685,981901830581199045),(688,5192923325413826730638633857638453),(700,77380587534781988608475189),(711,810733705034899477),(712,636369190424472543453699539080),(714,6789217066326523355284),(723,68723436593188),(727,563000534983155748),(728,37782953708079374922121269),(729,8389492795),(735,1139547610023633080),(736,1049450876786745509),(741,8449626711987856973988),(744,26391030702085),(745,6789217066326187810969),(746,140203236565190),(751,140204444541154),(752,68727664902197),(753,1153058409308528856),(756,1071984270166769830),(758,140204444524728),(759,53331481927709),(768,16712015972),(785,140204711845949),(790,633901772974199539196700827801),(794,8302007727800893153481),(795,213856219611140),(809,8265145769249046364316),(810,77379959890563287485177916),(812,53332421550148),(817,1139534415213011077),(818,25841275027464),(823,5192928284428608701010384484311127),(856,139104932913368),(857,136904701681790),(858,29138735923205),(868,8523571287),(869,74357498236005666696560809),(870,1139538264443093156),(871,9445881522749001294014),(878,130300517498933),(880,76473819464163364680597673),(881,5192923331156408841256011123859576),(886,574473699433001609407595872390),(892,1148557009912398040),(894,127007486189734),(906,1153061708313116862),(907,3136216737647807332357),(919,46732801155080),(920,85768417288277),(921,216055242866692),(922,218254266122244),(923,103912238432348),(924,213858904293420),(925,222652312633348),(926,224851335888900),(927,1112516666678870180),(928,21762140573662811898560516),(930,8412399899736201928725),(931,126455716831366),(932,37782363340203724858834988),(933,391858250309730311),(935,25388475337673277540712452),(936,68726255132717),(937,9187586560124268249257),(938,4021840609816753848364),(939,283750966988161028),(940,3350805),(941,3318043),(942,9445746396616225038496),(944,9445795942808457650352),(947,3350821),(948,3186983),(950,3252519),(952,1148557009711014095),(953,216057927548972),(954,131404123218092),(955,217707194990636),(956,213861052039244),(957,222105241501740),(958,224854020571180),(961,1480737233094692327419541605974025),(962,3350833),(963,216060075294796),(964,136901546721382),(965,1040449725718405270),(967,1153061709118496958),(968,140204712886460),(969,9445872496856035664072),(970,70125556787483129102409863),(971,10219933115482406223945),(972,3252549),(973,9445746396615218012313),(974,3318085),(976,1008875041712414745),(978,3252551),(979,3318087),(981,222657145061452),(982,129757876101284),(983,217709342736460),(984,1148541614467260561),(985,9445854497301805670601),(986,3219805),(988,1139538264174731440),(989,4021840617514677665836),(990,3318097),(991,270245116042616837),(993,9335174023512558469304),(994,1139536614907257008),(995,140203236565158),(996,3318109),(998,486444288650321940),(999,9408979012007151444116),(1000,1139547610426384597),(1001,9445881521098727366875),(1002,4575283464424686755886),(1003,454900949786730537),(1009,140202833862860),(1010,30829121195326570865147908),(1012,959377234770149510),(1013,9335065928324669931654),(1014,138548934582325),(1015,18135842856281024290144260),(1016,18135842856281025699545094),(1018,1153060607593504956),(1019,136903761068104),(1020,8560320698774204096645),(1029,74357498236005667501695111),(1044,2576173056904240336005333825191964),(1045,98966516506685),(1059,9371909852130196578344),(1064,6107619353),(1070,14647138180724011712516),(1121,463922444504809545),(1122,9445872504002324308144),(1123,6936804533563372576901),(1124,69827377741886),(1125,77380587498732843107631172),(1126,4095636594410358423596),(1127,88859811332358983263518726),(1128,108313439240333),(1129,53332152991769),(1130,382838957635182617),(1131,9408812373322977894598),(1132,463922444504735766),(1133,68725987065933),(1134,53332018831433),(1135,1153061708313116883),(1136,8449581680390435315848),(1137,77380034150447230279761988),(1138,959353042293014660),(1139,563000534983155732),(1142,50583374045204),(1143,9408839395470833500310),(1144,69827377725500),(1145,7969952822025367224453),(1146,7969952822025367494789),(1147,1148557009912430812),(1148,9445777915215942647983),(1150,60480052568134),(1151,977347095474798616),(1152,14831853655),(1153,9445854489603344892057),(1154,8117540287063797440665),(1155,139654620708924),(1156,9445854489603344867481),(1157,77379369779402714337017896),(1158,201766424133708),(1159,9445746397716005191881),(1160,60451899439488349652942889),(1161,977365238222061640),(1162,9445872497403442348204),(1163,454914145604149284),(1164,9445795942808659026095),(1165,8707894651363880632489),(1166,74357498236005668642955430),(1167,1040449724912705683),(1168,1153052362061512893),(1169,29139474219027),(1170,463924093772251209),(1172,8449622213886123122823),(1173,119307279958088),(1174,9445854480807251845289),(1175,1148557008301686972),(1176,1153058408100339896),(1177,628943061603883818725048492073),(1178,689132662241525788),(1179,7416352314489421627529),(1180,8117540287063462060180),(1181,42540427879315699766978620558998306964),(1182,84122639433780),(1183,9335174023512558469308),(1184,1153060608197492924),(1185,3320765255823988736044),(1186,4685936918815998361673),(1187,846777897163399315),(1188,3136207726600731828249),(1189,3726625148993857298473),(1190,968384434159108228),(1191,626467785877943291241995747504),(1192,1153060609605738557),(1193,990910129817165977),(1194,76472860116369144171569353),(1195,9445872513898734067869),(1196,1153058408234655928),(1197,9335025395928627650708),(1198,121510330744989),(1199,101715093651496),(1200,68725181423645),(1201,1153060607593390268),(1202,1153060606586618013),(1203,7969952819276588228755),(1204,69825498636368),(1205,9445881522746786488477),(1206,1148557009711046881),(1207,9445854497302006636713),(1208,633901768398830479986183807017),(1209,9335065928323327795326),(1210,69825498669118),(1211,9445872507302470000848),(1212,9335052421375286984858),(1213,77380587521269540660576461),(1214,136901614182424),(1215,139103053660317),(1216,46733808001044),(1217,1148554809278390456),(1218,9445872513899069612189),(1219,1144045712428294318),(1220,9445804950007913750725),(1221,1121517267924459668),(1222,562979093835128857),(1223,77379554463061318557016224),(1224,8523538454),(1225,572025878662783005),(1226,454896551270359060),(1227,117110136283270),(1228,40134926082070),(1229,8449599696438547423365),(1230,9076816019291618558130),(1231,7969952819276588228756),(1232,68725651243059),(1233,623993719446414914264226988204),(1234,117108257235078),(1235,1450044),(1236,574469467639149514019320307732),(1237,9187433413538822389784),(1238,136901614051380),(1239,136901613223960),(1240,69827377725493),(1241,8560320698775009566884),(1242,9076816018191502762162),(1243,8560262140434176311432),(1244,8560262144832491298952),(1245,45633759518740),(1246,572010484829143110),(1247,1139547610493419735),(1248,69825498677335),(1249,563000536660877337),(1250,4095636601008770613294),(1251,8389001245),(1252,140204444549336),(1253,1040432),(1254,1450111),(1255,9187586561773334364313),(1256,9445881522749001547998),(1257,5192923331458861706594608896180296),(1258,40133852299281),(1259,2140029502323630850052),(1260,139100905971886),(1261,454892702644117542),(1263,109406776270916),(1264,29139004497928),(1265,68914527372429977790414868),(1266,9150436320062401396777),(1267,67627213692964),(1268,103912238432364),(1269,572010484829167686),(1270,3726571094801937383449),(1271,139100905914525),(1272,463926291520200745),(1273,81919790981188),(1274,8560320698775009263749),(1275,59380406575172),(1276,55531042119757),(1277,130300517498972),(1278,109413085282471),(1279,69827377856604),(1280,9335160511064878760114),(1281,4706091021030469692804887165108393),(1282,53332018634781),(1283,70125372288515545212592150),(1284,9445854497302006898889),(1285,37480722140568683440119854),(1286,972895731307806868),(1287,140204578291884),(1288,7379508369781562966041),(1289,436900845800972297),(1290,68725987065941),(1291,8523161617),(1292,9076816018191838306482),(1293,8389042224),(1294,9150485846458861035540),(1295,1153052362061512877),(1296,1153058409375523029),(1297,9187586561774139646105),(1298,66498890031566697129222185),(1299,47830433693715),(1300,4686022489958167199788),(1301,5838675976),(1302,887249263464357913),(1303,47833655091225),(1304,3726512548007116963846),(1306,9371846778644997677081),(1307,454892702174330888),(1309,10133643272),(1310,454914145604223049),(1311,139103053717710),(1312,1040433780048076967),(1313,70126147164337935236415580),(1314,1143983031339098165),(1315,454914145604149268),(1316,1139529467276009619),(1317,136901614182452),(1318,40134926082068),(1319,9445777927860393476271),(1320,22541666271249),(1321,328801260268757017),(1322,70126147164337935236169813),(1323,8523620444),(1324,10133643284),(1325,125357748035653),(1326,563017029805252677),(1327,1450046),(1328,3726656680789191073817),(1329,46732801359901),(1330,563003285439946777),(1331,141303955308668),(1332,53332488560657),(1333,684615869347307573),(1334,70126147164368727669645445),(1335,9194119188),(1336,103915996954781),(1337,1139538264443338916),(1338,9371594577066536345673),(1339,68725651431484),(1340,563000536661000252),(1341,3726625148994528288793),(1342,828761849185280148),(1343,382835108740366361),(1344,1819524072674304041),(1345,1139547611433074872),(1346,1783494178157273166),(1347,436895897662758937),(1348,572010485097619526),(1349,17249017982),(1350,8389115933),(1351,1148554809748152533),(1353,9445881522749001547966),(1354,74357498236005667501834374),(1355,1040444),(1356,9187586561773334503608),(1357,68723033915428),(1358,117112149426308),(1359,8523825239),(1360,9187586561773334241433),(1361,9076811516241478590614),(1362,4026867729),(1363,9187586561773535666329),(1364,9187586561773535436852),(1365,572025877857533981),(1367,9445854497302006898841),(1368,9335065928323327574040),(1369,1031448024021803144),(1370,2576106208444350366860598569017353),(1371,562997787881807901),(1372,1153052362061488304),(1373,1121523864994226360),(1374,572013783363952665),(1375,495452589698629654),(1376,1819487788119498793),(1377,9445872477612233072813),(1378,562996688168656916),(1379,9445854497301537136824),(1381,74357239914028594649227462),(1382,9076811514592278274246),(1383,1040457422299799716),(1384,68725584339004),(1385,38387490413869084560539692),(1386,463922444504735782),(1387,77379554481080115515695264),(1388,105015844151468),(1389,9445746394417134690464),(1390,307039658735623721469522329636),(1391,9445746397715736682656),(1392,77379554476576516559077533),(1393,1121523316177961144),(1394,8117526740523471757348),(1395,1153060609606852796),(1396,463918595878494230),(1397,7969952822025031950489),(1398,9445881518900173889726),(1399,1022420481855627428),(1400,1022418282630906004),(1401,968391031027835033),(1402,77380587521266241387331744),(1403,8302021240249378193558),(1404,1040457422433992870),(1405,1139534415614607388),(1406,463918596079820822),(1407,1135011021691650204),(1408,60480052568102),(1409,9408852906269715611798),(1411,32989308690452),(1412,56631627399206),(1413,463926292795432998),(1414,1139540462862303355),(1415,8523849815),(1416,8523409190730717003911),(1417,9335065929974743187604),(1418,9187586561223578689720),(1419,9076870068535266418886),(1420,69827377872958),(1421,136904298799288),(1422,68722228437009),(1423,16912711741),(1424,9445881518899099844780),(1425,1135033560404377661),(1426,1135017067729715261),(1427,77380587570812985120686244),(1428,1153060607593136156),(1429,68725987065885),(1430,8449622216635707891860),(1431,1031448023216103557),(1432,14610393316863263711261),(1433,9445804950009323200717),(1434,9408969982265559056532),(1435,1031444175731146949),(1436,3557163037),(1437,7969930299079226892424),(1438,8302007721203017785480),(1439,8523259933),(1440,250093509938992619872183500836),(1441,9445881522749001416890),(1442,14647138180724011745284),(1443,222657480679500),(1444,9150485846461948174361),(1445,2080831),(1447,9445746397716005191887),(1448,1148541614803321039),(1449,66498890031610683836121220),(1450,14831853662),(1452,65289669010057028514799751),(1453,3136320334185749331972),(1454,46731190542344),(1455,55617265986633109827395657),(1456,382843355748802580),(1457,31131979875570177766735876),(1458,364833905914200072),(1459,633901773084911518939671339176),(1460,7674638256168252833801),(1461,15944596389893),(1462,6510313563),(1463,47833654960135),(1464,69825498669085),(1465,222109872128041),(1466,75566055071188231870718099),(1468,6510305365),(1469,10470023221),(1470,5704458259),(1471,1148540514956067020),(1473,25389360799403214108672004),(1474,8523595835),(1475,139104127500494),(1477,8117540287063797440669),(1478,123709689569486),(1479,9408812373322977894601),(1480,9372085523859530522677),(1481,1139536614907093149),(1482,3726625152843020312601),(1483,76776124638478873618284631),(1484,218258762702873),(1485,68725986992208),(1486,9445746397716005191885),(1487,8523849787),(1488,8389361723),(1489,69827176046639),(1490,69825296998447),(1491,436889300592959505),(1492,1116978478018658357),(1494,29140078370836),(1495,222105241526313),(1496,626472621138346745410595561624),(1497,8117535783463230546077),(1499,4575283472122610548785),(1500,486444287844851717),(1501,3320778767723590647824),(1502,1040453574143418569),(1503,9372085527155850346583),(1504,981902929958609095),(1505,8523218991),(1506,25390246441303524050518020),(1507,25390246441303524251942918),(1508,9076798001594171465878),(1509,1148557009711120606),(1510,25389360799404313821626372),(1511,1148557008100319422),(1512,8389361709),(1513,6375833623),(1514,77379960255384546129690686),(1515,9335083944373252595860),(1516,1148555359436914878),(1517,8523726907),(1518,68726255427661),(1519,56631425687559),(1520,29319956358351318570876972),(1521,56631627227183),(1522,46731995848709),(1523,59380540940324),(1524,30528771529027799841030148),(1526,56631426293839),(1527,1703910595355922367403968960954374),(1528,11953868506667541897220),(1529,9445881511203122577584),(1530,59380540940356),(1531,1139531116745236676),(1532,55531578957860),(1533,1153060609606779071),(1534,2515249074903823188992562502352900),(1535,1024059),(1536,77380587498732848476881044),(1537,623989487689483388551901184148),(1538,633902075685373372110017118224),(1539,255044061059611545001991192616),(1540,53332622827535),(1541,108312969494662),(1542,4612140933121606918180),(1544,1148544913740849353),(1545,56631627014151),(1546,17249050750),(1549,53332622827593),(1551,9408947493957323702462),(1552,9076798001594171441302),(1554,108306794856456),(1555,38386863166017186210103340),(1557,68725584339012),(1558,8523726942),(1559,454903699236519941),(1560,56631627382820),(1561,9445881510651621875888),(1563,70126220906306276918108296),(1564,8523368657784785150088),(1565,14631444681),(1567,68916741670855888258367620),(1568,8412688192242479177875),(1569,1153060608197230779),(1570,68725986926609),(1571,9076798001593969074199),(1572,1144052852139499615),(1573,1108012515215138985),(1574,138544975421525),(1575,74357129233564152391467154),(1576,9408974512256620175567),(1577,1153061709319676109),(1578,85770296369246),(1579,7859141737249454276765),(1581,385041),(1582,8389001261),(1583,56631627333679),(1585,563005485335814217),(1587,463914747386470468),(1588,32946918275626545650696196),(1589,11215841098488600633360),(1590,56631426162767),(1591,126450615590959),(1592,1765480330611507246),(1593,9408902454662783434928),(1595,8388976657),(1596,6510215247),(1597,130300517253180),(1598,1148538315999994054),(1599,88255311515560969450618884),(1600,454914145603756037),(1601,1076486768202145926),(1602,1153058408234393753),(1605,53332622778385),(1608,1035950524204638342),(1609,1139548160517742812),(1610,1139548160047980764),(1612,1153060609606852828),(1613,9445777926760882086064),(1616,65288783381671362860032133),(1617,1139547609419669688),(1618,905307647540011140),(1619,6510313559),(1620,4990042280206309504225034221305990),(1622,7969822190145161560199),(1624,1044961022799421613),(1627,6510272592),(1629,4685936918815998386249),(1630,1153058410315161784),(1633,9076770979996407218326),(1637,1153058409308528824),(1638,4575283472122610548773),(1639,1842020078028251140),(1640,232759931426677612220204130308),(1641,75264192600710592740270276),(1642,1031445275377049801),(1643,454917444139032612),(1645,8449622216635707965641),(1646,1013430876867567764),(1647,9445872506202488479932),(1648,9445795942809799827632),(1649,68725987041367),(1650,9445746397715736633504),(1651,9445746397715669524640),(1653,9224480049372071608498),(1654,990910679573217413),(1655,4161085457),(1656,7268863942938726662278),(1657,29139004497942),(1658,9187491980684071469264),(1660,8302025742199402438809),(1661,9445746397716005183689),(1662,8117540287063193264261),(1663,9408852909568585629841),(1665,9408884439714182586569),(1667,1153061709118496990),(1668,8389115957),(1669,8302034753247350358097),(1670,9445881514501254799550),(1671,1153061707440578750),(1672,8523368657784919343254),(1673,70126147096801536703266948),(1675,8449581680390569533588),(1676,9335178530960543547549),(1678,9335178527112722751676),(1680,77379554490087314904318097),(1681,9076770979996205965462),(1682,1121518367436087446),(1683,140204444418249),(1684,9335174021313602404500),(1685,972894631594926228),(1686,131398552535110),(1688,140754200355032),(1689,8302007727800557535380),(1690,1148554809748234456),(1691,9076798002144061571207),(1693,1121518367436087431),(1695,9187519006129790722216),(1696,136904768757975),(1697,9076770979996205637767),(1698,71637304344289428509073540),(1701,1139541011276013700),(1702,14314894102872073764880),(1703,1139528917520589001),(1704,9335025395928627650713),(1705,1139528917520195737),(1706,8560262141533687939208),(1708,1153060607593439420),(1709,8597029514596345782420),(1710,1130525566757953671),(1711,77380587633858428141805723),(1712,68010268698602297154412704),(1713,8449581680389965119635),(1715,8449599694788474871961),(1716,77380661308244735987212496),(1717,990910679572709523),(1718,9445804952206936891567),(1719,8302007728900203028615),(1720,1139534415481462938),(1721,9408852908469007302810),(1723,9445872495206566863053),(1724,8781695141207319584934),(1726,9076798003793396162695),(1728,68726725247029),(1729,9187469458837173674137),(1730,454892702778163205),(1734,70126147119328882568274118),(1735,1031442526463713481),(1736,1062977070777794597),(1738,9150634525732254580777),(1739,70126220906302428560302216),(1740,12818817077),(1741,9445881511201579065520),(1742,4990042282019735149658621567631494),(1743,9076798003793396162710),(1745,8560302678878136598664),(1746,4161183773),(1747,1031441426146336915),(1748,68010047175511386971357332),(1749,1139536614907412668),(1750,140204712960220),(1751,1648386740299874343),(1752,1148557009912266936),(1754,1148554810687815864),(1755,22542404427784),(1756,1139534415213011140),(1757,1148557009039925461),(1758,7859141737249454194841),(1759,1144037465621381325),(1762,1139536613296603300),(1767,591805464962424588981524570308),(1768,9408911461862038323398),(1770,1148545463832068262),(1771,9445854497302006997205),(1776,10847149439983603220486),(1778,563003285440069692),(1779,9445872513898734149806),(1780,563017029805056045),(1782,121504558719036),(1783,8523538457),(1784,1548415),(1786,22541666254865),(1787,1153061709319610556),(1788,9335065929424987136153),(1789,136351858229289),(1790,1031442526463664276),(1791,140204712976574),(1795,572025879535558743),(1799,140204444393673),(1804,77380587521264590978752660),(1805,9445746396616225054880),(1807,105181121517887267174752284),(1808,9445746396616023679136),(1809,572010484829134927),(1810,954875284611965093),(1812,9445746397715736240273),(1813,1139534415213011092),(1816,454914145738465353),(1817,463893304023654407),(1818,9408979023553500029150),(1820,1153060607526084765),(1823,995412079304810661),(1827,463918595274121235),(1828,495452590638293065),(1829,1153060607593193645),(1830,1139534415615705294),(1831,139103322218702),(1832,9445746397716005167305),(1834,423386199231766547),(1837,563017029335531597),(1838,15717068780756244143063044),(1841,139652338819167),(1843,13429788187545255379012),(1844,1148557009912447198),(1847,68727664771117),(1848,999917878961578119),(1850,69826371084375),(1852,30830486416546749686530052),(1853,123709689569425),(1854,1022438075987951764),(1855,6510329933),(1856,1153051262548844593),(1857,240187571441019956135555612716),(1858,977398225181523992),(1859,1121515609998917656),(1860,83019436843090),(1861,191870819483724),(1862,307037240588872628475169177628),(1864,463924642588205063),(1865,222853690697250034379311685678),(1867,454896551270432809),(1869,247606143699950350403966746630),(1871,2140029502325107515398),(1873,26575626284),(1880,9445872504003733618864),(1882,454892702778335252),(1886,5838675988),(1887,103915929854108),(1888,8560329705974398263431),(1889,64987179116064012466552977),(1891,1783478785128718412),(1895,990909029500002437),(1896,963883583378350217),(1898,9076870068535266394247),(1900,314474553411819013518439956524),(1901,382835107062530056),(1904,3394583752918373408805),(1906,224854221955118),(1907,31131795439656287464644612),(1908,37782252628212985899728942),(1909,3800484189480675614761),(1910,55528894341140),(1911,68726725238869),(1912,1112492474403037348),(1913,328789163828871193),(1915,8301994210404135673992),(1917,1035941177416278183),(1918,69827377856572),(1919,7859159753297432559769),(1920,31133455732189113677299716),(1921,572010485164728400),(1922,50583374045252),(1923,382843355748802585),(1924,463922444504735795),(1925,454910297112125460),(1926,55617265986633110162939977),(1928,572024229798355023),(1929,3726625148993857298457),(1930,563005484866117705),(1933,454917444138770437),(1936,68010268698602296885641361),(1937,1787976886391980036),(1938,68726725271643),(1939,1153060608667254845),(1940,222109872152620),(1943,67627347927078),(1944,56631426015279),(1945,29319771904421380357455889),(1947,14647097629632178044934),(1955,9408979023552627589310),(1957,123616465476733266517180420),(1960,1139548159779184797),(1962,15052998081041377378381),(1963,10847144905045612494854),(1968,47834460495897),(1969,47831507476487),(1970,14646899455855478063108),(1971,216195324518277137),(1972,1144006670167638041),(1973,454892702174257172),(1975,68727664844845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0659382c10911 0xd2c137827d1809 0x13a41608b370c9e 0x16b436f890b10ce) (w 0x1b4c34a8dad0c4a 0x19544a082f91932 0x250436082f90ac2 0x25c48086251932)) (q (w 0xa0c113409790de 0x158622a8e888507 0x19561b484cd0905 0x3342381c4cd1a2d) (w 0xd22382cab516d6 0x1c140a38333174a 0x2dc473f85871c46 0x123438e8853108e))) (q (q (w 0x388c41441479022 0x2172382c5850b0e 0x147a3a6cb45024a 0x1d8e5fc851f9d16) (w 0x1334242856102b1 0x3a5c5f787d682b3 0x14c5fe4561834a 0x1e3666781350272)) (q (w 0x1ad2422c05b16d5 0x147c2c2484b80b6 0x2176711858690b3 0x39fc1d5cb850755) (w 0x15fc60a809690bf 0x2162474c84310be 0x23a442cc06d0dbe 0x23ac3648c1491d7)))) (q (q (q (w 0x1b2673f857f012e 0x2224406819302b1 0x41c65b84290856 0x1c7442e883f0a7a) (w 0x1b24474857f012e 0x123438e8e6282b3 0x5660ac857f012e 0x399a364c78d07ad)) (q (w 0x333c3cf87dd17e2 0x101421484930932 0x209c28088450d92 0x217c73f85850b0e) (w 0x4e403284328f1b 0x1edc667858914a2 0x1b263bc83d70d92 0x1b7c38e8e630f19))) (q (q (w 0x15fc04b806d091a 0x21643c6c1591086 0x1c7454f88268f6f 0x13940ac857f012e) (w 0x1edc42887b70b0a 0x101446988268f6f 0x1c740ac85871c46 0x39fc3db857f012e)) (q (w 0x4ec5db8bb88f6f 0x1b26364805b0816 0x6740d28bb110cd 0xf9c1f185bc90b3) (w 0x1b2442c87630b12 0x153c2a48827107e 0x1b7c38e87b70aa2 0x15fc04b86af00da))))) (q (q (q (q (w 0x1b263c681591086 0x22d442185510755 0x1b242bf80970e3a 0x1b436f87048757) (w 0x25c38e88b50aa2 0x39fc36483ab0afe 0x25c38e88b50aa2 0x39e21d5c6c90afe)) (q (w 0x4e406980531e96 0x21146678497026a 0x89a24bc3d700a7 0x72c32146c9848a) (w 0x1a0c0f684988e0b 0x16123b1c8c306fe 0x4e23c6c5490a02 0x19442283d7199e))) (q (q (w 0x51c44488270bde 0x153c2a8878d0e3a 0x125c7918ec68f6f 0x1c1224bc8450a9e) (w 0x1cf42eb85db0fce 0x281a247c45f091e 0x176a42cc3790922 0x1f9c42c85d70e0a)) (q (w 0x1624213848f00a6 0x22ec71984970a22 0x67442285a30b52 0x37140a388270b8a) (w 0x1e3438e86250c0e 0x1edc1d4854f0aa2 0x25c47487b706d2 0x14e0ac83ab0afe)))) (q (q (q (w 0x25c408871d1ed1 0x16c7ab41478afe 0x48c667819d17da 0x12641b48dc50d06) (w 0x1da441388890926 0x1f2c42e8429080a 0x1b7c70f851f0f82 0x123e73f858700da)) (q (w 0x161424788511029 0x15fc04b81470e3a 0x51e02981590756 0x3442488c250915) (w 0x22240328a4d0272 0x15fc357848d09be 0xfb2247c551104e 0x34408982f9055e))) (q (q (w 0x6743498e7d1a32 0xda43038dc50b8a 0x189441f853d091e 0x15442d686df0e3a) (w 0x56402981471086 0x14e1d5857f012e 0x1c2a04bc0e90355 0x37fc43941478672)) (q (w 0x25c3a687ae82b3 0xcac6038159116a 0xc1c59c8345049e 0x39fc02981e10f1a) (w 0x387a0d5c5870852 0x1d8c22e876b0f6a 0x2fec0ac43ab9186 0xeac43c81598da2)))))) (q (q (q (q (q (w 0x78403686df0356 0x161427d858700a6 0x1d8c43941ab982a 0xcac3d78dff0eda) (w 0x1b4437d82f9068a 0x20b21f6c1e110f2 0x140443c885512d6 0x10a460a84fb07da)) (q (w 0x6ac65b8ca71cfe 0x3c443d741ab80a6 0x1d8c33f845d0eda 0x2e9417e43ed9186) (w 0x2dc43d58a971396 0x39fc4148e7f10ba 0x6ac42e85870b0a 0x16da0d5c06d0dbe))) (q (q (w 0x49c3418a31178e 0x101424c8493024a 0xcb43ea88711d26 0x39fc2c3806d0dbe) (w 0xd1459c824f0f1a 0x1de2092c1ab060e 0x387c3e085a517da 0x24ac0448b3a824f)) (q (w 0x1174249837910d2 0x14c03686df024e 0x161c2138e7f0b0a 0x21e438e8158824f) (w 0x13ec0d58871024e 0x21a2092c1250b0a 0x1c7432686790c2a 0x43428288790502)))) (q (q (q (w 0x257c2c3842710aa 0x6ac029812503c2 0x25d45d28e92824b 0x39fc5c283351396) (w 0x4940d5885d0b0e 0xabc1278c6a824b 0xc1c59c80e9068a 0x1ebc3c288550e9a)) (q (w 0x10a4218850107ae 0x7842c385851cfe 0x3a60928053068e 0x28a431d8305056d) (w 0x147c27288791cea 0xeac27d88551b5a 0x161473f84270852 0x78403686df0b0e))) (q (q (w 0x14c1a386250c12 0xf42074c0e9024a 0xda426680890c1e 0x3a42c3842710d2) (w 0x31c2074c053024a 0x3924585878704ae 0x1624740834a824b 0x49e57384fb05f2)) (q (w 0xed41d8801506c1 0x5643cc8ec682b3 0x3a62a980e88357 0xade07180d50e79) (w 0x3b1c2c383af0931 0x14045fe43478bde 0x161473f8499080a 0x10bc24d43ab8b0e))))) (q (q (q (q (w 0xd1c03583ab1d8e 0x34c39a87330e86 0xda41e5406b8022 0x3a440a40d38c1e) (w 0x234c1c28e8c868f 0x1b436f82f310a2 0x161c2c28e7f068e 0x1ac22f8b8285e7)) (q (w 0x125424c8011006a 0x1ae0908139026a 0xbcc36f806d03c2 0xfc4439834700a6) (w 0x1aa074c55301d2 0x14c0f080e9053e 0x154c1a386df00da 0x18940938dac80a7))) (q (q (w 0xa04527406b8da2 0x1efc09d40e989d2 0xbce3958578824f 0x21bc395857910a9) (w 0x14c437434780a6 0x193c4908e18870b 0x1cac316810d0876 0x20b418588708757)) (q (w 0x205410d884310e6 0x82429786af0756 0x92c1a383850e56 0xe14297872b09d2) (w 0xe442be430b868e 0x1fac3e784630f2a 0x112c262810d19f2 0xeae395852f1ca2)))) (q (q (q (w 0x373c356847b0d3d 0x338433c86f10c9a 0x269c225872b098a 0x2d9c49d82f90572) (w 0x1cac27483ab05b2 0xd1c1c2852f098a 0x16ac357848d0616 0xbe454b89728573)) (q (w 0xc2e395810d1c32 0x205441680050435 0x92c185884310e2 0x14bc728854709d2) (w 0xae430c83470412 0x161c2872b0d5e 0x2e442a08a2d1029 0x21cc434885506fe))) (q (q (w 0x336c6dd872b1086 0x143128c930d2a 0x294a15cc3850a5e 0x21a440a83ab86fe) (w 0xb041a6884310e6 0x1a5466d82b919f2 0x14bc3958cdf1926 0x160028625070a)) (q (w 0x2a7c2b2867f1185 0xd2c06e8a808573 0x2552160c13b068a 0x2ac21e5c4c50a5e) (w 0x10be395852f05b6 0xf1a218c10b1a25 0x26223dc3d10082 0xc9a04cc72b0136))))))) (q (q (q (q (q (q (w 0xb6a193c72b0136 0x1404c872b0a5e 0x79c1ef42db870a 0xc9c02b84c50796) (w 0xb6c1c2872b0136 0x1746174057800a 0x79e00d83b28137 0x15e16d8def00ad)) (q (w 0x3c0216dc45f1ca9 0x3c82193c37f1c8e 0x7f464a43cb832e 0x8f41ef41fd8a5e) (w 0x14bc497871f04d2 0x8f66dd86330c62 0x141c2872b03f9 0x81c1e8400580ae))) (q (q (w 0x179c02583a080af 0xd0a0fece7d0bca 0x1c0404c42078666 0x14c5df83850262) (w 0x2661a3800507e2 0x2ac2134c3850616 0xe1439586af0436 0xb0409181388437)) (q (w 0x20b45b3806505f2 0x205416c884310d2 0x1cac104821b0d5e 0xe1413480990a5e) (w 0xe1421780988437 0x131416c893a8583 0x2c444cb430b8e56 0xc2c068813b009e)))) (q (q (q (w 0x26400286af0582 0xe1410d84c504d2 0x89611284e88437 0x180c395844b01d1) (w 0x3b4415d821084d3 0x192421d85e91406 0x1bec27480e9052a 0x392c1128a410bfa)) (q (w 0x2452074c72b0a5e 0x3a434586930392 0x392c1128a410bfa 0x14246872b0a5e) (w 0x3a610d8099070a 0x86c074852f04d1 0x2661c280050132 0x2072074c0b30e9d))) (q (q (w 0x8f45cb421b945e 0x264002805307e2 0x189413384f680a7 0x1cac2d48c950be2) (w 0x14bc04c800513b2 0x14bc6d5838500a6 0x1be2002c099070a 0x2d541d24053899e)) (q (w 0x16ec5f3834d0c36 0x22dc0d285a50aa6 0x26f204cc005109e 0x20ec29e810715ca) (w 0x26438e88bf167e 0x22dc43181a506fe 0x22a444288b1109e 0xccc5a04099800a))))) (q (q (q (q (w 0xd1422e834b065e 0x9741ef89450806 0x186c1d2853d0a72 0x2f9c3938793069a) (w 0x21e42d281a50b76 0x2154421886910e2 0x133c029886f10e6 0x1c9c33740538132)) (q (w 0xd2c22e8bb68133 0xf7c11ec9450806 0xe9429e853904ba 0x2f9c1a683510c36) (w 0x69404c887913e2 0x21cc42a884310d2 0x1e4c36f860110de 0x14c30c8727099e))) (q (q (w 0x2a4480879080a7 0x2a600288748133 0xfb204cc86f0132 0x211c4298587085a) (w 0x8f2133c48d109a 0x14e440783df060e 0xd441d2853d0a4e 0x2f9c2dd861b069a)) (q (w 0x207c41385a5034a 0x2a243d7423d8dbe 0x161c39a8429085a 0x154406a80e3039a) (w 0x21c443c8a4d1616 0x233a0e6c23d06fe 0x103c091873b0ede 0x154403280d501c6)))) (q (q (q (w 0x22bc45d8821149a 0x21220e6c267039a 0x2640e6821b8436 0x1c9c43a409980a6) (w 0x21a404c8005039b 0x8f622e84928133 0x14c04c8a111025 0x1cac26c88b080a7)) (q (w 0x99e17980528133 0x21042df8a2f135d 0x14c133886310ae 0x11f440a4053800a) (w 0x214a029c0530152 0x28bc42142678566 0x14e00281cd00a6 0x21a20e6c7010565))) (q (q (w 0xbf41a2405380a6 0x2dc43d58f290a7e 0x9544b48429085a 0x8244218869105a) (w 0x17e43518aaf07e2 0x274a104c72700a6 0x1403682090436 0x14c2fc86a3155e)) (q (w 0x99a104c0a90e4e 0x8240e68453146a 0x1c9c2fc8aaf07e2 0x2a602980a90d46) (w 0x14e05487d100a5 0x213c371809910c5 0x2d244274099800a 0x1402980991046)))))) (q (q (q (q (q (w 0x14e054872b0152 0x2662b784b90949 0x17aa054c1970b39 0x27220e6c3930c06) (w 0x69466b42098bf2 0x99e25d8d348437 0x1baa134cc7d1875 0x39c52642958a16)) (q (w 0x118425884a48567 0xb063238b168577 0x3a179c3351a11 0x1564616409f813e) (w 0xd1e4dd84748617 0x5921a8c727082d 0x8841ec84430cae 0xe963f68a96870b))) (q (q (w 0x1ebc54285070e9d 0x10c424143ed8e6a 0x2a5c545440f8916 0x221a20bc9ad0fda) (w 0x22ac44a88b31566 0x101c3418492885f 0x27f42f2443198da 0x5cc0b144538bce)) (q (w 0x1e4a0b9c0c905da 0xd4c5fa445f8896 0x1246291890e891f 0x58c253800d0745) (w 0x5ce37d82ed02e6 0x21e454b825d10a9 0x367c0648163044a 0x35c40b986ab1a0e)))) (q (q (q (w 0x1b4c1ee859b032a 0x2272064c4910a46 0x325444d8d0717ea 0x228a0b1c6f70c36) (w 0x1bec17c8163152e 0x32443e889b06a6 0x1b429186d3192a 0x18439740c98922)) (q (w 0x206c43e885b02c7 0x357c6b841739002 0xbb629186d30b36 0x255c176806d02e5) (w 0x324248859b0336 0x148c2cb84510da6 0x165c22f886a8193 0xed2064c0c90a46))) (q (q (w 0x1c1a0b9c139188e 0x107433b42ed9e5e 0x12463548e3488bf 0x348224bc41507bd) (w 0x15a4064449b8ada 0x266354809889b3 0x374226fc0090259 0x4d2272c6510732)) (q (w 0x317227bc1390022 0x2e843bb450184ee 0x15bc7a3450597a2 0xc45f445078d52) (w 0x144664081350276 0x14e62ea804b0f8d 0x27d22a0c5fd0dc1 0xf5a2b2c1bf15e2))))) (q (q (q (q (w 0x545ad457989fe 0x4ec23c84750062 0xd42ed457d826a 0x16de60981390066) (w 0x337213ac2751775 0x1b443545bf8226 0x17cc2e445eb90da 0xa3614682a88c33)) (q (w 0x1732316c4bb0781 0xaac0ce86810dba 0x2232318c309055e 0x3c2a319c06d000a) (w 0x27a10dc21b0d06 0x1aac48f84c11a86 0x69454d409f8726 0x19be30889028c9f))) (q (q (w 0x19fe1c487a50eed 0x2662b788df0131 0x1eb2337c7210cdd 0xfa402646ad8c4a) (w 0x12462b78490809b 0x250c36ecc6d18cd 0x1b4438e8ae68dc3 0x1bc629a8d608dc7)) (q (w 0x11d237cc0db1e6d 0x14b456b470588b6 0x1d0e53b84748e5f 0x12ba3a7c0e70435) (w 0x14c42454763825a 0x1db62b78aa28ed3 0x1dbe2b485210b35 0x1de628c8a771589)))) (q (q (q (w 0x16fa0e6c6ab0399 0xcc09b45bf8a62 0x35c072873a8f0b 0x1e5625a84868f1b) (w 0x1e6618980df11cd 0x1e9622e8f250925 0x34da3b4c4c90ed1 0x15a469b47b58ada)) (q (w 0x1efe38f80c88f6f 0x26023e0c10b090d 0x1cca3e5ca6301da 0x3cc4170473381aa) (w 0x3cc462f42e18b4a 0xe3c05347d18b4a 0x170424347eb8bfe 0x268474b45c19a56))) (q (q (w 0x20063e889428fdb 0xc9e02e8055064d 0x1622408c6a31629 0xb02409c42d0a1e) (w 0xda468942c18732 0x181435f48299a2e 0x21162a784989083 0x118401680290f29)) (q (w 0x13bc20d8b368f2b 0x1aac230808b0956 0x179421084a48117 0xdc09c48478d56) (w 0x1940b9484d80aa 0x214e08c8998909f 0x2b2a405c80b1529 0x1d7242bc6ab0732)))))))) (q (q (q (q (q (q (q (w 0x8bc1a5475d8a5a 0xc4c1574859846a 0x1194057485b81be 0x48c028827e815f) (w 0x1dec3b9873b0f02 0x1461a58345049e 0x10ca42ec5311659 0x10ce2c48585080e)) (q (w 0x9a42fc51314d1 0xf8c1b040278482 0x2106396884086c3 0x11dc17c86831195) (w 0x139c78348639e0e 0x367a273cdab05f2 0x10ec67a48678ad2 0x18662d486189197))) (q (q (w 0xb92467c4c3154d 0xdac3e042e58726 0x1f06083883e86d7 0x1da2474c5290909) (w 0x4042424769820e 0x18444df48eb88ca 0x8c54e48fb897e 0x1da46568153090a)) (q (w 0x2fca480c1950a62 0x39bc31049038e4a 0x1ebc78a86c50dce 0x1f64285842d0852) (w 0x1f665cc850b0b12 0x242e28580b50b11 0x243e1ec83dd0a85 0x121248ac60b1b19)))) (q (q (q (w 0x11b427d8513126a 0x249e1b78d329243 0x1aea415c82b11e1 0x107c0464935935a) (w 0x1ae426182d4811b 0x9ac113441f8d6e 0x251639382b49277 0x45a462c4491189)) (q (w 0x10ec5c649558012 0x25a60cb85a092af 0x19ec33c82471275 0x2bb40fa424785d2) (w 0x12fc693493b8d42 0x33e14d80ce92d7 0x31425484f50d3d 0x32c34f40c58182))) (q (q (w 0x121424384f10116 0x16a43558461018a 0x32e35582c08117 0xe8a160c627062d) (w 0x1cd2278cc7d1afa 0x129227ac05d00aa 0xe824b9c461096e 0x160a1d0c5d50a72)) (q (w 0x237c46b45838ab2 0x106620c84150bab 0x36fa03fc07f1949 0x1aa45e548d787b2) (w 0x32a4d3c64b0aea 0x91404a40cb8be2 0x9161cf8d10812b 0x34e03c839101a5))))) (q (q (q (q (w 0x3a46bc8d706e9 0x26ee69d8d250182 0x2552118c2310b79 0x30c27c45bd801a) (w 0x277c25340c38906 0x3ba24aac1350232 0x2ffc1a4834b0662 0x274e38e8c52937b)) (q (w 0x1c4c6f3826b13a1 0x26ec4c5426b8da2 0x274623084b519da 0x9aa4eec42918f1) (w 0x16dc4eb49df8e3a 0x6224ebc5a517c6 0x1cca0c4c5a90bee 0x1014218473381c6))) (q (q (w 0xba411d8ad88863 0x206c06f88328477 0xf6420a89a285d3 0x315c1408c4b1406) (w 0x184c55d81f50d36 0x204635182cf1022 0x1264249868303d9 0x46c08f875683db)) (q (w 0xd2c09c82770eaf 0x47c39a49a3868a 0xcb439c49fd8236 0x11ac4ce4a038662) (w 0x11ae23589b4933b 0xb224dac4671401 0x172a190c1bd0642 0x1b440d45cb837a)))) (q (q (q (w 0x2cdc2e24a019032 0x120c29485bc940f 0x1862508c463090e 0x16a459b8a071a8a) (w 0x138c4e246198be6 0x1c2438382510826 0x1b0c2f083ef0686 0xf7a4e2c30911e2)) (q (w 0x250a514c5210a5a 0xd14377824f07ce 0xf9e5e88ba10696 0x28b61ec83db0aed) (w 0x189418b8e3f0d59 0x2841f7890c9467 0x138c36188f10dd2 0x232420986c30dd6))) (q (q (w 0x36bc47e40a19632 0x114405448fd9612 0x24360cb8cfe8153 0x3a0a3b6c6a90ed9) (w 0x39fc2c2858709fe 0x1e3422d8f0a946b 0x1743af87650c6e 0x1c7c135405580aa)) (q (w 0x34b438c4a398a6e 0x1ba238cc6c10cfa 0xd0e1868343045e 0x233a132c26503b5) (w 0x15ac3df48cf8d4a 0x7c629b81f08f7f 0x15921cec7290739 0x131431a4565822a)))))) (q (q (q (q (q (w 0x1ede23387b68c6b 0xb9248ac4cb1229 0x15d420c42e58972 0x150634585408833) (w 0x91a423c399108d 0x15d42ea42478476 0x21630380848bab 0x21123f5c3d90fd5)) (q (w 0x354491437b86f6 0xc9e0328326908b 0x268a13ac2751d25 0x39c431492380ca) (w 0x268e225890290c7 0x219641280e710c9 0x36042d7861b1b21 0x2906184834d08e2))) (q (q (w 0x114a160c3650581 0x114e33a85e704b6 0x1f4e39286d70fa5 0x179a4c4c98905e9) (w 0x1a9c3498a0f04b6 0x293e21d842484b7 0x32c1fe836507bd 0x88457f42e585ca)) (q (w 0x1b1427186ea87fb 0x2946036888e89c7 0x1722531c22b0b71 0x2472540c5f506da) (w 0x17d635585a90bea 0x24762b7871f0b35 0x2a16354856f1a6d 0x35aa544c72b19bd)))) (q (q (q (w 0xee42294a8b81fe 0x1aac2f281bf0372 0x17c418b87ad0b52 0xee63028d40837f) (w 0x114e03680051121 0x14dc2d08ae11cf5 0x2da409d45e5832e 0x39ec04789cb04de)) (q (w 0x65c48e88bb07be 0x14dc230848501a2 0x22744488d531042 0x2554441408f88a6) (w 0x15a42cc8427089a 0xd340688821011e 0x11846dc84851aa6 0x65c229889d1122))) (q (q (w 0x2a5c45d408f8a6e 0x25942b7891d85f2 0x227439581f112ab 0x15b40f84a9180da) (w 0x1b444e8a9107be 0x2a442b481f09523 0x1662548c06d113a 0x22dc047843d0ada)) (q (w 0x14dc25885e50e52 0x23e5488891032e 0x1445b84c70419 0x2a44448808f113a) (w 0x1bea047c537032e 0xf7c36987bf123a 0x1ca426385371c36 0x1b44488453116e))))) (q (q (q (q (w 0x10ec1ef443d913a 0x35dc21e858d0192 0x114c45b84c70e52 0x32644e806d1122) (w 0x24bc3608a9f1175 0x3242d081750292 0x22dc26385370e52 0x2274036889108a6)) (q (w 0x14c3098dd68193 0x12141ce868f128a 0x22dc39484c70192 0x227403684531122) (w 0x15b446540c98a6e 0x22ec6f889648293 0x2e744aa80c8873b 0x15b45a7443d8a6e))) (q (q (w 0x10f43dfc3df0b1b 0x1cac064853709b2 0x111405583de887b 0x58c43040ab8a6e) (w 0x167444180ab1c72 0x224425e88210e56 0x10f406484b90962 0x2ae29b808f100e)) (q (w 0x2e4c43080e709cd 0x208425888910a6e 0x139e064843d097a 0xf7c1408d5b11f1) (w 0x259434b80250386 0x38e41128e4b1802 0x21842748323130a 0x139c4ea80d101ce)))) (q (q (q (w 0x208439585930a6e 0x201c2588891097a 0x10f425c8883011e 0xe741ef40258192) (w 0x2ac2b685690ade 0x96064872b004a 0x23e12982590bb9 0x2ae1da83610765)) (q (w 0x195a064c2d10d75 0xa8421086390442 0x3bdc48a820b05ea 0x18d422584c71a62) (w 0x8963098dd70d1e 0x94e2cd83f50b3d 0x2f0212cc53119f9 0x148466d42d18de2))) (q (q (w 0x8b41a2436188c6 0xe0417a439d8692 0x1c84322893a8703 0x10f6037800e8843) (w 0x139e231852119f1 0x2c0a2c9c5570f55 0x11a625e812908d2 0x8322cecc490b09)) (q (w 0x41c0a9420d832e 0x13d45b283b48de3 0x190c3ef87e10f0e 0x1f7e3928e508f0f) (w 0x12622ffc5ff19a5 0x82c15044998242 0xa0e14382828543 0x368a143c41d05e9))))))) (q (q (q (q (q (q (w 0xa861fc83ff0542 0x250a3a4c7490dcd 0x844d948618aae 0x272245bc6991a26) (w 0x144c2c448f98c0a 0x24762858f04922b 0x24be347892114ad 0x2ae249dcc1b184d)) (q (w 0x8f24aac32b14be 0x1884777423d8a92 0x31fa2a4c7dd07ae 0x3c2c02e80550d06) (w 0x218450a40558276 0x1a0e5bc8bff1216 0x2e6c2ab8c5b1775 0x242c5bc8a150d06))) (q (q (w 0x362341c50b17a2 0x13d409d8139023e 0x3665be83d70f5e 0x9341288f2f0dcd) (w 0xcc43e883490c42 0x1f6c5ff8bd11286 0x277406c46218f56 0x1a2206ccb7911ba)) (q (w 0x40c0c140b7816e 0x1a2621883d68307 0xc3c1f3c3e70b11 0x9442ee47db8a26) (w 0x23e0478349049a 0xe1a2eec32b0e31 0x234c09082db09ee 0x740f943878aa6)))) (q (q (q (w 0xfc0ef401d802a 0x1b6c0ab86ca83bf 0x12e416841578b52 0xb46395897683e7) (w 0x39fc2c3822d0811 0xc2c5d28975170a 0x8b619a8349152e 0x19da185c57115bd)) (q (w 0x192c21d87150476 0x148c29983df0ae2 0x1b4464a862515ce 0x148e1f48a5c8813) (w 0x1b2e3db87b507bd 0x1b6e2d485f11961 0xb2a3b7c4b10edd 0x25ea23fcaef08fe))) (q (q (w 0x1452847b58e56 0x122426583748fbb 0x299442a4375890a 0x218609582448913) (w 0x23ca4bbcb3510a9 0xd344f841118222 0x7ae15381ea92f7 0x263c64880411b45)) (q (w 0x57c4a649858896 0x31a20afc6d70ae6 0x14b449c498f87d6 0x134e269810d1273) (w 0x28324d9c391078d 0x144c4d04a5199e2 0x39e24c6c98d0626 0x39fc2028035070e))))) (q (q (q (q (w 0x154c67188d30b0e 0x18e2202c4f70272 0xc4c77e43ff87fe 0x297611086389343) (w 0x24e252fc56919f5 0x7c0074939898a 0x147e73f851e9523 0x2262229c4531139)) (q (w 0x1f7444d46338c66 0x118c146869e8fbb 0x171c503819d02ae 0x299432d864710d6) (w 0x21dc437830903ea 0x25f442a87270e5a 0x17cc2d486a3059e 0x21e20abcae30bc6))) (q (q (w 0x178c390828d85e6 0x281a54ac87710aa 0x21ac15f848508c6 0x161450a85c709f6) (w 0x15440fa865b0c8e 0x1c84396887910de 0x17cc2d4886d152a 0x281e43b85e315c6)) (q (w 0x9161cf880b0489 0xf7c59b80af0c31 0x914423800f0116 0x16a42f9815708c2) (w 0x1e544fa408b8d46 0x22e2f985a90116 0x26ba122c7d91085 0x21e4437824505e6)))) (q (q (q (w 0x22c43587210e5a 0x21dc5038d3f10d2 0x22e0ab8ae30bc6 0x22e04587270bc5) (w 0x6242a08a331931 0x17ac2f986a3083e 0xd5a0abc72706a2 0x55c393896f1466)) (q (w 0x55e2f986a306a2 0x62626584bf0bd5 0x21bc26384bb0bd5 0x55e045818902ae) (w 0x16a42ef8b0f10f1 0x12ec436815710ee 0x25f2122c08b10de 0x1a8c665896f0912))) (q (q (w 0x9140ab88770be6 0x21541848de486a3 0x17142e3834d0372 0x7d40ab88770cb6) (w 0xd442f985a9048a 0x381c359435190d6 0xd441abc4b510da 0x18ec0ab88770116)) (q (w 0x17cc2d4824503ea 0x21a43ec886a86a3 0x130c25f84b5102a 0x9140ab88770116) (w 0x21e21a8c3511086 0x9142ef841f9382 0xd461a8886d0b52 0xd44285835710d5)))))) (q (q (q (q (q (w 0x18ec0ab88770116 0x17cc2d4824503ea 0x55e17d88d48117 0x1cec29f840d16e5) (w 0xd4623583de848b 0xd5e39484bb09b1 0x286a235c6810bc1 0x124436448984de)) (q (w 0x150655084c310d6 0x27dc0d88a5b08ed 0x17522efc87114b6 0x16822eac6510732) (w 0xa7c16a4447888e 0x17ce186877c8bc7 0x1fb2235c46b0555 0x24ea30cca2509f6))) (q (q (w 0x270429f88db09fe 0x9c451a465b8aa2 0x154c5ff834b04ee 0x1e5618486188d67) (w 0x4cc27a837b0f5d 0x1d3c41b437b81aa 0x1c42a4847905e 0xb5249dc74f11ab)) (q (w 0x1cb411f40498092 0x124436423f90de 0x375c0988d4110d6 0x1a8c43785f90e5a) (w 0x18b421a886c8093 0x6c43a788430092 0x4c4045887110aa 0x375c435823f10d2)))) (q (q (q (w 0x1a8c43785f90e5a 0x61e53881868093 0x210c21aca2f10d9 0x21a4024896f1a82) (w 0x21bc2fc872d047e 0x252c43440498d46 0x215443b8309047e 0x135451188430d62)) (q (w 0x21ac02488150822 0x21bc3968dd710e2 0x1262fc808b0d46 0x21b4261893b1029) (w 0x1c40a423f90e2 0x2152003c86d119e 0x1a1c22b80070c9e 0x142c2fc847310e2))) (q (q (w 0x21c443583530092 0x133c16a462d8116 0x173c43c87890412 0x196a327c29f03c2) (w 0x18b432780490a02 0x196e26787948c9f 0x21b425a82090519 0x193e316864f1277)) (q (w 0x309a4fbc00710a9 0x3dbc46d84ff043e 0x1b0c2a889c10a7e 0x11f45178814843f) (w 0x22c31689f703c2 0x1242fc864f10aa 0x1c8410f887888fb 0x17e432789f708fa))))) (q (q (q (q (w 0x87e04588710092 0xbcc42a8541154d 0x173c40a897d0f12 0x87c42185f90d46) (w 0xd141998a3088fb 0x3422316c3090a83 0x38c06a873b1e52 0x18b67b78b6f0c5a)) (q (w 0x29944358abb10da 0x27cc162464f8d86 0x251c0078ec10d36 0x1bac17c8b1f118e) (w 0x2aec435850b06a6 0x193c42a86c30dbe 0x87c421847d0f12 0x17e4024808b10e2))) (q (q (w 0x192440848c78b9e 0x20b408985950442 0x21b426d85511656 0x193c42a80cd118e) (w 0x15fc2fc85cf0f12 0xea404588710dbe 0x11f4098821f1086 0x366421040cd8092)) (q (w 0x17e431684db90f2 0x12423e808b10e2 0x210c06682cf10aa 0x1b0c26d4595843e) (w 0x215402485f90b2a 0x87c42180cd059e 0x165607f8c5489b7 0x299443584db1275)))) (q (q (q (w 0x11f406682cf10aa 0x336024821f1086 0x7fc421800705a9 0xd8c09f83df0dfa) (w 0x22c61d85ff1872 0x17e454c84bf0092 0x21b4434878b0d46 0xcf40c78854800f)) (q (w 0x2ef400384ef05e6 0x21e4361804908da 0x21a443684bf0412 0x109c2c14007819a) (w 0x142c1c983db014e 0x1fac2bd413f90d6 0x17e4045813f1876 0x82443c80490afe))) (q (q (w 0x334434886d097e 0x7fc61c4007800e 0x119c40581cd1876 0x129c25286bd0d32) (w 0x21b425f8393000e 0x33443485f90d46 0xf7c1b1886a800f 0xf3c1bc838f13d6)) (q (w 0xfc132413f87a2 0x191c37e842503fe 0x21ac54c836307be 0x1a8c1e3834d123a) (w 0xac443c8c3b027e 0x1240668869000e 0x1154249418f8bf2 0x3a0e6c551090e))))))))) (q (q (q (q (q (q (q (q (w 0x21ac0e6801f0b2a 0xde402083bf13d6 0x15442fc813f031e 0x12400382b110f2) (w 0x63e06688691876 0x21a42658a1510d5 0x109c78141cd8aa2 0x142c4f58379014e)) (q (w 0x17a210fc86910d6 0x1e40eb83cf0cc2 0x44c083839705aa 0x4445458375001e) (w 0x2a641ed808b0a52 0x21a435182b50bf2 0x87c088cc5508c6 0x15440e6818f07b6))) (q (q (w 0x22c2fc82b110f2 0x63e0038049019a 0x63c2a381110091 0x44606688690996) (w 0x13cc0ed8a5d0ce9 0x1bf409f803f03fe 0x4442bb8c3b0c8e 0x132c3908879145a)) (q (w 0x22c3518a99056a 0x1b7c024857f0bf2 0x1c24680cd10d2 0x1fac2bb4111831e) (w 0x1242bf808b0412 0x1c843228380827f 0x30ec09f81cd10f2 0x1b7c045857f0bf2)))) (q (q (q (w 0x123402480cd10d2 0x4fe088818f000e 0x113c0c7ccef0ff5 0x25bc17a832b1086) (w 0x1c84322842110aa 0x73440a887914ca 0x22c2fc86a309ae 0x12406688690dbe)) (q (w 0xf6c088886b000e 0x87c43c41cd827e 0x4fc1ed81cd0412 0x22c06680070222) (w 0xfc2003c0490bf2 0x17ac02984cf059e 0x17e4541808b091a 0x21dc35881890d46))) (q (q (w 0x25442c24053800e 0x21e4066c559152e 0x15cc15841118da6 0x21b402487270222) (w 0x446003887700a6 0x17a41ef81fb1571 0xac43228575093a 0x21ac11f88431506)) (q (w 0x14c393886d096a 0x21dc358818910d2 0x22c2fc8049000e 0x1fea09fc1110d46) (w 0x7fe14481cd93aa 0x7360ff88c50399 0xf7c32382010199 0x33643c849d039a))))) (q (q (q (q (w 0x7d434c8a59095d 0x4fc06686470732 0x210c16781b10222 0x130c40a808b047e) (w 0x14c43684b510d6 0x2a0c358818910d2 0x1c43b87270d46 0x2ca2066c5f90092)) (q (w 0x2ae41fa8649150e 0xf7c31581ff0cf6 0xb3c0d88111019a 0x20541a9823f1086) (w 0x21b425a84c310d6 0x1ac40c4886900a6 0x1c43b87271506 0x17e404586a310e2))) (q (q (w 0x21343f240078092 0x33b2024c065146e 0x299446a405392ba 0x35407180488117) (w 0x12603281a50276 0x25a2066c2f31049 0x40416441118a6e 0x60c21e413f8532)) (q (w 0x12d424141838296 0x14c61f41b188c2 0x2e00584de839b 0x21520fac6511a19) (w 0x118c47441ff94a2 0x8264f385e08403 0x280210fc71b04d5 0x111a11fc4d7097e)))) (q (q (q (w 0x17435a4265832e 0xb562b98b868563 0x1ba214dc29b06a1 0x88c1ff433d8626) (w 0x15fc3fb89c886a3 0x24dc77b43758c26 0x38840ba85bd1922 0xe0629784850df6)) (q (w 0x32646d1862b06ed 0x162c00480791926 0xb9c20d8985074e 0x1a2c346868f0702) (w 0x104400389bf0d6e 0x13444968b1b0c26 0x122410842e78e5a 0x215417388770b86))) (q (q (w 0x12c3098da3125a 0x13443968079167a 0x19ec10185c68703 0x112c58d83770702) (w 0x2439686b70d1a 0x184c26880791b46 0x19ec130898686ef 0xddc1b283fb1312)) (q (w 0x1c03c8da3167a 0x112c268872d0c26 0x21e21bbc37505ce 0x151c0ee838186ea) (w 0x13ac31d82e710ee 0xddc6488b3d0416 0x1cb46a08b1b000e 0x33820eec4d10c26)))))) (q (q (q (q (q (w 0xdde13082210c72 0x112c05382f5130e 0x26241058da2814f 0x195a105c44b0cf2) (w 0x1e4559820b06ee 0x1a3c648841b0c6a 0x7745048a21044a 0x1c2688b1b05ce)) (q (w 0x21a4396861306ea 0x82e587887683bb 0x1512112cb0f1111 0xf642cb859f032a) (w 0x25f41e042e787ba 0x2a2a17ac86909a2 0xa842cb43778a62 0x1cb41e0844b014e))) (q (q (w 0xa862688617000e 0x1a3427d819d1485 0xa843d98597055e 0x1b0c184872d0896) (w 0x185c0ee837510ee 0x39c1c0886909a2 0x1a942f542a185ea 0x185c15087290d6e)) (q (w 0xf02150c86909a2 0x13441508855059e 0xf42150c86b10d2 0xb3e1b483610882) (w 0x24b427d85311055 0x13441c0872d1ca2 0xbd60ee88690542 0x21dc394852f1ca1)))) (q (q (q (w 0x21a40ee82a105ea 0xd9402b84dc83bb 0x1a9456640578886 0x99629a82648543) (w 0x120a17ac53d19f9 0x1b044fd4375966e 0x267a1c0c70f0cee 0x484202438f820e)) (q (w 0x5f442a42db85b6 0x16842b88a2882fb 0x3743bd43998b3e 0xf062fd8d7881bb) (w 0x2dfa116c5590459 0x1aa44d389df13a6 0xb6e2a982da87ff 0x10162668369081d))) (q (q (w 0xe22207c5fb1345 0x16fc42a44118806 0x108608988548837 0x1ed2064c7230191) (w 0x11061ef843d888a 0x111e3268d6d0e21 0x239a23ec2291641 0x2152244c3090a26)) (q (w 0xc244734105820a 0xf742b984f08927 0xa6614c8854893b 0xdee09a837b0271) (w 0x61a26dc4ff0b09 0x37c18141138226 0x17841158292830f 0x8ae18288590696))))) (q (q (q (q (w 0xa4e10882bf0429 0x215215fc31f10a9 0xb0c42a41b38366 0xb1e16388548587) (w 0x2152162c2c510a9 0xb2442a410d821a 0xb2e16588548593 0x215208bc29f022d)) (q (w 0x3e442a410f821e 0x406080885481f3 0x2152084c10910a9 0x45442a42bd857a) (w 0x6de0db8854822b 0x215214bc29710a9 0xc6c42a43198632 0x6e60dc88548637))) (q (q (w 0xb5a0dec1bd10a9 0xa7c0e042d7853e 0x71614f81c48383 0x215218fc32310a9) (w 0x29c442a4323920a 0x13ae575885489bf 0x2152278caf310a9 0x29f442a44f39586)) (q (w 0x160e4ec88548aef 0x21522c5caef10a9 0x2d4c42a459595e2 0x170e5d988548b7f) (w 0x21522fccc4110a9 0x265c42a45fb91ea 0x18b662b88548bff 0x2152323cd6710a9)))) (q (q (q (w 0x33e442a464f99e2 0x198664288548ca3 0x2152351cdf910a9 0xa7c68946b19b7a) (w 0x5fe0bf88548d6b 0x215235bc95310a9 0x2e4c42a43bb8776 0x1e265af88548da7)) (q (w 0x3afa3d9cef110a9 0x3c3442a47b5853e 0x1fae7a888548fcb 0x215228ec29f0a39) (w 0xa7c2c7418d831a 0x174e2e988548b1f 0x2152211c42310a9 0x242442a40fd81fa))) (q (q (w 0x1fe63fc88549017 0xdca042c08510a9 0x13a442a4373853e 0x15962b2885489d3) (w 0xb321f8c29f07e1 0x233c42a42cd853e 0x20ae77f88549023 0x2152426c8eb10a9)) (q (w 0xa7c43240af815e 0x172e2e5885490cb 0x2152462ccb110a9 0xa7c50843218642) (w 0x16f614f85bc918f 0x2152273c4e710a9 0xa7c45b41bf837e 0x11fe23f8854916f))))))) (q (q (q (q (q (q (w 0x20a209fc13f10a9 0x134c42a4829853e 0x1b6e36d885489a7 0x21522efc29f0bbd) (w 0xa7c20248cf9716 0x3260648854853f 0x2152089c11310a9 0x26046c242938526)) (q (w 0x1a1c53f435b86b6 0x4e00a801308ee 0x5644980071121 0x2a02202c4bd0939) (w 0x1c5c15748558b52 0xfcc2e6471781de 0x22721f9c6270cf6 0x30da33dc01500da))) (q (q (w 0xc6416448918972 0x11841ba48db852e 0x132448043758962 0x23ae3548c2091d3) (w 0x24322f9c2ff0be5 0x2e3a47ac56b0a4a 0x3ca2480c4610966 0x9563d5834504aa)) (q (w 0x330a31ac4610c69 0x30c1ef490596b2 0x1a2c67682cd095a 0x30e31a84610972) (w 0x2b404a80270585 0x1cc02182d90cda 0x39c434884a7167a 0x112c25c86cb072a)))) (q (q (q (w 0x219c5e084aa804f 0x25625c86cb025a 0x12e42568af707bd 0x9c0cd42c3872a) (w 0x18d42258e510b32 0x12e4230848319da 0x45c00782c30946 0x12e404a86a519da)) (q (w 0x367a013c63508c2 0x12b41ef85690186 0x12e4006884d0182 0xb0a006c0270c6a) (w 0x3b3c07d800f0256 0x293c1ef40278c6a 0xf3c0b8865f09f2 0x10c2258e510b32))) (q (q (w 0xe5416184a3007a 0x3431a84610972 0x33f4007868b004e 0x9c00680ff0972) (w 0x9c00680ff012a 0x12e4242863508c2 0xc4c473400d88c2 0x20543cc8876804f)) (q (w 0x1b0c76c4095905a 0xd340a2813e8187 0x21c443b86c30e6e 0x14bc27d809510f2) (w 0x37f409489010a62 0x12b406084b9090e 0x34296852107be 0x2c8c478409588c2))))) (q (q (q (q (w 0x13ec04a88bb1172 0x215c48085310a5e 0x14b429083df0972 0x2a4204ac461001a) (w 0x3ee24083c91ce2 0x118425c885710e5 0xce433f85d681ff 0x1b0c58c8315066e)) (q (w 0x21c441688770b4a 0x4b401783a910f2 0x14c429784fb091a 0x24042018095001a) (w 0x3fe07f84ad1b1e 0x118407d88f3001d 0x10c09640fb871a 0x25407f863b149e))) (q (q (w 0x10e1c6856d095a 0x15b4021839b01f5 0x112c04a800d0972 0x34290852d07be) (w 0x10e1178a62801b 0x1aa436b85730e1d 0x198c6a58db8812b 0x21da07dc00d1512)) (q (w 0x1a4416340ff80da 0x2b6c72785a0825b 0xd4c6068916827f 0x189c30385c4828b) (w 0x90c0e0417186ca 0x1cfc2e284870052 0x1732121c68d0d1e 0xf42161c60f0372)))) (q (q (q (w 0x24d216cc6071876 0x210218ac9ad025a 0x1a3c2e0433789aa 0x119461f4339862a) (w 0x2a4c11d8672871b 0xc245208de48477 0x24d21cdc50b0926 0xa6416244818e42)) (q (w 0x128e0838702890f 0x369c03f84cd11c1 0x12b61fa8542894f 0xf7a14fc607053d) (w 0x129c27cc3f50872 0x125a14fc29f08c6 0x183c48d83cd07ee 0x118c34c84cd06d2))) (q (q (w 0xa7c2538da700fe 0x1fc27c864680ff 0xf4203fc463094e 0x9c41a429f994a) (w 0xf7c2938589085e 0x11b41d485ad00ee 0x13ec68b80d10946 0x112c32a83f5084e)) (q (w 0xdac303829f0872 0x133403f84eb1b4e 0x1fc1b5800f06d2 0x2072013cda7099a) (w 0x9c03bc5890276 0x3442258427009e 0x10e41ef84631a2e 0xda41e683c707ea)))))) (q (q (q (q (q (w 0x20b203fc4fb0c0e 0x345c06888770912 0xe9c160854308c6 0x1fc2468005121e) (w 0x18c441e429f8afe 0x363c3038369147e 0x12221b5cdfd01a2 0x2fdc1ef43f781a2)) (q (w 0x10be6c783691a9e 0xfdc21789a91049 0xda46fe80d106d6 0xdae27d8607004e) (w 0xdac17489a91035 0x181c0138369053e 0x14bc319429f89f6 0xdae0ce885a85d3))) (q (q (w 0x207448783a7159e 0x1fc01388ab106a 0x29ba1fbc29f05d2 0x2acc0078d6301a2) (w 0x22dc68b448987ee 0x125e1b48081003e 0x358c41280d10c61 0x2acc24b800f0912)) (q (w 0x9c1b482e907ee 0xcf21fbc29f0c0e 0x22b42e286c30c36 0xda45e488ef0d1a) (w 0x70219ec00d08c2 0xdac26e4205840a 0xcf41b5c4ef0a86 0x37f43038497059a)))) (q (q (q (w 0x207441a842f1156 0xa7c1fb800d004e 0x37f4060833c8913 0x2544d088ac867b) (w 0x173430d865d0cce 0x13bc19e800f0052 0x20d424483d1095a 0x37f4006842f1156)) (q (w 0x181c1b4829f07ee 0x20ec4c988be853f 0x25419ec8bd1152 0x173432e86671442) (w 0x7c01482d907a2 0x346fe860706d2 0x26ec477833c87ef 0x37f401383f7059a))) (q (q (w 0xdaa19ec461001a 0x7021b5c00d085e 0x349c35e838500ae 0x20ea02bc4dd0c0e) (w 0x15c41188bd06d6 0x12b426e83d10042 0xcf427784a10a86 0xda40068393085e)) (q (w 0xa7c03f8607004e 0x9c42d88228043 0xa7c45e819d1076 0xcf63538cea80af) (w 0x1bb40b282050ce9 0x2fc61d8029083a 0x2fdc5eb8625147e 0x1fc303836900ae))))) (q (q (q (q (w 0xa7c44f80271046 0x13ec47340298042 0x371445e831301be 0xda4411883b0052) (w 0xad2014c29f004e 0xea40ee872d0486 0x19c202bc60706d2 0x15c48786250e4e)) (q (w 0x1bb41d383c3083a 0x1fc0108029000e 0x150a010c60706d2 0x1a6403c81711566) (w 0x231c68b8bd71052 0xda401080090b7a 0x45a010c607004e 0x122c34c846514da))) (q (q (w 0x9c1b480210906 0x35541ef40218c0e 0x1ad4007817100f2 0x266c545869908c6) (w 0x8430383690906 0x3c21c80d28053 0xda423283df0d6a 0x10e44d940578c0e)) (q (w 0x239468b407f87be 0x14ec294807f00ae 0xda430380210052 0x15c24b82d880af) (w 0xda401080290a52 0x2bc00740218c0e 0x15e1b480210053 0x1fe03f844308f5)))) (q (q (q (w 0x2fe3fc86990bf5 0x2fc1b4807f00ad 0x207202bc6070042 0x37d4424407f8b12) (w 0x109c03f85891006 0x345c0688361004e 0x3c23d844f09f6 0x120c0578607017e)) (q (w 0x15c23183690042 0x34e090886c80ff 0x1fc161866b0525 0x3c23d80410096) (w 0x118c68b80af017e 0xda4303802100ae 0x13c21380768083 0xd840138041079a))) (q (q (w 0x120c27d8d1701a2 0x15c007847b08c6 0x181c01080af017e 0x118c1ef402186d2) (w 0x84262886e8083 0x1de3468c1e80af 0xb6a03fcc7b0b99 0x21dc01388150752)) (q (w 0x84259886d000a 0x84265887500ae 0x1bcc48c85828043 0x2fe184846a80af) (w 0xab20b2c851070d 0x343a0b8c1e51dce 0x6f416441dd8e4a 0x250c215827e837b)))))))) (q (q (q (q (q (q (q (w 0x2ffc501824f0efe 0x286c1a28e7f09b6 0x2caa0f2ccb70456 0x1b142c487db080e) (w 0x28fa102c5130dd6 0x87a121c3ff134e 0xec74f421f8d42 0xa4e17d8b068077)) (q (w 0xf7a14fcdf11b55 0x2ccc1ef42ad96a2 0x17c432287d30e4a 0xa843db83a28587) (w 0x2f6a150c6a50976 0xb663dd87550826 0x9365d1824d1e5d 0xa821b0cab701fd))) (q (q (w 0xd1a150c00707ba 0x18fc58c4369860e 0xc46340831086d7 0xe162a685570c41) (w 0xe1e23c83e30af9 0x37921e1c9f30591 0x142c1848d810b62 0x259422389ee87c7)) (q (w 0xfde1ef84430c56 0x1aa44d3871d0da2 0x193410e82268857 0x15cc04a897902c2) (w 0x10ac0b0c52b08ce 0x3bc1ad421d8e3a 0x8c611a823086b7 0x1bfa11acee1122d)))) (q (q (q (w 0x11e2215c72b063e 0x2864726442f8dca 0x19145a1826b0b56 0x1aa43b88491031a) (w 0x38402a44638ade 0x386299896280ab 0xd12235c56907bd 0x212c1224489881a)) (q (w 0x7e00f8a0c848b 0x2c1a24bc5b30e91 0x128617f8ba108e2 0x128e51a89dd17c1) (w 0xec400880351cb9 0x31344354011876e 0x129e398886a876f 0x1b644b806d1145))) (q (q (w 0x13764608a65112d 0x21ac27cc01710d9 0x126e25e849a8a4f 0x228a295ce330489) (w 0x153639584091be2 0x10ec19a89cd17a9 0x36ac5738e4f0d82 0x102431288a30a9a)) (q (w 0x85c42144098e56 0x6e60dc8842842f 0x153607c8299058d 0x210a243c0f9090d) (w 0x1d4421457d8ea6 0x21c4013886880eb 0x170608388e88b63 0x3a109c2131085))))) (q (q (q (q (w 0x25543884635923e 0x8260d282088c8f 0x86c23782350fad 0x233211ac97106a6) (w 0x93c3f7446f8826 0xd2c0188345030e 0x37c183813b026a 0x6600c80e8830f)) (q (w 0x2fd2074c4c504b1 0xb4212cc61d0a46 0x382168c44b0c0e 0x142f540e18e56) (w 0x31dc061461d90da 0x19563928d688187 0x218a30ac6151085 0x132c11f465d86a6))) (q (q (w 0x197e229867a847f 0x1272331c4c50e5d 0x1354064449d8d52 0x10ae29b842a8193) (w 0x212333ca1501fd 0x50407f40858042 0x101635484048283 0x312335c00d129d)) (q (w 0x94412640c5818e 0x74636181d0818f 0x8ea0c1c1930305 0x1bd402b423b8e3a) (w 0x93638f846280af 0x4a117c22f0f75 0x16942db401381ca 0xb4e169884284a3)))) (q (q (q (w 0x184c42144638d7e 0xa1614288428b6f 0x210a0d9c1b31085 0x185c421460d8c1a) (w 0x182630488428c27 0x210a2fbc5f71085 0x17f4421460f8c1e 0x180e30188428bfb)) (q (w 0x210a144c2891085 0x7ec42142818502 0x20e041884283f7 0x210a043c0871085) (w 0x1f442140898112 0x1c6038884280fb 0x210a03cc0791085 0x74c42141b7836e))) (q (q (w 0x7560ea884283a7 0x210a0ebc1d71085 0x6ec42141b5836a 0x20604088428377) (w 0x210a101c2031085 0x7e442141f783ee 0x185e525884283f3 0x210a107c20f1085)) (q (w 0x8444214215842a 0x76e0f081da8423 0x7020e1c1e10385 0x78414541c183c2) (w 0x178e0f085e28517 0x2db20f0c1e105ad 0x6e42e442d789fe 0x19b616986bc8b93)))))) (q (q (q (q (q (w 0xf32338c6a50986 0x6b2339c4c10112 0x291c3b380e711aa 0xf5c0a282311902) (w 0x30ac5ee8de50a16 0x98c0ed41458b5a 0x8c630485c8835b 0xc3c07887970021)) (q (w 0x28f46f281a70172 0xd4c48b8f15148e 0xeb205ccbdd0a16 0x3c616985b709aa) (w 0x12020d3c6a11b69 0x10bc78942638d42 0xeb60738353091e 0x1d2a0c5cc770315))) (q (q (w 0x10be15485610d0e 0xf9a240c72d158d 0xf9e2c4840709c6 0x9443e887350a09) (w 0xf9e1f3858489c7 0x23f422e8f4b0fcd 0x1176723837f024a 0x14160d288450a55)) (q (w 0x612295cdef1141 0xfa41af41858d0e 0x112c44843e988ee 0x304c0198eda8b93) (w 0xc1c09381868cf7 0x1c1439d412781be 0x182433a41878f1a 0xa1414082268cff)))) (q (q (q (w 0x1a1e2858d808d03 0x1ad60448615079d 0x11aa35ec309120d 0x16dc6a0446b8ada) (w 0x339c15083de8d8b 0x12ec396825315b6 0x52625d814884a7 0x14bc1ef856d0cbd)) (q (w 0x13bc00388770a66 0x1b2e3cf80aa8a67 0x205a376cb470ef5 0x1432f46f38242) (w 0x82a32fc48d07e2 0x1443d46f58c3a 0x3bcc2058bc48dff 0xd401c81368817))) (q (q (w 0x13bc060848a806b 0x1e404083df001e 0xf1c1e684430872 0x30663e83de8073) (w 0x33f2014c17f0051 0x8041ef43cd92ba 0x57a277c421133e 0x24041e68c7d0a52)) (q (w 0x33e0ae80ce82bf 0x22320aec60d0ce1 0x1c0e06880e71bfa 0x14ee29d836f0915) (w 0x17a2336c6a10cd9 0x19b21cbc39703ae 0x32a466145e98b6e 0x16a40dd89f48cdb))))) (q (q (q (q (w 0x12b41e441bb8bee 0xf7c6a783630906 0xf26480846118fa 0x300c1c985ab1339) (w 0x17fc0108a3f0532 0xf241ca83bb129a 0x240423086a90bf6 0x12942ad80388793)) (q (w 0x11843548c7d1986 0x30201cc6151202 0x3064808363077e 0xa41ca803d1985) (w 0xa635483c90182 0x283201ec7951149 0x3b47b540c186e2 0xd9430389b6877f))) (q (q (w 0x43419c86be86cb 0xb2a19cc9ad126a 0x712084c109036e 0x12c10880ad0482) (w 0x113c0398289008a 0x178c2db40098012 0x12e4df8ca3008b 0x7a039c4610cd9)) (q (w 0x6e4163401f8046 0x8e4af85f90532 0x84a056c5b7139d 0x85a109c2170e8e) (w 0x2f4c4614241850a 0x184c54c428595d2 0x113e2db81a68793 0x16e21b5c33306d5)))) (q (q (q (w 0x117a0d4c61f0352 0xfd42234415882a 0x18ac6fb86f70b06 0x1b8c2d544478da2) (w 0x30c436e8ccc88bf 0xe5a2adc5a5091e 0x85a1cbc6150c8a 0x74c01f82270366)) (q (w 0x192c20c8678807f 0x17f40ea81c88833 0x17ee30a87608393 0x21c440a8a5b10c5) (w 0x29cc3dc8e248c0f 0xbbc34986810b8a 0x182431289411932 0xa042d188e285df))) (q (q (w 0x168e2fe86490392 0x195c0bd828b0ced 0xbe41a68f0682f7 0xb7e073894105be) (w 0x21c430d8f271e25 0x21a440a82df0bbe 0xbae1758a7285bf 0x6fa0e0c02d0381)) (q (w 0x2d445c641bf8c4a 0x177e25e84050caa 0x1732173c43b05cd 0x367230fc6090372) (w 0x19b6354856f150a 0x19e65978929001d 0x15146cf813d0425 0x25346d18c0b06ce))))))) (q (q (q (q (q (w 0x185435a8089072a 0x112c25c86a90ade 0x2621b3c19508d2 0x14941ef8bc10c96) (w 0x15bc04cccfb0a6a 0xed4218845c872b 0xdfc1938c630136 0x189c30f409b8b4a)) (q (w 0x97c1454327966e 0xa2e25885d484bf 0x19144818a1f04b5 0x1c5420e866c84b7) (w 0x15bc23084b10576 0x21cc1d68870876b 0xfc10743ad90d6 0x11143178676807f))) (q (q (w 0x11763ae83de883b 0x11722a2cadb07bd 0x11762588adb0ede 0x6d60da86290f59) (w 0x198c3f184c519c9 0x189e03e800e8bab 0x198e43e80d91115 0x1b765ff83310945)) (q (w 0x1a546ae8c830949 0x1bde35487130e2a 0x2d0c34f831b08bd 0xf7c2b98467031a) (w 0x1b444d3871d088e 0x20c10b445f8d52 0x1fec30481b90512 0x19642ad469f90e2)))) (q (q (q (w 0x36b44388a5b0ab7 0x1b7c439882d12fe 0x269c43488dd0cb3 0xf9a388ca050c3a) (w 0x21dc1f3c3090a16 0x117c30e47118e22 0x1f944af869e88bf 0x1a7e285895f14d2)) (q (w 0x1a7c1c2c3851105 0x21dc285890b0b0a 0x1aa22fc71108be 0x156a035c71d0c12) (w 0xd3430f455b86a6 0x269c32c461f8c36 0x12741ef886907c2 0x198c40d4659934e))) (q (q (w 0x138450280170cb2 0xf7a32cc45f0d5e 0x269c24e8663888e 0x1f7234fc71d0d52) (w 0x21f403588dd0ab6 0x1b7c32c869f113a 0x117c00b86af09c2 0xf9c06c882480d7)) (q (w 0x1ac22f83e7110e 0x3bbc30f887081b3 0x21cc3108f151856 0x16242c284071216) (w 0x242c2c283850a16 0x263a1c2c8770a16 0x3bbc06b80e509c6 0x3641c240d79856))))) (q (q (q (q (w 0x85a035c86b00d6 0x236c140803f0c4e 0x153430481050ba6 0x21ba06cc1b912be) (w 0xa8c3f1406b80d6 0x181c368871f1472 0xcac6d2882d0a6e 0x1aa443b871f0a0e)) (q (w 0x2094093883c81cb 0xe8c5ba87628547 0xf741ed86d708ce 0x47c3c643858d52) (w 0x2df427a813b0272 0xe8e1988ea30ef6 0x1dc425e84050881 0x1aa42b7887701ca))) (q (q (w 0x9ac3b88e4e81cb 0xf760b08b8687b7 0x5c43680e500d5 0x177c173806681cb) (w 0x15bc39284bd080a 0xd34304863080cf 0x20540d08f07075a 0x1b7c035882d00ce)) (q (w 0x21a407289610612 0x25b412640e58a4e 0xe8a126c6a910ee 0x93403543a3865a) (w 0x2c7c3bc43ad81ca 0x1e2441b43e7905a 0x8c41a2830f164a 0x111432a84fb07f2)))) (q (q (q (w 0xcac33683df0d32 0x257c03386f705ce 0x39439284bd080a 0xeb436f806b0ade) (w 0xcac23e83a280cf 0x1aa42b78725068a 0x18bc04882488463 0x1c4c0d986d707be)) (q (w 0x15bc39281dd1642 0xbdc19d40918d52 0x149404a8d730c9a 0x1aa42b7872508ce) (w 0xf7c21d8d9a8493 0x1c9430481b907e6 0x16943e886e085cf 0x21c452d8bdd1e2a))) (q (q (w 0x9bc048824905ce 0x2c7c17c83a30692 0x8c417f830d0dbe 0xeb40728873102a) (w 0x19e434806700d6 0x149a035c64b0701 0xf6a033c86b00ce 0x246354856f0e4a)) (w 0x2afc04785630f0d 0xdfc090849910a2 0x8f9c8e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139102516093015),(3,2040039),(4,4706083593994512175165444792426536),(5,10201784453),(6,123709488275657),(8,198092471690860207566194122770),(9,382835107062423557),(10,116556286443604),(11,8120885333),(12,25388807397082652425232390),(14,37936372719621),(15,972895731307323525),(16,15369674953),(17,534854479650565519360508985384),(18,1139537164662710374),(19,125908377215129),(20,631417127851404190306226372660),(21,70126147164364328548991125),(26,39034340671495),(28,77076990962263483777335336),(29,2619698892536864374823),(30,564568365729984599876860026921),(31,574460400068223070638363279400),(32,117112150016204),(33,55531914272813),(34,1121524412736274485),(36,3763590694734844469273),(37,9335174016365933822005),(38,51132458672198),(40,215419702862970880195890921476),(41,7969952822025702842501),(42,250089580302844534525828243481),(43,76473118375285377283366964),(49,40134926172177),(51,9408875422067821846568),(52,123709890871453),(53,5192928282311992370001649926643804),(54,1144053407936053374),(56,79723788034088),(57,609136020532996767301737037958),(58,84121834545192),(59,1148548762098712766),(60,110510113611816),(62,84121834528808),(63,70126147029229946415054908),(64,110510113595432),(65,84122371432488),(66,1148557008569966644),(67,110510650499112),(68,110511187370024),(69,68913383840948738905677849),(70,62871780468309880617443461),(71,567510183736582169),(72,140204712927447),(74,1153061708313092311),(75,454903698095841285),(76,77380661308245835431616669),(77,38085775467805539186581529),(79,574474001627545014367587459225),(80,572025878998401084),(81,722987208043732520057752944644),(82,27203967239142594794635270),(83,348491351827648851485557013734021811241161),(84,9445746397716004708497),(85,97926681115942210632744964),(86,9187586551326027489320),(87,972894630654926900),(88,7563957791726800871560),(90,68725181653069),(91,549493036112060435),(92,309515538777341534515086303256),(93,10847149441632870662150),(95,68726724927508),(96,8449581681490282053765),(97,38388006922695450907066385),(98,74357276821028091041325203),(99,69825900978223),(100,9408961009154117541940),(101,127008962699471),(102,1134990677504335896),(103,7748474770410060284051),(105,14361501719),(107,2535556243913203132733475485065237),(108,1031410636598706216),(110,17531121683041232512786438),(112,139103322087612),(116,1013427027636887685),(117,88255274419400942389723140),(120,136904298405928),(124,84122639949876),(125,1139534415213011132),(126,671110020616060956),(127,8322211925),(128,117107988783156),(130,86321931657268),(132,6936804518167793008680),(134,117108257234996),(135,86321663090740),(136,77380587521266241588404369),(137,66498779175494311507755060),(138,117107988668468),(139,5756068780064155664437),(146,311992023466418580665611681865),(147,3557007385),(150,1112490274037334068),(151,1139532216055480524),(159,77380587521266242058584224),(160,6510272597),(162,2535551293664018798293225742827545),(163,69826371108911),(164,1121520017039089871),(170,47834259333127),(171,46733204037657),(172,97926681115946059326627910),(174,1121522215726293032),(175,77077101647232625978974365),(176,9445881522747189420189),(177,382846104057880593),(178,463924093772202009),(180,9445872513898264248477),(181,1148544912062988454),(182,77380587552798587014054061),(183,2662693),(184,255031667983396377978766172164),(185,609133602644441458771784572936),(189,348491351847941164608785011853980995813417),(190,846777896961876020),(191,968391031362986036),(192,66498963579883003948712076),(193,65287787225962336526418065),(194,247613700187312731283102154756),(195,14942277077601376845828),(196,139104932798665),(197,1819524076835143697),(198,9445881522747390451764),(199,9664184361),(208,83568588398613),(209,4026900521),(211,140204444549304),(212,563005485335617581),(213,2028481149447986733830678185058374),(214,105014568730665),(216,1121517267924459716),(217,95118829191208),(218,127008962355240),(219,90718635196456),(220,125905154768936),(221,1040457422299242536),(222,8449455560357066211380),(223,76473339781261803480842292),(224,887303695665373225),(225,1026915284114505769),(226,1026915284114505781),(228,1108012517094187048),(230,564565947767651439914572292244),(232,69827377463343),(233,96218475716648),(234,127005338427432),(235,127004801294376),(236,9076838540037728886919),(237,95668719894569),(238,140202833731774),(239,126455515504777),(240,136351857418281),(242,37782510954693659118182440),(243,328801257114370053),(245,18438074320190232779202568),(246,10847149437785721061416),(248,1139534415682314385),(249,557140121105158536195325821085),(250,9445881510652964102334),(251,101716034101288),(252,91820295004200),(253,101716705206312),(254,334877398289169072139333130663805001957524),(255,534855084593248318369779728436),(256,986407079945412756),(257,101716705189928),(258,68725986787357),(259,69823015288879),(260,563009333827641385),(261,16912474199),(262,9335065932173967335569),(263,8560118009300832780328),(264,8560081975006121230376),(265,70126183868674899044253736),(266,8560118009300832550952),(267,8560118009300698333224),(269,3726625148993387438100),(270,1148557007630442653),(271,1148557009912316124),(273,1564845),(274,1144024264904204360),(277,8389042221),(278,1040481),(279,4021840617514677665841),(282,77380586962747860722294825),(283,563000536124137532),(284,85767611654165),(285,77078356160950272977076413),(286,53332421566534),(287,1139547609486663704),(288,8560118007651430891560),(289,140204712845525),(290,4685711708044142985222),(291,1153049061915877565),(294,1148541614467022900),(296,56631627030535),(297,1121520017173307552),(298,38386715538020300419833885),(300,563017030543646797),(301,77380661425344924375326928),(302,10469482549),(303,797231701709414441),(305,1148554808673902644),(306,9445746394416463192209),(307,1148554809748234455),(308,9408812373322910736582),(309,9445881522749001416924),(310,8043753310768959438996),(313,85772108210197),(314,27203819665191654587318321),(316,9335079443514820132892),(317,314467903286734918135088365612),(320,11879702568),(321,12483698833),(322,463918595878494268),(323,633901471001066607665733009607),(324,11879456808),(325,77380661335269082463379663),(326,17046675509),(329,3959857172),(330,563017030140862524),(331,12550823988),(332,12013690932),(333,9076816011044274528403),(334,109957001584665),(335,1139536614907412607),(336,1121520016971981000),(337,1134992878205894709),(338,1153058409375268966),(342,9408852908468940243148),(344,40135731388421),(345,382846104058011673),(346,1153058410315030729),(347,1842001386330562566),(348,69825901289545),(349,9076811516241478590662),(350,103916265185332),(351,103915459944500),(352,127008962617545),(353,1148544913942257870),(354,846777896961998900),(355,828760198978109492),(356,846774597487591476),(357,846777896022474804),(358,5756068781163868618805),(359,70126147159862928817594504),(360,1139541562978214089),(361,136901614051368),(362,9408979018604690989262),(363,8389402715),(364,314469716896847794659022716972),(365,563003285574320153),(366,17249050720),(367,77380587498739443599843381),(368,56631627317295),(369,8523259949),(370,1040457423105220809),(371,77077470622648143599534120),(372,9335047914476721348704),(373,9445872504003733455012),(374,572017632728301606),(375,633901773121827542679292543016),(376,1157562007659970644),(377,8523849781),(378,9335025395928023670917),(382,222105442828317),(385,3557138452),(389,9445881507353825239200),(392,563017579560869933),(394,77380439906752664272273460),(395,129757876101316),(396,103916399468596),(397,139100906020916),(399,139100905775156),(400,9335083923479846879284),(401,8117540287063797211188),(402,626472924070994128540360417464),(403,69219046912733641701752872),(411,1121522216397635737),(412,77380439906779605461311540),(414,9408965504507676606642),(416,77380439947315850935247001),(417,68727664525357),(419,414377898989232148),(424,1135037413527888063),(427,1139547610023682263),(429,55531041890309),(430,11953981098307493601284),(432,47834460495901),(434,1031443075682607240),(435,347129889606735806241285776667964544852008),(436,414377898519273492),(437,69827377815599),(441,860291444220592181),(442,69219305198682468769243342),(443,1013428677709635731),(445,240187571662380885019734515734),(450,42373807869564909776436292740420141190),(451,3394583760066339610644),(453,1153060607593136285),(454,68916741670850387210559620),(455,7969952819276588228761),(458,9445881507353758081181),(459,1148544912062472232),(460,77380661308242536762572960),(461,8560320643241886785589),(462,507949),(464,9408879935014238273736),(466,138548935122997),(469,3800421132488487018521),(474,5192928282312287594472423474921662),(475,138552692973661),(476,136904567431383),(477,66498779337646440899985460),(479,454910295165706269),(480,1071983719337238694),(481,56826081301418733940015156),(482,900803498021822473),(484,9187586551327168593960),(485,68010268698602296885616785),(486,7969952819826344042629),(489,12839492374438441771036),(490,633902378433319108630298624204),(491,224306412503116),(494,77380661434354871335239837),(497,563005485268770869),(499,1134992876393635860),(500,802215372033894032627111985156),(502,2535531480880623379406947543465988),(504,1139537709519003701),(507,5192928284428645743138213885190301),(510,138551150108828),(511,1148557007966101717),(516,1139536614907363414),(517,16783207357379011348564428296804253702),(518,222105442885678),(519,1148544913673625776),(520,12028209428465325760518),(522,1153051260872089776),(523,9482761497894420971673),(524,77380661339767734288375984),(525,1013428127953821748),(526,9445804946159421489325),(527,139644487041111),(528,117108525670452),(529,611612505554079163135789662260),(533,1139540463197593652),(535,2048738796925900810285083424792612),(536,56630687965263),(537,12396648917279309365264),(538,117652643455001),(539,1004359347591594057),(542,1139534415682797773),(547,9445881522749001277492),(551,140204444155944),(553,1139537163924217958),(558,1153045214095122592),(561,9445854489604351270952),(564,1148541614467260563),(565,123710025162956),(567,4095636603756207259692),(573,8560262142083443753095),(575,574473397238435683150463270964),(576,1121531562246709432),(579,846777895284269108),(580,222105509994542),(583,486445391383535689),(584,1148557009174143191),(585,68725651185684),(587,37783433354946641075224620),(588,51682885550105),(589,77379554458557166556225681),(590,9408875425917187055816),(592,562996687296487477),(593,37782510873621169109844012),(595,116558702321757),(598,9298167940976811319452),(617,8301994212603360124980),(620,9445872500154771898583),(621,68725987065947),(622,76776087659374498952945689),(623,103915527053364),(626,9408884439714182652111),(627,1013430326977044532),(628,1153060607593136180),(629,7969952822025031721012),(630,136904834859108),(631,7969952819826344042548),(632,968391031027605556),(633,9445872477611964604468),(634,1787969185918369801),(635,1677901829),(636,14362288213),(640,8388976681),(642,4685936921012739579929),(643,1148557008301646014),(648,3726656680789526388756),(651,26575601681),(654,8264825944947502260245),(655,307038449662306733038871625756),(657,68727664648261),(659,14363033721),(661,1135024762365378585),(665,9187491981233893638246),(668,140203236565127),(669,8449581680390233628820),(671,8523210793),(672,4685927891273496297478),(674,77379554472072916932067488),(676,123315045737117300424278060),(677,1824027674583752780),(678,828752501658509364),(688,250089278182088114108220383238),(690,8560320691626237272116),(699,828760199582089268),(700,15053106167432971141196),(702,9187586560124268249128),(705,139100905914420),(709,1022420481855488052),(710,9445746396616225120463),(711,702645110458195989),(712,636369190424472543453699539080),(713,1824011181775077452),(714,1022418281489924148),(718,1144052852139499612),(721,77380329293848260249157672),(723,68723436593188),(727,563000534983155748),(728,117108256833608),(729,8389492795),(731,16712015912),(734,702645114753835061),(735,66498890031595289398247476),(736,1013427026496037017),(737,8117535783463230349364),(740,8560329705424642711688),(741,8449626711987856973876),(744,26391030702085),(746,9445881507353623863456),(750,77078097798383619141058623),(752,68727664902197),(753,101715026550825),(754,77380587521266242058166417),(756,1148554808673902632),(757,16980295892),(758,140204444524728),(759,53331481927709),(761,224858516987950),(762,1040457422434017446),(763,128108608659496),(764,8412688192242478899252),(765,9445795927964782034984),(766,15638257704),(767,117107988676660),(768,16712015972),(769,128108608430120),(772,15638241320),(774,136904835899432),(775,128108474212392),(777,136904835670056),(778,15638011944),(779,136901613223976),(780,65289853135170858488602665),(782,16980295801),(784,4612149939772582379596),(785,140204711845949),(790,7859141735599918260276),(793,1139533865389334624),(794,8523364146484884848772),(795,213856219611140),(803,77380661420849021799170253),(807,7268863942936511954996),(808,8302025742199402209332),(809,8265145769249046364316),(810,9408852908468806017232),(813,75263491273105535637299241),(814,633901772789227628772362461209),(815,9334737114967692730421),(816,1153058408234164276),(817,77380661434359819338891316),(818,25841275027464),(819,53332622893141),(821,76473118393303623680966832),(822,631418941572179510276503748808),(823,1148554807667523737),(824,1121523864993734696),(825,70125630542932577147363368),(828,8449622213886123122834),(829,31133566480214698580189191),(831,8781713154505847472168),(832,12483698728),(833,68725986992200),(835,563009333559468085),(836,15053007084392475664460),(849,9335065929424986906676),(854,139103724937380),(856,7859141735599247138868),(857,4612122915424898089001),(858,7969930299079226761256),(859,990910129816936500),(862,1144050653183541301),(866,136904298913832),(868,103916332499085),(869,123314123327849423301574660),(870,1139538264443093156),(871,9445881522749001294014),(873,1139536614906896436),(877,127008962355252),(878,4612122909377584160812),(881,140204712960188),(886,3505273228957730586668),(888,65289853400915678606860424),(889,900803494196871191),(890,117656267989079),(891,633902377621617325143594959038),(892,1787975784867209222),(894,127007486189734),(895,9334953287748799856712),(897,567044245771607813137906212885),(898,50583239294995),(906,1153061708313116862),(907,46733271146501),(908,77078097798420454123036742),(921,1769943792292634630),(922,218254266122244),(924,213858904293420),(925,222652312633348),(926,224851335888900),(928,21762140573662811898560516),(929,563000536660934676),(930,8412399899736201928725),(934,1787980734951661572),(935,3726625148993387438105),(936,68726255132717),(938,4021840609816753848364),(939,283750967458062340),(940,3350805),(941,3318043),(948,1013427027301343385),(950,1148541614467752086),(952,1148557009711014095),(953,216057927548972),(954,131404123218092),(955,217707194990636),(957,222105241501740),(958,224854020571180),(961,1480737233094692327419541605974025),(962,175654130839355399),(965,1040449725718405270),(967,1153061709118496958),(968,140204712886460),(969,9445872496856035664072),(970,7969952775289411379241),(973,9445746396615218012313),(974,3318085),(976,1008875041712414745),(978,563009333156831302),(979,3318087),(981,222657145061452),(983,217709342736460),(984,1148541614467260561),(985,1112492474402897972),(986,103915594154037),(988,1139538264174731440),(989,4021840617514677665836),(990,3318097),(991,77379554481081215765635276),(992,9371905340287721914396),(993,9335174023512558469304),(994,1139536614907257008),(995,140203236565158),(996,3318109),(997,46733808017437),(998,486444288650321940),(999,9408979012007151444116),(1000,6913040431),(1001,140203236532443),(1002,4575283464424686755886),(1003,454900949786730537),(1004,4612122914325386305561),(1006,1139536064412590180),(1007,9408852909568586064073),(1009,140202833862860),(1010,55615199843208263807606836),(1012,959377234770149510),(1013,1139548159778988084),(1014,4612140932571314167849),(1015,18135842856281024290144260),(1016,18135842856281025699545094),(1018,1153060607593504956),(1019,136903761068104),(1024,31133566502746443095687212),(1029,9445854489603344638004),(1032,1121523864993734708),(1033,68725986926665),(1045,7859159753297231028276),(1056,1121522216397897912),(1058,29139474259987),(1059,564561109960881122918252380185),(1061,29139809804293),(1062,990910679572701236),(1063,609133602644441458771784704025),(1065,83018027180057),(1066,1040457421494190213),(1067,8523409190731657134287),(1068,892973),(1069,562979092895604761),(1070,8449622212786611527828),(1071,563003284634443793),(1072,8523368657784918974599),(1074,9297843628468399939605),(1121,463922444504809545),(1122,1044961022799355956),(1124,69827377741886),(1125,9187491980684071469263),(1127,8117540287063797243956),(1128,108313439240333),(1129,53332152991769),(1130,8412152194057900466201),(1131,76775202269755489650253956),(1132,463922444504735766),(1133,842263300809064500),(1134,53332018831433),(1135,1153061708313116883),(1139,563000534983155732),(1141,9408839394920943370390),(1142,50583374045204),(1144,69827377725500),(1146,1148541614735728785),(1147,1148557009912430812),(1148,140204444524760),(1149,139104932782281),(1151,977347095474798616),(1152,1148536116775346377),(1154,4990007617582904262690735348285575),(1155,139654620708924),(1157,68725986992205),(1158,9408852909568585605265),(1160,60451899439488349652942889),(1161,977365238222061640),(1162,68725986951197),(1168,534854480019500388186961190964),(1169,328795760898547716),(1170,463924093772251209),(1171,8449622214436684669076),(1173,119307279958088),(1175,611607669260239141746235940916),(1176,1153058408100339896),(1177,628943061603883818725048492073),(1180,1013427027905683604),(1182,84122639433780),(1183,9335174023512558469308),(1185,3320765255823988736044),(1186,1139547611432919241),(1188,3136207726600731828249),(1189,3726625148993857298473),(1190,968384434159108228),(1195,15101280465),(1196,1153058408234655928),(1197,9335025395928627650708),(1198,121510330744989),(1199,101715093651496),(1200,68725181423645),(1202,1153060606586618013),(1203,7969952819276588228755),(1205,140204444410057),(1206,1148557009711046881),(1209,9076798001594171441305),(1210,69825498669118),(1211,9408969982263881269300),(1213,887265758219247657),(1215,139103053660317),(1217,1148554809278390456),(1220,77380550686333686760734917),(1221,1121517267924459668),(1222,563003283292266521),(1224,8523538454),(1226,454896551270359060),(1228,40134926082070),(1230,9076816019291618295955),(1231,7969952819276588228756),(1234,117108257235078),(1235,140204712845519),(1237,9187433413538822389784),(1238,136901614051380),(1239,136901613223960),(1240,69827377725493),(1242,9335160511064878801074),(1244,8560262144832491298952),(1246,562999436679675952),(1247,1139547610493419735),(1248,69825498677335),(1249,563000536660877337),(1250,572025878998401077),(1251,8389001245),(1252,140204444549336),(1253,1040432),(1254,1450111),(1256,1121518367771648213),(1257,140204712829133),(1259,255046175609776619138863742980),(1261,454892702644117542),(1262,6510207049),(1263,1148557009710989532),(1264,29139004497928),(1265,68914527372429977790414868),(1266,9150436320062401396777),(1268,103912238432364),(1270,3726571094801937383449),(1271,139100905914525),(1272,463926291520200745),(1276,55531042119757),(1277,130300517498972),(1278,218254736023556),(1279,69827377856604),(1281,26105864236),(1282,53332018634781),(1284,9445854497302006898889),(1285,37480722140568683440119854),(1286,972895731307806868),(1287,140204578291884),(1289,436900845800972297),(1290,68725987065941),(1291,8523161617),(1293,8389042224),(1294,9150485846458861035540),(1296,1153058409375523029),(1299,47830433693715),(1300,123709890928846),(1301,5838675976),(1303,47833655091225),(1305,9335092958719869878472),(1309,10133643272),(1310,454914145604223049),(1311,139103053717710),(1314,1143983031339098165),(1315,454914145604149268),(1316,1139529467276009619),(1318,40134926082068),(1321,328801260268757017),(1322,70126147164337935236169813),(1323,8523620444),(1324,10133643284),(1325,125357748035653),(1327,9445746396616426447049),(1328,3726656680789191073817),(1330,563003285439946777),(1331,141303955308668),(1332,53332488560657),(1333,684615869347307573),(1335,9194119188),(1337,1139538264443338916),(1338,9371594577066536345673),(1339,68725651431484),(1340,563000536661000252),(1341,3726625148994528288793),(1343,382835108740366361),(1346,9408852906269715611783),(1349,990910679572783251),(1350,8389115933),(1351,1148554809748152533),(1355,1040444),(1362,4026867729),(1364,9187586561773535436852),(1365,572025877857533981),(1372,1153052362061488304),(1373,1121523864994226360),(1374,572013783363952665),(1376,1819487788119498793),(1384,68725584339004),(1385,38387490413869084560539692),(1386,463922444504735782),(1390,307039658735623721469522329636),(1396,463918595878494230),(1402,77380587521266241387331744),(1404,1040457422433992870),(1405,1139534415614607388),(1406,463918596079820822),(1408,60480052568102),(1412,56631627399206),(1413,463926292795432998),(1414,1139540462862303355),(1415,8523849815),(1416,8523409190730717003911),(1417,9335065929974743187604),(1420,69827377872958),(1421,136904298799288),(1422,68722228437009),(1423,16912711741),(1424,9445881518899099844780),(1429,68725987065885),(1430,8449622216635707891860),(1432,14610393316863263711261),(1435,1031444175731146949),(1436,3557163037),(1439,8523259933),(1443,222657480679500),(1445,2080831),(1448,1148541614803321039),(1454,46731190542344),(1456,382843355748802580),(1457,31131979875570177766735876),(1463,47833654960135),(1464,69825498669085),(1468,6510305365),(1469,10470023221),(1470,5704458259),(1471,1148540514956067020),(1474,8523595835),(1478,123709689569486),(1482,3726625152843020312601),(1484,218258762702873),(1487,8523849787),(1488,8389361723),(1489,69827176046639),(1491,436889300592959505),(1492,1116978478018658357),(1494,29140078370836),(1495,222105241526313),(1501,3320778767723590647824),(1502,1040453574143418569),(1504,981902929958609095),(1505,8523218991),(1510,25389360799404313821626372),(1511,1148557008100319422),(1512,8389361709),(1516,1148555359436914878),(1517,8523726907),(1518,68726255427661),(1519,56631425687559),(1522,46731995848709),(1523,59380540940324),(1535,1024059),(1537,623989487689483388551901184148),(1540,53332622827535),(1544,1148544913740849353),(1545,56631627014151),(1549,53332622827593),(1560,56631627382820),(1561,9445881510651621875888),(1567,68916741670855888258367620),(1569,1153060608197230779),(1570,68725986926609),(1575,74357129233564152391467154),(1576,9408974512256620175567),(1581,385041),(1585,563005485335814217),(1591,126450615590959),(1593,9408902454662783434928),(1605,53332622778385),(1609,1139548160517742812),(1612,1153060609606852828),(1613,9445777926760882086064),(1616,65288783381671362860032133),(1619,6510313559),(1622,7969822190145161560199),(1627,6510272592),(1629,4685936918815998386249),(1630,1153058410315161784),(1639,1842020078028251140),(1642,1031445275377049801),(1648,9445795942809799827632),(1653,9224480049372071608498),(1654,990910679573217413),(1655,4161085457),(1657,29139004497942),(1661,9445746397716005183689),(1662,8117540287063193264261),(1665,9408884439714182586569),(1667,1153061709118496990),(1668,8389115957),(1669,8302034753247350358097),(1678,9335178527112722751676),(1681,9076770979996205965462),(1682,1121518367436087446),(1683,140204444418249),(1684,9335174021313602404500),(1685,972894631594926228),(1691,9076798002144061571207),(1696,136904768757975),(1702,14314894102872073764880),(1703,1139528917520589001),(1704,9335025395928627650713),(1705,1139528917520195737),(1708,1153060607593439420),(1719,8302007728900203028615),(1729,9187469458837173674137),(1738,9150634525732254580777),(1739,70126220906302428560302216),(1745,8560302678878136598664),(1746,4161183773),(1748,68010047175511386971357332),(1750,140204712960220),(1752,1148557009912266936),(1755,22542404427784),(1770,1148545463832068262),(1771,9445854497302006997205),(1776,10847149439983603220486),(1778,563003285440069692),(1780,563017029805056045),(1782,121504558719036),(1783,8523538457),(1784,1548415),(1786,22541666254865),(1789,136351858229289),(1790,1031442526463664276),(1799,140204444393673),(1805,9445746396616225054880),(1812,9445746397715736240273),(1813,1139534415213011092),(1816,454914145738465353),(1817,463893304023654407),(1828,495452590638293065),(1831,139103322218702),(1837,563017029335531597),(1844,1148557009912447198),(1848,999917878961578119),(1853,123709689569425),(1855,6510329933),(1858,977398225181523992),(1859,1121515609998917656),(1864,463924642588205063),(1867,454896551270432809),(1869,247606143699950350403966746630),(1873,26575626284),(1880,9445872504003733618864),(1882,454892702778335252),(1886,5838675988),(1889,64987179116064012466552977),(1895,990909029500002437),(1898,9076870068535266394247),(1906,224854221955118),(1907,31131795439656287464644612),(1909,3800484189480675614761),(1910,55528894341140),(1913,328789163828871193),(1917,1035941177416278183),(1918,69827377856572),(1923,382843355748802585),(1924,463922444504735795),(1928,572024229798355023),(1929,3726625148993857298457),(1933,454917444138770437),(1940,222109872152620),(1945,29319771904421380357455889),(1962,15052998081041377378381),(1968,47834460495897),(1969,47831507476487),(1970,14646899455855478063108),(1971,216195324518277137),(1973,454892702174257172),(1975,68727664844845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3961f1839b10e1 0x1c744d3816107ed 0x185407288770da2 0x19c4378a05105a) (w 0x316c3bb41618d52 0x2df408f89fd0e82 0x39c18181570026 0x8c6073813b026a)) (q (w 0xd340ca87cb1059 0x18543928da30b3e 0x22425c856f0896 0x6ba124c06702c2) (w 0x8cc2da835f02de 0x1c5c1578b610a2a 0x39c18489c3017e 0x5be4d38e4e817f))) (q (q (w 0x205405f83950545 0x1c9467d816f0752 0x19c0b082490ade 0x5864b0882c817f) (w 0x12e422583670b3d 0x15bc3928cfb02de 0x149c05f886a82df 0x329c1f28164817f)) (q (w 0x6344da4165996e 0x16ac1ef8573035f 0x269c38e8085088e 0x19c43b80858d52) (w 0x6dc0074233817e 0x257c09581290426 0x41458f87428493 0x257c124814f01a2)))) (q (q (q (w 0x53e36f80890982 0x2f441c380d70c41 0x162450a8407016a 0x21bc1db814f102a) (w 0x90206bc6df0752 0x185406b414f8366 0x35e05f80670466 0x229c04286831171)) (q (w 0x2fc03383a901ae 0x7ca06bc01710da 0xf2c0cb83cf0a4a 0x7ce25c844d010e) (w 0x171c1a6869b0785 0x9cc1f342338b9a 0x92630d82328483 0x21605f808500cd))) (q (q (w 0x5be033816f1029 0x2662b787250131 0x264120c2410499 0x19c042816f0262) (w 0x4d2033c0d7017e 0x19c293408581a6 0x29e41a6807e80cf 0x2fe140821680ff)) (q (w 0x922033c06710d5 0xdb431a40d785f2 0x75c1c986030ce6 0x28cc6d6416f8bea) (w 0x21dc1cd886e83af 0x75e03381d70bfa 0x1c7404a864707bd 0x1a9c43b86d1134e))))) (q (q (q (q (w 0x92603385fd0c8a 0x21bc52d83b714f1 0x75c12483090dbe 0x1304134809e83af) (w 0xe4c32283c10bfa 0x21ba04fcc110d32 0x27c124826994d6 0x21b20ebc06703ae)) (q (w 0x17f4072424981fe 0x75c033824910de 0x96c2728b8c81cb 0x1c942b78d070d26) (w 0x39427c81d78fa6 0x21c2072c0670bfa 0x6e452a42f78fca 0x2541ef433b8b52))) (q (q (w 0xd9e4d3871d088e 0xac1138297058d 0x16a436d81b90392 0x21a417b836d8bfa) (w 0x21dc4af809f10de 0x394353864506ce 0x10a40a2409f80ce 0xcec52d88710b12)) (q (w 0x21bc40a8869076e 0xb140be80fc828b 0xb2408780fc82fb 0x20b426f817d03ee) (w 0x151c5ec832b151a 0x754349869b142a 0x5141cb83c11822 0xd9c43b809f10de)))) (q (q (q (w 0x19c35386450bfa 0x3a04fc48d01ca 0x85203cc0790102 0x2062fe828103aa) (w 0x3a07ec61d10ed 0x72468182270536 0x1b6c0dc82c110aa 0xe5c2fe86a70b52)) (q (w 0x27e04f8526821f 0x51639287710cc5 0xb9c08781fb06d9 0x43e3e986a70f8e) (w 0x111412d87250c8d 0x43c0becc5107be 0x17f43e98725028a 0x39403386a70c8a))) (q (q (w 0xd12033c86b013e 0x1c1204fc3491582 0x1be43f740e581b6 0xc043638294821f) (w 0xc0c751809e828b 0x47c02d87350e76 0x16e09a813b0236 0x7844168ca10ff5)) (q (w 0x1b5c42b83de83ab 0xafc0de41fb8d2a 0x8561398a4c837b 0x204c251427390d2) (w 0x23744ee87aa852b 0x14241af42c196f2 0x39414884771d6a 0xe00180db08b6)))))) (q (q (q (q (q (w 0x1612072cbcf0c39 0x151c437834b0c46 0x396195887701ca 0x164a173c6e310ed) (w 0x1dec4858a1505ae 0xcb4198834b061a 0x2dfa072c86f01ca 0x1c745e789a7088e)) (q (w 0xfac3aa42f78d52 0x742e884788603 0x1ba428a8754803b 0x141c43b433b8dd6) (w 0x5c43680e50656 0x2a41a6891086bf 0x205c40785cb06fa 0x2e6424b881f1042))) (q (q (w 0x13ec2cb8cfb097a 0xcec37385e1061e 0xcb41988ea30eaa 0xd7c033844507c2) (w 0x191436086931642 0x1c4c36b83df0e2a 0x774392856f0d52 0x205a1b6c0e50656)) (q (w 0x12f45cc8821091e 0x13ec372859719f6 0x116c05b87048703 0x742d28b0116c6) (w 0xbfc751838110e6 0xf7c1b684450696 0x1b0436b863b0c8a 0x1aa42b787130e2a)))) (q (q (q (w 0x3940ee80670e4a 0x5c436835f0656 0x1aa42b78b20803b 0x7411485270e4a) (w 0x761a4832b01ca 0x2de3e385390359 0x21c2072c36710ed 0x25fc6d641ad816e)) (q (w 0xc046f24229934e 0x21dc18481450d0e 0x21bc502882d0452 0xb0404f41458b5a) (w 0xdf41d9409f80ce 0x169c1f787bb03d2 0x9dc2d98ba10942 0x3a420f4c30915a2))) (q (q (w 0x1ddc19d810f0cfa 0x1c5c13b827103d2 0x9c40a2410f8612 0x516033801d04ee) (w 0x6462ab8c090321 0x7a61a282f905cd 0x5160a282f710ed 0x5160a2832b03d1)) (q (w 0x162421984290a91 0x1dec3be87bd1216 0x21bc0f4c50b1742 0x9f41388277028a) (w 0x8a62d6801d00ce 0x20b4775821d10d1 0x876439887110ee 0x1a14147835915b9))))) (q (q (q (q (w 0xa3e0d28e970fae 0x56c0c88f550f55 0x8720adc75b16f2 0x6ba0c8c067140a) (w 0x111c1b383df0e1a 0x21dc38e89a705ee 0x16ac354886f0322 0x1ef421941918452)) (q (w 0xf8c5ee80b9175e 0x142c04581e91742 0x9dc138827d002e 0x2e623882ae8117) (w 0x19c0c8808b10dd 0x6462938229003a 0x149a0d7c71d1d61 0x8d44024145828a))) (q (q (w 0x30cc33b88690892 0x269c04a83df0c56 0x7413780670e3a 0xc0ad40958c8a) (w 0x3b9417d833f013e 0x22cc147840d0f3a 0x64413e8a05012a 0x740338271028a)) (q (w 0x64432286a701ca 0x22a001c86f0a4e 0x9c413b81e90b5a 0xc00e806704fa) (w 0x1fb405c87d68007 0x21ba045c309034a 0x25b443840038006 0x25600186a910ee)))) (q (q (q (w 0x25444d840910ed 0x87204ac003002e 0x19c2d6824d077e 0x21da04ac003012a) (w 0xc04a86450922 0x26443440958a4e 0x744398161021e 0x27e0338003012a)) (q (w 0x14d427d806b07bd 0x114412080a911ea 0x1b7c39287fb0f62 0x27c035c56f0d52) (w 0x7413e809504de 0x205204fc00300ce 0x1aa054c7fb0f62 0x254137806b8116))) (q (q (w 0xc00e806704fa 0x6b438a408b813e 0x1ac2b787250c8a 0x9bc033827d012a) (w 0x149c0458003003a 0x8ac12782948007 0x761a2832d0696 0x3543ab8f651d45)) (q (w 0xc43540679096 0x1ae19684a28007 0x23aa045c1a5085d 0x2561bc83af1476) (w 0x1fba030c0610f05 0x46c02e873b081a 0xc0c09a813b023e 0x269c09789de80bb))))))) (q (q (q (q (q (q (w 0x1aa04fc6a913a6 0xd14434824f1026 0x1ae1848a1b0456 0x39604f80b990ee) (w 0x7c0a9410f8006 0x150c0ff800f02f2 0x127469b802307f2 0x13c435b810d12be)) (q (w 0x7e23086a9096e 0x2052011c30f0409 0xc04f810f003e 0x2e4437401f90de) (w 0xa05cc003013e 0x12ba08dc877013e 0x842023cefb008e 0x128a08fc1b90c12))) (q (q (w 0x2ffc40987d10ea2 0x1c4023811e828b 0x11843548b37070a 0xde42ee40478b86) (w 0x17cc212839d0dd2 0x89c125809d0946 0x192c21f867f0c52 0x8bc0dc88db008e)) (q (w 0x2e9c3fd814510e2 0x9bc27d85c3069a 0x10841eb89bd0c42 0x204c4ee82d717fe) (w 0x1aa44398869105a 0x11e01180030262 0x5cc5e6809503cd 0x1aa423681390276)))) (q (q (q (w 0x46a038c00308c2 0x21bc05c801f008e 0x21bc4c6882c803f 0x276093882c808f) (w 0x2f0205cc40307bd 0xf340af894d12ce 0x21ca08fc9010966 0xd1419586eb0e32)) (q (w 0x21bc41685130626 0x12941bc811f10ee 0x1aa400f84b3028b 0x54e001809f08c2) (w 0x392023c0471029 0x54c4378003177a 0xa644ce8c0281cb 0x25342ff811f0776))) (q (q (w 0x5fc69b84a50b56 0x1aa425981538042 0x39400f809f08c2 0x724507401f8006) (w 0x1de3228bd900ee 0x3c067849f187d 0x6dc0fb8dd5073e 0xa5c46d8ceb058a)) (q (w 0x17cc1258a0f044e 0x1dc195834505f2 0x2ef42fe84610d52 0x1a5c5ec40778842) (w 0x6cc11182bf0592 0x204c21083d700ee 0x8c41689dd05ae 0x39404f887710d2))))) (q (q (q (q (w 0x21bc001801f177a 0x1d5c0308138803f 0x17411580e301aa 0xc2450d8345049e) (w 0x1054304835080ef 0x1c3c36c86810832 0x19b41da864b16a2 0x12c4006809f08c2)) (q (w 0x33e39286a90576 0x33e06785fd03ad 0x220200fc003003e 0x2ef40a240e58f2a) (w 0x1184354810f0966 0x19a04fc003013e 0xd2c1a2805b04ee 0x19e3ca883680b7))) (q (q (w 0x2634087c795103d 0x212c491414580ce 0x27e04f886e82b7 0x1fec02984270119) (w 0x20b4094800f0762 0x34dc1bc834d14d2 0x13c449080230952 0x118440a84b712e6)) (q (w 0x46c04f80030d52 0x2363ac879e80a7 0x25400080ab01ea 0x213c4cc80710166) (w 0x11b43548023149a 0x16b4032800308c2 0x14c00f848d11aa 0x14e434811b013e)))) (q (q (q (w 0x1aa42598bbd02a5 0xcc42f9407188c2 0x1eac5d7834b0692 0xb5c5ff89dd07ae) (w 0x1c402940959026 0x27c001811b0dbe 0x1e54438405390de 0x3c08580c100e3)) (q (w 0x1184542881508d2 0x46c00180530962 0x46400f8999003e 0x27e00180530eda) (w 0x106c4168b1d0151 0xd345298e2b10ee 0x2a142ff8379141a 0x118425886a90576))) (q (q (w 0xc00f8053013e 0xc029800d10d2 0xc4e98876803f 0x7c2ba857307be) (w 0x27e4e983de80a7 0xea4029806b10dd 0x34aa035c01f0ade 0x2a623084b7021a)) (q (w 0x1dec63785fd18e5 0xa242e1875107f6 0x21c441689bd0f56 0xc9c1f08bff0ff6) (w 0xc2ba857307be 0x161c21382d71656 0x7c2a3858509f6 0x14c2a38c8b13ba)))))) (q (q (q (q (q (w 0x15bc437801f00d6 0x21dc04a806b803e 0x15d42b983df13a6 0x15bc4378003003e) (w 0x353c40b40c1803e 0x280c6a640f5904a 0x3ccc1a583450662 0xb5c1848bff0456)) (q (w 0x185404489b88217 0x3d444384b70237 0x57e060886882a7 0x15cc1ef84b70236) (w 0x586001801f0aea 0x110c1e3811f008d 0x205c30a84b306c6 0xc4e9815302c2))) (q (q (w 0x15d42b983df0ade 0x221a023c0c1003e 0x14ec072415393a6 0x2cac41740e5820e) (w 0x15cc1ef854701ca 0x12dc060801f0aea 0x19a072c0530006 0x9c02985471656)) (q (w 0xf7c25b80e5071e 0xc00f85750ae6 0x3d4010810e80a7 0xf7c06088170966) (w 0xc00f85750ae6 0x2412023c04700a6 0x10842ff894d095a 0xd8c69580af0906)))) (q (q (q (w 0x14e259817f1a9e 0x1aa402380a9102e 0xf7c2b7800308c2 0x30400f85750ae6) (w 0x161c0858152808f 0x15cc1ef83e10a8e 0x30400f80030aea 0x13c30a83d080cf)) (q (w 0x109c24580d10276 0x151c2c2858709f6 0xf7c1b184b3008e 0xc00f85750ae6) (w 0xc240a9406780ce 0x15cc1ef800300b6 0x7c02380c10aea 0x47c0a282a28153))) (q (q (w 0x34409a81190956 0x161427d8cd50916 0x4c42a384610d52 0xd8c6a784b3008e) (w 0x15cc1ef80670152 0x11e001801f0aea 0x57a033c6091935 0x1184354804700a6)) (q (w 0x15cc1ef856f0006 0x20d2023c01f0aea 0x26e408f804f13c2 0x46c30a8039103a) (w 0x304023887f0966 0x15d42b983df0ade 0x124a01cc003003e 0x33546fe84fb01a2))))) (q (q (q (q (w 0x12cc01e8d4f1156 0x30443f8d4f1156 0x15d42b983df0006 0xe400f856f008e) (w 0xe427780288073 0x304023887f0966 0xc00f856f0aea 0x8b4014c879003f)) (q (w 0xf649988888073 0x11e56981471285 0xa4c1a2830504f5 0x269c1ee88f680a7) (w 0x152c24440a98e4e 0x2e44a1405380a6 0x2e617c830512ca 0x68443c833500a5))) (q (q (w 0x1fd405c405390e6 0xe2c12582f905f6 0x92c05480528173 0x26fc39384c30716) (w 0x142443a80070b6e 0x1b32029c4fb09fa 0x22c41a6819d0c12 0x39c7898b61055e)) (q (w 0x11e10c80468153 0x3062aa863d0e15 0x2a5a072c27f1395 0x288443540b98172) (w 0x21d402987270b6e 0xffc59f88be80a7 0x20ec28688931076 0x87a07ac05309f6)))) (q (q (q (w 0x42e4d388f705aa 0x26fa087c053094d 0x16ac062411f8b6e 0x353c66a80c587be) (w 0x16f408b80731a46 0x235a0a2c461059a 0x5140ae82d30792 0x12d44c58ced0216)) (q (w 0x43c23089d10362 0x14c07a80070d4a 0x1ae2029c57f09f6 0x2a3c43c40f58c1a) (w 0x21d402983b70b6e 0x14e029887705e6 0xc240d186dd1a11 0x2cdc4f88880821f))) (q (q (w 0x220c444849d0aea 0x12d400382f3149a 0x6c44c580d1069a 0x43c43d414793a2) (w 0x142c2878875028e 0xa32087c4fb00a6 0x43e43a810f12d6 0x51e41c81071041)) (q (w 0x54e40f8107106d 0x23e417987c1104d 0xd340a389f102a6 0xedc00381b11316) (w 0x144c43a810f1d0e 0x13ec24686df0a16 0x25d428f410f80a6 0x3062ac83350182)))))))) (q (q (q (q (q (q (q (w 0x235a0a3c1931d85 0x12d46768a210c0a 0x1c9c23089d10362 0x20e20a9c10b11f6) (w 0x142427e850d0172 0x13ec08588bb0e4e 0x22e40a98015000e 0x1c087857f09f6)) (q (w 0x5c44ed401590ea 0x1f320a9cbe50276 0xbec0a982710faa 0x54e0d282af060a) (w 0x57644a810b112d 0x262c4ac81070bc5 0x3020aeca6702ba 0x30627d815d02ce))) (q (q (w 0x1a4c53981c10b89 0x25ec0d8415d9932 0x43c060887482bf 0x26fa060c01500a6) (w 0x33b40a241618c0a 0x1c23084b51316 0x5b411341458d4a 0x32643da86930daa)) (q (w 0x514447893f0c0a 0x1ca0a2c72711f6 0x33b401085bd059a 0x22cc23084b51316) (w 0x1a940038145112a 0x130c30089be828b 0x2aec20b8a2082db 0x2254459860502e3)))) (q (q (q (w 0x21aa0b6c14502da 0x13ec060816d02be 0x5443a810f00a6 0x1814312815c8183) (w 0x293440f415d8e4e 0x8840ae87451102 0x13ec39388fb0716 0x54c40b416d90ee)) (q (w 0x11c44f841738436 0x5ce47d850902e6 0x5cc43281531049 0xf20a9c50902da) (w 0x42c4df86050172 0x1c27d872711f6 0x54c261850909fa 0x11b4253846d076e))) (q (q (w 0x43c43a80150182 0x5d407d401580a6 0x22944478e2b08ba 0x179403187fe80a7) (w 0x223443d84bb0173 0x14c0d288fb02be 0x1c9c1c5822102ba 0x9601288a680a7)) (q (w 0x16dc5108d411119 0x1c012872700a6 0x2292029c01509f6 0x22d2060c8ad11f2) (w 0xbcc06083b90ade 0x262c0688995096a 0xa82060c30913a2 0x3d9a087c72d14be))))) (q (q (q (q (w 0xf7c13287ff04fa 0x1cb444781a5021e 0x20641dc84bb0292 0x2e32060c0c1111a) (w 0x1cb41a08153821e 0x5766c1888d0292 0x3042db8d4110dd 0x27c445a40c182ba)) (q (w 0x306060887682bb 0x14e00a84fb00a6 0x207c3f981a500c5 0x10041a68f07102e) (w 0xbe41a085a102ee 0x18ac4b2844504ca 0x5241ab811f07be 0x23ec43783b90976))) (q (q (w 0x5427d815f8e4e 0x54437405380a6 0x5ce2db867082db 0xf7c22286550519) (w 0x5b425d8149021e 0x14e27d805310ee 0x1ed420086d50d91 0x1114070834d1926)) (q (w 0x5141ef89f10c56 0x312087c3570292 0x1cc6918cd506c6 0x33b42de82cd022e) (w 0x11840d884b51316 0x1ce43586a5000e 0x89c32b82830839 0x324c3da817b0daa)))) (q (q (q (w 0xf7c315844501c2 0x1ca408580070292 0x13ec43b80c586ae 0xee44f1411790de) (w 0x54a0a2c5190612 0x1c8c2b785971196 0x51408b41498976 0x21bc362886f0b1e)) (q (w 0x14c00a84fb00e6 0x18144df817080e7 0x229c26189f1114a 0x2b208bc34d000e) (w 0x6c408b86a505a6 0x3141d240ad911a 0x5720a2c0ad022f 0x15b42b4834d166e))) (q (q (w 0x225c45d89d10362 0x2b40a48007028a 0x2292056c0ad01e2 0x26fc43f86050436) (w 0x21dc07684c311f6 0x20d428c8877023e 0x13ec08b40ed8986 0x3b40a4887901da)) (q (w 0x2b407680f109f6 0x5427d805300e6 0x1cac0ba845c80a7 0x22f2039ce2b01f6) (w 0x224c03980ad85e6 0x3b602980151152 0x19b422281fb1a0d 0x45e5a886550e4a)))))) (q (q (q (q (q (w 0x13ec07688bf0ade 0x224c258800d08c2 0x3b600a80531152 0xcd44b2826513c9) (w 0x1cac26c858d07be 0x52625c8a1c828b 0x51641180e7028a 0x17ec458865d1109)) (q (w 0x111418e868100ce 0x16341ef89650c56 0x2c2033c72b09b2 0x65c144846b14de) (w 0x39c0b1880903e2 0x19c25c88851046 0x22a427d8823028a 0x2b402980ed002a))) (q (q (w 0x58c404406780a6 0x208c04c890d110a 0x3b403388bf0ade 0x14c00a88a909f6) (w 0x166c222846a80cf 0x2b63958099827e 0xc24058c56f120d 0x166c39286bc81db)) (q (w 0x12f405688bd01da 0x544548067032a 0x2c2033c05309f6 0x22a2056c83b060e) (w 0x208c06f80150292 0x2c602980671076 0x1cac21e84d90f7d 0x14c0338ba881db)))) (q (q (q (w 0x4fc08b88be827f 0x14644498461001a 0x20ec05880ed117a 0x544548067015a) (w 0x22fa058c4fb00a6 0x146444980cf027e 0x2b441d80ed117a 0x14c00a88a900ce)) (q (w 0x22f2056c0b109f6 0x221428c83070152 0x2b425884b91126 0x19c41d88230162) (w 0x19e02980151152 0x11141ef87d30939 0x2a632a8b510896 0x19c25e813f117e))) (q (q (w 0x13ec00a80531152 0x15a42b68374802b 0x19e00a8a5680a7 0x1b9c22c834f0f75) (w 0x3b2056c47508f2 0x14e258852f00a6 0x13643dc8bc10cd5 0x35ba058c4b90e56)) (q (w 0x147452340cf897a 0x270c44b40ed911a 0x4fe0738368822f 0x85a0a2cb3f1071) (w 0x22320a4c20f03be 0x21c20a9c8a50e9e 0x269c04f415d8e9e 0x5760ae886a813f))))) (q (q (q (q (w 0x21e40b1c2f310ed 0x5c64d8887682db 0x47c0b64175915a 0x2a5c43c416d896a) (w 0x5de0b6893f05f2 0x5dc2ce82f3022d 0x37c449f411782da 0x21ec532888702db)) (q (w 0x270c43b41779112 0xee408b886e82f7 0x209c52b881c822f 0x45e1dc811702ff) (w 0x349469185290af5 0x37c08c898b107e 0x26c4473899901a2 0xee4352859d0612))) (q (q (w 0x181425a89bf08c2 0x222417988868323 0x181425a89bf0322 0x12d44df8175022e) (w 0xd1a0c8c6050772 0xbe40b6889701ce 0x22520b6c191127e 0x5b426e89b10566)) (q (w 0x6440bb8191022e 0x24fc17c8346822f 0x5ec0b6c3b9111a 0x64408b888d0a3a) (w 0x45e1dc817f0772 0x12d408f817110f1 0x21ac0d08a4682ef 0x1554288417b90e2)))) (q (q (q (w 0x220443d80e70b0a 0x5ee08b817702f6 0x222444b8a611169 0x5de08b817702f6) (w 0x5ee435826910ed 0x12d408f8d4102e9 0x3b443f41758b6e 0x45c08f84bb114a)) (q (w 0x2232076c17702ea 0x3b443b89c30d8a 0x2072076c17702ea 0x3b44138a570d8a) (w 0x21d425a804a81db 0x7344298d228097 0x29344f080d1107e 0x12d4033888900ca))) (q (q (w 0x3b408b86a508c2 0x22d208fc01510ea 0x5d644488970e9e 0x3b408b811f00ce) (w 0x43a033c01510ea 0x5c2087c0730a5e 0x43a08fc0150096 0x302087c46d0dbe)) (q (w 0x30623688750a62 0x21dc060885b107d 0x22b445a810f034a 0x45c003811f1176) (w 0x19c00a887501da 0x20dc13c815e8183 0x20c2087c88f027e 0x37c7b540b98172))))))) (q (q (q (q (q (q (w 0x43c0d2874f0172 0x3b408b81530976 0xefc42340b98e4e 0x220439384510222) (w 0x36dc3fe410f8976 0x21ec0d2810f078a 0x45c05c887f1102 0x3040ba817101da)) (q (w 0x21d4076811700ce 0x348c1364067802a 0x209c02580cc8173 0x3bac40c404b80ce) (w 0x208440b881f0096 0x5408b80ed00ce 0x2562025c875000e 0x1163908a8f008a))) (q (q (w 0x1732033c22306e5 0xfd41fc81af0406 0x27bc0338bcf0ca6 0x24fc312823b0c9a) (w 0x1142bf86a50216 0x15fc0bd85ed0b6e 0x291c4344067808a 0x21ac07380c190e2)) (q (w 0x17b2033c04500ce 0x21a2066c0670bc6 0x334033804502ba 0x19e43a80150096) (w 0x5b443b8309068d 0x1141dc888d0a3a 0x3b6048886e819b 0x99c446851d068d)))) (q (q (q (w 0x16dc07688770612 0x54c43f40ed808a 0x12ec2f186ba8217 0x19c06680ed0216) (w 0x1c843528015008a 0x11640a88750096 0x12e14688fb10ed 0x12fc6938875008a)) (q (w 0x21e2022c875008a 0x50c05c406794ae 0x1cb422e8481027a 0x118426186a50542) (w 0x38a440340b990de 0x3140d2853300c6 0x220c4538025115e 0x181439386df000e))) (q (q (w 0x21c2031c4c3137e 0x21a443580c59dd6 0x130c4df860500c6 0x5cc03380b902e2) (w 0x22b41dc803c80c7 0x5cc05c8063112e 0x21da01ec00700ce 0x2a3c04f85b700e2)) (q (w 0x130c01e849d11f2 0x1c4394063800e 0x23e4062886880e3 0x1c4261803d0bd2) (w 0x12c01ec06310d6 0x114261803d1a4e 0x2cc200ac01510ea 0x37c2a8813b09ea))))) (q (q (q (q (w 0x333a01eccf3023a 0x143c1eb837b0562 0x11636189c11e22 0x62a025c3070a81) (w 0x18e18480590e76 0x224a04fc4cd0de1 0x178c30940b98282 0x62438d8a091b62)) (q (w 0x316350887710d6 0x2052066c513083d 0x5443640ed8b62 0x43e29e87908217) (w 0x44664c869314e5 0x2b52042c0150109 0x214399876b039e 0x20b429e838b0496))) (q (q (w 0x1c4398b6f007a 0x42c437855110ea 0x74c0e28210807b 0x1e400782210502) (w 0x8417a8a4902d2 0x33cc091804a810b 0x1a2c042882d01be 0x132c01082b510e2)) (q (w 0x42c2db803d10d2 0x192c097403d90ea 0x274c3508e6904d6 0x12c2a384988097) (w 0x21e4062886906fe 0x21ac0988877007a 0x42c43a800710e6 0x4ec5138062807b)))) (q (q (q (w 0x2406887fb0097 0x1e40078485005e 0xad467e8a8b0d1e 0x11443484cb0042) (w 0x270426d882d09f6 0x42c2db85511656 0x18e43a800710e6 0xdea042c5530215)) (q (w 0x2142c2850f01a6 0xad4434837f047a 0xf403188790d42 0x54437886b10e6) (w 0xf643a80070216 0x1a2c2978df10df5 0x131c4e488791bae 0x21e410588750b6e))) (q (q (w 0xf443584c71392 0xf643a85b70216 0x18e08587a101fd 0xf60858f610079) (w 0x112038c07110e9 0x102022c37f047a 0xadc24283d70806 0x243fd804b01a2)) (q (w 0x1e400789b9005e 0x132c0108cfd1516 0x136c27d850f10d2 0x15444e08045105a) (w 0x16dc435886f019a 0x1cb443b80630e42 0x21d4085803d0e4e 0xf4390887900e2)))))) (q (q (q (q (q (w 0x28bc085400990ea 0x1414438403d8012 0x199c434886b0042 0xf4038810b0aa2) (w 0x2c6c43440458012 0x178c01e804510de 0x11643a81310012 0x12e44480211169)) (q (w 0x1c842f689311101 0x18440d3404b8096 0x178c022887910d2 0x4c40048875007a) (w 0xf60e887f08013 0x1afa022cccf0d95 0x18e65e868d064a 0x2440a84cf08c5))) (q (q (w 0x31643a80858b6e 0x21d4062872702c5 0x3562062c86b10f2 0xbe44ad87270a7a) (w 0xbcc54b81071172 0x1c4108145099e 0x21b2066c00910ea 0x33606680150572)) (q (w 0xbe429e8d591aa1 0x1c9c59f8a97105a 0x21aa083c875099e 0x16040d540cd819a) (w 0x33606688788217 0x21d406687210109 0xe34007408590d6 0x4760048814822f)))) (q (q (q (w 0x47426788f910e1 0x21d208fc0cd10ea 0x43c12e41238cb6 0x1b3c195834505f2) (w 0x21dc4e9879307be 0x474267811f0246 0x33435087210752 0x216435808510ea)) (q (w 0x21d42db89c90189 0x316004808511fe 0x184439385e30d7d 0x21d40048817104a) (w 0x3340838878819b 0x2404288ff018a 0x186407640cd90ee 0x21447f80cd0612))) (q (q (w 0x21a2062c0c50012 0x23fc43a80c51a4e 0x2164358009010a 0x21bc062c0f11029) (w 0x13b41cd88ae819b 0x115c51e8875000e 0x5443680ff0a16 0x21b422b8925010a)) (q (w 0x334083c085002a 0x2e32066c8750012 0x135439683411c36 0x1a1477385da821f) (w 0x2d841558bad06aa 0xdfc04280ff0612 0x1c410801510da 0x47e066800910ea))))) (q (q (q (q (w 0xfb4091c5631185 0x47c06d80ef02aa 0x21407f84570a2a 0x1c410801510da) (w 0x212077c00910ea 0x47e00a886d11da 0x2084052855d1185 0x47c06d8875000e)) (q (w 0x54436845708e6 0x48c042800901de 0x2084436845702aa 0x540428875000e) (w 0x2c3c41f40098012 0x21bc43680ff032a 0x10dc2cd40a5802a 0x14640388457014a))) (q (q (w 0x13ec436808501fe 0x21d400484d50e5a 0x1c600a810710de 0x21b404289b101fd) (w 0x1c60388879002a 0x1cb42cd856b021d 0xc2c034819509aa 0xd8441b8069832a)) (q (w 0x214436807111f2 0x21d400484d50e5a 0x252c00a810710de 0x21407f80cd0612) (w 0x3fa004c01510da 0x17b4440407187c6 0x291407f40a58cde 0x336042801510da)))) (q (q (q (w 0x21a443884d711f1 0x2443a80cd01b7 0x21bc038811d10de 0x1c600a886d010a) (w 0x21407f80090449 0x1e6a066c01510da 0xc244b0882d1bda 0x54436808501fe)) (q (w 0x474038872d019a 0x1a2066c87910ea 0x2652034c4d50e5a 0x33403480db0472) (w 0x47403880f10612 0x21d404280ff0012 0xe9a004c01510da 0x2200ac3c708f6))) (q (q (w 0x114c45c40398072 0x1c6355887280d3 0xee2eb803b0bb1 0x172022c1330089) (w 0x8b4437405d818e 0x276039809c810b 0xb7c27d8a330181 0xb7404e886b01ce)) (q (w 0x15fc436887710e6 0x21e204ec3a9010a 0x1ae004886d00d6 0x1aa060c02910d9) (w 0x7c44e406b813a 0x28cc17740cd9176 0x7c45040db8e56 0x197c43b40ef9182))))))))) (q (q (q (q (q (q (q (q (w 0x2be2035c00900d6 0x7bc52981c706f2 0x1ab418b819d069a 0x22d2078c0650c4a) (w 0x33400f80f10092 0x24035809d01de 0x1260358a2f10da 0x1da035c4270761)) (q (w 0x126024830902b6 0x234c2a98a130271 0x182417540778242 0x31e0638bc2813b) (w 0x1f7202ec05d1395 0x122078c8990812 0x944055405d80ba 0x1e7439d84f50706))) (q (q (w 0xe0c05541078eee 0x275c087c79d0e76 0xccc1978f2900c2 0x38c07383450696) (w 0x41c3bd406181aa 0x39c03082fb018e 0x17417180d501c6 0x304004405d8092)) (q (w 0x23a02ec05d00c3 0x12402e8107957a 0x43a08eca4d00bb 0x1945b1877b13da) (w 0x43e06a80e301ce 0x47e0cf82771de5 0x1940878b630cc9 0x248a087c0d501c6)))) (q (q (q (w 0x47c071810f05f6 0x12602e8049023a 0x2dc42a58c1b0f55 0x12440a405d8bde) (w 0x29dc026810a8093 0x5c1bf88d915d2 0x42c784404d8012 0xdfc47382ab0217)) (q (w 0x16ba087c009002e 0xdfc00c8e9b0216 0x43c0598009002e 0x8dc1d8411d809a) (w 0x7d208fc42d0a1e 0x2de39283a1016e 0x1d540ac87a50d11 0x1e7c1bf8009002e))) (q (q (w 0x9441c41238efa 0xc409d40259172 0x8c443d412f826a 0x221c43f882f00e6) (w 0x9bc058886e80e7 0x1cc43b85fd1396 0x8b4012886d024e 0x1ce0308049024e)) (q (w 0x3f2099cdf101f5 0x24039813d891a 0x4fe52c878a80e7 0x34406f895b1059) (w 0x37e23084b3027e 0x1a603483f110d9 0x4ce024813310fd 0x4ca01bc03703d5))))) (q (q (q (q (w 0x4bc1224133845a 0x4fe073812f96fa 0x1cc024813310f6 0x12e457d820c8267) (w 0x50e418888d0ffe 0x50c0a2c53f1291 0x37c0938df50526 0x4e401b824482a7)) (q (w 0x50c02f827d154a 0x8b40a980e701aa 0x21cc09980df024e 0x36940a1403780e6) (w 0x2202fc33519de 0x68a01bc0370052 0x21dc01b8073060a 0xde43b800900d2))) (q (q (w 0x22034c22d0181 0xc036407381fa 0x4ce01c807281bf 0x39c0c280a314fd) (w 0x61c05e83e88147 0x1d7c3b286370f3a 0x2c22051c0e70146 0x2f607380350cf6)) (q (w 0x18fc0e5833305d9 0x4ec02c80e48287 0x378431e838880b3 0x1e0402c40e58076) (w 0x176a02cc2930ee6 0x1cec01a8bdf0f0a 0x16407586850522 0xa4c3bd87390ebe)))) (q (q (q (w 0x1e9c07240598606 0x3963b9876b0ef6 0x3ae43f87031149 0x2bec715829f111d) (w 0x2cfc02c80d101d6 0x4dc0198b0881d7 0x3bb40728c13006a 0xce2d2848d0526)) (q (w 0x1e74618835d0b71 0xd62d2840d054e 0x3ac01980e3152e 0xce02480370266) (w 0x2f4072ceed01c9 0x1660ab80590b4a 0x1234063803301ce 0xb3a019c0370092))) (q (q (w 0x392075c4c50c1e 0x2ea072c5a50526 0x1dac3d180410822 0x3443998b13133e) (w 0xbc075889b01ca 0x29240748079001e 0x2cfc4458833098a 0x37bc004863310fa)) (q (w 0x31c02c40bb818e 0x2ec00b805981ce 0xdc09980090066 0xc405140338092) (w 0x39c09a813b0026 0x21a4006805e8027 0x1cea02fc13f10de 0x169478d80bd108a)))))) (q (q (q (q (q (w 0x1bfc43e40a3834a 0x18cc6f784088177 0x31e004805f0fba 0xfac2b08a0b0815) (w 0x27c4719884517ce 0x31e0a180c7034a 0x2eb43bd80a301e1 0x31c00b80e702ae)) (q (w 0x4cc019814300be 0xce0248009006e 0x2224456800d112d 0x274c3f1405f803e) (w 0x228c38f844b0b2e 0x2ec00282e9098a 0x2402f80df0c66 0x1f9c1e9864280bf))) (q (q (w 0x1df401d81870f92 0xd6c05e87d10ef6 0x49c00983030b4a 0x4e02f80e70526) (w 0x14dc40684b90419 0x20fc6fa8889115a 0x49c009800300da 0xcc02f846d01ce)) (q (w 0x2401b80490266 0x221c006852a8027 0x8b402488951156 0x3fc02c40338026) (w 0xdc01980e7025e 0x59407740338092 0x2401b80130066 0x1cd428b87408077)))) (q (q (q (w 0x22cc12887d1006a 0x13dc02780d501d6 0x22ac0908a2b1d7a 0x3fc02488870076) (w 0xcc07788c10006 0xd600480370026 0x2cb4245897b1165 0xa8c2988ebd01a2)) (q (w 0xd401d88ab098a 0xcc07788c10006 0x12401b8013110e 0xc44b40138012) (w 0xd628785788067 0xde2a784310b0d 0x21aa01dc3111bd1 0x126436800d801a))) (q (q (w 0xc245ff822b00a1 0x4c75e80d501c6 0x166179801280a3 0x843ef8c511451) (w 0x164030405f8c2a 0xc2401e405180a2 0x4c184805a807b 0xfbc045401380a2)) (q (w 0x14618482090fda 0x21c0f9836508d5 0xf7a02cc4b90c2a 0x14dc4f7858d01c2) (w 0x1fa202dc72b09b2 0x185403c8da31622 0x259c0cd4061898a 0x31441ef85d50512))))) (q (q (q (q (w 0x1c9420784c500c2 0x18601086150fa6 0x9d2009c0131029 0xb5c1a58bff0a1e) (w 0xc246538cb7006e 0x21e130865680db 0xa6a045c25b1a0d 0x21844d2800f124e)) (q (w 0x6ec0da8461044e 0x16a40e480cb097a 0x36c43b40a38d56 0x1722051c0130146) (w 0x271205dc5fd0112 0x2f6004801f1696 0x21844d28e2b10ed 0x31e00984bd08c2))) (q (q (w 0x1f2c2d1805b1059 0x21dc435872b06a6 0x1aac25e886910e2 0x2f406380130176) (w 0x16e43680090182 0xcd44e28da50049 0x16c012c009019a 0x15c4045405b90de)) (q (w 0x2f4051408b8876 0x21b402d801302de 0x21bc00480250182 0x1443b8b0f004b) (w 0x12342938009004a 0x5f202dc009004a 0x1f4c39286a70c8a 0xcc00285fd10f2)))) (q (q (q (w 0x94437801700b6 0x22c16140258012 0x17dc43c808b8e4a 0x96012886f00b6) (w 0x21ca02dc7e300bd 0x1bb43a64025804a 0x94034800880bf 0x154c0f240a38b9e)) (q (w 0x9424680fd0612 0x28e00480a30b9e 0x4c415480190555 0x7444140198026) (w 0x7618480a3004a 0x39fc26d80371001 0x16940d4855317fe 0x2ac04680f2804b))) (q (q (w 0x605980010062 0x47400c810b0075 0x13408f810f0002 0x1b4009813106fe) (w 0x8c184846d004a 0x1ac2d04001803a 0x1da40ca8531069a 0x17a00cc0130992)) (q (w 0x25c6d28ea3065a 0x21e43928019105a 0x39245858c6304ae 0x661bf85a50352) (w 0xdbc1d887e31a15 0x1da40ca8531069a 0x146c09140258992 0x2ffc1278a770456))))))) (q (q (q (q (q (q (w 0xc2459c8da5050a 0x21c4012882d0063 0x641bf801310f2 0x74000886f10d2) (w 0x1b2000c00901fa 0x16c43740198752 0x21cc43c811b0032 0x133400480050146)) (q (w 0x2407e80130002 0x21b40398b0f10da 0xa4000c0090a4e 0x26200cc22d0012) (w 0x14dc0ca886f05ba 0x21bc25e8b3f105a 0x6443b80130002 0x24000848d0182))) (q (q (w 0x424680c105e6 0xe443740018012 0x413882068033 0x760008bad0fe2) (w 0x1abc0098a1703a9 0x3c06080090002 0x7840a68cad0252 0x2424680010d5e)) (q (w 0x640ca8167097a 0x1cac57a40258026 0x39c42b483df10ee 0x12f435781e102a2) (w 0xbe409580cf032a 0x3c017803d003a 0x40c0048001175a 0x94068801301ee)))) (q (q (q (w 0x2424680c10032 0x2400f887916f6 0x7600480fd0033 0x400980510b61) (w 0x1acc00c886d08da 0x400c886d0612 0x2dc4394025803a 0x41d2803110f2)) (q (w 0x21c400c886d0dbe 0x16c401385c1105a 0x21bc264879510e2 0x1abc00981e1004a) (w 0x149c00e80090002 0xe62000c0090032 0x66422880098e4a 0x1c941ea40138992))) (q (q (w 0x257c2ca8a728033 0x7600081b90c12 0x2dc402e82fd04a9 0x16c42c4842d0a7e) (w 0x100c27d8d53105a 0x443b86b7147e 0x16b400e801f10f2 0x21bc0008877021a)) (q (w 0x7600088770d46 0x21d400087270cc1 0x7607e8877003a 0x439384cf0671) (w 0x740138875004b 0x6c022401d90ee 0xeac526837f0272 0x7440a401b80ca))))) (q (q (q (q (w 0x9e04280c0803b 0x3f443b800500a6 0xbe01088688053 0xc600086170af9) (w 0x582014c02910e9 0xde43b8029096a 0x6e439586090221 0x1c9c03140398002)) (q (w 0xa4000860d0c2e 0xc6c621402990ee 0x8414e403b8002 0x21b400e8029007b) (w 0x185c07a401d806e 0x231419440298002 0xa5c000860901b2 0xde35885950596))) (q (q (w 0x414c8101058d 0x4344af8036808b 0x40dc801d0dbe 0x2c7c6f64037902a) (w 0x1b7c40a80c10646 0x9c258841b0002 0x44368461003a 0xdc04a886e809b)) (q (w 0x14600e85ad01da 0x44c1bf81d910e5 0x60c02788d10766 0x1a3c1a6810d0296) (w 0x1662029c0010d32 0x6042a380931cf6 0x6f40298119092a 0x19442df869d08aa)))) (q (q (q (w 0x1da4298837706e2 0x43449383df032a 0x14e00084e70992 0xecc1bf833d10e5) (w 0x1bac1a688790d82 0x119414c80af11e2 0x1ec2df800f09f6 0x400e804f00de)) (q (w 0x26440098878809f 0x52c08c8b1d0ff6 0x2c743fd8199009e 0x1324029882d163e) (w 0x2054076810d00a2 0xdc00e86df0b5a 0x217201bc001009a 0x21a2026c0010842))) (q (q (w 0x21bc010804f80ee 0x21ca013c037004e 0x21643aa401b8036 0x2e7c4788efd0a36) (w 0x1b7c58f8a9680a3 0x74013886d0836 0x21ca029c0010182 0x21a4304808b011e)) (q (w 0x16e6f78879009a 0x271c58f8ba300a1 0x16b4361882d0dbe 0x41c4394051803a) (w 0x14443c86090116 0x14c010886900b6 0x28bc010c027006e 0x1344348053006e)))))) (q (q (q (q (q (w 0x2dc00d404d804e 0x11b42d6805110f2 0x13401783a9091a 0x14c01b8021004e) (w 0x3af45ff80dc8037 0x6e00d88748043 0xd417f80470be5 0x295c54b850f09fe)) (q (w 0x21cc4378f110ab2 0x74361801b000e 0x21e2013c01b0772 0x6c25a802f91f2) (w 0x19a40a44027804e 0x4b42e3842107fa 0xc43d986bf0d1a 0x1b7c0dc86170c1a))) (q (q (w 0x400d8007003a 0x9e013886c8063 0x137c18c8281007d 0x29d448a40358002) (w 0x20fc1fe81490512 0x113c02588ad006a 0x1c00e86df0b5a 0x3c01884c708fe)) (q (w 0x18342b281b9008a 0xde000801b0c2e 0x154459580351059 0x131c007886f006e) (w 0xc4022847f0aca 0x740dc86170c1a 0xc6000801b004e 0xd60008531119d)))) (q (q (q (w 0x21ba017c02f0035 0xbc4208aa9125e 0x133c4d7801d0c0a 0x6e000801b102a) (w 0x6c018803d004d 0x1fc06b89fe8037 0x3c03e8212803b 0x76000801c804f)) (q (w 0x21d2017c06910e9 0x2fc2c140318006 0x29cc013858b00ea 0x6e42a686090d5a) (w 0x6c29340278002 0x6c05c802f091a 0x27ec119402f805e 0x202a01bc2f90002))) (q (q (w 0xf6000881905e2 0xf407f89bf10d9 0x21dc00d860b047e 0xf44d787c2807b) (w 0x4017801b10ee 0xfe00d886a807b 0x16b44d680a500cd 0xea401e803f0a16)) (q (w 0xf640a8001005e 0x21cc4348cbb10f1 0x204443685ed007e 0x181401e8007135a) (w 0xf640a8001005e 0x6c43b88fb0bd5 0x85430b403f805e 0x21dc49f87c3063e))))) (q (q (q (q (w 0x6c01f886b10d2 0x4017803d0262 0xedc4b58066807f 0xbc01f801b0dbe) (w 0x11c0a0886c808f 0x19a023c01b10d6 0x1b7c1db8617089e 0x1f64000801b005e)) (q (w 0xfc023886b10d2 0x9a017c03d0036 0xb1a013c00112be 0x4164403d8002) (w 0x11e0008420807f 0x402025c00101f1 0x415e404d8002 0x14e000811480a3))) (q (q (w 0xa5a02dc0010531 0x4191405d8002 0x18e000893c80bf 0x26ba033c0011355) (w 0x427540698002 0x1b600084f280d7 0x160a037c0010aed 0x44bb40738002)) (q (w 0x1de00085f880eb 0x18b203dc00111a9 0x4327407d8002 0x22e000866080ff) (w 0x1b4a046c0010775 0x43f5408f8002 0x25e000818c8127 0x13a204cc0010845)))) (q (q (q (w 0x441540a38002 0x2ae000884c814b 0x134a057c0010641 0x436d40b38002) (w 0x2e600084e6816f 0x26b205dc0010191 0x408240bd8002 0x31e000810c817f)) (q (w 0x236a064c0010629 0x402b40cb8002 0x336000861680af 0x257a068c0010371) (w 0x400840d58002 0x35e00084868023 0x15206dc0010855 0x413140558002))) (q (q (w 0x37e000833881bb 0x111a06cc00101b1 0x40df40e38002 0x39e000810881cb) (w 0xbda075c001029d 0x41b340ed8002 0x12c05782268003 0x19e401d826100b6)) (q (w 0x2ea02dc7c505a2 0x2f419b40af8d42 0x3bf456882d88177 0x2c32077c5490be6) (w 0x18ec324870700e6 0x6c31280e51466 0xbfc186846e80e7 0x28605088c91632)))))))) (q (q (q (q (q (q (w 0x3b54050824b03b5 0x39658c863b0bce 0x1c241ef86c11a39 0x3c672785470ad2) (w 0x274727843b00ad 0x1824068872b0072 0x15e28a80c28073 0xac30d89e9007d)) (q (w 0x6c34686910b8e 0x1f140368774807f 0xee395803b05a2 0xa2036c0cd1635) (w 0x6c39680cd0132 0x2b42014c60901a2 0xa201bc503006e 0x2c7c555402980da))) (q (q (w 0x36443b882d0133 0x205400d886b004e 0x51c50b87fa804f 0x205433c81290096) (w 0x12e017886f004e 0xbc43782dd00b5 0x26604c887680b7 0x21ac025882d00b6)) (q (w 0x42025c8150036 0x148c05a80ad08b6 0x18f407785151cb6 0x1b0c58c88c90686) (w 0x23c43b836b1696 0x21a438085ad02ce 0x21bc00d886b0096 0x3c47144011805e)))) (q (q (q (w 0x1fec17c81990936 0xb7419a8cef068a 0xbc4378815097a 0x444168099004e) (w 0x21da008c01b10d6 0x17c419a80e500e6 0x4443980710b52 0x15a008c0270096)) (q (w 0x21cc3fd833517fe 0x146441682e500b2 0x21dc30480d1003a 0x21ac017886f0072) (w 0x2ffc56940278036 0x1b0c19a83431632 0x7428a86c3006e 0xe443b860901a2))) (q (q (w 0x6c435802f10de 0xac0658226806f 0x21cc2d480b70392 0x20b4013803f006e) (w 0x21dc361801d0a32 0x21ac06886090072 0x76017886f0036 0x21ac047803b04e5)) (q (w 0x4c4017886f0036 0xd0c5ff8144804f 0x9c43b86c3066a 0x4400e81311bf6) (w 0x21ac017886f0772 0x82c43640118036 0x4600d80110bd6 0x23e440a84350fed))))) (q (q (q (q (w 0x21d41dc80bb0052 0x21bc00888790006 0x89a008c02f0036 0xcc449401b80ba) (w 0x134029800e803b 0xcd41ce8144804f 0x1ea41c48b088053 0x16ec5ca873d03c6)) (q (w 0xd644fc85a504a2 0x1f843d78bdb0c82 0x2e6401485670abe 0x14fc5f289cb16fa) (w 0x1041c8800e8057 0x3b3c35a805f0156 0xf7a017c4cd0236 0x6c03e4033850e))) (q (q (w 0x6e2fe808101d6 0x70a01bc13d10e9 0x9440b403980de 0x1234124886a804b) (w 0xfe07e88748077 0xa2020c69d187d 0x444384029970a 0x3342db86be8097)) (q (w 0x14e06a85c0809b 0x35c1ef80cf001d 0x136406a80e101ce 0x1512007c4bd0e56) (w 0x3a02bc72b09b2 0x3e40a80851be2 0xbe40cc80e100ad 0xcd467783450ff6)))) (q (q (q (w 0x3c40a8085097a 0x250a007c87710da 0x104c2af80a104b2 0x272c58c88c91746) (w 0x1b0c7b78b9f066a 0x3e00780578096 0x313a02cc0bf1b51 0x16e008846100ee)) (q (w 0x21da006c00d0109 0x2144e686150162 0xa6015802880bb 0x21ca006c00d00ba) (w 0x1a2c30d85a3091e 0x14dc04980db0146 0x296c4348055105a 0x21dc39580fb10d6))) (q (q (w 0x12c0428a9705f2 0x12c007800d0022 0x3ec014886a801b 0x21454b82f910ee) (w 0x15c006804b001e 0x123437a400d90da 0xf2007c875001a 0x212014c0110072)) (q (w 0x21a2015c00f018a 0x484152886b15fa 0x134263806d019a 0x3c015872d0b6e) (w 0x2c6a015c085001a 0xe6042800f00d2 0x131c01c80df1029 0xf6042800f0e5a)))))) (q (q (q (q (w 0x46428c80591059 0x1a426a8afd1c62 0x21dc40a886b10e6 0xf401c88690bd6) (w 0x34246804b010a 0x1bea01cc00f000e 0x82c694852f00a2 0x2c6c15a868b0d1e)) (q (w 0x214007872d001a 0xe4015800d053a 0xf401d800c807b 0x26240438ce08077) (w 0x29c1ec801507f6 0x112c308803b0dbe 0x34246870109a2 0x214007872d000e))) (q (q (w 0xeaa00ac011007a 0x21ac434887314b6 0x1c006803d002a 0x4401c802b001e) (w 0x3e01986b4801b 0x31c0448591005d 0x2cc00784c50896 0x131430a844b0172)) (q (w 0x22404f400f8022 0x90c45f401581aa 0x304015c00d10da 0xce43b8037001a) (w 0x35405280e70081 0x3fc06040378022 0xe60068033003a 0x1c341ef80971369)))) (q (w 0x3b438e89a701c6 0x173c2d586a90002 0xe40068011117e 0x21dc019801d0492) (w 0x1801a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644014183),(1,17114497145),(2,139102516093015),(3,2040039),(4,9408852906269581377696),(5,10201784453),(6,127),(7,76170628629932041202507816),(8,229),(9,1148541614333042833),(10,7859218286896838025256),(11,8120885333),(12,631425590922509368911141142732),(13,8523355129940049723432),(14,136353669955668),(15,17114521721),(16,37782141803615761232764934),(17,8389402653),(18,9335174014715659091992),(19,14295408774),(20,828760197904236585),(21,1139547059461750870),(23,8117526773515532050472),(24,17114792148),(26,1013428677710069917),(27,65289853472988665539100712),(31,16644751484),(33,55531914272813),(34,117110337732755),(35,14295474325),(36,123708547711060),(37,100),(39,109957673050137),(41,1013427024684064808),(44,8302007711854417354902),(45,74357129233564152593186968),(48,631425590885588850918009536552),(49,10268876884),(51,1121512867863625752),(52,16711622680),(53,972894631594852505),(58,1148555906038071444),(60,110510717607976),(61,1026874047126118425),(63,887312493034242182),(65,84122371432488),(68,110511187370024),(69,140754200223897),(70,8117526774615044055174),(72,140204712927447),(74,68725986893865),(77,38085775467805539186581529),(84,1148541614803321047),(87,140204444491929),(89,1013427027905683609),(92,123709756711065),(94,16711622809),(96,8456708182),(99,14295441557),(100,9445854480804768587924),(102,16711622696),(105,14361501719),(106,12416393256),(110,140204444418201),(116,1013427027636887685),(139,68916741670850387210453124),(146,311992023466418580665611681865),(160,6510272597),(178,56631359103001),(181,1148544912062988454),(199,9664184361),(238,140202833731774),(246,10847149437785721061416),(252,91820295004200),(254,334877398289169072139333130663805001957524),(256,986407079945412756),(273,1564845),(291,1153049061915877565),(292,14362312789),(296,56631627030535),(297,1121520017173307552),(303,797231701709414441),(324,11879456808),(325,77380661335269082463379663),(342,9408852908468940243148),(363,8389402715),(365,563003285574320153),(368,56631627317295),(455,7969952819276588228761),(459,1148544912062472232),(551,140204444155944),(640,8388976681),(736,1013427026496037017),(766,15638257704),(769,128108608430120),(778,15638011944),(823,1148554807667523737),(858,7969930299079226761256),(889,900803494196871191),(891,633902377621617325143594959038),(894,127007486189734),(950,1148541614467752086),(953,216057927548972),(957,222105241501740),(967,1153061709118496958),(999,9408979012007151444116),(1000,6913040431),(1001,140203236532443),(1071,563003284634443793),(1135,1153061708313116883),(1151,977347095474798616),(1161,977365238222061640),(1173,119307279958088),(1180,1013427027905683604),(1186,1139547611432919241),(1195,15101280465),(1198,121510330744989),(1205,140204444410057),(1217,1148554809278390456),(1220,77380550686333686760734917),(1251,8389001245),(1262,6510207049),(1286,972895731307806868),(1301,5838675976),(1341,3726625148994528288793),(1346,9408852906269715611783),(1362,4026867729),(1372,1153052362061488304),(1406,463918596079820822),(1423,16912711741),(1443,222657480679500),(1454,46731190542344),(1501,3320778767723590647824),(1535,1024059),(1570,68725986926609),(1576,9408974512256620175567),(1585,563005485335814217),(1605,53332622778385),(1619,6510313559),(1627,6510272592),(1683,140204444418249),(1738,9150634525732254580777),(1739,70126220906302428560302216),(1789,136351858229289),(1799,140204444393673),(1816,454914145738465353),(1855,6510329933),(1858,977398225181523992),(1945,29319771904421380357455889),(1969,47831507476487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x21d4019c00d0181 0x5e41c8807e8073 0x10e401786b507a2 0x54044820107be) (w 0x11c06a84cd071e 0xb5c09240158c2a 0x21a4631800d13ba 0x16942e0886f002a)) (q (w 0xe400b801d0002 0x3440a80d50096 0x1dac5a381ec802b 0x1dcc3bd837f18c6) (w 0xd2c5ff88690086 0x8c437800f0fa2 0x35400a882d163e 0x436f85a5102a))) (q (q (w 0xe40258017003a 0x804156400f801a 0x26c43484c51272 0x34298804710f2) (w 0x8200ac16510de 0x271c17082510086 0x3c00a882d163e 0x1b7c2d28017003a)) (q (w 0x3401c804b0002 0x3443c400190ea 0x1bf44ae808c801f 0x119402281f902d6) (w 0xc00d839700f2 0x329a00ac81501aa 0x112c6cb402f8a26 0x21bc05980b907be)))) (q (q (q (w 0x22400a882d005e 0x21cc40a892b0c06 0x21dc23680010752 0x3c0018033000a) (w 0x1fec041801a802b 0x21bc06a85531916 0x2054434882d00a6 0xc019800110e6)) (q (w 0x19d200dc015001e 0x186c2fe86450512 0x162437787fb084e 0xbe187851310be) (w 0x17f44ab82470f1d 0x132405c80370e4a 0x18c03a802f10de 0x21cc40a886901aa))) (q (q (w 0x21dc00a801b02ce 0x11b40008033000a 0x21ba00ac00f0006 0x14098806105b6) (w 0x21cc01f83a90006 0x3c019801f0002 0x26240fe401b802a 0x1f4c4ab8c510a62)) (q (w 0x1914027886f0e4a 0x1a9c002801f0bfa 0x20b40088003008e 0x443980150066) (w 0x6200ac01b001e 0x1c943e989571572 0x9bc00885fd0c8a 0x5401789c710de))))) (q (q (q (q (w 0x6c439803f10d2 0xc00f8033000a 0x643a8001001e 0x4066844f001d) (w 0x123400f802a8003 0x1a844a280248007 0xc01f401590ee 0xe43b800f002a)) (q (w 0x206443d80670cdd 0x3cca00ac00d003a 0xbfc6228cb705ae 0x3042808001154a) (w 0x2eea00cc001001a 0x154c65b82d71cfe 0xe3c1ef84030032 0x18c011882d0402))) (q (q (w 0x30440a88691256 0x54001886f10ea 0x205a001c00d001e 0x1abc47f8d2701ba) (w 0x1092001c00f0006 0x18e41de867704be 0x314446f822300d6 0x1c9400981dd0c96)) (q (w 0x2cc1ef85710896 0x1f3c00880010172 0x15fc4898869018e 0xa2001c00f0006) (w 0xd40748dfb0d3a 0x6600084c5008e 0x225a001c0031029 0xe0068003002a)))) (q (q (q (w 0x1ec35782db007d 0xc0088001003e 0x21d200ac86f001e 0x21a400a800f1c1e) (w 0x271c1388020802b 0x3d8c43b8501105a 0x4c400c8049000a 0x383c43a80011c1e)) (q (w 0x21a400a800f0006 0x25443b400390d6 0x44378033000a 0x133c06e40158006) (w 0x3c00a881510ea 0x194515807a802b 0x21bc00080110006 0x365200ac86b002a))) (q (q (w 0x3144016800b0192 0x45c1ef8a0d0516 0x2a142968521004e 0x11843b680910152) (w 0x1c94019886d1d0a 0x2062005c0110002 0x66006801d015e 0x65458f8aa50ff5)) (q (w 0x132400989570012 0x205400080050172 0x21d2002c3a90016 0x640028815015e) (w 0x1600a8003001e 0x12c42b786a900b5 0x2406981388013 0x403281310752)))))) (q (q (q (w 0x3c002800310d6 0x162368003802a 0xc00680170181 0x14018800d117e) (w 0x260a08002800b 0x22c40a807b10dd 0x44000848d0e42 0x63a005c00f000a)) (q (w 0x1945ae882d032e 0x94c4c1806910d2 0x1c4b586f70656 0xc25d87230ade) (w 0x14007800b0002 0x21bc004886c8017 0x134469340098016 0x46005886c801f))) (q (q (w 0x46428c8059107d 0x2f44348afd1c62 0x2c12480af09aa 0xc0068009000a) (w 0x2400780048017 0x2052004c00d10f2 0x4402580090016 0x12c1bf8a7a801b)) (q (w 0xc0008011001a 0x12c004800b0de6 0x2443440018022 0xc008800115fa) (w 0x2800710e6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h52 h56 h58 h59 h64 h79 h91 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u15 := (R (R (R Z3965 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1024,Z1957,Z2682⟩,⟨⟨Z183,Z4106,Z183,Z183⟩,(R u120 Z1215 120),Z2161,(R u57 Z2925 57)⟩,⟨Z495,Z1507,Z2333,Z3211⟩,⟨Z719,Z1774,Z2437,Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3933,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z363,Z4131,Z363,Z363⟩,Z1293,Z2213,(R u121 Z3026 121)⟩,⟨(R u15 Z519 15),Z1544,Z2356,(R u120 Z3295 120)⟩,⟨Z896,(R Z1813 u97 97),Z2487,Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4017,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),Z2048,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u65 Z434 65),Z4167,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1331,Z2258,Z3105⟩,⟨Z602,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2377,Z3351⟩,⟨(R Z930 u81 81),Z1849,Z2583,Z3742⟩⟩,⟨⟨⟨Z159,Z4043,Z159,Z159⟩,(R u85 Z1159 85),(R u121 Z2093 121),(R u120 Z2893 120)⟩,⟨Z472,(R u21 Z1456 21),Z2275,Z3166⟩,⟨Z654,(R Z1737 u33 33),Z2399,Z3491⟩,⟨Z989,Z1905,Z2636,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3915,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1030,(R u37 Z1961 37),(R u120 Z2686 120)⟩,⟨⟨Z187,Z4113,Z187,Z187⟩,(R u120 Z1227 120),(R Z2168 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z499,(R u32 Z1513 32),Z2340,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z736 15),(R Z1787 u33 33),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3560⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,Z2016,(R u120 Z2792 120)⟩,⟨⟨Z400,Z4138,Z400,Z400⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2219,(R u121 Z3037 121)⟩,⟨Z542,(R Z1550 u96 96),Z2362,Z3302⟩,⟨Z901,Z1818,(R u121 Z2516 121),Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4025,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,(R u120 Z2053 120),(R u120 Z2839 120)⟩,⟨(R u65 Z443 65),(R Z1339 u122 122),Z2262,(R u57 Z3117 57)⟩,⟨Z612,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2383,Z3385⟩,⟨Z942,Z1866,(R Z2591 u122 122),Z3747⟩⟩,⟨⟨⟨Z163,(R (R Z4053 u27 27) u91 91),Z163,Z163⟩,(R u85 Z1169 85),(R u121 Z2106 121),(R u120 Z2900 120)⟩,⟨Z476,(R u85 Z1475 85),(R u37 Z2287 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z677,Z1752,Z2409,Z3498⟩,⟨Z1001,(R u37 Z1910 37),Z2643,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3922,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R u37 Z1971 37),(R u120 Z2690 120)⟩,⟨⟨Z293,Z4117,Z293,Z293⟩,(R u57 Z1245 57),Z2188,(R u121 Z2938 121)⟩,⟨Z503,Z1518,Z2344,Z3259⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1798,Z2477,Z3602⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3950,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),Z2029,Z2796⟩,⟨⟨Z405,Z4145,Z405,Z405⟩,Z1315,Z2250,Z3088⟩,⟨Z565,(R u32 (R u15 Z1561 15) 32),Z2368,Z3318⟩,⟨(R Z908 u17 17),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2548,Z3666⟩⟩,⟨⟨⟨Z146,Z4032,Z146,Z146⟩,(R u21 Z1133 21),(R u120 Z2057 120),Z2849⟩,⟨Z459,Z1436,Z2266,(R u121 Z3132 121)⟩,⟨Z616,Z1724,Z2388,Z3413⟩,⟨(R (R Z962 u17 17) u27 27),Z1870,Z2606,Z3773⟩⟩,⟨⟨⟨Z173,(R (R Z4057 u27 27) u91 91),Z173,Z173⟩,(R u32 Z1187 32),Z2135,(R u120 Z2906 120)⟩,⟨Z480,(R u85 Z1484 85),(R u101 Z2310 101),Z3193⟩,⟨Z698,Z1758,Z2416,Z3506⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1914 37),(R u120 Z2674 120),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3929,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),(R u101 Z1987 101),Z2697⟩,⟨⟨(R Z323 u5 5),Z4124,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨Z512,Z1532,Z2348,Z3263⟩,⟨Z821,Z1808,Z2483,Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3954,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u120 Z2043 120),(R Z2804 u117 117)⟩,⟨⟨(R u1 Z415 1),Z4152,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1320,Z2254,(R Z3100 u122 122)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u15 Z1573 15),Z2372,Z3323⟩,⟨Z924,Z1845,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨Z152,Z4039,Z152,Z152⟩,(R u21 Z1144 21),(R u57 Z2070 57),(R u120 Z2886 120)⟩,⟨Z466,(R (R Z1445 u91 91) u96 96),Z2270,(R u121 Z3144 121)⟩,⟨(R u15 Z622 15),Z1729,(R u15 Z2392 15),Z3420⟩,⟨Z981,(R u101 Z1889 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨Z177,(R (R Z4064 u27 27) u91 91),Z177,Z177⟩,Z1194,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2910 120)⟩,⟨Z488,Z1500,Z2325,(R Z3206 u122 122)⟩,⟨Z713,Z1765,(R Z2430 u79 79),Z3522⟩,⟨Z1018,(R u101 Z1936 101),(R u120 Z2678 120),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3909,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1026,Z1958,Z2683⟩,⟨⟨Z184,Z4107,Z184,Z184⟩,(R u120 Z1218 120),(R Z2164 u122 122),(R u57 Z2926 57)⟩,⟨Z496,Z1510,Z2335,Z3231⟩,⟨Z720,Z1775,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3937,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),(R u101 Z1999 101),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4132,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,Z1294,Z2215,(R u121 Z3027 121)⟩,⟨Z521,Z1545,Z2358,Z3296⟩,⟨Z897,(R Z1814 u97 97),Z2488,Z3644⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4018 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1109 85),(R u120 Z2049 120),(R (R Z2830 u53 53) u56 56)⟩,⟨(R u65 Z437 65),(R Z1336 u122 122),Z2259,(R u57 Z3106 57)⟩,⟨Z603,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2379,Z3352⟩,⟨(R Z932 u81 81),Z1851,Z2586,Z3743⟩⟩,⟨⟨⟨Z160,Z4047,Z160,Z160⟩,(R u85 Z1166 85),(R u121 Z2096 121),(R u120 Z2897 120)⟩,⟨Z473,(R u21 Z1458 21),(R u37 Z2278 37),Z3168⟩,⟨(R (R Z665 u69 69) u79 79),Z1749,(R u15 Z2400 15),Z3493⟩,⟨Z990,(R u37 Z1906 37),Z2639,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3916,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1032,(R u37 Z1962 37),Z2687⟩,⟨⟨Z188,Z4114,Z188,Z188⟩,(R Z1229 u96 96),(R Z2169 u122 122),(R u121 Z2935 121)⟩,⟨Z500,(R u32 Z1514 32),Z2341,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z743 15),(R Z1788 u33 33),Z2465,Z3598⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3944,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),Z2020,(R u120 Z2793 120)⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2220,(R u121 Z3039 121)⟩,⟨Z547,Z1553,Z2365,(R u120 Z3304 120)⟩,⟨Z903,Z1819,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4026,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u120 Z2054 120),(R u120 Z2840 120)⟩,⟨(R u65 Z446 65),(R Z1340 u122 122),Z2263,(R u57 Z3118 57)⟩,⟨Z613,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2385,Z3388⟩,⟨Z943,Z1867,(R Z2592 u122 122),Z3749⟩⟩,⟨⟨⟨Z164,(R (R Z4054 u27 27) u91 91),Z164,Z164⟩,(R u85 Z1170 85),(R u121 Z2109 121),(R u120 Z2901 120)⟩,⟨Z477,(R u85 Z1478 85),(R u37 Z2290 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z678,Z1753,Z2411,Z3500⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1911 37),Z2644,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3923,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1039,(R u37 Z1972 37),(R u120 Z2691 120)⟩,⟨⟨(R Z296 u69 69),Z4121,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1254 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨Z504,Z1519,Z2345,Z3260⟩,⟨Z814,Z1799,Z2479,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3951,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R Z2034 u56 56),Z2797⟩,⟨⟨(R u1 Z408 1),Z4146,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1316,Z2251,Z3096⟩,⟨Z567,(R u32 Z1562 32),Z2369,Z3319⟩,⟨Z920,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2551,Z3668⟩⟩,⟨⟨⟨Z149,Z4033,Z149,Z149⟩,(R u21 Z1140 21),Z2059,Z2850⟩,⟨Z460,Z1440,Z2267,(R u121 Z3137 121)⟩,⟨Z617,Z1726,(R u15 Z2389 15),Z3415⟩,⟨Z968,(R u37 Z1873 37),Z2610,Z3774⟩⟩,⟨⟨⟨Z174,(R (R Z4058 u27 27) u91 91),Z174,Z174⟩,Z1188,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2907 120)⟩,⟨Z481,(R u85 Z1487 85),(R u101 Z2313 101),Z3200⟩,⟨Z700,(R Z1760 u97 97),Z2420,Z3517⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1932 101),Z2675,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3930,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1046 21),(R u101 Z1995 101),Z2753⟩,⟨⟨Z333,Z4125,Z333,Z333⟩,(R u121 Z1280 121),Z2198,(R u121 Z2943 121)⟩,⟨(R u15 Z513 15),Z1533,Z2349,Z3291⟩,⟨(R (R Z824 u79 79) u96 96),Z1809,Z2484,Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3958,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u120 Z2045 120),Z2806⟩,⟨⟨(R u1 Z420 1),Z4153,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1325,Z2255,(R Z3101 u122 122)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2373,Z3325⟩,⟨Z925,Z1846,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3691⟩⟩,⟨⟨⟨Z155,Z4040,Z155,Z155⟩,(R u85 Z1156 85),(R u57 Z2074 57),(R u120 Z2887 120)⟩,⟨Z469,(R u21 Z1449 21),Z2271,(R u121 Z3150 121)⟩,⟨(R Z643 u5 5),Z1732,Z2394,Z3447⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1891 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨Z178,Z4103,Z178,Z178⟩,(R u32 Z1196 32),Z2152,(R u120 Z2911 120)⟩,⟨Z489,(R u32 Z1501 32),Z2329,(R Z3207 u122 122)⟩,⟨Z714,Z1770,(R Z2432 u79 79),Z3524⟩,⟨Z1020,(R u101 Z1937 101),(R u120 Z2679 120),(R (R Z3902 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3910,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1027,(R u37 Z1959 37),(R u120 Z2684 120)⟩,⟨⟨Z185,Z4111,Z185,Z185⟩,(R u120 Z1221 120),(R Z2166 u122 122),(R u57 Z2927 57)⟩,⟨Z497,(R u32 Z1511 32),Z2336,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z722,Z1782,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3551⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3938,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),Z2009,(R u120 Z2790 120)⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4133,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,Z1296,Z2217,(R u121 Z3028 121)⟩,⟨(R u15 Z525 15),Z1546,Z2359,(R u120 Z3298 120)⟩,⟨Z898,(R Z1815 u97 97),(R u57 Z2490 57),Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4022,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R u120 Z2051 120),(R u120 Z2837 120)⟩,⟨(R u65 Z440 65),(R Z1337 u122 122),Z2260,(R u57 Z3111 57)⟩,⟨Z604,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2380,Z3353⟩,⟨(R Z934 u81 81),Z1855,(R Z2588 u122 122),Z3745⟩⟩,⟨⟨⟨Z161,Z4048,Z161,Z161⟩,(R u85 Z1167 85),(R u121 Z2100 121),(R u120 Z2898 120)⟩,⟨Z474,(R u21 Z1462 21),(R u37 Z2284 37),Z3178⟩,⟨(R (R Z670 u69 69) u79 79),Z1750,(R u15 Z2401 15),Z3495⟩,⟨Z992,(R u37 Z1907 37),Z2641,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3917,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1036,(R u37 Z1969 37),Z2688⟩,⟨⟨Z284,Z4115,Z284,Z284⟩,Z1235,Z2170,(R u121 Z2936 121)⟩,⟨Z501,(R u32 Z1515 32),Z2342,Z3257⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1796,Z2470,Z3599⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3945 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),Z2022,(R u120 Z2794 120)⟩,⟨⟨Z402,Z4140,Z402,Z402⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2221,(R Z3050 u91 91)⟩,⟨(R (R Z559 u79 79) u91 91),(R u32 (R u15 Z1556 15) 32),Z2366,(R u120 Z3307 120)⟩,⟨(R Z904 u17 17),Z1822,Z2541,Z3663⟩⟩,⟨⟨⟨Z139,Z4027,Z139,Z139⟩,(R u21 Z1130 21),Z2055,(R u120 Z2841 120)⟩,⟨(R u65 Z447 65),Z1434,Z2264,(R u57 Z3124 57)⟩,⟨Z614,Z1712,(R u15 Z2386 15),Z3390⟩,⟨Z946,Z1868,(R Z2593 u122 122),Z3756⟩⟩,⟨⟨⟨Z165,(R (R Z4055 u27 27) u91 91),Z165,Z165⟩,Z1180,Z2117,(R u120 Z2903 120)⟩,⟨Z478,(R u85 Z1481 85),(R Z2299 u173 173),(R (R Z3183 u58 58) u190 190)⟩,⟨Z689,Z1754,Z2413,Z3501⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1912 37),Z2645,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3924 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1040,(R u101 Z1985 101),(R u120 Z2692 120)⟩,⟨⟨(R Z298 u69 69),Z4122,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1256 u17 17) u27 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨Z505,Z1520,Z2346,Z3261⟩,⟨Z816,Z1800,Z2481,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3952,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R Z2035 u56 56),Z2798⟩,⟨⟨(R u1 Z411 1),Z4147,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1317,Z2252,Z3097⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u32 (R u15 Z1563 15) 32),Z2370,Z3321⟩,⟨Z922,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2560,Z3670⟩⟩,⟨⟨⟨Z150,(R (R Z4034 u27 27) u91 91),Z150,Z150⟩,(R u21 Z1141 21),Z2064,Z2851⟩,⟨Z462,(R (R Z1441 u91 91) u96 96),Z2268,(R u121 Z3138 121)⟩,⟨(R u15 Z619 15),Z1727,Z2390,Z3417⟩,⟨Z969,(R u37 Z1879 37),Z2613,Z3810⟩⟩,⟨⟨⟨Z175,(R (R Z4062 u27 27) u91 91),Z175,Z175⟩,(R u32 Z1190 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2908 120)⟩,⟨Z484,(R u85 Z1488 85),(R u101 Z2316 101),Z3204⟩,⟨Z709,(R Z1761 u97 97),Z2425,Z3519⟩,⟨Z1016,(R u101 Z1933 101),Z2676,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3931,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1050 21),(R u101 Z1996 101),Z2770⟩,⟨⟨Z336,Z4126,Z336,Z336⟩,(R (R Z1282 u81 81) u91 91),Z2201,(R u121 Z2944 121)⟩,⟨Z516,Z1536,Z2353,(R u120 Z3292 120)⟩,⟨Z883,Z1810,Z2485,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3959,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),Z2046,Z2823⟩,⟨⟨(R u1 Z421 1),Z4165,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1326,Z2256,(R Z3102 u122 122)⟩,⟨Z597,(R (R (R Z1602 u79 79) u91 91) u96 96),Z2374,Z3327⟩,⟨Z927,Z1847,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3694⟩⟩,⟨⟨⟨Z156,Z4041,Z156,Z156⟩,(R u85 Z1157 85),(R u57 Z2076 57),(R u120 Z2888 120)⟩,⟨Z470,(R u21 Z1452 21),Z2272,(R Z3155 u117 117)⟩,⟨Z650,(R Z1734 u33 33),(R u15 Z2395 15),Z3449⟩,⟨(R (R Z986 u81 81) u91 91),(R u101 Z1895 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨Z181,Z4104,Z181,Z181⟩,(R u32 Z1199 32),Z2154,(R u57 Z2923 57)⟩,⟨Z491,(R u32 Z1503 32),Z2330,(R Z3209 u122 122)⟩,⟨Z717,Z1771,(R Z2434 u79 79),Z3525⟩,⟨Z1021,(R u101 Z1938 101),(R u120 Z2680 120),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3911,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1029,(R u37 Z1960 37),(R u120 Z2685 120)⟩,⟨⟨Z186,Z4112,Z186,Z186⟩,(R u120 Z1224 120),(R Z2167 u122 122),(R u57 Z2928 57)⟩,⟨Z498,(R u32 Z1512 32),Z2339,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z723,Z1785,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3557⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3939,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2011,(R u120 Z2791 120)⟩,⟨⟨Z396,Z4134,Z396,Z396⟩,Z1305,Z2218,(R u121 Z3036 121)⟩,⟨(R u15 Z530 15),(R Z1547 u96 96),Z2361,(R u120 Z3301 120)⟩,⟨Z899,(R Z1817 u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4024,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),Z2052,(R u120 Z2838 120)⟩,⟨(R u65 Z441 65),(R Z1338 u122 122),Z2261,(R u57 Z3112 57)⟩,⟨Z606,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2382,Z3359⟩,⟨Z936,Z1865,(R Z2589 u122 122),Z3746⟩⟩,⟨⟨⟨Z162,Z4049,Z162,Z162⟩,(R u85 Z1168 85),(R u121 Z2102 121),(R u120 Z2899 120)⟩,⟨Z475,(R Z1470 u157 157),(R u37 Z2285 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z671,Z1751,(R u15 Z2402 15),Z3496⟩,⟨Z995,(R u37 Z1908 37),Z2642,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3918,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1037,(R u37 Z1970 37),Z2689⟩,⟨⟨Z288,Z4116,Z288,Z288⟩,(R u57 Z1242 57),Z2181,(R u121 Z2937 121)⟩,⟨Z502,(R u32 Z1516 32),Z2343,Z3258⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1797,Z2476,Z3601⟩⟩,⟨⟨⟨Z88,Z3949,Z88,Z88⟩,(R u21 Z1080 21),Z2026,(R u120 Z2795 120)⟩,⟨⟨Z403,Z4141,Z403,Z403⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2222,Z3052⟩,⟨(R (R Z564 u79 79) u91 91),(R u32 Z1557 32),Z2367,Z3317⟩,⟨(R Z906 u17 17),Z1825,Z2547,Z3665⟩⟩,⟨⟨⟨Z141,Z4031,Z141,Z141⟩,(R u21 Z1131 21),(R u120 Z2056 120),(R u120 Z2842 120)⟩,⟨Z455,Z1435,Z2265,(R Z3129 u53 53)⟩,⟨Z615,Z1723,Z2387,Z3412⟩,⟨(R (R Z957 u17 17) u27 27),Z1869,Z2594,Z3765⟩⟩,⟨⟨⟨Z172,(R (R Z4056 u27 27) u91 91),Z172,Z172⟩,Z1182,Z2124,(R u120 Z2905 120)⟩,⟨Z479,(R u85 Z1482 85),(R u101 Z2304 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z692 u16 16) u142 142),Z1755,Z2414,Z3505⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1913 37),Z2646,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3928,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1041,(R u101 Z1986 101),Z2693⟩,⟨⟨(R u15 Z308 15),Z4123,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨Z506,Z1525,Z2347,Z3262⟩,⟨Z818,Z1801,Z2482,Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3953,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1102 u150 150),Z2042,Z2799⟩,⟨⟨(R u1 Z414 1),Z4151,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1319,Z2253,(R Z3099 u122 122)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u15 Z1569 15),Z2371,Z3322⟩,⟨Z923,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨Z151,Z4038,Z151,Z151⟩,(R u21 Z1142 21),(R u57 Z2067 57),(R Z2858 u117 117)⟩,⟨Z463,(R (R Z1442 u91 91) u96 96),Z2269,(R u121 Z3143 121)⟩,⟨(R u15 Z621 15),Z1728,(R u15 Z2391 15),Z3418⟩,⟨Z972,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3811⟩⟩,⟨⟨⟨Z176,(R (R Z4063 u27 27) u91 91),Z176,Z176⟩,(R u32 Z1193 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2909 120)⟩,⟨Z486,(R u85 Z1493 85),(R u101 Z2322 101),(R Z3205 u122 122)⟩,⟨Z711,(R Z1763 u97 97),Z2429,Z3521⟩,⟨Z1017,(R u101 Z1934 101),Z2677,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3932,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1997 101),Z2771⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,Z1288,Z2205,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u15 Z517 15),Z1543,Z2354,Z3293⟩,⟨Z894,Z1811,Z2486,Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3960,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u120 Z2047 120),Z2824⟩,⟨⟨(R Z429 u137 137),Z4166,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1328,Z2257,(R Z3104 u122 122)⟩,⟨Z599,(R u32 Z1608 32),Z2375,Z3328⟩,⟨Z929,Z1848,Z2579,Z3696⟩⟩,⟨⟨⟨Z158,Z4042,Z158,Z158⟩,(R u85 Z1158 85),(R u57 Z2080 57),(R u120 Z2890 120)⟩,⟨Z471,(R u21 Z1455 21),Z2274,Z3158⟩,⟨Z651,(R Z1735 u33 33),(R u15 Z2398 15),Z3488⟩,⟨(R (R Z988 u81 81) u91 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2630,Z3820⟩⟩,⟨⟨⟨Z182,Z4105,Z182,Z182⟩,(R Z1205 u56 56),Z2158,(R u57 Z2924 57)⟩,⟨Z492,(R u32 Z1504 32),Z2332,(R Z3210 u122 122)⟩,⟨Z718,Z1773,Z2435,Z3545⟩,⟨Z1023,(R u101 Z1939 101),Z2681,Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
