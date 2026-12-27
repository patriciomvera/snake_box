import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2642319 : Store4 := (node (node (node (node (node (lf 155653) (lf 1720444884832075870) (lf 155653) (lf 155653)) (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 139100906021045) (lf 1597512) (lf 139100906021045) (lf 139100906021045)) (lf 123709622493337)) (node (node (lf 1122313) (lf 3326231) (lf 1122313) (lf 1122313)) (node (lf 123705863905425) (lf 3408255) (lf 123705863905425) (lf 123705863905425)) (node (lf 680003) (lf 983112) (lf 680003) (lf 680003)) (lf 69825498701915)) (node (node (lf 29139004465171) (lf 3375425) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433647) (lf 12080021534) (lf 1433647) (lf 1433647)) (node (lf 4899512329) (lf 15033368672) (lf 4899512329) (lf 4899512329)) (lf 15369535652)) (node (node (lf 117110136316053) (lf 3375445) (lf 117110136316053) (lf 117110136316053)) (node (lf 103366442524820) (lf 835619) (lf 103366442524820) (lf 103366442524820)) (lf 100949364644900102929432590) (lf 1957999))) (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 17044376608787) (lf 3424633) (lf 17044376608787) (lf 17044376608787)) (node (lf 139100905906333) (lf 15033983072) (lf 139100905906333) (lf 139100905906333)) (lf 53332555817045)) (node (node (lf 92919001325703) (lf 3244315) (lf 92919001325703) (lf 92919001325703)) (node (lf 125906229436549) (lf 9664659472) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 14227914836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 69825498701903)) (node (node (lf 29138736029701) (lf 3522881) (lf 29138736029701) (lf 29138736029701)) (node (lf 7449468943) (lf 704542) (lf 7449468943) (lf 7449468943)) (node (lf 1794243) (lf 983142) (lf 1794243) (lf 1794243)) (lf 6913040457)) (node (node (lf 1237015) (lf 3408215) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 16912769148) (lf 12416622761) (lf 12416622761)) (lf 6107619411) (lf 1007667))) (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10478164998020038606868) (lf 3187075) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 1597560) (lf 8523341855) (lf 8523341855)) (lf 53332555767885)) (node (node (lf 25840603766799) (lf 3522847) (lf 25840603766799) (lf 25840603766799)) (node (lf 828755251310133384) (lf 10940022812) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1026937276495052932) (lf 138552693194836) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69825364418591)) (node (node (lf 46732801122309) (lf 3227975) (lf 46732801122309) (lf 46732801122309)) (node (lf 3288702993) (lf 1032222) (lf 3288702993) (lf 3288702993)) (node (lf 15906480325) (lf 1925240) (lf 15906480325) (lf 15906480325)) (lf 8121000009)) (node (node (lf 47830836371463) (lf 3178845) (lf 47830836371463) (lf 47830836371463)) (node (lf 94905178124558541550665754) (lf 11274993704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1531270608053633044) (lf 8523833435))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (node (lf 10551960982613777399822) (lf 3416479) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 21475344432) (lf 15033172040) (lf 21475344432) (lf 21475344432)) (lf 105181121517887267174711324)) (node (node (lf 10134659219) (lf 3522869) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430754) (lf 10469687324) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 56630687948871) (lf 983126) (lf 56630687948871) (lf 56630687948871)) (lf 193520556818512)) (node (node (lf 117110136283283) (lf 3260747) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387141674136125476) (lf 14228414548) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 5436465167) (lf 1007723)) (node (node (lf 153933305790484) (lf 3408225) (lf 153933305790484) (lf 153933305790484)) (node (lf 4094074925) (lf 123157382692916) (lf 4094074925) (lf 4094074925)) (lf 1540282755446358086) (lf 1711436586065559612)))) (node (node (node (node (lf 9518817198302440767492) (lf 1720444884831944766) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7969822190145161576584) (lf 3252619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 139100906021021) (lf 14227767363) (lf 139100906021021) (lf 139100906021021)) (lf 15034163412)) (node (node (lf 40133852209159) (lf 3375385) (lf 40133852209159) (lf 40133852209159)) (node (lf 1351843) (lf 3441023) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 16912449608) (lf 1614019) (lf 1614019)) (lf 53332690001999)) (node (node (lf 46732801122323) (lf 3408193) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 1597470) (lf 4228259887) (lf 4228259887)) (node (lf 12175328519692063703106) (lf 15301656676) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 129757741613220)) (node (node (lf 99516339626117) (lf 3391829) (lf 99516339626117) (lf 99516339626117)) (node (lf 101167217803412) (lf 1335398) (lf 101167217803412) (lf 101167217803412)) (lf 1712209) (lf 69826438291535))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 32437673631771) (lf 3449251) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 15302418532) (lf 8523341883) (lf 8523341883)) (lf 68725987057755)) (node (node (lf 92919001325701) (lf 3326235) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745435815) (lf 116558433779736) (lf 11745435815) (lf 11745435815)) (node (lf 125908377247941) (lf 14227955796) (lf 125908377247941) (lf 125908377247941)) (lf 69825498701855)) (node (node (lf 46732801155093) (lf 3547567) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 15033171998) (lf 12819243183) (lf 12819243183)) (node (lf 1053962173398220994) (lf 16912449638) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8121016393)) (node (node (lf 47830433718291) (lf 3424599) (lf 47830433718291) (lf 47830433718291)) (node (lf 12416622745) (lf 1335422) (lf 12416622745) (lf 12416622745)) (lf 1744981) (lf 679987))) (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 52228882915351) (lf 3219847) (lf 52228882915351) (lf 52228882915351)) (node (lf 11732696719070832476190) (lf 16913031292) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 53332555767837)) (node (node (lf 43432789811215) (lf 3244331) (lf 43432789811215) (lf 43432789811215)) (node (lf 828759099802173576) (lf 13087506460) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 47834058006599) (lf 14228111444) (lf 47834058006599) (lf 47834058006599)) (lf 69825364353055)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702697) (lf 12080930868) (lf 11879702697) (lf 11879702697)) (node (lf 5436465223) (lf 16912449656) (lf 5436465223) (lf 5436465223)) (lf 8120770601)) (node (node (lf 10256524826167014998022) (lf 3277149) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819341499) (lf 11275124776) (lf 12819341499) (lf 12819341499)) (lf 120960776315028) (lf 8523833403))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (node (lf 10551960982613777367054) (lf 3441021) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 21475328048) (lf 15301640264) (lf 21475328048) (lf 21475328048)) (lf 139103322218709)) (node (node (lf 84672462880915) (lf 3391803) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703013) (lf 10469818396) (lf 3288703013) (lf 3288703013)) (node (lf 98531217785703672605851654) (lf 16912449622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1876069)) (node (node (lf 99516339658901) (lf 3293515) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387141674136125460) (lf 1335382) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 7449731143) (lf 1941613)) (node (node (lf 153933305790472) (lf 3490145) (lf 153933305790472) (lf 153933305790472)) (node (lf 4094074909) (lf 12080431156) (lf 4094074909) (lf 4094074909)) (lf 1540282755446358038) (lf 140754468831452)))) (node (node (node (node (lf 1335429) (lf 1720444884026638398) (lf 1335429) (lf 1335429)) (node (lf 7969822190145161560200) (lf 3375481) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 139100905971885) (lf 14228676692) (lf 139100905971885) (lf 139100905971885)) (lf 6241869851)) (node (node (lf 40133852209157) (lf 3408153) (lf 40133852209157) (lf 40133852209157)) (node (lf 1351717) (lf 3506559) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1032264) (lf 1613893) (lf 1613893)) (lf 69825498701911)) (node (node (lf 29139004497941) (lf 3440961) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 589854) (lf 7449485359) (lf 7449485359)) (node (lf 1679555) (lf 15301804132) (lf 1679555) (lf 1679555)) (lf 7449927751)) (node (node (lf 117110136348821) (lf 3539285) (lf 117110136348821) (lf 117110136348821)) (node (lf 103366241058964) (lf 983075) (lf 103366241058964) (lf 103366241058964)) (lf 53331750412361) (lf 130857723101360))) (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 10404369013426366930962) (lf 3506553) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228243487) (lf 835651) (lf 4228243487) (lf 4228243487)) (lf 53332555816989)) (node (node (lf 92919001391241) (lf 3522845) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342766215) (lf 10201251864) (lf 11342766215) (lf 11342766215)) (node (lf 954875284410613892) (lf 15772319828) (lf 954875284410613892) (lf 954875284410613892)) (lf 69825364451415)) (node (node (lf 29139004465157) (lf 3178821) (lf 29139004465157) (lf 29139004465157)) (node (lf 1450033) (lf 835614) (lf 1450033) (lf 1450033)) (node (lf 6241787981) (lf 1032294) (lf 6241787981) (lf 6241787981)) (lf 8121016361)) (node (node (lf 47830836387863) (lf 3490135) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 98967321215016) (lf 12416524441) (lf 12416524441)) (lf 1531274456545771588) (lf 3080313))) (node (node (node (lf 4630814725) (lf 3326211) (lf 4630814725) (lf 4630814725)) (node (lf 10551960965571011592206) (lf 3375485) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 21475344444) (lf 14227767368) (lf 21475344444) (lf 21475344444)) (lf 68725718556701)) (node (node (lf 9961593105863934074886) (lf 3309867) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 828759099802157192) (lf 10469572636) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 56630687899719) (lf 835670) (lf 56630687899719) (lf 56630687899719)) (lf 1585320401457348688)) (node (node (lf 117108257235091) (lf 3162443) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686313) (lf 589859) (lf 11879686313) (lf 11879686313)) (node (lf 6376005711) (lf 1032312) (lf 6376005711) (lf 6376005711)) (lf 893035)) (node (node (lf 10268893331) (lf 3318163) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 11275272232) (lf 1548349) (lf 1548349)) (lf 118761551593620) (lf 2072701))) (node (node (node (lf 10134560903) (lf 3211535) (lf 10134560903) (lf 10134560903)) (node (lf 88521223381137) (lf 3359103) (lf 88521223381137) (lf 88521223381137)) (node (lf 565315) (lf 835656) (lf 565315) (lf 565315)) (lf 139103322218653)) (node (node (lf 1220629) (lf 3326271) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 10469965852) (lf 7315267629) (lf 7315267629)) (node (lf 4899528773) (lf 1032278) (lf 4899528773) (lf 4899528773)) (lf 15839568068)) (node (node (lf 99516071190661) (lf 3342667) (lf 99516071190661) (lf 99516071190661)) (node (lf 1387141674136010772) (lf 15033720928) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 5302181903) (lf 13429720636300764741676)) (node (node (lf 153933305774088) (lf 3514795) (lf 153933305774088) (lf 153933305774088)) (node (lf 8389107765) (lf 12080578612) (lf 8389107765) (lf 8389107765)) (lf 1540278906820018198) (lf 140754468700348)))) (node (node (node (node (lf 1597573) (lf 17249050849) (lf 1597573) (lf 1597573)) (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (node (lf 139100905971869) (lf 1597526) (lf 139100905971869) (lf 139100905971869)) (lf 1810525)) (node (node (lf 40133852274697) (lf 3522841) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229469349) (lf 3539327) (lf 125906229469349) (lf 125906229469349)) (node (lf 55531042054213) (lf 14227783764) (lf 55531042054213) (lf 55531042054213)) (lf 53332690001951)) (node (node (lf 46731190542357) (lf 3506497) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243471) (lf 14227767326) (lf 4228243471) (lf 4228243471)) (node (lf 1695939) (lf 1925222) (lf 1695939) (lf 1695939)) (lf 8121016421)) (node (node (lf 117110136283269) (lf 3359063) (lf 117110136283269) (lf 117110136283269)) (node (lf 104465954029718) (lf 1335416) (lf 104465954029718) (lf 104465954029718)) (lf 5839167571) (lf 1007699))) (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 51129237069845) (lf 3539321) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341871) (lf 983107) (lf 8523341871) (lf 8523341871)) (lf 68725718605853)) (node (node (lf 17043571204103) (lf 3359007) (lf 17043571204103) (lf 17043571204103)) (node (lf 828759099802173604) (lf 10201530392) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1026932878448541828) (lf 14228062292) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69825364418639)) (node (node (lf 46732801187861) (lf 3227973) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719377) (lf 983070) (lf 3288719377) (lf 3288719377)) (node (lf 6241755205) (lf 983147) (lf 6241755205) (lf 6241755205)) (lf 6912811049)) (node (node (lf 47830433718279) (lf 3539287) (lf 47830433718279) (lf 47830433718279)) (node (lf 101716973658265) (lf 11274879016) (lf 101716973658265) (lf 101716973658265)) (lf 1531274456545771540) (lf 8523849851))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1543577607) (lf 1543577607)) (node (lf 10551960982613777399830) (lf 3391869) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926021685296) (lf 704584) (lf 175926021685296) (lf 175926021685296)) (lf 68725718491165)) (node (node (lf 1543675923) (lf 3391797) (lf 1543675923) (lf 1543675923)) (node (lf 10994736881380318609442) (lf 116558702215196) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 47833655336967) (lf 1925206) (lf 47833655336967) (lf 47833655336967)) (lf 193520556818524)) (node (node (lf 99516339626131) (lf 3244363) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 1335368) (lf 3959857203) (lf 3959857203)) (lf 7449747535) (lf 909419)) (node (node (lf 10268893319) (lf 3375457) (lf 10268893319) (lf 10268893319)) (node (lf 4094124085) (lf 12080185396) (lf 4094124085) (lf 4094124085)) (lf 120960574849172) (lf 1711436586065690684))) (node (node (node (lf 11208302727) (lf 3211543) (lf 11208302727) (lf 11208302727)) (node (lf 123705863938201) (lf 3383707) (lf 123705863938201) (lf 123705863938201)) (node (lf 581699) (lf 1925192) (lf 581699) (lf 581699)) (lf 53332690034775)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 1335326) (lf 12685025453) (lf 12685025453)) (node (lf 5436416071) (lf 15033221216) (lf 5436416071) (lf 5436416071)) (lf 15839568036)) (node (node (lf 117108257235077) (lf 3359055) (lf 117108257235077) (lf 117108257235077)) (node (lf 103366442524836) (lf 15302156388) (lf 103366442524836) (lf 103366442524836)) (lf 7449731087) (lf 16980484325)) (node (node (lf 7969822190145161576596) (lf 3309933) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8389107741) (lf 589891) (lf 8389107741) (lf 8389107741)) (lf 1540282755446259734) (lf 139104060407996)))))
set_option maxRecDepth 65536 in
private def p2642319 : Prog := (q (q (q (q (q (q (q (q (w 0x80a1abc13502f1 0x59c0bd435983de 0xd760f3820286b7 0x88c10d826702fd) (w 0x69c03dc07b06bf 0xd8e0d3817e86c3 0xa5a1b2c29f04cd 0xd9411142978532)) (q (w 0x5ea1b4c17b06cf 0x59c0b7436b83d6 0xdbe14f829c86db 0x6c40fc8203052a) (w 0x11406d429583de 0xd8a1b8c1eb01f6 0xa7c130436380da 0xa64121437384ce))) (q (q (w 0xdd614f82768487 0xde60dc8377853a 0x9e4131c29904c5 0xdee0ef81bc84f3) (w 0x9ea1bac37504cd 0x90c11b427b84fa 0x5e40f382008487 0xdfe14f824086fb)) (q (w 0x44a10fc21f00e5 0x44e0f480d70402 0x50c11a827504b5 0x57c1be4381816e) (w 0xa64143415d82ba 0xbb20afc1ed046e 0x882176c0eb01da 0xa6411b4221842e)))) (q (q (q (w 0xb9c1888010846f 0x38608380e08623 0xa22083c37f0539 0xdf6122829d8516) (w 0x7b40b88263050d 0x7c4101437f82ce 0x7ae0f581708707 0x4211ac235016d)) (q (w 0xa6a15fc2bf0586 0xa2c135429b8516 0x83a145c2a304d7 0x8ce00182330506) (w 0x41608081050171 0x5e2161c28304ad 0x42405c4385834a 0xddc10141038206))) (q (q (w 0x42608881ab0372 0x9b210ac2170429 0x9dc0db421784fa 0x5e410dc2670436) (w 0x36c121811484cf 0x9b603683608487 0x5b2113c219044d 0x83c001416d824e)) (q (w 0x86411c420f8422 0x2de11980b68423 0x6fa10cc2570285 0x7a4101423383be) (w 0x82c10480028473 0x82e0c981b68413 0x7da12bc1110581 0xdd40dc427d81fa))))) (q (q (q (q (w 0x86c0bf42c182fe 0x444101421b834e 0x9ae135817886c3 0x5460e08151037d) (w 0xdb21b0c1b106c1 0x5f2023c047032a 0x59c09a836d06e6 0xbc01880b682fb)) (q (w 0x25c04d808b0112 0x7e414d8288805f 0x74c0e6831c8113 0x2de10a80028117) (w 0x38a0fcc1110529 0x92c12440a98152 0x9261538117042b 0x9aa0b9c19b02e5))) (q (q (w 0xd82135c2a30362 0x92608881ef0492 0xd82118c24b0461 0xb0c127428983de) (w 0x4b2127c1290286 0x48c097412d8246 0x4c60918130825f 0x4a20eac1d503b9)) (q (w 0x47c09d411d823a 0x4ee0d7815c8253 0xa0aec2130005 0x8ec0784003841a) (w 0x77612a814281e3 0x50a106c2590285 0x9740a1421384b6 0x58612f81608287)))) (q (q (q (w 0x582117c29f045d 0xa640784161853e 0x8b6125822c81e3 0xa0eec29103b9) (w 0xa0c12840038526 0x836140820c8477 0x84a0aec27502b9 0x8fc11e421384ea)) (q (w 0x8ae11f822a847b 0x420a3c1470021 0x51400841238246 0x5260a48010828b) (w 0x4211fc30b0021 0xc14008424b8602 0x956189801084a3 0x4212cc3070021))) (q (q (w 0xacc008425b8612 0x3e007814a8023 0x52a003c0070295 0xb7c11f400b8016) (w 0x8fe16b824a8297 0x952128c2d904a1 0xb6c12c425585d2 0x96e16e825a84b3)) (q (w 0xc42008c2b10021 0xd44003800b001e 0x1dc03a831084bb 0x7b41be811484bf) (w 0xa0607d811104eb 0x36a141c37d03d9 0x7ae11b826303d6 0x942148c1a10705)))))) (q (q (q (q (q (w 0xddc0db429380ae 0x6860c481a10522 0x30e06180c50409 0x3160ec81d70401) (w 0x76608581f30405 0x6a40dc81570401 0x4360868118852b 0x466109827f03a9)) (q (w 0x3c003800b04b1 0x85408a41d5866e 0x7660ec838084ff 0x16403280670021) (w 0x19613c816e8023 0x43214cc1ef0401 0x77c0fd410d819e 0xa6e0e582f283f7))) (q (q (w 0xa7e0db837502f5 0xa6c17742a3834e 0x824126811c8537 0x8260d381b8823b) (w 0x9dc0f3836502f5 0x5fa084c1b90212 0x4ec0b0424d826a 0x58603180a88277)) (q (w 0x62c0cf8169053d 0xa7e02280788317 0x2d2105c1a50415 0xa0c08d42b1819a) (w 0xa0e1bc82048237 0xc32159c1a7036d 0xb0e18782ff0396 0xb5e053805301c5)))) (q (q (q (w 0x2c003800f04a1 0x1741284007865a 0x14405b400b80a6 0x54c094400f8086) (w 0xb540e582e085b3 0x60e0c1807e85ab 0x36216ac2d505c9 0x44408a415f82be)) (q (w 0xb760a6819885b7 0xa540a981e70709 0x2e030800a852b 0x422077c0ef05ad) (w 0x6440a14109834a 0x22c14d42d78312 0x47616a811c85c3 0xb9603c836706b5))) (q (q (w 0xba60d581a70679 0xba416481a505a1 0x22604481ec85a3 0x7c60f881ad0401) (w 0x8060dc814d036d 0xa017c2d5005d 0xb5405b400385aa 0x83e16a820e816f)) (q (w 0x8d20aec2d502b9 0xb540ec423585aa 0xba616a838083b3 0x90a007c2d5001d) (w 0x8e608881ab0472 0xb74106c20d04e5 0x26400c80b68487 0x1340478041012e))))) (q (q (q (q (w 0x25c00c80988083 0xb74021800f011a 0x77411582710082 0x6e410081570286) (w 0x90411781d7036e 0x7b4187824704f6 0x81408a8245053a 0x80c0f9829106b2)) (q (w 0x6611c81110356 0x44400c827f054d 0x106001821e8033 0x37a026c06d05c9) (w 0x3ac054408f81d2 0x8ec094405d80ba 0xe404240df8432 0x17c04240398106))) (q (q (w 0x4a60e5831e810b 0xd5a0d5c04b0099 0x75e1b2836f06ba 0x5e20eec1ef03ed) (w 0x6b609a8169035a 0x8d206bc0d701e1 0xd1a078c10f0216 0x5e2085c3510252)) (q (w 0x54c0dc410f85b2 0x16c07580e08253 0x884000807280b7 0x53c16182d7049e) (w 0x77c0e140018312 0x5c40a7811c80e7 0x42c05c40eb82de 0x40e08581028173)))) (q (q (q (w 0x102082c10b0209 0x8d201bc2c3006e 0x1e2020c0f701f2 0x35405c410b80da) (w 0x1b414f40d381a6 0x23e053808e81ab 0x3aa01bc051006d 0x64c0324015802a)) (q (w 0xa22032c1670416 0x7241a440eb84d6 0x53e10381fa823b 0x64c105827902d9) (w 0x5b6053823282a7 0x19206dc36b01b5 0x43c0da4193809e 0x6d60c381fe821f))) (q (q (w 0x77c1a4813504ce 0x694190801901ea 0x7620e1c34102ce 0x26c10281590192) (w 0x9bc10b8231054a 0x424151835b029a 0x4440d081a502ce 0x5e409a83488137)) (q (w 0x49c0b8826106ca 0x3e404d40c982ce 0x26204dc2cf0032 0x4340468241045e) (w 0x83c11a82290062 0x3e407b81a102ba 0xb3c00c811100e2 0xaf4187809d0552))))))) (q (q (q (q (q (q (w 0x14402183550326 0x6c402640318306 0x7ac00a80dc8087 0x8ca00ac23704c6) (w 0x3c129404d8146 0x3e0b3816f021e 0xb3a021c043059d 0x1461aa80198032)) (q (w 0xc8417a81cf0691 0x56035801480e3 0x7f2035c11301b1 0x12c01b408d8206) (w 0x27608f80de806f 0x10e157804306a9 0xd540d880c90641 0x70c1a240c9859e))) (q (q (w 0xbf416783550192 0x5bc0c381fa81b3 0xd241ab826904c6 0x6c40b382070642) (w 0xb3c1aa80c9068a 0xaf206cc0d90193 0xd5406c805b00ca 0x10e06483410086)) (q (w 0xd2402dc1cf0641 0xad402782f680cb 0xbec02782ba8193 0xabc076807081b3) (w 0x1a401840df8096 0xabc1a7803d02d6 0xd041aa81a50096 0x10a018c3550136)))) (q (q (q (w 0xd3c018409b81be 0x10c04d8341061e 0xbf407480708063 0x54c15e409b8062) (w 0x59c0b6834501c2 0xd040388043007a 0x26c01882fd0642 0x53c1a2403186aa)) (q (w 0xc840ce83490392 0x10c018804f057a 0x474190403185fa 0xc4038816d068a) (w 0x59c0da816e8063 0xc40f6828704c6 0xa3413d81288087 0xa141b281a5070a))) (q (q (w 0x272027c16703da 0x6c00781910312 0x71417d816702f6 0xc2007c11f02b6) (w 0x71c18e407185c2 0x276018809b83a2 0xd0c06fc1cb0635 0x276018809d01c3)) (q (w 0x3d400b81410029 0xdfc021807d00f2 0xb0c0dd81670096 0x7b41478227050e) (w 0x72c19240158062 0x12e0188017869a 0x5bc0b8813d0001 0x3a000c01b006e))))) (q (q (q (q (w 0x4441048205027e 0x13c062817b0002 0x59c0d28015070a 0xd9414382630376) (w 0xa3413d828506de 0x1ca000c03103da 0x3d409280dd014a 0x77c0b3804302e2)) (q (w 0xa1c131828f0422 0x5e2007c03103da 0x6c41028015838a 0x419f82cb0222) (w 0xa141b7836502ce 0x2740ef803103da 0x95c10240018096 0xd941b78385038a))) (q (q (w 0x6940b381ed050a 0xc417d804b05f2 0x6740a740018002 0x32201bc0d90037) (w 0x3c01b81cb0036 0x6000809d0062 0x3e17d81cb05ed 0xb8a000c0310002)) (q (w 0x38200dc2df038e 0x5b404e40318136 0x62000c0710002 0x1b41b4401981f6) (w 0xd7c03c40378216 0x12e0b483848087 0xd52027c0cb0171 0x4dc03d407185b6)))) (q (q (q (w 0xe12011c06f0046 0xdc2037c11f0242 0x35401b8225046e 0xd9406d4037808a) (w 0x1e41128223046e 0x1e60308176808b 0x6e204dc20d0331 0xa141b78365052a)) (q (w 0x6940f6828d04f6 0x67c0c681b6813b 0x12401f80b68173 0x5a400a81f0816f) (w 0x4fc02582428193 0x2740db81b90402 0x784035404b834a 0x3c411e81e50176))) (q (q (w 0x84c0b180cd0186 0x80408d81150286 0xa0405c809d0372 0xa3c108821501f6) (w 0xd94037828d04f6 0x7b4142836f018a 0x32418e406b834a 0x6e4100804b0486)) (q (w 0x314037809d036e 0x9ec00b806b034a 0xa14146836506de 0x40fa800f03da) (w 0x2ba025c03103be 0x40408280d30156 0x12c07480a7011e 0x12e1708031009a)))))) (q (q (q (q (q (w 0xd840d881e706ad 0x53a026c36f06ca 0x72c18c806b8336 0xc2037c0310096) (w 0x1bc025833f00d6 0x12e03380a88063 0x19e143829704f9 0x1ae018800104a1)) (q (w 0x6fa037c0fd02bd 0x72c11f409d8146 0xb8c0048005001a 0x28c039400585ce) (w 0x1ce0518150801b 0x3fc169801101c9 0x28c00480f501fa 0x28e15982be8013))) (q (q (w 0x2a6014802b04b1 0xb02001c03f0005 0x6da055c1a302ca 0x7bc04440b985a2) (w 0xe02480028113 0x12607980bf009d 0x13e19780010671 0x90a055c1330155)) (q (w 0x72c1a540bb829a 0x76c0ee40bf8646 0x5600a82988187 0xb32062c1b10589) (w 0x7b4142836f0512 0x72c00b8001017e 0xc7406280148193 0xa141b2836f0192)))) (q (q (q (w 0x59c00b80bf03da 0x41c16d40158002 0xc419440c58512 0x55414c40c98002) (w 0x3f413a40cb82ae 0x35600a835281a7 0xbf206cc3310676 0x1b40bf400f801e)) (q (w 0xae400a82b681b7 0x75400a800681bb 0x7c00e80e6800f 0x7e0648334803b) (w 0x18e15b80630525 0x3a064c0010591 0x18400740e181c6 0x15e02b800e80c3))) (q (q (w 0x3a029c053001d 0x3a4007405980b2 0x29e053800e81c7 0x3a008c011001d) (w 0x2c00740e582c2 0x39e077800e8017 0x3a02ec05d001d 0x1e4007408f811e)) (q (w 0x12e025800e80f3 0xb1a007c063001d 0x406a40638192 0x32606e82bc8003) (w 0xce404781d305e1 0x73419a40d581ea 0x35606a831681bb 0xac406a811b0671))))) (q (q (q (q (w 0x2a607380a9014e 0xce405480dd05e1 0x35614d82f48153 0x376190824d0671) (w 0x32c0f181af0275 0x352065c36f06ca 0xcc04c408f811e 0x2d406a40338366)) (q (w 0x29e05380d48133 0xba029c05301c1 0xa406a402f8462 0x2c605880d48053) (w 0x52c11f81d10621 0x30a05ac12f0256 0x24143809d052e 0x48c035825503da))) (q (q (w 0x2d4091825905ce 0x4b2004c12305d6 0x4c4091800900e6 0x3400d40098012) (w 0x3617382550012 0xdea00dc1d10295 0x92a035c01b0012 0x1ac12a4073801a)) (q (w 0x5140a4825d00e6 0x3a006c00d028e 0x11c000400f8022 0x11e09c80ca8023) (w 0x352035c0bd0231 0xac06a402d805a 0x1ce07680d48057 0x35204ec0e301a9)))) (q (q (q (w 0x2bc06a40ad815a 0x2ce05980d4815f 0x19a05ac0a70381 0x76c03781ed03d2) (w 0xa3413d80a280cf 0x6f4052806680df 0x6c00680090382 0x1bc0f6400d847e)) (q (w 0x1e412d818704b2 0x3403081750302 0x74411f401b8012 0x1a030c0b50296) (w 0x140a28149028e 0xc42003c3110036 0x74c030400d801a 0x8fc188800d0012))) (q (q (w 0xce409a80da8013 0x1dc004401b8642 0xe604280390106 0x32030c0a701c1) (w 0xc5a006c0290056 0x2a2014c3350396 0x8404c402b85da 0x19e03581f68043)) (q (w 0xa0a003c05f000d 0x17e0d4816503c6 0x23200cc01906a9 0x14024406b800a) (w 0x50c05b8044800b 0xd2022c0230156 0x61404a8097018e 0x2ac10d82010136)))))))) (q (q (q (q (q (w 0xd60d3834f061e 0x3f40c582010089 0x8c413b821d006a 0x9bc1b280270006) (w 0x9b401181ab0086 0x1b40d3803706c6 0xc3c1a48135059e 0xd041908339069e)) (q (w 0x6c41aa4003855e 0x1c2013c339059e 0x8540ae80c10082 0x9bc012803f00d6) (w 0x8c03d8043057a 0xb3c03680370036 0x66c157834f061e 0x4d40018207009e))) (q (q (w 0xc8419c83530692 0x3141aa4003804e 0xc07e8339059e 0x6e0e483208007) (w 0xa42003c055000d 0x82405d81ad0516 0x13402f82770172 0x41a482cf0222)) (q (w 0xc8400c805101fa 0xce41aa834f061e 0x6e00d83448033 0x20400380ad0165) (w 0x9ba003c18100e6 0x97c06e8013005e 0x334068800700d2 0xd240eb8241022e)))) (q (q (q (w 0xc3c1aa81110362 0xaa41678339069e 0x27c15e80fb0142 0xd040c080730072) (w 0x1e19080030032 0x8c401980d705d1 0x63c0cb80cf01a2 0x7bc12482a70542)) (q (w 0x3f4088828903f2 0x21c04f82bd06aa 0x5cc01d807f06a6 0xb402a80750552) (w 0x6041678007001a 0xd0419c834f061e 0xe00180730032 0x40b380eb059d))) (q (q (w 0xd2409a8003065e 0x1941aa83210672 0x1e06282c48007 0xc006c01f0695) (w 0xb3408880d28027 0x4e0098003069a 0x1a00bc0170005 0xc00980fd0396)) (q (w 0xc405f8007802e 0x4e00180290006 0x7b4142804d00c5 0x40068017062a) (w 0xc009800701b2 0xab2000c0030052 0x382001c0010056 0x72003c00100b2))))) (q (q (q (q (w 0x27405780b1000a 0x24002c001015a 0x27404780070096 0x22c003c001014e) (w 0xc840e78006801b 0x392003c00d0692 0x402e400d8002 0x3e000800e8027)) (q (w 0x2a00bc00100ad 0x4053400b8002 0x76000809c8033 0x23a00fc00100a5) (w 0x403040238002 0xaac002800a8003 0x40118019000e 0x8cc06c400b803a))) (q (q (w 0x22012c019000e 0x7400c8013003e 0xe00a80028027 0x6415780050025) (w 0xe00580030046 0xa1414b804700cd 0x46c0cb818f050e 0xccc0f7808903da)) (q (w 0xc9c181832b0376 0x3c19780070652 0x400c8007000a 0x9401180f5003a) (w 0x89c010807c8017 0x7b408d828f019a 0xf401180f50032 0x3e001801d0002)))) (q (q (w 0x400680170011 0x24c1674009803a 0x244190817d06ae 0x994130822d06ca) (w 0x2406481950022 0xce41a48167000a 0x8c07a8019000e 0x9400e8001007a)) (q (w 0x6001800b001e 0x2001c34900b6 0x37c000c0030116 0x41a14003838e) (w 0x140e8831c800b 0x400d40038006 0x30692 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2642319 : (runProg 5 (evenMask 217) (s2642319,get4 s2642319 0) p2642319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h27 h28 h32 h44 h52 h58 h59 h64 h79 h91 h100 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2642319 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3232 u59 59) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z615,Z3823,Z615,Z615⟩,⟨Z1533,(R Z4080 u100 100),Z1533,Z1533⟩,Z2262⟩,⟨⟨Z141,Z3430,Z141,Z141⟩,⟨Z821,Z3882,Z821,Z821⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z4111 u100 100) u124 124),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2385⟩,⟨⟨Z465,Z3614,Z465,Z465⟩,⟨Z1129,(R Z3964 u79 79),Z1129,Z1129⟩,⟨(R u52 Z1834 52),(R Z4138 u124 124),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z501,Z3707,Z501,Z501⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z4003 u115 115),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,Z1983,Z2806⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z619,Z3860,Z619,Z619⟩,⟨Z1546,Z4086,Z1546,Z1546⟩,Z2330⟩,⟨⟨Z175,Z3445,Z175,Z175⟩,⟨Z929,(R Z3915 u124 124),Z929,Z929⟩,⟨Z1735,(R Z4117 u115 115),Z1735,Z1735⟩,Z2390⟩,⟨⟨Z473,Z3619,Z473,Z473⟩,⟨(R u21 Z1145 21),(R (R Z3971 u79 79) u107 107),(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨(R u101 Z1898 101),(R (R Z4151 u115 115) u124 124),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u52 Z2650 52)⟩,⟨⟨Z512,Z3718,Z512,Z512⟩,⟨(R u91 Z1422 91),Z4014,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2076 57),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3322,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z694 u16 16),Z3866,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u32 Z1563 32),(R Z4098 u124 124),(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2340⟩,⟨⟨Z308,Z3467,Z308,Z308⟩,⟨(R Z1039 u116 116),Z3942,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1762 u100 100),Z4122,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2401⟩,⟨⟨Z479,Z3645,Z479,Z479⟩,⟨(R u32 Z1196 32),(R (R Z3980 u79 79) u127 127),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u101 Z1937 101),(R Z4157 u124 124),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u52 Z2661 52)⟩,⟨⟨Z530,Z3742,Z530,Z530⟩,⟨Z1470,(R Z4024 u107 107),Z1470,Z1470⟩,(R (R Z2141 u44 44) u58 58),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3339,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z748 u16 16),Z3875,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z4105 u100 100),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩,Z2354⟩,⟨⟨(R u65 Z434 65),Z3570,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z3951 u107 107),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1782,(R (R Z4130 u107 107) u124 124),Z1782,Z1782⟩,(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨⟨Z495,Z3666,Z495,Z495⟩,⟨(R (R Z1310 u28 28) u58 58),Z3996,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,(R u37 Z1962 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z3759,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u32 Z1511 32),Z4041,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R (R Z2191 u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3234 u59 59) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z616,Z3854,Z616,Z616⟩,⟨Z1536,Z4081,Z1536,Z1536⟩,(R (R (R Z2270 u100 100) u107 107) u124 124)⟩,⟨⟨Z150,Z3432,Z150,Z150⟩,⟨(R u85 (R u65 Z862 65) 85),Z3883,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4112 u100 100),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2387⟩,⟨⟨Z469,Z3615,Z469,Z469⟩,⟨(R u21 Z1131 21),(R Z3968 u79 79),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z4141 u115 115),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z502,Z3708,Z502,Z502⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z4004 u115 115),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,Z2011,Z2823⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z621,Z3861,Z621,Z621⟩,⟨(R u32 Z1557 32),Z4088,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2332⟩,⟨⟨Z181,Z3449,Z181,Z181⟩,⟨(R u91 Z967 91),Z3929,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1755,Z4118,Z1755,Z1755⟩,Z2392⟩,⟨⟨Z475,Z3620,Z475,Z475⟩,⟨(R u85 Z1157 85),(R Z3972 u79 79),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z4152 u115 115),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u52 Z2655 52)⟩,⟨⟨Z516,Z3719,Z516,Z516⟩,⟨(R u91 Z1423 91),(R Z4016 u127 127),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2117,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨Z737,Z3868,Z737,Z737⟩,⟨(R Z1579 u27 27),Z4100,(R Z1579 u27 27),(R Z1579 u27 27)⟩,Z2342⟩,⟨⟨Z309,Z3521,Z309,Z309⟩,⟨(R Z1040 u116 116),Z3948,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1770,(R Z4123 u127 127),Z1770,Z1770⟩,Z2402⟩,⟨⟨Z488,Z3651,Z488,Z488⟩,⟨(R u120 Z1215 120),Z3984,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u37 Z1959 37),(R Z4165 u124 124),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u52 Z2667 52)⟩,⟨⟨(R Z533 u27 27),Z3746,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u85 Z1475 85),(R Z4027 u115 115),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R (R Z2166 u105 105) u122 122),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3341,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z749 u16 16),Z3876,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z4106 u100 100),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩,Z2367⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3591,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u21 Z1077 21),(R Z3954 u115 115),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1788,(R Z4131 u107 107),Z1788,Z1788⟩,Z2541⟩,⟨⟨Z497,Z3668,Z497,Z497⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z3998 u107 107),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,(R u37 Z1970 37),Z2753⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z3762,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u32 Z1512 32),(R Z4043 u115 115),(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R (R Z2193 u44 44) u59 59),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3236 u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z617,Z3858,Z617,Z617⟩,⟨Z1544,Z4082,Z1544,Z1544⟩,(R u37 Z2285 37)⟩,⟨⟨Z156,Z3433,Z156,Z156⟩,⟨Z883,Z3885,Z883,Z883⟩,⟨Z1712,(R (R Z4113 u100 100) u127 127),Z1712,Z1712⟩,Z2388⟩,⟨⟨Z471,Z3616,Z471,Z471⟩,⟨(R u21 Z1133 21),(R (R Z3969 u79 79) u100 100),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u101 Z1890 101),(R Z4145 u124 124),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u52 Z2600 52)⟩,⟨⟨Z504,Z3715,Z504,Z504⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z4011 u124 124),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,Z2016,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z643 u5 5),Z3863,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u32 Z1561 32),(R Z4089 u115 115),(R u32 Z1561 32),(R u32 Z1561 32)⟩,Z2333⟩,⟨⟨Z184,Z3458,Z184,Z184⟩,⟨(R u91 Z970 91),(R Z3930 u107 107),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1760 u100 100),Z4119,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2394⟩,⟨⟨Z476,Z3632,Z476,Z476⟩,⟨Z1182,(R (R Z3974 u79 79) u115 115),Z1182,Z1182⟩,⟨(R u37 Z1907 37),(R (R Z4153 u115 115) u127 127),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u52 Z2656 52)⟩,⟨⟨Z519,Z3722,Z519,Z519⟩,⟨(R u91 Z1428 91),Z4017,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2138 u44 44) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3327,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z746 u16 16),Z3873,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z4103 u100 100),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,Z2348⟩,⟨⟨(R Z323 u5 5),Z3524,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R Z1041 u116 116),(R Z3949 u100 100),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1773,(R (R Z4126 u107 107) u115 115),Z1773,Z1773⟩,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z489,Z3661,Z489,Z489⟩,⟨(R u120 Z1221 120),(R Z3993 u100 100),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u37 Z1960 37),(R (R Z4166 u124 124) u127 127),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u91 Z541 91),Z3756,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1500,(R Z4031 u124 124),Z1500,Z1500⟩,(R (R Z2167 u105 105) u122 122),Z3158⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3384,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z814,Z3880,Z814,Z814⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4107 u100 100) u115 115),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2371⟩,⟨⟨Z459,Z3612,Z459,Z459⟩,⟨(R u21 Z1080 21),(R Z3958 u124 124),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u52 Z1821 52),(R (R Z4132 u107 107) u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z499,Z3670,Z499,Z499⟩,⟨(R (R Z1314 u28 28) u58 58),Z4000,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,(R u37 Z1971 37),(R Z2776 u56 56)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z3763,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u32 Z1513 32),(R Z4047 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R (R Z2194 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3304 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z618,Z3859,Z618,Z618⟩,⟨Z1545,(R Z4084 u107 107),Z1545,Z1545⟩,Z2329⟩,⟨⟨Z159,Z3439,Z159,Z159⟩,⟨Z924,Z3886,Z924,Z924⟩,⟨Z1726,(R Z4114 u107 107),Z1726,Z1726⟩,Z2389⟩,⟨⟨Z472,Z3618,Z472,Z472⟩,⟨(R u21 Z1143 21),(R Z3970 u79 79),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u101 Z1894 101),(R Z4149 u115 115),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u52 Z2649 52)⟩,⟨⟨Z505,Z3716,Z505,Z505⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z4012 u124 124),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,(R u57 Z2067 57),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z678,Z3864,Z678,Z678⟩,⟨(R u32 Z1562 32),(R Z4097 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2339⟩,⟨⟨Z305,Z3460,Z305,Z305⟩,⟨(R Z1037 u116 116),(R Z3937 u124 124),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1761 u100 100),(R Z4121 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2399⟩,⟨⟨Z478,Z3635,Z478,Z478⟩,⟨(R u32 Z1190 32),(R (R Z3978 u79 79) u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u37 Z1910 37),(R Z4156 u124 124),(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u52 Z2657 52)⟩,⟨⟨Z521,Z3724,Z521,Z521⟩,⟨Z1434,(R Z4022 u100 100),Z1434,Z1434⟩,(R (R Z2140 u44 44) u58 58),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3328,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z747 u16 16),Z3874,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z4104 u100 100) u107 107),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,Z2349⟩,⟨⟨(R u1 Z408 1),Z3564,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3950,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1774,(R Z4128 u107 107),Z1774,Z1774⟩,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨Z491,Z3665,Z491,Z491⟩,⟨(R u57 Z1242 57),(R Z3994 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u37 Z1961 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u91 Z546 91),Z3758,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u32 Z1501 32),(R Z4038 u100 100),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R (R Z2168 u105 105) u122 122),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3424,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z816,Z3881,Z816,Z816⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4109 u100 100),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2383⟩,⟨⟨Z462,Z3613,Z462,Z462⟩,⟨(R u85 Z1104 85),(R Z3962 u79 79),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u52 Z1824 52),(R Z4134 u115 115),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z500,Z3680,Z500,Z500⟩,⟨(R (R Z1336 u89 89) u122 122),Z4002,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R u37 Z1974 37),(R u120 Z2790 120)⟩,⟨⟨Z614,Z3816,Z614,Z614⟩,⟨(R u32 Z1516 32),(R Z4079 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R Z2195 u44 44) u59 59),(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2642319 ok2642319)
