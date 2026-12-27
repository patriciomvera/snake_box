import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s2508504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277151) (lf 57349) (lf 57349)) (lf 10994736881380318609442) (lf 14027432133) (lf 2056427)) (node (node (lf 95118293082253) (lf 14227767331) (lf 95118293082253) (lf 95118293082253)) (lf 16174686353) (lf 14698586323) (lf 132507057660081)) (node (node (lf 954862087519248516) (lf 14227767363) (lf 954862087519248516) (lf 954862087519248516)) (lf 1548349) (lf 16980385949) (lf 17114816699)) (node (node (lf 10805813393) (lf 16644923512) (lf 10805813393) (lf 10805813393)) (lf 6778626117) (lf 486445941139456036) (lf 3195163))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 7315234853) (lf 5302181903) (lf 132507057823917)) (node (node (lf 1771031555610981269512) (lf 16643981347) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1482805) (lf 52232641470535) (lf 2023669)) (node (node (lf 118209782145159) (lf 16644595832) (lf 118209782145159) (lf 118209782145159)) (lf 12685058205) (lf 69825498701903) (lf 69826371108926)) (node (lf 1466531) (lf 5839118407) (lf 61029808136231) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 131951059927056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154436111) (lf 6510223439) (lf 69826438291535)) (node (node (lf 10134659219) (lf 1925288) (lf 10134659219) (lf 10134659219)) (lf 34088551858198) (lf 9076798001593970114710) (lf 16980582645)) (node (node (lf 14698127515) (lf 125358687682646) (lf 14698127515) (lf 14698127515)) (lf 1564855) (lf 140202699612375) (lf 17249067257)) (node (lf 30239724199943) (lf 7047012421) (lf 62129454243941) (lf 3326257))) (node (node (node (lf 7305658333200028598407) (lf 10469859356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1369155862660481040) (lf 132505178579089) (lf 9372026984762366017710)) (node (node (lf 3556941829) (lf 136351522422836) (lf 3556941829) (lf 3556941829)) (lf 16711590057) (lf 2056411) (lf 16577781943)) (node (node (lf 12819112087) (lf 126459138850916) (lf 12819112087) (lf 12819112087)) (lf 1548465) (lf 17248821465) (lf 3227907)) (node (lf 128104984289447) (lf 876635) (lf 136905372803301) (lf 3162439)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162467) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 1679557) (lf 62129722662957)) (node (node (lf 918828892453707908) (lf 15033172003) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959857203) (lf 1744981) (lf 9445818464107210014896)) (node (node (lf 3691175943) (lf 15033172035) (lf 3691175943) (lf 3691175943)) (lf 33538661785629) (lf 16980222109) (lf 68727732019261)) (node (node (lf 15100813457) (lf 17047576702) (lf 15100813457) (lf 15100813457)) (lf 6778560517) (lf 130307766132933) (lf 3178785))) (node (node (node (lf 4630683653) (lf 85771570872336) (lf 4630683653) (lf 4630683653)) (lf 15906250925) (lf 14027448519) (lf 139104127590605)) (node (node (lf 6493974569610265067656) (lf 17046683683) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 32988906012708) (lf 47834259308566) (lf 2007219)) (node (node (lf 2214780937) (lf 17047249022) (lf 2214780937) (lf 2214780937)) (lf 16980091037) (lf 12913288357932669026382) (lf 9445881521099734106334)) (node (lf 55528894275589) (lf 6912794631) (lf 495453140528185382) (lf 3326247))) (node (node (node (lf 4764803079) (lf 10469269532) (lf 4764803079) (lf 4764803079)) (lf 4058562945784431820814) (lf 7583965261) (lf 110621361578709332567638062)) (node (node (lf 12013723795) (lf 17047027838) (lf 12013723795) (lf 12013723795)) (lf 12819292327) (lf 136904298930389) (lf 16980549845)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (lf 2089151) (lf 14967038159) (lf 141304224751857)) (node (lf 10847144907794593103878) (lf 5436383241) (lf 7584161895) (lf 3309885))) (node (node (node (lf 73735) (lf 138548935098396) (lf 73735) (lf 73735)) (lf 11879702673) (lf 1080978823360118928) (lf 1974385)) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (lf 4228358203) (lf 16846119067) (lf 16712016089)) (node (node (lf 855771900466610318) (lf 136354743648356) (lf 855771900466610318) (lf 855771900466610318)) (lf 1153025970829394080) (lf 9445746397715736690848) (lf 3318163)) (node (lf 128104984289445) (lf 1794253) (lf 1080992019110461608) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (lf 1532067) (lf 1679501) (lf 68726792429645)) (node (node (lf 11745239183) (lf 15435874339) (lf 11745239183) (lf 11745239183)) (lf 92484965266054652776169490) (lf 5704810516) (lf 9445818463007429755056)) (node (node (lf 47832446984199) (lf 15435874371) (lf 47832446984199) (lf 47832446984199)) (lf 11658617006051033448476) (lf 1135030266031079580) (lf 8389492796)) (node (node (lf 15100813457) (lf 138555109113976) (lf 15100813457) (lf 15100813457)) (lf 125908377247941) (lf 9003074085041039229092) (lf 3293473))) (node (node (node (lf 11074084997) (lf 100065222246416) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 14966972615) (lf 9298240007368015970476)) (node (node (lf 7674638256168252850312) (lf 1376323) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170917) (lf 119311441649815) (lf 2023603)) (node (node (lf 1476558856) (lf 126458065109076) (lf 1476558856) (lf 1476558856)) (lf 139100905906333) (lf 140202833862875) (lf 9445881518900173848766)) (node (lf 125905692598437) (lf 127008023109831) (lf 131407143297191) (lf 3260715))) (node (node (node (lf 10134560903) (lf 100066027552796) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 6510223377) (lf 132507192058031)) (node (node (lf 1946329107) (lf 116560312827956) (lf 1946329107) (lf 1946329107)) (lf 1499317) (lf 136354476007636) (lf 16443416757)) (node (node (lf 144131132739452940) (lf 125359358771296) (lf 144131132739452940) (lf 144131132739452940)) (lf 12819292335) (lf 1843297) (lf 141303956250849)) (node (lf 127004935774343) (lf 57179302821896) (lf 8121032805) (lf 3277119))) (node (node (node (lf 92918464454791) (lf 12080021539) (lf 92918464454791) (lf 92918464454791)) (lf 97318390276241) (lf 5839167571) (lf 508967238281003056)) (node (node (lf 117108525670547) (lf 125356540198966) (lf 117108525670547) (lf 117108525670547)) (lf 4228341787) (lf 16980336853) (lf 8389615707)) (node (node (lf 999903581619536014) (lf 15772467302) (lf 999903581619536014) (lf 999903581619536014)) (lf 680003) (lf 15504023779) (lf 3244301)) (node (lf 15637815465) (lf 1925327) (lf 1925227) (lf 3293515)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 6376005711) (lf 110016824881924623630434348)) (node (node (lf 927837190414786694) (lf 1335403) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550856883) (lf 119311307415701) (lf 811091)) (node (node (lf 118209782145171) (lf 1925315) (lf 118209782145171) (lf 118209782145171)) (lf 16980091067) (lf 53332690034775) (lf 69826438225983)) (node (lf 417827) (lf 954875284410613892) (lf 9003074085041038983332) (lf 3227941))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 14966972559) (lf 62129856897103)) (node (node (lf 5570207763) (lf 15033761888) (lf 5570207763) (lf 5570207763)) (lf 34638307680279) (lf 8191327264458147414166) (lf 1859795)) (node (node (lf 1270064574820999186) (lf 136353669906516) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 1432179320012849198) (lf 15101321431) (lf 141304359002337)) (node (lf 125906229436549) (lf 963883583311200390) (lf 9076843046387410583718) (lf 3211569))) (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 8781505959783715618958) (lf 123709085573265) (lf 140203773452495)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 2039991) (lf 6376087579) (lf 17114783975)) (node (node (lf 10805813397) (lf 131956428636256) (lf 10805813397) (lf 10805813397)) (lf 1564861) (lf 53332622835744) (lf 9482770506747171700960)) (node (lf 8486322024707295297670) (lf 745549) (lf 128108608659625) (lf 3178821))) (node (node (node (lf 9887797121270329483268) (lf 548899) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833297) (lf 5839151123) (lf 132507192107185)) (node (node (lf 117110136283269) (lf 131953610063926) (lf 117110136283269) (lf 117110136283269)) (lf 16845889723) (lf 16980386005) (lf 17114833147)) (node (node (lf 6509830173) (lf 139653412798566) (lf 6509830173) (lf 6509830173)) (lf 1728707) (lf 59930162520101) (lf 3162391)) (node (lf 483373) (lf 1679437) (lf 1007723) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3293535) (lf 155653) (lf 155653)) (lf 1433773) (lf 1712333) (lf 1941613)) (node (node (lf 112710479126669) (lf 14228414548) (lf 112710479126669) (lf 112710479126669)) (lf 8855234388183685070992) (lf 14295916691) (lf 141303419314385)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (lf 33539064504349) (lf 16980287693) (lf 16846119099)) (node (node (lf 1319069) (lf 16912449643) (lf 1319069) (lf 1319069)) (lf 5167947781) (lf 468429893160960036) (lf 3244315))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 7315365933) (lf 7449862223) (lf 139104396091597)) (node (node (lf 2951695242168969052168) (lf 16644333688) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 33538661834789) (lf 52232641372183) (lf 2056437)) (node (node (lf 963870385950048390) (lf 16912449603) (lf 963870385950048390) (lf 963870385950048390)) (lf 16980091061) (lf 69825364451415) (lf 141304358985967)) (node (lf 1859747) (lf 6912860231) (lf 495453140528414790) (lf 3227943))) (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 7583965263) (lf 69826438291503)) (node (node (lf 10403094675) (lf 16107503728) (lf 10403094675) (lf 10403094675)) (lf 30239925518358) (lf 123709622509781) (lf 16712114405)) (node (node (lf 12550627475) (lf 126458199326806) (lf 12550627475) (lf 12550627475)) (lf 17114325175) (lf 14967070935) (lf 141304358904033)) (node (lf 56628540203047) (lf 4765294601) (lf 66527500755045) (lf 3309875))) (node (node (node (lf 1122313) (lf 15771861020) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 132506252353681) (lf 8855513644349823500462)) (node (node (lf 5704425477) (lf 138550545711156) (lf 5704425477) (lf 5704425477)) (lf 2039977) (lf 1794203) (lf 16577650871)) (node (node (lf 14966595727) (lf 15301697636) (lf 14966595727) (lf 14966595727)) (lf 1548449) (lf 15101272225) (lf 3252619)) (node (lf 11342766217) (lf 12175328519692063703106) (lf 132506789388457) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (lf 1433763) (lf 15906480325) (lf 68727060930637)) (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (lf 3557187603) (lf 5704925252) (lf 8892402629997261095088)) (node (node (lf 5838659591) (lf 15033983072) (lf 5838659591) (lf 5838659591)) (lf 68723570810925) (lf 1135030266031145164) (lf 8389607532)) (node (node (lf 1843361) (lf 136355548954736) (lf 1843361) (lf 1843361)) (lf 55531042086981) (lf 128108474179749) (lf 3211553))) (node (node (node (lf 4630814725) (lf 10939924496) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 14966989007) (lf 139104127590573)) (node (node (lf 7674566190327676371080) (lf 17046986878) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32988906012692) (lf 51682885550102) (lf 2056439)) (node (node (lf 2214764553) (lf 117661971955796) (lf 2214764553) (lf 2214764553)) (lf 103915996946589) (lf 12913288357932668993614) (lf 9445881521099734106302)) (node (lf 10773132750418740527108) (lf 56630687948871) (lf 131407277777095) (lf 3162411))) (node (node (node (lf 2617434119) (lf 10940022812) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 5436448785) (lf 110621361574202983892762670)) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (lf 16577388711) (lf 123159866687700) (lf 16980549813)) (node (node (lf 33537319477275) (lf 136353804124246) (lf 33537319477275) (lf 33537319477275)) (lf 12819325111) (lf 17114587351) (lf 17249050873)) (node (lf 127005338443943) (lf 7046995977) (lf 8121032807) (lf 3326269))) (node (node (node (lf 1140924421) (lf 139648446742556) (lf 1140924421) (lf 1140924421)) (lf 16174686383) (lf 1080987069898670224) (lf 62129856946281)) (node (node (lf 46732801122309) (lf 116560447045686) (lf 46732801122309) (lf 46732801122309)) (lf 4094124083) (lf 15101288661) (lf 9445854497302812360920)) (node (node (lf 999887088542466190) (lf 138553766936676) (lf 999887088542466190) (lf 999887088542466190)) (lf 1597507) (lf 1859683) (lf 3326211)) (node (lf 11342749833) (lf 1925325) (lf 1117020816129425576) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 15906480269) (lf 68726792429613)) (node (node (lf 13892722831) (lf 15436374118) (lf 13892722831) (lf 13892722831)) (lf 12282405043) (lf 14564368595) (lf 1007715)) (node (node (lf 10256777044238822162438) (lf 15436636262) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 11658900734477227884572) (lf 1135026967093543068) (lf 9445872513900345131196)) (node (node (lf 1335331) (lf 139654620758136) (lf 1335331) (lf 1335331)) (lf 125907840311429) (lf 8707908163813707907236) (lf 3326241))) (node (node (node (lf 13221568645) (lf 9664225296) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 7674638256168252833928) (lf 1597608) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148056213) (lf 135804250415255) (lf 2056419)) (node (node (lf 2147663880) (lf 14227955796) (lf 2147663880) (lf 2147663880)) (lf 1564735) (lf 15101321435) (lf 9408965512754617893054)) (node (lf 125906229469349) (lf 118211393151111) (lf 9076870068535266394310) (lf 3309867))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 7583965201) (lf 140203907735759)) (node (node (lf 3556941843) (lf 117659824472116) (lf 3556941843) (lf 3556941843)) (lf 12282405033) (lf 1794139) (lf 17114800375)) (node (node (lf 10537361557) (lf 126458870415456) (lf 10537361557) (lf 10537361557)) (lf 140200551833775) (lf 53332689952801) (lf 17249018097)) (node (lf 127005875364007) (lf 57179973926920) (lf 8121098345) (lf 3309887))) (node (node (node (lf 92918464454789) (lf 12080930868) (lf 92918464454789) (lf 92918464454789)) (lf 132503030833321) (lf 6107603027) (lf 508967238012370992)) (node (node (lf 117110136283283) (lf 126456051843126) (lf 117110136283283) (lf 117110136283283)) (lf 4501284810151336230938) (lf 14698586269) (lf 8389615675)) (node (node (lf 999903581216882830) (lf 131956831289446) (lf 999903581216882830) (lf 999903581216882830)) (lf 811075) (lf 8634112179769926238370) (lf 3244303)) (node (lf 15637749897) (lf 1794243) (lf 893035) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3244399) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 7449747535) (lf 110016824868412175078228012)) (node (node (lf 1187857) (lf 1925283) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 16443416773) (lf 811059)) (node (node (lf 12282159239) (lf 16107044931) (lf 12282159239) (lf 12282159239)) (lf 103916399665309) (lf 69825498701915) (lf 69827176546398)) (node (lf 811043) (lf 1026932878448541828) (lf 1892455) (lf 3309861))) (node (node (node (lf 11074183301) (lf 123154966773776) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 16040714383) (lf 62129856897071)) (node (node (lf 1812127763) (lf 15302197348) (lf 1812127763) (lf 1812127763)) (lf 30239992635415) (lf 9076798002144061571222) (lf 1859763)) (node (node (lf 1270064576834273307) (lf 138552693194836) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1432213954964701230) (lf 140202833862863) (lf 17249067261)) (node (lf 6641602578041397330052) (lf 1035941177349128326) (lf 9076870068535266164902) (lf 3244337))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 132505178595473) (lf 140203773452463)) (node (node (lf 1946329093) (lf 12080472116) (lf 1946329093) (lf 1946329093)) (lf 16711606441) (lf 549490837693284378) (lf 17114783959)) (node (node (lf 10537312397) (lf 136354475212896) (lf 10537312397) (lf 10537312397)) (lf 1564849) (lf 6510215200) (lf 3162371)) (node (lf 11342766245) (lf 647235) (lf 136905372803303) (lf 3227973))) (node (node (node (lf 9887797121271134789636) (lf 1597475) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879653521) (lf 6107586579) (lf 132507192074449)) (node (node (lf 810733704834072708) (lf 136351656640566) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550824091) (lf 15101239453) (lf 16980599003)) (node (node (lf 53328528777233) (lf 16107044971) (lf 53328528777233) (lf 53328528777233)) (lf 1859779) (lf 55531981545509) (lf 3227927)) (node (lf 876589) (lf 5436448837) (lf 1941739) (lf 3342675))))) (node (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (lf 1417379) (lf 15906513101) (lf 68727060930661)) (node (node (lf 112710479093893) (lf 14362001443) (lf 112710479093893) (lf 112710479093893)) (lf 1466419) (lf 14698602707) (lf 132506789224625)) (node (node (lf 3691175955) (lf 14362001475) (lf 3691175955) (lf 3691175955)) (lf 68723570860085) (lf 14295867549) (lf 9372081034554964132026)) (node (node (lf 15100813469) (lf 16913358972) (lf 15100813469) (lf 15100813469)) (lf 6778691653) (lf 486445941139210276) (lf 3293467))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 7449731087) (lf 139104396091565)) (node (node (lf 114908697059469) (lf 16912449571) (lf 114908697059469) (lf 114908697059469)) (lf 33538661834773) (lf 51682885648454) (lf 2007267)) (node (node (lf 2214780949) (lf 16913031292) (lf 2214780949) (lf 2214780949)) (lf 12684992669) (lf 69825364418639) (lf 141304358985951)) (node (lf 1351717) (lf 6912925767) (lf 495453140528414758) (lf 3260711))) (node (node (node (lf 1543577607) (lf 138548129792016) (lf 1543577607) (lf 1543577607)) (lf 4228243471) (lf 62128917192783) (lf 110621361578709332567834702)) (node (node (lf 12013707411) (lf 16644374648) (lf 12013707411) (lf 12013707411)) (lf 34088551759894) (lf 136903762043093) (lf 16712114389)) (node (node (lf 14698111123) (lf 14362173526) (lf 14698111123) (lf 14698111123)) (lf 1564847) (lf 17114587355) (lf 17249067249)) (node (lf 56628540137479) (lf 5436399625) (lf 7047274597) (lf 3178813))) (node (node (node (lf 1140924423) (lf 131951865233436) (lf 1140924423) (lf 1140924423)) (lf 97318524493969) (lf 1080987069898670284) (lf 9372026984762365821102)) (node (node (lf 5704687637) (lf 139650057355316) (lf 5704687637) (lf 5704687637)) (lf 136351657132200) (lf 16846151899) (lf 2039929)) (node (node (lf 12819062927) (lf 15772450916) (lf 12819062927) (lf 12819062927)) (lf 2105533) (lf 17248821457) (lf 3260675)) (node (lf 15637749927) (lf 1695949) (lf 136904835899561) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 13758931085) (lf 68727060930605)) (node (node (lf 1216014781417381894) (lf 15301640227) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 3959873587) (lf 5704925204) (lf 9445818464107209818288)) (node (node (lf 5838921751) (lf 15301640259) (lf 5838921751) (lf 5838921751)) (lf 68723570810909) (lf 1008926177527169180) (lf 68727664902204)) (node (node (lf 10805813393) (lf 138554572243056) (lf 10805813393) (lf 10805813393)) (lf 55531042021381) (lf 130307497435301) (lf 3244321))) (node (node (node (lf 9463472261) (lf 11275468816) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 16040730831) (lf 130307497500845)) (node (node (lf 7674638247921714299016) (lf 12080971828) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 29140413874196) (lf 119311441748167) (lf 2023651)) (node (node (lf 17593662603272) (lf 123159530176596) (lf 17593662603272) (lf 17593662603272)) (lf 139100905971885) (lf 12913288357382577635406) (lf 9445881521099733975230)) (node (lf 10773348923200854310916) (lf 56630687883271) (lf 128108608413863) (lf 3195179))) (node (node (node (lf 4764917767) (lf 11275567132) (lf 4764917767) (lf 4764917767)) (lf 16040468655) (lf 62128917192781) (lf 140203907735783)) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015642742935) (lf 136354006221012) (lf 16443547861)) (node (node (lf 33537051025429) (lf 138552827412566) (lf 33537051025429) (lf 33537051025429)) (lf 140200551866551) (lf 17114587343) (lf 17249050865)) (node (lf 100616656707719) (lf 57179973926980) (lf 66528037642341) (lf 3211583))) (node (node (node (lf 73733) (lf 1376291) (lf 73733) (lf 73733)) (lf 132503030849681) (lf 1080987069898653840) (lf 62129856946257)) (node (node (lf 83418980840616371454885892) (lf 117659958689846) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4094124059) (lf 16980386011) (lf 2056315)) (node (node (lf 999903581619568790) (lf 139653278580836) (lf 999903581619568790) (lf 999903581619568790)) (lf 565315) (lf 6913040483) (lf 3350935)) (node (lf 15637749925) (lf 1695939) (lf 1117024664621465768) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 1695823) (lf 110016824881924623630630988)) (node (node (lf 113811198713999) (lf 876579) (lf 113811198713999) (lf 113811198713999)) (lf 12550840499) (lf 14564368581) (lf 1007699)) (node (node (lf 12282159251) (lf 1925187) (lf 12282159251) (lf 12282159251)) (lf 12685107381) (lf 1135030265628426396) (lf 2089087)) (node (node (lf 303139) (lf 139654889193596) (lf 303139) (lf 303139)) (lf 125908377182341) (lf 9003056068993060733092) (lf 3178789))) (node (node (node (lf 10000375941) (lf 13087408144) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 13893165199) (lf 1957999)) (node (node (lf 1204243) (lf 14228455508) (lf 1204243) (lf 1204243)) (lf 9002857884217955877012) (lf 118211661586583) (lf 2056403)) (node (node (lf 2147647496) (lf 15772319828) (lf 2147647496) (lf 2147647496)) (lf 69823216705591) (lf 123710025162959) (lf 141304359002361)) (node (lf 125905424130181) (lf 127007486173319) (lf 9076870068535266394278) (lf 3326251))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 62128917192721) (lf 140203907735727)) (node (node (lf 5704425491) (lf 123157382692916) (lf 5704425491) (lf 5704425491)) (lf 16711606453) (lf 6376087635) (lf 16712130791)) (node (node (lf 10537361549) (lf 15033262176) (lf 10537361549) (lf 10537361549)) (lf 17114325175) (lf 6510329936) (lf 17249018081)) (node (lf 127005338427527) (lf 57179973910536) (lf 132506789404901) (lf 3326271))) (node (node (node (lf 79174032212100) (lf 12214255651) (lf 79174032212100) (lf 79174032212100)) (lf 11879686289) (lf 5704933395) (lf 508966138500743216)) (node (node (lf 99516339626117) (lf 12214689846) (lf 99516339626117) (lf 99516339626117)) (lf 12819325107) (lf 16980336797) (lf 8523833435)) (node (node (lf 1318945) (lf 136354877866086) (lf 1318945) (lf 1318945)) (lf 1614019) (lf 1876069) (lf 3227925)) (node (lf 8560081976655523119240) (lf 1925339) (lf 909419) (lf 3162451)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 6375989319) (lf 139104396091621)) (node (node (lf 26940249612297) (lf 16107044899) (lf 26940249612297) (lf 26940249612297)) (lf 12550824083) (lf 9002984002601856041108) (lf 679987)) (node (node (lf 14429642887) (lf 16107724912) (lf 14429642887) (lf 14429642887)) (lf 139100906021045) (lf 53332690001999) (lf 69827176546366)) (node (lf 1351843) (lf 1026937276495052932) (lf 61029808365607) (lf 3326245))) (node (node (node (lf 13221666949) (lf 9664552976) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 8781650092566125265038) (lf 69826572574799)) (node (node (lf 5570224147) (lf 15436415078) (lf 5570224147) (lf 5570224147)) (lf 34638307581975) (lf 9076770979996205891734) (lf 1728691)) (node (node (lf 10537361555) (lf 139652204838996) (lf 10537361555) (lf 10537361555)) (lf 1564859) (lf 15101321423) (lf 141304358969585)) (node (lf 8412526040113556504708) (lf 1035945575395639430) (lf 9076870067985174806694) (lf 3260721))) (node (node (node (lf 13355901063) (lf 125354795368476) (lf 13355901063) (lf 13355901063)) (lf 62125695688721) (lf 132506252353741) (lf 131407143362735)) (node (node (lf 3557007381) (lf 15772057652) (lf 3557007381) (lf 3557007381)) (lf 1482921) (lf 1827035) (lf 17114783927)) (node (node (lf 12684861581) (lf 138553498501216) (lf 12684861581) (lf 12684861581)) (lf 2105535) (lf 15101321433) (lf 3187075)) (node (lf 92919941079177) (lf 745551) (lf 132506789404841) (lf 3293509))) (node (node (node (lf 86321394720901) (lf 1335363) (lf 86321394720901) (lf 86321394720901)) (lf 16174686377) (lf 102157552558725185994768402) (lf 141303419363537)) (node (node (lf 954862087519248530) (lf 138550679928886) (lf 954862087519248530) (lf 954862087519248530)) (lf 16845856923) (lf 16980385997) (lf 16980598971)) (node (node (lf 6509830161) (lf 16108052592) (lf 6509830161) (lf 6509830161)) (lf 1613893) (lf 59930162274341) (lf 3277079)) (node (lf 483375) (lf 7315529805) (lf 1958123) (lf 3211615))))) (node (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (lf 1532077) (lf 14027432077) (lf 62129722662989)) (node (node (lf 918828891648401540) (lf 14362632278) (lf 918828891648401540) (lf 918828891648401540)) (lf 3691421747) (lf 14430134419) (lf 9445818464107210014928)) (node (node (lf 5838659603) (lf 14362894422) (lf 5838659603) (lf 5838659603)) (lf 68723570860061) (lf 16980287645) (lf 2072701)) (node (node (lf 1319057) (lf 17046683755) (lf 1319057) (lf 1319057)) (lf 5704818693) (lf 125909316706469) (lf 3326235))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 11879686285) (lf 4058707078566841466894) (lf 132507057627309)) (node (node (lf 114908697059465) (lf 16912769148) (lf 114908697059465) (lf 114908697059465)) (lf 33538661720085) (lf 51682885648406) (lf 2007251)) (node (node (lf 1543675913) (lf 17046683715) (lf 1543675913) (lf 1543675913)) (lf 16980091053) (lf 12913153249393756520526) (lf 141304358953199)) (node (lf 55528894341157) (lf 5839052807) (lf 468430992672604198) (lf 3309863))) (node (node (node (lf 2617319431) (lf 139647641436176) (lf 2617319431) (lf 2617319431)) (lf 7449600047) (lf 6510223437) (lf 110620845065368920025317422)) (node (node (lf 10403111059) (lf 16912810108) (lf 10403111059) (lf 10403111059)) (lf 12282388647) (lf 136904298930391) (lf 16980549861)) (node (node (lf 981886983818403986) (lf 15772336214) (lf 981886983818403986) (lf 981886983818403986)) (lf 17114325167) (lf 140202699579599) (lf 17249067233)) (node (lf 10846928735012479320070) (lf 7047012361) (lf 66528037642343) (lf 3277117))) (node (node (node (lf 1140924423) (lf 136349911810076) (lf 1140924423) (lf 1140924423)) (lf 132503030849705) (lf 1008921229322190992) (lf 9372022478413690945710)) (node (node (lf 29139004465157) (lf 12214362166) (lf 29139004465157) (lf 29139004465157)) (lf 1531963) (lf 14967070875) (lf 16712130793)) (node (node (lf 12819030159) (lf 131956697071716) (lf 12819030159) (lf 12819030159)) (lf 2105521) (lf 15101206689) (lf 3293443)) (node (lf 11879653541) (lf 1679555) (lf 136905372803241) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 1941709) (lf 62129722466349)) (node (node (lf 9731956871) (lf 15302156388) (lf 9731956871) (lf 9731956871)) (lf 3691405331) (lf 46734747664404) (lf 9445818464106941382832)) (node (node (lf 47832446984211) (lf 15302418532) (lf 47832446984211) (lf 47832446984211)) (lf 68723570745373) (lf 1135030266031145116) (lf 8389607484)) (node (node (lf 15100813469) (lf 139654083887216) (lf 15100813469) (lf 15100813469)) (lf 97926681115943859833552900) (lf 9003074085041039229124) (lf 3277089))) (node (node (node (lf 10000343173) (lf 98965710602256) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 14027448463) (lf 8855504637150434525356)) (node (node (lf 7674638256168252850316) (lf 12215189558) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32988905898004) (lf 122610110881991) (lf 2023635)) (node (node (lf 2147663892) (lf 125358553464916) (lf 2147663892) (lf 2147663892)) (lf 139100905971869) (lf 123710025195735) (lf 9445881521099197104318)) (node (lf 95119098552453) (lf 98531217821735768159698950) (lf 127008828350631) (lf 3244331))) (node (node (node (lf 4765048839) (lf 98966515908636) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 7584096337) (lf 132507192058063)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 9076653868811560468630) (lf 136354476007638) (lf 16443547829)) (node (node (lf 33537319477269) (lf 139652339056726) (lf 33537319477269) (lf 33537319477269)) (lf 17114325179) (lf 9371954918371161194702) (lf 17249050849)) (node (lf 127005875314855) (lf 43985163288584) (lf 7584161893) (lf 3244351))) (node (node (node (lf 139273) (lf 1376419) (lf 139273) (lf 139273)) (lf 11879686313) (lf 1728595) (lf 508967238281003088)) (node (node (lf 99516339626131) (lf 123157516910646) (lf 99516339626131) (lf 99516339626131)) (lf 8254890043) (lf 15101288605) (lf 8523849851)) (node (node (lf 999903581619568782) (lf 15435915366) (lf 999903581619568782) (lf 999903581619568782)) (lf 581699) (lf 106993846205060452603936802) (lf 3178765)) (node (lf 128104447385737) (lf 1794255) (lf 1117024664621449384) (lf 3260747)))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 5436465223) (lf 110016382146554406048989228)) (node (node (lf 13892968591) (lf 1925155) (lf 13892968591) (lf 13892968591)) (lf 12148170899) (lf 16443449557) (lf 1007667)) (node (node (lf 14429642899) (lf 1597547) (lf 14429642899) (lf 14429642899)) (lf 12685107357) (lf 1826911) (lf 69827243532351)) (node (lf 319523) (lf 1026937276964839618) (lf 9003074083391570215076) (lf 3195173))) (node (node (node (lf 11074117765) (lf 116557896908816) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 16040845519) (lf 69826572574823)) (node (node (lf 1543675923) (lf 14362673238) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 9076798002144061571270) (lf 2056371)) (node (node (lf 1270046982634954770) (lf 131955623329876) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 69823216672815) (lf 140202833862871) (lf 141304359002353)) (node (lf 125906229502117) (lf 127008023044231) (lf 8781695141208057757862) (lf 3178801))) (node (node (node (lf 11208351879) (lf 116558702215196) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 132506252353743) (lf 132507191861423)) (node (node (lf 29139004465171) (lf 125356405981236) (lf 29139004465171) (lf 29139004465171)) (lf 1499305) (lf 8255168603) (lf 16712130775)) (node (node (lf 12684861595) (lf 15772418144) (lf 12684861595) (lf 12684861595)) (lf 17114325167) (lf 6510329888) (lf 17248952545)) (node (lf 6715398561535624495238) (lf 647245) (lf 136904835916005) (lf 3350935))) (node (node (node (lf 92368171745412) (lf 12215148598) (lf 92368171745412) (lf 92368171745412)) (lf 16174686381) (lf 6107619411) (lf 141303419363565)) (node (node (lf 117108525670533) (lf 15772074038) (lf 117108525670533) (lf 117108525670533)) (lf 12819325083) (lf 15101239501) (lf 8523833403)) (node (node (lf 2214830097) (lf 138553901154406) (lf 2214830097) (lf 2214830097)) (lf 1630403) (lf 59930162520133) (lf 3277077)) (node (lf 385069) (lf 1053962173398220994) (lf 876643) (lf 3227987)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 7449731143) (lf 132507057823949)) (node (node (lf 44532435656713) (lf 16107462768) (lf 44532435656713) (lf 44532435656713)) (lf 6863008549520194945170) (lf 1761367) (lf 67076786634802)) (node (node (lf 14429905047) (lf 16643981379) (lf 14429905047) (lf 14429905047)) (lf 12685058221) (lf 69825498701911) (lf 69827176415294)) (node (lf 1368227) (lf 1630279) (lf 56631493189671) (lf 3162407))) (node (node (node (lf 13221798021) (lf 15771762704) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 1712209) (lf 69826572574767)) (node (node (lf 3025491222364862709779) (lf 1376363) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 34088551858214) (lf 9076798002144061472918) (lf 9224480056518695862450)) (node (node (lf 12550643867) (lf 123159664394326) (lf 12550643867) (lf 12550643867)) (lf 17114325179) (lf 17114603743) (lf 141304358969569)) (node (lf 1368103) (lf 5436399685) (lf 1908841) (lf 3309873))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 1369121227842879504) (lf 123709085556881) (lf 140203773255855)) (node (node (lf 5704491029) (lf 131953475846196) (lf 5704491029) (lf 5704491029)) (lf 2039989) (lf 1794259) (lf 16577781975)) (node (node (lf 6936696433977169445004) (lf 139653010145376) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819243169) (lf 15101272273) (lf 3195139)) (node (lf 11879653543) (lf 876623) (lf 136904835915945) (lf 3342661))) (node (node (node (lf 95117487743109) (lf 1597603) (lf 95117487743109) (lf 95117487743109)) (lf 132503030800529) (lf 14430150867) (lf 141303419347153)) (node (node (lf 954862087049461892) (lf 139650191573046) (lf 954862087049461892) (lf 954862087049461892)) (lf 9224227824150620029082) (lf 15101173917) (lf 17114816731)) (node (node (lf 1297089471455658000) (lf 16643981419) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 5704884293) (lf 486445941139456068) (lf 3293463)) (node (lf 876591) (lf 7315497029) (lf 1925347) (lf 3244383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12924cbc3a50949 0x23e24ccc3ab0a3a 0x1c7a4cdc8f30b8e 0x11c4253499d8dde) (w 0x8ac116815e933f 0x1c2c34a848a8457 0x268e1a382149343 0x1a5438f49a5867e)) (q (w 0x26a607282aa934f 0x151c25b49ab850e 0x1a6c16149ad8db6 0x39409749af8b4e) (w 0x164c35285989363 0x1d743ca81ac8b27 0x2622ccc0090eb6 0x1aec2da49b384ae))) (q (q (w 0x43409749b58d62 0x26e631b871c936f 0x26ee35786b50e51 0xb024dec06f0265) (w 0x14cc1fb49bf8d2e 0x1a7425345338a7a 0x270e14382c09383 0x12ea4e2c4710919)) (q (w 0x1b7c1dd49c78db6 0x12fa4e4c4b90976 0xaaa25cc4b90d5e 0xb240ec44bf81ba) (w 0x20743d246af849e 0x238c30e88d68f4b 0x62c4ae49cb91be 0xcf41a28214939b)))) (q (q (q (w 0x27462b685a2939f 0x26524e9c18b12b5 0x9624eac7410e96 0x209c3f549d78caa) (w 0x276e36286ea93b3 0x239423f854b138d 0x19ca4eec8d311a2 0xd2439649df8b8e)) (q (w 0x278e34c84a493c3 0x27961a4834111fd 0x163a4f3c6990b05 0x1bbc38d49e98c3a) (w 0x27b629c84ba93d7 0x12944f7c6950e35 0x27ce238848e93e3 0x1c4a4fac6ef0e39))) (q (q (w 0x170c4a849f78df2 0x1e06413878093f3 0xab24fdc26f0429 0x90415f49fd850e) (w 0x1da43bf4241848a 0x1b2c36488d0848b 0x1dfe31b89de8ed3 0xf8c3d988050fe1)) (q (w 0x10944f849ff8402 0x1db43da44218842 0xd240b844258402 0x27c634d85828f6b) (w 0x1c823bdc8230ef5 0x14141fb4a018c6e 0x248400e4a0389e6 0x4f406649219146))))) (q (q (q (q (w 0xd361a68214940b 0x123a503c6f50e3d 0x1ecc1004a098d3a 0x282e0a0816a8f67) (w 0x283626e840907ed 0x1ed60c5853f0f69 0xb7c0eb820d053d 0x1c3a507c19f05c6)) (q (w 0x1f40544a11861a 0x28560e788b69427 0x1c12506ca0d0939 0x83c10684e50e4a) (w 0x285e377870e8e4b 0x153a4e4ca0d1391 0x5c40b4843109ce 0x153e38186be89cf))) (q (q (w 0x1562381c69d0555 0x3144e44a0d889e 0x1b141638a0f0192 0x83438249c988fe) (w 0x28660cf81d70e82 0x206250dc17502e1 0x287632383e313b2 0xf3250fc3771405)) (q (w 0xa1c15f4a2186fa 0x289637c87289447 0x1ebc513c8230ec1 0x8bc3184a298012) (w 0x852515c58f0b2a 0x1fb218ec31d065a 0x289e1f18009144e 0xaa2516c3951455)))) (q (q (q (w 0x147c2524a2f850e 0x28ce1c2848a9463 0x122a51ac4711461 0x1a6c15f4a3786fa) (w 0x1dae3b6876a9473 0x122c3b6c6990afd 0x28f6301870a9477 0xa6435f4a3f8dde)) (q (w 0x1afc27487049483 0x5c406384b5141e 0x48a25ac05f02de 0x1bbc3854a43818e) (w 0x291e2278554948b 0x123237dc6fb0d7d 0x132c3754a4981d2 0x12d60c184b49497))) (q (q (w 0xee2526c3331445 0x29462188a4f86ee 0x22da529c2e3115d 0xc041b44a5585c6) (w 0x2966227855a94af 0x1a24214862707ed 0x75a52dc3770d1e 0x8a43434a5d85c6)) (q (w 0x1a8c3754a5f8d1e 0x2986398872b095e 0x298e36284c50dd5 0x298412782c914b9) (w 0x1cc2164c05f033e 0xb241dc84310692 0x16b42d8805f06ee 0x297c31942c98daa)))))) (q (q (q (q (q (w 0x77c0eb4a618d0e 0x1c0410a4a658496 0x28540cf8a5c94cf 0x28540e588b6942b) (w 0x4342554a1580be 0x147c534c8af14bb 0x2972535c8c9073e 0xb645354a5d8a3e)) (q (w 0xa1c1614a15942a 0x28561718a1494db 0x298c537c2e31169 0xb242d686d5142a) (w 0x29c622a8558942b 0x237a539c3850921 0x37c4274a758d12 0x29e621f855a94ef))) (q (q (w 0x23c253dca3d0b21 0x3945394a7d94e6 0x1d8c3b0800894ff 0x1d8e18089aa8ec3) (w 0x163a53dc6c314f5 0x60c0b84a818d86 0x2a1617188c89507 0x119c3434a878592)) (q (w 0xab434e848c9513 0x2a360be855a9517 0x834128824f0969 0xc3442682d903ae) (w 0x1b0c37584af0e1e 0x230445b8a7f1176 0x39454386ef138a 0x16b402f819f0daa)))) (q (q (q (w 0x285417187070b5e 0x13a406644b58592 0x6e435f801d0e0a 0x83c10682b10566) (w 0x1c1427481728563 0x6ec0068a0f0d7e 0x83c128824f0562 0x67c0eb8203041a)) (q (w 0x18ca547c6c30e0e 0x2a46344868f080a 0x230c549c6050e15 0x80c1258a91152b) (w 0x232416a86ef03ae 0x1c1c0cf88c1115a 0x81c382424b9176 0x1afc46e81bb07d2))) (q (q (w 0xfc16382d50732 0x180c2c8858f151e 0x1c1c0cf86ef0e16 0x180c1be89a0951f) (w 0x75c15885910b2a 0x67c54788e505aa 0x5b2158c4890e0e 0x12c41584a8f827e)) (q (w 0x1bac26584ad095e 0x16bc2a886d506ee 0xb8c25a824b0912 0x16b42d882c9142a) (w 0x17c12586c300be 0xb2417185b10b5a 0x12142a7424b896a 0xb261c288d68563))))) (q (q (q (q (w 0x4ba256c6030d15 0xe1447844b58206 0x28561ff870a8a9f 0x124254bc43f0d15) (w 0x72c10a4a99819e 0x18143a988de9537 0x3944fe4a9d91ae 0x28a65148200953f)) (q (w 0x124254eca9d0e15 0x1bbc54e8aa181ca 0x22ea54ec24b070a 0x2a7654e8aa385c6) (w 0x6ec01f8a3d1501 0x67c16c81d70406 0x28f63778a7b03b6 0x2a7253dc2e31159))) (q (q (w 0x16bc2d6805f147a 0x83416a81d6947b 0xa5c1f486bf0e0a 0xfc00e8399090e) (w 0x67c1bb8a810b22 0x5ca54ec6c300be 0x1c9438284e9022e 0x75c1068251049e)) (q (w 0xb5438a8707033e 0x7424382970d7e 0x67c36a85950372 0x1d4c31847258d86) (w 0x102c16a81d70406 0xddc2fd82e10e4a 0x16bc2d6805f033e 0x1c9651e824b0e0e)))) (q (q (q (w 0x6cc1cc83eb1539 0x1c945408591007e 0x1b541bb8715147a 0x1c1c24485af0b5a) (w 0x296446147258d86 0x2a962278a8c953b 0x2322553c4510ab5 0xa7435f4aa98e82)) (q (w 0xb8c5544aab8e02 0x25b2392c24b0e4a 0x113c1e64aad94e6 0x28f43a08aac955f) (w 0x1c9412582a101ca 0x1ebe3d782008e4b 0x2ab624686950e15 0xf8a558c6930afd))) (q (q (w 0xc5410a47ed8fda 0x28f616f8a3c862b 0xc6e195831b0429 0x122c195c6950e1d) (w 0xb861708aa89567 0xb86170874111c9 0x1c961258725147a 0x28f61c285cf0799)) (q (w 0x231a554c62d0b21 0xb645074ab585c6 0xc403b4a0f8d7e 0x2ade07282ac8063) (w 0xa7a53bc0e514ed 0x4fc17f40cb8196 0x20b255dc2151573 0x2afe09a8abd80de))))))) (q (q (q (q (q (q (w 0x286c0728171030e 0x75c128824f115a 0x12bc25882df05b2 0x67c36a874b0dd6) (w 0xb8c36085ad00be 0x286e315859084a3 0x22560c6970e3d 0x5b23adc75d0eb6)) (q (w 0x94455a475d827a 0x5e42ab42518e4a 0x2b0e08684a88e4b 0x2712562c3430e55) (w 0x40c2554ac781ca 0x2b2e3778a929593 0xb82533c60114cd 0xb86238839f1462))) (q (q (w 0x2b360ca8199156d 0x92c52a8ac705c1 0x1d2c170cab504a2 0x2b460a083f6959f) (w 0x2992569c6f90e55 0xccc1624a65833e 0x1b045678a4a95ab 0x1b54244825105c2)) (q (w 0x22da128c5ad0aa2 0x1b0437584c514d6 0x75c12788b515a6 0x67c36a82e305b2) (w 0x9442d885ad00be 0x292e08682c285c3 0xb82535c2d5115d 0x1a7416142e18e96)))) (q (q (q (w 0x2b5e0868acf8952 0x1cca56cc3950b29 0x38409a4adb86aa 0x9461288a6e95bb) (w 0x75c1078a031099 0x17c0cf837705c6 0x280c5088ab49407 0x1afc2708a189407)) (q (w 0x272250cc2e31392 0x1bb437786bf130a 0xec4262847f1406 0x16bc02f86d506ee) (w 0x272612886c505c2 0x280e4a68a5d11f9 0x295256fc05f149d 0x2b861cf89c914ba))) (q (q (w 0x4fc38280cb0d7d 0xfbc21a843102e6 0xccc508885115be 0x12ac4ce846f0206) (w 0x23dc476851f1462 0x272450186ef15c2 0x67c36a839f0e2a 0x1b1416f82e10b5e)) (q (w 0x20405749c984a2 0xaac34b870e9407 0x27243a088fe95c3 0x2b9656b894e95c7) (w 0x2b9e06e830d0555 0xec45724ae9850e 0xe7c574886b143e 0x27544c48251037e))))) (q (q (q (q (w 0x27264e48ae30e82 0xd040b849d585b2 0x22dc28f88c8943f 0x120c14d86be95c7) (w 0x28160788a0495cb 0x2bae16f89d51159 0x290e0b78a4302e1 0x232a576c34f0e65)) (q (w 0x73c4e488d315ae 0xb7c1cf81bf15d6 0xb6c46349c98762 0x6fc56b88fc95d7) (w 0x27241258aeb129a 0x92e170839f0762 0x27261bb8a630771 0x237450c82db1159))) (q (q (w 0xee423f84c513aa 0xb7c17085af06ee 0x94412589c90d8a 0x92e36a805f0b5a) (w 0x2c4054840708c9 0xc3407482aa84a3 0x30e061816a85b7 0x1afa170c47f0975)) (q (w 0x1c3217ec2fd05f6 0x1ff21dcc60d0616 0x14b42d7c3e313b2 0x27563808aec9393) (w 0x2b4218ac31f0629 0x14cc0b8816d086a 0x1d544af453386ee 0x16424ecca870496)))) (q (q (q (w 0x127250cc5950816 0x1d044ec4ad188fe 0x1a6c2c049d9950e 0x1a3c2028688950f) (w 0x132e1d884ca95af 0x12a4575c6990b45 0x2bbe22983d295db 0x1c6a578c0910161)) (q (w 0x15c42dc4af38c6e 0x85257ac6d50bae 0x14d425b4af78cb6 0x121429784b695f3) (w 0xc8c4c2831495f7 0xc5c192821495fb 0x2c0629f872c95ff 0x27fa581c4330cc9))) (q (q (w 0x169a582c6410c86 0x15c42da4b078d32 0x2c2e34985a29613 0x15a2586c3bf0915) (w 0x14d42b44b0f8a72 0x18143864b1188ae 0x2c5630285849627 0x12a258bc09104b1)) (q (w 0xe942554b19960e 0xb8626182e09637 0x93c166805b03ad 0x2c7630e8712859b) (w 0x2c7e49b86371261 0x16e2590c3a50951 0x1acc3954b2380aa 0x2c9e1be83d4964b)))))) (q (q (q (q (q (w 0x16f2594c45307a9 0x104c0444b2b8dbe 0x1dae3b58008965b 0x16e2597c6d90b69) (w 0x2cc62b885d50dbe 0xd32599c3a50b51 0x115c347434d86a6 0x2cd6301868c86a7)) (q (w 0x19c259bc56d0b49 0x114c33a4b398c6e 0x2cf62b685a69677 0x299c3954b3f874a) (w 0x14c02b80a89683 0x2d161268a669687 0x2d1e19383190429 0x299a5a4c5710b65))) (q (q (w 0x2d2e398872d0caa 0x1bb416083330e59 0x268c5a54b4d8d2e 0x268e36c864d13aa) (w 0x1cb25a7c6b30b2d 0x2d465338215069e 0x1cbe39786ab0e61 0x26ca398c38512d5)) (q (w 0x67c16649b38876 0xa7e0d0829e859b 0x199a382c6010e09 0x17f433146678bfa) (w 0x19862fe86608cc7 0x15ca1ddc3770775 0xdd41cb457386f6 0xe661ba8398872f)))) (q (q (q (w 0xe721cdc3750735 0x67c0eb439d86ea 0x7660cf81d883af 0x19921dec3770779) (w 0x17ec31746658bfa 0x18c62fd86308c5f 0x6ea319c5fb0c65 0x6740de41bb833a)) (q (w 0x1abe0cf86ae837b 0x32a531c6d714c5 0x17f458140cb85f6 0x18562f9861485f7) (w 0x186230dc5f30c35 0x17cc30b46198be6 0x71e0cb81c68c2f 0xa420e4c1970391))) (q (q (w 0xdc423e42918332 0xe3e1b6838e88fb 0x6aa1d7c36f075d 0x17d432441ab832a) (w 0x192e2fa864a8c93 0x191a322c5f50c89 0x17dc2b746478bea 0x6b60ca81ac8adf)) (q (w 0x2b6250dc6c71435 0x171459f4ad98d9a 0x296e1048a5a9607 0x1082299c1850a65) (w 0x1b3451644218a4a 0x2c162fa8b04945b 0x222ccc1950b31 0x1d7c00447678ece))))) (q (q (q (q (w 0x263b280088ebf 0x8023b2c7ab0401 0x1ec410047ab8f5a 0xa463e182908403) (w 0xf8a3d6c7e907c5 0x1fbc1f147b18fd6 0x1fa63f883e28f87 0x11f21f1c7f307c5)) (q (w 0x1fe423e47eb8fee 0x1fc63fd847c8fdf 0x15ba23ec7f508f9 0x203c2b747f39016) (w 0x1fde406856e8feb 0x1de22b7c8090add 0x20943cf4779904a 0x1f8641287e08f3f))) (q (q (w 0x1eb23b2c8250ec9 0x209423e47ad904a 0x15be412856e88fb 0x1d7a3cbc8270f2d) (w 0x209c3d5475f904e 0x1ec641387b08f57 0x1e623bac8230ee9 0x208c3d147999046)) (q (w 0x1f6e41187da8f47 0x1faa3f2c8230fc9 0x208c3f947eb9046 0x1ef640e87bc8fe7) (w 0x802004c81d0011 0x20743e14201903a 0x1e1640287848f87 0x1f723c8c8050f21)))) (q (q (q (w 0x201440147dd900a 0x1d9e40287668ff3 0x1f523f4c8050fd1 0x1f5c3ce47d58fae) (w 0x1e1e3eb87868f3b 0x1f2a3d4c7d70f51 0x1f5c3c947cb8fae 0x1f063eb87c08f27)) (q (w 0x723ebc9190039 0xde400e43ed87da 0xdd61ba801c86f3 0x723fdc87b0039) (w 0xdac00e4803922e 0xdde1bb801c86d7 0x721bdc37b0039 0xfcc00e43e787ce))) (q (q (w 0x2016459801c87e7 0x72404c90f0039 0x249400e480b9206 0x203e494801c901b) (w 0x7240ec91d0039 0x23a400e4823920e 0x209e489801c904b 0x7243dc90b0039)) (q (w 0x20d400e48b3919e 0x7642a801c906b 0xfda00dc01b07ed 0x441fb485590fe) (w 0x5e00b83f68023 0x1f5a1fbc89b10a9 0x68c2b947d79136 0x32e0d080ca8ae7)))))))) (q (q (q (q (q (q (q (w 0x200a3fdc1930ff5 0x21f41b548039132 0xdee0d1837a86d7 0x1fda3fac19b0fe9) (w 0x66c2b747f78336 0x1fce0cd87f28adf 0x2022402c86f1009 0x220c4054809911e)) (q (w 0x2036453880c9017 0x2072407c8ab101d 0x221c411481d913e 0x209643b88249047) (w 0x21ea413c893104d 0x21cc45948559116 0x20ae415883490f7 0xab200ec84b0039))) (q (q (w 0x180c2cb48358d36 0x1b3424e86b90e22 0xa2c1448a2890ff 0x5c00d89209167) (w 0x16e2467c9810022 0x240e0e788e98dc2 0x2362483c2870555 0x1934344490b874a)) (q (w 0xe9c3b0490f8bba 0x244e25384ab08f2 0x245e46f863711b1 0x23c248cc5d112d9) (w 0x1744497491d8ba2 0x170c2e68972924b 0x28a62e888d69253 0x2cea59fc5d112d5)))) (q (q (q (w 0x72c5334b3b8ba6 0x243c39585b50c42 0x178c2b886d90c9a 0x2d5631a871c96a7) (w 0x2d5e2c086930e15 0x289e23a8473144d 0xf525acc0df0921 0x28241554b5b889e)) (q (w 0x2d7637c872c9413 0x9a613a82690429 0x281a5afc1050ec1 0x11341f14a078a36) (w 0x181c3374445888a 0x2d8e06d813496c3 0x9a437e82951571 0x17d4338429586d2))) (q (q (w 0x45c0664b658be6 0x4f414b80cd890e 0x9a4421429781de 0x1df25b3c8a31302) (w 0xb023bec1130012 0x205430d4b69824a 0xffc2484b6b8fd2 0x2dbe14782c096db)) (q (w 0x15dc34f4b71820a 0x2dd628d855696e7 0x12425bbc6db16b9 0x15ec34f4b798056) (w 0x2df634e82c096f7 0x24c0574b7f891a 0x2e0e04781709703 0x1cec2a5834916ed))))) (q (q (q (q (w 0x1dde0048776970b 0x2e1e2a48543119d 0x15b45c4c6370b45 0x2e362be86749717) (w 0xafa5c7c07d0165 0x5c4074b918d2e 0x2d725c9c9890022 0x180c3374b958e76)) (q (w 0x2e661a48368972f 0x23c5cdc0810151 0x2e7e226855a973b 0x2e862f985f50cdd) (w 0x6540cd85811119 0x2d7e0848b5e9747 0x2e9639d834916b9 0x15fa5d3c6370cdd))) (q (q (w 0x24344918ba98c0a 0x260a5d5c36d06e6 0x2eb62f985f90e1a 0xc425d7c6ef1625) (w 0x2ece3d68bb18f8a 0xba419d82010fa1 0x2ede1998368976b 0x1a7a5dcc5f90e15)) (q (w 0x1bcc3874bbb851a 0x1cca5dfc307177b 0x4744904bc18692 0x8f438e4bc3822e) (w 0xdb42454bc58476 0x8f43904bc786e2 0x60c5cc4bc98476 0x1eb440886189797)))) (q (q (q (w 0x273c1b44bcd8be6 0x2f461cf83d2979f 0x8ec11c8b911789 0x2f4e3a28b989723) (w 0x2d725eac7371449 0x17dc2c04bd786aa 0x1f063e083e297b3 0x2f6e11d82390589)) (q (w 0x1c425dcc5f31771 0xe2c51d4bdd8436 0x61c5e94bdf8c22 0x1dde3bb80ec97c3) (w 0x169a5f1c18317a5 0x15b42c04be5809a 0x12441c58a2697cf 0x168a5f4cbc7091a))) (q (q (w 0x2f925f5c41d0846 0x152c4ca4be58096 0x211c0c38bce97db 0x1a3a5e7c8ab1312) (w 0x15b42bf4bef8c9a 0x248c3a6891a97e3 0x17e42fa871a97e7 0x1cec3a6898e97eb)) (q (w 0x26343a2899497ef 0x19343974bf797ee 0x2fee2b68be497f3 0x14842ac841b0e35) (w 0x2f662f98bd897fb 0x1dda5ffc44107a5 0xfc1ba4c01816e 0x301622883d49807)))))) (q (q (q (q (q (w 0x4400d80171011 0x2f7610e8bdc980f 0x2bf2604c3fb0915 0x300a57ec323114e) (w 0x145c25c4c03833a 0xfec1fe8a3a9817 0x302e1cf8c0a981b 0x27864ca8bed13c1)) (q (w 0x263a607c81b0c8d 0x15fa608c8470502 0x1c72609c5f30bee 0x18944fb4c158dee) (w 0xcb6365832d182f 0x2ba60cc3750939 0x116c0574c1b82aa 0xec421e4c1d8126))) (q (q (w 0x1524049845b0c9e 0xfec1fe89a0983f 0x2d2c13b83689843 0x308e3a283490306) (w 0x30963f488150c2d 0x20843234c278446 0x20431282349853 0xb3616684c09857)) (q (w 0x30b632881d30b69 0x208a196c7370659 0x251c00d8011002e 0x30c63598732985f) (w 0x122a619c47f0981 0x13d44674c3588e6 0x2e1c25c4c378a12 0x26945a54c399786)))) (q (q (q (w 0x26945a04c3b8e8a 0x2d063a2827704d6 0xf4261ec3490e5d 0x61c1b44c3f8712) (w 0x18d438d4c418502 0x31161cf84b89887 0x311e24e84090735 0x155a624c6fd0e25)) (q (w 0x18943894c4b8832 0xf4218ec215063a 0x5c6014c4d86fa 0x3146008839a989f) (w 0x16ca629c49d0812 0x1fa262ac7290d66 0x1fb262bc5210a36 0x2e4a62cc5210a36))) (q (q (w 0x24f25c9c9890036 0x152c4934c5b8a96 0x317e302867498bb 0x1192630c4330e65) (w 0x9ac10a4c638852 0x11442ac4c6584ee 0x31a61cf84c098cf 0x1ae42dc4c6b8206)) (q (w 0x181451d4c6d8982 0x31c6378870a98df 0xddc0d086fb07ed 0x94c0eb4c7386f6) (w 0x156263ac5b90b66 0x17fc2b94c778a2e 0x31e612a86628ae7 0x26e25bbcb77144a))))) (q (q (q (q (w 0x138438249b98dde 0x31f6243837898f7 0x2ba530c65314c1 0x32061368c7f8122) (w 0x320e32a83570e55 0x3012642c7e7075d 0x10742ac4c0580de 0x32263ce81aa990f)) (q (w 0x322e1c086110afd 0xeba646cbc71201 0xf32647c3cd00d2 0x2fac2ac4c91883a) (w 0x32561d183cc9927 0x323c1ea4c978882 0x18441c589a0991f 0x312e625855a9933))) (q (q (w 0xafa64dc1d903e9 0x7141614c9d8386 0x1ebc3b38b5f193f 0x105c2d14ca18f66) (w 0x324e6498ca38836 0x1922652c39f0799 0xb40574ca79032 0x150425b4ca98162)) (q (w 0x32b611081aa9957 0xe361c680e30921 0x1c542d989d90b69 0x10cc1dd49d98da6) (w 0xdda658c5ab195f 0x13dc27580c10022 0x143a659c05d093a 0x319a287c51507d2)))) (q (q (q (w 0xb4044451582fa 0x222016c0af0162 0x89c01a841102b6 0x127201ac0ab0162) (w 0x18844d242278d8a 0x1b643268b4098cf 0x32d61c283d09683 0x2c8a65bc6030b25)) (q (w 0x1cec569405380a6 0x12ec21883ba9647 0x32e636b8487097a 0x18e465dc3a30b45) (w 0xa0e1268282997b 0x230a65fc5cb1179 0x2c1c4cb4cc18b8e 0x330e2e988c2960f))) (q (q (w 0x92e2d9824b0b69 0x2a02662c5710b21 0x2012663c5d70ae2 0x12f2664c1150236) (w 0x3bc4024ccb88fe 0x3e40798804999b 0x3e61c28b5881e7 0x92a667c25b0ce1)) (q (w 0x334636a85d70ae2 0x109a669c63d0e35 0x18f41d084218842 0x33563cc87ec884f) (w 0x1cb266bc6d316b9 0x1bc5944cd98e82 0x33761c2848e99b7 0x332a66fc06f15dd))))))) (q (q (q (q (q (q (w 0x1db42474ccb8242 0x15b42e0858099c3 0x333607a8ccc99c7 0x1232672c5190aad) (w 0x66415f4ce789aa 0xdbc5614ce9832e 0xccc4fa4ceb86e2 0x123a677c63519db)) (q (w 0x33c61b6837101ca 0x2334679c2dd1161 0x33de377869e99eb 0x4ba67cc2e31161) (w 0x33f606f8cfb82f2 0x1a7a67fc1790ab5 0xdcc1b88d01850e 0x341632a872e9a07))) (q (q (w 0x341e397825702e1 0xdb41b785d3155d 0x5c2684c91b155f 0x19343944d0b812e) (w 0xbbc5dd4d0d8db2 0xdc41b784a885df 0x344629d872e9a1f 0x441b54d138ca6)) (q (w 0x1b7c25e4d158036 0x342e29e8d0a9a2f 0x1cba68cc53f0e5d 0x34763298d1b8a9a) (w 0x1b1c37c83270e25 0x1e640d64d1f8c56 0x12fe14384be9a43 0x4d24f6c10313d9)))) (q (q (q (w 0x11642b44d2380de 0x12ec21884bc9a4b 0x1b5c26284ba9a4f 0x34ae67889009a53) (w 0x1baa66bc73519ad 0x102424e4d2d8daa 0x34c63778af29a5f 0x34ce36a85db0dd5)) (q (w 0x15a2696c5d71a59 0x17425d4d358312 0xecc25c4d37896e 0x131469b4d39823a) (w 0x7d269dc6d708fe 0x130269ec06304fe 0x1d443754d3f823a 0x16426a0c6d7098e))) (q (q (w 0x16c25e4d438c3a 0x351e31681ba9a8b 0x31e63948c790e59 0x1302538c17d14e1) (w 0x2a9c4194d498766 0x1aac35a8d369067 0x353613e86909a97 0x34526a7c5e31161)) (q (w 0x18746244d15802e 0x345648a8d149893 0xf426a8c5710b29 0x2c726a9c36d06de) (w 0x13ec6464b1d8d8e 0x10ac216872e9aab 0x13e457389229aaf 0xa1c6468d5510a6))))) (q (q (q (q (w 0x323667988cd11ce 0x33ce1b9837119ed 0x34d216dc28705b5 0x114c3394cf78a7e) (w 0x355604180b29a6b 0xcbc58e4d5988c2 0x9f43464d5b8df2 0x168c30188b10c6a)) (q (w 0xdb41b785c30afe 0x357667c891f06e6 0x1a426afcc1f1065 0x353c30e8c4918ca) (w 0x357c4888d5d121a 0x214c0bc855b087e 0x140c27885071a2a 0x2414364891510fa))) (q (q (w 0x24245e3890119d6 0x1a2268ac8e7191a 0x12fc4294d4f885a 0xc8c19484bf919a) (w 0x248c5f98d150602 0x30ea5f9c66911ce 0x245443e820318ba 0x12fa68ac9270db6)) (q (w 0xc0468a831515fe 0x33ac482891510fa 0x317461144bf91ce 0x249c36d887d10a6) (w 0x239c25f8ceb120a 0x12fc5f0883290a7 0x155c28b8c3b04ee 0x1b6c48a885302f2)))) (q (q (q (w 0x24246758905124e 0x12fe43e88e7191a 0x12fc3778d0319e9 0x242468488e717e6) (w 0x12fe67c891f191a 0x1a22419c1a50b25 0xeec25b48538cae 0x2fce0eb85b491cf)) (q (w 0x27a262ec4850975 0x1b8c16749e98d8e 0x33d61218648991b 0x1ca256dc6dd15b5) (w 0xdbc5c44cf98a6e 0x172c2d14b8986e6 0xbfe0a182fe9a13 0x345625f82d71161))) (q (q (w 0x1d0c1f2845714c1 0x35764e082c294c3 0x5c008801b1015 0xedc63e4d5f926a) (w 0x31f636f84b90976 0x27ea6b0c24d0cc9 0x11c425449fb84c6 0x359636c85b29ac7)) (q (w 0x16d42db86df149d 0x29063708a409acf 0x35a632686d90b75 0x35ae19a833713fd) (w 0x6ea4edc4c913b5 0x90c0e34d6d807e 0x240a6b7c5a30b4e 0x182c3854d718ae2)))))) (q (q (q (q (q (w 0xf4c09485589ae7 0x32f62e48cbc9aeb 0x1daa6bbc18b17a5 0x30a6bcc0d901d6) (w 0xbdc0a340c38182 0x172c2e9897285ef 0x4344e082c09af7 0x219428389369afb)) (q (w 0xaaa6bfc0dd01ca 0x121465548b39166 0xbdc0b54cab8db6 0x36063778a1085ef) (w 0x15526c1c30b0e1d 0x9c40fa4d85877e 0x165a0d7c073035e 0x17646b84d878c5a))) (q (q (w 0xda455c89fa9ae3 0x362635d86b30306 0x1c42690cd210f5d 0x10ec3314d8b8442) (w 0x362c1544d8d84ae 0x13c2544d8b8616 0x16926c7c1110586 0x18145ab4d918c6e)) (q (w 0x365628b84a69b27 0x129a584c1d31611 0x65c16149ef93de 0x6c3fd4d978332) (w 0x21b23fdc011002e 0x1b645694d9985ba 0xffc1e64ad38c9a 0x36763e187ee9b37)))) (q (q (q (w 0x367e31a85170e5d 0xe626d0c6031989 0x1ad42604da38816 0x1ad425d4da58e66) (w 0x150c2a487fa9b4f 0x65c6c847fb912e 0x147c38d4d918336 0x1b643964da98dde)) (q (w 0x36b608184c09b57 0x36be44686051745 0x36c62db84291acd 0x293a6d9c1770269) (w 0x36de2da8db58866 0x22726dcc6350cdd 0x36ee4468ba30c0a 0x36be44685cd1b5d))) (q (q (w 0x36ea481cdb71205 0x21b26dbc5dd0bb2 0x319c4874dbb85ae 0x292c43a4b5396a6) (w 0x292e0cc81971b76 0x22345a0874516a5 0x1744448886d113a 0x225c0c985cb0ba6)) (q (w 0x319e32689d896a7 0x21c26dec1b50b25 0x18ba6dfcd99159a 0xab26e0c4130466) (w 0x366443881950332 0x371632a8b469b87 0x36426e3c26515e1 0x1b845844d918b8e))))) (q (q (q (q (w 0x319e2ed8c669613 0x21b26e4c5071091 0x1f6c62c4dcb85c6 0x372c6c888a09b9b) (w 0x1a4421686669b23 0xfc1cc4dcf8d12 0x141c56688809ba3 0x370a6e9cd9910e2)) (q (w 0x374c4248dd581ba 0x2c726e9cd9910e2 0x374c4524dd78652 0xb5c67488749ba7) (w 0x60c13e83690666 0xc34424830110da 0x366443881950552 0x18c26ecc1991ba6))) (q (q (w 0x9bc0f38591081e 0x60c6c4836903e2 0x36ec43a8ce90666 0xaa46d783010d9a) (w 0x370c06e884910da 0x65444b81930332 0x22743838d9910e2 0x372c4508dd31bb2)) (q (w 0x22820c9cdbf1102 0x64a44bcdcb16a6 0x1c1435f4b538e9a 0x362617e80cb0282) (w 0x5b40af84110ff5 0xccc08181831b12 0x21d467482c30823 0x1b3444b8b5305ae)))) (q (q (q (w 0x224444686df0ae2 0x174c2e585d1113a 0x33c1548301032e 0x2214566888108fe) (w 0xab406e88491496 0x6646e588a110da 0x1fee6cc8871032a 0x21d46cb841119d1)) (q (w 0x366436682d70ae2 0x292c44286df08fe 0x146c3f58c588823 0x292c44a8879000e) (w 0x155431a8a96800f 0x322c30180070e36 0x36dc208888d1746 0x212406782a90602))) (q (q (w 0x22240ca82ad01ba 0x2204261827d0ff6 0x1a7c5258885159a 0x66c0cc88a50dde) (w 0x22a46cc887110da 0x160c0038d848823 0x21260cd81951916 0x1c09583ff07a9)) (q (w 0x1a2c21f85550ab6 0x178c377870b0c06 0x169431a8849111a 0x1a7c20888910b4e) (w 0x65c45286ef04fa 0x6540cc82ad0336 0x2b3444084c31112 0x22146cc887110da))))))))) (q (q (q (q (q (q (q (q (w 0x2d4c45487fb1496 0x21d2208c1930e8a 0x296409282c305ae 0x6540cc82ad032e) (w 0x21c4436889d1112 0x130c20887fb9b32 0x292c4428acd1102 0x21c2208cd9910e2)) (q (w 0xb0a424cd991baa 0x10440cc819713da 0x22146df888108fe 0x21246e444119496) (w 0x36fc44084110eb2 0x224436f87150326 0x22146e5889d1b22 0x64c3ab84119496))) (q (q (w 0x27f2424c2d710ea 0x21c416b8875032a 0x111c00341959b32 0x1bbc34f85570ab6) (w 0x1044092874d114a 0x6640cb82c31b7e 0xb5c43a81930336 0x1e0ca88491112)) (q (w 0x1fea0cac7470325 0x1c45481930e8a 0x21b400388a9032a 0x64e1b987f6800f) (w 0x1fd20cac3730fe5 0xdcc2b7419786e6 0x66e23f8d288333 0x2b4a208c73b1a3d)))) (q (q (q (w 0x170c59e456f8e6e 0x1fd62e18b368fe7 0x2f823fbc5c317f5 0x1b5412547fb8502) (w 0x21263698cd88497 0x332a436c6c71891 0x1cdc6ad48718dc6 0x17062e08b8a90eb)) (q (w 0x32e243cc5c317cd 0xfc453048818026 0x22262f98b6a910b 0x2ea2446c6db16ed) (w 0x1b2c18e48918b9a 0x109e2928426863b 0x11aa14ac1830529 0x402235c46d07ca))) (q (q (w 0x16ea07ec0fd001a 0x109a080c5b70d5a 0xca414a44278886 0x11b600d8c4e852b) (w 0xae43b581970d3d 0x26741d383a5021e 0xadc25f84a5094e 0x11c41c28387000e)) (q (w 0xab22dbc4710916 0x1ce451245bb8352 0x189413c8690912b 0x227621f83d2912f) (w 0x12a2450c4091ba1 0xe94452c479020e 0x70c1748ca09153 0x27b600382c30582))))) (q (q (q (q (w 0xafa525c6dd17ad 0x1692530c2e905d6 0x28e611e823b1472 0x34bc01f858b0735) (w 0x2a5e1d285a28b17 0x4340984acd8ada 0x1be439d8daa95a7 0x2d4e4b28c06967b)) (q (w 0x1be45b5c6dd0d7d 0x2e2e34c848c96ef 0x14a25d1c107094d 0x15fa5d4c7b10ffa) (w 0x2f5e34c83810c0e 0x2f86087828f0585 0x156a5f3ca150915 0x259a5fdc45102f6))) (q (q (w 0x1afa603c5d30ba2 0x2bda391c7270e46 0x1c9e36c85bd0bfa 0x5c008801b1055) (w 0x1cd45124af7907e 0x313e26a85549893 0x32e611c82430ce5 0x2c02665c69519a5)) (q (w 0x8744444cd38692 0x1fba66cc66f0ce6 0x17c25c4ce989aa 0x15425c4d1f80b6) (w 0x45c63e4d2980a2 0x356e00c800d0a72 0x361637a85230e35 0x27fa6c8c9bf0e39)))) (q (q (q (w 0x365e00385230a4a 0x26a26ccc5d10799 0x1c58249a98512 0x1d6e003875a960b) (w 0x1d7a004c0070011 0x1c513475f800e 0x1dae003876a944f 0x1d9a3b0c0070ec1)) (q (w 0x1c3d94767800e 0x109600384248f67 0x1d923d7c0070f5d 0x1c3d54765800e) (w 0x80600382008f57 0x2fa2489c0071225 0x1c3be4be9800e 0x27fe00389fe8efb))) (q (q (w 0x30023bbc0070eed 0x1c5da4c01800e 0x2d7e0038b5e976b 0x35aa650c0071941) (w 0x1c4594d6b800e 0x35e60038d789167 0x722003c0071a41 0x1eca690c7670f4e)) (q (w 0x17642da4dab8ece 0x21126d7c571039e 0x113c4c54db788a2 0x1ebc3d181c69b77) (w 0x31263698c48838f 0x21526dfc44f0ce5 0x255c00d8011002e 0x37263b583e29b87)))))) (q (q (q (q (q (w 0x16926e5c18d06d1 0x288a6e8c2c30d36 0x2c8a6e9c1c3066e 0x37442b4dc59b8a) (w 0x37661558dd581ca 0x40454dc19f1535 0x31f41dd84b89bb7 0xaac01385989bbb)) (q (w 0x8a41b44ddf8552 0x10643374de18462 0x12926f1c63d0e36 0xaa26f2c5250742) (w 0xedc2dc4de7834e 0x1fb26f4c6df03a2 0x2b826f5c51d0a32 0xdfc6e44ded81d2))) (q (q (w 0x37c62ef88c09bdf 0x37ce143810d0581 0x25f46fac27d1181 0x37e613d88c09bef) (w 0x17ec30086c70e25 0x37f60df85b49bf7 0x36ba6ffc5d31bed 0xa044be4e018dc2)) (q (w 0x380e228844f107e 0x17ec30086c90e25 0x32961be8ca49c0b 0x16ca703c5d50b69) (w 0x17fc2fe85b500be 0x382e0f088c09c13 0x7840eb4e0d8b7a 0x34fe1db8d3e83c3)))) (q (q (q (w 0x17ec30086cb0e25 0x38462388a329c1f 0x2a22709cb050e39 0xfc41f585fd0502) (w 0x171c6fb4a898bf6 0x38566fc883e9bef 0x1afa70bc0e50261 0x11fc4734e19853e)) (q (w 0x27fa69dc6d71a76 0x1b4c3954e1b8c1a 0x1c641624e1d8e82 0x388622989de9c3f) (w 0x16843384e238c6e 0x4343028d5d0956 0x16444a3898516a6 0x1a8436d85170e26))) (q (q (w 0x388c4c4872b0e5e 0xb8c47b89811bee 0xd9c0f881e706c2 0x17f4300825b05ae) (w 0x2bdc1ad85ff0bf6 0xfac1fa83f104f6 0x37de460827d12fa 0x388e15580dd10c5)) (q (w 0x261457e873b1c1d 0xc144834e25841e 0x38a61d283cc9c4f 0x180423f86e30d7d) (w 0x38ae36882930bfe 0x25c2532c2d914c9 0x29926f8cdf71be2 0x17f46f885b51c12))))) (q (q (q (q (w 0x37dc4b886d50bfe 0x37c636c872a94cb 0x75c13d80991485 0x2661ad83f1041e) (w 0x26402b805b02e1 0x40202bc5170316 0x4346ae4099873e 0x1b7c4a3851f1487)) (q (w 0x17f408085b3037e 0x9ec41f4e098bfe 0x37fc1e988c100de 0x23da6ffca651302) (w 0xe7c2d986e11c12 0x2a244be844f1bfe 0xfd41f883eb1b86 0x25c46f889890bfe))) (q (q (w 0x18042fe835b1bee 0x43402b8d5c9513 0x1b8436f88f7128e 0x17fc08085b3037e) (w 0x17f41ad8df712e2 0x114c70a40579512 0x10fc3438a8992fa 0xe7c2fe85fb1bfe)) (q (w 0x13ec431405780ae 0x1bc09981771c2b 0xfc41fa8af7099a 0x127c0868df907d6) (w 0x3832716ca6511ee 0x17fc7168c2f0dbe 0x15c2fe8df712e2 0x38361f583f107ea)))) (q (q (q (w 0x382c2de86df099d 0x37dc4b885ff1c1a 0x299653280570bfa 0x2a266ff8df51511) (w 0x29965328df5873e 0x383627c8a451309 0x35ac212860b1851 0x261450b89ef0446)) (q (w 0x24d423b8e0d09f2 0x267c2538335066e 0x24542f885171afa 0x2bda706c10d1312) (w 0x5d40c8813300de 0x38b61fa83f107d6 0x4347168e0d0ad1 0x1a146fc84689c1b))) (q (q (w 0xfc41f583a11c1a 0xd6c6fb89711be2 0x1a1647b86010bfa 0x14e42de8d1f03c1) (w 0x2a243428c2f0dbe 0x25c42ff820f1bea 0xfd402b85fd1bee 0x78653283eb07e2)) (q (w 0x16f41cf8e031bfd 0x25c42ff85fd0dbe 0x380c2aa46859bee 0x25c46f889890a3e) (w 0x18042fe835b1bee 0x370c7058685128e 0xfac1f883f503c2 0xe7c56441e180ae))))))) (q (q (q (q (q (q (w 0x114c6ff4685859e 0x9ec13e8af712fa 0x382c2de839f1182 0xfac1f883f500ae) (w 0x78437085ff0bfa 0x15e1b38df712e2 0x26141078afd1c1d 0x16446b6858e83c3)) (q (w 0xfd638b869e86cf 0x2c8a38bc10f094d 0xedc5f94a658db2 0x2b2620c8dc89513) (w 0x2bde0868b7d1585 0x1cca57ec0e51411 0x2c8e2fe86010a6e 0x16025bec4770949))) (q (q (w 0x33e25f9c21f0446 0x33e62fe86010db6 0x239a68fc9a7132d 0x1b342c84d6d9a6e) (w 0x1f9e3b587e69beb 0x2c62583c3a5160d 0x1eba58cc3ad0222 0x2c026fbc1ab0f32)) (q (w 0x23026fcc6dd06aa 0x17c6a24dff8bc6 0x380e21288209a8b 0x18ec4ff4e0b8c92) (w 0x383e17188c09c1b 0x27ca716c6ef0e19 0x38c60728e2f870a 0x12aa719c44f0cdd)))) (q (q (q (w 0x113c1d285c91aea 0x35bc3b387a69c6b 0x38e617489fe9c6f 0x113c71dc51f0aa9) (w 0x5760ae80ae9c7b 0x38fe304860713fd 0xeea720c0e515c1 0x243c4604e4380b2)) (q (w 0x243e02b85fb0e8a 0x388e18083291c45 0x24d2722c0e519b9 0x38167118e0514fe) (w 0x17f430086dd1589 0x391e0868b1a958b 0x1cbc36d8517128e 0x17f430083490e56))) (q (q (w 0x2b1447b890f12e2 0x130c25c490f8e8a 0x40c08689470a72 0x39261998df2958b) (w 0x17f434485dd1181 0x392e02b85fb12fa 0x31641e9806d16bd 0x27d44d382c10b42)) (q (w 0xa1c48a85f11446 0x3840698ca09c9b 0xc041558de71c9f 0x3934199833506d2) (w 0x322c6e9869f030e 0xa1c70289850dde 0x25942b682dd11ba 0x10fc48a85f10bc6))))) (q (q (q (q (w 0x243c4c485bf08ce 0xfc4344897112ae 0x15c2fd85fd0d1a 0xfae4be88c107d6) (w 0x2304702c2d711ed 0x165a1f5c3eb1ca3 0xb744604e53834a 0x24674871a9cab)) (q (w 0x1bbc06985a10d3e 0x2b144c281310586 0xe141c4893509f2 0xea41cf89150ada) (w 0x1eba562c287074a 0x37fc4b24e5796be 0x395446e8ac51bff 0x243c4c483d307aa))) (q (q (w 0x25c421f86890b7e 0x1a34231883f00de 0x2b1602b85fb0bfa 0x38ac49a83851bfd) (w 0xf4c1ea83a5128e 0x1bc21f86890b7e 0x17f43468463107e 0x37fe4be80570bf6)) (q (w 0x165c24e803b0375 0x82436684c308fe 0xaaa715c5ff0bf6 0xd0414583690602) (w 0x4c409a81750efa 0x38ac49a80e5070e 0xdf44a382d70bd6 0xf4c1ea83a9074a)))) (q (q (q (w 0x2b1447b8dff11ba 0xfac231883f00de 0x16fc21f8e4b12e2 0x17ec2fe86890d1a) (w 0x383c4be8057122a 0x69454f893487d7 0x17ec2c785930d9a 0x87c3d745eb8bfe)) (q (w 0x49c5af89fd0556 0xa1c48a85f100da 0xdf42f58964958b 0x2b141e983cf0ba2) (w 0x288c1618337066a 0xa1c6f48d67037e 0xfc42fe82dd11ba 0x383c4c0843f0bfe))) (q (q (w 0x251c36f8a89073e 0x83c704839f14ba 0x17f402b868b0bfe 0x243c4c482b70bf6) (w 0xfc628f8e46841f 0x32ea544c30b1bcd 0xcd454489ff160a 0x1a7c6458c4f1c9a)) (q (w 0xa1c48a85f10ada 0x26042e586ef1ba6 0x389c5624cbb9c1e 0xc2c4f64ac5824e) (w 0x6944fe82a901a6 0x2b1416181bf03ea 0xdf41ea806300da 0x172c65d89650bd6)))))) (q (q (q (q (q (w 0xb7446e82871ba6 0x1a2c21f89150be2 0x26242fd85fd00ae 0x26041078971121e) (w 0x2302107c8c11c1e 0x83c72845eb85ae 0x1d344c2875712ae 0x1dac3f8420f92fa)) (q (w 0x328407085ba8fe3 0x5b428b899d066a 0x1f5c05a8117027a 0x2cc058807d011e) (w 0x60c41f81f306ba 0x374c4a384511512 0x38141f88cbb050e 0x24542f88d8110c6))) (q (q (w 0x1f5e4b8898900ae 0x20fe2c18cad0afd 0x25943eb82dd11b9 0x261434185dd0bc6) (w 0x1d5c4ab890f0e9a 0x243e0698dc88faf 0x23024f6c2890551 0x83e4be820f0fae)) (q (w 0x1f5e29086410e35 0x3002107c20f07d5 0xe1450443eb8052 0xe1461a497d81ca) (w 0x11dc29184a49513 0x1d944084c01874a 0x32ee145877c995b 0x120c14d81151409)))) (q (q (q (w 0x2816223855a822b 0x218a6f3c50110c5 0x267a431c1790a0e 0x1b6c5914dff821a) (w 0x41c085876a9647 0x1bcc182870c820f 0x267c0868e049c13 0x255c46084f9126a)) (q (w 0x62c1b44e2b930a 0x17ac47b89ab0602 0x78427c88dd126a 0x261402b83330e9e) (w 0x392e4d3848c80af 0x262446e893501ca 0x1d3c67c81e109f2 0x255c715894700ae))) (q (q (w 0x86c4ff4057930a 0x1ec45eb89649c57 0x4043d085bf0bb2 0x2bcc66589710392) (w 0x83c48a85f10bfa 0x393634a81bf1182 0x26243938b1b12e1 0x13c1cf84771c9a)) (q (w 0x12ac25381bf047e 0x17ac47b810d1aba 0x17fc109889b0412 0x17ac6be88f68413) (w 0x182c1f142098412 0x1234385842508e6 0xb7446e80e50616 0x230448a85f1142e))))) (q (q (q (q (w 0xcd419b86ef041e 0x1c9e1868e148427 0x24d450b82dd11ba 0x1c6c31e88c10426) (w 0x15c10789570dde 0x2c8c4c485eb11ee 0x8244a389570666 0x26243a38cf89137)) (q (w 0x15c4ab899d1647 0x15e44d8209128e 0x826339821d0cdd 0x15e1078a4700ad) (w 0x180436d873b0e55 0x226e4c483490bfa 0x1d8267cc0df1bcd 0x13e449a4de7874e))) (q (q (w 0x37ec53989649c2b 0x78446e82871c46 0x255c4c28cf90e9e 0x261470a85eb11ee) (w 0x1243b041e192ae 0x2b0c09980d501c6 0x11c46f5810d136e 0x33e602b89150be2)) (q (w 0x26240728e2511b9 0x37ee02b851f138a 0x35ac70acb5f0581 0x148448a85f118b2) (w 0x1b1c2cb4e2380ae 0x27222fdc5ff0bf6 0x15f4711866f0846 0xac2fd89650716)))) (q (q (q (w 0x12440d2821f06fa 0x26ac4fe828719ce 0x37ec72a88dd01ca 0x15c48a85f10aa6) (w 0x7842f588f7041e 0x388c44d45fb930a 0x339c09a821f0046 0x3944d589fd050e)) (q (w 0x33e44a38e5511ba 0x17ac47b85fb173e 0x83c0f0898500ae 0x1240238ace8bf7) (w 0x2964107489b821a 0x26142fd893510c6 0x383c4c085d303c2 0x395446e41e1841e))) (q (q (w 0x218e3d587a08bf7 0x148c6b983b91ad5 0x24542f886ef0a4a 0x37cc10781e100ae) (w 0x26243a3872e92cb 0x23dc6f989650666 0x17f44a385fb0bd6 0x17ee4ab80570a2e)) (q (w 0xb824b2c4191921 0x2de40d64985823e 0x1d946f187950c0a 0x83c2f883370426) (w 0x722109c1e10dde 0x12c31f886390c6 0x288c38e89b90582 0x39418583050426)))))))) (q (q (q (q (q (q (q (w 0x1bbc2f889ab153e 0x84e143820f03c2 0x23da5cfc70f03c1 0x395446e85eb0426) (w 0x17ae37189848427 0x84c49a8727173d 0x23744ab81e10dde 0x255c2fd8b231caa)) (q (w 0x35cc6b58e048427 0x1bbc28d85210772 0x15c46089150be2 0x1c3a2fdc20f03c2) (w 0x8fc2f883b9176a 0x251c08682870586 0x1ccc36e88f70db6 0x180402b85170666))) (q (q (w 0x23742fd89890bfa 0x84c10781e11caa 0x1f346c587aa8e4f 0x8fc39386f30676) (w 0x251c143810d0586 0x1ccc36e86db11ee 0x180419985fb1312 0x15c28b85f10bfa)) (q (w 0x395446e81e10426 0x2b145e885bc8be3 0xa1c51182c1037e 0x1b7c22782d711ee) (w 0x26e44a3863f12e2 0x17f4377851f0e3a 0x17c402b88c10bfe 0x83c0f08e5511ba)))) (q (q (q (w 0x180456d41e18426 0x1b6c5e042138bfa 0x84c47b8df3128e 0x23742f881e11312) (w 0x145c2fe86011caa 0x260410785d300ae 0x11c45f340579c1e 0x83e0df82c483c3)) (q (w 0x2bcc109c6930b49 0x91c33945f18c6e 0x17f608887608bf7 0x16922ffc1c51631) (w 0x1242300c23f048e 0x88c33a4727870e 0x23761c289e69183 0x29cc34c82a70b05))) (q (q (w 0x3ac3b048f79466 0x24d60d289fc922b 0x251e21184190ce5 0x12a239cc73916b9) (w 0x255e083876b075a 0x27aa4b8c38b0915 0x14942528981883e 0x2626378870e930b)) (q (w 0x279e3b58a8907c5 0xcea562c6130e19 0xb444574b198f9a 0x85c5338aba9647) (w 0x18d459b81c30f66 0x1d1c1b4872f049a 0x63c142828d0692 0x148c45c869f1192))))) (q (q (q (q (w 0xf8c3b3851909ae 0x15b44ab83ad12e2 0x107443788bf1162 0x267c28b84711586) (w 0x2cf2126c057021a 0x22e457189718692 0x2aee28b849f0a02 0x148c6b58bf31589)) (q (w 0x1b646118a94958b 0x1a6c1628ac51192 0x279c6c7804f0d2e 0x11c4561841d10de) (w 0x22f455d88c70a2e 0x213407180d5049a 0x22c445f8e2f01be 0x231c5ef810d133e))) (q (q (w 0xc8412688bd1576 0x37c07180d5109a 0x2c8c086899f1c5e 0x279e337897a849b) (w 0x260a54ac21b0ce9 0x25544308a450a02 0x2aee29183e30be6 0x2b1625483c30261)) (q (w 0x2c8a59ec13f02d1 0x2b142474b9f821a 0x2f065cf8ac588e2 0x1daa5e8cc090ab5) (w 0xf8a5efc3e3074e 0x355c2344bd197a2 0x26c2b48c2309fe 0x5fc1a487470db2)))) (q (q (q (w 0x1dac3c58abb1192 0x133445e81330ebe 0x1b941d283c3074e 0x21bc458849f0912) (w 0x107428b80d501c6 0x2e7c4cf84710952 0x213445c818f0642 0x11c42458bc101be)) (q (w 0x11a6238848b06fe 0xda2266cde71bd5 0x104414a872f0506 0xd24190873b10ea) (w 0xcea141c0570306 0x1f343e4831103ee 0x363c14ac75f0ece 0x1c4434b86f3137e))) (q (q (w 0xffc14188c703c2 0x2b8c28f84cd0916 0x145c16888af08d2 0x21345cf899f0952) (w 0x2f0406f80e301aa 0x22c445f886f1176 0x11c424f82a1049a 0xc4c10087c6849b)) (q (w 0x308c1928b4a8507 0x1bbc0f083e288d3 0x1232266c5230a4a 0x93445687c781ca) (w 0x1e740cb424d88e2 0xe1c1d08dc890eb 0x17e42fb869e9577 0x105c20f866e973f)))))) (q (q (q (q (q (w 0x302637a83e29783 0x1c7a611c08f00c1 0x3592648c6f705d2 0x33e62ea864d0ae2) (w 0x21426fdc7e90325 0xc144f64e058652 0x383e194836893db 0xae415d82490f5d)) (q (w 0x1a5c3854e23851a 0x213c6eb88de9c4b 0x255428088609baf 0xdfc1d38aba9c9b) (w 0xf8c1ff86749577 0xffc4444e51888a 0x1b741a18b949cab 0x1cec3a7895e9cb3))) (q (q (w 0x397608780be9cb7 0x381a72fc64d1be1 0x381e36c85710c9a 0x1cec4728a4b1195) (w 0x17542c74e6191ca 0x2dbe0878b6e9cc7 0x394a732c62b0375 0x15c47314e538c06)) (q (w 0x272c46f86c71cc7 0x2692733c8d711b2 0x15c10a49a580ae 0x273e02b89ce842b) (w 0x2a42516c0571459 0x15c18d4a9180ae 0x28ae02b8a2a8637 0x2bfa18ac0570629)))) (q (q (q (w 0x15c2994aff80ae 0x268e02b89a28a67 0x2d1a1a6c0570699 0x15c5a84b4780ae) (w 0x4602b801096a3 0x5a134c05704d1 0x15c00d401780ae 0xc7602b831c8037)) (q (w 0x30ea629c05718a5 0x15c6284c3b80ae 0x319602b8c6498a3 0x2d02659c0571965) (w 0x15c4fd4b4180ae 0x11b602b846c93f7 0x2a6a6edc0571bb5 0x15c6e24a9b80ae))) (q (q (w 0x23944b888d880af 0x227c703889292e3 0x37160cf888f1156 0x21ea5ddc6f31775) (w 0x1d945d84e698022 0x39ae6b58ba89763 0x2092730ce6111c5 0x2032736c0110036)) (q (w 0x5c4134e6f8036 0xf8a738c0110036 0x2f1c06a838b12ae 0x11c41c6848d0916) (w 0x2f1e0c188648717 0x39ce0c381831051 0x39d63a3874512b1 0x232a73bc5dd1ad1))))) (q (q (q (q (w 0x39ee0728e7985ae 0x363a73ec7c711c9 0x2aec1e94e7f850e 0x2aee1b680d50256) (w 0x216a740c2dd0499 0x2ec2741c1830316 0x195457f4e858de6 0x1d1413e872f17c6)) (q (w 0xffc70d4e878692 0x1c3c38882370de6 0x2aea744c30115fe 0x3a1c46f8a590aa6) (w 0x29dc072848b10e6 0x93428b84710a32 0x39a600b8e689577 0x145c7434e8b8036))) (q (q (w 0x32dc3384e8d90e6 0x79e12d81f103ce 0x3a2618089891d11 0x1cbc1b4863503cd) (w 0x3a3446f8e890692 0x122c561837d083a 0x235c4398747031e 0x39446688e311aa)) (q (w 0x145c55d8a771cf6 0x3a0473e824d1c22 0x18842c841e788e2 0x38462f18abb8362) (w 0xf4a0f3c1e71389 0x96c4a3406780ce 0x6c431085929cf7 0xe2c4b84e818bc6)))) (q (q (q (w 0x2714072824d05ba 0x145c0f3851d0a32 0x23542808a768717 0x39412682dd1d13) (w 0xe2e0f3838b138a 0x333a73ec2dd1cf9 0x1cbc1b486030c6a 0xca41a481830e26)) (q (w 0x235c53b86c71bae 0x145c06f80e505ba 0x271439d86f9049a 0x93473e81e70716) (w 0x6c40241e788e2 0x320c5a8438b8022 0x375e1ab8d049907 0x232a17bc2f702e1))) (q (q (w 0x2f946b74e7d81ca 0x3a3e34b82a89d1b 0x39ba6a8c5d91aa1 0x238a737c011002e) (w 0x39446a4e9181ca 0x3a56747870e9d27 0x3a5e08883a70951 0x5c274cc56d0b05)) (q (w 0x1b641a7872f1b1a 0x341a5a8cb51042a 0x39446f4d0786ae 0x3a7631a872e9d37) (w 0x35425a8cd0716a1 0x4ca683c6cf0366 0xb5c4564e9f80ca 0x23ba751c8cb1d43))))))) (q (q (q (q (q (q (w 0x9cc10a4ea585ae 0x434562426784ce 0xd441a582149d4f 0x3aa62b68d6e8697) (w 0x2324755c2d711fd 0x3abe16b88c89d5b 0x934758c2dd1cf1 0x2ae275acac71d67)) (q (w 0x37fc75a46a98d52 0x1e8475441e783ce 0x6c00b801c9d53 0x37fc7594eb58022) (w 0x3ade37884da9d67 0xe2a75cc6f10d3d 0x5c736438b802e 0x3aee11f81c89cdb))) (q (q (w 0x155a75ec38707a1 0x267c28f8ebf824a 0x12340f38ec18a3e 0x3a5c3b54ec388e2) (w 0x3b1675380d501c6 0x11c47588ceb099a 0x23ba0f3c1e7049a 0x3a2475344cd8316)) (q (w 0x79c75882dd11c6 0x79e7598ec3049a 0x235c4e585e30d11 0xe1c6f7424d91be) (w 0x354071876a9bdf 0x37be1b68dee9d13 0xc6c15a4eb1891e 0x3ace31f871c8637)))) (q (q (q (w 0x36ba0dec22d0379 0x8b63708d7105f6 0x19c26d7c2210551 0x1f1c0f34ec38c7e) (w 0x1f3419c41e788e2 0x1e8c3f64ec78f56 0x3b2e10f81ac9d93 0x258a766c2ad0556)) (q (w 0x2a5c4b783851a0e 0x79c45f85f70bea 0x79a767c48f06fa 0x2f644b14ed19772) (w 0x21825ecc1a50366 0x33c06f82b5065e 0x3b444c18ecf0d96 0x11c42fc869f050a))) (q (q (w 0x22fc46d8bd90bee 0xb5c47a46cb83ce 0x17dc238869f050e 0x79c2fc86cb117e) (w 0x1b2e17d85b483cf 0x91c5ecc2231761 0x3b466c6816e9d9f 0x210a50dc1b11435)) (q (w 0x19442da4ed380de 0x3b5e32b868c9dab 0x2c2a5cec0711739 0x178c2c84b0b8c6e) (w 0x2ac45494ed98c3a 0x164420586309db7 0x3b766d185908817 0xf8a76fcbc51d85))))) (q (q (q (q (w 0xf46d14ee19d12 0x384a01ec5950b22 0x9c45ce4da39ad6 0x18ec0e185a4973b) (w 0x384e3058e1a8c77 0x386e27784ff0035 0x3b8e0e586650b65 0x213a424c3491091)) (q (w 0x32e46904ee58652 0x7cc0f880b09dcf 0x3bae09583d49dd3 0x2252776c1b50731) (w 0x233a44ac6590db2 0x2a42777c5310a76 0x3bc657f83250caa 0x13fc2778e1b1cd1))) (q (q (w 0x3bce03783d29cd3 0x3a2a77ac06f105d 0x2c4a77bc4ed09fa 0x2ac630283851562) (w 0x42c77cc0690261 0x3bf631a81009df7 0x19d277fc3a50b81 0xdf465b4f0184b6)) (q (w 0x5c46c68732996f 0x3c163cd81ac9e07 0x1652783c02b1411 0xb0a784c6a10d5a) (w 0x8fc5da4f0b837e 0x37cc787c2c31e1b 0x32b665686169e23 0xb3a1a7c34f151d)))) (q (q (q (w 0x8b60e7822d06a2 0x3c321a8c6210d21 0xeac6e44a8f8616 0x7146d54f13875a) (w 0x3bf61cf8efc9e2b 0x852116c6e10459 0xb3c35d82991daa 0xa0a14cc6e10696)) (q (w 0x3c5e174834b843e 0x39b278cc45107a5 0x227a78dc5450a9a 0x1cb278ec19d1db2) (w 0x1b4c4cf85171c92 0x111c1ea499f8df2 0x3c8602c8a4e9e3f 0x2d72208c4111349))) (q (q (w 0x2d7637c872b086e 0x22b26dacdb518e9 0x87c0034f2385be 0x2a7c0368335066e) (w 0x26ac7188e171be6 0x3c8c16c88af021a 0x4344cf4f2585c6 0x3c9e16c88ae933f)) (q (w 0x1d2c17188c9133e 0x267e1718f231e4a 0x267e4cf82e3117d 0x27dc791c6251349) (w 0x10241cc4f258ade 0x3cae45085909e53 0x1b1c30e85d50b1e 0x39942ca4f2d8ae2)))))) (q (q (q (q (q (w 0x1a22732c6c70b1e 0x2d04326856f1e46 0x3cbe02d85b89e47 0x29926a1c6c71a85) (w 0x196c2da4a658cb6 0x230c79688ba9e63 0x3ca42c74f33997e 0x15c476c861d036a)) (q (w 0x1b2c2dc4f358d8e 0xc9c4d28a649e6f 0x5d45db4a65968e 0x2a7c76589aa9e73) (w 0x340668088da9e77 0x258279ec0e51d4d 0x238279fc9670b8e 0x23627a0c99f158e))) (q (q (w 0x16fc51488df1e6a 0x23c479a88f29e87 0x79c2df848905ae 0x3cd416b88f89e6b) (w 0x174c2e88f330b96 0x3d0c79e848903ce 0x174c2e885cb1e66 0x3cd62448f4103ce)) (q (w 0x3cd2436c86d18c9 0x267e4cf88c505ba 0x174c24482dd1e65 0x3cd44cf81e70ba2) (w 0x85454d8f30933f 0x188c3484f318db2 0x19343278b928c47 0x2bc61368af09e67)))) (q (q (q (w 0x3cd61b382250b21 0x8527a0c1bf1df9 0x3d0e35986fd185a 0x2c743598f2b1501) (w 0x178430e87490d82 0x33162ea8cc49e57 0x292a7a2c23302bd 0x1acc1b34a4b8a2e)) (q (w 0x39961cc8e649e8f 0x18e47064f498016 0x34b63618d2c9c1b 0x334a5ebc5cf17ad) (w 0x1b1c76c4cd38e8e 0x3c760d18f1c9db3 0x289a616c6e11859 0x171c59c4a2786e2))) (q (q (w 0x34ee2628d3a9673 0x399a636c6df18d9 0xa3c72e4e678e0e 0x3c8e3a28f229cbb) (w 0x38fa709c5f31c25 0xdbc7894e3f8be6 0x38362fa8e0c9e27 0x28e22dbc6ef0b6d)) (q (w 0xd242344a398386 0x3d2e19a8c1488d3 0x3942778c7451de1 0xba414a436d86da) (w 0x39463638f1c852b 0x3972566c5c51599 0x6045ce4e5d88f2 0x37b61868dec973b))))) (q (q (q (q (w 0x3bc2234c74508d1 0x2d941b64ef18652 0xccc28b8d7c86db 0x1cd437c856f1a1a) (w 0x3c762238bcc8adf 0x3d3635586b7059d 0x192a7a7c2230ce1 0x5040b6464b9c06)) (q (w 0x3d4606f884c9c07 0x2762127c24f1c0d 0x3d4e2b885d70cb2 0x22ea7aac7491a65) (w 0x1a943894f578ba2 0x99c52d8f309eb3 0x25b42e189789eb7 0x25862e589609ebb))) (q (q (w 0x1c824fcc9f912a5 0x1aec31a82cf0666 0xe7c08185b90202 0x147c3708a31094e) (w 0x3d8627e83989ebf 0xf2e4f983cb0269 0x23ca7b1c5cb11b1 0x170c4494f658b96)) (q (w 0x17444b04f67911e 0x22ac3268b2e92c3 0x223a597c19f0346 0x24a479f4f698ba2) (w 0x227c2e6888e9253 0x237c2e388d89e7f 0x3db62e988f89ed7 0x23127b7c5d311bd)))) (q (q (q (w 0x267c45a4f718e92 0x3dd614582ac9ee7 0x3dde27885030715 0x25c27bcc34316b9) (w 0x2b8a7bdc5170a3e 0x127c2ab85171cb2 0x141c4264f7d915e 0x5e44cf88b51eff)) (q (w 0xa141674f7d9efa 0x3e0e04981709f03 0x13f46af4f858a7a 0x10ac0584f8789da) (w 0x165a7c4c09302e2 0x3e2e36486290722 0x19d27becf7d1171 0x3df27c6c2210432))) (q (q (w 0x240a7b9cf7309f2 0x2a2481c1cf0dc2 0x140c75a4f7d80e6 0x3e462838f8f89e2) (w 0x3e4e2b881b515b1 0x18d408089b50d09 0x1a544d3871b0666 0x1a16370851f1ebe)) (q (w 0x13e47afc50110ad 0x11dc37a84da9f2b 0xc243d944db8a46 0xe244f84f978606) (w 0xe6a4f8c1a90b76 0xb5c7b94f998802 0x267c27c88ea9ee7 0x3e7628388509f37)))))))))) (q (q (q (q (q (q (w 0x140c78d4f9f82f2 0x23fc4f286d9172a 0x267c7cf88ea9e37 0x147c2ab8f9b11de) (w 0x23ac7cd88ef1e36 0x4ea78dc99f1ee6 0xaaa26cc4d90f02 0x26457b47818512)) (q (w 0x83c0868d910c6a 0x52c26c4099821a 0x11e472e87a1094e 0x1b41748d210392) (w 0x4bc483823f00d2 0xa1c6f982c315a6 0x83e08682b7097e 0x235226cc4791a41))) (q (q (w 0x141c42784f902f2 0x267c10788d1025e 0x3c6e78d810d0b36 0x35747a0cf4113dd) (w 0x3c443d4f7394ba 0x129c19b84d89f37 0xadc25f8d7d1aba 0x4347b944d9821a)) (q (w 0x13c2554f738a3e 0x3e8608882c31f3f 0x19ba7d1c42d0b79 0x6c1ba4fa58ba6) (w 0xe541c883f7002e 0x3ea60e786849f4f 0xf541e9838117bd 0x354c0938d0e97bf)))) (q (q (q (w 0x244c20f8c0e9aa7 0x10f2489c4ab13de 0xb5c7ce4c0f873e 0x3eae78d80dd1efe) (w 0x23ac7d6c2d71169 0x3eae4cf8fab1f5f 0x3ec647782d71171 0x3ece42882d71099)) (q (w 0x1f641c74fb581ba 0x23ec16b88c49f6f 0x3eee1fd83d09f73 0x269a751cfab1d45) (w 0x244c4f784a7048e 0x216c283892c9227 0x34840278a5d1f2a 0xb0c15b84bf133e))) (q (q (w 0x37cc19b8287021a 0x3eae06980e101ba 0x357426c804f14b9 0x3eaa7dec51f021a) (w 0x3efe78d8ea30b36 0x3f064cf84f911a1 0x4346ae8f9f09b1 0x842df8b5a89b3)) (q (w 0x166c7de8f730052 0x3e7e46f8fc111aa 0x17747b98fc111a9 0x3a8c7df88ad1f3e) (w 0xfdc1bb4ea39e36 0x3ef617188b89f3f 0x273a7dfc50710b5 0x3f060c6835b1406))))) (q (q (q (q (w 0x3a8c7e1c50710d5 0x21427e2cf1b01ba 0x153456d87331c92 0x13c42818eb50cb2) (w 0x141c36c86f901ba 0x34827e2cfc51e36 0x3f2673f8fc7847e 0x2e527e5c99f1f59)) (q (w 0x34847d08fcd8a2e 0x37cc1618333047e 0x3f2c475810d050e 0x3f14480893d0db2) (w 0x384751859b133e 0x3f0a78dcf1b01a6 0x15344b84fc581ba 0x166c27885031d16))) (q (q (w 0x267c4688ea311ca 0x140c74549719e36 0xcc0554ea389e2 0x7942d94fcb8072) (w 0x3f3e35586b30b7a 0x129a033c45300cd 0x3f4e2918fd188ee 0x18238bc4790e2d)) (q (w 0x1861da85bd0876 0x30a27eac7671f2d 0x1b1c6624c29884a 0x2dde2408b769faf) (w 0x2ed27bcc6dd1ef1 0x3744db4fd98612 0x23e416b88c29fb7 0x21940bc8fdb1fbb)))) (q (q (q (w 0x29947924fdf8a0e 0x3e3c32986889e4b 0x33ea7f0c61d0bc6 0x3f8e0868cfb81ba) (w 0x3ad456684150c91 0x34c3b3881f09e2 0x1c54334812f01c2 0x17fc15b84bf0a06)) (q (w 0x170c2b68df30c02 0x141c13e8fe110ba 0x2444eb4eb5821a 0x5f41b48829168e) (w 0xb0c0df8eb502ea 0xd24283828704fa 0x217c425884d021a 0x3dda4ebc5071fc6))) (q (q (w 0x306275ac3491a3a 0x4400d837901f6 0x140c36484f1002e 0x30661a48d1d0a0e) (w 0x68c43b8b7707ed 0xd2468e8c190342 0x275c28182a10d92 0x68c52885bc93af)) (q (w 0x34347928015033e 0x127c36c864d0df2 0x39b24ebc9d70d92 0xb5c2788f8f1fc6) (w 0xd2468e85030a0e 0xb7475a4a519d6a 0x140c68e84f11d16 0x11dc1f14b778692)))))) (q (q (q (q (w 0xc9c4d280569833 0x39b624086be80af 0x3c960d081a307ee 0x21327c7c69d132d) (w 0x3c9c7f0c5071fc6 0x3f9e0378f189fcb 0x391c43785171905 0xcb619686d30df2)) (q (w 0x29ac196856f1179 0x3bec459432d9192 0x2d1c6328ed68adf 0x14c468648b38632) (w 0x34761a48d1c9907 0x4346f98f39025d 0x13c42818dc29c8f 0x99c42982149daf))) (q (q (w 0x187435986fd1436 0xd1c68842678bc6 0x286e0bb89bc90a7 0xabc0d389f10add) (w 0x36ae1468daa8adf 0x214a6cfcd9f15d9 0x18d457648538cbe 0x3ce616e88e49df7)) (q (w 0x2bdc57683331d39 0x30407d4fe9821a 0x3fb6333868c9fd7 0x22f27f7c3f706f1) (w 0x15a27f8c8c30b92 0x225229ec4570a7a 0x145c25548958a76 0x2bd27f4c10d1fd2)))) (q (q (q (w 0xcd43d94ff383b6 0x3fde15089709feb 0x217a7fcc24313fd 0x2c8c4564ffb82f2) (w 0x3ad675a88c89647 0x1c927fec1791095 0x141c4268eb50a3e 0x197c68d4eb59172)) (q (w 0x2540164347868e 0x5ec21f882d04d2 0x2b8c2ab855502ea 0xc641938b47068e) (w 0x127c4378f77109a 0x2e62016c5030a0e 0x61c5c0409582ea 0x156c21f8455105a))) (w 0x18bc1148233012a 0x1b244fb840f1eee 0x17b9186 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,32040223829836485148057604),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,77380587467208199968137303),(24,92370050818182),(26,7674566192526900969608),(30,73753035317191154599231637),(41,9076843046387410083975),(43,9408979023553701060770),(48,609136323133350497794323972231),(51,508963937195270151),(74,1153061704957296673),(76,8560329651539981877303),(97,999887088206897294),(101,100067639189659),(102,968371786755506323),(121,959366237707739270),(124,6778691613),(126,116560313417877),(128,1071984270166769830),(131,1842020080779714564),(138,117110270566547),(174,62871116281942085179941006),(189,5192928284428276727189196414189665),(201,222108194734179),(202,218259904036963),(203,224307217989731),(204,213861857525859),(205,1121518367436087446),(213,1315079681447600132),(214,1315106069726666756),(215,8560068465856640852101),(221,810742502202318980),(222,1026919682161090692),(227,32038674285319895036256262),(228,1324114368627269638),(235,819750800968704134),(236,1035927981531652230),(240,563017029469773901),(243,66527433515093),(256,1806001728584532012),(260,508967238012370989),(263,459414994439020564),(265,554003234286264358),(266,102266259734690),(275,9187451443338951557268),(277,6383316631413488566420),(278,628946084029577244384978870422),(288,30239925592079),(290,3318039),(293,9187550532977523703905),(294,5192886172401683367290121199845428),(295,9408924972111030116527),(296,594278926303732231058777817224),(307,633901773933556344464017268898),(308,102266460979345),(321,37480611392548597035008028),(328,14905230450026009223186),(330,2555747037188128539523617407418372),(331,118209647976595),(332,596757225156310956348273868950),(335,837769598330101906),(344,74357940935341591244529842),(356,1026919676791791668),(358,609133602644441523650890629287),(365,562996686356914205),(368,9076811516241478590614),(375,441397847553171511),(379,67103426489689768914469006),(381,1144046262788087982),(382,9076897086833086128283),(383,9224227824150620029075),(394,103915996954786),(397,604169449632427742867517317268),(398,633901773896662832675353378978),(405,8389287996),(406,633901773859769341778282397783),(421,37480611392548597034950684),(422,1148522920622260386),(423,9408839379524223475862),(424,77380144830940816776495277),(425,77380144857964064949264560),(435,604186074354943536044875022504),(437,80273342496835),(438,1010193228048634083570570797104),(442,887298196832829572),(443,896305396087570564),(444,950348591616016516),(445,124804368744580),(453,119860593524904),(454,6778691589),(455,11953940565911115702276),(459,125358554316997),(460,116561924366468),(461,125358017388676),(462,125358554259588),(471,12027736550504854511622),(476,563017031214342189),(477,126457663250566),(478,126458200121478),(485,472925795334225940),(497,15053020595190753755202),(499,923326993851793540),(501,207994783005536658841307095046),(502,932334193106534532),(504,572013784035156023),(505,986377388634980484),(506,4685914399718014181426),(507,119860593524899),(517,5111771407403501709985382514655396),(520,1148557008569884834),(528,38387453479846891496267846),(530,1842030525603495980),(531,69826572378191),(546,123314603042287727034376258),(564,9408947495606255108253),(565,131956429430928),(566,981897982156251301),(574,14351972260597132320786),(598,8892402627796626964589),(602,10133700628),(604,999917878962077846),(607,1491011),(613,8523404687681584226503),(614,100066363441206),(620,4685932413567103328260),(621,69825095983130),(627,628941247698974383220416757902),(647,138553499222172),(650,6510329873),(665,8301953676907440742550),(670,9445818456959042052256),(679,1026920776303419446),(695,2150192940043835400044364089901076),(697,15436906723),(709,604185167070210948325298184340),(713,1062977070777794724),(716,30225580658762184805892100),(727,12950091770787864870978),(731,4686035996358533095479),(733,454892702778163205),(736,572019281996062790),(757,1013431976379195575),(760,4685981958661636603942),(765,4169432579004298559535),(766,119989097627488584571437060),(767,468430991934283783),(768,468430992672546863),(778,13429788193594314358860),(779,13429734148748914294828),(780,13429788193594314162220),(781,13429788191944442740780),(785,77380587593332631719747760),(791,1080994217999302828),(792,1135039063399170220),(793,1135037413527748780),(797,4169432591651031146543),(802,13503584177088541540430),(803,13503521126143398363182),(804,13503584177088541343790),(805,311994441502579288907440308268),(816,1144046262788341934),(817,1080995317645164718),(818,1144046262788145326),(819,1144045712428351662),(834,70126220757660545743331415),(852,9224475523229704216733),(855,126456656355462),(869,5152341178370962201361576002699430),(893,76473634987712128990462130),(897,45633759518740),(898,1144052860663316666),(907,51682885427219),(913,77682892848727232232439986),(914,6510329885),(915,5704417285),(919,1153061708313116862),(920,1135032458745126981),(924,9408979023552627589310),(941,1751936540138848260),(942,8191210140627708854419),(943,1769950938648330244),(944,1787965337157812228),(945,103909553528885),(946,1751958533056086060),(947,1823994134176776196),(948,139104663273524),(949,1842008532686258180),(950,486445941139333188),(954,3252501),(955,207993875794555023565875363844),(956,3186967),(957,3252503),(958,25994340335139282386731012),(959,4686017992406457778224),(960,32989308690452),(962,3318043),(963,3350811),(968,3318049),(969,3350817),(971,3219749),(972,3252517),(974,3350821),(975,3186983),(977,3252519),(978,3285287),(980,3350823),(981,1769972931565568044),(982,14352044320389790793794),(983,1783483730447679532),(984,14499618272979467206722),(985,1819512527466643500),(986,140202833264782),(990,3285297),(992,11252991316006586122306),(993,14794766178158820032578),(995,5704925237),(997,3350845),(1002,3350847),(1003,572024229798355023),(1005,3252549),(1006,3318085),(1008,3187015),(1010,3252551),(1011,1472713363241877508),(1012,14942340130748496445506),(1013,14647120165776485146642),(1014,14610298737421724516418),(1015,14757800630218742456338),(1016,222855202075917003446466691076),(1017,544992186539229222),(1018,544996034964398118),(1019,544992186538844167),(1020,3318111),(1021,140203907317905),(1025,80273342496875),(1026,92368775725188),(1028,1026900988382969956),(1029,954843394345042004),(1030,1134987379439861884),(1031,1143994578694602878),(1038,1080944183911415920),(1041,963850593599782998),(1042,819735405523927094),(1043,1035908187637710950),(1045,657604719426961424),(1049,1062977070777794597),(1050,54429382639636),(1055,88255422209552704338296836),(1060,140204511797470),(1065,1153061707440578735),(1066,1008886589873487968),(1073,32040297616812779986280454),(1078,77380587593330981109899426),(1080,7969961830873688367239),(1082,161085299392611),(1084,544994935452770340),(1085,810728206269186100),(1087,567041827846159126976353247292),(1088,9187514495383337353363),(1090,77078319244940828349309135),(1092,307042076661112988414421516332),(1094,633902378470248625024578281678),(1096,4612231016111485501508),(1098,1148557008704381135),(1099,77380587593332631719485585),(1101,47832446869511),(1102,114905944997896),(1104,14228693157),(1106,5839044627),(1108,6912925715),(1113,633901773564598933446817456290),(1120,4169432579004164341805),(1127,1117012568181407864),(1134,468429892288667684),(1139,609136020754362200886062203014),(1140,8560329705973257527462),(1147,3837377677627759239221),(1153,70126220951341721758015622),(1155,32989040254996),(1157,1035926876180766772),(1159,2150158270771006118239077111218180),(1161,314470623664994976676175855620),(1162,119989023840511190087385094),(1163,8855473082259450224692),(1164,1144039658134380649),(1166,1026920778719633462),(1168,1116972980930379896),(1170,1026937271394050132),(1172,1080990369707925609),(1178,90713400713236),(1187,508963938873499696),(1195,123616465476733269268643844),(1200,126459139006569),(1202,57180980633668),(1208,139103724535895),(1214,55531041947701),(1216,572025878461669447),(1218,572025877991931983),(1220,8389353532),(1227,56631157776466),(1228,463924093772251215),(1229,8855473083358559150134),(1230,69827377741886),(1231,16979255381),(1232,68726725189700),(1233,77380661380308377741394082),(1234,140200551743650),(1235,69825297276990),(1236,46733271195701),(1237,46733271162933),(1238,9408812373322977894598),(1239,3837386676579804168214),(1240,46732801212438),(1241,131401304367238),(1242,1071984270166614182),(1243,47832447057940),(1244,572025879736934462),(1245,1153061708313116883),(1246,2147663889),(1247,67624126308374),(1248,51682885394454),(1249,34088551882774),(1250,5839167508),(1251,9408839395470833500310),(1252,311992929939422362203222278210),(1253,8744567407048492089396),(1254,138549270642784),(1255,12819202210),(1256,495453140528439366),(1257,136350247354464),(1258,1148553160883421371),(1259,42540468506036744737866906074901831733),(1260,9408961004756541432034),(1261,9445854497302006997205),(1262,65288635762665729982890036),(1263,4464621033075656753200),(1264,77380550740384577997488252),(1265,54432134520902),(1266,12818825270),(1267,8854932610720404930640),(1268,9335137996365948010692),(1269,69827377872990),(1270,68723436593188),(1271,572017632124526614),(1272,468429890140667909),(1273,47834460618772),(1274,69827377872958),(1275,9445881522748867313852),(1276,8486529217774857560160),(1277,102266461036706),(1278,30240126828564),(1279,262470492037476332793191841836),(1280,572019281996005438),(1281,62870636653085369849487502),(1282,6510190624),(1283,69825498669118),(1284,382843355748802580),(1285,8191340745016902598798),(1286,62128917299232),(1287,5071218969410422660700352806011014),(1288,68727664451613),(1289,53198639728292136364343429),(1290,68727664648261),(1291,8523849788),(1292,9003056068993060806820),(1293,1946337297),(1294,2271904730338006202848682145497134),(1295,999899733328838798),(1296,108308875313222),(1297,34088551882790),(1298,9445881522749001547998),(1299,32039670540121858879045636),(1300,1026919679208005684),(1301,623995533130310267332200071364),(1302,623994323909329235074650570885),(1303,32989040255012),(1304,572010484829143110),(1305,6778691666),(1306,572010484829167686),(1307,13221142610),(1308,468430989786751023),(1309,486445941139349572),(1310,508962288934977606),(1311,15905841277),(1312,75566866777478066511241399),(1313,51682885427238),(1314,8523849836),(1315,7584096350),(1316,46734747541533),(1317,1153061709319430239),(1318,105007051874342),(1319,117661570228358),(1320,633902378470253119269967159349),(1321,16711598134),(1322,16711860310),(1323,1153025970023956541),(1324,7584096288),(1325,633898146676441616215547707565),(1326,572010484829044791),(1327,9445818464106941382829),(1328,33539064520742),(1329,1153058409375523029),(1330,1148557008704086178),(1331,1148555905367113890),(1332,819747497467109446),(1333,136901345738806),(1334,30240126844950),(1335,16711843924),(1336,62128917299217),(1337,6778691604),(1338,633897239908289908056563515444),(1339,98966516178965),(1340,14026547232),(1341,16711581748),(1342,1026920776303296532),(1343,6778691637),(1344,9187541525778134745284),(1345,999903581418209422),(1346,17047691390),(1347,486445941139071012),(1348,6778740821),(1349,46732801245204),(1350,6510215185),(1351,38085775481295445602770983),(1352,633901471333153050184327233708),(1353,68727664943205),(1354,4169450606598088532013),(1355,495453140528414807),(1356,9999917124),(1357,1040433780048076967),(1358,131952670416928),(1359,46732935602212),(1360,5704810549),(1361,16711975012),(1362,7584096273),(1363,6509821969),(1364,73753035317191154129543332),(1365,77078097897519442973646995),(1366,68726725189652),(1367,66528037576771),(1368,4612194982366664106044),(1369,68725181546556),(1370,16913473660),(1371,46732801359908),(1372,9224227824150620029085),(1373,73753367372096930460311721),(1374,11275468809),(1375,92368640671764),(1376,69825297104947),(1377,47834259308599),(1378,47834460241940),(1379,5839167541),(1380,2150170653798360943369593620054020),(1381,69827377897573),(1382,60480052568151),(1383,391851654179504150),(1384,9002984003701568995476),(1385,47832446959624),(1386,105007051751446),(1387,9445818464106941358256),(1388,8560320698775009263749),(1389,1148555359906676919),(1390,29139205685253),(1391,117661570228391),(1392,68723503702036),(1393,1144031964371361887),(1394,75566940623001156706558099),(1395,68723033915421),(1396,68723168157725),(1397,495453140528291910),(1398,4058752127208035762198),(1399,508963937195270152),(1400,8892267488468502978696),(1401,572024230469492830),(1402,1121523316177813670),(1403,47833453936695),(1404,74357239914028594649227462),(1405,9076811514592278274246),(1406,46733808074805),(1407,103915527094429),(1408,9445881521099733999806),(1409,56631627538470),(1410,314470321470415540720478142508),(1411,468430992404308006),(1412,8781695141208258961583),(1413,4686026999605779816518),(1414,46734747770951),(1415,9445746394417134698656),(1416,77380144799408473029337248),(1417,563017031214735420),(1418,4612194982366663966756),(1419,8781505959783715618961),(1420,1765480327390117934),(1421,56631157776406),(1422,9445872513900143747260),(1423,8855473099851636269140),(1424,56630687973398),(1425,11274731572),(1426,9445881518900173889726),(1427,108308875313160),(1428,508963937061052424),(1429,8781690634858913120422),(1430,1067447680156934276),(1431,1085495069048594558),(1432,8892371100950437871782),(1433,495453140528324646),(1434,9445818464105330507885),(1435,495453140528439334),(1436,4686017992406793510960),(1437,544997684566949905),(1438,7010605009111415439502),(1439,1135032458745421929),(1440,1148550411634221218),(1441,6494006103054195196039),(1442,9408970012501860516002),(1443,139100905914530),(1444,9076870068535266418886),(1445,633902378211998707192077582498),(1446,77380661402821421431185430),(1447,9261364533069014925476),(1448,633902377990552182424973082774),(1449,1026940575633997924),(1450,131400163344446),(1451,563009334029361188),(1452,5704810525),(1453,508963939007627272),(1454,9445881522749001294014),(1455,1787965339640979460),(1456,4169459613798752714829),(1457,17594132267013),(1458,62129588469808),(1459,1116994974048518160),(1460,279253416822448149),(1461,77078245471472032650027186),(1462,59929088598036),(1463,47832917008403),(1464,4161200147),(1465,4501496501875354673202),(1466,69825498669088),(1467,9445881522748665798708),(1468,46731727372293),(1469,4501460462632102674469),(1470,51683154124870),(1471,382840056878120980),(1473,8191210140627239051399),(1474,17114833111),(1475,1117015317564457080),(1476,572019282063188035),(1477,6644473876),(1478,34155991781788153232621605),(1479,62870636594536924620849285),(1480,69822679752751),(1481,1144034165945630846),(1482,1148557009710989502),(1483,1067415241476603984),(1485,53199119357155448965939336),(1486,779215654804922503),(1487,7181320242),(1488,62129588469840),(1489,51682885648403),(1490,140204713099486),(1491,4685981960860727042128),(1492,311992929976338370547801489474),(1493,1135032458007085123),(1494,16912310332),(1495,572025879736918076),(1496,32038784983802034472189980),(1497,17614096554156082120650568836170743836),(1498,4649056922774018572332),(1499,1153024870512328767),(1500,1024107),(1501,563003834994483255),(1502,8389099579),(1503,8389091357),(1504,508966138500735047),(1505,1117010915222388856),(1506,69827176046639),(1507,131952200777756),(1508,69825296998447),(1509,1153061704957296797),(1510,307042983687519092713074475052),(1511,77380624248099210146070544),(1512,8275485590897981956027835883208736),(1513,1148550408748531872),(1514,9408979023553701462238),(1515,62129185644621),(1516,32947139568993738032529436),(1517,30239858483222),(1518,8389009453),(1519,144297005587169337887797071298041693143044),(1520,47832447107091),(1521,1148550408748531869),(1522,468430992672219143),(1523,563017029335531597),(1524,32040260844939413081341956),(1525,468430992672809039),(1526,1135029716073300092),(1527,77380661380308928101482672),(1528,486445941273698372),(1529,468429893160902701),(1530,8523702366),(1531,141295700902000),(1532,9445881516150925017278),(1533,6509797393),(1534,572024229395554336),(1535,468427692862652424),(1536,69825901322327),(1537,108312969494662),(1538,57181114761233),(1539,131956697145449),(1540,123315119627687931564097602),(1541,972895727079120967),(1542,468429892288651341),(1543,8781650092566124806215),(1544,1144011620587798544),(1545,58830852235332),(1546,69826370846779),(1547,77380661434358721370620077),(1548,123314344702294604793872450),(1549,62870636594536925292011662),(1550,8892262985418631422092),(1551,1085494518219399313),(1552,68725181653069),(1553,7305658333200229924999),(1554,2271899778577775274351287710793772),(1555,2271899778577775274351287710793789),(1556,277332120402588641210264829996),(1557,626470504595802700874704461969),(1558,8892375605650314944687),(1559,981902380337037398),(1560,9408947493957323702462),(1561,9076798001594171441302),(1562,6107603012),(1563,1139547058992291960),(1564,74961370777932934717407352),(1565,9408947495606255190178),(1566,140754603065566),(1567,468429891281420293),(1568,1153054008510218385),(1569,131400163344478),(1570,999917878961684551),(1571,73752887684684622807072900),(1572,1148557009912447198),(1573,6510207008),(1574,108308875231240),(1575,53332421533776),(1576,1026940575633998021),(1577,604183655986736918782690312340),(1578,633902378211985201893505482950),(1579,122408425186410819356295234),(1580,119688342092277903713206338),(1581,1004420928631717972),(1582,9076798003793396162710),(1583,4612194982366664065072),(1584,77078245480477032680317118),(1585,1080987069898653895),(1586,132503634845858),(1587,1148554810352263394),(1588,9076798001593969721415),(1589,9076798001593969074199),(1590,70126220933327874010955926),(1591,4612194982366664106052),(1592,8389492827),(1593,42041825443638678169279933591151755396),(1594,609136625549358428175966994566),(1595,122602056712224),(1596,633902378359595187678180262094),(1597,139654890217658),(1598,69823657410009289765077124),(1599,7674638264415596716172),(1600,8892267488468502978700),(1601,77380661420846272550281435),(1602,15053002578593220976646),(1603,436893149622231072),(1604,1842000837849948164),(1605,563007134804754509),(1606,7932955736241568268438),(1607,98531291680774055686422596),(1608,69825297096763),(1609,3837386691975785865248),(1610,468430991464718404),(1611,468430992605569092),(1612,68726255427661),(1613,4706088535477877643381044008779910),(1614,463904850171019311),(1615,463901001544548359),(1616,17614360195764928077450771906454241284),(1617,468430992672694351),(1618,109414628261968),(1619,14462814868921438027822),(1620,7674638256168252850309),(1621,1148538315999994054),(1622,277331515939669825596911108140),(1623,131407076188294),(1624,131407277514886),(1625,40546017948455235769150623125876261015),(1626,468429892288561160),(1627,1044961018638082117),(1628,508963937866604583),(1629,212945636025596127444004290564),(1630,62129319985231),(1631,126455112474729),(1632,1080956277666685031),(1633,131952670613609),(1634,9003096605238333579428),(1635,1121526065091354820),(1636,100616589467780),(1637,572019281391935567),(1638,815243902068105350),(1639,797199263834407016),(1640,1121527164602982497),(1641,140204511772897),(1642,10810269458237556883522),(1643,1148557009912316094),(1644,20605326119329653072614739004164243522),(1645,62129386848273),(1646,55531042127892),(1647,62129386864657),(1648,3984965149813551693844),(1649,508966138433806372),(1650,53332421566496),(1651,52232909922324),(1652,14757823148216879308818),(1653,5839020087),(1654,105011884302446),(1655,131404458352765),(1656,5704802357),(1657,69827377520690),(1658,13503584177088541343783),(1659,9445881507353825247377),(1660,1148550411634647238),(1661,53329870954518),(1662,53332018438166),(1663,6510215197),(1664,6641377364520427208759),(1665,67074706038837),(1666,9445881516150320775343),(1667,1040457421158785193),(1668,544996034964373574),(1669,8301967182757513920662),(1670,9445881521099398504670),(1671,5839020054),(1672,9445881514501254799550),(1673,9445881516150522241214),(1674,67),(1675,8523368657784919343254),(1676,1153061708313141438),(1678,140754603090127),(1679,572013783833829438),(1680,30830043577577798159613956),(1681,2147647505),(1682,77379554490087314904318097),(1683,9076770979996205965462),(1684,999917878961578119),(1685,14227628085),(1686,1153058409308528856),(1687,9002984002601856114836),(1688,572025879736934494),(1689,9445854496203099398360),(1690,508967238012108817),(1691,9076798002144061571207),(1692,999917878962151559),(1693,9187514498681872752846),(1694,72846340682231216505757705),(1695,9076838537839242788999),(1696,9187577559523157352663),(1697,9335137996365948010660),(1698,9076770979996205637767),(1699,71637304344289428509073540),(1700,74357129229057803783684231),(1701,1130525566757953671),(1702,9445818463007429755049),(1703,77380144848956864620781744),(1704,9003051565391419875492),(1705,57180443664405),(1706,62871706577752443885592712),(1707,1153061706366836926),(1708,72845344589573134576918664),(1709,1040455223477985427),(1710,423386197419933718),(1711,981901280825409620),(1712,1144046262788145329),(1713,47834460635158),(1714,9408911461862038323398),(1715,71939646596776409689276550),(1716,9408924972660920205478),(1717,2576128490155799620174094440783916),(1718,74357424408491479600349390),(1719,88859885128367218314625030),(1720,1040457421293019305),(1721,68727664943181),(1722,3837359668177857462295),(1723,1148550411231658160),(1724,15089819494550180372486),(1725,131956831363177),(1726,51682885484599),(1727,1139542654636695573),(1728,69827377405981),(1729,68727664451629),(1730,69826371084375),(1731,73752924623204367514050724),(1732,42208100642531451327920473807355355291),(1733,68723033915437),(1734,131957436235919),(1735,391858251249369095),(1736,572017629976780822),(1737,563012082808430628),(1738,122601385639958),(1739,2576128491667288936085707345477676),(1740,544991085618315332),(1741,490949539357368390),(1742,2150158273189152981948456065581074),(1743,5192928265382676990855906528378902),(1744,9003056070092773425261),(1745,172883715272962920245334912622559960162348),(1746,631423777755100336306609701014),(1747,9261373532570816012438),(1748,572025879535558743),(1749,2150098842696874529921138170052612),(1750,9076798001593970114583),(1751,490925348289396781),(1752,71939646596776409890603142),(1753,15944260919304),(1754,4990064567963310287404147288637574),(1755,1134986279256858705),(1756,1076422440597127248),(1757,1117024657037074513),(1758,8707908163811694420101),(1759,508967238012510256),(1760,131957302001805),(1761,1008926177124515936),(1762,734156016010969188),(1763,7674633757517434462344),(1764,262470492037476332790507159556),(1765,9445588753034396278929),(1766,98229908794118235862171714),(1767,633902075796053850299794063534),(1768,4058752127205888016406),(1769,572013781216305199),(1770,116558701961237),(1771,1153061708514443439),(1772,954848886936477746),(1773,71939646596761015184359593),(1774,549710667369995814319500083332),(1775,247607957346947703477347958790),(1776,1153051809486839968),(1777,4686022496006420889679),(1778,69824827506767),(1779,14647106646730057334788),(1780,8560329705974398263431),(1781,119687567288493311217205314),(1782,68725181423645),(1783,32039855016569794759639046),(1784,9445881521099197178046),(1785,47832917008437),(1786,8707908163813708046500),(1787,32038674276312695781498884),(1788,1153061709118447799),(1789,262474119626695511910847709250),(1790,9076870068535266394151),(1791,51682885673015),(1792,1071983720276615337),(1793,8191340761509778399382),(1794,1139514621787815964),(1795,1148550411634647206),(1796,68726724976693),(1797,311994743918519647700338982956),(1798,279808000370424893023302664236),(1799,9445872480910432272541),(1800,9003096601389706879145),(1801,309519165997544756919495245870),(1802,14647012066189342294020),(1803,46732801130504),(1804,5071211541165059883753948109504658),(1805,123708883837075),(1806,1148555360645005502),(1807,4685972946511357853718),(1808,4464621033075656491025),(1809,8032106581893267862889342724923406),(1810,8389492787),(1811,562982392705753108),(1812,468430991934488644),(1813,2150158270771006118243477641109550),(1814,69827377856572),(1815,55531176370196),(1816,55531176370229),(1817,508967238281003105),(1818,508963389252026455),(1819,2109625644049131934423140899274756),(1820,2150158270771006118244577354039340),(1821,69825498636368),(1822,69826572460119),(1823,279807395833728110513388732462),(1824,68725181481013),(1825,126457663250575),(1826,55531042127925),(1827,77378189223789348837040148),(1828,105009199374389),(1829,572008835427319828),(1830,139095402348572),(1831,17614360195764928077464284904494039061),(1832,1139536611148849264),(1833,9003042556542897201189),(1834,307042076661112988413951754284),(1835,262463237744594295481530769412),(1836,140204712902839),(1837,141304223744096),(1838,391843405895991315),(1839,9445881521099398504638),(1840,8191165085937522098228),(1841,9003096605238333579460),(1842,5132024103121443089840328007811204),(1843,76471790025011701868167220),(1844,1013423177936904244),(1845,17614218290707897049534109230584750124),(1846,75566940623001157109457074),(1847,1135026966690889852),(1848,1035947774888738918),(1849,10804756496),(1850,141304357847136),(1851,9408924972108949561510),(1852,98967388340276),(1853,797199263431647311),(1854,819754093932625941),(1855,391858251249393671),(1856,1085493417432424617),(1857,10805313564),(1858,309522188201282710365987504156),(1859,9408924967159201022109),(1860,1842018981268070406),(1861,981897982156111924),(1862,88859885128367218314625047),(1863,67623992074276),(1864,1135006070466060309),(1865,1008905279020638229),(1866,68723503702052),(1867,47834259185671),(1868,468430992873914404),(1869,1080962874132307989),(1870,1153061707239112815),(1871,17593662578695),(1872,12282396724),(1873,1139527817538994228),(1874,123156644495414),(1875,47834460512276),(1876,118478567708927282362368006),(1877,139649319157814),(1878,17046683702),(1879,17047150718),(1880,262470492295757778017409187846),(1881,572024230469156911),(1882,77380587593328234008477783),(1883,563001636575395866),(1884,563003835598651442),(1885,1324114369768120326),(1886,468421095188398085),(1887,53332622368789),(1888,572010484829167637),(1889,4685981960860726591535),(1890,15089828512196742103095),(1891,3910993502292410744876),(1892,10884056434532395089986),(1893,1315106070867517444),(1894,10773348928149528936452),(1895,274855635860932423614562992156),(1896,72544367756494956485935258),(1897,136349106503689),(1898,74357830281905344559308966),(1899,1139533865322922080),(1900,9335137994716478775460),(1901,4612194984565888819268),(1902,604184865318429938479120285828),(1903,4686022496006420889647),(1904,262470492295739762522475110406),(1905,42207978933214922353554034464015065255),(1906,1139514621653581852),(1907,2292169807571370293487072987627524),(1908,8597119579990615269518),(1909,468418346275315733),(1910,8449563661043385049253),(1911,9408956494009484279928),(1912,631422266376491896438263136413),(1913,57179973926929),(1914,98965710602249),(1915,1139534414608760884),(1916,1476558855),(1917,8818012098225100079126),(1918,1044962118283944007),(1919,572019281996062807),(1920,797199263700156496),(1921,5172633493308612027649046307143830),(1922,1819509227992162308),(1923,3136216737647807332357),(1924,1112516666678870180),(1925,91812912316438),(1926,4649056922774018555943),(1927,311992928758700120052307689494),(1928,2555846079644826301157929310846998),(1929,262474421489161483201370275844),(1930,17614360195764928077432756408097587204),(1931,37480611401557445557133340),(1932,468427692258238472),(1933,1139537711398051893),(1934,2515296122368414715968483146350636),(1935,468427692728418312),(1936,117661570228367),(1937,9408979020804318355618),(1938,75566940622994009411387555),(1939,16711483446),(1940,14228693124),(1941,9335174030110769184956),(1942,1139543212379906260),(1943,74357498236005667501695111),(1944,631419546256495266526410383522),(1945,8892407130847169839230),(1946,604186074354943536044875063464),(1947,628947897750361596845895303334),(1948,139649319157812),(1949,10773348945742050795524),(1950,47834460512309),(1951,1080989265834221673),(1952,574473998380395573308752715798),(1953,5132071149981424160061995609325730),(1954,71635791567149200395419796),(1955,621519652904165554189638140072),(1956,5132024103121443089840328007811207),(1957,69826370822199),(1958,1130507972356915350),(1959,4169459613796068098093),(1960,92369446412309),(1961,1148554809681158351),(1962,9335174031760842088664),(1963,125355600846953),(1964,9445872513899808186556),(1965,2854842513474000280329566383196065650500247714),(1966,9371981942711529709673),(1967,1139534415010627612),(1968,1139534415011553412),(1969,1035926878462746676),(1970,1035927977974374454),(1971,1035953269560516713),(1972,125355265302633),(1973,8855473082259047522356),(1974,1080963974248079414),(1975,1080962874736451636),(1976,1157564208629743736),(1977,8560329651540653170743),(1978,29139474219027),(1979,139102516789416),(1980,1153061709319626935),(1981,76471199377912325420539956),(1982,53198971783196262018416773),(1983,139102516477980),(1984,9076653868810755031091),(1985,8191286718314249896081),(1986,8301967182756507205777),(1987,1139534415011627092),(1988,62568921720526574835605640),(1989,9335083949870810767524),(1990,508963937866588197),(1991,56631157776435),(1992,139102516789276),(1993,8560329707623531487365),(1994,139103321096220),(1995,14905446626656480772125),(1996,125358352932996),(1997,64381941429492603098791988),(1998,1139527815927349276),(1999,65894058146399393546289284),(2000,423386197420032007),(2001,74357461319990176701268134),(2002,544997684701659216),(2003,1031444175731146949),(2004,70126220757662195010773079),(2005,76469244023035011965296661),(2006,14228578388),(2007,14227767350),(2008,15033172022),(2009,10469425180),(2010,85765531279381),(2011,14315123807345938309124),(2012,16643981366),(2013,468418896635412488),(2014,16711942240),(2015,1139533865322020892),(2016,7674705811262980366478),(2017,1144053407868239900),(2018,9372085517256621465621),(2019,30830043654138991824912388),(2020,16949421718935311118213910300859711492),(2021,7674732831760427630725),(2022,1148557009710727263),(2023,1130534363857469609),(2024,51683154124822),(2025,69825095983126),(2026,2150098844510337046311130433110020),(2027,9335137998565105508516),(2028,38085074311364760614322205),(2029,391843407708028957),(2030,16107044918),(2031,76473413487108975676284981),(2032,76472417160258765120266293),(2033,436896996302168093),(2034,76473745528533088773791797),(2035,57181114777617),(2036,77380660763244850986926135),(2037,810733704968315012),(2038,5192925804921273132636621099106478),(2039,65894242622850078675615876),(2040,131956831748201),(2041,9187519006128649609381),(2042,122106193731488467680346156),(2043,139103723774005),(2044,2251609936497372893390938084573223),(2045,1035913683048079393),(2046,89620667441185)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508504,get4 s2508504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230c0bd8e3d1191 0xc9e6f0862e82f7 0x5ee75a802d02f5 0xda21a3c3231dc9) (w 0x1cbc0c38635199e 0x155c22a8517105a 0x153474e44558ab6 0x115404a825b0ce2)) (q (w 0x2d7436c88bd1982 0x10444fb86031eee 0x1b2443788c31192 0x11562278b26812b) (w 0x5ec75a802d0129 0x2bcc34a8996805b 0x5ee12d8bb6812b 0xb475a8e3d1185))) (q (q (w 0x2fd44c3402d9172 0x197e23c84a88c5f 0x127c39d8ae31419 0x1544016874d1186) (w 0x1c6c1238646805b 0x27de34a89a7132f 0x230a3c6c7610f19 0x5e47bf4b278e9a)) (q (w 0x6fc56a402d805a 0x29463a68a5095ab 0xf8a5c0c0e713e1 0x1d346a64b99888e) (w 0x43e08785fc9983 0x17f62fa8acd12dd 0x279e2f985f513cd 0x2c0c3d88243194d)))) (q (q (q (w 0x30f22fec5fd159a 0x941c74ca78e76 0x197a667c3d3079a 0xe046f58761021e) (w 0xe942ff83cd0712 0x197e35985bc821f 0x1c1c5fb89d71fbd 0x1b942678a590e2a)) (q (w 0x3fa24ebc551093e 0x141c42f8d1b874a 0x25c44eb81790e76 0x34c3b549d78542) (w 0xf142554d4d81c2 0xb7446d4e9d8ab2 0x28146f58e9c9d6b 0x3a7601080d10ec2))) (q (q (w 0x1c5c45482dd1ef5 0x226c75a8e9d0eee 0x267c09781330042 0x3ad608682b7097e) (w 0x2b4c3d880291e3d 0x34840e4806d0f42 0xadc25f83a50742 0x9ec4144ad3809e)) (q (w 0xd2439d850706d2 0x5d40bc817d068e 0xd1e01689d71d6a 0x147c4c38e9d1f85) (w 0x4bc099889b0aae 0xd1c15b84bf021a 0x8fc23b8ad293af 0x357438b84ab094e))))) (q (q (q (q (w 0x4341a38d7d0c5e 0x2b4c28f8fc295a7 0xd1e1a389d702f2 0x275e34c84a10b45) (w 0x23cc569c2d70059 0x292c47c4e9d868e 0x20d47464a4b8e76 0x4d425181070046)) (q (w 0x255a251c7a9025e 0x128e25180e101a6 0x128c28c84450ab5 0x396447a444593ae) (w 0xdbc1b985a28947 0x329c31a84a3088a 0x145c1a38a511496 0xb43838e611d56))) (q (q (w 0x155c28f8517068e 0x128e04b8258888b 0xb744b884451d39 0xd1c7ce4445805a) (w 0xd1e569844502f2 0xd1a222ca5116ed 0x1cec22248358b96 0x292e2e9898e888b)) (q (w 0x3f7c2e38fdb10bd 0x141c2228f6b1336 0x25e2222c971068e 0x23cc46c820f1f56) (w 0x11164b88445106a 0x163a41acd7b068d 0x266e23284050802 0x111622282dd0059)))) (q (q (q (w 0x3fea528c961068d 0x11141a385cb0a0e 0x2b4e16e8970888b 0x2192222c02d088a) (w 0xdec2c74b778ba6 0x6c7d38011002e 0x1a242788403085a 0x1b2413e874d1982)) (q (w 0x29442df8ca78c3a 0x25c21a3c347005a 0x11141a38a5185a6 0x172c4bc4347805a) (w 0x29441a388349cb3 0x22e4016c02d088a 0x1f7a222c4f9068f 0x391c7524835820e))) (q (q (w 0x242406e856f0602 0x2a5c581824312aa 0x216c16e88d50ada 0x27e44a8827d0a0e) (w 0x15be016874d088a 0x21ca4fcc90b1fd1 0x13e42b74a5185ba 0x3de47f488ee8adf)) (q (w 0x170472d895f1dae 0xb44a88959074a 0x3f6448345c189f2 0x1c54283885b01ba) (w 0x2c0e6f9802d12aa 0x15be2b789290b81 0x30fa2e0c2191671 0x11e45d1492980da)))))) (q (q (q (q (q (w 0xe944548e3688f3 0x2e265c4891a9747 0xeb608583ad15d9 0x30fe57682bd0b51) (w 0x9f46608d4f1dad 0x353e2f1861d0e9a 0x27bc2cf84a107e9 0x2c0c4af8637187e)) (q (w 0x37cc14382c30386 0x2564752802d021a 0x23521fac02d1a9e 0x172c01683f505ba) (w 0x1c6457643f589f2 0xfd42b744a19636 0x128457b43f5888a 0x1b41e84445821a))) (q (q (w 0x2ea43fe875f0706 0x11dc2fa84230a52 0x2b0c25f8aed0956 0xe9415b810d0bfe) (w 0x13e44a943839152 0xd1a016c02d07ea 0x16d2016c02d15a6 0xb21a3c5b315be)) (q (w 0xfd6462802d89f2 0x2b8c46180951191 0x128624f88b9117a 0xb445c8fe51189) (w 0x1cd42504529915a 0x14a627c85288adf 0x22e41968a5d14d5 0xcb629483f5074a)))) (q (q (q (w 0x3124590863513ad 0x22bc08684ab0a2e 0xfd416a83a50942 0xb56294832d1fe2) (w 0xfd2196c02d1ee2 0x22f416a832d0ade 0xb7c4b842d589f2 0x1c7a16ac2d507ea)) (q (w 0x198a196c6f7066a 0x130412985b10866 0x1cb439786b51e9a 0xe1463743f58dba) (w 0x138c28544a18b9e 0x16cc52d82148a53 0x1acc37f8701185a 0x1d143268b411be2))) (q (q (w 0xc045d6456f8686 0x113c4f345b186d2 0xb5c45f45ff92f6 0x130c25b473591ea) (w 0xe1460949d788fe 0x29ae3278b4893cf 0x1302569c6a7096d 0x11bc2604adf8776)) (q (w 0x17dc2fa8d089607 0x130423f84d09827 0x1c0c2464c498972 0x31be07087608e07) (w 0x278e651841913c5 0x1aa213cc2790429 0x17c0eb46a98d46 0x2ae2684c5b50b66))))) (q (q (q (q (w 0x28aa6a7c6ab0d62 0xf4a71bc6a10d5a 0x32ea635c13318d6 0xaac022806d050e) (w 0x22da65dc12f026a 0x396e4768e4785ae 0x398618082ab050e 0x1afa74ec6db19a5)) (q (w 0xb3a75ac1a10346 0x267c4694ed780be 0xb445a4ee591a2 0x20da7b8c99f1e3f) (w 0x267c4054f7980de 0x3dc445b4f7b805a 0xb5c27c88b49ee3 0x3eae1c28bf09eff))) (q (q (w 0x22da7ecc4330d19 0x3e445d4fdf933e 0x140416b8f7f109a 0x3fee7c2882e9fcb) (w 0x3ffe16b82d11159 0xaac3cc83090359 0xdfc34e84730fda 0x2a2c248848d070e)) (q (w 0xe2c42688b1082a 0x15d415b873509da 0xb442808a7709fa 0x3ffc7bf82d71fca) (w 0x3f7e7ef88b49eff 0x357a7f2c99f1105 0xeea800cc2f133e 0x3492801c429002e)))) (q (q (q (w 0x1a845694d258a6a 0x148431e872095a7 0x10b433e8464a00b 0x38a2803c7330e5a) (w 0x12c41de4e298b92 0x19641d88d648963 0x18343028ddea013 0x27ac77e84a4a017)) (q (w 0x4cc010812e9dfb 0x1b6c29b8738a01b 0x403e0c880b08e73 0xbfe37e831905fd) (w 0x17e67c805f1c0d 0x289a808c21f13fd 0x12442468045004a 0x169a809c12f026a))) (q (q (w 0x1fdc09980470092 0x1ac435e84b68fef 0xddc1bc84b6a02b 0x40661718804a02f) (w 0x3a163888e850e15 0x406e476899f11d5 0x186e21288170c35 0x252226c44d16c1)) (q (w 0x175c2ca4b618a3e 0x1bcc3788e12a03b 0x267c016892ca03f 0x67c0d185b8a043) (w 0x151c2a08e8aa047 0x234c0168ee4a04b 0x409e3a88d329dcb 0x2cae0d1819f1655))))))) (q (q (q (q (q (q (w 0x3f5a2f2c5e51009 0x1b2475a4fd78c3a 0x32dc447502988fe 0x113c250866f079a) (w 0x17644024cb7833a 0x40a637c9028a057 0x3c922d7c5af0a4d 0x6746fa4f258dfe)) (q (w 0xaf458d4df58346 0x32566518c94a05b 0xfda651c6db2051 0x1cdc58e5029890a) (w 0x18742cb502f8df2 0x40c60d1819d0d8e 0x3692819c41d13fd 0x5c436d84350876))) (q (q (w 0x245606c89149b4b 0x40d60e283a90b51 0x36481bc4750919 0x1ad43298ade81b3) (w 0x40e636d872d0e5e 0x123281dc4290775 0x145c5d2432b8656 0x68c0ce8a18974b)) (q (w 0x40f62c886311433 0x16f41d8902918e5 0x67c00a800f0032 0x1c8c5314c738346) (w 0x1b140d181a10496 0x92c81182fb08fe 0x1c8e36a820b0346 0x165a814c2d71009)))) (q (q (q (w 0x3c8144b97972e 0x12aa81fc0150032 0x40fc41250418742 0x5400780192087) (w 0x3f9616a8fe4a08b 0x228c823c2e310dd 0x674102903ca093 0xb8c7f2503d8346)) (q (w 0x3c00c8f7b1146 0x28842cb4fe5802a 0x412e3148a21873e 0x41363d587b904bd) (w 0xf4c827c09d04bd 0x414e2f2903ca0a3 0x165444987230731 0x19a42df85c91432))) (q (q (w 0x1b0c0d1819d001e 0x1ccc3768a928e47 0x224c1a486d920ab 0x411444c887d021e) (w 0x19bc52386350a2e 0x43e302844f0b9e 0x2a4c3498c8b1391 0x226443e8715021e)) (q (w 0x19bc523842318e2 0x43e302844f0b9e 0x18140878a451155 0x5400780191012) (w 0x182c4e4410f914e 0x1c2c82bc89910fa 0x11fc75a86ed148e 0x5400c800f1046))))) (q (q (q (q (w 0x4166453810f0d9a 0x10542118fa7172d 0x2e5e36681a3033a 0x4a45b88dab0581) (w 0xdf41ea806d00d2 0x180c3068bb50b2e 0x4164638855b0e1e 0x226443e81a3033a)) (q (w 0x41145cb86ed0e2a 0x1b6c23f8eb50dfe 0x5400c800f1046 0x19a4366903d0b7e) (w 0x113c52388a7021e 0xa1c14782949b57 0x5e409482c3058a 0xdf41ea806d00d2))) (q (q (w 0x156c38786030b2e 0x21f40d1819d18e2 0x11fc75a86ed0e2a 0x19ba14ac6cd0db6) (w 0xa5482b8675047a 0x113c5cb8dab1972 0x16fc4538a47208a 0x1bfc38a8669207a)) (q (w 0x208c36d847f1d6a 0x1b3400a8019001e 0x3e9c2cb4295821e 0x20ac3018093172f) (w 0x5d40be81710e16 0x67400a800f0032 0x36ae36685170346 0x3ad437686ff0ab6)))) (q (q (q (w 0x180c5cb50578d9a 0x224c5cbc66f0cb2 0x12043998b210c6a 0x43482b86b508de) (w 0x67400a80190246 0x145c15b844f0346 0x43c366903d0b7e 0x291c1a4849f0cd2)) (q (w 0x415e4539045052a 0x3c961f783e91e49 0x68c0ce8635172d 0x13cc6d54b978d9a) (w 0x2b0c7fe81230d2a 0x1b6441383a50ab6 0x54007801920ae 0x43c45382b7089e))) (q (q (w 0xa541a49045093e 0xfbc3824295948e 0x84436b8d3b1d6a 0x384c7d24dab88fe) (w 0x24844fa8335066e 0x6441386371b56 0x229c43e8015001e 0x28842de4dab9156)) (q (w 0xfbc1f486650c62 0x36ac36f8eb50e0a 0x147c290882308fe 0x16fc14a88ab0a36) (w 0x19a408786cd207a 0x540078019040a 0x82c0d1819f033a 0x145c822844f0422)))))) (q (q (q (q (q (w 0x40ac811410f948e 0x19a436f8c7305f6 0x6747c586c90416 0x147c411810f0346) (w 0x640078a471156 0xba43d54211802a 0x29444838d910f72 0x17b4095812904be)) (q (w 0x29645528df507aa 0x28e4307860307fe 0x1b944ef8cd91f4a 0x113c44c887d0cd2) (w 0x15d40878707208a 0x172452385210a36 0x6410888270c6e 0x8464558015001e))) (q (q (w 0x228c3a585e514c5 0x22ac28f88230422 0x291c00a800f0032 0x3f944434211821e) (w 0xb8c2f442959946 0x38fa307c74b14c6 0x248431d8fa51e96 0x209c2b686370c1e)) (q (w 0x146c822844f10fa 0x22ac28f88230a42 0xa5410888090b9e 0x643348a47021e) (w 0x38fa307c015001e 0x1c747d28335066e 0x288c02381c89443 0x315c1e98a510f4e)))) (q (q (q (w 0x16d41fc839f0bde 0x18fc38c8c730b7a 0x67c3728a210c6a 0x113c44c887d0346) (w 0x173c290851b208a 0x1bb42cd82111012 0x11fc30786df1d6a 0xa54455851f1046)) (q (w 0x640078a470cd2 0x412408786c9002a 0x2f5c0108dc8821f 0x21f45198a7308ea) (w 0x291c4b28c351132 0x173c1ea8a3d0092 0x3c00c8809070a 0x113c0878883002a))) (q (q (w 0x16f48258c728423 0x1b1c0d1819f033a 0x209c31b852c8c1f 0x1ec431a87fd0c1e) (w 0x113c44c887d19b2 0x208c1088575148e 0x229c00a8019001e 0xdfc09584908c1f)) (q (w 0x113c2ad81e70c1e 0x183e08788830ba6 0x1ff62908ba51155 0x288628d8b851155) (w 0x229c51087fd0c1d 0x220c2e981e71046 0x5400c800f021e 0x2db466c460f948e))))) (q (q (q (q (w 0x148431b812b0cde 0x1b7c36d88271156 0x21f44538a210c1e 0x156c1088575148e) (w 0x3c0f38823089e 0x220c2e980150032 0xcdc709460f821e 0x146c2908a45066a)) (q (w 0x1b6c41388ab1372 0x5400780190dbe 0x40ac2da47fd90fa 0x26e438e88930c6a) (w 0x1bbc306860b1ad6 0x540078019148a 0x226443e81a3033e 0x2e964e1887a96db))) (q (q (w 0x26861bf860b1341 0x226443e8b6d1391 0x2db62e989a103ce 0x1ccc65884d1096d) (w 0xd242cb86a30d4e 0x32dc455837d0c06 0x107429089650cde 0x15440d1819d0846)) (q (w 0x8445238517089e 0x220c2e981e71046 0x640078921021e 0x4ac6734965802a) (w 0x183c3fe896516da 0x174c0f3855b1046 0x5400780191242 0x220c5239045089e)))) (q (q (q (w 0x183e8238211021e 0x3c00c86c320a5 0x174c0f347fd802a 0x267c3fe892112cb) (w 0x5400780190cd2 0x1ff6108810f1106 0x21f45228c711391 0x13445694b6d9132)) (q (w 0x6745b686030b2e 0x84428b85510346 0xdfc1be87fd1046 0xf4c20e839f07aa) (w 0x174c307810f1106 0x5400c800f1242 0x29425b6ca47089e 0x18d459585ed1e76))) (q (q (w 0x16543f68cd90f32 0x2db445386c71442 0xdfc1c3839f083a 0x174c1ea83d306fa) (w 0x68c0ce86691242 0x4114227889910fa 0x15d40878883148e 0x1ff4411860f0422)) (q (w 0x43e00a8019001e 0x43c391860f08a9 0x3c3fe88230422 0x165222ac0150032) (w 0x68c0ce84550bca 0x3c108810f0d86 0x2092087c0150032 0x2a1c2dd421185a6)))))))) (q (q (q (q (q (q (q (w 0x14dc17044558352 0x183e0c58b0e8bcb 0x2012391c4b72076 0x6400787fd85ba) (w 0x40f479f4a21802a 0x174c4904a518b7e 0x5400c800f208e 0x1a843659022950f)) (q (w 0x16fc2e38a511126 0x82c0d1819f0cd2 0x6400790471242 0xb5c2f646cb802a) (w 0x229c50b88aa9657 0x3c82389211ef6 0x365a5b6c0150032 0xcdc07084d91ae6))) (q (q (w 0x40fc4128df3041e 0x22ac377889910fa 0x21ec5b683050616 0x24847bd88a71442) (w 0x3c00c8015208e 0x365c11f8b3298e7 0x18dc4dc8d311ae6 0x2db4185830518e6)) (q (w 0x21f445586ef0d96 0x229c510887b1132 0x3c82389211ef6 0x410a365c0150032) (w 0x24842e383a51fd2 0x3c00c8015208e 0x43c44586cb0e8e 0x1b347928b9696db)))) (q (q (q (w 0x2e5e3378605111e 0x31ce08784fb1115 0x32de27b84eb07ed 0x294679f86cd14a1) (w 0x125c24986ed1d69 0x32dc29d85690e1e 0x3dec453830d0e8e 0x6400a800f0316)) (q (w 0x67c2148fa28927 0x18d45cb4dab8346 0x10fc6d58a4f0b7a 0x2db444986d90926) (w 0x19a4639801d14a2 0x43c44581a3033e 0x229c24f8a2110f6 0x3c82389211ef6))) (q (q (w 0x124e36580150032 0x248424989651105 0x640078015208e 0x33741538b148927) (w 0xe144488ab10d32 0x24845438a2110f6 0x5400c800f208e 0x40f43518e9c8d97)) (q (w 0x1b2c44788050bb2 0x124c4118669114e 0x222c00a8019001e 0x114c41546cb821e) (w 0x96c17289df04f6 0xd2439783690c6a 0x14dc15b89070602 0x209c087888b0e8e))))) (q (q (q (q (w 0x124c4118a2110f6 0x6400790471242 0x212c0c79043002a 0x229c36580e51bda) (w 0x21ec2498823170a 0x54087888b1442 0x1b2e4418019001e 0x1d1c29b86db0e45)) (q (w 0x1c8c1d88cb68e47 0x14dc4eb847f0986 0x124c41186cb0db6 0x222c00a8019001e) (w 0x2b2c45546cb821e 0x11c09848918d96 0xac2cc81090586 0x2244246849108ea))) (q (q (w 0xa1c43e8a9f01ca 0x21ec45586ef0772 0x6400786cb1442 0x13ec4054891802a) (w 0x222c574884b1122 0x3c510887b021e 0x220a425c0150032 0x3c43d84f914fe)) (q (w 0x165a448c019002a 0x270a4b2c6c71ec2 0x16646b58a518212 0x11d41bf802b082a) (w 0x123424883f708e6 0x39444c887d09da 0x22ac4d58a9f043e 0x67444189650c52)))) (q (q (q (w 0x1b2c448888f0346 0x5400c800f10f6 0x13e4087888b1442 0x43c445884b114e) (w 0x47c1a082ce821f 0x43c41281a38dc6 0x124c411819f0342 0x43e00a8019001e)) (q (w 0xfde36b84c7096d 0x18dc0df85bd104d 0x20946c882c50c6a 0xdec2608103023e) (w 0x124e087837906ee 0x97a365c6df104d 0x8743d587b9154a 0x212e2278dbf0cde))) (q (q (w 0x209c2e386371006 0xcdc19a887d9242 0x1b5c36f86e3104a 0x2246037825e911f) (w 0x226607287fd10f5 0x112422185af19ce 0x259624f836b1006 0x288606a80e30ecd)) (q (w 0x339c5c58cbd0a4d 0x8743d987f91442 0x40d44b2866f13be 0x223c6e184c31016) (w 0xfb424f836b1006 0xcd408783e707e6 0x1b5c49085c7066e 0x209436f88270c6e)))))) (q (q (q (q (q (w 0xf0c2d1488f8dc6 0x25962488b8b0262 0x259407282dd10f5 0x13ec16e8fea92cb) (w 0x20144b2880b093a 0xde41ba887d1b86 0x1a841f383f307da 0x24842e38337066a)) (q (w 0x1b7c41386370dae 0x12e408186e3104a 0x145c0878377111e 0x13e44b2880a90fb) (w 0xf9c1f683f31b86 0xaf44028a47101a 0x18dc43e85f11a62 0x209449088270b8e))) (q (q (w 0x43c37186d70dbe 0x21f631b884a8be3 0x202c08189651009 0x370c29c89d70982) (w 0xddc401863710fa 0xf9c1f983ed06f2 0xcdc19a85f1021e 0xda46b085bc911f)) (q (w 0x26ac1618301037e 0x1d3c16e887b050e 0x3b8c2dc496586f6 0x378c8088584950f) (w 0x2ac454483851932 0x1bbc2ec88090c0a 0x19a44b2880d150e 0xddc1b5880306f6)))) (q (q (q (w 0x201438a810f07da 0x62c260880b0206 0xddc6e1853913ae 0xf9c1f983ed06f2) (w 0xcd42f88333021e 0x1b3424e4965866e 0x94c3324a878986 0x2012129c5b90b66)) (q (w 0x7940eb4ab18396 0xfb438a85f104a6 0x19a41bd810f06ee 0x131411341d79562) (w 0x89e0e7880483cb 0x212c4b241d783ae 0x199411b86351006 0x16fc19a81d70b7a))) (q (q (w 0xfb438a85f104a6 0x19a41bd810f06ee 0x20920ebd029104a 0x209c2e39029111e) (w 0x406446741d783ae 0xfcc1f681d70be3 0x283a0ebc10f07ce 0x203437685bd0d82)) (q (w 0x267438f88270c6a 0xddc1bd8a010e42 0x1b5c0eb810f06f2 0x40c16f8ba49097) (w 0x209442585170982 0xde41bb86d705b2 0x209a425c1d7021e 0x19a42df85c704a6))))) (q (q (q (q (w 0x43c1f6837706f6 0x248438a85c70d96 0x21f46e146cb9096 0x18ec60a88030986) (w 0xb0408184b90d26 0x1b8c412871d0d2e 0x18dc500851706ee 0xfcc1f683e70d96)) (q (w 0x75c36f8827021e 0x223e26884b89097 0x202c5b880e51d61 0x168c0e2841d1096) (w 0x1a4c34a86f51446 0x1ff4500871d10f6 0x1b7c41288270c6e 0x1b2c0eb88030dc6))) (q (q (w 0x1b2c0eb84928d97 0x212c28b8e4a9097 0x75c3fe887b01ca 0x288c16388249097) (w 0x18d435f85bd037e 0x1c8443d86ed104e 0x1b243fe871f1402 0xdec28b899d101a)) (q (w 0x212c405837906ee 0x124c08781d70d96 0x21220ebc1d70d96 0x14dc1fb42c78a96) (w 0x75c2a5880e87ef 0x12dc24484d08927 0xde41bb84930aa2 0x75c40786db021e)))) (q (q (q (w 0x394c38846cba032 0xa1c6c58bb5145e 0xa1c4e182c3047e 0x202c36687fd10f6) (w 0x47c40688250d96 0xdd4401837b170a 0xddc24984c10206 0x203c36d810f06f2)) (q (w 0x1d8c43d46cb83ae 0x1d1c0f882dd06d2 0xd24261880b100a 0x370c08f88250316) (w 0xfb41f384b70d96 0xddc24984c107e6 0x203c36d810f06f2 0x2e14515476383ae))) (q (q (w 0x370c66986a30ec6 0xdd41bd86690d96 0x43c1f383f307da 0x1b2e0eb880f0db6) (w 0x15fc34c889919b9 0x2e144064763870a 0x130c40587630c0a 0xde41bb8493096e)) (q (w 0x75c40786db021e 0x1d8e80c89210b9a 0x19bc31a834920a9 0x406449085cd089e) (w 0x203430287631b86 0x203c24986db170a 0xf9c1f983ed03ae 0x75e3658809021e))))))) (q (q (q (q (q (q (w 0xee418581a71d1d 0xa4e1498b6a8927 0x18c059827b1009 0xd240b681030262) (w 0x2a9440785171056 0x56c0678e3d0aaa 0x1274288815902a6 0x370c23284cf089e)) (q (w 0x202c1bc83750cd2 0x30bc7bd85d303ce 0xfcc1f383ed03ae 0x56680c8921021e) (w 0xc340adc0dd15c1 0x13ec365c01d0b9b 0x1ff631b8a968ec7 0x174c0f387631015))) (q (q (w 0x75c6178f7b101a 0x43c1f983e707da 0x1d8e0ac90191242 0x174c1d284450421) (w 0x75c61790191242 0x43c1f983e707da 0x341c54988089097 0xdd4377884b104e)) (q (w 0x75c6178f7b101a 0x43c1f983e707da 0x2032425d0191242 0x75c6178f7b1526) (w 0x24841f983e707da 0xdd468388092032 0x3b240e44899821e 0x2b0c161823f0742)))) (q (q (q (w 0x209408689bf1d2e 0x1a5437882931916 0x226434b86ed0d26 0xdec4138d071012) (w 0xde41ba836b1006 0x30bc7bd880d0ba6 0xfcc1f383ed03ae 0x203c80c8921021e)) (q (w 0xe0a149c8051096 0x212c14982110aa2 0x174c402876310f6 0xf9c1f681d7185e) (w 0x4064490810f07e6 0x306473f415982b2 0x19bc0e484490886 0xdec41385bd0c6a))) (q (q (w 0x1a841bb836b1006 0x202430286d110f6 0x174c0f3880b0d9a 0x40644908f7b101a) (w 0xf9c1f681d7185e 0x8460df810f07e6 0xe9445489291941 0x1ebc21287a30422)) (q (w 0xa1c6f982c3047e 0x124c1b58803021a 0x1b3440486051c12 0x202c0ac86d110f6) (w 0x3dec40685d303ce 0xf9c1f681d7185e 0x4064490810f07e6 0xe046388e0c8423))))) (q (q (q (q (w 0x18147048bf1159a 0x16e416b85ee8527 0x20941498827044e 0x21ec40484930422) (w 0x56435086d10d9a 0xddc1b5837b0cd2 0x20342e981e71016 0xfb40eb8c2f1ef6)) (q (w 0x248408783f307ce 0x8f47424159a032 0x1c24337867517ba 0x8462978d3683af) (w 0x1bfc3808f5b1ac9 0x343432685dd0d66 0x1a5425442278e86 0x4cc1f581348527))) (q (q (w 0xfae37f8e6c8707 0x12a64a3863d13d5 0x1dda2f7c0d30ebd 0xadc25f8b6f1be6) (w 0x1d8e46e848a8e13 0x212e03680691745 0x127244cc3b114d5 0x31ec35f458b8b16)) (q (w 0x2cc21780a891bb 0x163a507c18d12cb 0x270a535c5e10c3e 0x2a144c94ab19e1e) (w 0x79623f81e4959b 0x2c5608b811d101d 0x23225b5c1b51191 0x16fc72c85711bd2)))) (q (q (q (w 0x14bc27b8b9296db 0x6d44074b978a6a 0x32325b6cb6d1192 0x2b940e7821505f2) (w 0x1b7c08c8c2d0536 0x2b960d988c885f3 0x27f47564ba391ca 0x2b9447280cf034a)) (q (w 0x13ac27b900295cb 0x10c47d34ba58ad2 0x11fc63e84bd09ba 0x22647d34c198dbe) (w 0x306406486bf09c2 0x39645258b6d0dbe 0xfc366847f1156 0x10dc25b45878b0e))) (q (q (w 0x2c52639c6df0b66 0x2b9423f849d007e 0x232263dc93d0d9a 0x30443454c8d84fe) (w 0x10dc25c4c118cd2 0x302c2aa4d618866 0x34a40564c0b879a 0x9b412b8ddd0112)) (q (w 0x199c27984dd0406 0x263c6088d6108da 0x211c605843f089e 0x16341be8d2f180a) (w 0x3064566858b0b0e 0x11fc24e803f18f6 0x22ac49e86cd15ca 0x23fc5748ba28113)))))) (q (q (q (q (q (w 0xb8443589950dc6 0x257c5cb84fb09f2 0x22649e8c7b0112 0x2a6c799829d0561) (w 0x9b636f8b310b66 0x11b649e84950111 0x2e4c06e84f310d5 0x239447f83b113fa)) (q (w 0x187c0d982f904da 0x15c473188c9045e 0x22ac72c8a4b16da 0x2e8a136c6cd034a) (w 0x19dc60742f9861a 0x211c1e980930cfe 0x4ac0be8553179e 0x111c4e445878a2e))) (q (q (w 0x249c4c385870ab6 0x273c0b84587882a 0x211c0ba85490126 0x9f42c385150aae) (w 0x23240d988e5055a 0xbe443584f31726 0x389438886f10602 0x8bc30e89950e16)) (q (w 0x127c0d288ab0c06 0x130c4af846d04da 0x8be49e8acd0112 0xa045c981eb1f11) (w 0x21ac42384f3139e 0x22ac0ba817902fa 0x1a4025813285f3 0x16360698c6e8b0f)))) (q (q (q (w 0x1ea42c38d6f13fa 0x90c32488211036 0x13041cf85a70b46 0xbe42ab851717d6) (w 0x249c0d981b111ca 0x2324334847f034a 0x398c356856b12f2 0x1b34136822f0b1e)) (q (w 0x224261895f08da 0x168a117c93d159a 0x155c31a851718d2 0x25e42ad84511822) (w 0x398c0bc86ad0ad6 0x103c201886b0b1e 0x9b423f822f0a0a 0x130c4af846d0d9a))) (q (q (w 0x8be49e8acd0112 0x24c2148fc102e1 0x13cc71b8b930982 0x145c43585070a0a) (w 0x15540ba8179108e 0x263c227855b154a 0x11fc455846d045e 0x24f404484c312be)) (q (w 0x273c0d888c8845f 0x2e4c2a4809302e2 0x21ac423850509e6 0x22ac0ba817902fa) (w 0x24f404484c312be 0x178c52c898e84db 0x224261895f1192 0x226136893d045e))))) (q (q (q (q (w 0x2260448b6b1629 0x42117cf2f18e9 0x2be2136c50509e6 0x311a17cc6df0762) (w 0x11b601f847f0936 0x126e4bc8f5d1d31 0x263c64681870165 0xf441e68063089e)) (q (w 0x19de6028847073e 0x2b605681630165 0x58e0f4827f04a5 0x2b40f781dd0b71) (w 0x1b7c33b84c102c6 0x15ac2b6884712f2 0x11fc0d28583180a 0x100458a895f06fa))) (q (q (w 0x24641cd83e5081a 0xfc4b6846d0986 0x58e24d896c815b 0x356c28b872512bd) (w 0xdf4455816318fa 0xedc40780f110d6 0x6940b186df097a 0x126401f837d08fe)) (q (w 0x2b3404488c9015a 0x2b601f8b15127a 0x21aa0eecd931329 0x33fa0f4c44f19fe) (w 0x7a44af446d889e 0x7744c784f90a0e 0x3aaa0eec1a5131e 0x23920f4c0cf13fa)))) (q (q (q (w 0x23240d281e90566 0x27441218e0a83d3 0xec44bc856d0b4e 0xace20a8987073e) (w 0x2e4c159854915a5 0xc14435850509e6 0x23943098e95061a 0x7a424e86d116ae)) (q (w 0x774334847f034a 0x2244b680ad1232 0x12720eec93d159a 0x7744ca86c903d2) (w 0x2b649e80ad08fe 0xf0c1df8c7718d5 0x7a6674855683bb 0xefc09982bb0b4d))) (q (q (w 0x135c2ad869f0792 0x243f681e90aae 0x3ce2159cc930ec2 0x41409782bb81a6) (w 0x58c50283890566 0x261c2cd856d0fee 0x257c24f81a5124e 0x24644b680ad0986)) (q (w 0x24f456680891192 0x3ce20b1ceaf11fe 0x3ae2159c2c3050e 0x312c3f641e983d2) (w 0x186224dc1e90933 0xae4004849b14b2 0x3aec159810516be 0x20543d38927130e))))))))) (q (q (q (q (q (q (q (q (w 0x1a408481328567 0x160c1e4855a8937 0xaee15d8d208cef 0x1a6c2b682c3047e) (w 0x403409781330cee 0x3ce233fc49b124e 0x1b460d28127055a 0x6f605980370379)) (q (w 0x7ac0ed8d670cfa 0x211c6f48369183e 0x263c05085dd04fa 0x8ec3b88dbf00f6) (w 0x2d7c0c18241048e 0x2b744358301176a 0x3ce415080dd145e 0x25e43688135140a))) (q (q (w 0x249c4c3856b0ada 0x246433f82b90666 0xaca03dc1a512da 0x28141c4876702c6) (w 0x41403d85810b06 0x127c0d289270cfe 0x23fc24d84c312be 0x232448c80ad1d5e)) (q (w 0x2b34044896d127a 0x186471181e880f7 0x1fb404682610c8a 0x1dcc2208451089e) (w 0x23640d88130f76 0x774046867707a5 0x6944c385810b06 0x130c4af847f093e)))) (q (q (q (w 0x25e436f800916be 0x126c03d8b7102c6 0x24640568eaf11fe 0x2b34044896d127a) (w 0x27f479c4009924e 0xb740de408d824e 0x1144423818703d6 0xe7c04683d3087e)) (q (w 0x263c2ee827d0b72 0x348411c82431b7e 0x1a6c2b582bf037e 0x130c4af81a50012) (w 0x2dc40b189790dbe 0x3abc47f849b00f6 0x24f44648919015a 0x264938acd0112))) (q (q (w 0xf5c1ec852d0aad 0x249c5af87ff0012 0x2b4261895f093e 0x2675788ff127a) (w 0x240368add1e71 0x1a6c33b40099192 0x1ec00482c10266 0x2b4261895f034a)) (q (w 0x2b34044891912da 0x2675788ff127a 0x1a6c2b682bb0585 0x403409781330cee) (w 0x7dc046849b124e 0x141c4ca407b834a 0x21ac79c8a2f0616 0x37479c408d834a))))) (q (q (q (q (w 0x2403d8135011a 0x25b405684c312be 0x2b3404488c91232 0x2675788ff127a) (w 0xb04161808d1e19 0x27f41438a2f024a 0x261c00481791e72 0x2b4261895f034a)) (q (w 0x3abc47f893d1192 0x1ee19989c28013 0x57a044c57111d1 0x28ba046c0c1018e) (w 0x261c6f982c3151e 0xb44ca8287021a 0x1a3a050c8e5034a 0xb7405040ad9b62))) (q (q (w 0x23fc004894f127a 0x1c42004cacd1d5e 0x2322050c30f0c1a 0x3c3c16040098012) (w 0x6f61fd838e82c7 0x1b1c7eb8eed1cc5 0x1b0c2b8901c83b7 0x7a62a18fa683bb)) (q (w 0x7de10d8219055d 0x1442130cc210ab5 0x1fea159c3e507de 0x100c74542b98602) (w 0x3a2a15dc4dd0856 0x1164745438989d6 0x116c74543d788be 0x3202296c68f15ae)))) (q (q (q (w 0x195c745808308c2 0x188a296c52d0302 0x45c80b461988c2 0x3a2a311cc7d023a) (w 0x2772322c45708ba 0x2c4473446578206 0x352c65883f68cef 0x13dc1c443f78d6a)) (q (w 0x19f62618b110713 0x182459c821919c5 0x19fe08f88ca8433 0x92a368ca7b11c1) (w 0xda2125c6d3164a 0x152c234477195fe 0xcd419b8bb08ee7 0x277608b83ec91d3))) (q (q (w 0x2bfc19286511521 0x2b360a0816e951f 0x310457f852d0122 0x14b64398281030e) (w 0x213c296817d105d 0x504745452d82f2 0x2b9628f899c95a7 0x1c1257cca9311ad)) (q (w 0xbf617e86bf09d2 0x9ae1358b4710d9 0x1afa274c4f71d15 0x30406284bb09ca) (w 0x306406486be8183 0x11fc060849d09c2 0x3062b886df0d9a 0x398a062c6df1131)))))) (q (q (q (q (q (w 0x3a2c436cfa70c3e 0x3e4c43d80c1018a 0x15c445688df1bd2 0x16fc4398f630ba6) (w 0x238a44cca290d9a 0x1b34733858f147e 0x1744592c495162b 0x15c42e985bf0b96)) (q (w 0x226644c8a291ec6 0x2392555caab1e61 0x21ec55d8aab1132 0x22b446f8de91f26) (w 0x174c36f85710d9a 0x11fc4398f631452 0x3406048998b7e 0x1994106829e96d7))) (q (q (w 0x40942de88710d7e 0x351469b83b709ca 0x13961f486df08fe 0x127401d8d511159) (w 0x2dac272887b072a 0x15c4366847f10e6 0x21c62ec88ac89cb 0x3a2c7d3840f0b1e)) (q (w 0x13962b886cd09ca 0x13941d8887118e5 0x1992272c57108fe 0x16cc0e584370a96) (w 0x15c436f84af0b72 0xac474544378bb2 0x2a6c667829d07f2 0x18d43ad85b50fb2)))) (q (q (q (w 0xf4c7d2806d00d2 0x15d444c8489119a 0xe7c05a88df089e 0x163c3018d510362) (w 0x1b7c26083b1092a 0x235421b811708fe 0x37a47c9887b0986 0x1764366857109ca)) (q (w 0x15d459242b1915a 0x2aac47286690b36 0x3e4c43d847f0dbe 0x1b342ea8abb1bd2) (w 0x10de43985710562 0x10dc0608fa71629 0x314334859b0aea 0x11fc36f8aab11ca))) (q (q (w 0x2aec6f48f9310f6 0x15c415886cd0baa 0x1302060c8ad10e6 0x1d82158c11f0dc6) (w 0x12be036843780d2 0x118c7b744e598d6 0x1cc13d80a88fb3 0x47c1f682e500fa)) (q (w 0x134425c8117023a 0x5e4417884f0a0e 0x235415d887302fa 0x1b94217842902ea) (w 0x10fc2ad8ee50aa2 0x2aae0bb812e9537 0x213c53b882f0206 0x140422c84b911a2))))) (q (q (q (q (w 0x2a6c46a855f09f2 0x2a6e77284290576 0x28a430e81db1159 0x33fc42741db9ec6) (w 0x3a2c77b84f511aa 0x2a6e201843f1536 0x29d258aca7911a9 0x27d430186350cd6)) (q (w 0xd241ae88e5148a 0x3c2a335c5bf0666 0xec24681f50d3a 0x2340af80ff019e) (w 0x29c048810315fe 0x19ac0b7816d014a 0x21cc13d82d71196 0x5d40be882f0b7e))) (q (q (w 0x100c28584e3162a 0x238c46882bb0a1e 0x29645688d51536 0x17e67c805f149d) (w 0x29e2328f631452 0x434465834102d9 0x5dc037812d0206 0x13bc271884f14ee)) (q (w 0xaec2e988df0c8a 0x2943ec882f0ace 0x286a07fc8d111a6 0x19dc62e884f0206) (w 0x1b7c2e988df0c8a 0x3d8c3ec882f01fe 0x2942b2855f0ace 0x19147b740a58576)))) (q (q (q (w 0x5ba07fc0a509d6 0x21ec09e8183067a 0x10bc0808ddb03a2 0x3a2c288842d0852) (w 0x3fc54d84030576 0x174c46f86cd1576 0x2944568f930ae2 0x4b62df8a291ec6)) (q (w 0xfbc0538e3b11c9 0x2354201843f025a 0x29444c88d301fe 0x29e0398a0e814b) (w 0x22b41f6827b00fa 0x11fc260811d022e 0x11ac1f782b30a16 0xaec439846518c6))) (q (q (w 0x3fe36f8a9b0806 0xb0c16087a11d75 0x1a7423a875f025b 0x29dc098848d00d2) (w 0x13ac27788cb11a2 0x12ec7458103023e 0x7c2cd88cd05f2 0x19ae43986df0c46)) (q (w 0x235c2ec811f05c9 0x10a451985b30972 0x11fc74588d1085a 0x19ac23786b9090a) (w 0xaec36f80ff0abe 0x232a07fc6e50806 0x4340b8866b8682 0x10bc4178a1b0206))))))) (q (q (q (q (q (q (w 0x13ac4278e8b07ae 0x100c15d856709f6 0x3fc46981e711a2 0xcc03b47d9814a) (w 0x283c2de849d1686 0x1ad40a981551f9e 0x5bc13486a30d66 0x1b641a489d5200e)) (q (w 0x10bc159817511ca 0x133c2ad8e3d085a 0x23542328c6308d6 0x234c0f388d10fb2) (w 0xaec21f887301fe 0x237c05286e50806 0xe7c77940ff9536 0x79c46986df096e))) (q (q (w 0x20bc27584df11a2 0x10fc2af84630c8a 0x1f6607f80a50576 0x36f253ac7451a19) (w 0xdf416488ad0baa 0x29141e686230c06 0x12dc1cf8a7511ca 0x137c26886df10e6)) (q (w 0x29407f88d109c2 0x1b9421f82bb11c6 0x1f6454d84030a16 0x13cc0bc884e9577) (w 0x116c546882e962b 0x3fc3ec88d5087e 0x3a2c58a855a951b 0x100c21f8abb151a)))) (q (q (q (w 0x29d2546c7d911aa 0x11a42884abb89c2 0x147c47286d91576 0x21cc54688d30aaa) (w 0x3fc20182bb087e 0x3fe54d87d911aa 0x5aa288ced10e65 0x1f6681d805d011e)) (q (w 0x57c47480cf16fd 0x291403e83010446 0x239446583f3142e 0xac40818117023a) (w 0x13443ec84b91956 0x138c26f84f311a2 0x213c417845b1d16 0x21cc46d817902fa))) (q (q (w 0x154437284030576 0x238c07f855b02ea 0x37ba26fc43f1536 0xf4c23a83a90746) (w 0x29dc037848d0922 0x19dc41784d311a2 0x159c23186450cfa 0x137c46a85650abe)) (q (w 0x2364052843f11b6 0x29dc5c544df81fe 0x2eda33bc39f0b46 0x239450b89b90602) (w 0x19cc12d86771956 0x26845df80a11c1a 0x13ac27788d1109e 0x29421f88cd09a6))))) (q (q (q (q (w 0x3fc46c84df11be 0x159c2b28a9b11c6 0x19f64dd89ac8cef 0x26e4180817b0ce5) (w 0x19f44728a17122e 0x19dc7459003085a 0xaec21f85650ace 0x137c46f80a50806)) (q (w 0x2a6c47180ff11b2 0x159e11188e882f7 0x285c5d389b91196 0x26b425b88e50dc6) (w 0xacc285814908fe 0x5ec2328c6307de 0x100c15d843f11b6 0x236426f88df014a))) (q (q (w 0x5ee54d88e301fe 0x285c5d385671371 0x55405383ec8acf 0x5bc08b811d05ca) (w 0x27541a484c104d2 0x232c2b388e50db6 0x142c0a4847f0562 0x10b421782b302ea)) (q (w 0x1194631855b07de 0x5ec2af88d508d6 0x21cc46d84df11be 0x1b9420182bb087e) (w 0x23640528a9b11c6 0x9a405440a781fe 0x5f4091882f00a2 0x14646a817510e6)))) (q (q (q (w 0x2a4c46b8b2b1459 0x46c35986ed07da 0x4fc0aa805115b6 0xd240b8816f018e) (w 0x156c216842f02ea 0x13ec27988d51d16 0x100c15d843f10e6 0x234c0f388d10dca)) (q (w 0x238c0528669014e 0x355a028c0ff1536 0x15942758e8b0692 0x234c0f388d10806) (w 0x1192063c0a5014e 0x100c02880c70566 0x1912028ca9b0cd2 0x19ec29640c789d6))) (q (q (w 0x156c1a487450e5e 0x14446f80c711aa 0x79c46882bb087e 0x14605280a711a6) (w 0x182c339825d1b2d 0x245c5df882f15e6 0x31c42783d711be 0x38ec46a84fb09d6)) (q (w 0x1bbc50b8a450446 0x79c468805111ca 0x3fc46c80a711a6 0x233454d88e3014a) (w 0x146368843f11b6 0x1b5c262847f096d 0xfbc053c50b014b 0x31e201846518c6)))))) (q (q (q (q (q (w 0x100c1f78429014d 0x3fe70685a2814f 0x213a091cbe5193d 0x1524745417b8282) (w 0x45c43d425d8a86 0x9ae3a6826a8567 0xaee36d841116b9 0xaea208cb8511c9)) (q (w 0x1b6c5ea42bb8e76 0x11ae1408dca885f 0x10be3298547085d 0x31226fc37f0915) (w 0x265c38f40c58baa 0x1c6c20f83cc8a17 0x155220fc5210882 0x27aa2afc5210882))) (q (q (w 0x285c174870b1d9e 0x2e3a2b2c6ef133a 0x17646f4456780e6 0x1442b446778ae2) (w 0x38c513848a8cf7 0x135405c8d9c8cfb 0x1a443a286668173 0x1b6c61d44d58d16)) (q (w 0x1b4402b8c168da3 0x27fa02bc74d0db6 0x86431d844d1e96 0x2e0a10cc6370ada) (w 0x20bc2a5811d0692 0x345a31dc17502fa 0x19dc45647d9876e 0x329a33bcf631452)))) (q (q (q (w 0x5aa4cbc8df0bc6 0x3a2c12e817902f6 0x2c421f84610ab2 0x5ee28a882f030e) (w 0x213c1f181791409 0x2dc4040806d0ed6 0x10fc19989cf07a6 0x61c05480b102e2)) (q (w 0x26b643988db119a 0x232c4d68fe7105d 0x145c28d852105ae 0x15402c839f0086) (w 0x19dc13e817b00ba 0x17402a80590766 0x3d2c65c887c82f7 0x113c16b88cb0b52))) (q (q (w 0x236c0bd88df122e 0xedc46c839f0cee 0x1d1c33d417b915a 0x145c69846778a6e) (w 0x21f607b8f9a8cf7 0x213a3ecc11d0fb1 0x1a2a4d6c5050e4a 0x26b412e4a8d8bc6)) (q (w 0x14d42744a9b8a2e 0x13a626e8a9b11aa 0x332159c11d0565 0x113c4cb41438286) (w 0x238c283884f19fe 0x12e40bd83ba932f 0x178c34582b31ac2 0x5ee46a88e104fe))))) (q (q (q (q (w 0x182c28d823b1c71 0x245c6988dbf1372 0x180c111817b11be 0x20bc4cb8a17148a) (w 0x2364602855f115a 0x236c46680c1072a 0xdf453d88e11132 0x22b2060c8d500a2)) (q (w 0xe40c380b304fe 0x30141cd882f0066 0x1bbc54988df06fa 0x61c7e5417b91ae) (w 0x5ec4718ea30126 0x304602839b105e 0x13a446a889900a2 0x3061be8a7b11c2))) (q (q (w 0x5ee2ab81790ac9 0xb04162828d1ff1 0x5ec28d8d6b13ea 0x232c0bd8521051b) (w 0x40c1118611023e 0x238c46b8a17148a 0x1a8436486cd0976 0x233446a80c1093a)) (q (w 0x306274847f11b6 0xe5466d82b31ff5 0x235c1998a8706fa 0x1d5c46f8a931372) (w 0x2364377818b161e 0x11fc27c88e305f2 0x265e53d88e11132 0x3a2a54dc6010e39)))) (q (q (q (w 0x30402884eb132e 0x19fe146867e8183 0x26b450b8521061e 0x13dc28288d5109e) (w 0x1b2425d88e30206 0x3041fc8d2f0d42 0x11fc46d88cd09d2 0x2334081867e8183)) (q (w 0x368c46544e991b6 0x12ec36f86e311b2 0x2ff45ba851709d2 0x285c183830f0aae) (w 0x238c42786ef02f2 0x13dc281850511aa 0xfe423f88db119a 0x185c2b68bba89d3))) (q (q (w 0x1fbc46c8637160a 0x205408286df13ea 0xa3425d87c31ad6 0x88c28b851b18ae) (w 0x236c4668a4502f6 0x285c23f8489093e 0x91c64883388cff 0x1f4c377871f13d6)) (q (w 0x13cc74547c38fd2 0x47425c83b30fdf 0x13a4060887d04ba 0x1b45af87ec90fb) (w 0x23347458415140a 0x19fa4cbc17911b6 0x238c2908a4507fa 0xfbc751855719fe)))))))) (q (q (q (q (q (w 0x12ec37188cb132e 0x4bc09a810308fe 0x5e45ba80c1019e 0x974274887d109e) (w 0x14d4745467f89d2 0x24c01a452f8a5e 0x5dc031882f07ae 0x33c097813102ea)) (q (w 0x20bc0c4803487af 0x10d4214806300de 0x5d406182f690fb 0x12e421a887d026a) (w 0x52406783d70206 0x235429780c11d16 0x235427584e90cfe 0x13ec42740c18cfe))) (q (q (w 0x30633f88d50182 0x30e2ee81cf03e9 0x31640368b5f1cf1 0x281409a8559115a) (w 0x236c4668179025e 0xbde06084c311aa 0x3a2c04980510155 0x20bc0c0806309e6)) (q (w 0xf5e17b884f00de 0x604049815502d5 0x1bc417807d0566 0xbdc42783d70fde) (w 0x2047be887a82ab 0x5c409e89cf173a 0x13cc745809302d6 0x5f4081882f04f6)))) (q (q (q (w 0x55409a813102ea 0x30426188d510e6 0x55645682f7109e 0x31944e780811839) (w 0x12cc0b58171027e 0x2aa17bc0930302 0xacc098807d00c6 0x9e2055c1810206)) (q (w 0x21ec03e8ca91902 0x130409e813f0766 0x24c17b80ab02d6 0x604060847f10e6) (w 0x113c46f843f0fde 0x23540aa8451105e 0x30a055c0c10986 0x24c43d83bb006e))) (q (q (w 0x9fc05980b1011e 0x17740d78298806f 0x61c01b40c3839e 0x2d7c05a88cb0562) (w 0x114031806d0ec2 0x4bc09a87ed115a 0x2ac427817916ea 0x10fc23f88db119a)) (q (w 0x113c46f8441088e 0x23540aa8451105e 0x1fb201bc0c10986 0x3445ba8133086e) (w 0x11042b3884f02f2 0x236c466843f088e 0x139462c4045803e 0x5e40688a050ab2))))) (q (q (q (w 0x13cc5078e8a8157 0x114055884f00fa 0x236c466827b030e 0x1cc259810308fe) (w 0x235444c80370566 0x30426288e10986 0x2ae0be89bc808b 0x2ac41780451159)) (q (w 0x30426188d50206 0x5b40498ad2808b 0x14405740b582e2 0x204192815f02ca) (w 0x2d419e89cf04d2 0x21cc0ba8179109e 0xccc5b8866a82ab 0x23343bb884f016a))) (q (w 0x403409980690912 0x114055882f02aa 0x30426188d5019e 0x20bc4278181006e) (w 0x30426188d50156 0x2cb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,32040223829836485148057604),(4,139649050722388),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,139102516093015),(24,92370050818182),(26,7674566192526900969608),(27,549710365064744937062173933588),(30,73753035317191154599231637),(34,549710365064744937063785160756),(40,14027227188),(41,9076843046387410083975),(43,77078356151944722050113698),(47,9408924972111030304974),(48,609136323133350497794323972231),(51,508963937195270151),(61,105007051874326),(68,8560329707622524969126),(70,6936696433976968110220),(74,572019281996005463),(76,8560329651539981877303),(80,68727060406301),(82,1121518367436087494),(83,76171514123198722114986191),(85,6509740049),(86,5192893617573409778599405383106694),(90,4503200068977317249492131974881332),(92,2150170652589545835751205056823317),(96,7969961830872479948852),(97,596756921153905565721448030341),(98,1085494519158989007),(99,76171514195257416134353105),(101,100067639189659),(102,968371786755506323),(108,5704687635),(121,959366237707739270),(124,6778691613),(126,116560313417877),(127,18777455066105986574615505611329585196),(128,1071984270166769830),(131,1842020080779714564),(135,1335409),(138,117110270566547),(145,3837386691972967055367),(150,14462706751190205644806),(161,968376736168444051),(170,4503200065953895841761340309274657),(172,80273342496881),(173,68723503702045),(174,62871116281942085179941006),(177,38085074302354262623354902),(178,4503227310610390524413328864018454),(189,4686036002956274024500),(201,222108194734179),(202,218259904036963),(203,224307217989731),(204,213861857525859),(205,1121518367436087446),(209,118209782366374),(213,1315079681447600132),(214,1315106069726666756),(221,810742502202318980),(222,11953940565911451246596),(227,32038674285319895036256262),(228,1324114368627269638),(235,2535605767862188588816278011412508),(236,1035927981531652230),(237,626470505481372521047733903412),(238,1121523316177797284),(240,563017029469773901),(242,1121514519011033236),(243,66527433515093),(244,8449613206687674122437),(251,29140346839060),(256,1806001728584532012),(260,508967238012370989),(263,459414994439020564),(264,74357239927539943622721671),(265,554003234286264358),(266,102266259734690),(268,1416262035549779937106419903347756483249455159),(275,77077913371531361771659426),(277,6383316631413488566420),(278,628946084029577244384978870422),(279,609136625549358428175966994583),(288,30239925592079),(290,3318039),(293,633902378322665666335762530401),(294,5192886172401683367290121199845428),(295,9408924972111030116527),(296,594278926303732231058777817224),(297,628947897750361596845895565510),(302,1004420928095289396),(304,563003285440143392),(307,633901773933556344464017268898),(308,102266460979345),(309,1139543212245262498),(310,117111814070405),(321,37480611392548597035008028),(326,172884213733446480681464536124682423074838),(328,14905230450026009223186),(329,67625804152854),(330,140204712829091),(331,118209647976595),(332,596757225156310956348273868950),(335,837769598330101906),(344,999917328870719671),(345,968372886065676340),(348,140203906965565),(349,9408979014206107541666),(355,140204511797463),(356,1026919676791791668),(358,609133602644441523650890629287),(362,139102516478039),(365,562996686356914205),(368,9076811516241478590614),(375,441397847553171511),(379,5010351926304287991935111798169745),(380,8523409190731657134287),(381,1144046262788087982),(382,628949711360505988119847649435),(383,1139515171880190099),(394,103915996954786),(397,604169449632427742867517317268),(398,633901773896662832675353378978),(403,77380107959970117470109856),(405,68725181480980),(406,69825297080375),(419,74357719601440902302318798),(421,37480611392548597034950684),(422,1148522920622260386),(423,9408839379524223475862),(424,77380144830940816776495277),(425,77380144857964064949264560),(435,604186074354943536044875022504),(437,80273342496835),(438,1010193228048634083570570797104),(442,887298196832829572),(443,896305396087570564),(444,950348591616016516),(445,124804368744580),(449,207994783005536661040665788422),(452,1013427027972620340),(453,119860593524904),(454,6778691589),(455,11953940565911115702276),(459,125358554316997),(460,116561924366468),(461,125358017388676),(462,125358554259588),(470,495453140528324615),(471,12027736550504854511622),(476,563017031214342189),(477,126457663250566),(478,126458200121478),(485,472925795334225940),(497,15053020595190753755202),(499,923326993851793540),(501,77078097897519443577839794),(502,932334193106534532),(504,572013784035156023),(505,986377388634980484),(506,633902377990552206066352316566),(507,5172635970095348083144870864814295),(517,5111771407403501709985382514655396),(520,1139528915305349172),(527,4686022491057880162372),(528,38387453479846891496267846),(530,1842030525603495980),(531,69826572378191),(535,1148557009375387855),(546,4685941425714160517175),(550,4169459613798752854093),(554,3984965149811403816965),(564,9408947495606255108253),(565,9445818437715709108369),(566,7584096285),(572,6308945939),(574,14351972260597132320786),(585,563012082606710829),(588,119687567288490561699856416),(589,3691249671),(592,68727060865109),(593,8781582528674029494438),(596,4686036006805034360880),(598,8892402627796626964589),(599,218257487446025),(600,1035947224662728838),(602,10133700628),(604,999917878962077846),(607,1491011),(613,8523404687681584226503),(614,100066363441206),(618,596758434119235748101247860910),(620,4685932413567103328260),(621,69825095983130),(623,5704925261),(627,628941247698974383220416757902),(645,110621398517234025747955790),(647,138553499222172),(648,5172633493308612027649046307143834),(650,6510329873),(660,1135030265628426395),(662,5192893615759651929623108637851681),(665,8301953676907440742550),(670,9445818456959042052256),(679,1026920776303419446),(687,8523620431),(690,4686036002956072353820),(691,62870636635070971340005509),(695,77078097884011944035672226),(697,15436906723),(707,2617507847),(709,73753072152125359902728340),(710,1787965339506745350),(713,1062977070777794724),(716,30225580658762184805892100),(727,262472306053458114634320543810),(728,9445867977310804901995),(731,4686035996358533095479),(733,454892702778163205),(736,38387859393796452441759781),(742,8389042205),(754,9408947486809692741782),(757,1013431976379195575),(759,14499438108649581494276),(760,65894058146370255682830456),(765,4169432579004298559535),(766,38217860739756093822885803305158148162),(767,131948576833633),(768,468430992672546863),(775,1153045214162247888),(778,13429788193594314358860),(779,13429734148748914294828),(780,77380587593332631518183569),(781,307042076882518952194490089516),(785,74357461301979627019059332),(791,17046528094),(792,1135039063399170220),(793,1135037413527748780),(797,77076953911106461466263585),(802,8892344073304956895284),(803,13503521126143398363182),(804,13503584177088541343790),(805,311994441502579288907440308268),(811,65288635654557348558962711),(815,9261373541367915528358),(816,1144046262788341934),(817,1080995317645164718),(818,1144046262788145326),(819,1144045712428351662),(827,77077323008161508278665268),(829,1004372544281518183),(830,32039670517602760693817350),(834,70126220757660545743331415),(852,1103486374928408733),(855,126456656355462),(869,5756041750219114651701),(872,9408924967162288111778),(893,76473634987712128990462130),(897,46733271146516),(898,1144052860663316666),(900,215426956565512053559178346500),(907,51682885427219),(913,77077507516135194125549702),(914,6510329885),(915,5704417285),(919,1153061708313116862),(920,1135032458745126981),(922,876598),(924,1148557008301646014),(941,1751936540138848260),(942,8191210140627708854419),(943,1769950938648330244),(944,1787965337157812228),(945,468429892288544804),(946,1751958533056086060),(947,1823994134176776196),(948,139104663273524),(949,1842008532686258180),(950,486445941139333188),(952,77378263010813479612579997),(953,9408947495605785346205),(954,3252501),(956,3186967),(957,3252503),(958,25994340335139282386731012),(959,4686017992406457778224),(960,32989308690452),(962,3318043),(963,3350811),(966,1301576577401798660),(968,3318049),(969,3350817),(971,3219749),(972,3252517),(974,3350821),(975,3186983),(977,3252519),(978,3285287),(980,3350823),(981,1769972931565568044),(982,14352044320389790793794),(983,1783483730447679532),(984,14499618272979467206722),(985,1819512527466643500),(986,140202833264782),(990,3285297),(992,11252991316006586122306),(993,21104029996757697347177748377106882614),(995,5704925237),(997,3350845),(1002,3350847),(1003,572024229798355023),(1004,1040450275608510599),(1005,3252549),(1006,3318085),(1008,3187015),(1010,3252551),(1011,1472713363241877508),(1012,14942340130748496445506),(1013,14647120165776485146642),(1014,14610298737421724516418),(1015,7859240829085774225460),(1016,222855202075917003446466691076),(1017,544992186539229222),(1018,544996034964398118),(1019,36573843430036157654892551),(1020,3318111),(1021,140203907317905),(1022,4685981958661636636759),(1025,80273342496875),(1026,92368775725188),(1028,1026900988382969956),(1029,954843394345042004),(1030,1134987379439861884),(1031,1143994578694602878),(1038,1080944183911415920),(1041,963850593599782998),(1042,819735405523927094),(1043,1035908187637710950),(1045,657604719426961424),(1049,1062977070777794597),(1050,1463717712080592900),(1055,88255422209552704338296836),(1060,140204511797470),(1061,31435871780660139377737737),(1065,1153061707440578735),(1066,1008886589873487968),(1073,32040297616812779986280454),(1078,604187585475324561788092661965),(1080,1049465722139738164),(1082,161085299392611),(1084,544994935452770340),(1085,810728206269186100),(1087,567041827846159126976353247292),(1088,9187514495383337353363),(1090,77078319244940828349309135),(1092,307042076661112988414421516332),(1094,633902378470248625024578281678),(1095,74961665957369359715844246),(1096,1369121227842879497),(1098,1148557008704381135),(1099,77380587593332631719485585),(1100,7933059317379904643124),(1101,47832446869511),(1102,114905944997896),(1104,14228693157),(1106,5839044627),(1108,6912925715),(1113,633901773564598933446817456290),(1120,4169432579004164341805),(1127,1117012568181407864),(1134,628949711360505988119847714994),(1139,609136020754362200886062203014),(1140,314468808837270880602240155676),(1147,3837377677627759239221),(1153,70126220951341721758015622),(1155,32989040254996),(1157,1035926876180766772),(1159,2150158270771006118239077111218180),(1161,314470623664994976676175855620),(1162,14647097636781151133702),(1163,8855473082259450224692),(1164,1144039658134380649),(1166,1026920778719633462),(1168,1116972980930379896),(1170,1026937271394050132),(1172,57181383213061),(1178,90713400713236),(1187,508963938873499696),(1195,123616465476733269268643844),(1200,126459139006569),(1202,7637744768020833730696),(1208,139103724535895),(1214,55531041947701),(1216,572025878461669447),(1218,572025877991931983),(1220,8389353532),(1228,463924093772251215),(1229,604187283280763150677002821838),(1230,69827377741886),(1231,16979255381),(1232,68727060734029),(1233,77380661380308377741394082),(1234,140200551743650),(1235,69825297276990),(1236,46733271195701),(1237,46733271162933),(1239,3837386676579804168214),(1240,46732801212438),(1241,131401304367238),(1242,1071984270166614182),(1243,47832447057940),(1244,572025879736934462),(1245,1153061708313116883),(1247,67624126308374),(1248,51682885394454),(1249,34088551882774),(1250,5839167508),(1251,9408839395470833500310),(1252,311992929939422362203222278210),(1253,8744567407048492089396),(1254,138549270642784),(1255,12819202210),(1256,495453140528439366),(1257,136350247354464),(1258,1148553160883421371),(1259,9076811516241478590662),(1260,9408961004756541432034),(1261,9445854497302006997205),(1262,7933032285888549273732),(1263,4464621033075656753200),(1264,77380550740384577997488252),(1265,3837386685927398170694),(1266,12818825270),(1267,58830852235349),(1268,9335137996365948010692),(1269,69827377872990),(1270,68723436593188),(1271,572017632124526614),(1272,468429890140667909),(1273,47834460618772),(1274,69827377872958),(1275,110621398472192531379150926),(1276,5192928277474739096609399801045044),(1277,102266461036706),(1278,30240126828564),(1279,262470492037476332793191841836),(1280,572019281996005438),(1281,62870636653085369849487502),(1282,6510190624),(1283,69825498669118),(1284,382843355748802580),(1285,8191340745016902598798),(1286,62128917299232),(1287,7637744766371566289032),(1288,68727664451613),(1289,53198639728292136364343429),(1290,68727664648261),(1291,8523849788),(1292,1099005867796832419),(1293,1946337297),(1294,2271904730338006202848682145497134),(1295,999899733328838798),(1296,1824004582758588422),(1297,34088551882790),(1298,9445881522749001547998),(1299,32039670540121858879045636),(1300,1026919679208005684),(1301,623995533130310267332200071364),(1302,623994323909329235074650570885),(1303,32989040255012),(1304,572010484829143110),(1305,6778691666),(1306,572010484829167686),(1307,13221142610),(1308,468430989786751023),(1309,486445941139349572),(1310,508962288934977606),(1311,15905841277),(1312,75566866777478066511241399),(1313,51682885427238),(1314,8523849836),(1315,7584096350),(1316,46734747541533),(1317,1144046255204147305),(1318,105007051874342),(1319,117661570228358),(1320,34088551882759),(1321,16711598134),(1322,16711860310),(1323,1153025970023956541),(1324,7584096288),(1325,633898146676441616215547707565),(1326,572010484829044791),(1327,9445818464106941382829),(1328,33539064520742),(1329,1153058409375523029),(1330,1148557008704086178),(1331,1148555905367113890),(1332,819747497467109446),(1333,75264635367612055832600772),(1334,30240126844950),(1335,16711843924),(1336,62128917299217),(1337,6778691604),(1338,1148555360108077278),(1339,98966516178965),(1340,14026547232),(1341,16711581748),(1342,1026920776303296532),(1343,6778691637),(1344,9187541525778134745284),(1345,999903581418209422),(1346,17047691390),(1347,69219305176161721517637780),(1348,6778740821),(1349,46732801245204),(1350,72846562344935913623519401),(1351,42540407629094653310382288314320568477),(1352,633901471333153050184327233708),(1353,68727664943205),(1354,4169450606598088532013),(1355,495453140528414807),(1356,9999917124),(1357,38387896273771601955930159),(1358,131952670416928),(1359,46732935602212),(1360,5704810549),(1361,16711975012),(1362,7584096273),(1363,6509821969),(1364,73753035317191154129543332),(1365,15944395161617),(1366,68726725189652),(1367,66528037576771),(1368,311992928684886121060193632278),(1369,68725181546556),(1370,16913473660),(1371,46732801359908),(1372,9224227824150620029085),(1374,11275468809),(1375,92368640671764),(1376,69825297104947),(1377,47834259308599),(1378,47834460241940),(1379,5839167541),(1380,2150170653798360943369593620054020),(1381,69827377897573),(1382,8191340761509778399374),(1383,391851654179504150),(1384,9002984003701568995476),(1386,105014568083478),(1387,9445818464106941358256),(1388,8560320698775009263749),(1390,29139205685253),(1391,609136020754357694537386868870),(1392,68723503702036),(1393,1144031964371361887),(1394,572025878663061566),(1395,68723033915421),(1396,68723168157725),(1397,495453140528291910),(1398,4058752127208035762198),(1399,508963937195270152),(1400,8892267488468502978696),(1401,572024230469492830),(1402,1121523316177813670),(1403,47833453936695),(1404,8412526014272147169332),(1405,9076811514592278274246),(1406,46733808074805),(1407,103915527094429),(1408,9445881521099733999806),(1409,9076798001593164415059),(1410,314470321470415540720478142508),(1411,468430992404308006),(1412,8781695141208258961583),(1413,4686026999605779816518),(1414,46734747770951),(1415,9445746394417134698656),(1416,77380144799408473029337248),(1417,563017031214735420),(1419,8781505959783715618961),(1420,1765480327390117934),(1421,56631157776406),(1422,9445872513900143747260),(1423,8855473099851636269140),(1424,56630687973398),(1425,11274731572),(1427,141304224088176),(1428,508963937061052424),(1430,1067447680156934276),(1431,1085495069048594558),(1432,8892371100950437871782),(1433,495453140528324646),(1434,9445818464105330507885),(1435,495453140528439334),(1436,4686017992406793510960),(1437,544997684566949905),(1438,7010605009111415439502),(1439,1135032458745421929),(1440,1148550411634221218),(1442,9408970012501860516002),(1443,139100905914530),(1444,9076870068535266418886),(1445,633902378211998707192077582498),(1446,77380661402821421431185430),(1447,9261364533069014925476),(1448,633902377990552182424973082774),(1449,1026940575633997924),(1450,131400163344446),(1451,563009334029361188),(1452,5704810525),(1453,508963939007627272),(1455,1787965339640979460),(1456,572019281996030039),(1457,17594132267013),(1458,62129588469808),(1459,1116994974048518160),(1460,279253416822448149),(1463,47832917008403),(1464,4161200147),(1465,4501496501875354673202),(1466,69825498669088),(1467,1080949680596918300),(1468,46731727372293),(1469,4501460462632102674469),(1470,51683154124870),(1472,468429890140741637),(1474,17114833111),(1475,1117015317564457080),(1476,1080933736537448515),(1477,6644473876),(1478,34155991781788153232621605),(1480,69822679752751),(1481,1144034165945630846),(1482,1148557009710989502),(1484,123314344747334449559617602),(1485,53199119357155448965939336),(1487,7181320242),(1488,62129588469840),(1490,633894821650777292974023303328),(1491,4685981960860727042128),(1492,311992929976338370547801489474),(1493,1135032458007085123),(1494,16912310332),(1495,572025879736918076),(1496,32038784983802034472189980),(1497,17614096554156082120650568836170743836),(1498,4649056922774018572332),(1499,1153024870512328767),(1500,1024107),(1501,563003834994483255),(1502,8389099579),(1503,8389091357),(1504,508966138500735047),(1505,1117010915222388856),(1506,69827176046639),(1507,131952200777756),(1508,69825296998447),(1509,1153061704957296797),(1510,307042983687519092713074475052),(1512,8275485590897981956027835883208736),(1513,1148550408748531872),(1515,62129185644621),(1516,32947139568993738032529436),(1517,30239858483222),(1518,8389009453),(1519,144297005587169337887797071298041693143044),(1520,47832447107091),(1521,1148550408748531869),(1522,468430992672219143),(1523,563017029335531597),(1524,32040260844939413081341956),(1525,468430992672809039),(1526,1135029716073300092),(1527,77380661380308928101482672),(1528,486445941273698372),(1529,468429893160902701),(1530,8523702366),(1531,141295700902000),(1532,9445881516150925017278),(1533,6509797393),(1534,572024229395554336),(1535,468427692862652424),(1536,69825901322327),(1537,108312969494662),(1538,57181114761233),(1539,131956697145449),(1540,123315119627687931564097602),(1542,468429892288651341),(1545,66527634972742),(1546,69826370846779),(1549,62870636594536925292011662),(1550,8892262985418631422092),(1551,1085494518219399313),(1552,68725181653069),(1553,7305658333200229924999),(1554,2271899778577775274351287710793772),(1555,2271899778577775274351287710793789),(1556,277332120402588641210264829996),(1557,626470504595802700874704461969),(1558,8892375605650314944687),(1559,981902380337037398),(1560,9408947493957323702462),(1561,9076798001594171441302),(1562,6107603012),(1563,1139547058992291960),(1564,74961370777932934717407352),(1565,9408947495606255190178),(1566,140754603065566),(1567,33249297426088228964261943),(1568,1153054008510218385),(1569,131400163344478),(1570,999917878961684551),(1571,73752887684684622807072900),(1572,74962477623119650682880150),(1573,6510207008),(1574,108308875231240),(1575,53332421533776),(1576,1026940575633998021),(1577,604183655986736918782690312340),(1578,633902378211985201893505482950),(1579,122408425186410819356295234),(1580,119688342092277903713206338),(1581,1004420928631717972),(1582,9076798003793396162710),(1583,4612194982366664065072),(1584,77078245480477032680317118),(1585,1080987069898653895),(1586,132503634845858),(1587,1148554810352263394),(1589,609133602644441471966393925640),(1590,70126220933327874010955926),(1592,8389492827),(1593,574474002033400409435856822470),(1594,609136625549358428175966994566),(1596,633902378359595187678180262094),(1599,7674638264415596716172),(1600,8892267488468502978700),(1601,77380661420846272550281435),(1602,15053002578593220976646),(1603,436893149622231072),(1604,1842000837849948164),(1605,563007134804754509),(1607,98531291680774055686422596),(1608,69825297096763),(1609,3837386691975785865248),(1610,468430992672677956),(1611,468430992605569092),(1612,68726255427661),(1613,4706088535477877643381044008779910),(1614,463904850171019311),(1616,17614360195764928077450771906454241284),(1617,1148557007630540963),(1618,109414628261968),(1620,7674638256168252850309),(1622,277331515939669825596911108140),(1623,131407076188294),(1625,40546017948455235769150623125876261015),(1626,468429892288561160),(1627,123709354000547),(1628,508963937866604583),(1629,3173137251242355195924),(1630,62129319985231),(1631,126455112474729),(1632,9335137998565172445353),(1633,131952670613609),(1634,9003096605238333579428),(1635,1121526065091354820),(1636,100616589467780),(1637,572019281391935567),(1638,815243902068105350),(1639,97926828761958442332684358),(1640,1121527164602982497),(1641,140204511772897),(1642,10810269458237556883522),(1643,1148557009912316094),(1644,20605326119329653072614739004164243522),(1645,62129386848273),(1646,55531042127892),(1647,62129386864657),(1648,3984965149813551693844),(1650,53332421566496),(1651,52232909922324),(1652,14757823148216879308818),(1653,5839020087),(1654,105011884302446),(1655,131404458352765),(1656,5704802357),(1657,69827377520690),(1658,13503584177088541343783),(1659,9445881507353825247377),(1660,1148550411634647238),(1661,53329870954518),(1662,53332018438166),(1663,6510215197),(1664,6641377364520427208759),(1665,67074706038837),(1666,9445881516150320775343),(1667,1040457421158785193),(1668,609138438975003871658447847592),(1669,8301967182757513920662),(1670,9445881521099398504670),(1671,5839020054),(1672,9445881514501254799550),(1673,9445881516150522241214),(1674,67),(1676,1153061708313141438),(1677,9445881440825787473975),(1678,140754603090127),(1679,572013783833829438),(1680,30830043577577798159613956),(1681,2147647505),(1682,77379554463065167384281233),(1683,9076770979996205965462),(1685,14227628085),(1686,1153058409308528856),(1688,572025879736934494),(1689,9445854496203099398360),(1690,508967238012108817),(1691,9076798002144061571207),(1692,999917878962151559),(1693,9187514498681872752846),(1694,72846340682231216505757705),(1695,9076838537839242788999),(1696,9187577559523157352663),(1697,9335137996365948010660),(1699,71637304344289428509073540),(1700,74357129229057803783684231),(1701,1130525566757953671),(1702,1842008535035191302),(1703,1112493574183149725),(1705,57180443664405),(1706,62871706577752443885592712),(1707,1153061706366836926),(1708,72845344589573134576918664),(1709,1040455223477985427),(1710,423386197419933718),(1711,981901280825409620),(1712,1076479072627450006),(1713,47834460635158),(1714,9408911461862038323398),(1716,9408924972660920205478),(1717,2576128490155799620174094440783916),(1718,74357424408491479600349390),(1720,1040457421293019305),(1721,68727664943181),(1722,3837359668177857462295),(1723,1148550411231658160),(1724,15089819494550180372486),(1725,131956831363177),(1726,51682885484599),(1727,1139542654636695573),(1728,69827377405981),(1729,68727664451629),(1730,69826371084375),(1731,73752924623204367514050724),(1732,42208100642531451327920473807355355291),(1733,68723033915437),(1734,131957436235919),(1735,391858251249369095),(1736,572017629976780822),(1738,122601385639958),(1739,2576128491667288936085707345477676),(1740,544991085618315332),(1741,490949539357368390),(1743,5192928265382676990855906528378902),(1744,9003056070092773425261),(1746,77077212323189069018562710),(1747,9261373532570816012438),(1748,572025879535558743),(1750,9076798001593970114583),(1751,490925348289396781),(1753,15944260919304),(1754,4990064567963310287404147288637574),(1755,1134986279256858705),(1756,1076422440597127248),(1757,1117024657037074513),(1759,508967238012510256),(1760,131957302001805),(1761,1008926177124515936),(1762,734156016010969188),(1763,7674633757517434462344),(1764,262470492037476332790507159556),(1766,98229908794118235862171714),(1767,633902075796053850299794063534),(1768,4058752127205888016406),(1769,572013781216305199),(1770,116558701961237),(1771,1153061708514443439),(1772,954848886936477746),(1775,247607957346947703477347958790),(1776,1153051809486839968),(1777,4686022496006420889679),(1778,69824827506767),(1779,14647106646730057334788),(1781,119687567288493311217205314),(1782,68725181423645),(1783,32039855016569794759639046),(1784,9445881521099197178046),(1785,47832917008437),(1786,1062977070777933987),(1787,32038674276312695781498884),(1788,1153061709118447799),(1789,262474119626695511910847709250),(1790,9076870068535266394151),(1791,51682885673015),(1792,1071983720276615337),(1793,8191340761509778399382),(1794,1139514621787815964),(1795,1148550411634647206),(1796,68726724976693),(1798,279808000370424893023302664236),(1799,9445872480910432272541),(1800,9003096601389706879145),(1801,309519165997544756919495245870),(1802,14647012066189342294020),(1803,46732801130504),(1804,5071211541165059883753948109504658),(1805,123708883837075),(1806,1148555360645005502),(1807,4685972946511357853718),(1808,4464621033075656491025),(1811,562982392705753108),(1812,508963388580823108),(1813,2150158270771006118243477641109550),(1814,69827377856572),(1815,55531176370196),(1816,55531176370229),(1817,508967238281003105),(1818,508963389252026455),(1822,69826572460119),(1823,279807395833728110513388732462),(1824,68725181481013),(1825,126457663250575),(1826,55531042127925),(1827,14362796118),(1828,105009199374389),(1830,139095402348572),(1831,17614360195764928077464284904494039061),(1832,1139536611148849264),(1834,307042076661112988413951754284),(1835,262463237744594295481530769412),(1836,1144040757646008425),(1837,14362001462),(1838,391843405895991315),(1839,9445881521099398504638),(1840,963874229877907476),(1841,9003096605238333579460),(1842,5132024103121443089840328007811204),(1843,76471790025011701868167220),(1844,1013423177936904244),(1845,17614218290707897049534109230584750124),(1847,1135026966690889852),(1848,1035947774888738918),(1849,10804756496),(1850,141304357847136),(1851,9408924972108949561510),(1852,98967388340276),(1853,797199263431647311),(1854,819754093932625941),(1855,391858251249393671),(1856,1085493417432424617),(1857,10805313564),(1859,9408924967159201022109),(1860,1842018981268070406),(1861,981897982156111924),(1862,88859885128367218314625047),(1864,1135006070466060309),(1865,1008905279020638229),(1866,68723503702052),(1868,468430992873914404),(1869,1080962874132307989),(1870,140204511600855),(1871,17593662578695),(1872,12282396724),(1874,123156644495414),(1875,47834460512276),(1876,118478567708927282362368006),(1877,139649319157814),(1878,17046683702),(1881,572024230469156911),(1883,563001636575395866),(1885,1324114369768120326),(1886,468421095188398085),(1887,53332622368789),(1888,572010484829167637),(1889,4685981960860726591535),(1890,15089828512196742103095),(1891,3910993502292410744876),(1893,1315106070867517444),(1894,10773348928149528936452),(1897,136349106503689),(1898,74357830281905344559308966),(1899,74356280566225577106915463),(1900,9335137994716478775460),(1901,4612194984565888819268),(1902,604184865318429938479120285828),(1903,4686022496006420889647),(1904,262470492295739762522475110406),(1906,1139528365549494324),(1907,2292169807571370293487072987627524),(1908,8597119579990615269518),(1909,468418346275315733),(1911,9408956494009484279928),(1912,631422266376491896438263136413),(1914,98965710602249),(1915,1139534414608760884),(1916,1476558855),(1917,8818012098225100079126),(1918,574473999819390250738065793106),(1919,572019281996062807),(1920,797199263700156496),(1921,5172633493308612027649046307143830),(1922,1819509227992162308),(1923,3136216737647807332357),(1924,1112516666678870180),(1925,91812912316438),(1926,4649056922774018555943),(1928,2555846079644826301157929310846998),(1929,262474421489161483201370275844),(1930,17614360195764928077432756408097587204),(1931,37480611401557445557133340),(1932,468427692258238472),(1933,1139537711398051893),(1934,2515296122368414715968483146350636),(1935,1139503072822354004),(1936,117661570228367),(1937,9408979020804318355618),(1939,16711483446),(1940,14228693124),(1941,9335174030110769184956),(1942,1139543212379906260),(1944,631419546256495266526410383522),(1946,604186074354943536044875063464),(1947,628947897750361596845895303334),(1949,10773348945742050795524),(1950,47834460512309),(1952,574473998380395573308752715798),(1953,5132071149981424160061995609325730),(1954,71635791567149200395419796),(1955,621519652904165554189638140072),(1956,5132024103121443089840328007811207),(1957,69826370822199),(1958,1130507972356915350),(1959,4169459613796068098093),(1960,92369446412309),(1961,1148554809681158351),(1962,9335174031760842088664),(1963,125355600846953),(1964,9445872513899808186556),(1967,1139534415010627612),(1969,1035926878462746676),(1970,1035927977974374454),(1971,1035953269560516713),(1972,125355265302633),(1973,8855473082259047522356),(1974,1080963974248079414),(1975,1080962874736451636),(1976,139102583586937),(1977,8560329651540653170743),(1978,29139474219027),(1979,139102516789416),(1980,116557896908809),(1983,16980385975),(1984,9076653868810755031091),(1985,8191286718314249896081),(1986,8301967182756507205777),(1987,1139534415011627092),(1988,62568921720526574835605640),(1990,508963937866588197),(1991,56631157776435),(1992,139102516789276),(1994,139103321096220),(1995,14905446626656480772125),(1996,125358352932996),(1998,1139527815927349276),(1999,65894058146399393546289284),(2000,423386197420032007),(2002,544997684701659216),(2003,1031444175731146949),(2004,70126220757662195010773079),(2005,486445941273698389),(2006,14228578388),(2007,14227767350),(2008,15033172022),(2009,10469425180),(2010,85765531279381),(2011,14315123807345938309124),(2012,16643981366),(2013,468418896635412488),(2014,16711942240),(2015,1139533865322020892),(2017,1144053407868239900),(2018,9372085517256621465621),(2019,30830043654138991824912388),(2020,16949421718935311118213910300859711492),(2022,1148557009710727263),(2024,51683154124822),(2025,69825095983126),(2026,2150098844510337046311130433110020),(2027,1139543212379906212),(2028,77380144848943670346965168),(2029,391843407708028957),(2030,16107044918),(2031,139102583947432),(2032,76472417160258765120266293),(2033,436896996302168093),(2035,57181114777617),(2036,77380660763244850986926135),(2038,5192925804921273132636621099106478),(2039,65894242622850078675615876),(2040,131956831748201),(2041,9187519006128649609381),(2042,122106193731488467680346156),(2043,139103723774005),(2046,89620667441185),(2047,1499188),(2048,9335034403677772824780),(2049,1035947775090065607),(2050,572019281593229374),(2052,9408884439714182652111),(2053,2535581007851001123897026340339718),(2054,2147663877),(2055,8301971678658546483336),(2057,3911092592480805453844),(2058,999917878962077875),(2061,1139528367697477686),(2063,37783470270965980770877486),(2064,1139533859148005463),(2067,9187577559523090243800),(2070,3800452665382124576807),(2071,1148557009375502524),(2072,1139543212245418147),(2073,2150170653798176453410861072367660),(2074,495453140528062471),(2075,5704417299),(2076,5192928280801130306443336580513926),(2077,126457864577158),(2080,51682885623830),(2082,1335350),(2084,1335416),(2086,3910970979345934680080),(2087,11215841098488869036041),(2088,752698978908615518205776330785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d840d7cc590aad 0x3441ebca0504f3 0x4034099806902ca 0x2334055882f02aa) (w 0x235401b80cf11b6 0x55602280c10986 0x33614d81450199 0x33443d80c31159)) (q (w 0x1fcc46c83b11d16 0xac422781bd11be 0x13446583d307a2 0x1d845af80430b0e) (w 0x236c4668c590fb6 0x33c23f848910e6 0x49c50280b7008a 0x235401b8155024a))) (q (q (w 0x131447088990986 0x155c46a40c38182 0x3c62066c0c10986 0x30c3b0882f009a) (w 0x233406d80cd18b2 0x49c50280b711b6 0x235401b8155024a 0x131447088990986)) (q (w 0x1341c140c38182 0x5162288c0507a6 0x11041998a070fd9 0xf4c3ba8181016a) (w 0x2334000804d01da 0x213c05b812711b6 0x130417b87ee81db 0xf445ad839f11be)))) (q (q (q (w 0x51441780ed0706 0x49450280c3109e 0xdc0228155024e 0x11fc2448873119a) (w 0x238426188d51132 0x213a01bc0c1098a 0x30e01b80458a0a 0x2efc522829116e5)) (q (w 0x140c47140ed8dde 0x315c1e8838f01da 0x4cc0668b5f009a 0x1f6c3f5876100d2) (w 0x34406d8b75035e 0x236c46680c302f2 0x235444c8489093e 0x30426288e10986))) (q (q (w 0x4d2061c03707f2 0x236c4668c59095e 0xfe406084c311aa 0x23540bc8557006e) (w 0x33606180c10986 0x33409781051cf1 0x130c46a8179115a 0xdc02280c30182)) (q (w 0x401410c8cd8806f 0x237c48b844f1372 0x281c46c88db119a 0x30e0be8aa6808b) (w 0x213a066cc8115fd 0x5ec0bc88e30a12 0x130c46a88db0aae 0xdc12e85170182))))) (q (q (q (q (w 0x30637f8c78806f 0x3461a48db90e65 0x3522076c74517f1 0x12bc3f64145823a) (w 0xe4206839882ab 0xe143028ce08073 0x86607085ee82cb 0x1c4434981232015)) (q (w 0x171c48380d70e1e 0x278a12ec30d050e 0x8c4fe4291882e 0xbde56e829b81c2) (w 0x604134833d1679 0x105e55e81308707 0x234c21bc0dd10b1 0x37450d882e8967))) (q (q (w 0x13a62cd85fc89cb 0x14be527843118c1 0x17be247869d0559 0x17f6491802d1201) (w 0x74c5848255059d 0x56440e41d38dc2 0x19ae087889e859f 0x165a33fc4850df5)) (q (w 0xe4e36781b90726 0x6de36781b71b0d 0xfae32c83eb002d 0x3be07780f5059d) (w 0x163a37dc5610e25 0x330c46247759f4e 0x22dc0f388b48eef 0x23840f388d28fdf)))) (q (q (q (w 0x1b343ba481d91a2 0x24e44cf894a8eeb 0x1dd46a381dc90fb 0x22662eb85711f4e) (w 0x3ada44fc3851475 0x13dc1c5499788e6 0xba45ec49ad89d6 0x1a54385870f137b)) (q (w 0x35f452184a7047e 0xbc472e49e3821a 0x1e8c09587cf0676 0x22a41e28ebb0ab6) (w 0x147c5f08b6f047e 0xb7445a42f18e2e 0x2a9e0c88d248f9f 0x3f5a55dc0dd1b65))) (q (q (w 0x228630e8e631142 0x2b4e35987011e61 0x43c2e885cb1b89 0x1fcc67a89d095b7) (w 0x403402787088fe7 0x43457b89b7058a 0x179636d85e48e13 0x2b761608ebb0585)) (q (w 0x1d6c510847519b9 0x1a403687950f36 0x19f633e84909613 0xbb44dc852b132d) (w 0x113c295c31105d2 0x31c430685d303ce 0x4ac52c852a962b 0x18343878b1507a6)))))) (q (q (q (q (q (w 0x79c1ee8c710de2 0x3a2440380df0ba6 0x14ae4668a210f92 0x1bc5ee8cb904bd) (w 0x18e41e986730b52 0x236c29583e30886 0x1efc74489a10ba6 0x366a295c8cd1442)) (q (w 0x27aa403ca4507fa 0x2c964ce8b15848e 0x2cae27584f7119d 0x371259ec13f02dd) (w 0x43c7284b43821e 0x2cbe597866a821f 0x3d525aed0310cd5 0x1d1468e4b6b8d82))) (q (q (w 0x2dbe27c8f8696db 0x12c2429c74710a5 0x14e42f544b180ba 0x50e14e81428bd7) (w 0xbfa0c4c1891f09 0x121410842ff867a 0x29ae3618a6a8423 0x99a543c47f150d)) (q (w 0x174465a410f821e 0x15be36e856e84cf 0x186a5b9c54d1b49 0xec4639461b8be6) (w 0x188e36f862296ff 0x29a3fec5c90ff9 0x17cc4de40a78856 0x26f62fa8c288857)))) (q (q (q (w 0x3d0a5a8c66b16a1 0x1d344594b838d56 0x1d8e1c287629167 0xef25c7c0d31ee9) (w 0x170c3fb43bd8e46 0x1f0e5fa87c28e47 0x25da0ebcba103ad 0x340447a47f78b96)) (q (w 0x23f25cbc5f90bee 0x1a7a5cec99f1d4e 0x358c19981031f02 0x2e8e23886ef13ea) (w 0xdf40818e810531 0x79c2df89f31ac6 0x229c6b8839f039e 0xdcc6fd4bcf933e))) (q (q (w 0x1bbc5d181e10bee 0x11c425285251b0a 0x441bb8cf897ab 0x2e4e5c9801b002e) (w 0x2f663a186ff1905 0x2d2a5fac2dd1d21 0xb4c748434d869a 0xd3636e834c97f3)) (q (w 0x11745c985d116a5 0x19345ec8a5f08ae 0x8143a187150b7e 0x1abc165872c94bf) (w 0x1bfc29881f503b2 0xe6400580110066 0x6c4348845708ba 0x258413986211d02))))) (q (q (q (q (w 0x16fc1018a5f197e 0x14fc1a642cb8e86 0xb2c3a1871515b6 0x299a1a6c48903ce) (w 0x34343978f57049e 0x1c5456d864d044e 0x172c738424f8e86 0x2b6c4d2872e8d5f)) (q (w 0xb2c29f87430e2a 0x217a52fc1e70912 0x2b6c4d24b538b96 0x79c24482cb0e2a) (w 0x27f40748b529727 0x6940d98f6309de 0xd347b28961197e 0x93c52f86530d5e))) (q (q (w 0x79c29f84890596 0x19e40058c9a9817 0x3c242c883990066 0x2d2c35086ad1816) (w 0x1c5456d85bf1726 0x258465f834d0e86 0x1224165853f049e 0x19e652f865503ce)) (q (w 0x6cc7b180e913f9 0x10245a98593034a 0x3d9433c861f09fe 0x14fc1278cbf12c2) (w 0x16fc24482cb069a 0x174c4c6424f83ce 0x39d44d2872c869b 0x163c0d886a30cf3)))) (q (q (q (w 0x2b4c33c4a5f8b26 0x2b6c2a88a5f0c5a 0x16fc36c85710e2a 0x1b943bb8c071af6) (w 0x79c2e981e7049e 0x28dc683462d8812 0x1b943bb8ded1ede 0x18b233ccd7b180e)) (q (w 0x2b542da462d8a7e 0x129251bc6d90e5e 0x3db252fcd71073e 0x301c6bd8a5f1bfe) (w 0x93c37284710eee 0x13bc00b4a5f83ce 0x35c470089030866 0x1645054ad38ae2))) (q (q (w 0xc6a505ca4f002e 0x3dbc14280f50d9e 0x4f451182bf059e 0xed42da816b037e) (w 0x6c45058659086a 0x14cc19989a506ae 0xe7c6b18103030a 0x2b4c7b686d90ae2)) (q (w 0x11c41a6867916ee 0x35ec3168a5f0a2e 0x1c5456d8777180e 0x1b9424f899f0b7e) (w 0xb3a07ac1e7049e 0x50409e816b8022 0xc6e077831a876b 0xafc7b782850d9e))))))) (q (q (q (q (q (q (w 0xed40b683331446 0x16fc1a78f310362 0x1b943bb871515b6 0xd3e6bd8c070ae2) (w 0x3dbc36781b30635 0x1b943bb8285050e 0x40c1a7431b980e 0x196418d82c3030a)) (q (w 0x35940df81d10396 0x2b4c7b680f50b72 0x297c28b867916ee 0x15c436c834d0c5a) (w 0x93c3bb8c071af6 0x267c24f871515b6 0x79c2df84710dca 0x1fa409b84da81eb))) (q (q (w 0x1a7c19a81930f0a 0x2f8418d8b9f057e 0x19ac23881bf0396 0x2ddc377859b0aea) (w 0x127c4818f6d097e 0x15c42df86e50eee 0x267c1a68d7b180e 0x37ec34f413783ce)) (q (w 0x6cc205424f973e 0x3dbc10186cf1a0e 0x148c12782870636 0x12fc7b681371dfa) (w 0x19ac2df849f1206 0x301c2b885750eee 0x19e45bb8d7b0b36 0x261437781e10dca)))) (q (q (q (w 0x11c40f3899f069a 0x341c0d98edc826f 0x8b218dc5710d9e 0xa141438f6d0236) (w 0xc6c7b78cf1049e 0x2c0e88efd0a46 0x1bbc0f08985026e 0xd3452585750b36)) (q (w 0x12243bb8c071af6 0x16fc23886e5133e 0x18d45d1411b83ce 0x35c470086e1073e) (w 0x37bc6bc89f2826f 0x148c09b8b9707c6 0x11c477e81e1130a 0x1a6c34b81e70b7e))) (q (q (w 0x2f3a116ccf10516 0x8b447e834f97f2 0xc6c0e88043133e 0x12240f385bf0016) (w 0x18d45ea834e845b 0x35c470086e1073e 0xd3e2ba859b133e 0x379477e85230fd1)) (q (w 0x1bbc0f0869f0326 0xd3c25f88fd11ea 0x11c44cf8eab045a 0x166c08d81e70b7e) (w 0x83a116c1d10aea 0x166c07a822d01ca 0x37bc74489f2845b 0x64c09b88cb051e))))) (q (q (q (q (w 0x148c3f4824f07c6 0x1bbc0f08efd1bca 0x236c47288e3119a 0x12240e8831b045a) (w 0x79c2df8471133e 0x10c005859b01ea 0x22fc77041378aea 0x64c29185b68327)) (q (w 0x261437781e10086 0x267c4638ceb08e2 0x64e238848d026e 0x148c1528bad07c5) (w 0x20840cb850b0d3e 0x2c8c4e28cf11af2 0x1bbc0f089850326 0x3d408d866908e2))) (q (q (w 0x231c2ba80430b36 0x4dc464899f026e 0xb5c7ab413781ea 0x1d8407189f28327) (w 0x64c48e828f1bde 0x258c48687ed049e 0x784021859b0ba2 0x3bf429189850dde)) (q (w 0x267c59f85bf08e2 0x3d448c8f5703a2 0x142a09bc13703ce 0x64e41083e30a46) (w 0x24340c98e891389 0x11c44c285d112c6 0x267c59f86ef03c2 0x19a42cd81e71232)))) (q (q (q (w 0x358a116c0f50236 0x8b4127c3a70216 0x22fc48188f4845b 0x12fc74481928637) (w 0x27140728b231206 0x166c2df849f0636 0x11c44c281e70ae2 0x122a18dc6ef03c2)) (q (w 0xc6c1a7cac30782 0x46c33481e708e2 0x93c116813701ea 0x240c1a788fe849f) (w 0x11c424f824f1192 0x4dc07a81e70b7e 0x64a127c22d0ae2 0x2fd45ce41939812))) (q (q (w 0x15c424f88c71206 0x4dc0f385bf045a 0x64a09bc99f049e 0x1bbc0f089111d8a) (w 0x1fdc238898512de 0x172c09b8e59133e 0x3d408d866903ce 0xb4c5638f6281eb)) (q (w 0x4dc65f80f51eca 0x88451740f583ce 0x291209bc30b1c5a 0x9f47ab41e19c26) (w 0x46456f422d980e 0xad2127c6e30026 0xb02018c0ef0062 0x2c72169c2eb05d2)))))) (q (q (q (q (q (w 0x1b1c3a6861d169e 0xd3e3a78e0e8637 0xed636d85371a6d 0x2c3a205c5e11a81) (w 0xb449845b78806 0x1b8c479462d933e 0x1e1667385ae8cf3 0x5c421e82550cc1)) (q (w 0x2602330c11d0766 0x10644f5441d883a 0x13c4357490d8836 0x1d34344842d0a06) (w 0x25842df861d1982 0x1abe6bd8cbf04fa 0xb4c111860b1765 0x231a4c0c70f0e16))) (q (q (w 0x91c2d449859e3e 0x6f41e849c5847e 0x17ac47e41bd87a6 0x297e16f8a7a9417) (w 0x27ba569c17d1089 0x3d44c849ef8b42 0x3b044ae4ad5956a 0xf2c0f34adb95aa)) (q (w 0x155c4ae43cb9322 0xf1c6b14adf95aa 0x2f440f381070266 0x38c56f851d0a32) (w 0x11c449189830796 0x41e4c88ad512ba 0x375c56b85451cdd 0xa045b68aff0caa)))) (q (q (q (w 0xd341a488a71882 0x21a40be88450b7e 0x2b544ae810702f2 0xd32083c99103ce) (w 0x26440f381070e8a 0x27cc1e08a34820f 0x2b544ae899103ce 0x41e083899515b6)) (q (w 0x14421e0c2d7118d 0x92a1e3c6ff0282 0x1cb2125c73d0c9a 0x41a1e5c6ff0a8a) (w 0x962083c8c705c6 0x17540ea810100b2 0x11c63a28bee83ab 0x1a3434785890c65))) (q (q (w 0x227c78e855a8a23 0x11cc23a8dee8b13 0x2fc24f9c491091a 0x322c7704a358b86) (w 0x321256ac56d0752 0x37c8094adb9d12 0x104c3194adf82f2 0x52c2b244138466)) (q (w 0x147c26d8557142e 0x18ce28f8b2489b7 0xacc59e82691951 0xd2474580b50126) (w 0x1414279882f0a96 0x21cc0ba817d00a2 0x5e4427803711ca 0x272415c8988816b))))) (q (q (q (q (w 0x111c22888df105e 0x127c46688db14b2 0x155c20c803711ca 0x309215cc0b50ab6) (w 0x2c3e3f4881f0fe6 0x113c46f854b00ad 0xdc47288730ab6 0x238c2448769016a)) (q (w 0x3eec1e940578572 0x206440d87b1095e 0x383454b40b58c92 0x1c4434986f10c16) (w 0x31c46e442b98e1e 0xe861d08bfe8ed3 0x1cca205c6c30815 0x31c2331c66314ce))) (q (q (w 0x205c1f18b4b8c2e 0x2914215870e96a7 0x1b34662442b8dde 0x285c64889bc9727) (w 0xe411a4b978abe 0x2e763108e810362 0x20fa546c6211519 0x275c4694b9f9612)) (q (w 0x16a2485c39f1216 0x1c2a11cc239047a 0x234211ec55507fa 0x11cc07f4ba38712) (w 0x12345c580a1177e 0x2684466884f14ee 0x53e0a7849081ff 0x23343f68b5f0519)))) (q (q (q (w 0x5ec28d8ea11196 0x2334612838d11b6 0x236c0bd85210a36 0x23a45b4417b91a2) (w 0xffc0bc869d0922 0x232c46d826117ce 0xa3611186ef1d42 0x2ece7508f731195)) (q (w 0x10ac4ff814b132d 0x26742aa841b066e 0x155c11e832d13d6 0x291411188cd11b6) (w 0x3a8446586ef0e1e 0x9841ff814e8297 0x236c19b842b1ad6 0x1c3c5228223119a))) (q (q (w 0x146c75088cb0dde 0x5ea0a5c14b0a42 0x1c3c01b8a450446 0x2344334828d0dde) (w 0xdc377870f148a 0x37f4530414f91aa 0x384c36f85710bb2 0x237c48b8af90c7e)) (q (w 0x29144fa8635029e 0x22b446686ef0e1e 0x232c46a8a070abe 0x32942c7414f9d42) (w 0x245c36f85710b66 0x1a5426f417b8c6a 0x5ec66c828d8e3a 0x234446685750d8e)))))))) (q (q (q (q (q (q (q (w 0x113c4718a07006e 0x4ac5ad417b91be 0x234446b82c914e6 0x237c227855b1ede) (w 0x106e53d88e1006e 0x176448b828d0089 0x232c7b7841b02f6 0x157c46888ad1d42)) (q (w 0x235453d88e1006e 0x1622022c603029e 0x28cc110869d16d2 0x235c5148a730ec6) (w 0x238475088cb119a 0x932146c66914f6 0x1c7431a874d04fa 0x19a447188ad0d2a))) (q (q (w 0x53c022828d0aea 0xdc468855f140e 0x204430a424d91aa 0x15d412684df0f5a) (w 0x236c0228669051a 0x281c2af88d1119a 0x1160a788d5006e 0x2de05b8be51bdd)) (q (w 0xb040e2828f1bdd 0x172c2b580b7058a 0x178c3638e670b1e 0x122c46b89cb06fa) (w 0x232c46d8a33091a 0x238446888ad1d42 0x2de33488e314f6 0xf442238021144d)))) (q (q (q (w 0x2cc446c4021879a 0x9360df839f0b42 0x76c2e583f91439 0x29ec47088cd11b6) (w 0x93446b41db8cd2 0x27cc0ed889f0042 0x1c74121804b1bde 0x1a5423a82bf0582)) (q (w 0x234446d80b70d3a 0x235401b8a070abe 0x53c4718ea11196 0xa1433f4021808a) (w 0xec40df8e8b057e 0x5ec2d985b50c52 0x1b7c2b885d90d8e 0x227c31a891711ae))) (q (q (w 0x237c7b7844f1f4a 0x53c47180450042 0x23444568ea11196 0x29ec47080370abe) (w 0x413c5ad402191aa 0x186c3d5837f0f72 0x36fc7d2821d1c7e 0x156c2aa851b0e32)) (q (w 0x14b2022c55f089e 0x10fc2ad85550a2e 0x235c4e585e31982 0x238c46f874d11aa) (w 0x8846fb40b7915a 0x2dc44f8763071a 0x238446688db008a 0xcdc19a833314f6))))) (q (q (q (q (w 0x23540a58ea11196 0x174c2e880b6808b 0x84199814b008a 0x238401b88d111aa) (w 0x146c709402194f6 0x35ac54a8e2c808b 0xcdc213823d1c26 0x113c4ce84db066a)) (q (w 0x233446d88df1ede 0x3a8446586ef0a3e 0x2c1a05bca7b11c2 0x17745d9414ba05a) (w 0x2dc0a588ad11b2 0x238c75088cb133a 0x84469851f1dca 0x2de53d88e111aa))) (q (q (w 0x2dc2df8bb31ec5 0x238446a802111a6 0x434820402194f6 0x235475088cb0a3a) (w 0x52e0bc89e2816f 0x8f41f1876b201a 0x129c027869508ee 0x236c6ae87170956)) (q (w 0x235408680b7119a 0x3b944718ea11196 0x53e53d88e1093e 0x75c3d285c715b9) (w 0x407c19d87110fa2 0x26fc6c782c3047e 0x260434b86950de6 0x233446d855b02f2)))) (q (q (q (w 0x232c08680b70042 0x127c77288e31d42 0x53c28c8a7b11c2 0x53e46a844f11aa) (w 0x40343b582f11149 0x5ee08681331136 0x2e620ebce87109d 0x2dc46688db02f6)) (q (w 0x3a8446588d519ca 0x2dc2a9814a816f 0x3a8446588d511b6 0x238424f8ee511c6) (w 0x5e40eb40b794f6 0x2dc2aa855b0a2e 0x8447288ad10e6 0x2de0a788df11aa))) (q (q (w 0x10420a5c75d10f5 0x53e05b88d30042 0x159c0a5c2b30295 0x20bc427834904f6) (w 0x5f40bc863b087e 0x155c2a5855502ea 0x8447288ad11aa 0x23520bdc0b711a6)) (q (w 0x52c46941db94b2 0x52e0bd8517016e 0xd240a580510acd 0x5d40bc863b109e) (w 0x2a94417827b03b6 0x234c01088e5115a 0x213a0a5c8d5016e 0x2354439817908d2)))))) (q (q (q (q (q (w 0x239405b88d30db6 0x237c0bd85170042 0x2b7c0eb41db8296 0x76c130855b0832) (w 0x2344471814b11be 0x236c4398057029e 0x8447288ad11aa 0x5ec28b80b711a6)) (q (w 0x33741cf8b028043 0x8cc5964057947a 0x9f42ee8470816f 0x118c77a83d48297) (w 0x3eac301868d087e 0x53e01088d70592 0x29ec4708f6313f1 0x5ee46c8ea11196))) (q (q (w 0x29ca0ebc06d07a9 0x2a2464a8b0f15aa 0x233446d82c91f56 0x235c2b68c8b0cd2) (w 0x29ec4708f6311b2 0x1b4410b88851746 0x84472853710e6 0x9dc3ab83510e0e)) (q (w 0x239429b88730da2 0xb2433e41db8042 0x274448583a311a2 0x236c46b856d1916) (w 0x3a8446590350042 0x236453d88e11ec6 0x4bc272884e8467 0x9360ba818f0322)))) (q (q (q (w 0x127c26186770cae 0xa3624488e50042 0x2f64322814b05c9 0x29ec010875702f6) (w 0x2394750828d11a6 0x76c2f182328297 0x18d43298ef711c6 0x21cc11380510db6)) (q (w 0x238407a88d30a6e 0x234445688e514f6 0x53a0edc14b0042 0x9f436881db151a) (w 0x234c29b822711b2 0x21cc53d88e101ea 0x52c46888ad11ca 0x53e02880210eae))) (q (q (w 0x234c29b82cb0da1 0x29ec47088d101ea 0x52c0a7802110e6 0x42477c414b91ca) (w 0x29dc0edc9f3029f 0x236c77b8501082a 0x234475088cb0042 0x1a3467783688467)) (q (w 0x2914172860304fa 0x238c377870f0602 0x843ab818b0466 0x29ec028814b1d42) (w 0x24c77486908467 0x20bc30182e504fe 0x4340c58a1b148a 0x13ec46988e3109e))))) (q (q (q (q (w 0x8cc01b84f90712 0x3a84465814b00a2 0x52e010875714f6 0x8ce53d88e11ede) (w 0xe2429d818b0ad1 0x3d446880510e8e 0x29ec470802111a6 0x22b42ec8a36851f)) (q (w 0x1ca454986b311ae 0x5ec36c8659169a 0x4342b083890aba 0x234c01080f511a2) (w 0x238c0a588df051e 0x232c53d88e11dca 0x934010417b9d42 0x5ee0bd88e4849b))) (q (q (w 0xda438089fb05c9 0xc04147c34919a6 0x3061f780c08567 0x3fc09883c30921) (w 0x3fe0a588df14ee 0x27cc33e83c30a55 0x52c46f88db00d2 0xc42164ca7b11c2)) (q (w 0x23341d48a210f92 0x26bc0e2852a8597 0x52c46f8ea11196 0x4c41658a7b11c2) (w 0x13fc74584150592 0xb4c30680ff0292 0x23444d0870f0e16 0x3dac5a688d90986)))) (q (q (q (w 0x232c53d88e111be 0x14dc36d80c11d42 0x52c472802102f6 0x844728cf70183) (w 0x33dc01040ff80a2 0xcaa028c8e500a2 0x3a844398a770566 0x29ec0bd86db0042)) (q (w 0x176416642b391ca 0x28dc2de872f1376 0x15c436d86590762 0xb2473482b28593) (w 0x130c468824d15f2 0x3a844658b4d00a2 0x5ec36d80210a6e 0x3fc0a588df11ca))) (q (q (w 0x14601088e50e8e 0x3a2c33b82c90181 0x235c27f84ef031e 0x1b6c29b8b4d1526) (w 0x2394010817b0e8e 0x52c46f8ea11196 0x213c53b8aaa8183 0x20bc14688d10182)) (q (w 0x5ea028c17b00a2 0x14447188e5170a 0x3061a488e480a3 0x130421984ff1d15) (w 0x1cb439786b50dfe 0x1b6c01085370182 0x14408188e502f6 0x30601088e50e8e))))))) (q (q (q (q (q (q (w 0xcac1808747051d 0x29dc36d8a7b10e6 0x239408185e511a2 0x1440bd80210182) (w 0x2e1447140519d42 0x146472817b00a2 0x146028818b0041 0x245c38e82bd0b49)) (q (w 0x1a6426086df11b2 0x14e4246869508de 0xdc468802114ee 0x3a8446580511dca) (w 0x29ec47088e31ede 0x30608181490296 0x413207fc63d13e5 0x5ee3378673043a))) (q (q (w 0xda45a38dc7087e 0x36447a58333066e 0x1d3c456827b01fe 0x20bc031806902ea) (w 0x29dc50d8131025e 0x236c43981490182 0xdc46888df0042 0x3a8446580511dca)) (q (w 0x29ec47088e31ede 0x140401040c18296 0x304280884e81ff 0x235a060c02111c6) (w 0x52c46f85d91596 0x2d2446b424d80a2 0x237c4568acb049a 0x1b7c31a80c10296)))) (q (q (q (w 0x21c4080424d80a2 0x387c521428d8c6a 0x43414681bf0567 0x3a84465824d11a6) (w 0x434159424d80a2 0x237c5658050851b 0x93446b82b38296 0x37c215424d8182)) (q (w 0x10542d782c999ce 0x15c445685d904a6 0x207436f82b311ae 0x233446d848901ea) (w 0x1bbc6b987150aa2 0x27ac01089f5066e 0x1440a588df0466 0x3a84465824d0182))) (q (q (w 0x2912129ca7b11c2 0xdc4698d970c1a 0x27ac12982b391a2 0x27d46b98335066e) (w 0x232c46688db049a 0x1bbc0a588df1d42 0xaca126c0510182 0x35cc129c8cd11b6)) (q (w 0x27d419b83350dde 0x52c48b88df13d6 0xace75088cb00a2 0x3a8446583370591) (w 0x27409742c980a2 0x1ee4510825f0262 0xaf40e287ab0f66 0x378c4a385a90c1a))))) (q (q (q (q (w 0x3d416485af083a 0xcd419b89eb0566 0x245c7b589f51ae6 0x233446d824d11b2) (w 0x842a88ea11196 0x29ec470814b11be 0x30602880c10dde 0x3041cf8af711a5)) (q (w 0x1eba126cea11196 0x2dc4257812705a6 0x2624306866d07a6 0x236c2d78c7119ce) (w 0x18fc0108551119a 0x237c75088cb0c7a 0x201c24f899d0296 0xe7c028803711a2))) (q (q (w 0x1232126c24d0182 0x265c50b8565029a 0x233446d8e1308e6 0x237c028863d0c7e) (w 0x5360288a450296 0x78401b8b7d11a5 0xe7c466814d11a2 0x14431e863f0182)) (q (w 0x1c6419a814b11be 0x14475088cb049a 0x52c53d88e11ede 0x237c12989ea829b) (w 0x27aa126c0510296 0xcd419b824d0592 0x232c3778d7313ea 0x52c46f80511d42)))) (q (q (q (w 0x1ee44484253829a 0x251c1e9860d0f56 0x94c2d7890d1bc6 0xcdc4f5824d01ea) (w 0x5344fa8d73066a 0x232c46688db0dde 0x14401085511d42 0x52c46f8a7b11c2)) (q (w 0x53611980c1073e 0x3b9406083b11ded 0x238c0108a7b11c2 0x289c2474021829a) (w 0x3fc53b848c8467 0xdc468814d11c6 0x1a6438e8c3f11a6 0x245c7b585a30d26))) (q (q (w 0x3041cf802111b2 0x3a84465814b00a2 0x390a010ca7b11c2 0x22cc3894037886a) (w 0xca421b890680a3 0x3067bf88ed0602 0x6a44e1810917d1 0x105407289451516)) (q (w 0x25040878b1c81ff 0x13b427e900101fe 0xccc7bf88ed1256 0x22dc060827d06d2) (w 0xb7401040c189f2 0x13b427e8c2e81ff 0x53619180208297 0x2bfc01084b3120d)))))) (q (q (q (q (q (w 0x9361808887062a 0x6ba129c4351e41 0x194458b42b3940a 0x1b6437f872c8593) (w 0xb3650a89fe8597 0x108c4ff8eb31849 0x2bfa178c99d0e3a 0x332c6b54323868a)) (q (w 0x273c59e4351934e 0x271a13ac26904ea 0xe2629f816d0ac6 0x24ea1e1cb0b15e5) (w 0x373a208c94d020e 0xd6c4e783450c42 0x106e1b08a8e8833 0x12ce45a8a63116d))) (q (q (w 0x136e45b8ac71169 0x35aa272c18310b1 0x1bbc09b899d047a 0x70c51c82488a57) (w 0x14b619b82410c86 0x9222aec2f716bd 0x267c49b42499722 0x389c19d4561805a)) (q (w 0x1fa478987d301c2 0x1a5423b83ab047a 0x37cc25384790956 0xa1c08682c30386) (w 0x11e61828bbc8677 0xd2a2b1c46f0919 0xb0c16082d3047e 0x159e32f87328acb)))) (q (q (q (w 0x270c161823f1e29 0x4245644589850e 0x11d4239802507f6 0x155c097855b026a) (w 0x5e406f848d16b2 0x5b421c816887f7 0x48408c82ce8873 0x4861868e2c8233)) (q (w 0x24f22e3c0e51515 0x20ca30ac94f01ea 0x215a31dc60306fa 0x24c2322c85901ea) (w 0x27fa32bc94301ea 0xc74010465f9c12 0x19b61948c40863b 0x175430e826b0d21))) (q (q (w 0x88415746778e9a 0x1e961858e2d0e2f 0x24fa316c62d1285 0x1d0433247d1a042) (w 0xe4431847d38ea6 0x1b0c0ee8591103b 0x6ee0dd85d70ae2 0x8ac2c882311e89)) (q (w 0x8c614f867e8457 0x243a417c05d02e1 0x1a44332483381c2 0xe641f284010fa6) (w 0x3cd41b3803f0406 0x2282427c6c31502 0x103c66348718d86 0x175c2b88a2d072a))))) (q (q (q (q (w 0xaac0698dde90e7 0x2216216846490f7 0x380a448c2d914a5 0x14c4165489b8a8a) (w 0x173c07084548a63 0x39f42a7848e88ab 0x1db6478854f0eda 0x2162203c4071109)) (q (w 0x2f7a456c857133e 0x1acc6f843a18742 0x402459cc670c9a 0x2b12465c64f0762) (w 0x40c56e48cd81ca 0x14a6294815e91a3 0x3d22118c00d0461 0xbec3328c7507ca))) (q (q (w 0x14647e842fb8ae2 0x23563a98d3291a7 0x235e1d885490149 0x8246cc6051db5) (w 0x12bc1d048db9fb6 0xf8c3c3813b017e 0x15540bc851d1bd6 0x1c4415383810d2a)) (q (w 0x23647048c711526 0x18142e7845516ae 0x43415b84bf089e 0x2e6a09dc891050e) (w 0xe9c25543a18126 0x152c31141118222 0x197e1dc865e88ab 0x150433f82f519ad)))) (q (q (q (w 0x196468842f58d82 0xfac1f488988cff 0x3d4c32e82fa87d3 0x175c44882b70daa) (w 0xfae10181ba85f7 0x2762114c2291e69 0x224415b86d51b6a 0x22661c288b48f0f)) (q (w 0x5aa46cc0111fdd 0x386c277816b802e 0x6c0b548df89fe 0x238637a85ae82d7) (w 0x8be1d8822f1ac1 0x238e32c85471449 0x3992472c01711b1 0x3c6c52a42318462))) (q (q (w 0x21c2485ca5f0542 0x5aa438c90b098a 0x102466342318462 0x1b5417182310c52) (w 0x297c1508891056e 0x15c448584c50d82 0x5aa118c8710bae 0x3424314866505ea)) (q (w 0x224415b86d506ce 0x15c43608a5f0542 0xb8c10682070bae 0x83648588710462) (w 0x132c2d982e305f5 0x175c2b886d5098e 0x297c15084c510e2 0x29ba106c90b041a))))))))) (q (q (q (q (q (q (q (q (w 0x22ea118c90b098a 0x5f409a42f594fe 0xbd217dcabd105a 0xb8c52f8231041a) (w 0x8c617182f4841b 0xd9e278850302d5 0x22dc1068b6b11ae 0x297c1508f1b05c6)) (q (w 0x2a9c5b744cb94de 0x8343a58d2c90e3 0x242e62c832c841b 0x834265823114bd) (w 0x12e40818416841b 0x8c61d88535154e 0x370a265c18b0b6d 0x2ba4448490f8a86))) (q (q (w 0x3e9c628491794be 0xb8465984eb09ee 0x409c33586d513ae 0x14e423f82f90d8a) (w 0x83448b8ab485c3 0x235e46b826c922f 0xda24cbc20d1569 0x2d7c4e142298452)) (q (w 0xb3c078884c934f 0x13143628c470fb2 0x235c42640f188fe 0x131417188d501e2) (w 0xfac3e940f18d8a 0x33446968873045e 0xadc36a85710bae 0x83452f82a11122)))) (q (q (q (w 0x1b1426282e311aa 0x226455040f181e2 0x3c452f88bb116a 0x1bc739422f85c6) (w 0x299a1f5c175026a 0xb1c1a48aff0452 0x297c15087410cb6 0x60c2eb85710d86)) (q (w 0xa8442785908453 0x175c2b886c314be 0x1f4e6688a85147e 0x334417182291099) (w 0x1f4a114c66b045e 0x265c11487d385c6 0x1f4a114c22f01e2 0x3c44cb822918ce))) (q (q (w 0x3c648b822f0ae2 0xe2a114caa7082d 0x63c27785b70462 0x1d542638a5f01ca) (w 0x8be17188b9109a 0x215a118c4fb14dd 0x3ef4263823105c2 0x6fc6b4422f845e)) (q (w 0x245c078822e8463 0x86409640f194aa 0x4cc0978069025b 0x43414382b7097e) (w 0x297c44880f10b36 0xb863aa89da845f 0xfa23e9c5d70daa 0x1b0c57a8f370866))))) (q (q (q (q (w 0x6ec103829f0406 0x297c150820d0016 0x127c2eb8db50026 0xadc36a857101e2) (w 0x1eb47db400b9122 0x16c1c180b08377 0x2c029808f1336 0x3d4c42688b5105a)) (q (w 0x3dcc54282e30f0e 0x1b0c2b885d719a2 0x5d4335849f0daa 0x2b1c0bc85510cd2) (w 0x5f4078889114be 0x22e2005caa3045e 0x3cf417188b50fa6 0x2a8c078889114be))) (q (q (w 0xb8445a400b8016 0x3c452f86d51c62 0x22e2029c2e30016 0xb8c45f80530276) (w 0x2c11780f114be 0x16e186870c80a7 0x1d541a4867f11bd 0x1bb4669413b8cd2)) (q (w 0x4ec426830d0e1a 0x2c3028a5f0daa 0x22d209dc0530bbe 0x22d2170c0e509f6) (w 0x213417084fb1c5e 0x4ec54286ef00b6 0x2c30280f114be 0xda202dc0530bbe)))) (q (q (q (w 0x5d438683011e02 0x4ee302844f0b9e 0x1bb434a8d951091 0x4ec44880f1021a) (w 0x38f454287410692 0x2c02d88b9045e 0x2ad402985df01e2 0x177c461400b841a)) (q (w 0x230a029c00b0bb6 0x36bc386405b85c6 0x14c7b9413b8616 0x772117c0f11122) (w 0x104c0478a4f1fe6 0x2cc058864f0072 0x9fc231868f0d22 0x127c10688b51ef2))) (q (q (w 0x1b543a889db01e2 0x4bc0ba8ac500c6 0x3c4448810d0262 0x23c0728a6e811f) (w 0x1b543a889db14be 0x16c542822f1f7a 0x16a047c0530016 0xd24125405b8016)) (q (w 0x16e029808f00b6 0x297c39e8e491165 0x776078808f1122 0x1cfc4ed88cd126d) (w 0x14c02d81dd12b2 0x2244078810d0daa 0x2e0478a5f0016 0x1b4c39683f70e5d)))))) (q (q (q (q (q (w 0x14e29b84c70e7e 0x3c6202dc6d715f5 0x38ca047c82d157a 0x22f44618ff10c6e) (w 0x213467e88b881e3 0x34ec2348053116a 0x21bc2a58b6d0692 0x82029c6d70016)) (q (w 0x100434841dd8642 0xe2c632862114d6 0xf2c35987011876 0xb1c2a58b6d0692) (w 0x22ec369875310de 0x12cc16f802114fe 0x22d2106c49f0ea6 0x22dc1d2810d1ac6))) (q (q (w 0x12ac28b8468845f 0x22f41d286d310de 0x92e45b810d0016 0x21340bc82df11b5) (w 0x92e45b88b90496 0x13e4170cae7118d 0x2c45e8287045e 0x8ba1c1ca5f0496)) (q (w 0x92c1c1884d09f6 0x92e793800b117a 0xb1c35a86e90975 0x152c10680530206) (w 0x22d2029c6d30496 0x111c513420d9c8a 0x4241e883d50746 0x6a445f8131041a)))) (q (q (q (w 0x39444c8287055a 0x1d82106c5c5116a 0x2132125c69f08f6 0xa0418b882d17f6) (w 0x8218bc86f18ca 0x1bbc1c1c2df1422 0xfa642680531192 0x349a1fbc0f91169)) (q (w 0x5e406e8f77096a 0x11fc262884d14be 0xb5445b86d70a0e 0x273a200c8c71172) (w 0x6941408c411856 0x83407282ad157a 0xb7c5298021050e 0x2c45e886f05b2))) (q (q (w 0xfdc4268329116a 0x231c45c84010ea6 0x95c1b1816e841b 0x13742718f2b04aa) (w 0x10b41c58f770cce 0x9ac34886890806 0x83445d85e10c3a 0x1d4c005886f118e)) (q (w 0x11ac17d420d80a6 0x39457083010832 0x2c43782df0042 0xfa445c80530ea6) (w 0x12ca12ac5e1041a 0xb64457825507e2 0x2c45e88bb0bc2 0x22e402988c90ea6))))) (q (q (q (q (w 0x12cc31a8da884ab 0x20b212bc7071522 0x9b4402426b8186 0x152408e811704db) (w 0x9ac048816f02d2 0xfc445b847f1b12 0xc9457f82570dce 0x1d4c437831706b2)) (q (w 0x15d42b988bd0e0e 0x1b14244800b04aa 0xb6445782df0306 0xfa402988c91172) (w 0xa7c46e4257841a 0x22dc36b847f022e 0x1c1c199833d15ca 0x20b2135c8c90d8a))) (q (q (w 0x40c135846b0156 0x9542ba85730ea6 0x22e416c82df0016 0x95c10683e900a6) (w 0x5f404580a284d7 0x20b455e816908a2 0x3194140835b027e 0x22e0c1886f04b6)) (q (w 0x150c44087051c31 0x1b5c23f84c50336 0xccc19e8ae5116e 0x95c135808b06d2) (w 0x1d4c16c82df0306 0x22e402988c90e0e 0x15d42b9820d07d2 0x14e362800b04aa)))) (q (q (q (w 0x22d416f8a7f0041 0xbd2029c25500a6 0x22f4244822f0816 0xb6445780530016) (w 0xe2a045c2df0042 0x62c27584f70a7a 0x1d4c04588b50992 0xb84426405380a6)) (q (w 0x8bc14384fb09f2 0xb6416f88af0042 0x22e00588bd093e 0x131c0058ba50149) (w 0xe2c08182288147 0x131c072805b0972 0x16e16f80210eaa 0x16c80182112075))) (q (q (w 0x14e426580a3116a 0x22dc36b84c70c1e 0x62c3aa800b0116 0x26e46b58f2680b7) (w 0x182c69885210a36 0x17242278ba70c1a 0x2c45e88bf1162 0x14c461805b1172)) (q (w 0x28e5e286728117 0x60c1b4825b1b7d 0x1d2c02d88b90652 0x22f402988c30b92) (w 0x11b442640a58016 0xccc46380a5027f 0x18dc02d88b90e3a 0x14c461800b117a))))))) (q (q (q (q (q (q (w 0x82045c08b014b 0x22c34a82df0f8e 0x2d8445b84c5116a 0x2c45e805b1172) (w 0x22da045c0531186 0x333a0cdc4c505aa 0x30f2106c6050c16 0x18d42aa82118a2e)) (q (w 0x22c46487410cde 0x16c45c8ff1089e 0x8a600580531186 0x1ba42a686b30ee9) (w 0xd241e5872f1c3a 0x22c46486d30e82 0x8a430288bb0c06 0x230c45a819b118e))) (q (q (w 0xb64534422f80a6 0x22f426288b7074a 0x3d1a12ac00b116a 0x212416f86e9064a) (w 0x96c12a85171796 0x22ec11786351b7e 0x213411486030c0a 0x3fc40cd88c708da)) (q (w 0x230c00588b50d8a 0x1d0402d88b900a6 0x820cdc08b1192 0x127c24482df09b6) (w 0x2e1446342298336 0x22c5c288c8845f 0x3cea12ac229116e 0x9a212bc7670f36)))) (q (q (q (w 0x20b4134c2c70e02 0x29640ba817d06d2 0x231c72083490602 0x22dc16f802104aa) (w 0x23243a0819b0452 0x14c461886f0116 0x2f2a045c05b1172 0x34c20cdc74104d2)) (q (w 0x1ecc385860b18ae 0x66c46486ef1ba6 0x21bc45f88b109b6 0x20b4244800b117a) (w 0x3904182830b0602 0x16c45c80531186 0x5f44268a5f1e4e 0x296402d88b902f2))) (q (q (w 0x14c461805b1172 0x16c54e88b88337 0x9d460d422980a6 0x24c6ab825582de) (w 0x13cc282838b0a9a 0x5f4426882d0692 0x1d04114817502f2 0x22d402d88b910de)) (q (w 0x5741b442298336 0x57433d827482bb 0x22f4437882d0126 0x232402988c30016) (w 0x13cc282838b0452 0x22e20aec19b116a 0x22da134c05b02fa 0xe0c426426b96c2))))) (q (q (q (q (w 0x8a446486ef02ba 0x2b8a0aec26902ea 0x22f46988517018e 0x1c1c45c88c30016) (w 0xccc4dc40c79192 0x2c45e80c702ba 0x232402988c300b6 0x22f2063c35d0452)) (q (w 0x2324461800b04d6 0x29c2a4825482bb 0xe2c416809302ba 0x21bc28284f304d2) (w 0x1c1c02d88b900a6 0x5d4114819b116a 0x5e442640a7818e 0x29e02d88b9014e))) (q (q (w 0x16c0538a591171 0x8bc053c0531186 0x14c00585e8818f 0x1b0404586d70dd6) (w 0x57605388c70e96 0x113c2838cff1099 0x1bb4052419b9186 0x3c419486030e26)) (q (w 0x2c0cd86c10a1a 0x16c45c80c71192 0x29c463874b00a6 0x155428d8cd8814b) (w 0xfe4078c44f0abe 0x1b0437585bf1162 0x22f431b86d70aea 0x230c06388c90016)))) (q (q (q (w 0x14c02d88b902ba 0x29c463808b0e96 0x150c6b64053814a 0x1b5c02983ef090a) (w 0x22e2029c08b0016 0xb64457805b1fc2 0x3f7c45b82df0042 0x14e05388c700a6)) (q (w 0x1fb202dc46d1185 0x363c3b08ddf0c22 0x1a5437880d701ce 0x362c38789070e22) (w 0x2662045c287061a 0xc34045870f0d2a 0x22fc45883fa8117 0x31045fd882c814b))) (q (q (w 0x21bc28b8d05062a 0x22c01087450692 0x14c46280a5130a 0x22e39288b1117e) (w 0x22f432682110e49 0x16c45b87450116 0x20b418f87fa80b7 0x145c46184510da2)) (q (w 0x1c9452c855b0042 0x8bc0bc886f0b9a 0x3f7a02dc8c900b6 0x11a2045c507170a) (w 0x230c36d884d10de 0x6341408d54814b 0x2962a580a4814f 0xd242a581170eb9)))))) (q (q (q (q (q (w 0x8206bc183018f 0x39e18083211356 0x339c0598e7b1391 0xe4a0aec0cf005e) (w 0x6e415a840f0d76 0x100c0ae82e50d9e 0x22d425088bb01ce 0xadc45f88b10a0a)) (q (w 0x15540c18085093e 0x330c1fc80d7100a 0x213404588c70cd2 0x232402d80a5089e) (w 0x20b2042c053118a 0x16c0528085154a 0x16462440859192 0x152c0c1811d02e2))) (q (q (w 0x154402980850692 0x232402d86db109a 0x55c01882e4810b 0x10b439986a30d6e) (w 0x5bc13a8a0f015e 0x2ac416809300fa 0x151c36d805310de 0x47406388050206)) (q (w 0xadc1a4818316e6 0x2134052838b0cd2 0x183455889aa8063 0x123455680210d3a) (w 0x1f40af80cf01de 0x5bc07388051366 0x22d40638103023a 0x60c44d81410e66)))) (q (q (q (w 0x1bfc2a0834909e6 0x231c45f80850062 0x19a436d884d0116 0xc6464805b014a) (w 0x230a042c13d0871 0x5f441689810ff6 0x147445f88b10e12 0x8419089bf0a32)) (q (w 0x213404588c71386 0x260407688c2814b 0xb0c6e88287117a 0x88c5da823f048e) (w 0x22fc458870f0e16 0x17ea063c8c90692 0x2f745da40ef97b6 0x31c80f87110cea))) (q (q (w 0x79c08680a501de 0x22c44618cc3089e 0x231404588c7117e 0x16c42688c900a6) (w 0x22dc28c851d0a2e 0x31945e940318062 0x1aac3588aff1572 0xc43a284691bae)) (q (w 0x60c1a4886f0a2e 0xc602d884d1192 0x2bfc38886551669 0x1d143fd82810602) (w 0x113c22888c3105a 0x21bc0188555087e 0x16c426808b118e 0x15bc65f40319192))))) (q (q (q (q (w 0x3dc202dc5bf0eee 0x22e02988c5170a 0x13440728563138d 0x841c58505116a) (w 0x47c1688b731136 0x154402981830a96 0x3ffa052c8af0686 0x22e04588c70b9a)) (q (w 0x29645780a5109a 0x79a045c08b115d 0x22dc457886f00b6 0x16e0528053118a) (w 0x332063c54d1f05 0x10fc416846b0106 0xe2c2ab855502fa 0x1d142348b6d0a2e))) (q (q (w 0x1272066c18310de 0xcc39986a30d6a 0x32a405484cf110a 0x9d466480f700fa) (w 0xe2c2a68093018e 0x230c552882d0a0a 0x22d40c184f3019a 0x294045884d00b6)) (q (w 0xc445786dd0686 0x2324029886f0aa2 0x10cc15888b68063 0x13ec45a88df01ea) (w 0x2c0429f86b50e5e 0x232436e83430e8e 0x231401888b90cd2 0x384098403380a6)))) (q (q (q (w 0x89415a405b80da 0x8540a986a30d6e 0x3a7436d8bcb051e 0x22dc57f8b3d02de) (w 0x237c07a88530876 0xd2439784fb116a 0x21bc0c780330a7e 0x22e43a38053118a)) (q (w 0xce33488c90062 0xc040db8b4506d1 0x3e4010832b1176 0x144c5088f510812) (w 0x1acc37686ff116a 0x1cbc39688c70986 0x14dc36d87390ad2 0xc445c874710de))) (q (q (w 0x22e019884d1192 0x2a5c45d856b1455 0x19c445e85ed0c0a 0x125424b8cc30cfe) (w 0x19a42b484f7135a 0x3d44c28707116a 0x14fc46440a5918a 0xae2066c0311172)) (q (w 0x29445e825b14ae 0x330c0508bbf0cfe 0x33439789ad0c6a 0x19a446487471162) (w 0x261445a8033109a 0x22e404588b701ea 0xd2402988c50062 0x5dc635408b9192)))))))) (q (q (q (q (q (w 0xe2c22f882d157a 0x3a746ab83cb0d6a 0x14dc36d8cc30692 0x14c46280f5116e) (w 0x232401888b90e8e 0x10fc019884d0cd2 0x355c4d640338116 0xc445c87470692)) (q (w 0x232401988b50116 0xce01888b90316 0x230c4648b6d1359 0x22e01888b90066) (w 0x47c12781470711 0xf2c35a831f05ca 0x2db46bb846901da 0x1b6c3a383491d3a))) (q (q (w 0x21bc3688277040e 0x22d407a88b70a6e 0x22e402988c50116 0xcc46188c90062) (w 0x267462b87c88063 0x27fa019c8e90622 0x2b8c319823d1922 0x1c5445f88b1116e)) (q (w 0x1bbc385870f0446 0x35ac3e1408b8062 0x26e445e40a1933a 0x782052c8c30062) (w 0x27d47a58525066e 0x19ca066cd8513d6 0xd4207bc63f1792 0x27f42be848f08e6)))) (q (q (q (w 0x3dfc28088af14ee 0x22fc4588a471172 0x182430388c70062 0x291c45c41538542) (w 0x231c0a988b509f2 0x36c5af41538c0a 0x5e403780ab026a 0x32fc0628f5681b7)) (q (w 0x23c0c38a1e82af 0x47c158839f086a 0x1da0aec47f0a92 0x61c03bc0b11952) (w 0xa0401b83b30852 0x150c23090028337 0x1740c381710162 0xa040cd83bb00aa))) (q (q (w 0x6de1cf8037011e 0x78638a8ae30e49 0x2dc405884af1139 0x31641a088af030e) (w 0xccc1dd80550e4a 0x78450281b70336 0x22fc458884d02f2 0xc40478281006e)) (q (w 0x15481d419b873e 0xdc0408a030152 0xdc81d8076836f 0x273c0a0816880ef) (w 0x17405884612006 0x6340db807700aa 0xdc04782810336 0x1da0b4c39f10de))))) (q (q (q (w 0xdc12d817100ba 0x60c28b808f1b7e 0x1c74199813f0786 0x18dc1cf85a30d26) (w 0xc445e81691186 0x289c744848c80ef 0x291c28d852107c6 0xf4c1bf838700d2)) (q (w 0x22c445f844f079a 0x309c522413f8062 0x146c37788070e1e 0x3cb446341698a42) (w 0x22fc45888bb02d2 0x5a646184890062 0x1a40cdc4470cf9 0x5a41c28267079a))) (q (q (w 0x231401888bf0a42 0x11040cd416980a6 0xe1413383cd00d2 0x291431a84ac8337) (w 0x10fc33b88c713d6 0x66c45d85d50aaa 0x4fc461828102d2 0x1dc047886f117e)) (q (w 0x14c462839f0062 0x15c42698774827f 0x22c445d8c250baa 0x5a64618603117e) (w 0x281c4f58247172d 0x19b8a36 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,32040223829836485148057604),(4,139649050722388),(5,2040039),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,1474612),(22,139102516093015),(24,1376382),(25,1416267478904393564787774823788912448886898716),(26,7674566192526900969608),(27,15436669071),(28,14228693133),(30,73753035317191154599231637),(34,21104030014093391627327606410210394158),(40,5192923331761572853469155495108770),(41,2039976),(43,4990022472861050969603798968434708),(45,3556950021),(47,9408924972111030304974),(48,609136323133350497794323972231),(51,508963937195270151),(59,1035937326977319009),(61,105007051874326),(66,7637807818416422305939),(68,8560329707622524969126),(69,7895963137011073368142),(70,6936696433976968110220),(71,756683909215559750),(74,572019281996005463),(76,8560329651539981877303),(80,21104029996757697347177748377106882604),(81,38387896287285699439886383),(82,1080990365681426494),(83,8892267504960976068744),(85,6509740049),(86,5192893617573409778599405383106694),(90,171520924371703915136817448353763143565330),(91,130302598029444),(92,2150170652589545835751205056823317),(96,633901773564549397146296303669),(97,794641),(98,1085494519158989007),(99,9408771827179080302737),(101,100067639189659),(102,38388006967750140556230711),(104,631424986976067800034003714128),(107,140202162233491),(108,5704687635),(109,14647151679976813862929),(115,103914385612855),(118,1148550411634589886),(119,34155991687203214269472790),(120,2576173062949718074388309521039426),(121,959366237707739270),(122,123703179010133),(123,4685981958661032509487),(124,6778691613),(126,116560313417877),(127,1384500),(128,1071984270166769830),(131,138546787311701),(135,77380587638373577205080233),(136,51682885427207),(138,117110270566547),(140,1080982120351064196),(141,1144046254868324437),(144,572025879400980509),(145,3837386691972967055367),(150,252559717319621783838372569094),(155,572025875844210733),(157,563017027187785773),(159,896308691803578453),(161,118210050556051),(162,9076798001593970188423),(165,1139534415145844822),(166,16980090932),(167,3691151367),(169,6198614975454464688181),(170,32039854985043497655091209),(171,8892299031258617290857),(172,80273342496881),(173,68723503702045),(174,64987622049607457864220769),(177,38085074302354262623354902),(178,4612194982366664106004),(180,38385779041617098838459837165035159596),(181,131956026753228),(189,279807698249713506401535770640),(196,1013423728363749521),(201,8275537588913694137928542201675842),(202,218259904036963),(203,224307217989731),(204,213861857525859),(205,38388006963242143553642540),(209,118209782366374),(213,1315079681447600132),(214,1315106069726666756),(215,119688342092277902438055968),(219,69520577224711166858862737),(221,2150183033198864486649485104529412),(222,97926828761958441661038596),(227,32038674285319895036256262),(228,1324114368627269638),(233,70126220964835477874401430),(234,596759038545247553771170816135),(235,57179973910533),(236,1035927981531652230),(237,477428294980395028),(238,12684861492),(242,1121514519011033236),(243,66527433515093),(244,8449613206687674122437),(251,29140346839060),(256,1806001728584532012),(260,508967238012370989),(262,802222928558244485494326558790),(263,459414994439020564),(265,554003234286264358),(266,102266259734690),(268,1769950940997263366),(275,77077913371531361771659426),(277,4949482416688577880360226479358100),(278,125356204826729),(280,9408924972660920205351),(281,262468980880201815603684622340),(284,468430990793383983),(286,563017030140936269),(288,30239925592079),(290,3318039),(292,38387453335714109019439118),(293,982961267046061886760135213060),(294,963874235783757879),(296,594278926303732231058777817224),(297,14362927247),(299,247613699965960810697219686404),(302,309521583996816478964868882461),(304,563003285440143392),(307,544991085953859592),(310,7859240809293021331590),(316,2576128492271345972468709666635780),(321,37480611392548597035008028),(326,572018181410316326),(328,468430991934496847),(329,67625804152854),(330,140204712829091),(331,118209647976595),(332,596757225156310956348273868950),(333,30240126607365),(335,837769598330101906),(344,999917328870719671),(345,14610393321811267305504),(349,9408979014206107541666),(356,72846303883324159557943441),(357,9445881510652762874046),(358,20771662150581448055358514477337526316),(359,131951194325124),(361,33539064520726),(365,562996686356914205),(375,441397847553171511),(376,1416267481563093019559529686223381894827294764),(379,30240126795781),(380,8523409190731657134287),(382,628949711360505988119847649435),(383,139100771729555),(397,9335137994714465665188),(398,633901773896662832674883518516),(401,105016045355165),(403,77380107959970117470109856),(406,69825297080375),(413,20937876497287303204485386083500482613),(419,74357719601440902302318798),(421,37480611392548597034950684),(422,1135039055815188585),(423,9335065915678608588957),(424,21103786607842453527155179008228253740),(425,77380144857964064949264560),(435,139104328786126),(437,80273342496835),(438,1010193228048634083570570797104),(442,887298196832829572),(443,896305396087570564),(444,950348591616016516),(445,124804368744580),(453,119860593524904),(454,6778691589),(455,11953940565911115702276),(459,125358554316997),(460,116561924366468),(461,125358017388676),(462,125358554259588),(464,62568405198181712555810952),(470,495453140528324615),(471,12027736550504854511622),(474,9408852906269715611783),(476,563017031214342189),(477,126457663250566),(478,77077507516135193789915270),(480,16912932988),(483,5172623587974540044272982874652829),(485,1153061708849963198),(491,314468810091671982965960785924),(497,15053020595190753755202),(499,923326993851793540),(501,10804756500),(502,932334193106534532),(505,986377388634980484),(506,633902377990552206066352316566),(509,3911146639523953696797),(515,1080995317242536077),(520,138552828133500),(523,92368640589844),(524,633902075796035834801705967778),(525,5192920853160968421677525428879517),(526,69827377619015),(527,4686022491057880162372),(528,38387453479846891496267846),(530,1842030525603495980),(531,69826572378191),(533,4686035979313753735196),(535,1148557009375387855),(539,963856087936049173),(546,4685941425714160517175),(550,4169459613798752854093),(554,9408879927867479441540),(564,9408947495606255108253),(565,9445818437715709108369),(566,7584096285),(568,9408924972660920287408),(572,8389091381),(574,14351972260597132320786),(585,563012082606710829),(588,119687567288490561699856416),(589,3691249671),(592,68727060865109),(593,8781582528674029494438),(596,4686036006805034360880),(599,218257487446025),(600,126458401448087),(604,999917878962077846),(607,1491011),(613,1153045214162247885),(614,100066363441206),(618,596758434119235748101247860910),(620,4685932413567103328260),(623,5704925261),(626,117658549403676),(627,628941247698974383220416757902),(628,2555860939762476901350322098241602),(645,110621398517234025747955790),(647,138553499222172),(648,5192920853161189679010424911429804),(650,6510329873),(660,5111721881338416355119983301394572),(661,21104029996758604189170456233704349749),(662,4685941425712012869679),(663,77078245480472634096861318),(664,9445881510652964200638),(665,8301953676907440742550),(679,1026920776303419446),(686,14647012062340917231639),(687,8523620431),(688,1139542655241158743),(690,307041168527744598310457147414),(691,631423777755140872551546732710),(695,9408924972660920082594),(697,15436906723),(707,2617507847),(708,17614360195764928077464281604348329988),(709,73753072152125359902728340),(710,1787965339506745350),(713,1062977070777794724),(716,30225580658762184805892100),(727,262472306053458114634320543810),(728,9445867977310804901995),(731,9445746394417134674080),(733,454892702778163205),(736,38387859393796452441759781),(739,5704687652),(742,8389042205),(754,1148541614467752086),(757,123709488275639),(759,382843355278901268),(760,65894058146370255682830456),(766,558512880086581315),(767,131948576833633),(768,468430992672546863),(778,9371959417022582866041),(779,13429734148748914294828),(780,77380587593332631518183569),(781,37480722248663321169739820),(785,8523395679932774629508),(790,1139537163924217958),(791,17046528094),(792,1135039063399170220),(793,572025878663061551),(797,1044961014946766885),(802,8301998720048258031644),(803,13503521126143398363182),(804,13503584177088541343790),(805,311994441502579288907440308268),(811,8486515701484524347494),(815,170161456479584663999728471862468642512942),(816,42207857213995476752897974104795234439),(817,42374132432687432042625728914939805858),(818,1144046262788145326),(819,1144045712428351662),(821,1966243),(822,9445872508948918280337),(828,1112515566226948150),(830,3911092592480805748742),(831,9445881510652964102334),(834,70126220757660545743331415),(852,1103486374928408733),(855,1139537163857109097),(869,5756041750219114651701),(872,9408924967162288111778),(893,76473782561670216627724476),(897,46733271146516),(907,490925348289355796),(913,4464575992131244785671),(914,6510329885),(915,5704417285),(919,1153061708313116862),(920,1135032458745126981),(922,876598),(924,1148557008301646014),(941,1751936540138848260),(943,1769950938648330244),(944,1787965337157812228),(945,57181383335972),(946,1751958533056086060),(947,1823994134176776196),(948,2535568627544356699305813213233156),(949,1842008532686258180),(950,68915487143584006769647670),(952,77378263010813479612579997),(953,9408947495605785346205),(954,71335183677961896652873934),(955,136355549347945),(956,3186967),(957,3252503),(958,25994340335139282386731012),(959,4686017992406457778224),(960,32989308690452),(962,2150173131189781296628164591108116),(966,1301576577401798660),(968,3318049),(969,3350817),(971,3219749),(972,3252517),(974,3350821),(975,3186983),(977,3252519),(978,572025875709927444),(980,3350823),(981,1769972931565568044),(982,14352044320389790793794),(983,1783483730447679532),(984,14499618272979467206722),(985,1819512527466643500),(986,140202833264782),(990,3285297),(992,11252991316006586122306),(993,2576175533086661015109635825705014),(997,3350845),(999,14228562004),(1000,1139533865389334624),(1002,3350847),(1003,572024229798355023),(1004,1040450275608510599),(1005,3252549),(1006,3318085),(1008,3187015),(1010,3252551),(1011,1472713363241877508),(1012,14942340130748496445506),(1013,14647120165776485146642),(1014,14610298737421724516418),(1015,963886879765110888),(1016,222855202075917003446466691076),(1017,7423673912400549873440004898406470),(1018,544996034964398118),(1019,1135033558257049705),(1020,3318111),(1022,572019281996038231),(1025,80273342496875),(1026,92368775725188),(1027,572025879132741702),(1028,1026900988382969956),(1029,954843394345042004),(1030,1134987379439861884),(1031,1143994578694602878),(1038,76171182140356038655254700),(1041,963850593599782998),(1042,819735405523927094),(1043,1035908187637710950),(1045,657604719426961424),(1047,8191250689517230866567),(1049,262470492037476332792856092678),(1050,1463717712080592900),(1055,88255422209552704338296836),(1061,31435871780660139377737737),(1066,1008886589873487968),(1073,32040297616812779986280454),(1078,604187585475324561788092661965),(1080,77380587521266242058068052),(1082,161085299392611),(1084,544994935452770340),(1085,30225580730828577084637190),(1086,1139547059529613432),(1087,567041827846159126976353247292),(1092,307042076661112988414421516332),(1094,633902378470248625024578281678),(1095,74961665957369359715844246),(1098,1148557008704381135),(1099,77380587593332631719485585),(1100,116559507660869),(1103,59380608049237),(1104,9335151512112766689492),(1106,5839044627),(1108,6912925715),(1110,1139528367697264668),(1120,4169432579004164341805),(1125,8892375605649576943782),(1126,47834460495894),(1127,1117012568181407864),(1128,10847365614963733708806),(1129,53332421566486),(1132,8043730788922128744582),(1136,2576170584953502769928000296812610),(1137,77380661434359820211380431),(1138,981900731069595794),(1139,609136020754362200886062203014),(1140,314468808837270880602240155676),(1147,3837377677627759239221),(1153,70126220951341721758015622),(1155,32989040254996),(1157,980486898419940576772554711095),(1158,69827377635407),(1159,8265145765950108827744),(1161,314470623664994976676175855620),(1162,14647097636781151133702),(1164,1144039658134380649),(1166,1026920778719633462),(1168,1116972980930379896),(1170,1026937271394050132),(1172,57181383213061),(1178,90713400713236),(1187,508963938873499696),(1195,123616465476733269268643844),(1200,126459139006569),(1202,7637744768020833730696),(1208,139103724535895),(1214,55531041947701),(1216,170161456479579707403425275970341977686038),(1218,756672915240050772),(1220,8389353532),(1230,69827377741886),(1231,16979255381),(1232,68727060734029),(1233,77380661380308377741394082),(1234,140200551743650),(1235,14647012066189342318596),(1236,46733271195701),(1237,46733271162933),(1238,123709354000552),(1240,46732801212438),(1242,1071984270166614182),(1243,47832447057940),(1244,572025879736934462),(1246,33854018585804027250196524),(1248,51682885394454),(1249,34088551882774),(1250,468430990793498671),(1254,138549270642784),(1255,12819202210),(1256,495453140528439366),(1257,136350247354464),(1258,1148553160883421371),(1259,9076811516241478590662),(1262,7933032285888549273732),(1263,4464621033075656753200),(1264,77380550740384577997488252),(1266,12818825270),(1267,58830852235349),(1268,9335137996365948010692),(1269,69827377872990),(1270,68723436593188),(1271,38387195225429858958237718),(1272,468429890140667909),(1273,477428294980108294),(1274,69827377872958),(1275,110621398472192531379150926),(1277,102266461036706),(1278,30240126828564),(1279,262470492037476332793191841836),(1280,572019281996005438),(1281,62870636653085369849487502),(1282,6510190624),(1283,69825498669118),(1284,382843355748802580),(1285,9298172441277567565878),(1286,62128917299232),(1287,7637744766371566289032),(1288,68727664451613),(1289,53198639728292136364343429),(1290,68727664648261),(1291,8523849788),(1292,1099005867796832419),(1293,1946337297),(1294,2271904730338006202848682145497134),(1296,1824004582758588422),(1297,34088551882790),(1298,9445881522749001547998),(1299,32039670540121858879045636),(1303,32989040255012),(1304,572010484829143110),(1305,6778691666),(1306,544994935452770372),(1308,468430989786751023),(1309,486445941139349572),(1311,15905841277),(1312,75566866777478066511241399),(1313,51682885427238),(1314,8523849836),(1315,7584096350),(1316,46734747541533),(1317,1144046255204147305),(1318,105007051874342),(1319,117661570228358),(1320,34088551882759),(1322,16711860310),(1323,1153025970023956541),(1324,7584096288),(1325,633898146676441616215547707565),(1326,572010484829044791),(1327,2039860),(1328,33539064520742),(1329,1153058409375523029),(1330,1148557008704086178),(1331,1148555905367113890),(1334,30240126844950),(1336,62128917299217),(1337,6778691604),(1338,1148555360108077278),(1340,14026547232),(1342,1026920776303296532),(1343,6778691637),(1345,999903581418209422),(1347,8449622213886928781460),(1348,6778740821),(1349,46732801245204),(1353,68727664943205),(1355,495453140528414807),(1356,9999917124),(1357,38387896273771601955930159),(1359,46732935602212),(1360,5704810549),(1362,7584096273),(1363,9445746394417134690449),(1364,73753035317191154129543332),(1366,68726725189652),(1367,66528037576771),(1368,311992928684886121060193632278),(1369,68725181546556),(1371,46732801359908),(1373,29139004432392),(1375,92368640671764),(1376,69825297104947),(1377,47834259308599),(1379,5839167541),(1381,69827377897573),(1382,8191340761509778399374),(1383,391851654179504150),(1384,9002984003701568995476),(1385,1134986279256858657),(1387,9445818464106941358256),(1388,8560320698775009263749),(1389,252565763055637102945328340998),(1390,10847144912743133528070),(1392,68723503702036),(1394,572025878663061566),(1395,68723033915421),(1396,68723168157725),(1397,495453140528291910),(1398,4058752127208035762198),(1399,508963937195270152),(1400,8892267488468502978696),(1401,572024230469492830),(1403,47833453936695),(1406,46733808074805),(1407,103915527094429),(1410,314470321470415540720478142508),(1411,468430992404308006),(1412,1319610221861552137),(1414,46734747770951),(1416,77380144799408473029337248),(1417,563017031214735420),(1418,572025878461538351),(1420,1765480327390117934),(1421,56631157776406),(1423,8855473099851636269140),(1424,56630687973398),(1425,11274731572),(1426,69827377741871),(1427,141304224088176),(1428,508963937061052424),(1429,1117016416941883512),(1431,127558852305022),(1433,495453140528324646),(1434,9445818464105330507885),(1435,495453140528439334),(1436,4686017992406793510960),(1437,544997684566949905),(1439,1135032458745421929),(1440,1148550411634221218),(1441,89618654216292),(1443,139100905914530),(1445,110016861775407822240579628),(1447,9261364533069014925476),(1448,77380661375799826956157078),(1449,8275532637153536987395295413813292),(1450,131400163344446),(1453,508963939007627272),(1454,139103590449315),(1455,1787965339640979460),(1456,572019281996030039),(1457,17594132267013),(1458,62129588469808),(1459,1116994974048518160),(1460,279253416822448149),(1462,17114734799),(1464,4161200147),(1465,9408807865323961450646),(1466,69825498669088),(1467,1080949680596918300),(1468,46731727372293),(1469,4501460462632102674469),(1471,70126220951342823417462991),(1472,468429890140741637),(1473,626473528865958842727098843298),(1474,17114833111),(1475,1117015317564457080),(1476,1080933736537448515),(1477,6644473876),(1478,34155991781788153232621605),(1479,3557064723),(1480,69822679752751),(1481,8892393620049025999012),(1482,1148557009710989502),(1485,53199119357155448965939336),(1486,72846230195433653658820777),(1487,2109620692289528204238051195559940),(1488,62129588469840),(1491,4685981960860727042128),(1492,311992929976338370547801489474),(1493,1135032458007085123),(1494,16912310332),(1495,572025879736918076),(1496,32038784983802034472189980),(1498,4649056922774018572332),(1499,1153024870512328767),(1500,1024107),(1501,563003834994483255),(1502,8389099579),(1504,508966138500735047),(1505,1117010915222388856),(1506,69827176046639),(1507,131952200777756),(1509,1153061704957296797),(1510,307042983687519092713074475052),(1513,1148550408748531872),(1515,62129185644621),(1516,1148550411634614491),(1521,1148550408748531869),(1522,468430992672219143),(1523,563017029335531597),(1525,468430992672809039),(1526,1135029716073300092),(1528,486445941273698372),(1529,468429893160902701),(1531,141295700902000),(1534,572024229395554336),(1536,69825901322327),(1537,108312969494662),(1538,57181114761233),(1539,131956697145449),(1542,468429892288651341),(1545,66527634972742),(1546,69826370846779),(1550,8892262985418631422092),(1551,1085494518219399313),(1552,68725181653069),(1553,7305658333200229924999),(1554,2271899778577775274351287710793772),(1557,626470504595802700874704461969),(1558,8892375605650314944687),(1559,981902380337037398),(1560,9408947493957323702462),(1561,9076798001594171441302),(1562,6107603012),(1563,1139547058992291960),(1564,74961370777932934717407352),(1565,9408947495606255190178),(1568,1153054008510218385),(1569,131400163344478),(1570,999917878961684551),(1573,6510207008),(1574,108308875231240),(1575,53332421533776),(1577,604183655986736918782690312340),(1578,633902378211985201893505482950),(1579,122408425186410819356295234),(1580,119688342092277903713206338),(1581,1004420928631717972),(1582,9076798003793396162710),(1583,4612194982366664065072),(1585,1080987069898653895),(1586,132503634845858),(1589,609133602644441471966393925640),(1590,70126220933327874010955926),(1592,8389492827),(1599,7674638264415596716172),(1603,436893149622231072),(1604,1842000837849948164),(1605,563007134804754509),(1607,98531291680774055686422596),(1608,69825297096763),(1609,3837386691975785865248),(1611,468430992605569092),(1612,68726255427661),(1614,463904850171019311),(1616,17614360195764928077450771906454241284),(1617,1148557007630540963),(1620,7674638256168252850309),(1622,277331515939669825596911108140),(1623,131407076188294),(1627,123709354000547),(1628,508963937866604583),(1629,3173137251242355195924),(1630,62129319985231),(1631,126455112474729),(1633,131952670613609),(1638,815243902068105350),(1639,97926828761958442332684358),(1642,10810269458237556883522),(1645,62129386848273),(1646,55531042127892),(1647,62129386864657),(1651,52232909922324),(1652,14757823148216879308818),(1653,5839020087),(1654,105011884302446),(1656,5704802357),(1657,69827377520690),(1660,1148550411634647238),(1661,53329870954518),(1665,67074706038837),(1669,8301967182757513920662),(1670,9445881521099398504670),(1671,5839020054),(1673,9445881516150522241214),(1674,67),(1676,1153061708313141438),(1677,9445881440825787473975),(1679,572013783833829438),(1680,30830043577577798159613956),(1681,2147647505),(1685,14227628085),(1688,572025879736934494),(1690,508967238012108817),(1692,999917878962151559),(1694,72846340682231216505757705),(1695,9076838537839242788999),(1697,9335137996365948010660),(1701,1130525566757953671),(1702,1842008535035191302),(1703,1112493574183149725),(1705,57180443664405),(1707,1153061706366836926),(1708,72845344589573134576918664),(1709,1040455223477985427),(1710,423386197419933718),(1711,981901280825409620),(1712,1076479072627450006),(1716,9408924972660920205478),(1717,2576128490155799620174094440783916),(1721,68727664943181),(1722,3837359668177857462295),(1723,1148550411231658160),(1725,131956831363177),(1727,1139542654636695573),(1728,69827377405981),(1729,68727664451629),(1733,68723033915437),(1734,131957436235919),(1739,2576128491667288936085707345477676),(1740,544991085618315332),(1743,5192928265382676990855906528378902),(1744,9003056070092773425261),(1747,9261373532570816012438),(1748,572025879535558743),(1750,9076798001593970114583),(1755,1134986279256858705),(1757,1117024657037074513),(1759,508967238012510256),(1760,131957302001805),(1761,1008926177124515936),(1766,98229908794118235862171714),(1769,572013781216305199),(1770,116558701961237),(1771,1153061708514443439),(1772,954848886936477746),(1776,1153051809486839968),(1777,4686022496006420889679),(1779,14647106646730057334788),(1781,119687567288493311217205314),(1782,68725181423645),(1783,32039855016569794759639046),(1785,47832917008437),(1786,1062977070777933987),(1788,1153061709118447799),(1792,1071983720276615337),(1794,1139514621787815964),(1795,1148550411634647206),(1796,68726724976693),(1800,9003096601389706879145),(1801,309519165997544756919495245870),(1802,14647012066189342294020),(1803,46732801130504),(1808,4464621033075656491025),(1812,508963388580823108),(1813,2150158270771006118243477641109550),(1814,69827377856572),(1818,508963389252026455),(1822,69826572460119),(1824,68725181481013),(1826,55531042127925),(1827,14362796118),(1830,139095402348572),(1831,17614360195764928077464284904494039061),(1834,307042076661112988413951754284),(1835,262463237744594295481530769412),(1837,14362001462),(1839,9445881521099398504638),(1840,963874229877907476),(1841,9003096605238333579460),(1845,17614218290707897049534109230584750124),(1848,1035947774888738918),(1849,10804756496),(1851,9408924972108949561510),(1855,391858251249393671),(1857,10805313564),(1860,1842018981268070406),(1862,88859885128367218314625047),(1864,1135006070466060309),(1865,1008905279020638229),(1866,68723503702052),(1868,468430992873914404),(1869,1080962874132307989),(1870,140204511600855),(1871,17593662578695),(1874,123156644495414),(1876,118478567708927282362368006),(1878,17046683702),(1881,572024230469156911),(1886,468421095188398085),(1887,53332622368789),(1889,4685981960860726591535),(1891,3910993502292410744876),(1893,1315106070867517444),(1894,10773348928149528936452),(1897,136349106503689),(1898,74357830281905344559308966),(1899,74356280566225577106915463),(1900,9335137994716478775460),(1903,4686022496006420889647),(1907,2292169807571370293487072987627524),(1908,8597119579990615269518),(1909,468418346275315733),(1911,9408956494009484279928),(1912,631422266376491896438263136413),(1917,8818012098225100079126),(1919,572019281996062807),(1921,5172633493308612027649046307143830),(1922,1819509227992162308),(1923,3136216737647807332357),(1925,91812912316438),(1926,4649056922774018555943),(1928,2555846079644826301157929310846998),(1931,37480611401557445557133340),(1932,468427692258238472),(1937,9408979020804318355618),(1940,14228693124),(1942,1139543212379906260),(1947,628947897750361596845895303334),(1949,10773348945742050795524),(1952,574473998380395573308752715798),(1957,69826370822199),(1958,1130507972356915350),(1959,4169459613796068098093),(1960,92369446412309),(1963,125355600846953),(1964,9445872513899808186556),(1967,1139534415010627612),(1970,1035927977974374454),(1971,1035953269560516713),(1972,125355265302633),(1974,1080963974248079414),(1977,8560329651540653170743),(1979,139102516789416),(1980,116557896908809),(1983,16980385975),(1988,62568921720526574835605640),(1990,508963937866588197),(1991,56631157776435),(1992,139102516789276),(1994,139103321096220),(1995,14905446626656480772125),(1996,125358352932996),(1998,1139527815927349276),(1999,65894058146399393546289284),(2000,423386197420032007),(2002,544997684701659216),(2003,1031444175731146949),(2004,70126220757662195010773079),(2005,486445941273698389),(2006,14228578388),(2007,14227767350),(2008,15033172022),(2009,10469425180),(2010,85765531279381),(2012,16643981366),(2015,1139533865322020892),(2017,1144053407868239900),(2018,9372085517256621465621),(2019,30830043654138991824912388),(2020,16949421718935311118213910300859711492),(2022,1148557009710727263),(2025,69825095983126),(2026,2150098844510337046311130433110020),(2027,1139543212379906212),(2028,77380144848943670346965168),(2030,16107044918),(2033,436896996302168093),(2035,57181114777617),(2036,77380660763244850986926135),(2038,5192925804921273132636621099106478),(2042,122106193731488467680346156),(2043,139103723774005),(2046,89620667441185),(2047,1499188),(2048,9335034403677772824780),(2050,572019281593229374),(2052,9408884439714182652111),(2055,8301971678658546483336),(2057,3911092592480805453844),(2058,999917878962077875),(2061,1139528367697477686),(2064,1139533859148005463),(2071,1148557009375502524),(2073,2150170653798176453410861072367660),(2074,495453140528062471),(2075,5704417299),(2076,5192928280801130306443336580513926),(2077,126457864577158),(2082,1335350),(2084,1335416),(2088,752698978908615518205776330785)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2508504 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21340a085050715 0xb440b680210b9a 0xccc6b588af023e 0x61c01888bf1162) (w 0x22bc08a826c83c3 0x45642683111446 0xb444578b5f0589 0x90c08a85cd0042)) (q (w 0x7844fa8a1d03fa 0x1f2c3f6808f076e 0x66c050851707c6 0x24a445888bf0b36) (w 0x291450b822302d2 0x4fc45a855f100e 0xec403b839f0062 0x157c2cd819b0116))) (q (q (w 0x291450b822300ee 0x37342aa408b8062 0x2914045844f041a 0xe7c45f88b1100e) (w 0x3dda045c13f0062 0x231c4c288b70762 0x14c46280770116 0x404a03bc13f116a)) (q (w 0x79c4c2408b81ca 0x22f400588c4811f 0xf144528768822b 0x20fa0b4c06d00d2) (w 0x66e544838d19aa 0xe2a0aac8a902a9 0x12ba0f0c4dd0a92 0x1a8c5a742119152)))) (q (q (q (w 0x8a6366886c844b 0x21ea051c63f0145 0xee41828289175e 0xb4499422f8dde) (w 0xb74047424f9306 0x1112047c9710e0e 0x2ce212ac3a50b96 0x1f3c01042698442)) (q (w 0x285422483d484d7 0x9d6150829e84db 0x3ea147c2b50041 0x1b3c01040fb8542) (w 0x6ce0d98020853f 0xb920dcc1b90041 0xcbc01042b58542 0x32e15080ca8573))) (q (q (w 0x8214bc2970041 0x333401040f381e6 0x3f615080fc8043 0x3a6a163c2a11d25) (w 0xa8474842d18542 0xa86150876c85ab 0xb7601280230bdd 0xb7e49c800b1261)) (q (w 0x105406fc0df03b5 0x406c28086450296 0x52e7bf892b128a 0x27fa170c7e91e09) (w 0x108c67389411932 0x1c744ce8b9d0486 0xda419989cf1446 0x221c4a2875704fa))))) (q (q (q (q (w 0xb96377892b120a 0x3acc4dc810910c5 0xbd637789c31446 0x27404f877f15b9) (w 0x4bc098817f00ca 0x1945bc8b5e80cb 0x1d943d787890f46 0xb944a482f5066e)) (q (w 0x62c48289450aa2 0xc0414380e51bda 0x10444d5830b060a 0x24ac4768a9f0296) (w 0x40c29f8b5080cb 0xda413e826f1562 0x19430a87470692 0xa1c4d583010616))) (q (q (w 0x62c0a58411128a 0x19607f892b11da 0x1a743ff80e31c29 0x28545f385270922) (w 0x2d7c098409d87b2 0x19603288b6813f 0x52e0758f07055d 0x38b2032ce4700c9)) (q (w 0xb961808361166a 0x216217ac06f1575 0x3044a68ae709f6 0xa1c4a4875700ca) (w 0x22dc72388ed01fe 0x14140b540c18316 0x24c50942fb89e6 0xba45e28e2a862b)))) (q (q (q (w 0x38b46f1867118e2 0xc5e3778d7313ea 0xc7e16f899f1285 0x2a9a190c6db1865) (w 0x3d04255432b8eae 0x228449b432f9aba 0xb7c49285d30d8e 0x24c4047c08f1262)) (q (w 0x23c495435b85be 0x27d2047c2df1262 0x150439442df9ad6 0x11a21b1c6db0dfe) (w 0xe0e441893d18b6 0x40840168f7f2035 0x282c4a64389893e 0x26121c6c93b12ba))) (q (q (w 0xe261c488fd05ae 0x23f2083c99f020d 0x3dfc45743938782 0x3db469a43c19172) (w 0x9f413d88f91062 0x21dc2668b4706d2 0xf047528f7f0e9e 0xcdc11d82470726)) (q (w 0x385a1e0c333046e 0x2d9c5cd43c38206 0x1121ecc2071086 0x29142af85550146) (w 0x113c2e98a17060a 0x91c51140458dde 0x181400342478486 0x1c3c6c587110de6)))))) (q (q (q (q (q (w 0xfc65138e4487d3 0xfac18183091cad 0x5d414382ab025e 0xfdc0c1843687ef) (w 0x24144a2817505ee 0x9341b443f791da 0x3fc476834907ee 0x70c4a4827d0e8a)) (q (w 0x195431a88ed0fea 0xfde4a4864d1286 0x40bc4a68ae709c9 0x1d141a4824d06d2) (w 0x3fc47682871292 0x9f432a83f71282 0x151461743f79292 0x1a3c56b83f99aae))) (q (q (w 0x11841fc44018e5e 0x7cc578824c87f3 0x93613e817506d2 0x1fcc0998b5f1035) (w 0xac64983bf0792 0x17442b68a3510f2 0x180c4768715120a 0x145441c83f90d1a)) (q (w 0x1cbc28b85591292 0xefc2f18940877f 0x17744a183f9049a 0x145c28a88390802) (w 0x30449f83490e5e 0x25243a2827d07ee 0x93672388b711da 0x9361268a551295)))) (q (q (q (w 0x23f41dfc6970e19 0x23f21fbc9070556 0x23921fcc851061a 0x3b5a200c4830902) (w 0x27bc26c440b80ba 0x147c0868a4314ba 0x30c221ac0e10827 0x2bac25244398d5a)) (q (w 0x10ee28e86390756 0x2612222c0d30ec1 0x434591445f820e 0x11a641682f51436) (w 0x64423182e506d1 0x18d419984690502 0xc43ab89eb133a 0xb9622f87251172))) (q (q (w 0x3d5c3708571068d 0xb96172884c868f 0x3d5c0ab82290715 0x55c4d64229997e) (w 0xcac41644819986 0x2132195c4c31436 0x40c195848389f6 0x162c343432b935a)) (q (w 0xc04079828f0eae 0x291450b8ae90c06 0x35841d988c7109a 0x26b427c84fb08ae) (w 0x1a8435886e3115e 0x130c23f84b90976 0x14e419585e51192 0x24c33089dc81e7))))) (q (q (q (q (w 0x29438a83330312 0x14d443780310322 0x336c416818988b2 0x22ec543837d072a) (w 0x13e446380311596 0xbe407988c30902 0xcae23f84c3135a 0x5dc25c85331099)) (q (w 0x20b420b8abf0206 0x24c017803482ef 0x62c0bb84590312 0x14d41f280a50666) (w 0x130c17c80f3019e 0xbe19589ad08fe 0xbe01784f9118d 0x4ca01ac7431a25))) (q (q (w 0x19d40bf844902d2 0x183418787911676 0x72443187a70436 0x109c066863f051a) (w 0x3ce08682d304aa 0x27d416282431379 0xc3c2928c410666 0x13ec42682e508d2)) (q (w 0x22fc07988c30eae 0xb4c18085511162 0x22bc12a845f021a 0x3ce018802f116e) (w 0xccc62084690905 0x16fc66180990eae 0x22dc4578255117a 0x291204cc031005e)))) (q (q (q (w 0x148c2928d6b0446 0xe9c088880715ee 0x22fc457809901e6 0xbc45b845f1162) (w 0x3ffa04cc3010062 0x26427d884d061a 0x26601788b708be 0x1f54253810d0671)) (q (w 0x3ce50e819308ee 0xc437780990e1d 0xbe01788b708be 0x2660178e3d1171) (w 0x10ac088c3050e1d 0x22fc1d2809901e6 0x26743198da91162 0x147c39286ef047a))) (q (q (w 0xbc45c845f083a 0x1f0c75f82aa8133 0x22f42df834681e7 0x105422087d71aea) (w 0x1a7423b8fff01e6 0x297451884ab115e 0x147c31a823d0132 0x127c4588da90dde)) (q (w 0xc401788b908be 0x22dc27982288133 0xac415a40f38132 0x11446180f300ee) (w 0x11fc372823d0a2e 0x21343778099116e 0x22e445880311b02 0x2c5450340f3805e))))))) (q (q (q (q (q (q (w 0x2054612876518ae 0x5a630b855f1022 0x134c15a815d0715 0x1b9445888bf0142) (w 0x157c1858099116e 0x1c72050c02f1172 0x22bc6b5815d848e 0x145c28d82b113fe)) (q (w 0x22fc282855f0142 0x26445b847f1162 0x22e403b830b0dde 0x5a452240a1805e) (w 0x3cc05085d10ba6 0xc46c0884d0616 0xbc45c88bf1162 0x3ce03b843c8143))) (q (q (w 0xe2c114809308b6 0x22dc0f0802f1172 0x28438741698132 0x1bbc08880310dde) (w 0x2d8c3b040a18062 0x35ac5b8849b095e 0x3ffc62c8223115e 0x2814522870f0abe)) (q (w 0x22fc0bc872516ea 0x44601886ef1162 0x29845dd859d0c8d 0xcc3f5881f03fa) (w 0x156c1fe8c5918ae 0x2dc42af88b114b2 0x23a44ce8a0713ea 0x1bbc38788bf0446)))) (q (q (q (w 0x1dc36f8dac8067 0x230c66180a51302 0x5f4416850502d2 0x267431a85170066) (w 0x88c47489f5140e 0x22fc522870f0abe 0x22dc23f84891162 0x22bc27986ef0132)) (q (w 0x44442680311ffe 0xce050802f1172 0x2860198507118d 0x2c9c62083410569) (w 0x20b465d83011186 0x1b9445882f501ba 0x1bb45aa8168814b 0xd1418e84e10a06))) (q (q (w 0x21bc6208333067a 0xcc463814d0062 0x20b406d82b28223 0x2947ff88af0222) (w 0x22fc23688c3164e 0xcc46380991162 0x22e4050884d02f2 0x2312017c031005e)) (q (w 0xbe017803380a6 0x3e9204cc7150061 0x6942f740a1889e 0x3942c7859106fa) (w 0x1af409f82b0814b 0x36e01788b50346 0x22e406d85ad111d 0x16fc0058517005e))))) (q (q (q (q (w 0x4463f18c8e81b7 0x18dc0518cb90425 0xdfc22383cc827f 0x22f465f8600829b) (w 0x22fc3348e63195a 0xf4a0b4c6030aea 0x107448687af095e 0x3ffc4578d6b066e)) (q (w 0xdfc17881690eee 0x1a6423a847306fa 0xc3c183848d0922 0x2ab401886ef0e1e) (w 0xa7c2ba88b1117e 0x14c462884d1bda 0x22d47a8802f116a 0xdc0b84169805e))) (q (q (w 0x3dfc06f88ae82ef 0x105401788b5117e 0x231c27e84ed0716 0x27ca06fc84d02d2) (w 0x22fc06780210086 0x3352010c02f116a 0xac0d6847306fe 0x171c24684910087)) (q (w 0x7045d8416981ca 0x62608482d3058a 0x348404e89b916a5 0x1f2418881fd14c2) (w 0x38c0c48a211d12 0x23a45b8871f03b6 0x22fc0b48fff115e 0x88c0a485751162)))) (q (q (q (w 0xc452286ef0e1e 0x231407a802f116a 0x231c1c5841500a6 0x37c28084ff09de) (w 0x27601788b50aa2 0x143c01c84090a51 0x1a745b4826081bf 0x281c6f7848b0cfa)) (q (w 0x76c47480d50312 0x88c45f8fff115e 0x22d42af8a45142e 0x88c2af8169005e) (w 0x22c445f8a17148a 0x143c0a488b50aea 0x27445c8707005e 0x8740b440d58062))) (q (q (w 0x22f431b8fa51b7e 0x113c2ba88b1117e 0x19a43bb80991192 0x22d404e88b9118a) (w 0x3ac3f34189805e 0x2d6c64784750092 0xdfc26f814d0922 0x47c06d4193889e)) (q (w 0x16f40df8a23115e 0x3c431a87190b66 0x15c41d886df0326 0x14c3bb81890b36) (w 0x22c4334844f0aaa 0x22dc04e88b90aea 0x232401788b5020e 0x14241c584150132)))))) (q (q (q (q (q (w 0x36e06a88c709ea 0x354083888f116d 0xbc45a85550a2e 0x55c03b809d1172) (w 0x14241c580db1186 0x41c45b88c709ea 0xbc45a88c501aa 0x27ca078c09d1172)) (q (w 0x47c0784189922a 0x31640c48a51115e 0xe2c20a88b1117e 0x22dc46384f50a12) (w 0x22d42aa80d5020e 0x232404e88b9005e 0x288c45740f18132 0x11bc1cf85a10562))) (q (q (w 0x1c6407884df029a 0x23140ab85550a2e 0x264464809d1172 0x36c46180c5117a) (w 0x231c27a85090716 0x22d406a8107116e 0x154c04540f1805e 0x105401788b5117e)) (q (w 0x24c079408b888e 0x10fc228882d0a92 0x230c0ab863501e2 0xe2c08388b701b6) (w 0x35446384f50a12 0x22d404e88b9118a 0x2c342d140f1805e 0x22c38d86930d2a)))) (q (q (q (w 0x27ca045c02f116a 0x105445f83a901ca 0x22d427a85090716 0x11c0c440f3805e) (w 0x5341e985a918b2 0x3c4045855501e6 0x22c445f88c502ae 0x22f420a809d1172)) (q (w 0xe2c06d88c3018a 0x22dc46384f50a12 0xbc45a80d5020e 0x22e02980991192) (w 0x2924248855f0085 0x3a45458703043e 0x22c445f808b109a 0x22d404e88b90aea))) (q (q (w 0x10e04c88c9005e 0x22c445f83fb1645 0x22d404e88b90086 0x32fa045c84d005e) (w 0xa3c80a80770762 0x78469c88050372 0x41c45b84d1052e 0x10c01082b90d8e)) (q (w 0x27445c88c50abe 0x264464802f116a 0x22c27a85090716 0x8602980d5118e) (w 0x99a021ca99051d 0x1ec40884077873e 0x22d4304889e8117 0x8445d85cf005e))))) (q (q (q (q (w 0x13c02682c2813b 0x3ffc5108267115e 0x22c40d5879b1612 0xbc45a80211176) (w 0x1a6466e80e5004e 0x22642bf85850d36 0x22ec2e7802f116a 0x29ca04ec09d0042)) (q (w 0x22fc0a98c59122a 0x181c01788b51162 0x2d6c02480211176 0x173c44c844f079a) (w 0x35601780211176 0x1a6420f8adb19b9 0x22c42c18e990d26 0x8445d8899093e))) (q (q (w 0x2e7a06dc02f116a 0x35406d85790046 0x113c5ad83cd0092 0x181446385011172) (w 0x22d444c88b1013a 0x8445d85cf005e 0x3222018c0330062 0x12441f18027054e)) (q (w 0x18443098763186a 0x291450b855f1eae 0x22fc4638053118a 0x8445d88991162) (w 0x1d6a019c02f116a 0x5343ca83d50092 0x11d45e681ab181a 0x28cc111809d804e)))) (q (q (q (w 0x30d451d855f0ec6 0x35647b87070922 0x36e0178afd1169 0x157c248809d1465) (w 0x8843838c351476 0x35406d889f0ec6 0x22ec44c88b11eae 0xbc45a80310042)) (q (w 0x27604c88c90066 0x15b401788990b05 0x22f401088bb0b8a 0x36e04e88c50016) (w 0x180c38986b70085 0x22d444c82b91f56 0xc44618749005e 0x22ec2e280330d82))) (q (q (w 0x231400588bd0042 0x69404c88c9013a 0xbc55088b48063 0xbc44c80db0062) (w 0x452018c0211176 0x8445d8f570b8a 0xc427f88b88067 0x39420a819a8133)) (q (w 0x231c1c586110af2 0x13bc44f87630922 0x22c445f80990a02 0x22ec0178899116a) (w 0xcc01888b90042 0x23147ab87ee8063 0xbc010803100a6 0xc407c884c8063)))))))) (q (q (q (q (q (q (q (w 0xbc45a80211176 0x27cc20a816a8043 0x82017c4fd09da 0x2c6c4a5403184c6) (w 0x14e02780668067 0x219a04cc2e30041 0x210c7698abb0a02 0x140405b8592813b)) (q (w 0x3ba4654803903d6 0x24c13d80af201e 0x274c04e80af88b2 0xadc15a84f90aa2) (w 0x1460878050816f 0x25a205bc099016d 0x336a05bc0b70132 0x262c06dc8430b9e))) (q (q (w 0x36a074c27d04f6 0x59c4c5842d1952 0x31b446581011786 0x3f402040db8762) (w 0x1844908dc10a02 0x1a9c35c84870df6 0x17740f981ed0d6a 0x40c06d84b90982)) (q (w 0xccc15f89c3037e 0xa1c3a78b4706d2 0x274c1f28575072e 0xec407486df0aa2) (w 0x14d41c280211146 0x2dc27c887d1272 0x72c1a284a28083 0xe1407480410cba)))) (q (q (q (w 0x2dc27c89390042 0x5bc08b81468083 0xc645a380971a16 0xfbc3a78369069e) (w 0x9ec04e40618a6a 0x15444e9887d00c2 0x25e27c80211146 0xafc0e2841513e5)) (q (w 0x1044ba80970666 0x24e4072897f050e 0x3f52020c09909f2 0x375442b8dd90b76) (w 0x12fc08285011266 0x14b42b68123056e 0x174427c8b85127a 0x20da04bc2870082))) (q (q (w 0x9ec49b8b1f1c42 0xccc030825b04fa 0x2e1449e80971386 0x62c02084f91106) (w 0x3fa430a40978b36 0x25c0328255074a 0x1042e884f90e9e 0x3de45778836812f)) (q (w 0x27613e827b126e 0x1c7439084d70a4d 0x2d7c69087ff048e 0x288c4e18b7114a2) (w 0x24a404e80610666 0x10542a882b7097e 0x62c02085d11106 0x1d3c471893d06b6))))) (q (q (q (q (w 0x25c04789310dbe 0x16ec3af409d89f2 0x29441d787e30432 0xa1c15b84bf16e2) (w 0x16e437e8f58816f 0x77c4fd8361064e 0x1d3c030827d03e2 0xec436f818b07ca)) (q (w 0xccc05b809c80c3 0x24c4047835b00c2 0x15d44418415012e 0xad2030c02109f2) (w 0x3e52047c18b015e 0x23c7bc88371576 0xadc030892f0dca 0x20f2030c04109f2))) (q (q (w 0xbc726809785ea 0x23c0a780e50aa2 0x1b9427c82b70cd2 0xbe03080e50082) (w 0x27643282f51081 0x115c30e80510569 0x272028c6c70e9e 0x14040178051011e)) (q (w 0x10437284f9056e 0x3c1cc8b5c805f 0xbe1f284f9005e 0x76a028c38511ed) (w 0xa1c155805112c6 0x18420a802f01ca 0x8b4327835280c3 0x1842df8961180e)))) (q (q (q (w 0xbe020874f005e 0x106467800b1ce1 0x2022030c4ed1abd 0x5c1be83850636) (w 0x13b424880110036 0x39454f8301034a 0x13f4030802f1356 0x5aa030c4f9005e)) (q (w 0x13f4030802f09da 0x23e07f8020805f 0x3044a5402f805e 0x146028897c813b) (w 0x1082057c33702b9 0x2de48686410a4a 0x8d406dc1b10041 0x1b34708802081d3))) (q (q (w 0x178c01040f18ae2 0x3f64038c5681e7 0x82087c1cf0041 0x1d6a088c537044e) (w 0x2b7208ac1050212 0x4545368e17008e 0x53679d87950f3e 0x54e19b81371fe9)) (q (w 0x55e49e899f129d 0x23bc47580f511d9 0x5be143814c82bb 0x28140368b5f035d) (w 0x23b20c4c135025e 0x820c9c02f1efe 0x2d54346419b9c02 0x6ae2ee80208347)))))) (q (q (q (q (q (w 0x820d7c1d10041 0x72c01041b18366 0x7064fd80208367 0x1c420e5c2d70041) (w 0x10a434741cf861a 0x33e4326805f1682 0x29d20e8c5d50e8a 0x76e2a390090d66)) (q (w 0x2b5c2388d571b85 0x1cac37f888b1682 0x1d1432686d90692 0x6fc56741df8356) (w 0x4342d985b5073e 0xb141cf823083c3 0x78421c833315ee 0x7b636c864d021a))) (q (q (w 0x243a0f8c2e91829 0x9dc11a421d8a92 0x1d144d283688447 0x8a621189bc844f) (w 0x2e9a116c3c11d65 0x174c4ba42318c16 0x734010423d8b92 0x184450a8a34839b)) (q (w 0x98e1bb82b084c3 0x406a13bc8d90022 0x1cca146c8ed005a 0x8942c984b70b56) (w 0xdf428b88ff13ca 0x12442aa804508de 0x171c30181a5091a 0x23c404780e5155a)))) (q (q (q (w 0x113c25f86df0942 0x23ac2e981e711da 0x87c65e8168808b 0x171c3818a731716) (w 0x4c2112c4bf01ca 0x1fb44f984af17ca 0x339c65e847506fe 0x174c5c5848d0922)) (q (w 0x4740dc88248563 0xe7c80a84b9051e 0xa7c067812b07a6 0x6e42a783d48373) (w 0x77415881b98256 0x155428b8225052e 0x12fc2ad817910a2 0x79c476844f11ea))) (q (q (w 0x3940dc41dd8ba6 0x23c1e184ba8373 0x12344f9846f00d2 0x157c311800d0372) (w 0x2e142aa88ff0a2e 0x21dc2ad81791c0a 0x79c47686df11ea 0x23cc02288fd11d6)) (q (w 0x23ac2e9844f03ba 0x3647d855109a2 0x27a2022ca5113e5 0xef44eb41b98bc6) (w 0x10241cc847f0986 0x203a0eec6db0a6e 0xb3c6a1880d148a 0x300c1bd85910c06))))) (q (q (q (q (w 0xb3c70381dc844b 0x3ca20eec375033e 0x7760ee82250d9a 0x8967bf802f1049) (w 0x77616780f303b9 0x130c16787570995 0x7760ee839d0736 0x194c2b4835f0a21)) (q (w 0x125465b853b006a 0x1d5c2048375040a 0x7d2102c225059e 0x8403a827d0bc6) (w 0x300c10284630736 0xb3c2048375033e 0xa5e0fa8020840b 0x300c6fa868100ea))) (q (q (w 0x10241cd8375033e 0xe6c07982cf08c6 0xb3a159c409059e 0x1e440bf42b581e6) (w 0x27d40a981330573 0x18d40868ae70136 0x2094143806300ea 0xb5c07f81f50d1e)) (q (w 0x300c401802104fa 0x1d5c2a88375033e 0x89440682b5059e 0x81440781dd1046) (w 0x1d6204839b0566 0x17843618a190731 0x202c07a88a3059e 0xdd40ee882300ea)))) (q (q (q (w 0xb3a03ac075073a 0xf947f641dd84fa 0xb3c0ee839b1f32 0x209c51a86030416) (w 0x1d34404837d06ea 0x841ba88a7059e 0x229c411839d1946 0x6ac30c41dd86ea)) (q (w 0x3014415874d0502 0xdf416781dd0736 0xdd4453807510aa 0xf420eec3751ed2) (w 0xe7c41580211a7a 0xdec16785b9180a 0xdd40cf8c0306fa 0x1b7c0d5807510aa))) (q (q (w 0xdd47b48823059e 0x740f980a683eb 0x3e6416780ff0b9a 0xdf4602882b0736) (w 0x1354010807510aa 0x30141f2882b04fe 0x82c167839b1f32 0x2fc4301802106ea)) (q (w 0x209c1be807510aa 0x7747b481f51012 0x1d4c53141dd86ea 0x8416785e703eb) (w 0x208c0ee88a3073a 0x179c01041dd86ea 0x203c7b98824840b 0x224c73b85dd1206))))))) (q (q (q (q (q (q (w 0x2cc03183d1074a 0xdd40cf837b030e 0x3e64167802104fa 0xdf4602882b081a) (w 0xf94527807510aa 0x67e0ee849f0736 0x2cbc105c5c5104d 0x82a159c5bf1012)) (q (w 0x2e0cf88090016 0x847b98fa910ed 0xacc00589211ece 0xdd40ee819f0b7e) (w 0x2032005c07510aa 0xdec6018d43148a 0xdd46fa8603059e 0xa7a0cfc5bf0016))) (q (q (w 0x16440eec49101ca 0x67c4058a450c06 0x16fc6a1880d06fa 0xb3c1bd8c030016) (w 0x15d42e58b42833f 0x41241ba819f0016 0xc04021419f86ea 0x10e0d08aa11566)) (q (w 0x82e4538ed90041 0x2c601837b059e 0x77402142b386ea 0x300c1be880b0566) (w 0x11aa021c3750016 0xb3c18087450692 0x37400e871103bb 0x29144558c051056)))) (q (q (q (w 0x1d442a819f0c06 0x1c42159c37506fa 0x180c159828f0602 0x10c06786cd0342) (w 0x68660183750016 0x684147c0f31be9 0xdd40058043059e 0x2914301828e8343)) (q (w 0xb3c57081dd101e 0xdd40218c051056 0x741be819f0016 0x23c03a88550b9a) (w 0xdec167820b0342 0x2e00583751806 0x747fe80dd0311 0x3fc283836b1006))) (q (q (w 0x89442a82d7104a 0x10e0108883101a 0x3da41c280d512f9 0x8407f82e31242) (w 0x20241b581590086 0x89442a800b16ba 0x2e144114043901a 0x10c455810700eb)) (q (w 0xa5444140d5901a 0x203402188ab01aa 0x248401680748087 0x209203ac80d0132) (w 0x155c0c4851704ee 0xfb41b5880301ba 0x740bc83e707e6 0x89442a8043011e))))) (q (q (q (q (w 0xb44118075101e 0x3564068507101a 0x209207fc5071019 0xe94255810d05b2) (w 0x2c0f288230a3e 0x233c0208075101e 0xf9c1f683f301aa 0x203411288550086)) (q (w 0x10407d8a5e8083 0xfb406a88cf01fe 0x10602183e707e6 0xb3c30e89350b2d) (w 0x26aa03ac00b06f6 0x209414389fd0aca 0x4004081811f19f6 0xfb41f3880d07e6))) (q (q (w 0x202c40180e50086 0x14440440d58082 0x1a84371882500ea 0xde41bb80d5097a) (w 0xf9c40683f32002 0x202c072804307da 0x1b942a8804109a2 0x840dc880880eb)) (q (w 0x2c1bd82cf0ba2 0x215203ac80d00ea 0x17c44068075044a 0x10c1f683e707e6) (w 0x35608385fc80eb 0x10a07dc107049d 0xa7417f40438032 0x566316831e81ff)))) (q (q (q (w 0x238a0cfc5390439 0x118405341a18db2 0x6e61988c2a814f 0x192a0eac65103a9) (w 0x17cc65641dd8bea 0x2e61b880b883cb 0x1fca105c5f31849 0x15141e3421d8b86)) (q (w 0x2de1d580b6844b 0xb72127c3650835 0x15b439140e381c6 0xa3e1b8835084ef) (w 0x82137c26f0041 0x9cc010427184e2 0x9ee13d802084e7 0x8213ec27d0041))) (q (q (w 0x9fc01042958bb2 0x996132802084ff 0x82039c0730041 0x7cc010407180e2) (w 0x6d60da802083e7 0x820f1c1e30041 0x7ac01041ef83de 0x2d62fa80b48043)) (q (w 0x165203ac075011d 0x203a0d8c29f0362 0x7ae5228301044e 0x69406d86031d2a) (w 0x6c403a85950b1e 0xb3c13e837b0016 0xa760d285c6844f 0x180c31081eb0e21)))))) (q (q (q (q (q (w 0x9f40c1829d0b26 0x6c41678ded003a 0x7ae03a837b0016 0x27f414ec1cb1049) (w 0x1b340c18226853f 0x2c0d881cf003a 0x7ac40587750c06 0xad41f983ed06f6)) (q (w 0x190c54d41b180ea 0x11ec6508338839f 0xa8c3d5869f0f9a 0x1fa44ce8a17060a) (w 0x7ae37781cf18ae 0x89e07986cd0b29 0x1d8c55982a714e5 0x39455642a3870a))) (q (q (w 0x6c40ce85930c06 0x1d416780f30016 0xad62e888088567 0x193459783770b65) (w 0xb16407837b059e 0x3942e3857d0921 0x202415a805085af 0x26449042b38566)) (q (w 0x8140fa42b38566 0x7d616782b31016 0xdac3f68b5f0539 0x321c1e942059006) (w 0xa9c4c482050882 0x174409a8133140a 0x6a40fa892100ea 0x12bc4c4849885b3)))) (q (q (q (w 0x200c1b580d3054e 0x411413142a780ea 0x203a131c105104a 0x12bc62c82dd97c6) (w 0x200c1b5851704c6 0xc042ab82cf04fa 0x26241024263825e 0xa9c0978c4b04c6)) (q (w 0x74159880b08fe 0xb640d480750b9a 0x12bc1028132854f 0x8163f680e101a6) (w 0xb66167851b05b9 0x816401836b0409 0xb6410282630269 0x11042ab8e950602))) (q (q (w 0x11fc50282a70ab6 0x173400e82b31016 0x816167827d00ea 0x2024113819d0361) (w 0x2c1678205033b 0x6c6159880b06f6 0xdec005819d059d 0x7aa0cec2b31016)) (q (w 0x218c130856d0fae 0x11c18287b30dde 0x29b4483823f1e1a 0x4a40e588251386) (w 0x69c0d4880306d6 0x248415a8075053e 0x6740d8857503ea 0x203c0a989f4808f))))) (q (q (q (q (w 0xc143d78be3048e 0x241c5af87670602 0x200c1b58109020a 0x20ac14085cd003a) (w 0x69c0d482cf02fa 0x11c09881b1053e 0x11e14e8075033a 0x6ac36f8a170589)) (q (w 0x16220f5c2cf00ea 0x69c0f58827177a 0x384401836b145e 0x4940e5882501a6) (w 0x1d40ce81b1008e 0x232c7cf85b8833b 0x162441381ab0dbe 0xc2c18284f30a0a))) (q (q (w 0x209453681bf033a 0x38406981250396 0x200c1b581b1008e 0xacc405837b059e) (w 0x11e03a85cd003a 0x67627d86cb00e9 0xacc405804710aa 0xd046f98824808f)) (q (w 0x6c602388230666 0x7ae180827d06d1 0x740c182cf15c2 0x7d603a81b10b9a) (w 0x740c181eb059d 0x7603a81b10b9a 0x37cc2c48fc914d9 0x8840e58825021a)))) (q (q (q (w 0x1c3c38886950de6 0x384069801d1d2a 0x1d4401836b03ea 0xb3c3a280471046) (w 0x42c4e0813a803b 0xce43e682190f56 0x18cc37780e10826 0x3b1a0d8c51f133a)) (q (w 0x27b40d889fd0f4a 0x203c28f899d0c66 0x208c0ce8855003a 0xdac4018075008e) (w 0x6a4209829c80eb 0x2c16782271012 0x208c00e880f06f6 0x6940ce8855008e))) (q (q (w 0xacc405400b80ea 0x76047800b8016 0x1d61a480ed2071 0x87423b89571041) (w 0x3b645483a509d2 0x13c1d2805b1a41 0x4c401182ac833b 0x2243fb402381c2)) (q (w 0x36c14b41a9967e 0x7d614c81b184e6 0x1fdc0d4805d00aa 0x229c1a681cd167e) (w 0x47c45381f4840b 0x2bf4180823483eb 0x164c49d837d0072 0xa6413986211726))))))))) (q (q (q (q (q (q (q (q (w 0x293c0fa811f0042 0x3ffc2b885b50866 0x2cfc3fb81a90dc2 0x3af20d4c8a7069a) (w 0x40dc3ad41f581c6 0x1cc059421d829e 0x6a203fc07f04e2 0x164a0d4c10f040a)) (q (w 0x3db2102c61f0722 0x3cc34842618396 0x3ee2131c27d0eae 0x187c1314281821a) (w 0x1f7c0de426388ba 0x1f7c2218cce853b 0x1a4257876b0fda 0x99463f429f80da))) (q (q (w 0x2b0c2cf8a6c854f 0x562159c699021a 0x56624f8ff7005a 0x27b415580270359) (w 0x1e5c3d583050512 0x1240268130856b 0xb1632d8afe8093 0xa542b881b515b1)) (q (w 0xac01489fc85b3 0xb763d58b188053 0xb8e30284931c12 0x39aa172c3050f01) (w 0xa5404442f19ae6 0x18048194089821e 0x2c1438e89d113d6 0x1f4217fc6ef0ada)))) (q (q (q (w 0x9ec1b44307970a 0xc462148fd8861f 0x222c573877310b5 0x1dca18cc2870db6) (w 0xc64047431b8db6 0x10a18cc95d1f62 0x1662021c00f002a 0x1640b9431d870e)) (q (w 0x4743808321028e 0x2fb41a4831b0796 0x1b6c009804313c2 0x40c5f680748087) (w 0x1d60bc8fc280b3 0xc7e0d581b31da9 0x720d0c1a106cd 0xc8600880170036))) (q (q (w 0x23ca193c4fd09da 0x3dfc475432b9efe 0x3e40b44331805e 0x214407cc7030612) (w 0x188413986908673 0xed4473427381e6 0x3b219ec6db0a6e 0x322c49483d30522)) (q (w 0x15b42e583a51096 0x196c137821481db 0x1cb439783690e02 0x85406d8aa88523) (w 0x1a8c380816b0cb6 0x19ac39682cb0e5e 0x10cc19e42cb8ae2 0x11fc26189d70e5e))))) (q (q (q (q (w 0x14c40b5433d8a6e 0x5c00543418cfe 0x23c2008c0110036 0x217200bc8eb14fe) (w 0x88a00dc85714fe 0xdf401c8a090602 0x3cc06d86210b26 0x5e47580e5002e)) (q (w 0xd439686ff0021 0x217a008c6db0a6e 0x1dc201ac97715d2 0x115c1904347831e) (w 0x9f42388ad7069f 0xd463268bd90356 0x16dc2758b110641 0xd6e261818b06a7))) (q (q (w 0x2b21a9c4c306a5 0x6ac32881b303aa 0x2b613e83470ae2 0x96c05884070151) (w 0x2a631a8d8d13be 0x1b1c31580db0b21 0x23bc00688f883ab 0x79c476400d8dca)) (q (w 0x47c1fa425b91d6 0x23021afc54b06aa 0xa424843618436 0x1e52075c0eb06cb) (w 0x269210ecf3b043a 0x19ac25c8f03036e 0x12da1b3c54b0db6 0x1cbc35a8d4b195e)))) (q (q (q (w 0x3c621b5c6db0e5a 0x1bc28b8103188a 0x48a1b8c5150156 0x18ec24843758d26) (w 0xb821bbc5c7155a 0x1a5c34d83b9197a 0x52c4c482ab055e 0x32f20a5c9a119e2)) (q (w 0x10bc19342e19716 0xdee049832086f3 0x6400780150039 0x40e40e68f4c801f) (w 0x1d0c1aa811f1bf2 0x90c0e340158a6e 0x360e5800c8033 0x2fb425c834902ed))) (q (q (w 0xfac0818b850e2a 0x12fc2ff83fb0aca 0x257208fcd7b056e 0x39408f4177970a) (w 0x23c14389ab153e 0x1b94268800d02ee 0x5de1588a46823f 0x2e2c2208beb0aa9)) (q (w 0xa8c6c580e502d2 0xa1c15b84bf0bfe 0xe2e17089f2839b 0x25544ac82c7029e) (w 0x5ba0e6c08f039a 0x23c072836586ca 0x12fc0e689730942 0x35ec08f800d056e)))))) (q (q (q (q (q (w 0xd242a5836a823f 0x1b941cac4d1039b 0x23f208fc11f0e8a 0x1c544f2873906be) (w 0xb840b443978e8e 0x33c447c814b0616 0x1d1c1af80e514fe 0x72c479414b8e6a)) (q (w 0x23c1cb814b05c3 0xadc25f821c8297 0x144075c0eb043b 0xe5e017808f05aa) (w 0x1cb41b487010381 0x1ae0358b288383 0xfac1ccc3490381 0xb6c4d580e50602))) (q (q (w 0xe5c047874705b7 0x3c29b86db0296 0x6a0a5c11f1af6 0xd0c008834704c6) (w 0x1d1c1c98ded002e 0x14dc368820304fa 0x47c0a58379001e 0x26ac1808d768023)) (q (w 0x47c0a5827d0022 0xa6c5ad4011811e 0x97442b40178052 0xd9a00dc93b1202) (w 0x12da08fc6db1b4e 0x2cc399903b0d6a 0x11c039807d0152 0xd2406b811f023a)))) (q (q (q (w 0x20dc13d818d18b6 0x23ac5c2801b06e2 0x24dc22784d10396 0x24b436d87150dca) (w 0x6e00889310b96 0x1b9400d87450729 0x1d1c1af401b811e 0x40d4589887a808f)) (q (w 0x70431a83b90602 0x3a741a48d190dda 0xa1c5748857031e 0x1b6c49b804711d6) (w 0x14dc3a389011106 0x11e19885cb1276 0x23ac574838310ad 0x1b6c38a8047002a))) (q (q (w 0x6c198893b1262 0x5da008c08f0022 0x14410e4015928a 0x72c12d801701ca) (w 0x35ec0f3893f1292 0x2b1c126401b8022 0x6e008801b0cd2 0x296412f812b03ed)) (q (w 0x1dac3dd836d0472 0x1bc10880690a32 0xf4c0128e35114a 0x2404227843b1c52) (w 0x962e583a5125a 0x1d14023cfe91f5d 0xe942e58025126e 0x4400d89311256))))) (q (q (q (q (w 0xe943a380468037 0x195c03280f50b96 0x552008c0110036 0x10ec71483d3142a) (w 0x23a00dc3a5089e 0x157409740118022 0x11e15b84bf004b 0x192054c37711f9)) (q (w 0xdd443d406581ea 0x47e1438d8b0e1e 0x27f4172830b000d 0x1014232414b920e) (w 0x2040598965046a 0x5de00f845482ab 0x12fc00b844f1dcd 0x2fb425b41c1856e))) (q (q (w 0x3664247839f08de 0x113c4b5873105aa 0x8e65c2898c8407 0xb5410185750439) (w 0x1c542e98017170a 0x134400680110db2 0x5ba101c2390dca 0x166c2e984a1002e)) (q (w 0x87615b84bf0022 0xb4455b8b7902dd 0xa1c2cd82a30473 0x8e212ec2b7097e) (w 0x166c10e825d0ba2 0xadc25f82870022 0x5ba101c203001a 0x257425084d102ee)))) (q (q (q (w 0x12fc1018959060e 0x3c372800d056e 0x5320bbc0110b36 0x2ab424886050052) (w 0x20e20a6c28701ca 0x145c5e58a7104f6 0xfec1a488ad172a 0x1cec53281cb11da)) (q (w 0x24fc4a48905128a 0x1b6400781070822 0x2522083c1770022 0x53615b84bf029a) (w 0x5dc083800d158e 0xc82006c0110b36 0x19343a2836303b6 0x1bb428b8a74820f))) (q (q (w 0x41c208870b0aaa 0x2b5c791843f0c06 0x6ac0ef84710d12 0x3413e87450c9a) (w 0xc9a006c011001e 0xd241654177912a 0x23c42b882952012 0x5dc47e8f6d02ca)) (q (w 0xd4436c88f901ca 0x1940e585370e8e 0x15a0b2c011001a 0x1d7c22187a111a2) (w 0x16ec23a8bd7144e 0xa1c398896b091e 0x15d407540579306 0xb544c6814f00ae))))))) (q (q (q (q (q (q (w 0x59401782db00af 0x1d1c1a88537097e 0x3c0e5859b0db2 0x36008800d00ca) (w 0x41a032c6d918a9 0x1d1432681ab15ae 0x47461140eb84fa 0x41e1db81af00e2)) (q (w 0xe82006c00d011d 0xe9c033416584e2 0x28146f58a0c82ef 0x2cc2018464835f) (w 0x1f40398a0f03b7 0x20dc13d818d08aa 0x3c37284d106e2 0x24ec2e688570022))) (q (q (w 0x174c006892d170a 0x3c320c6c00d126e 0x39fc34a870f1b06 0x34c536823f1a42) (w 0x37cc49d81df81c2 0x24ac7fb820f021a 0x1c540e588eb031a 0x240449980110b36)) (q (w 0x44075818d801a 0x6ac007856e8407 0x3f1a10ec011031a 0x3840698a6d1f42) (w 0x83c0868df30a2e 0x874475828703da 0x24042cd82031256 0x440c681ab001a)))) (q (q (q (w 0x80e0068fac831b 0x87600683310319 0xd2468c82c50521 0x3c29b8747031e) (w 0x215c0c680110db2 0x24ec10188eb15d2 0xb2a11cc00d043a 0x24bc12ec67f052a)) (q (w 0x12ac28b82e30e8e 0x29b411f8d21009e 0x43419980e101a6 0x8e44958df3041e) (w 0x80c475821d1276 0x4436c859b0e2a 0x24dc0c689011266 0x319452d4203801a))) (q (q (w 0x14fc4ea89a300ca 0x2f640d5864d0db2 0x63410180658e86 0x962008c00f0022) (w 0x6cc1ab809104ca 0x44135418d8cb6 0xd845da400d801a 0x1d8423c87ae8023)) (q (w 0x23f2101ccf101b2 0x27c3d7421d86aa 0x12ec081807a813f 0x3423f86db06d6) (w 0x1c403982ce80f7 0x10bc27883208473 0x1bb438742598a06 0x99639d888c84c7))))) (q (q (q (q (w 0x9bc01883490cc5 0x61c1284031801e 0xf4c02a806f108a 0x113c1cf80370776) (w 0x21a202acd7b12ba 0x40c67d826b85f6 0x11fc4ae80550982 0x1b6c0188265001a)) (q (w 0xdc1a48a828063 0x214202ac3bb00ba 0x3f9c414426f8b9a 0x61c1378ae910b6) (w 0x17402a834902e2 0x35ec1cf80370776 0x9c617d800c80ab 0x113c1718011023d))) (q (q (w 0x29b442d88610386 0x9bc57480351386 0x154260810304e2 0x3423f87150062) (w 0x1b6c13284bf1af6 0xdc41783ba8063 0x173417d886480ab 0x994018811f931a)) (q (w 0x32413a4031801a 0xcfc21986bf0982 0x1cec5ca8a250ae6 0x1b6c37c82bb0d92) (w 0xc52064c00f08fe 0x2114132c27b0472 0x2dcc02081030156 0x1061a4818301ae)))) (q (q (q (w 0x514020846d10d1 0x32423f86db12ba 0x20c2020c00d0062 0xb3c08180ab04ca) (w 0x5140c180d716e6 0x1c54477826f13ca 0x9d6006847f0db6 0xe7c1e9812914b1)) (q (w 0x11fc36d81030982 0x28ba14dc44f001a 0x270c077801107d2 0x5c22782870e2a) (w 0xa6e6bd85ff0536 0x1d8423c8d8b0f5d 0x714171814b01a6 0x7c4e18a6d047e))) (q (q (w 0x35c5b982cf0206 0x25544a9885b1d06 0x2ba41a481450536 0x1c540208275050e) (w 0xc425f847f0db6 0x9944204041801a 0x2dcc16781030156 0x60c06b8349028a)) (q (w 0x25644c685cd10ca 0x32423f86db0082 0x2792018c00d0062 0x130c3a3836b00f6) (w 0x72c00687150062 0x33ec4344031811e 0x1ee0be8d228083 0x2dc45118a510381)))))) (q (q (q (q (q (w 0x51639d81a08193 0x23f413a82fb04dd 0x6860068031028a 0x2f043dc90511419) (w 0x91c0ee87ab0846 0x181462f8e090cde 0x103c3ba41c5889e 0x6fc2b341dd852a)) (q (w 0x40c4e18a6d0666 0x1b6c32c83b10982 0x9aa132c00d08fe 0x994006814508da) (w 0x2ac12f426b8062 0xad443d87b90212 0x18d4339823b0022 0x344399860d0c0a))) (q (q (w 0xccc22782870e2a 0x77442e40d18192 0xee40b581c504e2 0x34435986ed0dfe) (w 0x342ff86db0e2a 0x1734018859b04ca 0x684132811f04d6 0x340188145097e)) (q (w 0x2ba417d885a8213 0x424477895d04ca 0x4260068031028a 0xd3457482fb16ed) (w 0x15c48048f6d028a 0xc40848c070b7e 0xfe40ad4109801a 0xc9c47e84fb10a2)))) (q (q (q (w 0xc423f84c305f2 0xd0208fc00d0212 0x270c199874709ee 0x17940818031023e) (w 0x23c0e5800d0212 0x10c02c80408063 0x1063a2800d0e2a 0xeec0b98013028d)) (q (w 0x1fa009c0370962 0x744148e7308c2 0x40c08e81170156 0x10450880130982) (w 0xf2c39683210dda 0xd245b6831b039a 0x1d14006825908fe 0xc436d8c3b040e))) (q (q (w 0xc412c8319001e 0x2d7c5364013801a 0xc40758012806f 0x58419e4013811e) (w 0x10400781108083 0x4c3a185e506a6 0x4e00686db0062 0x4a018c0ef05b9)) (q (w 0x43c6b440138a96 0x10e62b8a0c8083 0x1e642578ecb171d 0x38c2908c5907e2) (w 0xf24119405980d2 0x241a03fc5590882 0x2c2071c9fd0696 0x312c80940b186f6))))) (q (q (q (q (w 0x28140728013130e 0x1cd44f3816e81d7 0x32ec1cf80591826 0x33c424f85170972) (w 0x1b44d88103140a 0x1fa02cc0e5026a 0x1a407580590c5e 0x394502813500da)) (q (w 0x111402340598026 0x72c475849b05ee 0x24044998a0518b2 0x16602c8013127a) (w 0x1fe0c08d590161 0x154437284d100b1 0x2c63a6866c80b3 0xc8202cc0590aad))) (q (q (w 0x356403f80eb88b6 0x91c390407f84fe 0x87c0b44109866e 0x157c2e3870314e6) (w 0x39400987351d5a 0x29cc18e411199e2 0x36667880d90922 0x2a7c08fc14f043e)) (q (w 0x44607281111356 0xcd40a2c6370191 0x1c640a241479e96 0x19cc5c8817a828b) (w 0x273a0a2c147028a 0x2c403f80210372 0x2c6007827b09ea 0xf54036812b0295)))) (q (q (q (w 0x2bc4ff8a150c22 0x1bbc5228479026e 0x51449b80b11276 0x240449985530a36) (w 0x5f441b81cb11d6 0x4c49e855f02ea 0x1a2c0f9807e828b 0x14ac301863509a6)) (q (w 0x2c449d8a4513d6 0x155421f844f126e 0x72c475855f028a 0x24040be883704f6) (w 0x4c088893d1266 0x3eca088c05902ea 0x516088805902f2 0x37544d5811f156d))) (q (q (w 0x47e0888145050e 0x44408f817910ad 0xe42c9405980b2 0xe631080db0446) (w 0x3db47b28f2d11f9 0x1c1c0544111923a 0x1642df891d0222 0x362054c1cb01ca)) (q (w 0x87c07280d9829e 0x2a44d58287156e 0x446796893a8153 0x33c0a1411f926e) (w 0x6940da89fd0016 0x165401e80de8017 0x1a7c23787d90016 0x1aa421284d1032e)))))))) (q (q (q (q (q (w 0x60c10a89cf05ce 0x4dc0578aff0072 0x1b9408f87070dde 0xc7c009893d1266) (w 0x24c436f89370ae2 0x442005c00f050e 0x23ac00588571b02 0x174449b89311f5a)) (q (w 0x24f449285d30b96 0x4c02c85bf0152 0x7c4141400b8aa2 0x1663c983e2807b) (w 0x2a61558f170559 0x1fa06fcbe50225 0x15240f4407f8302 0x175430e80a48223))) (q (q (w 0x17ac47d411f8ae2 0x5160e98f368287 0x241c172830b13fd 0xe8c1d4883282b7) (w 0x60c1a2836882c3 0x5ce015838e82d7 0x5e448f897f0311 0x2e144c9418181ba)) (q (w 0x34fc16c801c8343 0x34fa0dac47f0dbe 0x38415641b98dbe 0x119a0b9c38f02e6) (w 0x8d4102842d0102 0x188406d82730d12 0x736079827d064a 0x74e03180a71da5)))) (q (q (q (w 0x7760178f7f11f5 0x9420ebc38703ad 0x3fc7c482150122 0xb640ea801d139e) (w 0x3c13d82950ae2 0x90465c824883d3 0x11b44c54205866e 0x262a103c95b10ce)) (q (w 0x1cc507422394b2 0x24c0b88bc300fa 0x30e2119c27b0306 0x280c0398c6309a2) (w 0x24c11989cf07b2 0x156c0be884304f6 0x262c0c1844f0a92 0x142461b895b0a0e))) (q (q (w 0x26e2120c00f040e 0x183428d85211ad6 0x36ec1188ba71a62 0x8f44c5891f12fe) (w 0xf62124c9751316 0x13044e78bc300e6 0x2e1c1d880930466 0x60c421850505f6)) (q (w 0x2a94007847f0dbe 0x78c0aa40939316 0xa542b880db1e6e 0x1c544c58acb12d2) (w 0x9ec1b4816b139e 0xc0452c817d1086 0x1b7c04989391c82 0x1c543ac81830492))))) (q (q (q (q (w 0x262c1208991040e 0x2ca049c00f12b6 0x8e446780830806 0x35c112827b0466) (w 0x5f4421854b0692 0x256c103822302ea 0x55604989930db6 0x8cc00e807d03b5)) (q (w 0x35c13d81070472 0x5f4421854b0692 0x264c0aa822302ea 0x3ee44ad82070126) (w 0x6840c088668127 0x35c573899081af 0x256c7dc828710ce 0x40c188888e81af))) (q (q (w 0x273c0be812f0c4a 0xda446780e51086 0x13d45c389390162 0x9f44ad85070306) (w 0x24c284874d0652 0xc82058c00f01ae 0x556282810789e6 0x5f44218081183a)) (q (w 0x9f44ad891f004a 0x281462b41818306 0xc1418587b30aae 0x59c1ec41a1920e) (w 0x2e1c61c84b900e6 0x3c42189cf0306 0x29c0f98ad682cf 0x20460e866702ce)))) (q (q (q (w 0x6840be8843036e 0x5ac4e7818109a2 0x60c13e891f06d2 0x374c18587af0602) (w 0x264c483830512ea 0x256c04980d70636 0x3c4bf80b11322 0x606769813482d7)) (q (w 0x76e5c38233020d 0x41a012c91f0049 0x76c4e78081183a 0x41e0be88430a0a) (w 0x3c0c1827d004a 0x74e0e98134804b 0x25d46e9891f0341 0x3c18d899312fe))) (q (w 0xec34182968343 0x2440af81d90166 0x50408e807d00e6 0xc8425c8c39159a) (w 0x9f45c3823300aa 0x558306 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,32040223829836485148057604),(4,139649050722388),(5,968390476238168117),(6,17114497145),(7,163),(8,311995045965498104521129697326),(9,17114521721),(10,4340735270826919403040144276078612),(11,4169432588349610565637),(12,33551602465288054177587206),(13,20771662167917445268016128107429421122),(14,9798992004),(16,1351817),(17,29140413759493),(18,540409609626912705449936892913444435959828),(20,37936842579973),(22,139102516093015),(23,16980385847),(24,20937633108372360988566276335548596246),(25,9150548896857805537302),(26,9298194926832661749813),(27,14647012062340917280772),(28,8892375604549863833773),(30,314474250737655754643588087836),(32,9408924972660920205495),(33,1002769819385372382694862241824),(34,32039670517595063240269844),(35,1787959292192882708),(36,4764893191),(40,57181383335989),(41,508963935114895367),(42,23478135670102667319112583432491145378964255678584),(43,343045504485504372572355063178215272407093),(44,10662695505647880470594),(45,3556950021),(47,9408924972111030304974),(48,1139543211975827509),(50,1148550411634614434),(51,508963937195270151),(53,508963937061052421),(56,9731907719),(57,9731907717),(58,9372085517256621826081),(59,896282853078900744),(61,6509723665),(63,1085487367500996744),(66,7637807818416422305939),(68,127008962560183),(69,17614380567315887108058750832987373634),(70,6936696433976968110220),(71,52),(73,9150666047630238220341),(74,572019281996005463),(75,79172018282525),(76,249),(78,1117016417008222294),(79,2150098843603716468584699861729284),(80,544997684701659233),(81,4686022496006152257583),(82,73753182904656193364074549),(83,1085480220675416200),(84,307041168601522567406644592660),(85,6509740049),(86,633898146418173692232418476189),(87,572024226576769071),(88,9335169517164352700469),(90,20937612838342158098752097203698122770),(91,572025879065714767),(92,262472003489934794403223273493),(96,1013427572023623766),(97,794641),(98,1085494519158989007),(99,9408771827179080302737),(100,34155991786301098239123509),(101,100067571884085),(102,38388006967750140556230711),(104,23295470272985819249431405395342436940768436740149),(106,68177841807427),(107,9150593985084438544437),(108,3136194219650140381204),(109,15369347237),(111,688326097714452092432729432082),(113,307041168417064135518071259156),(115,103914385612855),(116,8707894630471481794700),(117,1085487370991141009),(118,2555893131644070396427414712893494),(119,34155991687203214269472790),(120,1085494519158972589),(121,16175145189),(122,123703179010133),(123,4685981958661032509487),(124,32039670517597262129111060),(125,68177841971287),(126,8214690364031748049416943219294274),(127,16980074643),(128,1071984270166769830),(131,337600155340189456786897079691596742271009),(132,572008833413980207),(135,15503646887),(136,1031446924644491461),(138,1751936542622015492),(140,1080982120351064196),(141,1144046254868324437),(143,76473561187227784719278133),(144,572025879400980509),(145,3837386691972967055367),(150,252559717319621783838372569094),(155,572025875844210733),(157,563017027187785773),(159,4685981958661636489263),(161,9150598488687891120182),(162,345767763420896643920425420857400486051990),(163,38387564205352826175938613),(165,309517050045161398259471777796),(166,594275901000477347486510800949),(167,3691151367),(169,122106193817080500637327413),(170,14295875741),(171,1144053407936053374),(172,1139477233024032821),(173,20771337592410081520240225495651041300),(174,7896161326732369723446),(176,262474421489111940856354873365),(177,38085074302354262623354902),(178,7637731257222756966536),(179,5030572436789875517103806494998544),(180,32040223951451268749631532),(181,5192910946315812914672939993309204),(183,30831298131830041766961156),(185,97926681115943859833446450),(187,508963938336120839),(189,279807698249713506401535770640),(192,1116971880478408724),(196,38387305919393554151768084),(198,140203236122769),(201,139103322161238),(202,218259904036963),(203,224307217989731),(204,213861857525859),(205,130857387729079),(206,215423027704163261301594963986),(207,122609976574048),(208,2765620475039175039861279909183383267692511252),(209,633898146602546530435076145214),(212,76170886965403966797455465),(213,16175145191),(214,1315106069726666756),(215,119687825583443839308808224),(216,8892375604547246407816),(217,15503581351),(218,8523427208428701524114),(219,69520577224711166858862737),(220,1040453574143393927),(221,2150183033198864486649485104529412),(222,97926828761958441661038596),(224,2292169807571997433253681202085894),(226,171523084407761884832857083343533729292332),(227,32038674285319895036256262),(228,1324114368627269638),(229,183),(230,77380144817427269450834077),(231,4686022491058282971183),(232,9408924972111030304930),(233,74962293070074780162719764),(234,1139538264443338925),(235,57180309553157),(238,139104865755256),(239,171523084265775108947718037238346978344981),(240,74357719601440902301278263),(241,1368201),(242,33853944789819433645621292),(243,66527433515093),(244,344405636849666935190355721083524222091398),(245,1153054008509988925),(246,77077913376038259933241399),(247,15637717129),(248,69826370838587),(249,1908873),(250,468421095188766725),(251,29140346839060),(256,1806001728584532012),(257,309517049491750065000505458692),(258,314470926191642817660067397679),(260,508967238012370989),(261,277331515718263861816842534956),(262,802222928558244485494326558790),(263,459414994439020564),(264,1787985682753929225),(265,554003234286264358),(266,102266259734690),(268,1769950940997263366),(270,1148556456263385142),(275,8892362092101781455012),(276,33854018585813373099032620),(277,4949482416688577880360226479358100),(278,38387970114800438842490927),(279,38388006967725949421264902),(280,38388006967746843095203917),(284,131951194415241),(286,136354877808745),(290,3318039),(291,61026586763311),(293,982961267046061886760135213060),(294,140202094755926),(295,623994626140793147029099659421),(297,14362927247),(298,572023680042459191),(299,247613699965960810697219686404),(301,7896161326732369788982),(302,5192928282312656556383192817057982),(304,131949516365878),(305,16845348924),(307,544991085953859592),(308,38387859393793699971702821),(310,4612235519711314026504),(311,819740902477447221),(315,544992186538917895),(316,2576128492271345972468709666635780),(317,1450129),(318,1974449),(320,136347495620631),(321,37480611392548597035008028),(326,1139528365683712054),(327,2576145826152643252826559937437740),(328,5192928282312324474436026438533280),(329,67625804152854),(330,15638257893),(331,1044931881714614408),(332,596757225156310956348273868950),(334,123314270973865654329868292),(335,153825244228826549612322434793800556757001),(336,68915486819322633300394037),(339,936844940499099788),(344,299615645572639806420324728852),(345,463925193283657781),(346,118781573940592283442593836),(348,1824010627858006032),(355,1008859098793811989),(356,72846303883324159557943441),(358,20771662150581448055358514477337526316),(361,33539064520726),(363,59930162405429),(364,127008962683013),(366,4649056922773817245740),(367,21104030006664844438919634463823945772),(368,15435874358),(370,68723436593172),(375,441397847553171511),(376,1393962651480716977909279152454272982404489260),(378,3557007377),(379,30240126795781),(380,8523409190731657134287),(381,131955691208861),(382,628949711360505988119847649435),(383,172884213733463819398723349341585698930732),(391,1153025970829262993),(395,314474553079809162984198832194),(397,1148550410560356509),(399,1108018014988288175),(400,14631420108),(401,105016045355165),(403,16980385998),(405,1139537164662259766),(406,69825297080375),(407,70126220505419381507285014),(408,139103322144852),(412,3691784817196531573401430457229332),(413,20937876497287303204485386083500482613),(419,77379554345950134381330589),(421,37480611392548597034950684),(422,1135039055815188585),(423,1085491219885859020),(425,9445818456958974992544),(429,1153054010859249877),(432,508963937866719277),(434,30831298131830041766961172),(438,1010193228048634083570570797104),(452,4575337518617277923382),(453,4169441598849413185542),(454,9297717512285738139702),(457,16912449590),(460,77380661402821425794138272),(470,495453140528324615),(471,12027736550504854511622),(476,563017031214342189),(479,68726724984883),(480,4686031507602916499503),(491,314468810091671982965960785924),(497,15053020595190753755202),(501,10804756500),(507,9297978727659450310676),(508,9297978754047796494389),(509,3911146639523953696797),(512,117112150016204),(517,9076694405056833142919),(520,138552828133500),(521,572010484828921860),(524,633902075796035834801705967778),(527,4686022491057880162372),(530,1842030525603495980),(531,69826572378191),(538,4685909891718528278549),(539,963856087936049173),(550,4169459613798752854093),(566,7584096285),(572,8389091381),(574,14351972260597132320786),(589,3691249671),(592,68727060865109),(596,4686036006805034360880),(599,218257487446025),(607,1491011),(618,596758434119235748101247860910),(620,4685932413567103328260),(627,628941247698974383220416757902),(645,110621398517234025747955790),(650,6510329873),(662,4685941425712012869679),(663,77078245480472634096861318),(679,1026920776303419446),(687,8523620431),(688,1139542655241158743),(690,307041168527744598310457147414),(707,2617507847),(708,17614360195764928077464281604348329988),(710,1787965339506745350),(713,1062977070777794724),(727,262472306053458114634320543810),(728,9445867977310804901995),(733,454892702778163205),(736,38387859393796452441759781),(742,8389042205),(757,123709488275639),(767,131948576833633),(768,468430992672546863),(778,9371959417022582866041),(779,13429734148748914294828),(780,77380587593332631518183569),(781,37480722248663321169739820),(785,8523395679932774629508),(790,1139537163924217958),(792,1135039063399170220),(803,13503521126143398363182),(804,13503584177088541343790),(815,170161456479584663999728471862468642512942),(818,1144046262788145326),(828,1112515566226948150),(834,70126220757660545743331415),(852,1103486374928408733),(855,1139537163857109097),(907,490925348289355796),(915,5704417285),(919,1153061708313116862),(922,876598),(941,1751936540138848260),(943,1769950938648330244),(944,1787965337157812228),(946,1751958533056086060),(947,1823994134176776196),(949,1842008532686258180),(956,3186967),(957,3252503),(958,25994340335139282386731012),(962,2150173131189781296628164591108116),(966,1301576577401798660),(968,3318049),(971,3219749),(972,3252517),(974,3350821),(978,572025875709927444),(980,3350823),(981,1769972931565568044),(982,14352044320389790793794),(983,1783483730447679532),(985,1819512527466643500),(986,140202833264782),(990,3285297),(992,11252991316006586122306),(1000,1139533865389334624),(1003,572024229798355023),(1005,3252549),(1006,3318085),(1008,3187015),(1010,3252551),(1012,14942340130748496445506),(1013,14647120165776485146642),(1014,14610298737421724516418),(1016,222855202075917003446466691076),(1019,1135033558257049705),(1020,3318111),(1022,572019281996038231),(1027,572025879132741702),(1038,76171182140356038655254700),(1050,1463717712080592900),(1061,31435871780660139377737737),(1073,32040297616812779986280454),(1080,77380587521266242058068052),(1082,161085299392611),(1085,30225580730828577084637190),(1086,1139547059529613432),(1087,567041827846159126976353247292),(1092,307042076661112988414421516332),(1099,77380587593332631719485585),(1108,6912925715),(1126,47834460495894),(1127,1117012568181407864),(1129,53332421566486),(1136,2576170584953502769928000296812610),(1155,32989040254996),(1157,980486898419940576772554711095),(1158,69827377635407),(1161,314470623664994976676175855620),(1164,1144039658134380649),(1166,1026920778719633462),(1187,508963938873499696),(1195,123616465476733269268643844),(1220,8389353532),(1230,69827377741886),(1232,68727060734029),(1235,14647012066189342318596),(1236,46733271195701),(1237,46733271162933),(1242,1071984270166614182),(1243,47832447057940),(1244,572025879736934462),(1249,34088551882774),(1250,468430990793498671),(1254,138549270642784),(1255,12819202210),(1259,9076811516241478590662),(1266,12818825270),(1269,69827377872990),(1272,468429890140667909),(1274,69827377872958),(1275,110621398472192531379150926),(1278,30240126828564),(1279,262470492037476332793191841836),(1280,572019281996005438),(1282,6510190624),(1283,69825498669118),(1286,62128917299232),(1290,68727664648261),(1291,8523849788),(1297,34088551882790),(1303,32989040255012),(1304,572010484829143110),(1308,468430989786751023),(1311,15905841277),(1312,75566866777478066511241399),(1314,8523849836),(1315,7584096350),(1317,1144046255204147305),(1318,105007051874342),(1319,117661570228358),(1320,34088551882759),(1323,1153025970023956541),(1324,7584096288),(1328,33539064520742),(1331,1148555905367113890),(1334,30240126844950),(1337,6778691604),(1340,14026547232),(1342,1026920776303296532),(1343,6778691637),(1353,68727664943205),(1355,495453140528414807),(1359,46732935602212),(1367,66528037576771),(1371,46732801359908),(1376,69825297104947),(1377,47834259308599),(1379,5839167541),(1381,69827377897573),(1384,9002984003701568995476),(1385,1134986279256858657),(1392,68723503702036),(1394,572025878663061566),(1395,68723033915421),(1396,68723168157725),(1398,4058752127208035762198),(1401,572024230469492830),(1403,47833453936695),(1407,103915527094429),(1410,314470321470415540720478142508),(1411,468430992404308006),(1421,56631157776406),(1424,56630687973398),(1426,69827377741871),(1429,1117016416941883512),(1433,495453140528324646),(1435,495453140528439334),(1439,1135032458745421929),(1440,1148550411634221218),(1443,139100905914530),(1445,110016861775407822240579628),(1449,8275532637153536987395295413813292),(1453,508963939007627272),(1455,1787965339640979460),(1456,572019281996030039),(1458,62129588469808),(1462,17114734799),(1464,4161200147),(1466,69825498669088),(1467,1080949680596918300),(1469,4501460462632102674469),(1471,70126220951342823417462991),(1472,468429890140741637),(1473,626473528865958842727098843298),(1475,1117015317564457080),(1476,1080933736537448515),(1478,34155991781788153232621605),(1479,3557064723),(1480,69822679752751),(1488,62129588469840),(1491,4685981960860727042128),(1492,311992929976338370547801489474),(1493,1135032458007085123),(1494,16912310332),(1495,572025879736918076),(1498,4649056922774018572332),(1499,1153024870512328767),(1500,1024107),(1506,69827176046639),(1507,131952200777756),(1509,1153061704957296797),(1513,1148550408748531872),(1515,62129185644621),(1521,1148550408748531869),(1525,468430992672809039),(1529,468429893160902701),(1531,141295700902000),(1534,572024229395554336),(1536,69825901322327),(1538,57181114761233),(1539,131956697145449),(1545,66527634972742),(1550,8892262985418631422092),(1551,1085494518219399313),(1552,68725181653069),(1558,8892375605650314944687),(1562,6107603012),(1568,1153054008510218385),(1569,131400163344478),(1574,108308875231240),(1575,53332421533776),(1577,604183655986736918782690312340),(1579,122408425186410819356295234),(1580,119688342092277903713206338),(1582,9076798003793396162710),(1589,609133602644441471966393925640),(1590,70126220933327874010955926),(1592,8389492827),(1605,563007134804754509),(1607,98531291680774055686422596),(1608,69825297096763),(1609,3837386691975785865248),(1611,468430992605569092),(1614,463904850171019311),(1616,17614360195764928077450771906454241284),(1629,3173137251242355195924),(1630,62129319985231),(1645,62129386848273),(1647,62129386864657),(1652,14757823148216879308818),(1653,5839020087),(1654,105011884302446),(1656,5704802357),(1657,69827377520690),(1660,1148550411634647238),(1661,53329870954518),(1665,67074706038837),(1670,9445881521099398504670),(1671,5839020054),(1674,67),(1676,1153061708313141438),(1677,9445881440825787473975),(1679,572013783833829438),(1680,30830043577577798159613956),(1685,14227628085),(1688,572025879736934494),(1702,1842008535035191302),(1703,1112493574183149725),(1705,57180443664405),(1709,1040455223477985427),(1716,9408924972660920205478),(1717,2576128490155799620174094440783916),(1721,68727664943181),(1725,131956831363177),(1727,1139542654636695573),(1728,69827377405981),(1729,68727664451629),(1733,68723033915437),(1734,131957436235919),(1739,2576128491667288936085707345477676),(1743,5192928265382676990855906528378902),(1744,9003056070092773425261),(1748,572025879535558743),(1755,1134986279256858705),(1759,508967238012510256),(1769,572013781216305199),(1770,116558701961237),(1771,1153061708514443439),(1776,1153051809486839968),(1779,14647106646730057334788),(1782,68725181423645),(1785,47832917008437),(1801,309519165997544756919495245870),(1803,46732801130504),(1814,69827377856572),(1818,508963389252026455),(1822,69826572460119),(1824,68725181481013),(1831,17614360195764928077464284904494039061),(1834,307042076661112988413951754284),(1837,14362001462),(1839,9445881521099398504638),(1840,963874229877907476),(1841,9003096605238333579460),(1845,17614218290707897049534109230584750124),(1849,10804756496),(1857,10805313564),(1862,88859885128367218314625047),(1871,17593662578695),(1876,118478567708927282362368006),(1878,17046683702),(1887,53332622368789),(1889,4685981960860726591535),(1891,3910993502292410744876),(1894,10773348928149528936452),(1903,4686022496006420889647),(1909,468418346275315733),(1911,9408956494009484279928),(1912,631422266376491896438263136413),(1917,8818012098225100079126),(1919,572019281996062807),(1925,91812912316438),(1928,2555846079644826301157929310846998),(1942,1139543212379906260),(1949,10773348945742050795524),(1957,69826370822199),(1959,4169459613796068098093),(1967,1139534415010627612),(1983,16980385975),(1990,508963937866588197),(1991,56631157776435),(1992,139102516789276),(1995,14905446626656480772125),(1998,1139527815927349276),(2003,1031444175731146949),(2006,14228578388),(2007,14227767350),(2008,15033172022),(2010,85765531279381),(2012,16643981366),(2015,1139533865322020892),(2017,1144053407868239900),(2018,9372085517256621465621),(2022,1148557009710727263),(2025,69825095983126),(2027,1139543212379906212),(2030,16107044918),(2033,436896996302168093),(2035,57181114777617),(2043,139103723774005),(2050,572019281593229374),(2064,1139533859148005463),(2074,495453140528062471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2508504 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc153840f09a9 0xf94053808308c2 0x1560c1827d00aa 0x189c26a81ef0469) (w 0x30740b380a708c2 0xd144e781b70102 0x6840be884300aa 0x9f40b5802509a2)) (q (w 0x1ebc1808183056e 0xc144ba8dd30616 0x35c18d8993120e 0x2c44c8895b0126) (w 0x2ca012c00f12fe 0x188c03e807314f2 0x13440e9800f170e 0x35c0c0818304fa))) (q (q (w 0x554012809312b6 0x24c06b8181183e 0x3c2c14b4055804a 0x1cc0af81030076) (w 0x188c0a08c5d00fa 0x60c13e8b870642 0x3c60f81ab0dbe 0x103c621868a8077)) (q (w 0x29c03986230a2e 0x554268803b08c2 0x1540be8843183e 0x241c180828704fa) (w 0x35c18d89930dde 0x6ac058899112b6 0x960078093004a 0xee182830b0f5d)))) (q (q (q (w 0x1562ad844718b1 0x25fc03ec49b07ad 0x3c18d8993123e 0x3840698939020e) (w 0x9f44ad802501ca 0x3c06b81830126 0xdfc10540259f72 0x1234248870b08e6)) (q (w 0x24e02783d28107 0xc3406e89070285 0x219c01281dd1322 0x26446f68866814f) (w 0x29c49c802503ba 0x29c27d8024814f 0x5fc3c8879a8163 0x394011812f1e76))) (q (q (w 0x1c9c12b4023850e 0x53c01180b3820a 0x2cc098402381ca 0x53c2a8802300de) (w 0x7744c880e51596 0x3ee449c891f004a 0x29c0a4898b1326 0xc041cc40238162)) (q (w 0x1b6c29b874715c2 0x2c449c80e50046 0x29c0c781dd1322 0x852011c00f004a) (w 0x3c4e740a7801e 0x2ce0078a668163 0x2d1a06bc00f15fd 0x3c5a04107801e))))) (q (q (q (q (w 0x5060078298823b 0x2e0a0a1c00f1de1 0x3c3114149801e 0x5ae007841882cf) (w 0xc8a0c0c00f049d 0x3c0e841a1801e 0x2b600780ac836f 0xd1a0e8c00f0521)) (q (w 0x3c03241d3801e 0x26445748866801f 0x76601281dd00cb 0x3cc0edc0390161) (w 0x2b841808a7f12d2 0xc041b4893901ca 0xd4c49c80e515c2 0x7744c881d9031e))) (q (q (w 0x8c13e80250eae 0xc1470940239f72 0x8e04c8022804b 0x76649682c714e5) (w 0x7be4a985eb11e5 0xbf20f9c4f70641 0x2d844ad40cb8196 0x252c7fb81dd12ea)) (q (w 0x264c4c589910046 0x23ec086832e840f 0x264c4a582950396 0x264c50b82068417) (w 0x14946b58df2842b 0x23ec10582238616 0x252c4bf891f0396 0x25a401189751326)))) (q (q (q (w 0x262c5498215040e 0x35cc10389930dde 0x81c4c986ef1316 0x8560868fd28417) (w 0x148c4ce8b251d8d 0x264c10a8fb8844b 0x82e011894b0416 0x88c7098449174d)) (q (w 0xc1429285231ba6 0x25411e8a171f72 0x8c4a5897f123e 0x264c103820b0b36) (w 0x11b44ad40959316 0x21f428381dd10ce 0x81e011898b1322 0x744397865b01ad))) (q (q (w 0x74636c8747031e 0x856433820b8692 0x88e08682871e21 0x252c4bf82338616) (w 0x8c47d80950e2a 0x8565748214846b 0xbec32c82630e65 0x145c2e688670db2)) (q (w 0x256c22785550692 0x25d410380951316 0x85427b8eee847b 0x25d41038095047a) (w 0x390449c421591f6 0x81a10ac207042a 0x8560e58215046a 0x2964483812b07a5)))))) (q (q (q (q (q (w 0x1724011894b074a 0x252c4bf8233089e 0x3bec68c42338046 0x262c2e483a50692) (w 0x252c10a88fb021a 0x2544ad87470046 0x81c10a88fb0466 0x72c4c580950e2a)) (q (w 0x43c14a85b4812b 0x33ec43342078ae2 0x7760ee850712b6 0x252c4ba851f0065) (w 0x13ec03240338046 0x774019895b1f72 0x2cac4ad40339326 0x252c06e89b702f2))) (q (q (w 0x141446740658046 0x2db4032886709e6 0xce0198fb9012a 0x19628f81ab065d) (w 0x4745e581ab0285 0x1944c98745036e 0x25447d8fe310ce 0xcc0e580231296)) (q (w 0x2ba427d886680cb 0x252c7fb899111f6 0x1944ad81cb0046 0x23344a540338066) (w 0xa0401989390046 0x3a7a011c0231296 0x69c517403382fa 0x256087868480cb)))) (q (q (q (w 0x26d420586b30a5d 0x43c1aa8d690b6a 0x5060878140823b 0x8a0eec25309cd) (w 0x9448340238132 0x8c428d85210cbe 0x1bbc6e9844f0b92 0x1f6c10640259a62)) (q (w 0x146c62c8161174e 0x34c422785c90462 0x2b1c49e4025804a 0x1ed46c68d188133) (w 0x169a106c8ff13ca 0x45c0f442158486 0x6e4739882900c6 0x4446028b5b036a))) (q (q (w 0xa542b8859506fa 0x11fc432885f16ee 0x8c0f4c5070d9a 0x60c115881c8463) (w 0x15c406585950b22 0x21a44bb86df052a 0x11fc15b86cd0462 0x25ac283885c8463)) (q (w 0x8d67df895c8467 0x33c06e82330462 0xa1c15586e5099e 0x8c60118a2f034a) (w 0xd345ad812b14b1 0x2b441be81e9131a 0x25320f4c6cd019e 0x90621b823d8a0e))))) (q (q (q (q (w 0x37411981e90469 0x69411882410046 0x7a614382ab145e 0xd471682951b41) (w 0x1c1c51781a510d6 0x8ce50b89788463 0xa542b884950b29 0x28bc0d282330d9a)) (q (w 0x90619b8006846b 0x25440a380c9026e 0x9264b3896d180e 0xaac5178027046a) (w 0x8c3838bad050e 0xa542b88b7e846b 0x8ce23f8233049f 0x2d6c09b806910f5))) (q (q (w 0x8cc4a4894f0ba6 0x21fc1be82b7097e 0xaac0678a2f034a 0x93a119c023050e) (w 0x8cc49f895308fe 0x21fc11884f31f4e 0xa1c15580cf0d9a 0x28bc0d2823515d2)) (q (w 0x1c1c5d6824903d2 0x28bc155802703d2 0x25720f4c023050e 0x1c3c4c689951c7a) (w 0x8fc690804f0526 0x5640868df30586 0xadc25f857503d2 0xaac0698a2f004e)))) (q (q (q (w 0x2542118c023050e 0x9c0f4896d0826 0x8c414382ab145e 0x1d8404982c283d3) (w 0xcdc3d78b5f095e 0xa1c0a3844f0192 0x2654049c2b7097e 0x3f0a119c5ff131a)) (q (w 0x28bc0138d7f0126 0xa1c15580d301ba 0x8d60118c070bfe 0x69c50b81c5131d) (w 0x8ca124c5ff145e 0x34c0138249046a 0x69c60382870556 0x7a41188023145e))) (q (q (w 0x2ebc283895c8463 0x8c44ac895f10b6 0xa1c15580dd03d2 0x5c0a3824083d3) (w 0x24405342318192 0x3fc0c3809182e2 0x30140da8841022e 0x7541be81110162)) (q (w 0x252414a85710b2a 0x1b342ff823112e6 0x5e40c440ff834a 0x62624a816682e3) (w 0x15c40eac5950222 0x174c6bd894905b2 0x69410f80ff0b7e 0x8c3668287055a))))))) (q (q (q (q (q (q (w 0x113c1b0809281ff 0x17fc049c0d301c2 0x8c07f8d7f0ba6 0xd8411882ac81ff) (w 0x2634119c44f0126 0xa1c07f8983069a 0x8ec33a42358046 0x15c42c880110c06)) (q (w 0x2422780c9052a 0x292c4c78979130e 0x10d410742418046 0x107c67489f68493) (w 0x208400180290d3e 0x10940a58231032a 0x9242ff87af0402 0xab437780af026e))) (q (q (w 0xccc6f04231850e 0x165451184090c62 0x15c45e388630b22 0x16fc2e98d7b12f6) (w 0x53c15681a50462 0x2ba43668489050e 0x8c37780af026e 0xb0c02781bc8463)) (q (w 0x1f6c3b08b5f095e 0xadc25f85ff0f5e 0x33a42af89f6849f 0x10940ca88210d3e) (w 0x174c4bd87af0402 0x8c407080d3049e 0x1bbc1828759015e 0x92411a80ff026e)))) (q (q (q (w 0xa1c37286cd0482 0x8ca07fc4890046 0x301c4b3896d12c6 0x3fe011828701fe) (w 0xab449f81a503a9 0xb6414a8287041e 0x75636689530ae2 0x2c4282830f010d)) (q (w 0x1d64065822b02be 0x1b9423f86df0a0e 0x15c416c82950046 0x1c6406640878d9a) (w 0x1f446f984d912ba 0x216c7418087127e 0x75406780e101ba 0x25644af895312a2))) (q (q (w 0x8c15b84bf01fe 0x12fc0b840878602 0x72453040cb856e 0x1d7c18987a103fa) (w 0x159408a81050f8a 0x33610f82b7097e 0xec01bc863006d 0x3343778305015e)) (q (w 0xab42dd821f0196 0xadc25f8287029e 0xccc18788408197 0x1d845af8a510066) (w 0x263437780af0076 0x24c5e38d7f0eb2 0x32c07080dd01a6 0x17442ff83010dca))))) (q (q (q (q (w 0x8c15b84bf010e 0x91c11d8dbe8067 0x263c22780c90022 0x21c2e885ff0066) (w 0xdc3d740118046 0x16ba019c2b7097e 0x135c4a38ec30c0e 0xcc11681091722)) (q (w 0x12fc14380cd0606 0xde10f8023056e 0x1bbc18280af0065 0xab42dd821f006e) (w 0x1744143820f029e 0x14c0bf40378046 0x2d7c3c7849b0586 0x2bc01d82010066))) (q (q (w 0x257409b86ef060a 0x38406e885b0a0e 0x25644af8955006e 0xa1c04385d10022) (w 0x4601182b7097e 0x812021ca050085 0x7a2029c287048e 0x9c20940118022)) (q (w 0x28bc155892b127a 0x2a2043c2871356 0x24c0a683fb00a6 0x24ac2e9844f0192) (w 0xa1c1248949128a 0x8c00582b7097e 0x14c04c894e80a7 0x44011800b010e)))) (q (q (q (w 0x145c239828e80a7 0x75c0b3848f0892 0x87c0b7801f0052 0x26ac55b8037127e) (w 0x254c4aa85d30236 0x2564496895f058e 0xadc25f828700a6 0x8c372801109a2)) (q (w 0xde24d80328023 0x51c31b82091941 0x14b415b84bf089e 0x34c51780270b96) (w 0x14e01182870556 0x270c09c8b5f0f05 0xcb419a82f30a36 0x9c15b84bf0dee))) (q (q (w 0xaac06980dd145e 0x35fc4c64087850e 0x14c0438ca1026e 0x28bc155802701a6) (w 0x14b42ff82b7097e 0x14e01182870b96 0xd840bd82f50505 0x9422781470c6e)) (q (w 0x172c29682b7097e 0x5c2012c023050e 0x24e15b84bf01ba 0x26744fa85a101f9) (w 0x9ec1b483331446 0x1c1c0be87591082 0x1ebc3d9834b008e 0x14b415b84bf0dca)))))) (q (q (q (q (q (w 0x24c5e380530602 0xa1c15685cb0bfe 0x141c4c640998046 0x24c4328099060a) (w 0x17fc0298489004a 0x15204cc0230b96 0xb4c648812516be 0x26407080d31942)) (q (w 0x14b42ff82b7097e 0x14c01182870b96 0x26346bf80e280ab 0x9402a81f9026e) (w 0x14c143852d0912 0x8c2e585ff0126 0x24ac0728014804b 0x954012800b1292))) (q (q (w 0x5601182b7097e 0x21ac4d585071279 0x9614382ab01ba 0x328401284791329) (w 0x172c00b82b7097e 0x8c14382ab01a6 0x91c51c8dbe804b 0x92029c0230b96)) (q (w 0x8c2e58a2f1f1a 0x2652012c053089e 0xec0058f971f86 0x2dc45af894f0ece) (w 0x2ed40b1822314a2 0x5c029802506c2 0xa1c00a898f089e 0x172c2ff82b7097e)))) (q (q (q (w 0x8842e040158046 0xaac01380d31942 0x12fc0118287145e 0x1bd41254025856e) (w 0x186c4ff85bb0ada 0x97c22184490ce2 0x12fc07182f502f6 0x1edc3d79035056e)) (q (w 0xa1c2e5852d0eca 0x15601186371e96 0x181466d82b102e5 0x34c418b817f1ae6) (w 0x11c02a8ae90dde 0x1ebc3ed82b7097e 0x18dc7a587b30f22 0x8c14385cb0a5a))) (q (q (w 0xadc25f87af0b1a 0x172c81a82870a5a 0x15601186371e96 0x15404cc21b1e9d) (w 0x18dc2968f4b004a 0x544ac895f12aa 0x8c00885cb050e 0xf4c02481128023)) (q (w 0x2b04257851f0262 0x113c55782ab0516 0xdb200ac77b0046 0x2d6c0be802584be) (w 0x5406984af140a 0x1edc50390050fd2 0x1ecc21287651d8e 0x560118aaf0f5e))))) (q (q (q (q (w 0x15f4055825f0ce9 0x1ee42278c8f0efa 0xe4a07fc75f0fc6 0x21ea084c02302b2) (w 0xaa40138aaf01fe 0x45601182ab01a6 0x66434f8c4f08f9 0x1f0208dc1ad0f2a)) (q (w 0x19d434f825f189e 0x2ac1c0857d0af6 0x1a45ad83d3009a 0x34c08d8aaf022a) (w 0x26a415482ab004e 0x113c00a86f70512 0x148438d40ab8046 0x38f405541158c7a))) (q (q (w 0x2ae00a86f7022a 0x1dac43d844d07c5 0xaac06982a9004e 0x2d6c2be8e54804f) (w 0x1bbc154802700d2 0x28428d85210d2e 0x2ac31f80f70146 0x2ae2278023155e)) (q (w 0x217c42e819b10a1 0x46e2838392822b 0x8c08a8e5b0016 0x18242c0413981ba) (w 0x1a6c1dc81090272 0x3e3415482af0d2e 0x113c05582090c6a 0xa0c0bc80428157)))) (q (q (q (w 0x2d6a021caaf0f66 0x323a0a3c06d0056 0x1f843dd817d004a 0x1e543ce879914b2) (w 0x18f431f844f035a 0x2dea012c2ad028e 0x2f60988b5b017a 0x1f9412f8b8d191d)) (q (w 0x2f5c3f487ed0f7e 0x5f405e8129017e 0x113c55780ff14b2 0xab40a3863d0c7e) (w 0x1241e940bd8046 0x2f4012404980d2 0xba417582ed140e 0xd8408480430dee))) (q (q (w 0x8c22780490156 0xb3464740258c7e 0x3b1c3f28a0715ca 0x9437783050076) (w 0xd84557863f0c7a 0x96011844f0156 0xffc3ca87e1191d 0x22a05ec889035a)) (q (w 0x51c05e844d0afa 0x146c2908697055a 0x42402180f70146 0x2842278361155e) (w 0x3b1a045c02303e2 0x2f637789f50146 0xd8401281f10116 0x19d2012c44f0156)))))))) (q (q (q (q (q (q (q (w 0x1efc34f825f0aee 0x2d6c1c087e90172 0x2964095817d0272 0x1bdc1748c91140e) (w 0xd8455781090086 0xa940728023089e 0x18fc31a80ab004a 0x9b44ff408b8c7a)) (q (w 0xec76384af140e 0x18f404586ef060a 0x2ac1b08aaf0c7e 0x940698023089e) (w 0x1f841ff8c8e8117 0x1f143e4852118ae 0x424021831301ee 0x8c2278361155e))) (q (q (w 0x22c05081f1017a 0x2ac1b0802501ba 0x447ee8023089e 0x8c00882610bfe) (w 0x22e28b8c6a804b 0x4475640a18a2a 0x1a41e94025804a 0x9a05cc3a90157)) (q (w 0xa2457987d70a36 0x82409f80150dee 0x172c22780b90c6e 0x3b1c4dc40158046) (w 0x82400a81f10086 0x172c2278637027e 0x2e242ff8fdd0046 0x9475680230b96)))) (q (q (q (w 0x447d840158022 0x3742484011802a 0x1b647e68a0c802b 0x32419980130c5a) (w 0x2162012c0230ba6 0x940bc80278a0e 0x8c009802d051a 0x7040ce80aa804b)) (q (w 0x43406982c301de 0x253414380c9041e 0x174c009802511fa 0x72c011844f155e) (w 0x960118011001a 0x2044a0860301d1 0x1bb405981c50e16 0x1c5428b80d11b16))) (q (q (w 0x250c36c8aaf0ba6 0x5f441c827b050e 0x4c2e6885901ae 0x20e40c68a470046) (w 0x17fc009894311da 0x10e0be80230ba6 0x3240868d8b0061 0x11e422785d3050e)) (q (w 0x23411c40318046 0x1ccc05981650102 0x35c17d8659018e 0x20c41a486d9031a) (w 0x145c018826f11e6 0x174c2ff800d0e2a 0x10c0be81750046 0x291c008802514b2))))) (q (q (q (q (w 0x77c6f940258396 0x3f74018c20f021a 0x25ec4a48159131a 0x4c38a80251236) (w 0x25da012c0230022 0xb442c40438c5a 0x4c11e408190d2 0x4ac054408d8046)) (q (w 0x2bdc4e283d3050e 0x23401683a511fa 0x8c00980810b96 0x113c52c81790396) (w 0x172c2ff8011001a 0x2632046c023004a 0x340468949005a 0x23601180110026))) (q (q (w 0x362c3d782dd134d 0x14c00b828708f2 0x252448281cb11da 0x5e01185cb0bfe) (w 0x6c0d781290525 0x38d41e985190422 0x8c2e58aaf089e 0x147405a401b874a)) (q (w 0xacc4698aed0c02 0x23e40868df30676 0x22a400d891b0396 0x1c540468017074a) (w 0x172c2ff80110026 0x16a00bc023004a 0x4b200dc0030226 0xa1c107810d0936)))) (q (q (q (w 0x24fc4848fb1004b 0x2ea2029c0230026 0x12ac221844908ee 0x8fc0ce83d31586) (w 0x37cc069812b14da 0x8c2e9820f021a 0x1c540298fb1011b 0x24fc484895512b2)) (q (w 0x5c01180110026 0x2ae3c6817e80a7 0x32f423b83b905e1 0xacc5618b1b0526) (w 0x2ce1d2810d1be6 0x24fc3e8895d1f62 0x25644aa89090026 0x367c58d40bd8046))) (q (q (w 0x2f402940bf874a 0x19e2008c0170022 0x13e41c940178dbe 0xbe427581f280a7) (w 0x11fc261802f12ee 0x3dfc4388830817b 0x31e26184890e9e 0xe32029c0bd00a5)) (q (w 0x14c00840bd89f2 0x1b7c29c805680a7 0x4401789771276 0x54280885080af) (w 0xce2064cf7f0a9e 0x18a419084150a02 0x15c414a80a509da 0x39447980c90d8e)))))) (q (q (q (q (q (w 0x15c1c983311efe 0x2402029c0530022 0x14c678892309f2 0x64c4a640538022) (w 0x14e008805300af 0x32639a802f1305 0x32ea029c01100a6 0xca068c0dd061a)) (q (w 0x126c17b80af045e 0x452074c6ef0772 0x3b0c332860509f6 0x3be3778237178a) (w 0x3a427d85eb10a1 0x13ec43540f781a2 0x345406880f701ff 0xa4035817e81a3))) (q (q (w 0x53c3d980330f22 0x4dc57485d305ca 0x3de01186ef015e 0x54c02780670571) (w 0x49453682c11a42 0x2bc07b80e101a6 0x2ba414385d30dde 0x2ba407f80678046)) (q (w 0xe7c4eb40f78aa2 0x26740bf851719be 0x15443d98ec70f22 0x173407784790ba6) (w 0x8c2e986ef0772 0x3dc0f782f9002e 0x130c23f855101a2 0x5e06880f71d5a)))) (q (q (q (w 0x241c0a7830b0065 0xa1408c814481a3 0x33cc16c8571052a 0x249c5d586e3021e) (w 0x174c00b84bf1222 0x396a00bc7070046 0x5c4a7890501d2 0x24140338e5a81df)) (q (w 0x154400b80ef129e 0x6b443a869e802f 0x1df41458b8f08ea 0x4bc09a806900da) (w 0x1bbc1dc80e50942 0x4400b80e91f5e 0x14c00b8d2b00a6 0x5bc75640e98022))) (q (q (w 0x394250813500da 0x5c69580e9127a 0x80a074c01100a6 0x114c0eb80a30092) (w 0x39437783b90ba6 0x1e144f540498046 0xad45e2863f0952 0x1284024817f0f16)) (q (w 0xee42e980e51342 0x17347d780230dde 0x3a400b8d2b00ce 0x12602980110aa2) (w 0x30d40bf844300b1 0x5bc014806b03ae 0x37b425081cb11fe 0x3a4024893d1342))))) (q (q (q (q (w 0x5c69585d30aa2 0x5e011801100a6 0x97a024c2e5013d 0x114c29388010f7a) (w 0x261c5d08b6513d6 0x7ec0ff83e10bea 0x1544029801707be 0x5e01185d30022)) (q (w 0x110c22488e11401 0x174c09f83c1045a 0x1ae198893a80a7 0x8c0fb8269055d) (w 0x13e427d8868813f 0x174c04c809f01ba 0xe32051c6370046 0x31e2a88489018e))) (q (q (w 0x1e4d48007055d 0x7c40b4844302f5 0x541c38385000e 0xbd402a80c700d6) (w 0x154402986370ba6 0x3b1c38e40078046 0xf415586970512 0x14c003863700aa)) (q (w 0x1aa003c0230aa2 0x3942a88055017a 0x3d7c49d4007800e 0x28c04f80e501ba) (w 0x8c2e980070132 0x2e2400880570c6e 0x1e00b80230ba6 0x23fa00ac099013d)))) (q (q (q (w 0x265401ec02f1efe 0x2712003c011000e 0x154763813f078a 0x26e42e982e5026a) (w 0x14e01186ef0772 0x584486829f07a5 0x1bbc6b98d310b5e 0x174c31b83170c0a)) (q (w 0x26606980e50046 0xea41e2877d0265 0xc14763813f138a 0x34c02a80991312) (w 0x26e42e9805301c2 0x14e01186ef0772 0x1de400dc01b0359 0xab43c587890f2e))) (q (q (w 0x114c34d83a902fe 0x173409f8601138a 0xee44dc80551d8e 0x18dc18b86050dde) (w 0x8c17285d300a6 0x114c1d480aa813f 0xc14763813f138a 0x38406980991312)) (q (w 0x14c02a809f0b9a 0x2e244dc86ef0772 0x24f2029c0230ba6 0x15607280dd01fe) (w 0x21ac27d838b1279 0x1547568ae9029e 0x442a8800700a6 0x18dc00a4007802e))))))) (q (q (q (q (q (q (w 0x13ec70b8932802b 0x16941e28861057a 0x304c06481210e3a 0x17dc39a89871742) (w 0x1c2f985f90bea 0x8c2e98011002e 0x4c27c894c800f 0x82c42c40178046)) (q (w 0x14fc011801315d2 0x5c01180131cb6 0x1c0088023001a 0x14e29f820a802f) (w 0x1c00980171285 0x39841b440178046 0x4c4037883904f6 0x34646c687b50206))) (q (q (w 0x4c3a3818b0692 0x1c008859b0046 0x13ec0064017802e 0x5c00984370046) (w 0x1e00880070046 0x1c0ac820f0725 0x9544ca40178046 0xb44ca4055805e)) (q (w 0x71a04cc49f0c2a 0x1a4c155822d03e2 0x5459983ad0d36 0x15404c86370ffa) (w 0x442a880fb002e 0x5601180070ba6 0x72c00bc4fb10a1 0x83c7568a17061a)))) (q (q (q (w 0x27c7d6815c813f 0x174c0f3849f0aa2 0x2ca04fc023041e 0xe94609810d1a1e) (w 0x271476340a38046 0x3ab417289b90f4a 0x8c2e983a51826 0x542a8809f0146)) (q (w 0x5fa00ac0070022 0xf4c0bb844900b2 0xf040958d21033a 0x37cc0128fd314da) (w 0x37407085d3021a 0x109c06a80fb01a6 0x15440ac83930046 0x1c0088099002a))) (q (q (w 0x49c14e40598046 0x3bfc1d68aed1a9a 0x26402c83a50c6e 0x1c0f3801101aa) (w 0x5407080230ba6 0x19e033802480b3 0x6ec3f68de707a1 0x894085822e8133)) (q (w 0x27e37783b91fa6 0x174c0f3826d0131 0x182c76f40ab8046 0x12bc11787ed0f5e) (w 0x1bbc1dc85d300d2 0x2b2c05540b38046 0x1bbc033809f0166 0x354c06980e1084e))))) (q (q (q (q (w 0x19e5dc80230ba6 0x3ab4012c08d0049 0x8c2e989871aa6 0x1544003805900ce) (w 0x2aa033c0150022 0x3bfc6008807053e 0x174c0f386ef084e 0x23601183a51826)) (q (w 0x2342a880a31d59 0x27e41a81bc811b 0x1646a9808d00cd 0x4400a80e101a6) (w 0x5601185d3000e 0xb43a38d1b0725 0xe4a02cc023001a 0xb438a8551004a))) (q (q (w 0x8c00680d501f6 0x16400a80070022 0x1c00a85d30022 0xbd441840598046) (w 0x972033c1cb10a2 0x23c436c853f0692 0xfdc302874711e6 0x3401681cb07f2)) (q (w 0x8c003820f00b2 0x23ca046c011002a 0x234055c1cb00a6 0x1c10780150022) (w 0x2ce1df82aa811b 0x154403388610049 0x114c41e40678e2a 0x9405540bd9742)))) (q (q (q (w 0x174c2a88067017a 0x16c2033c7150046 0x966f980250666 0x94479805310a1) (w 0x19c0c8827b0396 0xb438a85510e8e 0x3746a98023001a 0x542e98011011a)) (q (w 0x2fa012c023000e 0x174c1a4820d0206 0x28c2cd87150046 0x15440038059004a) (w 0x72c00880150e8e 0x56093809e800f 0x960178f7f11f1 0xb60038011131a))) (q (q (w 0x72017cae91fb9 0x5b4237813d0372 0x288c081869f0666 0x7c02d85bb032e) (w 0xcc21288630a72 0x25ec143814f015e 0x8c009898f12e6 0x21940c786ef05ca)) (q (w 0x263c7ee8137005e 0x24da029c0230026 0x219402980e509f6 0x1c008802d005e) (w 0x267411489f4805b 0x83c7ee402f9d8e 0x5fc22583ce80a7 0x19e3c88059942a)))))) (q (q (q (q (q (w 0x263c0a983351b2e 0x161c28b813b03a2 0x3484255829300d2 0x29b4199823f033a) (w 0x1544143810d1be6 0x26344b9897b1236 0x34c07080230ac2 0x3f7402980dd10ca)) (q (w 0x1c01689490022 0xe8c6108b52805b 0x13ec1e883d5126e 0x1bc02480290b76) (w 0x1094023879102fe 0x14b443287af0f66 0x246c2a8828715d2 0x1e9417285cb12f6))) (q (q (w 0x4c4c78025131a 0x2192012cfdd0046 0x39406e893709f6 0x1c0088949004a) (w 0x27144fa4025805a 0x201c3d28b0513fe 0xe942e580b71802 0x3f72024c02305ca)) (q (w 0x8c2e587471a36 0x11e46c582fe80a7 0x8444ab80990d3a 0x1243f683e301c2) (w 0x172c05b8c01100e 0x23601188a9074a 0x26340468053131d 0x44012856101ea)))) (q (q (q (w 0xb4003897b1236 0x141c42f40078046 0x464a989770126 0x16ec4ae8fd712a1) (w 0xbd409a80cd02fa 0x53c483828700de 0x20a2012c9fd034a 0x20ec42280930a0e)) (q (w 0x13c40758896805b 0x14e3a68c410162 0x9f40d5874d0c32 0x55443440998602) (w 0x24c051cc1f013f 0xb404c895d129a 0x28204cc907004a 0x1b7c050c17d08a2))) (q (q (w 0x37421b885b08fe 0x1b7c04540ab80de 0x36dc569851508fe 0x1bc04d895d129a) (w 0xb22045c0ab0a0e 0x14c08383590366 0x6ac13e874d0c32 0x2ae60f81548137)) (q (w 0xb404d80a31299 0x4404c80dd0116 0x2c4a14011800e 0x24aa045c02312a6) (w 0x28e011892d0016 0x32c4a68fd71281 0x254205bc0230016 0x2dc4ae8fd703b2))))) (q (q (q (q (w 0x28c072808b000e 0x28c4d58a9f034a 0x26c41840118022 0x2de011800b00f6) (w 0x2c05b80dd1f39 0x23bc47688fd11e6 0x4601180070022 0x1b943ab835b0139)) (q (w 0x4404ec6690046 0x1844bb40bd800e 0x31b40318076817f 0x40c0df896b052e) (w 0x2c41608a230072 0xc040d283690666 0x27344d58a9f0a72 0x1d5c13e806100d6))) (q (q (w 0x6ac14385510046 0x1c02b80bd017e 0x3cb453e40778022 0x23cc27c88eb01ca) (w 0x1c008807711fa 0x25e400989428023 0x9404d884680ef 0x8c00989951f8a)) (q (w 0x2f6126894e804b 0x8c03b8669004a 0x257c005894e804b 0x23fa063c023001a) (w 0x94066c8ed0026 0x2652012c023018e 0x8c02b801300c2 0x1c0088025019a)))) (q (q (q (w 0x2182008c1cb0046 0x2c283809b012e 0x25144c180c912aa 0x8c003801112de) (w 0x8c357808a8023 0x9405f832a804b 0x23ba012c0230fee 0x3efa02bc099016e)) (q (w 0x3e7404d802d0186 0x44012805701ba 0x31404f402d800e 0x257447e8b3f0126) (w 0x440128023005a 0x9a016c1cb000e 0x100452040278126 0x30b40a4864f014e))) (q (q (w 0x9c47686e1040e 0x18740788e630722 0x25344a086c90ae2 0x17442df802d127e) (w 0x1c00880250046 0xb6363811e804f 0x250202bc95d12a2 0x15c005894d005a)) (q (w 0x8c2e880270146 0x9e0038011004a 0x130c29c8d5b0369 0x25e0d488fc80af) (w 0x13e44a68057167d 0x72c48e40578046 0x2660118f2d00c2 0x8c69585d106c9))))))))) (q (q (q (q (q (q (q (w 0x26449d809701ca 0x8c012802700ae 0x9600885bf000e 0x2648c80091fad) (w 0x343402f843119f1 0x4c37c87371282 0x4c4a640098012 0x2c4af4027932a)) (q (w 0x24244800d02ae 0x2601185d1004e 0x13e40098f2d1231 0x1dc00480270326) (w 0x62405140098046 0x32428b8e63007e 0x1b1c30e8fd7005a 0x25144c189630e36))) (q (q (w 0x942fc85f512de 0x1c00885d10012 0x25447e40098046 0x8c24f80430492) (w 0xccc05680808023 0x83c6f980dd0eae 0x127c20880230086 0x293c02e8140804b)) (q (w 0x1b8410380890c9e 0x1044078802511fa 0x10c0d5801112ba 0xda2012c023093e) (w 0x20413e802d8302 0x3743ab89cd0666 0x104447e820f1be6 0x10c0d5801112ba)))) (q (q (q (w 0x940e58023093e 0x8c004800702b2 0x1acc5fb8e5e8023 0x19a46f981e10666) (w 0x10c32686d90356 0x14ba012c023093e 0x26d4359821d0816 0x23f408780410b6a)) (q (w 0x265436c864d004a 0x8c24f80430356 0x1c00481590022 0x16c48940098046) (w 0x191c28d82de8023 0x1bbc5028bfd0a16 0x7340588c40804b 0x33a41ee89f6807f))) (q (q (w 0x34c06840418fd6 0x65434f80410006 0x285c182803b0402 0x4dc14382b51032) (w 0x11a001c6ef015e 0x126c40c881b0432 0x1bbc0578137004a 0x4940658a16804b)) (q (w 0x315c486850a8077 0x4ac027880707a6 0x109406880331042 0x270c536833502a6) (w 0x96012803b00b6 0x4dc05780030ba2 0x254c04588f30912 0x12fc01186ef12de))))) (q (q (q (q (w 0x12245dc80028077 0x17445dc80248007 0x8c05781370006 0x36454f40038dde) (w 0x12fc00180a301ca 0x3140aa4003826e 0xde17b8036804b 0x8c2e889f101a1)) (q (w 0xf442bb8a448087 0x104536804f0d3e 0x38406981250066 0xdc0bf806f0086) (w 0x8043d788210f16 0x174423c84250f56 0xec244802512a2 0x1bbc0578137050e))) (q (q (w 0x2ba442d893f12aa 0xce01186690006 0x29c30f86a90149 0xe4199819f063e) (w 0x254451181670ae2 0x3440218863003e 0x39407382e5029e 0x1b7c01984d10146)) (q (w 0xc4aa893f10b6 0x1b945748137015e 0xec0d580230dde 0xe00386690012) (w 0x1ec00fc0ab1061 0xce47680230016 0x10640d8c590a15 0x4cc0268fe7003d)))) (q (q (q (w 0x34c02084af0ec2 0x28145fe803301c2 0x9448e87350dde 0x23b40058669097e) (w 0x5f400f40338046 0x9bc477800b0066 0x19a401d800311da 0x72c0048023000e)) (q (w 0xda44318a4c8007 0x39c172814f003f 0xd4c498803381ca 0x217c0c2875704fa) (w 0x2bc09b8ae91286 0x3a0c1a9403b8dde 0x1362a887570083 0x75c0fa890d075d))) (q (q (w 0x3754027c16f029e 0x15e0048ae910ae 0x17605681a103b5 0x17e3ab81ab125e) (w 0x15c02f80e5009d 0x2bc09b82b50fc6 0x24001803b0dde 0xccc016404f800e)) (q (w 0x5d44e1875704fa 0xdc0708dd516be 0x15d423c80430f5e 0x2bc09b8707009e) (w 0xc01d81ab0dde 0x7a016c0070012 0x3a0c172814f0602 0x37544d5875704fa)))))) (q (q (q (q (q (w 0x2ba42a8800710ae 0x2437780af026e 0x9f4019805e803f 0x1bbc05781370eae) (w 0xb42e8801f030a 0x8c01d8ae9009a 0x7e00380090006 0x1c33480c10045)) (q (w 0x9f47418bb6805b 0x218407389f50eae 0x13400f89330bea 0x240038ae9005a) (w 0xa8200fc0030aa2 0x2c401c88f105ae 0xbc11b81d301ae 0x1d5c47981ab0cd2))) (q (q (w 0xb943d2800704fa 0x23ac6f6885101ca 0x17448e402f8012 0x23ac6f68851005e) (w 0x24011875706b6 0x23b400388f30356 0xc25f801f0e6a 0x18c62685928007)) (q (w 0x7e0d880db0c42 0x162001c1cb0005 0x1494735879100d2 0x54c3b38587033a) (w 0x34c7e98a6d0022 0x37cc057895501c2 0x2ba41078137021a 0x1fa017c6ef0492)))) (q (q (q (w 0x77408081e309e6 0x18d441883330206 0x23ac28a899d0022 0x2b1c28f8da90306) (w 0x23cc13788ef0356 0x240038669005e 0x12fc001849f0e2a 0x54c0338e6a805f)) (q (w 0x7aa019c1370dde 0x5d40198bad0eae 0x67429280690b0e 0x29b400883331a42) (w 0x2bc07080d31fa6 0x2ba4107810d1be6 0x154433486ef0e0e 0x5746c080168023))) (q (q (w 0x12fc01785510022 0x127c0118009000e 0x211a001c1cb0006 0x2f4c4a7886b0156) (w 0x1bc050401184fa 0x5c0c08010802f 0x21ac0c180251232 0x6ac00986df08fe)) (q (w 0x19a405e87070016 0x8c0e580cd15d2 0x18c133896c8023 0x31b414b8039073e) (w 0x40c0df85390162 0xda419982c1057e 0x24f454f80e7034a 0x257c3ab818f06a6))))) (q (q (q (q (w 0xa1c574886b0022 0x6ac13e81cb019a 0x8c33480bd0026 0xc03b8009000e) (w 0xc475640118046 0xb8200bc987124e 0x964b789110062 0x1a9435c857118a5)) (q (w 0x784067854d0a8a 0x8c006820f03da 0x3632686d90356 0x9f40db814317c5) (w 0x47400381ab04de 0x6ac36c864d001a 0x1c37284cf004a 0x127c00180090046))) (q (q (w 0xd4479400d8022 0x9f41a481cb03a6 0x3c29f87431bae 0x1c1c0038017001a) (w 0xe00880030012 0x1a24348842d1f21 0x242a004c0f30c3a 0xadc25f80e3008e)) (q (w 0x340698278801b 0x12fc29682f7140a 0x15b40918093056e 0x3601185cb050e) (w 0x2dc450387f105dd 0x38c05482ab13e2 0x24c15b84bf050e 0x32841808064801f)))) (q (q (q (w 0x270c199833506d2 0x3c07080d3024a 0x15b4091800d02ea 0x21a43a6800910ba) (w 0x12fc14385cb0a5a 0x12240118093056e 0xd74048401184fa 0x40c0df803f003e)) (q (w 0xc0442285a10a2e 0x3d2c19682c1057e 0x2a4155807b05ce 0xa1c2e5852d01c6) (w 0x60c01180930006 0x5e00380f30a0e 0x38415b84bf00f9 0x45c042401f81a6))) (q (q (w 0x1cc279801d0642 0x760c1829700e2 0x74279802100fd 0x270c5368333037e) (w 0x7c56981250a0a 0x141c13e80f3002e 0x5e011800b000e 0x32840d38bf3145d)) (q (w 0x34c09289c3066a 0x34091800f01c2 0xa1c2e5852d0ada 0x3615b84bf0046) (w 0x2c283801712d5 0x122400680110046 0x8c00180070016 0x157c10b8168801b))))))) (q (q (q (q (q (q (w 0xda405180b100a2 0xca413e81830a0e 0x344a688590e9a 0xc2e580070126) (w 0x3615b84bf0046 0x2544007c0f302d5 0xccc1608b5f0b76 0xc241818c410f5e)) (q (w 0xbd4155883b0602 0xadc25f828701ba 0xccc07280448023 0xc841b480a3082a) (w 0x13d428483290a0e 0x9f4008885b1d06 0x1c006895d0e9a 0x172c29687150b36))) (q (q (w 0x360118003050e 0x118465d830100a5 0x1a440bc84bf1062 0x1d3430e80090396) (w 0x1ec1c980f304fa 0x21a43a680088023 0x2613e801101ba 0x2ec3b7807902a1)) (q (w 0x324c3be83090f5a 0x15b45c082771976 0x5e467d8a0516ea 0x72c25f885111e2) (w 0x24011807b0b96 0x72c12d40099f6a 0x1c00480118016 0x2601180030b96)))) (q (q (q (w 0x172c004811b0021 0x3ec400680230006 0x33ec4304009801a 0x169400582bd0a0e) (w 0x25144c189550e3a 0x17e42fa85f70e6a 0x8c00185cb0012 0x3cc0b583688013)) (q (w 0x1444d5896b0602 0x18404e89cd1276 0x1c5401185cb0b36 0x3613e87570aa2) (w 0xc9c428841501f1 0x13e403580e50a02 0x341c98f7f097e 0x2400180c9000e))) (q (q (w 0xccc64e8f968013 0x141c0c3836910d6 0x241c08283010ece 0x364c38927050e) (w 0x34008c1cb0199 0x4d4423806900da 0x3f1403a807b025e 0x4c01e80c712be)) (q (w 0x9c05e8bf704fa 0xc00386690012 0xc1404340098046 0x5e1438e4e801b) (w 0x322c34f847b05fd 0x16c2c4814b0ada 0x4dc3778d03002e 0x8c14385cb0a5a))))) (q (q (q (q (w 0x7e0f28a44803b 0xa42dd83d5088e 0x11c00e8b5f0252 0x172c29687af002e) (w 0x1bbc6818137050e 0x365dc8023001a 0x16ec1ea844b003d 0x2d7c094817f0052)) (q (w 0x1ebc00e8791008e 0x172c29682e50f66 0x340c5748137050e 0x5a00ec0230dde) (w 0x344aa801d08f2 0xa1c29681371a06 0x3637780230b96 0x111c30880b90035))) (q (q (w 0x1e644ce8c57148a 0x1ecc3d78ec7048a 0x1e9417287350b96 0x28fc2c840178046) (w 0x15b447880f30d9a 0x69400b81cf0ad6 0x5e01186ef0b96 0x91425780df0261)) (q (w 0x1a6c0e787b30f5e 0x8c2e58b8f055a 0x72c00b401b8e6a 0x19a400686ef0036) (w 0xc3d282e5000e 0x29fc04140178012 0x1c33480170146 0xc3d286ef0fae)))) (q (q (q (w 0x73c0e340178012 0xdbc00283730b4e 0x172c17287a5002e 0x3439a86ef0046) (w 0x1c33480030012 0x26741d480fc802f 0x172c3d98ec70ece 0x281450a8eea8037)) (q (w 0x146c0b0401f888e 0x190c4fa89eb138a 0x8c2e586ef003e 0x6c3778d82803f) (w 0x38439a801f08f2 0x5c68a802301a6 0x19a40018009001a 0x19a40068fb1000e))) (q (q (w 0x3600380090006 0xc042fa8ced06d1 0x2ba47418907003a 0x24cc23c8ca0802f) (w 0x5c07280e101a6 0x2ba46818e8306a6 0x19a4143852d026e 0x9f437780230b96)) (q (w 0xd3a00bc7570aa2 0x31c430181a308ba 0x1fe4320852709a6 0x3b1c3d989f5133a) (w 0x6e39a85510dde 0x2b9c1558e8314ad 0x27d419986010d36 0x1d5c2a8801b0c86)))))) (q (q (q (q (q (w 0x8c2e587a505ca 0x3eba00dc01704fa 0x6c07280dd0082 0x15440168757002e) (w 0x240018007001a 0x111c5a5815a801b 0x16ec40b8c9707aa 0x3284212802900da)) (q (w 0x87c14382e50b96 0x5e011890713fa 0x4440538d4f0981 0x1b342c882270c42) (w 0xe7c4b6856b01e6 0x16a459b85a50666 0x8dc0e182471446 0x58c0818105002e))) (q (q (w 0x249c2e5800b08fe 0x2ba44358287130e 0x69433480bd0026 0x241c18089fd043e) (w 0x3c4b6400b8046 0xd4c1b4893d14fe 0xc04005895f0eae 0x166c574890707d6)) (q (w 0x19a405e801304fa 0x2e01180110046 0x281440986170e15 0x4945af8213166e) (w 0x32842c481c3048e 0x34c07080230b96 0xa1c6c58479050e 0x1d5c0c78352801f)))) (q (q (q (w 0x257c00780108037 0x37449e886b0036 0x249c4c3800b01ca 0x2400680bd0026) (w 0x8c00180070cd2 0x2a40bc81348013 0x1a7434c823f1096 0x147c5188b071a3e)) (q (w 0x304c02482550b96 0x2572005c023074a 0x2c1c4400da042 0x304c2e581e70092) (w 0x2e0118255074a 0x3e28f8ebf1635 0x234008c3890045 0x172c0f3800b001e))) (q (q (w 0x8c12a83a51826 0x3e14688fc8017 0x1a6c2b6879b1d99 0x42c036884b0ece) (w 0x172c4db812f026a 0x241a009c0231152 0xa1c08689fd0aca 0x6c0e5800e8037)) (q (w 0x5a007c49f0046 0x22a42e58df3138a 0x5e01183a51826 0xac2a98f8f0559) (w 0x172c03683d107a6 0x6f200dc3a50046 0x1e6c3ad87dd00d2 0x12c00c401d8f2a))))) (q (q (q (q (w 0x1a7454b85a71642 0x172c0d682ad0d36 0x7e01183a51826 0x2b8400d801d0616) (w 0x3c172801701da 0x172c0f3866902f2 0x8c1d28c131152 0x152007c0130016)) (q (w 0x2fdc008800d1a36 0x8c2e581e70cd2 0x16c10f8588801b 0x22a408689fd120e) (w 0x8c17283a51826 0x2a5c00c85a68023 0xabc156830b0d36 0x403683d10056))) (q (q (w 0xb941d28c130b96 0x1c5c05940018046 0x400e801f0616 0xe94172801101da) (w 0x8c45485cb03ce 0x4007800c8003 0x2d2000c00b0cd2 0x2bb44e2847717d6)) (q (w 0x37cc1598ac31636 0x22a41d285cb021a 0x85405a400d8046 0x2bb434c84770846) (w 0xe942e58b1b1642 0x3aa2007c0231152 0x3c08580150432 0x2c00080e1001a)))) (q (q (w 0x172c0f383a50cd2 0x1e9432440018046 0x90c3d481c71042 0x2a5c2d38e8d05ca) (w 0x33ac06a8d0f1aa6 0x41ed800506e6 0x19a400483a51826 0x8c00185cb000e)) (w 0x11e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h12 h20 h28 h32 h36 h44 h58 h59 h64 h79 h92 h96 h100 h110 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3754,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z287,Z3995,Z287,Z287⟩,(R u96 Z1228 96),(R u121 Z2096 121),Z2901⟩,⟨⟨(R Z511 u76 76),Z4081,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1500,(R u110 Z2371 110),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z805 79),Z4157,(R u79 Z805 79),(R u79 Z805 79)⟩,(R u36 Z1724 36),(R (R Z2563 u58 58) u178 178),Z3443⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1083 21),(R u37 Z1971 37),Z2792⟩,⟨⟨(R Z374 u136 136),Z4011,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1288,Z2181,(R u121 Z2930 121)⟩,⟨⟨Z558,Z4098,Z558,Z558⟩,(R u96 Z1538 96),Z2390,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1770 36),Z2613,Z3500⟩⟩,⟨⟨⟨Z87,Z3914,Z87,Z87⟩,(R u21 Z1141 21),(R u36 Z2016 36),Z2823⟩,⟨⟨(R u65 Z434 65),(R Z4029 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2222,(R u121 Z2973 121)⟩,⟨⟨(R u79 Z648 79),Z4125,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u96 (R u79 Z1585 79) 96),Z2420,(R u96 Z3297 96)⟩,⟨Z953,(R u36 Z1821 36),Z2648,Z3551⟩⟩,⟨⟨⟨Z139,Z3955,Z139,Z139⟩,(R (R Z1208 u20 20) u32 32),Z2053,Z2854⟩,⟨⟨(R u12 Z473 12),Z4047,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u92 Z1435 92),(R u110 (R u101 Z2310 101) 110),(R u121 Z3040 121)⟩,⟨⟨(R u79 Z756 79),Z4141,(R u79 Z756 79),(R u79 Z756 79)⟩,(R u96 (R u92 Z1643 92) 96),(R u110 Z2473 110),Z3321⟩,⟨Z1022,(R u37 Z1885 37),Z2684,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3765,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),(R u110 (R u101 Z1936 101) 110),Z2766⟩,⟨⟨(R Z298 u69 69),Z3999,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1242 57),Z2117,Z2907⟩,⟨⟨(R u12 Z520 12),Z4085,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1517,(R u110 Z2375 110),Z3167⟩,⟨⟨(R u79 Z812 79),Z4161,(R u79 Z812 79),(R u79 Z812 79)⟩,(R u36 Z1728 36),Z2579,Z3469⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3896,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1106 85),(R u101 Z1985 101),Z2796⟩,⟨⟨Z400,Z4015,Z400,Z400⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2934 121)⟩,⟨⟨(R u12 Z570 12),Z4102,(R u12 Z570 12),(R u12 Z570 12)⟩,(R u96 Z1542 96),(R Z2406 u15 15),Z3258⟩,⟨Z903,(R u36 Z1775 36),(R (R Z2619 u59 59) u179 179),Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3941,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1154 u151 151),(R u36 Z2023 36),Z2830⟩,⟨⟨(R u65 Z446 65),(R Z4033 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1372 92),Z2261,(R u121 Z2978 121)⟩,⟨⟨Z671,Z4129,Z671,Z671⟩,(R u96 (R u79 Z1589 79) 96),(R u79 Z2426 79),Z3301⟩,⟨(R Z959 u20 20),(R u36 Z1831 36),(R u36 Z2653 36),Z3603⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3959,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u96 Z1216 96),(R Z2060 u100 100),Z2859⟩,⟨⟨Z478,Z4052,Z478,Z478⟩,(R u21 Z1449 21),(R u101 Z2322 101),(R u92 Z3098 92)⟩,⟨⟨(R u79 Z771 79),Z4145,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u96 Z1656 96),Z2486,Z3326⟩,⟨Z1028,(R u101 Z1891 101),(R Z2696 u100 100),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1069 85),(R u110 (R u101 Z1940 101) 110),Z2770⟩,⟨⟨(R u79 Z334 79),Z4003,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1256,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2911⟩,⟨⟨Z532,Z4089,Z532,Z532⟩,(R Z1521 u32 32),(R u110 Z2379 110),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R u96 Z823 96),Z4165,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1755,Z2589,Z3473⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),(R u101 Z1995 101),Z2803⟩,⟨⟨Z404,(R Z4020 u20 20),Z404,Z404⟩,(R u92 Z1316 92),Z2205,(R u121 Z2938 121)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4117,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,Z1546,Z2411,Z3262⟩,⟨Z922,Z1808,Z2639,Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3945,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),(R u36 Z2029 36),Z2839⟩,⟨⟨(R u12 Z460 12),Z4039,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u96 (R u92 Z1421 92) 96),(R (R Z2275 u76 76) u100 100),(R u121 Z2982 121)⟩,⟨⟨(R (R Z693 u46 46) u142 142),Z4133,(R (R Z693 u46 46) u142 142),(R (R Z693 u46 46) u142 142)⟩,(R u79 Z1596 79),Z2435,Z3307⟩,⟨Z972,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u36 Z2661 36),Z3610⟩⟩,⟨⟨⟨Z173,Z3983,Z173,Z173⟩,Z1220,(R u57 Z2067 57),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z492,Z4057,Z492,Z492⟩,(R u21 Z1461 21),(R u110 Z2361 110),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z775 79),Z4149,(R u79 Z775 79),(R u79 Z775 79)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3375⟩,⟨(R u92 Z1033 92),(R u101 Z1896 101),Z2700,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1077 21),(R u37 Z1960 37),Z2777⟩,⟨⟨(R Z349 u69 69),Z4007,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1274 121),Z2158,(R u57 Z2926 57)⟩,⟨⟨Z554,Z4094,Z554,Z554⟩,(R u96 Z1530 96),Z2383,Z3231⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1760 u100 100),Z2593,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),(R u101 Z1999 101),Z2812⟩,⟨⟨(R u1 Z415 1),(R Z4025 u20 20),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1353,Z2218,(R u121 Z2942 121)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4121,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R (R Z1574 u15 15) u32 32),(R u79 Z2415 79),Z3293⟩,⟨Z929,(R Z1813 u100 100),Z2644,Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3951,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1180,Z2046,Z2849⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,(R u96 (R u92 Z1427 92) 96),(R u37 Z2291 37),(R u121 Z3036 121)⟩,⟨⟨(R u110 Z710 110),Z4137,(R u110 Z710 110),(R u110 Z710 110)⟩,(R u96 (R u92 Z1633 92) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3311⟩,⟨Z988,(R u37 Z1875 37),Z2677,Z3632⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3989,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1224,(R u57 Z2080 57),Z2889⟩,⟨⟨Z505,Z4061,Z505,Z505⟩,(R u85 Z1488 85),(R u110 Z2367 110),(R u121 Z3132 121)⟩,⟨⟨(R u12 Z790 12),Z4153,(R u12 Z790 12),(R u12 Z790 12)⟩,(R u101 (R u65 Z1703 65) 101),Z2548,Z3422⟩,⟨(R u21 Z1046 21),Z1905,(R u37 (R u21 Z2720 21) 37),Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3755,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R u110 (R u101 Z1933 101) 110),Z2753⟩,⟨⟨Z288,Z3996,Z288,Z288⟩,Z1231,(R u121 Z2100 121),Z2902⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,Z1506,(R u110 Z2372 110),(R u121 Z3150 121)⟩,⟨⟨(R u96 (R u79 Z806 79) 96),Z4158,(R u96 (R u79 Z806 79) 96),(R u96 (R u79 Z806 79) 96)⟩,(R u36 Z1725 36),(R (R Z2565 u58 58) u178 178),Z3445⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z2793⟩,⟨⟨(R Z378 u136 136),Z4012,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1293,Z2188,(R u121 Z2931 121)⟩,⟨⟨(R Z562 u76 76),Z4099,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u96 Z1539 96),Z2394,Z3239⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1771 36),(R (R Z2615 u59 59) u179 179),Z3501⟩⟩,⟨⟨⟨Z88,Z3915,Z88,Z88⟩,(R u21 Z1142 21),(R u36 Z2017 36),Z2824⟩,⟨⟨(R u65 Z437 65),(R Z4030 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2250,(R u121 Z2974 121)⟩,⟨⟨(R u79 Z656 79),Z4126,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u96 Z1586 96),(R u79 Z2421 79),Z3298⟩,⟨Z954,(R u36 Z1822 36),Z2649,Z3560⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R u96 Z1213 96),Z2057,Z2855⟩,⟨⟨(R u12 Z474 12),Z4048,(R u12 Z474 12),(R u12 Z474 12)⟩,(R u96 (R u92 Z1438 92) 96),(R u110 (R u101 Z2311 101) 110),(R u121 Z3041 121)⟩,⟨⟨(R u79 Z759 79),Z4142,(R u79 Z759 79),(R u79 Z759 79)⟩,(R u96 (R u92 Z1644 92) 96),(R u110 Z2474 110),Z3322⟩,⟨(R u92 Z1023 92),(R u37 (R Z1888 u5 5) 37),Z2686,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1065 85),(R u101 Z1937 101),Z2767⟩,⟨⟨Z300,Z4000,Z300,Z300⟩,(R u57 Z1245 57),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2908⟩,⟨⟨(R u12 Z521 12),Z4086,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1518,(R u110 Z2376 110),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R u96 (R u79 Z813 79) 96),Z4162,(R u96 (R u79 Z813 79) 96),(R u96 (R u79 Z813 79) 96)⟩,Z1729,Z2583,Z3470⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),(R u101 Z1986 101),Z2797⟩,⟨⟨Z401,Z4016,Z401,Z401⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2935 121)⟩,⟨⟨(R u12 Z576 12),Z4114,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1543,(R Z2407 u15 15),Z3259⟩,⟨(R Z904 u20 20),Z1782,Z2626,Z3517⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3942,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u36 Z2024 36),Z2832⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1376 92),(R (R Z2271 u76 76) u100 100),(R u121 Z2979 121)⟩,⟨⟨Z674,Z4130,Z674,Z674⟩,(R u79 Z1591 79),(R u79 Z2427 79),(R u96 Z3303 96)⟩,⟨Z969,(R u36 Z1834 36),(R u36 Z2655 36),Z3604⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3960,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u96 Z1217 96),(R Z2062 u100 100),Z2860⟩,⟨⟨Z479,Z4054,Z479,Z479⟩,(R u21 Z1452 21),(R u110 Z2356 110),Z3099⟩,⟨⟨(R u79 Z772 79),Z4146,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1659,Z2488,Z3327⟩,⟨(R u92 Z1029 92),(R u101 Z1892 101),(R Z2697 u100 100),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),(R u101 Z1941 101),Z2771⟩,⟨⟨(R u79 Z335 79),Z4004,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1265 121),(R u110 Z2144 110),(R u57 Z2923 57)⟩,⟨⟨(R Z538 u15 15),Z4090,(R Z538 u15 15),(R Z538 u15 15)⟩,(R Z1524 u32 32),(R u110 Z2380 110),Z3206⟩,⟨⟨Z830,Z4166,Z830,Z830⟩,Z1757,Z2590,Z3475⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3904,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),(R u101 Z1996 101),Z2804⟩,⟨⟨Z405,(R Z4021 u20 20),Z405,Z405⟩,(R u92 Z1328 92),Z2206,(R u121 Z2939 121)⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4118,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,Z1553,(R u79 Z2412 79),Z3263⟩,⟨Z924,Z1809,Z2641,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3947,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),(R u36 Z2030 36),Z2840⟩,⟨⟨(R u12 Z462 12),Z4040,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u92 Z1422 92),Z2276,(R u121 Z3026 121)⟩,⟨⟨(R u110 Z704 110),Z4134,(R u110 Z704 110),(R u110 Z704 110)⟩,Z1597,Z2444,(R u96 Z3308 96)⟩,⟨Z980,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u36 Z2664 36),Z3611⟩⟩,⟨⟨⟨Z179,Z3984,Z179,Z179⟩,Z1221,(R u57 Z2070 57),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z495,Z4058,Z495,Z495⟩,(R Z1470 u157 157),(R u110 Z2362 110),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z776 79),Z4150,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u37 (R u1 Z1678 1) 37),Z2537,Z3385⟩,⟨(R u92 Z1035 92),(R u101 Z1898 101),(R u37 (R u21 Z2710 21) 37),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3821,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),(R u37 Z1961 37),Z2778⟩,⟨⟨Z353,Z4008,Z353,Z353⟩,(R u121 Z1277 121),(R u110 Z2160 110),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z555 79),Z4095,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1532,Z2385,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1761 u100 100),Z2594,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),(R u101 Z2000 101),Z2813⟩,⟨⟨(R u1 Z417 1),(R Z4026 u20 20),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1355,Z2219,(R u121 Z2943 121)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4122,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R (R Z1577 u15 15) u32 32),Z2416,(R u96 Z3294 96)⟩,⟨Z930,(R Z1814 u100 100),Z2645,Z3547⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2047,Z2850⟩,⟨⟨(R u12 Z470 12),Z4044,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u92 Z1429 92),(R (R Z2299 u46 46) u173 173),(R u121 Z3037 121)⟩,⟨⟨(R u110 Z715 110),Z4138,(R u110 Z715 110),(R u110 Z715 110)⟩,(R u96 (R u92 Z1637 92) 96),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3317⟩,⟨(R u92 Z1017 92),(R u37 Z1878 37),Z2678,Z3635⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3990,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u96 Z1225 96),(R u57 Z2083 57),Z2891⟩,⟨⟨(R Z506 u76 76),Z4062,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u85 Z1490 85),(R u110 Z2368 110),(R u121 Z3137 121)⟩,⟨⟨Z792,Z4154,Z792,Z792⟩,(R u101 (R u65 Z1704 65) 101),Z2551,Z3425⟩,⟨(R u21 Z1048 21),(R u37 Z1906 37),(R u101 (R u85 Z2736 85) 101),Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1061 85),(R u101 Z1934 101),Z2764⟩,⟨⟨Z291,Z3997,Z291,Z291⟩,Z1235,(R u121 Z2102 121),Z2904⟩,⟨⟨(R u12 Z515 12),Z4083,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1507,(R u110 Z2373 110),Z3155⟩,⟨⟨(R u79 Z807 79),Z4159,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u36 Z1726 36),(R (R Z2567 u58 58) u178 178),Z3447⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u37 Z1974 37),Z2794⟩,⟨⟨Z383,Z4013,Z383,Z383⟩,Z1294,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2932 121)⟩,⟨⟨(R u12 Z566 12),Z4100,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u96 Z1540 96),Z2399,Z3240⟩,⟨Z883,(R u36 Z1773 36),(R (R Z2616 u59 59) u179 179),Z3503⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3916,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1143 21),Z2019,Z2827⟩,⟨⟨(R u65 Z440 65),(R Z4031 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2252,(R u121 Z2975 121)⟩,⟨⟨(R u79 Z657 79),Z4127,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u96 (R u79 Z1587 79) 96),(R u79 Z2424 79),(R u96 Z3299 96)⟩,⟨Z956,(R u36 Z1825 36),(R u36 Z2650 36),Z3598⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3957,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1214,(R Z2058 u100 100),Z2856⟩,⟨⟨(R u12 Z475 12),Z4049,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u92 (R Z1444 u76 76) 92),(R u101 Z2316 101),Z3052⟩,⟨⟨(R u79 Z764 79),Z4143,(R u79 Z764 79),(R u79 Z764 79)⟩,(R u96 (R u92 Z1645 92) 96),(R u110 Z2475 110),Z3323⟩,⟨(R u92 Z1024 92),(R u101 Z1889 101),Z2688,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u101 Z1938 101),Z2768⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4001,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u57 Z1248 57),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2909⟩,⟨⟨(R u12 Z522 12),Z4087,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1519,(R u110 Z2377 110),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u96 Z817 96),Z4163,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1732,Z2586,Z3471⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3900 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),(R u101 Z1987 101),Z2798⟩,⟨⟨Z402,(R Z4017 u20 20),Z402,Z402⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2198,(R u121 Z2936 121)⟩,⟨⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z4115,(R (R (R u12 Z587 12) u44 44) u140 140),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,Z1544,(R Z2408 u15 15),Z3260⟩,⟨(R Z906 u20 20),Z1785,Z2630,Z3519⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3943 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1159 85),Z2025,Z2837⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,Z1384,(R (R Z2273 u76 76) u100 100),(R u121 Z2980 121)⟩,⟨⟨Z677,Z4131,Z677,Z677⟩,Z1592,(R u79 Z2428 79),(R u96 Z3305 96)⟩,⟨Z970,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2658,Z3608⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z3981 u20 20),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1218,(R Z2063 u100 100),Z2862⟩,⟨⟨Z484,Z4055,Z484,Z484⟩,(R u21 Z1455 21),(R u110 Z2358 110),Z3105⟩,⟨⟨(R u79 Z773 79),Z4147,(R u79 Z773 79),(R u79 Z773 79)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3328⟩,⟨(R u92 Z1030 92),(R u101 Z1894 101),(R Z2698 u100 100),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1958,Z2774⟩,⟨⟨Z336,Z4005,Z336,Z336⟩,(R u121 Z1268 121),(R u110 Z2154 110),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z550 79),Z4092,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u96 Z1527 96),(R u110 Z2381 110),Z3211⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4167,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1758,Z2591,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3905,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,(R u101 Z1997 101),Z2806⟩,⟨⟨Z406,(R Z4023 u20 20),Z406,Z406⟩,Z1339,Z2211,(R u121 Z2940 121)⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4119,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,Z1566,Z2413,Z3291⟩,⟨Z925,Z1810,Z2642,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3948,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),Z2031,Z2841⟩,⟨⟨(R u12 Z463 12),Z4041,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u92 Z1424 92),(R u37 Z2287 37),(R u121 Z3027 121)⟩,⟨⟨(R u110 Z706 110),Z4135,(R u110 Z706 110),(R u110 Z706 110)⟩,(R u79 Z1598 79),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R u96 Z3309 96)⟩,⟨Z981,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2674,Z3612⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3985,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u96 Z1222 96),(R u57 Z2074 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z502,Z4059,Z502,Z502⟩,(R u85 Z1484 85),(R u110 Z2365 110),(R u57 Z3117 57)⟩,⟨⟨Z777,Z4151,Z777,Z777⟩,(R u101 (R u65 Z1692 65) 101),Z2541,Z3415⟩,⟨Z1038,(R u101 Z1901 101),(R u37 (R u21 Z2716 21) 37),Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1080 21),(R u37 Z1969 37),Z2790⟩,⟨⟨Z370,Z4009,Z370,Z370⟩,(R u121 Z1280 121),Z2167,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z556 79),Z4096,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1533,Z2387,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1762 u100 100),Z2607,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3912,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),Z2009,Z2814⟩,⟨⟨(R u1 Z421 1),(R Z4027 u20 20),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1358,Z2220,(R u121 Z2944 121)⟩,⟨⟨(R u79 Z645 79),Z4123,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u96 (R u79 Z1582 79) 96),(R u79 Z2417 79),Z3295⟩,⟨Z934,(R Z1815 u100 100),Z2646,Z3548⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3953,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1192,Z2051,Z2851⟩,⟨⟨(R u12 Z471 12),Z4045,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u96 (R u92 Z1431 92) 96),(R u110 (R u101 Z2304 101) 110),(R u121 Z3038 121)⟩,⟨⟨(R u110 Z717 110),Z4139,(R u110 Z717 110),(R u110 Z717 110)⟩,(R u96 (R u92 Z1639 92) 96),(R u110 Z2462 110),Z3318⟩,⟨Z1018,(R u37 Z1879 37),Z2680,Z3639⟩⟩,⟨⟨⟨Z284,Z3991,Z284,Z284⟩,(R u96 Z1226 96),Z2086,Z2893⟩,⟨⟨(R Z508 u76 76),Z4063,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u85 Z1493 85),(R u110 Z2369 110),(R u121 Z3138 121)⟩,⟨⟨(R u12 Z795 12),Z4155,(R u12 Z795 12),(R u12 Z795 12)⟩,Z1712,Z2560,Z3427⟩,⟨(R u21 Z1050 21),(R u37 Z1908 37),(R u101 (R u85 Z2742 85) 101),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1062 85),(R u101 Z1935 101),Z2765⟩,⟨⟨(R Z296 u69 69),Z3998,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1239 57),(R u121 Z2106 121),Z2906⟩,⟨⟨(R u12 Z516 12),Z4084,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1510,(R u110 Z2374 110),Z3158⟩,⟨⟨(R u96 (R u79 Z811 79) 96),Z4160,(R u96 (R u79 Z811 79) 96),(R u96 (R u79 Z811 79) 96)⟩,(R u36 Z1727 36),Z2577,Z3449⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1105 85),(R Z1983 u167 167),Z2795⟩,⟨⟨Z386,Z4014,Z386,Z386⟩,Z1305,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2933 121)⟩,⟨⟨(R u12 Z567 12),Z4101,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u96 Z1541 96),(R Z2404 u15 15),Z3242⟩,⟨Z901,(R u36 Z1774 36),(R (R Z2618 u59 59) u179 179),Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3917,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1144 21),(R u36 Z2022 36),Z2829⟩,⟨⟨(R u65 Z443 65),(R Z4032 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1369 92),Z2255,(R u121 Z2977 121)⟩,⟨⟨(R Z669 u69 69),Z4128,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1588 96),Z2425,(R u96 Z3300 96)⟩,⟨(R Z957 u20 20),(R u36 Z1828 36),Z2652,Z3602⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3958,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1215,(R Z2059 u100 100),Z2858⟩,⟨⟨Z476,Z4051,Z476,Z476⟩,Z1447,(R u101 Z2317 101),(R u92 Z3087 92)⟩,⟨⟨(R u79 Z767 79),Z4144,(R u79 Z767 79),(R u79 Z767 79)⟩,(R u96 (R u92 Z1650 92) 96),(R u110 Z2476 110),Z3325⟩,⟨(R u92 Z1026 92),(R u101 Z1890 101),Z2691,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),(R u110 (R u101 Z1939 101) 110),Z2769⟩,⟨⟨(R u79 Z331 79),Z4002,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1251 57),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2910⟩,⟨⟨Z528,Z4088,Z528,Z528⟩,Z1520,(R u110 Z2378 110),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨⟨(R u96 Z819 96),Z4164,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1737,Z2588,Z3472⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3901,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),(R u101 Z1988 101),Z2802⟩,⟨⟨Z403,(R Z4018 u20 20),Z403,Z403⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2201,(R u121 Z2937 121)⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4116,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,Z1545,Z2409,Z3261⟩,⟨Z921,Z1791,Z2636,Z3521⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R u36 Z2028 36),Z2838⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,Z1393,(R (R Z2274 u76 76) u100 100),(R u121 Z2981 121)⟩,⟨⟨Z683,Z4132,Z683,Z683⟩,(R u79 Z1595 79),Z2429,(R u96 Z3306 96)⟩,⟨Z971,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u36 Z2659 36),Z3609⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z3982 u20 20),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u96 Z1219 96),Z2064,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z491,Z4056,Z491,Z491⟩,(R u21 Z1456 21),(R u110 Z2359 110),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z774 79),Z4148,(R u79 Z774 79),(R u79 Z774 79)⟩,(R u37 (R u1 Z1672 1) 37),Z2511,Z3372⟩,⟨Z1031,(R u101 Z1895 101),(R Z2699 u100 100),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u37 Z1959 37),Z2776⟩,⟨⟨(R u79 Z346 79),Z4006,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1271 121),(R u110 Z2155 110),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z551 79),Z4093,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u96 Z1529 96),Z2382,Z3227⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1759 u100 100),Z2592,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3907,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R u101 Z1998 101),Z2811⟩,⟨⟨(R u1 Z408 1),(R Z4024 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1341,Z2217,(R u121 Z2941 121)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4120,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1571,Z2414,Z3292⟩,⟨Z927,Z1811,Z2643,Z3545⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3950,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),Z2045,Z2842⟩,⟨⟨Z465,Z4042,Z465,Z465⟩,(R u96 (R u92 Z1425 92) 96),(R u37 Z2290 37),(R u121 Z3028 121)⟩,⟨⟨(R u110 Z707 110),Z4136,(R u110 Z707 110),(R u110 Z707 110)⟩,(R u79 Z1599 79),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R u96 Z3310 96)⟩,⟨Z983,(R u37 Z1873 37),Z2675,Z3613⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3986,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u96 Z1223 96),(R u57 Z2076 57),Z2887⟩,⟨⟨Z503,Z4060,Z503,Z503⟩,(R u85 Z1487 85),(R u110 Z2366 110),(R u57 Z3118 57)⟩,⟨⟨(R u12 Z788 12),Z4152,(R u12 Z788 12),(R u12 Z788 12)⟩,(R u101 (R u65 Z1698 65) 101),Z2547,Z3417⟩,⟨(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2719 21) 37),Z3701⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,(R u21 Z1081 21),(R u37 Z1970 37),Z2791⟩,⟨⟨Z371,Z4010,Z371,Z371⟩,Z1282,Z2170,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z557 79),Z4097,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u96 Z1537 96),Z2388,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,Z2610,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3913,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),Z2011,Z2815⟩,⟨⟨(R Z429 u137 137),(R Z4028 u20 20),(R Z429 u137 137),(R Z429 u137 137)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2221,(R u121 Z2945 121)⟩,⟨⟨(R u79 Z647 79),Z4124,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u96 Z1583 96),(R u79 Z2418 79),Z3296⟩,⟨Z936,(R u36 Z1819 36),Z2647,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3954,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1203 u20 20) u32 32),Z2052,Z2852⟩,⟨⟨(R u12 Z472 12),Z4046,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u96 (R u92 Z1433 92) 96),(R u110 (R u101 Z2307 101) 110),(R u121 Z3039 121)⟩,⟨⟨Z718,Z4140,Z718,Z718⟩,(R u96 Z1640 96),(R u110 Z2472 110),Z3319⟩,⟨(R u92 Z1020 92),(R u37 Z1880 37),Z2682,Z3641⟩⟩,⟨⟨⟨Z285,Z3992,Z285,Z285⟩,Z1227,(R u121 Z2093 121),Z2899⟩,⟨⟨(R Z509 u76 76),Z4064,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1496,(R u110 Z2370 110),(R u121 Z3143 121)⟩,⟨⟨(R (R Z801 u15 15) u32 32),Z4156,(R (R Z801 u15 15) u32 32),(R (R Z801 u15 15) u32 32)⟩,(R u36 Z1723 36),(R (R Z2562 u58 58) u178 178),Z3428⟩,⟨(R u21 Z1052 21),(R u37 Z1911 37),(R u101 (R u85 Z2745 85) 101),Z3753⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
