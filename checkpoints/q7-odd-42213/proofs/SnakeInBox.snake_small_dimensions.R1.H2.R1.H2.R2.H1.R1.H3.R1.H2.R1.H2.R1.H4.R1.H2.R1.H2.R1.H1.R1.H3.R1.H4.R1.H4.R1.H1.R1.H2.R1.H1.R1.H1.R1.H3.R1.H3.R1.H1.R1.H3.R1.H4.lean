import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2741185 : Store4 := (node (node (node (node (node (lf 57349) (lf 12282405043) (lf 1843297) (lf 16107724912)) (node (lf 792713258540826760) (lf 69823216672815) (lf 140203907735783) (lf 792713258540826760)) (node (lf 972878684850667656) (lf 1679437) (lf 141304359002353) (lf 972878684850667656)) (node (lf 26391030841380) (lf 5839044630) (lf 123155503644696) (lf 26391030841380))) (node (node (lf 2483200005) (lf 34638307581975) (lf 130307497435301) (lf 131955757547606)) (node (lf 10268876947) (lf 17114325167) (lf 9445818464106941382832) (lf 10268876947)) (node (lf 14966546575) (lf 4058707078566841466894) (lf 3350935) (lf 14966546575)) (node (lf 1532067) (lf 123159866687700) (lf 14362632278) (lf 1532067))) (node (node (lf 11208351879) (lf 12416639145) (lf 9076843046387410583718) (lf 2064491)) (node (lf 1237015) (lf 125908377247941) (lf 16577781975) (lf 1237015)) (node (lf 1351717) (lf 62128917192721) (lf 3227975) (lf 1351717)) (node (lf 7449485359) (lf 14832853205) (lf 123156577386536) (lf 7449485359))) (node (node (lf 84122371432583) (lf 1548475) (lf 1639370194860736556) (lf 84122371432583)) (node (lf 12282159239) (lf 4765294601) (lf 1153060609606779068) (lf 12282159239)) (node (lf 30239321546759) (lf 14698569875) (lf 100065222246416) (lf 30239321546759)) (node (lf 11216124826914795126800) (lf 69825498701903) (lf 13087719478) (lf 11216124826914795126800)))) (node (node (node (lf 1204357) (lf 12282388627) (lf 53332622934048) (lf 15034122336)) (node (lf 936845489248239752) (lf 12819292335) (lf 140203907735727) (lf 936845489248239752)) (node (lf 1794203) (lf 14027432133) (lf 17249067233) (lf 1794203)) (node (lf 128104984289447) (lf 119311441649815) (lf 131951596797976) (lf 128104984289447))) (node (node (lf 11074084997) (lf 34088551759894) (lf 1062975421309026468) (lf 15772418144)) (node (lf 14295408787) (lf 104466222612656) (lf 2023635) (lf 14295408787)) (node (lf 122058542629014) (lf 14027448463) (lf 3178785) (lf 122058542629014)) (node (lf 11879686309) (lf 6376104027) (lf 1925155) (lf 11879686309))) (node (node (lf 13356032135) (lf 101716973658265) (lf 128108608659625) (lf 16913399920)) (node (lf 47832446984211) (lf 1026932878448541828) (lf 16980599003) (lf 47832446984211)) (node (lf 125905692598437) (lf 132506252353741) (lf 3293515) (lf 125905692598437)) (node (lf 12819243183) (lf 15101305045) (lf 139649252048936) (lf 12819243183))) (node (node (lf 92918464454789) (lf 12685058221) (lf 139104396091597) (lf 92918464454789)) (node (lf 1253401) (lf 5369282568) (lf 69826438225983) (lf 1253401)) (node (lf 96218610196615) (lf 121510599237781) (lf 126453501706256) (lf 96218610196615)) (node (lf 16174686383) (lf 15101321435) (lf 15302311990) (lf 16174686383)))) (node (node (node (lf 1335431) (lf 103916265447589) (lf 1013431976714764496) (lf 1925332)) (node (lf 12013707411) (lf 17114325167) (lf 140203773255855) (lf 12013707411)) (node (lf 120956615032972) (lf 15906480325) (lf 17248952545) (lf 120956615032972)) (node (lf 385069) (lf 9076798002144061571222) (lf 11275624488) (lf 385069))) (node (node (lf 11074183301) (lf 9076653869361651925158) (lf 7382818854) (lf 1925348)) (node (lf 14295441557) (lf 140750240546992) (lf 2056371) (lf 14295441557)) (node (lf 158331889188880) (lf 1712209) (lf 3162411) (lf 158331889188880)) (node (lf 15906218149) (lf 14698569883) (lf 2064419) (lf 15906218149))) (node (node (lf 1677795335) (lf 12819341499) (lf 131957033582760) (lf 1677795335)) (node (lf 10268893319) (lf 5839052807) (lf 16846119099) (lf 10268893319)) (node (lf 99517413499013) (lf 1080978823360118928) (lf 3309933) (lf 99517413499013)) (node (lf 12819226767) (lf 14832804045) (lf 14362771542) (lf 12819226767))) (node (node (lf 95117487743109) (lf 16980091053) (lf 139104127590573) (lf 95117487743109)) (node (lf 18143619751945) (lf 876621) (lf 69826371108926) (lf 18143619751945)) (node (lf 127004935774343) (lf 990910679573217428) (lf 10200834072) (lf 127004935774343)) (node (lf 132503030833321) (lf 17114603743) (lf 139650191573046) (lf 132503030833321)))) (node (node (node (lf 873787397950718084) (lf 828761849185206420) (lf 1153045214430691536) (lf 123159664394326)) (node (lf 14161240211) (lf 17114325179) (lf 62129789829168) (lf 14161240211)) (node (lf 10403111055) (lf 15906480269) (lf 3195139) (lf 10403111055)) (node (lf 1925293) (lf 123709622509781) (lf 12215148598) (lf 1925293))) (node (node (lf 4764917767) (lf 9076653868811560468630) (lf 131407143297191) (lf 131956831289446)) (node (lf 12147925125) (lf 1728707) (lf 1126035161941164210) (lf 12147925125)) (node (lf 1351843) (lf 62128917192781) (lf 3178801) (lf 1351843)) (node (lf 8707709976289488437388) (lf 123709890978005) (lf 100066832859176) (lf 8707709976289488437388))) (node (node (lf 22541666230281) (lf 12550824091) (lf 1941739) (lf 22541666230281)) (node (lf 118209782161559) (lf 127007486173319) (lf 141304224653533) (lf 118209782161559)) (node (lf 8412490009117514285188) (lf 14698586323) (lf 3219847) (lf 8412490009117514285188)) (node (lf 62125695688745) (lf 53332690034775) (lf 1474667) (lf 62125695688745))) (node (node (lf 9731956871) (lf 16980091061) (lf 69826572574823) (lf 9731956871)) (node (lf 119309428007061) (lf 1794253) (lf 9445881521099733975230) (lf 119309428007061)) (node (lf 6715398561535624495238) (lf 1761367) (lf 100065759117336) (lf 6715398561535624495238)) (node (lf 11879653521) (lf 140202699579599) (lf 1867971) (lf 11879653521))))) (node (node (node (node (lf 155653) (lf 12550840499) (lf 53332690051105) (lf 2064579)) (node (lf 936828446616682632) (lf 12819325111) (lf 132507192058063) (lf 936828446616682632)) (node (lf 972878684850651272) (lf 6241787981) (lf 141304359002337) (lf 972878684850651272)) (node (lf 22542538801160) (lf 51682885550102) (lf 15302066200) (lf 22542538801160))) (node (node (lf 4630683653) (lf 4161200166) (lf 1062977070778040516) (lf 16913186902)) (node (lf 99516071190675) (lf 12819341497) (lf 9445818463007429755056) (lf 99516071190675)) (node (lf 14966841499) (lf 14027448519) (lf 3178773) (lf 14966841499)) (node (lf 1053944579064430754) (lf 119311374647448) (lf 15033720928) (lf 1053944579064430754))) (node (node (lf 13355835527) (lf 12416639129) (lf 9076870068535266164902) (lf 2064619)) (node (lf 30238247673875) (lf 125907840311429) (lf 16577781943) (lf 30238247673875)) (node (lf 10773096719422698307588) (lf 132506252353743) (lf 3162443) (lf 10773096719422698307588)) (node (lf 7449468967) (lf 16980353243) (lf 126455112319016) (lf 7449468967))) (node (node (lf 92918464454791) (lf 16980091067) (lf 139104396091621) (lf 92918464454791)) (node (lf 14429642887) (lf 5436399625) (lf 1139548160517701820) (lf 14429642887)) (node (lf 56628540153895) (lf 8043744303020015894674) (lf 14228258832) (lf 56628540153895)) (node (lf 11879702697) (lf 69825364451415) (lf 14228570166) (lf 11879702697)))) (node (node (node (lf 1335429) (lf 12550824083) (lf 53332622835744) (lf 1867988)) (node (lf 1204243) (lf 1564855) (lf 132507191861423) (lf 1204243)) (node (lf 14698111123) (lf 14832771277) (lf 141304224686305) (lf 14698111123)) (node (lf 128105521160359) (lf 135804250415255) (lf 16912678936) (lf 128105521160359))) (node (node (lf 13221568645) (lf 105015777091751) (lf 1062977070777794724) (lf 131956428636256)) (node (lf 117110136283283) (lf 1153025970829459632) (lf 2023603) (lf 117110136283283)) (node (lf 122058542629006) (lf 14966972615) (lf 3211553) (lf 122058542629006)) (node (lf 15906250925) (lf 14967087323) (lf 1335403) (lf 15906250925))) (node (node (lf 7305658333200028598407) (lf 12416524441) (lf 132506789404841) (lf 139654083887216)) (node (lf 10256632912558071889926) (lf 1630279) (lf 16980598971) (lf 10256632912558071889926)) (node (lf 99517145063557) (lf 123709085556881) (lf 3342667) (lf 99517145063557)) (node (lf 16040468655) (lf 139103322218701) (lf 12215287862) (lf 16040468655))) (node (node (lf 92919001325701) (lf 1548469) (lf 139104396091565) (lf 92919001325701)) (node (lf 18143619768341) (lf 5369266184) (lf 8523726942) (lf 18143619768341)) (node (lf 127005338443943) (lf 119311307415701) (lf 131951059927056) (lf 127005338443943)) (node (lf 132503030849681) (lf 123710025162959) (lf 126456051843126) (lf 132503030849681)))) (node (node (node (lf 1597575) (lf 101716973625493) (lf 1153045214564942040) (lf 16107864176)) (node (lf 14161191059) (lf 2089151) (lf 9372026984762365821102) (lf 14161191059)) (node (lf 120958896783508) (lf 13758931085) (lf 1157564759124345056) (lf 120958896783508)) (node (lf 10994736881380318609442) (lf 9076770979996205891734) (lf 1474595) (lf 10994736881380318609442))) (node (node (lf 13221666949) (lf 9076653869361651925142) (lf 6912786470) (lf 16107995248)) (node (lf 99516071190661) (lf 140750106329264) (lf 1859795) (lf 99516071190661)) (node (lf 1335331) (lf 6510223439) (lf 3195179) (lf 1335331)) (node (lf 12684992653) (lf 9224371956933029675162) (lf 2064547) (lf 12684992653))) (node (node (lf 2751537159) (lf 16845873339) (lf 131957033566376) (lf 2751537159)) (node (lf 12282175639) (lf 12027736550504854511622) (lf 141304224768221) (lf 12282175639)) (node (lf 125906229502117) (lf 1080987069898670224) (lf 3211631) (lf 125906229502117)) (node (lf 16040583343) (lf 16980353237) (lf 15033860192) (lf 16040583343))) (node (node (lf 11611021453) (lf 2072765) (lf 8855504637150434525356) (lf 11611021453)) (node (lf 13745371906056) (lf 1486246157188972620) (lf 140204578824383) (lf 13745371906056)) (node (lf 127005875364007) (lf 972894631594852500) (lf 10939990040) (lf 127005875364007)) (node (lf 11879686289) (lf 140202699612375) (lf 1736899) (lf 11879686289)))) (node (node (node (lf 1089541) (lf 846776247694688404) (lf 15504023779) (lf 15302574166)) (node (lf 7748434236364146507923) (lf 12819292335) (lf 62129789599792) (lf 7748434236364146507923)) (node (lf 12819062935) (lf 5436465223) (lf 3227907) (lf 12819062935)) (node (lf 1433763) (lf 119311441764505) (lf 1597603) (lf 1433763))) (node (node (lf 10134560903) (lf 12416639157) (lf 9076870068535266394310) (lf 16913317990)) (node (lf 14295408773) (lf 1859779) (lf 17114783975) (lf 14295408773)) (node (lf 1368227) (lf 7584096337) (lf 3211569) (lf 1368227)) (node (lf 1433647) (lf 139103322218715) (lf 13087604776) (lf 1433647))) (node (node (lf 1677860873) (lf 16845856923) (lf 1958123) (lf 1677860873)) (node (lf 12282159251) (lf 127008023044231) (lf 141304224522429) (lf 12282159251)) (node (lf 1368103) (lf 14295916691) (lf 83572547584016) (lf 1368103)) (node (lf 62125695672361) (lf 69825498701915) (lf 16107602032) (lf 62125695672361))) (node (node (lf 11745239183) (lf 16980091053) (lf 69826572574799) (lf 11745239183)) (node (lf 828746454143238280) (lf 1695939) (lf 9445881521099197104318) (lf 828746454143238280)) (node (lf 8486285992611741450374) (lf 52232641372183) (lf 13087473688) (lf 8486285992611741450374)) (node (lf 16174686377) (lf 14967038159) (lf 15436636262) (lf 16174686377))))) (node (node (node (node (lf 1161947396767268868) (lf 12148170899) (lf 53332689952801) (lf 17047249022)) (node (lf 936845489248256140) (lf 1564859) (lf 132507192058031) (lf 936845489248256140)) (node (lf 1269907) (lf 6241755205) (lf 17249067261) (lf 1269907)) (node (lf 26391030841352) (lf 122610110881991) (lf 126454038577176) (lf 26391030841352))) (node (node (lf 4630814725) (lf 4161200150) (lf 1062977070778040484) (lf 15302656096)) (node (lf 117108257235091) (lf 17248542909) (lf 2056439) (lf 117108257235091)) (node (lf 104463940632718) (lf 14966989007) (lf 3227925) (lf 104463940632718)) (node (lf 3288703013) (lf 123159866687640) (lf 1867939) (lf 3288703013))) (node (node (lf 11208417415) (lf 12416622761) (lf 9076870067985174806694) (lf 17046683755)) (node (lf 30238247673863) (lf 125908377182341) (lf 16577650871) (lf 30238247673863)) (node (lf 1315075282931302404) (lf 123709085573265) (lf 3195211) (lf 1315075282931302404)) (node (lf 7449600047) (lf 123709890928845) (lf 131952670539816) (lf 7449600047))) (node (node (lf 92919001325703) (lf 139100906021045) (lf 132507057823949) (lf 92919001325703)) (node (lf 14429905047) (lf 5369282628) (lf 1153060608667254972) (lf 14429905047)) (node (lf 88859811084653856798556166) (lf 117112149942421) (lf 117657408552976) (lf 88859811084653856798556166)) (node (lf 132503030849705) (lf 69825364418639) (lf 117659958689846) (lf 132503030849705)))) (node (node (node (lf 1597573) (lf 6863008549520194945170) (lf 53332488618016) (lf 15436775526)) (node (lf 1543675923) (lf 17114325175) (lf 140203773452463) (lf 1543675923)) (node (lf 14832328845) (lf 15906513101) (lf 17249050865) (lf 14832328845)) (node (lf 6789194545579406164104) (lf 9076798002144061571270) (lf 139648178307096) (lf 6789194545579406164104))) (node (node (lf 11074117765) (lf 101717107859607) (lf 1892455) (lf 16913268832)) (node (lf 10268876933) (lf 140750240579768) (lf 2056419) (lf 10268876933)) (node (lf 122058542596238) (lf 16040714439) (lf 3178789) (lf 122058542596238)) (node (lf 12684992677) (lf 16846135515) (lf 1925283) (lf 12684992677))) (node (node (lf 1122313) (lf 833265998702641304) (lf 132506789388457) (lf 17047715966)) (node (lf 10268893331) (lf 5839118407) (lf 17114816731) (lf 10268893331)) (node (lf 125906229469349) (lf 132505178579089) (lf 3178845) (lf 125906229469349)) (node (lf 12819226791) (lf 16980386013) (lf 1597620) (lf 12819226791))) (node (node (lf 756683911430455428) (lf 16980091061) (lf 132507057627309) (lf 756683911430455428)) (node (lf 13745439023113) (lf 647245) (lf 8523726910) (lf 13745439023113)) (node (lf 100616656707719) (lf 121510330671253) (lf 16912613392) (lf 100616656707719)) (node (lf 11879686313) (lf 15101321431) (lf 131953610063926) (lf 11879686313)))) (node (node (node (lf 1335443) (lf 846777897163571364) (lf 1153045214564942032) (lf 2064596)) (node (lf 12013723795) (lf 12819325111) (lf 1974385) (lf 12013723795)) (node (lf 120958896783500) (lf 15906611405) (lf 3162371) (lf 120958896783500)) (node (lf 1433773) (lf 9076798002144061472918) (lf 1474723) (lf 1433773))) (node (node (lf 13221798021) (lf 9076626847213796245654) (lf 60480052314150) (lf 2064612)) (node (lf 117108257235077) (lf 1614019) (lf 1859763) (lf 117108257235077)) (node (lf 303139) (lf 7583965263) (lf 3244331) (lf 303139)) (node (lf 15906349229) (lf 1810525) (lf 17046986878) (lf 15906349229))) (node (node (lf 1677795333) (lf 12819325083) (lf 893035) (lf 1677795333)) (node (lf 14429659287) (lf 127008023109831) (lf 141304224768189) (lf 14429659287)) (node (lf 125906229436549) (lf 1080987069898653840) (lf 3252619) (lf 125906229436549)) (node (lf 16040452239) (lf 16980353229) (lf 1867956) (lf 16040452239))) (node (node (lf 13758505101) (lf 12685058221) (lf 9298240007368015970476) (lf 13758505101)) (node (lf 17593863946248) (lf 1695949) (lf 9445881521099734106334) (lf 17593863946248)) (node (lf 127005338427527) (lf 990909030104334484) (lf 92369177608216) (lf 127005338427527)) (node (lf 16174686381) (lf 14967070935) (lf 14362894422) (lf 16174686381)))) (node (node (node (lf 1409359877) (lf 846777897163456660) (lf 130307766132933) (lf 126458199326806)) (node (lf 1220629) (lf 140200551833775) (lf 62129655382064) (lf 1220629)) (node (lf 14966546583) (lf 7449747535) (lf 3252619) (lf 14966546583)) (node (lf 1532079) (lf 123709622509721) (lf 1736739) (lf 1532079))) (node (node (lf 11208302727) (lf 101717107974313) (lf 9076870068535266394278) (lf 139653412798566)) (node (lf 14295670933) (lf 1613893) (lf 17114783959) (lf 14295670933)) (node (lf 1466531) (lf 6510223377) (lf 3178821) (lf 1466531)) (node (lf 3288719399) (lf 15101305051) (lf 14228455464) (lf 3288719399))) (node (node (lf 2751602697) (lf 9224227824150620029082) (lf 2056427) (lf 2751602697)) (node (lf 14429642899) (lf 963883583311200390) (lf 1153060609606910172) (lf 14429642899)) (node (lf 30239724216359) (lf 14698602707) (lf 92368640737296) (lf 30239724216359)) (node (lf 62125695639569) (lf 53332690001999) (lf 2064564) (lf 62125695639569))) (node (node (lf 13892722831) (lf 1564735) (lf 69826572574767) (lf 13892722831)) (node (lf 972861642219094152) (lf 1794243) (lf 9445881518900173848766) (lf 972861642219094152)) (node (lf 1384489) (lf 6308945990) (lf 14228324376) (lf 1384489)) (node (lf 16174686353) (lf 17114587351) (lf 1597547) (lf 16174686353))))) (node (node (node (node (lf 1106053) (lf 12550856883) (lf 53332622934096) (lf 14363033686)) (node (lf 936845489248256136) (lf 17114325179) (lf 140203907735759) (lf 936845489248256136)) (node (lf 1532059) (lf 7315628109) (lf 17249067249) (lf 1532059)) (node (lf 26391030824968) (lf 122610110881943) (lf 15771828248) (lf 26391030824968))) (node (node (lf 10000343173) (lf 3691298838) (lf 1044961022799544484) (lf 126458870415456)) (node (lf 12147925139) (lf 17248542905) (lf 2023651) (lf 12147925139)) (node (lf 122056126677134) (lf 16040730831) (lf 3162391) (lf 122056126677134)) (node (lf 7315267629) (lf 123159866671256) (lf 15436374118) (lf 7315267629))) (node (node (lf 13355901063) (lf 12416622745) (lf 132506789404901) (lf 17047576702)) (node (lf 47832447000599) (lf 954875284410613892) (lf 17114833147) (lf 47832447000599)) (node (lf 99517413531813) (lf 132505178595473) (lf 3244363) (lf 99517413531813)) (node (lf 11879702695) (lf 139103322218709) (lf 16912810024) (lf 11879702695))) (node (node (lf 84122371432581) (lf 16980091067) (lf 132507057823917) (lf 84122371432581)) (node (lf 118209782145159) (lf 4698177544) (lf 2089087) (lf 118209782145159)) (node (lf 100617059377319) (lf 121510599237829) (lf 123154966773776) (lf 100617059377319)) (node (lf 11879702673) (lf 123710025195735) (lf 123157516910646) (lf 11879702673)))) (node (node (node (lf 1204359) (lf 103915996995749) (lf 9445746397716005191888) (lf 1736811)) (node (lf 10134659219) (lf 1564847) (lf 131407143362735) (lf 10134659219)) (node (lf 103364428988556) (lf 14832738501) (lf 17249050849) (lf 103364428988556)) (node (lf 8560118009301034123428) (lf 8191327264458147414166) (lf 11274616867) (lf 8560118009301034123428))) (node (node (lf 13221601413) (lf 7010591510958326464662) (lf 7382818886) (lf 139653010145376)) (node (lf 12147957909) (lf 140750240579760) (lf 2056403) (lf 12147957909)) (node (lf 53328528744465) (lf 16040845519) (lf 3309863) (lf 53328528744465)) (node (lf 11611185293) (lf 16846151899) (lf 16107462768) (lf 11611185293))) (node (node (lf 22541666164743) (lf 1531963) (lf 128108541542568) (lf 22541666164743)) (node (lf 118207768879251) (lf 6912925767) (lf 17114816699) (lf 118207768879251)) (node (lf 125905424130181) (lf 132506252353681) (lf 3318163) (lf 125905424130181)) (node (lf 16040452263) (lf 139103053717709) (lf 1736884) (lf 16040452263))) (node (node (lf 9731940485) (lf 1548461) (lf 139104127590605) (lf 9731940485)) (node (lf 18143619768329) (lf 745549) (lf 8523595838) (lf 18143619768329)) (node (lf 127005875314855) (lf 990910679573217476) (lf 139647641436176) (lf 127005875314855)) (node (lf 97318390276241) (lf 15101321423) (lf 16912924726) (lf 97318390276241)))) (node (node (node (lf 1597587) (lf 846777897163571348) (lf 1153045214564909264) (lf 17047388286)) (node (lf 14161207443) (lf 140200551866551) (lf 62129789829200) (lf 14161207443)) (node (lf 120958896734348) (lf 14832738445) (lf 3187075) (lf 120958896734348)) (node (lf 1532077) (lf 9076798001593970114710) (lf 12214255651) (lf 1532077))) (node (node (lf 1105927) (lf 9076653869361651826838) (lf 128108608413863) (lf 17047519358)) (node (lf 117110136316053) (lf 1630403) (lf 1728691) (lf 117110136316053)) (node (lf 319523) (lf 6510223437) (lf 3326251) (lf 319523)) (node (lf 15906218125) (lf 191321265094732) (lf 12080971816) (lf 15906218125))) (node (node (lf 2751537157) (lf 16845889723) (lf 909419) (lf 2751537157)) (node (lf 118207768879239) (lf 118211393151111) (lf 139105067180221) (lf 118207768879239)) (node (lf 6641602578041397330052) (lf 14430150867) (lf 3187075) (lf 6641602578041397330052)) (node (lf 1450033) (lf 1826911) (lf 15436513382) (lf 1450033))) (node (node (lf 918828891648401540) (lf 139100905971885) (lf 1957999) (lf 918828891648401540)) (node (lf 17593863929864) (lf 1679555) (lf 9445881521099734106302) (lf 17593863929864)) (node (lf 127005875298439) (lf 990910679573102740) (lf 12080840728) (lf 127005875298439)) (node (lf 132503030833297) (lf 17114587355) (lf 15033983072) (lf 132503030833297)))) (node (node (node (lf 4630585349) (lf 1499191) (lf 128108474179749) (lf 15772336214)) (node (lf 151734014066692) (lf 17114325175) (lf 9445818464107210014896) (lf 151734014066692)) (node (lf 12819062927) (lf 5302181903) (lf 3293443) (lf 12819062927)) (node (lf 1925295) (lf 123709622493337) (lf 1736867) (lf 1925295))) (node (node (lf 13355786375) (lf 101717107974297) (lf 8781695141208057757862) (lf 16108052592)) (node (lf 117110136283269) (lf 178125984538628) (lf 17114783927) (lf 117110136283269)) (node (lf 1859747) (lf 7583965201) (lf 3195205) (lf 1859747)) (node (lf 4228259887) (lf 139103053766869) (lf 117659019165736) (lf 4228259887))) (node (node (lf 2751668233) (lf 12685107381) (lf 1941613) (lf 2751668233)) (node (lf 118209782145171) (lf 5436399685) (lf 1153060609606910140) (lf 118209782145171)) (node (lf 56628003282983) (lf 14430134419) (lf 12080775184) (lf 56628003282983)) (node (lf 11215841098488869093392) (lf 69825498701911) (lf 17047126142) (lf 11215841098488869093392))) (node (node (lf 11745222791) (lf 69823216705591) (lf 110621361574202983892762670) (lf 11745222791)) (node (lf 972878684850667668) (lf 1053962173398220994) (lf 9408965512754617893054) (lf 972878684850667668)) (node (lf 26940786663433) (lf 6308945942) (lf 117657945423896) (lf 26940786663433)) (node (lf 8855234388183685070992) (lf 17114587343) (lf 1925315) (lf 8855234388183685070992))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8da327c2cf06f9 0x8ca117c22f0956 0x52c10e42378402 0xa440d146518172) (w 0xc4c03b4287850e 0x194e12382168523 0xb3c1c1465584d6 0xa040ae82228caf)) (q (w 0x14b429a81430326 0x145428d85170a3a 0x11e42764143800a 0x118c01982c882bb) (w 0x132426e836f06e2 0x12bc1b8465986b2 0x34400c465b89ba 0x12a41ca465d819a))) (q (q (w 0x118c2ea438f871e 0x68a1cac5db0bba 0x40232fc285051e 0x141427046618496) (w 0x19961368663898e 0x199e25f829f0465 0x19a6121824b0b71 0x19a42bc82410ae9)) (q (w 0x91c12285748cd3 0x19b626384de8cd7 0x68a337c4ab042d 0x7ec159467183da) (w 0x19d623184e48ce7 0x16da33bc4b109bd 0x126a33cc2470496 0x81410b467b88f2)))) (q (q (q (w 0xdf233fc0ab0cfb 0x51c10e431f863e 0x1a0e13684e08d03 0x14da342c2930561) (w 0x16f2290c1930a42 0xd5c1b845378cc2 0xa2c0b6822e8cc3 0x1a1e26581a282db)) (q (w 0x1a2605780b10b9d 0x102a345c3d306e1 0x6a40d1468d87ae 0xf5423484e48d1f) (w 0x1a4e08280188d23 0x2a410481050135 0x1a5613c82168413 0x1a5234bc167045d))) (q (q (w 0x68a34ac0bd0402 0x14341594297852e 0xfb41c7469983f6 0x1a7626483b28d37) (w 0x49a34fc3cb081d 0x42c1d946a18212 0x17d432e436186c2 0x1972351c0d50b42)) (q (w 0x8d232ec5f30b3e 0x4ec09e8599098a 0x1a9e13982b28d4b 0x12e2354c0ad0205) (w 0x131c27a46ab89a2 0x156e02e855a89eb 0x108c21381b108e9 0x99413b81a28d5b))))) (q (q (q (q (w 0x1ac625884fe8d5f 0xeca359c3df06f9 0x68a35ac1090786 0x26a133c26704f6) (w 0x6b40d1427b840a 0x8dc10c8217052a 0x81c25c46b78402 0x19f6053867c8d73)) (q (w 0x68a35dc27d09dd 0xcec20646bd840e 0xc8c23682fe8d7f 0x11b615b84a1093e) (w 0x197a360c4cf0345 0x1b0e15982b104de 0x12362c0c101e9 0xaaa28dc51d0a36))) (q (q (w 0xaba28ec1cd038e 0x3d2363c1cd038e 0xd7435546c980b2 0x1b2e02f82e68d57) (w 0x4ec0b986bd0465 0x1b3610082148d7b 0x1af410382570971 0x1af60b9813b0346)) (q (w 0xba2367c16b0345 0x1b4e02f86d18676 0xaa236ac1070229 0xaf421346d783f2) (w 0xcec17246d98282 0x14d629a81928db7 0x68a2a3c54705e5 0x86a36ec27504be)))) (q (q (q (w 0x4241d946df8962 0x1b860d682168767 0x1092371c0730371 0x145400246e588e2) (w 0xa2c15445158a2e 0x1b9e06083828a2f 0x13fa360c45d0d81 0x31407a43f787ee)) (q (w 0x1bae103825c8dd3 0x17b2376c4c709ed 0xb1421346ef818e 0x1bce08281128de3) (w 0x45c089806f0d25 0xdda349c36b06ce 0xf7c2e446f5858a 0xd6c10446f78b7e))) (q (q (w 0x1be608481128413 0x96612d82590971 0x96e21383110849 0x61237dc2bd06ed) (w 0x6a410a46fd80be 0x1bfe0d584df0962 0x45a380c47909d5 0xfac1c6470380e6)) (q (w 0xd741f3838c8e0b 0xacc0d4821c8e0f 0x9b432186dc8e13 0x98413781a28e17) (w 0x14fe2ac853e8e1b 0x65c10181590429 0x1c3e1968492832f 0x862388c41b0879)))))) (q (q (q (q (q (w 0x1c4e05981030052 0x1a9238ac1e90561 0xb2c22240d981b2 0x1c5e057821c8d4b) (w 0x197a38cc33f05d5 0x1c6e15682b303e6 0xa0c14481f50345 0x13aa38ec2ad0566)) (q (w 0xf34270471f88ee 0xa0c0d147218a1e 0x1c96083825c8e47 0xa601380290439) (w 0x137a393c1070225 0x11e4306472988c6 0x724347472b8c26 0xacc10b821d0406))) (q (q (w 0x1cb605b83728d1f 0xbaa397c4b50429 0xd5c3964731857a 0x1cce18684188e5b) (w 0x106c22384c10881 0x1cde02e82ea8e6b 0x127239cc1e90db9 0x5dc11a473b867e)) (q (w 0xac414486dc8e7b 0x7742b7473f8566 0xa7414b47418c96 0xa760aa8218852f) (w 0x8d23a1c1cf0461 0x7361008237039a 0x8da33dc33f0cf5 0x1b8410c47458986)))) (q (q (q (w 0x71e0e3822e8dc3 0x8da35bc1cd0d6d 0x13da3a3c28d097e 0x10404047498d82) (w 0x197c158474b807a 0x36610f80d88e9b 0x10ea3a7c3c706e1 0x71c15847518836)) (q (w 0xac1b941c78512 0x13e424486c08057 0x34c333448989fa 0x1ce438e46678402) (w 0x7d415947398e7e 0x12b4214473f84d2 0x12c422c84de8ea7 0x9b415682170d1e))) (q (q (w 0x13ec25284fc8d1f 0xb40d7815889f7 0xa46017829089fb 0x83227ec13909f9) (w 0xadc16e420d827a 0xd8e15c836285bb 0xb22163c2b5058d 0x4ec0bc42c9856a)) (q (w 0x5ee09d817a82f3 0x11ca249c45b0925 0x116423a447388b2 0x56609c815888eb) (w 0x1d1a0abc13902ad 0x8fc33347478476 0x1cb61cd872c8ccf 0x195222dc45b0e1d))))) (q (q (q (q (w 0x11542304655815e 0x59609b816488c3 0x51223fc45708fd 0x3840b64145826a) (w 0x1bfe13b86fe82db 0x65a0ccc19908d9 0xbf432c41978342 0xc7e1f2831e88db)) (q (w 0x1a4a32cc4c30d79 0x4d40a14693856a 0x147e28f80048287 0x64a002c5190009) (w 0x14cc0c945198a62 0x14c62a182f28327 0xbca299c54505e5 0x152c17945438a92))) (q (q (w 0x149e2ab852685e7 0x14c228cc5570a31 0x156400245318aae 0x64e2ac8192800b) (w 0x1492299c5590a65 0x15542a045258aaa 0x147e2a7851e8a83 0x622a1c54f0a85)) (q (w 0xbec00c45458bfe 0xae615c801885f7 0x6215ac2b50031 0xadc00c45498bfa) (w 0xaee15d8018856f 0x6217bc2f70031 0x16ec00c42fd85fa 0x153e2fc80188a97)))) (q (q (q (w 0x622aac5f30031 0x181400c45578c06 0x16ee30080188ab3 0x622f9c5f50031) (w 0x17ec00c45e18bc2 0x15ee2bd80188beb 0x622fbc5f70031 0x5c17f40198b9a)) (q (w 0x166e2cd82fe802f 0xbfa006c00d05fd 0x16b42cd40138026 0x15162d6854485ff) (w 0xaea2a4c5ab0a91 0x9040b642bb827e 0x152e2c8854a82db 0x15522a7c5a50a9d))) (q (q (w 0x16cc2ab45558b3e 0x15662da85588aaf 0x17ca2cdc5af0b75 0x16642f045ab8b42) (w 0x16ee2d385f48b5b 0x17da2bdc5730af5 0x165400c45cd8b46 0x11b617c846c8033)) (q (w 0x5bc2f0c4c30881 0x11cc0da84e08be7 0xddc18884af0beb 0x17de1e3865b06e2) (w 0x17e62ed84790bad 0x103a2fac5f509b9 0x1640c3440f8686 0x7cc39145fb83ba))))))) (q (q (q (q (q (q (w 0x17f615982ad03ce 0x79c2ffc2890561 0x2022fec5fd04ce 0x852300c1c903a2) (w 0x65c10186038062 0x1bfc0e481a3032f 0x181634782b3055a 0x196e10e84fd022d)) (q (w 0x1a1a35ec33b05d5 0x1a1e27284e10356 0x1812387c4c709f1 0x6c40ac460584da) (w 0x12c410a82170062 0x85a391c4e509c2 0x68a0cbc203032e 0x146a3aac1f303ce))) (q (q (w 0x17c07b451b8186 0xf6e1ed84ee8eaf 0x138a3acc0a70aa9 0x1d410d84730962) (w 0x1d6e08b84fd00e6 0x1c923aec4af0725 0x1d7e26587258406 0x6023b0c2af0eaa)) (q (w 0x1ad20c0c137026a 0x1ad626483f506ba 0x8141af80dd0135 0x11823b1c0a7020a) (w 0x892230c5430aa2 0x12f438745438186 0xa2c14985f08aa3 0x1d9e11d86cc8ecb)))) (q (q (q (w 0x4b23b4c4cb09c1 0x6dc148476b80f2 0x138c08b83750eb6 0x5f425883d3017a) (w 0x86a3adc357092a 0xf4c05e811709fa 0x15423adc17d0eb6 0x154628283fd0526)) (q (w 0xeda3adc75b0c15 0xb221dbc5310a9a 0x12c4188821b006a 0x2f427084e506ea) (w 0x138a2a6c35707a6 0x58c219476d87a6 0x1dbe02f81868867 0xdc23adc75b0c35))) (q (q (w 0x1d6a3b8c3d3017a 0x4c2ac475b84f2 0x1c3a3b9c647001a 0xa4c15747758a0a) (w 0x1dae071876a8eef 0x1de603c80730101 0x126a28dc0c50a35 0x9f4157477b8676)) (q (w 0xc4c01782c88efb 0x2f408b877f86ea 0x13f410d84b70f03 0x1d6c31a4783822e) (w 0x6fc0e084ec8eb7 0x706282866c837f 0x14e23c2c5070eed 0x85a0f0c1e10a32))))) (q (q (q (q (w 0x27a28cc2010476 0x1c3a291c5150a46 0x9a42444539853e 0x141c11d828d0556) (w 0x39c06f85568f0f 0x4dc09a81828f13 0x17c0c1413580be 0x1e3613685188f17)) (q (w 0x1e3e11d826d0d99 0x1e462f7850d0bd9 0x1e2a11bc23b046d 0x12c4270479382b6) (w 0x1e5e13687958436 0x192a3ccc45709d5 0x19323cdc5050a1a 0x1e6e3cd86490a0e))) (q (q (w 0x13ea3cec26b0439 0xd5c1ba479f8902 0x1e8e02f82e88f43 0xf84205831d09d5) (w 0x1e960468522863b 0xbaa3d3c0350569 0x14342a647a9867a 0x13c374454d84da)) (q (w 0x18d42a6860a809f 0x60a2a6c75b0c66 0x4c2a746338042 0x1e822a7c00d002e) (w 0x16cc38546e9857a 0x2f41ba475b84da 0x4e43d347ab86ae 0x1f41a380848f4f)))) (q (q (q (w 0x12240fa82ae868f 0x10f23d6c5070526 0x12223d7c48502e6 0x12fc146878703ea) (w 0x4c2d547878a0e 0x187e30f8017001a 0x14623c1c0bd0f05 0x153430d47b1817a)) (q (w 0x1ece26584e28a9b 0x1ed628382870911 0x7d40f482870e91 0x9ac3d847498a0e) (w 0x1ede0fe82ae8f63 0x2123dcc2cb071d 0x132c26f47bb80de 0x1efe00682c88f7b))) (q (q (w 0x191e32380170ee5 0x68a3b9c3fd0c2d 0x102a0fac1f503d2 0x4e410a47c1867a) (w 0xb2c1cb47c3827a 0xb6c1c947c58182 0x1f2613587c28f8f 0x18fc00b80130b35)) (q (w 0x1f361fd838c8f97 0xae2301c603042d 0x1d408b47cf86be 0x7ac03d80848fa3) (w 0x2f436e821683d7 0x1f5603c80808fa7 0x124a1b6c36d0435 0x16c3d447d7864e)))))) (q (q (q (q (q (w 0x1f6605e821a8f53 0x1f023edc3110591 0x9a438447c1825e 0x1a3a384c509050e) (w 0xf1c1bb47dd8a1e 0x1f8623184dc8fbf 0xacc27281ab03fd 0x99c0fa85fe8fc7)) (q (w 0x1cf238ec71d04c6 0x12043a4473d8986 0x141437647498976 0x1c76286871c8ddb) (w 0x12723f2c33b0815 0xf5c20343418682 0x1fa60e581fe8fcf 0x1fae39f82870559))) (q (q (w 0x1fb607f803b0205 0x10923f7c47109c5 0x101a3f8c46702a6 0x106c21247f38676) (w 0x1d0e0e987428feb 0x5ea3fbc3570725 0x1d54361417b808a 0xf4c331426184c2)) (q (w 0x75c24c47f984e6 0x1ff6063837e8ff7 0x11ec166831f0641 0x986130871a863f) (w 0x1982190c7550551 0x16c38c47ff8732 0x20061e384e48e33 0x200e11780410259)))) (q (q (q (w 0x88a3fbc0e70fed 0x31c1c04137826e 0x19ce1228672900b 0xdc2403c41b0971) (w 0x1aa2404c36f0066 0x8143d346a980d6 0x202e1ba821d042e 0x872406c27309c1)) (q (w 0x55a124c249029a 0x9cc27241b18362 0x1a9e0fd86a6901f 0x20460a682450439) (w 0x2004409c42106e9 0xffc27d4815878e 0x137a243c487102f 0x206623884c704e2))) (q (q (w 0xe4a40dc46f09c5 0xe4240ec3910656 0xe3a40fc38d008e 0xe5a410c0e305ae) (w 0xb1c213482381c6 0x209e0228392904b 0x20a623184690591 0x8a2415c05b01e9)) (q (w 0xb5c1cb482d82b6 0xe6c058868a905f 0x197c154483186ae 0x1294257881e9067) (w 0x20de39984e4906b 0x1ef202cc05901ed 0x106c21347bd88c6 0x20ee28786829073))))) (q (q (q (q (w 0x137241ec81f056d 0xc24186836f095e 0x122e245849e907f 0x108a420c0af0225) (w 0x6c625984270362 0x862421c3c706dd 0x80410c4845816e 0x3400b85548433)) (q (w 0x1c92423c6110026 0xb6c3e742998532 0x1c96260838f0722 0x1f3e05080ad0aa9) (w 0x852424c1cb0925 0x19c2425c14d0406 0x79424f467183c6 0x127e2728267090a))) (q (q (w 0x10ea426c4c30461 0xea4179484f8976 0x130c35c42f3860e 0x1ae601a81568753) (w 0x102a2f9c41b0be5 0x1eca428c2e901de 0x15ea3d9c1a304ce 0x161c0068013002e)) (q (w 0x1abc3f781a28b0f 0x8923f7c29b052a 0x9440d14853818e 0x18fc00687ca90ab) (w 0x1f2e05283728c7f 0x17ca42bc3a101fd 0x4d42c745f38892 0x1a5611e8694826b)))) (q (q (q (w 0x19522cec59d0b62 0x4d242cc5710402 0x1c422cec8590b3a 0x2bc347471182e6) (w 0x137a42cc2470a1e 0x4d242dc3cb08e6 0x4d61238571048a 0x4cc154875f0ce1)) (q (w 0xaa2099c26d0b52 0x4cc2c7818103ae 0x4d4136813704fa 0xb1a099c59d0b2e) (w 0x12ec27c41358622 0x4ce09985b0826f 0x606122825f1095 0x1cfc36e82870e29))) (q (q (w 0xcb416e45718fd6 0x11ca2cbc43d0b1f 0x138218cc319036e 0x12bc1ba459d87a6) (w 0x16c612582ac8b53 0x10622cec4c70b39 0x130c38846dd864a 0x1c56060837e8e23)) (q (w 0x10ea39fc3df045e 0x128a3afc2d5091e 0x20da251c4690692 0x9cc34847eb8796) (w 0x1afe09786be906f 0x164a425c3d70fc9 0x141440c41338266 0x206628688368b27)))))))) (q (q (q (q (q (q (q (w 0x20fa3c2c1fd0f09 0x13143fb48378616 0x20fe13588408fef 0x11b2179c45505e5) (w 0x8ec39c446d877e 0x115622a84608e73 0x17f2230c5070ae1 0xf9418f45718a1e)) (q (w 0xf96225849e863f 0xbd61aa82f506a5 0xd4e21f84a70885 0x1d8218fc335063d) (w 0x12bc409435584e6 0xf4c27084e50f2a 0x1f6a21fc0bd04f2 0x13942578375006a))) (q (q (w 0x2f413c86830f2a 0x17c2ad403587a6 0x127e18c81168887 0xc44272455b89ca) (w 0x17f61d184128623 0x10ba29cc4bf0a71 0x31c079442f859e 0x131c28281368ec3)) (q (w 0x153e318854e826f 0x18c6235827709c9 0x162c2f786670c99 0x32411346678bba) (w 0x5160d281448f2b 0x1e72420c0c7044d 0x1e7612380b70296 0xcec42ec33d0ad5)))) (q (q (q (w 0x67c0f1883290bf 0x9ac10e81470f86 0x3ea0cfc247016e 0x1514430c06501a2) (w 0x1f0c3ce819f0346 0x51c10b8203040a 0x2dc1358247043a 0x151636e8412833f)) (q (w 0x1b761458241045d 0x6f60de81c30935 0x11520e1c3991085 0x1e7624b849b034e) (w 0x44c0e881b310a9 0x6ce09481270222 0x74601d803f071d 0x3242ac3e309d5))) (q (q (w 0x14e2431c34b068a 0xc0c20448658a06 0x4cc28a43038816 0x1609980048a2b) (w 0x148228fc1330a3d 0x4cc29a45218266 0x64e09981928a6b 0x148a0f0c13303c1)) (q (w 0x4cc3d245238266 0x4ce099851a8f4b 0x59628f852f02c9 0x173228dc3df09e1) (w 0x18a400b800d0026 0x141439485828a3f 0x89a297c26d098e 0x117c3fd422782c6))))) (q (q (q (q (w 0x141423b82af0b12 0x14be297826d0382 0x13ec1d583ff0b0d 0x199418a85050a5e) (w 0x14be149826d0382 0xd7c26280df0721 0xc4618783108b0f 0x6de0db81b5022d)) (q (w 0x202314c13b0d9d 0x19e033875500e2 0x1c60da81ab055d 0x11020d5c23d0d99) (w 0x5c6260817105b6 0x111211ec15b0d49 0xfc16e46cd82b6 0x1fee02e81868d9f))) (q (q (w 0x1d82433c4470879 0xb6c411486980be 0x21ae0b181849047 0x5ee118817b0465) (w 0x4b2436c4bb09ed 0xd4a020c041008a 0xf7c3fe486f8596 0x8e416586e690e3)) (q (w 0xb1a373c4c3088a 0x1ae421148738066 0x2b407d46b9884a 0x21d6064837e815b) (w 0x612376c4bb0dd9 0x10c096487780ba 0xd5c0e14879808e 0xf1c1ab88088387)))) (q (q (q (w 0x21f606a80fa90f7 0xe0a413c049104d 0x214619d82cf10a2 0x21fe19d83df080d) (w 0x1e92440c03102ad 0xe6420840238046 0x22161e4888387da 0xcdc17583050819)) (q (w 0x221e02f80f2866f 0xbaa444c1630f15 0x9cc3b6488b80be 0x1844321845908ba) (w 0x1176063822688b3 0x1846060815b0db9 0x190e28783cd101d 0x144a37ac0bb0de9))) (q (q (w 0x1ac056488d84e6 0x2b61eb864e80d7 0x2192447c03f072d 0xa4c09b486587e2) (w 0x60c0a28184826f 0x22460838124828b 0x12263d6826f0911 0x129434386c70471)) (q (w 0x116428784e1055e 0x2bc135865a8f5b 0x940c1465b848e 0x9b428782b29127) (w 0x162c297858c912b 0x1d1c2f7452f8aee 0x5dc22047478c9a 0x226635d82ac912f)))))) (q (q (q (q (q (w 0x61a319c01d0c65 0x10a200ec01d0042 0x106c427402188e2 0x872427c4470902) (w 0x1d6c10e489b848e 0xa343ba475b848e 0x143c3174775897e 0x4f409d8230913b)) (q (w 0x2276282889c913f 0x219a450c04d0309 0x219e25d841b0902 0x14e168805305cd) (w 0x174a451c1630869 0x229631685e70f1e 0x108a453c4ad0845 0x32411248a9888e))) (q (q (w 0x175c43385da8193 0xab2455c5d50bbe 0x1c2622c82470e12 0x176c454c41b1151) (w 0xe562ea85d7072a 0x68a143c459050d 0x116432f41a388b2 0x196622c86588cbf)) (q (w 0x1b0a35bc4590d6d 0x116413346c388b2 0x1ab622c86ac84cf 0x1ce2386c4590e19) (w 0x116414b473988b2 0x1c6e22c871a852f 0x1aba3a6c4590e99 0x116400646af88b2)))) (q (q (q (w 0x181622c8604801b 0x1a1a1aac45906a9 0x11643aa468788b2 0x4e22c80128eab) (w 0x1ed200bc459002d 0x11643df47b588b2 0x1f4e22c87d28f7f 0x11820fac45903e9)) (q (w 0x11643a4446188b2 0x1c7622c871c8e93 0x982190c4590641 0x11642b8426188b2) (w 0x1fbe22c87ee8ae3 0xf92338c4590ce1 0x11643d943e588b2 0x218e22c88628f67))) (q (q (w 0x20ca0d9c4590365 0x1164033483388b2 0x116622c862880cf 0x4de2ef81370bad) (w 0x125c23f81d90939 0x22b606685568c53 0x6bc03b87551065 0x45c10e8107005a)) (q (w 0x91c13587c9107e 0x20fe00680188f93 0x20fa457c0170aad 0xa1a41fc0170026) (w 0x22c615682b303da 0x197c459c6710551 0x22de0eb849a916b 0x22c445cc2630ce1))))) (q (q (q (q (w 0x5c2a546858d0a 0x141434248b1801a 0x604265885a8d0b 0x78c37f86710d0e) (w 0x19ce13688950ce6 0xacc15682830ce1 0x99c33885fe8507 0x20e2141c28304c6)) (q (w 0x4c45745ff8892 0x7c40d14839801a 0x41c0d141e583ca 0x45c089807303e3) (w 0x21942dc485b84ce 0x5340d548af8b8e 0xa6c14a81a28357 0xa0e1208282852b))) (q (q (w 0x177214dc1071165 0x1fc02547478e8e 0x4140d9407f82d2 0xd141a5883882d3) (w 0x22c600988b08367 0x22d214dc29b0225 0x22d608988b3820e 0xaa418b81f900ed)) (q (w 0x22cc32f88b5021e 0x19ce2878672862f 0x22ce2f3878d0c59 0x22d609c878f0b65) (w 0xa0a45dc04d0319 0x3340b448bd8a1e 0x22fe0f6865e82d3 0x1d322d8c5b10566)))) (q (q (q (w 0x98e13882630ce2 0x1d3628785b18b62 0x1732460c7c30ce5 0x5a2461c0db01c2) (w 0xd0c20a4169802a 0x118c45348c58a16 0x1a9a453c7e1089a 0x99c3f146a78a1a)) (q (w 0x231e12588568fc7 0x1102464c1f5055d 0x52437245978b2e 0x194434083168dcb) (w 0x121421e431784d6 0x68c3608298890b 0x19461f788c48533 0x1de2340c30d0829))) (q (q (w 0x142c3f0477980c6 0x118c22684249197 0x1c5e13c8716919b 0x1092467c4710345) (w 0x1372468c427026a 0x5922fac5f50e66 0x596276805508fa 0x109c21280330269)) (q (w 0x7be0f78778826b 0x22b2248c49109fd 0x129c213473381a2 0xa6c08d81128ef3) (w 0xa6e19888b68237 0x21a456c1090221 0x7e428b48b780fa 0x234e0f186868a2f))))))) (q (q (q (q (q (q (w 0x16ba46ac33d05d1 0xab2466c139119a 0x22fc15648d78cbe 0x1a1a131c2630d86) (w 0x164c14341c98392 0x198a45fc4f90b27 0xcbc38748d984e6 0x197a27bc4c709ee)) (q (w 0x1bfe44a82ad0dfe 0x162364c12f0d91 0x14740bd4059825e 0xeac41f417b8462) (w 0x16c612585b08e1f 0x63a376c48d0dd9 0x534372867108b2 0x71a0c7c41b0302))) (q (q (w 0x132c37541c781a6 0xa1c37646eb820e 0x2322143c26704e2 0x234c15746ed8cbe) (w 0x234e45e8624912b 0x172a44fc28b113d 0x1ef40fa48db917a 0x1204241864691bb)) (q (w 0x237e23581a28c8f 0x238626483c309c5 0x233a3fac4470fe9 0xf5426e48cf8996) (w 0x233c27248e388de 0x10a2467c26709c2 0xec41b141ad835a 0x81c1d4825d0132)))) (q (q (q (w 0x97605887ce8133 0x128a1b1c39910f5 0x4fc46643a98a16 0x128e26187ae8763) (w 0x19ca14cc70b0531 0x9144604673848a 0x19e00580668f5f 0xc5a384c5090e11)) (q (w 0x11240c74317848a 0x16962d288d2831f 0x19f2244c2930911 0x1c3ed467d84f2) (w 0x12dc1ba84211016 0xf4c10b84b109c6 0x1e13c80bd043a 0x1eba01ac43f0069))) (q (q (w 0x92c3a6443f84da 0x28605081688e9b 0x63a0b4c50f04c5 0x141c244418f848a) (w 0x122605787c884c7 0x2be13c80af0cdd 0x1c8e13c83cd0e45 0x138427284cb11bd)) (q (w 0x16c07b47af84ce 0x13241dd85f48f93 0x129425882388f9f 0x202e0bb82b88fb7) (w 0x124243dc2430e39 0xf92248c3ff0542 0x12541d88463079a 0x1da40d143e58a16))))) (q (q (q (q (w 0x12b427046af8d5e 0x23061a284108ed3 0xf3e1df83cf1161 0x1a2e054835b0d15) (w 0x4da466c28d09ed 0x1bda09bc3d707be 0x203a469c3d70eea 0xa1c331480f87a6)) (q (w 0xabc0f38686850f 0xb8e17186b291bf 0x102c1da82870b92 0x164446980f70812) (w 0x1c6a472c3790eae 0x164473c56104e6 0x23942dc8599049a 0x441e9855491cb))) (q (q (w 0x1d52474c0150016 0x158c13982af0dd6 0x1bae47483d30516 0xaba475c27311bd) (w 0x23b613987af03d2 0x5cc25883df0dcd 0x1a1c270856f0396 0xa1c3b488df055e)) (q (w 0x30444341cb84e6 0x72c09e813b0472 0x4bc37584c30516 0xa2c1e988ea8397) (w 0x72c2c885bd0aba 0x93447341cb825e 0x239409781cb0b32 0x234c3f285c48397)))) (q (q (q (w 0x72c1bc850d0eae 0xa1c3ab85b8850f 0x4343aa8084850f 0x101c0928331020e) (w 0x185c42383df00fa 0x23a41ea83c30ac6 0x202a092c3b507a6 0x2ec25b82390276)) (q (w 0x1af415e837706de 0x173c10483a50bb6 0xde406080ef024a 0x1434261812f0802) (w 0x72c143828b0a0a 0x3be2e585b7110e 0x15da092c1730345 0x2ec08b40ef81de))) (q (q (w 0x1f409641cb80de 0x1f6a143c3ef0413 0xabc270868702e6 0x1bae07785d28d0f) (w 0x1384343813b0fb5 0xf1c060828b04e6 0x1bac2db88870a1e 0x72415946878b9e)) (q (w 0x143c13981c9855a 0x9342f386eb878e 0x3bc34385990bc6 0xc8c22240ef8aee) (w 0x1a404046878fae 0x106c0a786f08faf 0x177c145873e829f 0x5bc45e85d30d0a)))))) (q (q (q (q (q (w 0x130c120889f0482 0x1d82077c5cb01de 0xb4411480c902ca 0x2012064c0c7100a) (w 0x20b4276847710de 0x3242ed844b018e 0x143c2ca88ea8193 0x10b40be80c882cb)) (q (w 0x5961e381648193 0x5942e9813706fd 0x16c2af80c904fa 0x3bc2e780c70ec2) (w 0x1fe42ef40c9885a 0x62064c5cf0192 0x21a42db41658152 0x1bca064c0ef0192))) (q (q (w 0xd1442340ef8152 0x32606485768d0b 0x1efc00881e50751 0x11041ba848305ba) (w 0x12bc26584c9087a 0x112c1e384a5095a 0xcb400982dc8753 0x11641608441087a)) (q (w 0x12bc26584c906ea 0x112e224841b094a 0x12b4258871f0dcd 0xf1c22546bb8d76) (w 0x4c00b82b48897 0x1b9e16282c105fe 0x1bce09d81730f5d 0x13842ad84710895)))) (q (q (q (w 0xa5446f444b8c86 0x9cc08b81b70522 0x90408d86dc836f 0x4142aa455b82de) (w 0x1b76089811700de 0x17c35e83a50df5 0x165404e855a8df7 0x156e2e783d304e6)) (q (w 0x190c27081b70b51 0x6de1e982730a1e 0x16dc0db86fb0ba5 0xde42ed83d30ab6) (w 0x16542e780c9013a 0x2740db455b8b96 0x16a62ca85cf036f 0xf4c27086f30d75))) (q (q (w 0x16a42e9813704e6 0x173c2e5855b0a1a 0xeca09bc0c9085a 0x156e1e984c906b2) (w 0x112a0b0c1610a45 0x112e1e982730a1e 0x216a0e4c50f0391 0x112a291c2a903ce)) (q (w 0x112e2e7809d06f2 0x112e22588710ba5 0xf94270816b0751 0xf1c28682730f5e) (w 0xde422588710ba6 0xea62ca85cf013a 0x148a1f2c5950dd5 0x157c13e827307a6))))) (q (q (q (q (w 0x31c04e86c910a6 0x174a225c5950b9e 0x9342db844b07ca 0x4dc10f85cf0752) (w 0xa3c46f41378192 0x177c3fc85ce8753 0xf8c1bf4137826e 0xf9614788ec87c7)) (q (w 0x2c409bc1370aed 0x148e0ee88768897 0x1b9a2d4c0790105 0xf1c28785f70a8a) (w 0xe7c3a783590fbe 0x2182225c1370896 0x112c2e946bb8496 0xae415a88428897))) (q (q (w 0x4c006801705fe 0x10642a2846d0692 0x11b6285839f078e 0x1bb2375c1370896) (w 0x138427284cb08d6 0x11b409b446b87a6 0x210a225c44b0ba6 0x112c2e742c98592)) (q (w 0x1bce25f88cc8ddb 0x1652235c27308d5 0x66e09c819b0eb6 0x10a238fc0c70d91) (w 0x2dc347436d86da 0xa540bd474f848e 0x1d6e1e9880c82f7 0x1f8445384c90dcd)))) (q (q (q (w 0x1f7e02d88d48f7f 0x1f86214888106e9 0x121a329c0b70ca5 0x122c0d144878526) (w 0x12b426586e503ca 0x1eba0f2c44d08c6 0x8521f2c3c707ca 0x4e409e826d048a)) (q (w 0xf1c40482c8889b 0x7960f287be8593 0x205a245c7f90c5d 0xad41b746e588ee) (w 0x29441b82ff0026 0x10643e784af016a 0xf1c1cf85f50bee 0x1d6e264875a8bef))) (q (q (w 0x9b425684af0fc1 0x11bc40084dd04e2 0xf1c3ad863f0dce 0x18fe1cf854484e3) (w 0x16bc10f824d11ad 0x3cc06087ac8eb7 0x1d6c2f68295036e 0x12c440084710b5e)) (q (w 0x17141e384e100be 0x20543cb41b78b12 0x1d6e1e384e1095e 0x123c0ba82d90889) (w 0x17b411d817a82eb 0xbec0ba863908ba 0x6dc3ad80bf0156 0x129425884cb0346))))))))) (q (q (q (q (q (q (q (q (w 0x2004270876908e2 0x17142d7858904e6 0x8520bac3c70c7e 0x914341814d0962) (w 0x18fc2fb417b84da 0x75c45041b7878e 0x11a425782c885b3 0xf1c139880109c2)) (q (w 0xb2441b8418891f 0xf1c24785f5095e 0x4c17f82b88593 0x1a2c37a84af11c6) (w 0x123e1e386e71086 0x1aba2fac09d01e5 0x165423545f78c62 0x62318c03508d7))) (q (q (w 0x2f42bb463f80c2 0x71e12181c68d17 0x18de1e986630c6d 0x27407c80c90bf1) (w 0x11cc188837506de 0x13ac13e889900e2 0x12bc27283df09de 0x9cc31b803509c2)) (q (w 0x1262038c3d30c62 0xf3c3bb81d70dca 0x164c336866308be 0x3262c885c50b92) (w 0x15ba07cc2730b39 0xd0632587410682 0x117c238865f11be 0x1cc21e7c5b509ca)))) (q (q (q (w 0xf4c1e744738676 0x18c413980c901f2 0x5cc39f40c980e2 0x9f446f885c81f3) (w 0x102420583b509de 0x1bbc07a43cf8b5e 0x17c3ab809d0f1a 0x9cc1ef83ce8933)) (q (w 0xf7c3f286310192 0x5dc42643cf8192 0x16bc3a785da89c3 0xf4c1d488ce8b3b) (w 0x16742c4812f0ad6 0x75c3be43a98b5e 0x139422f849d09de 0xf7c19d887f076a))) (q (q (w 0x32403886310752 0x1652038c3cf04e6 0xd42e940c98f86 0x34c35b407180e2) (w 0x99a069c0b7047e 0x1dfa07cc2a501f2 0x127c08b876d095e 0xa9613983d30162)) (q (w 0x127c27e86df0ed9 0x1c21d4c0bd022e 0xc821e7c4010a1a 0xa2c07c8233040e) (w 0x175c2e584c30486 0x18407d40f98abe 0xf4c24f876c840f 0x9cc1e983a88467))))) (q (q (q (q (w 0x19121d4c3cf0baa 0x1bdc3f2449f8f32 0x14342e283790a0a 0xafa2cec40100e2) (w 0xcec36882e500ae 0x11fc0c884548c6f 0x154c31b82cf0c52 0x115c29885330a7a)) (q (w 0x176a0c8c33b0f3a 0x2c408b80750912 0x162424c813688ab 0x15ac31c827308aa) (w 0xed419d833d0c9e 0x16741e7840b0812 0x11561238006879f 0xf741ec81910f35))) (q (q (w 0x100403883cf07be 0x90c19041918b3a 0xd042f8876504e6 0x1e54282858d0b6a) (w 0x154c0c98005049e 0x15c0bf82cf0c52 0xcdc17280531116 0xc1424a82f105da)) (q (w 0xc1c24e81db03b2 0xf7c3cd8339081a 0x100403881910606 0x11542db40538b3a) (w 0x143422a85da8323 0x93e22a85de83b3 0x3ec0cd824701f1 0x15c0ed818481f3)))) (q (q (q (w 0x4c2002c0050326 0x9fc002852b0a46 0x3e2002c8750442 0xafc35e8689009a) (w 0x14fc29380cb0006 0x3a4098852b0a52 0x106c22840038182 0x117c0a084290856)) (q (w 0x1cdc24e8187057a 0x88a02bc1dd00ba 0x1a2407c405d800a 0x11f40bf804d00ba) (w 0xc1424b849d0d7a 0xb4438083b7060e 0xc7c1bf80c106fa 0x141424f833b080e))) (q (q (w 0x14001405d81d2 0xbbc1ed8855038a 0xdfc168805700ba 0xcec127870106fa) (w 0x14c1d4849f03b2 0x1434282819101d2 0x12a001c40100e2 0x18406888790082)) (q (w 0x216c2ac828f00f6 0x9cc05881cb0142 0x16d402b856f07a6 0xf5c1ef84050f36) (w 0x1c4282850d0006 0x64402983a90802 0x1ec43fe85ec8007 0xf7c3278639026e)))))) (q (q (q (q (q (w 0x1434001879b0b12 0x16e2002c40100e2 0x170c09b87b10ffa 0xde42ba86f710a2) (w 0x12e05e81368083 0x163442886fb0c7a 0x101c1da840106f2 0x10743b640538676)) (q (w 0x12a425783770876 0x13ac3b880bd08ee 0x1614139841b026e 0x1bd405e81b080bb) (w 0xaf41b7804b08a2 0xb2c02e888b0df6 0xed4029870106fa 0x10419d850d080e))) (q (q (w 0xde41d280710a0a 0x17d437d404b8802 0x17c36983d306f6 0x10402583df0b1a) (w 0xea40388505000a 0xe20083790006 0x1a9a002c50d0b89 0x10615280030496)) (q (w 0x46c077806b0031 0x92406486bb07a6 0x5f433c868904e6 0xafa020c0030082) (w 0x7e17482e5003e 0x103424b8307076d 0x15dc33580068097 0x14e020800302fa)))) (q (q (q (w 0x177c02ec0bd062d 0x1ff4029406b8b6a 0x2841ef806a8143 0xaa2035c7f90006) (w 0x15bc12081f904e6 0xb8c36240a18eca 0x14343d782890d2e 0x17ac00182410b4e)) (q (w 0x10241da840b00d6 0x4dc3fc863d00a6 0x18e2058c64f0082 0x4dc32780b10fca) (w 0xf7402540b18082 0x11dc2ed833b07b2 0x14e426384ff0a02 0x177c2ec84bf053e))) (q (q (w 0xf7c1eb806b0b96 0x914003404b8162 0x17aa025c04b0006 0x9143c881370e02) (w 0x7bc32f82a9112a 0x7e42f885ad07be 0xf4c3fc81cb01de 0xc2cc82730ac2)) (q (w 0x12c097806b0082 0x145c2b540b180a6 0x90413986990482 0x14c025812f0006) (w 0x1d9436b40cb8162 0x90413987010ade 0x1ac00187f90196 0x2c4029804b025e))))) (q (q (q (q (w 0xf7c3ba80a08197 0x90428b40a187ae 0x284065856904e6 0x1ac0208003026e) (w 0x2c4029804b025e 0xe00180b10d2a 0x21ea020c50d101d 0xeda025c4950762)) (q (w 0x18c2029c4090606 0x142c01a406b8a1a 0x2c60d687e08143 0x1732065c0030ba5) (w 0x2fc05588c31006 0x179c459828b0476 0x11e41eb80cb1146 0x1704038889d0e02))) (q (q (w 0x189c3158003059e 0x1c02038c06b0006 0x104c2e480cb87ae 0x17141e3839f0ff2) (w 0x201445740f98a1e 0x4c623c842e8237 0x3e42ba811b0b92 0x1ac2e185c5059e)) (q (w 0x6dc2c140f980e2 0x1c041eb84148237 0x1e8c19885db0bbe 0xf1c16787f90236) (w 0x3e4038806b0bae 0xe7c056841281f3 0x5d413840ad878e 0x175c3fc85df0262)))) (q (q (q (w 0x143c038806b01f2 0x1c4287803500e2 0x3e605a81b080e3 0x8e208dc50f036d) (w 0xc31240e181c2 0x14342b983e48263 0x4c408d813108da 0x11342ca411b8b06)) (q (w 0x169440285e882eb 0x46c0388003059e 0xf1c0f288ca8237 0x122a0bfc4950762) (w 0x22e415841878006 0x16342da824b0392 0x22740c383c70ff2 0x164c31741878006))) (q (q (w 0x16d43a641918b46 0x61c0c887f90b1a 0x61e038811b0006 0x6461c082210869) (w 0x1434315819b88f2 0x10d20d6c5a30b62 0x18ac23c83810c22 0x12e00182cf0096)) (q (w 0x16c4286815d0c55 0xb3c02585e7035a 0x1c400185a30b02 0x5fa025c1870236) (w 0x16bc3a6417f8a1a 0x46c0bf82cf0336 0xb3c0c8419b80e2 0x61c0cd858908f2))))))) (q (q (q (q (q (q (w 0x1c408d804b02fe 0x2b628780ac8323 0x19a4056857302d1 0x1c4025817d0322) (w 0x2b40ae858882d3 0x1c4025817f02d2 0x5ea025c1870236 0x56c45d40ad8a1e)) (q (w 0x204404e88410ec2 0x9b412288a50ce2 0x168c2e9814d0302 0x2b446d415d8006) (w 0xf1c167880502ea 0x1c408d804b02ba 0x1c421f85d68097 0x12e02580030c4e))) (q (q (w 0x1c611984af0f01 0x8ec01884e10b99 0x229445982010516 0xc645980ab0bce) (w 0x4c402580030dd5 0x2b40508130815b 0x3860bb80e08143 0x46e0d0819d0bed)) (q (w 0x4c413c83c700e1 0x2b405e80a1015a 0x12c001844a80e3 0x12dc40984e28143) (w 0x91c329821d0962 0x108410d40ad84da 0xddc25784b709c6 0x9b405683a506e2)))) (q (q (q (w 0x284038837907a6 0x16044348030815b 0x12c056809d016e 0xc600180a10b82) (w 0x1c4025818f0895 0xe01880030b46 0xc28780350141 0x10ec0cc81a28007)) (q (w 0x12b426684cf0946 0x141c240874910da 0x2fc14e4031851a 0xd5c1cc838c8097) (w 0x286241875080e3 0x2b61f483b90821 0x2fe1bb80f906dd 0x68a07cc3ef1181))) (q (q (w 0x129c356413183ee 0x5a61dd841282bb 0x5d607a87c505d1 0x156c1dd86b50bf9) (w 0x1a0c1cf85ce82f7 0x5a40bd84c90776 0x5fe024823882f7 0x5ea0c0c0030aa9)) (q (w 0x61e287817b87d2 0x646141823b0c09 0x20320ccc0030b9d 0xab20cdc50f079a) (w 0x8ec1368153052a 0x19ec2b141a18f1e 0x75c46e87550c26 0x13b413e8273055e))))) (q (q (q (q (w 0x190a0d6c60d0e56 0xc30b81ad08c6 0x131c28781a1026e 0x6620cdc19b0996) (w 0x646287819b0322 0x6460c880030b3d 0x147411884a50e41 0xa5415588dd03fe)) (q (w 0x804136850f02a6 0x22d411d85710f1e 0x66e287823b0e46 0x9cc188854505fd) (w 0x167c1cc81c3078e 0xb220d0c50f0b42 0x173c2e8850f0732 0x158a0d6c1910336))) (q (q (w 0x184c198834500ae 0xfac2de88c5082a 0x211c23786428363 0x61c28783cd0362) (w 0x6c60d681910c0e 0xfac03885871079 0xd5c1cc8363091e 0x15c2b241b7898a)) (q (w 0x10543108331068a 0xfbc2df83c7118a 0x7162878187036e 0x200425684af0161) (w 0x1b9c30f846f09ba 0x6c41e381b7038a 0x143c0cd81a1035a 0x22f2058c191030e)))) (q (q (q (w 0x2c40c881870342 0x111409d81248163 0x71c13341258836 0x36606c85a0830f) (w 0x10641a881870fd5 0x15c443d850f0a8a 0x15920c3c0b10486 0x1f8a0c8c6210e76)) (q (w 0x21ec1418571038e 0x167c05882430a1e 0x61c00180d88337 0x2c4121819b073e) (w 0xfb420940b1879a 0x366287839d079a 0x5c17f82b50385 0xd2c43188470026))) (q (q (w 0x5a61f38168830f 0x13c20cdc4a50eb9 0x219a0d0c3e108f6 0x1ffa024c84f0092) (w 0x12dc1c641ad817a 0xcfc02b41b18956 0x71638682ac836f 0x11020e3c0030c11)) (q (w 0x20fa0e4c13b027e 0x17420ecc3f907e6 0x118c3fa41998332 0x4ec008859683cb) (w 0xf241b7413b827e 0x91c422859e83ef 0x4f409c85950ae6 0x165413680c883ff)))))) (q (q (q (q (q (w 0x4fc09c825a8193 0x3c439887a0827f 0x9ac3ec40f1813a 0x4e409e85550b2a) (w 0x4600880150016 0x32209ec27f09d9 0x6b2064c595048e 0x11142dd41ad8792)) (q (w 0x8a423b847902b6 0x30407285ad09da 0xae415b82bb072e 0x35434d42318022) (w 0x1a8c1cb4233873a 0x90e1bc82b9056e 0x1552124c39b0aa9 0xae415a83b506de))) (q (q (w 0x147c19d84070022 0xbf417d82b70466 0xf5c124801105ee 0x8cc124838e8467) (w 0x8ce00882b701aa 0xbcc0be86bf03bd 0x64c29084510a76 0x153c22f81a70846)) (q (w 0x125419d877b092e 0xad417e85490576 0x11e400882f705f6 0x9fc124c3e10b76) (w 0x15ec26285ad0502 0x1552127c4c10466 0xbec127851f0732 0x93e00882f705fa)))) (q (q (q (w 0x92428f81f70aa9 0xbf417d82b9056a 0x15ec140827f05ee 0x13142d684c10466) (w 0x16ec3808011049e 0xf8417941f78982 0x4ca124c7c10d7e 0x58c02f888b1126)) (q (w 0x14ec12481df044e 0x69c29a81930a42 0x11e419d877b092e 0xfb403885548267) (w 0x152409980718a3e 0xbdc17e82fb056e 0x8cc2bd81f70022 0x1c2127c28104fe))) (q (q (w 0xbdc17e82fb056e 0x155a038c1f70022 0x3d42aa80f107a6 0x8cc2bd833b01e6) (w 0x76c012814284b7 0x31406186fd0306 0x152413f825b0442 0x8cc2bd805f0d7a)) (q (w 0x30411b8018804b 0x1f9c1cb41438b5a 0x155407880e5076a 0x16b40a180f301ea) (w 0xae415b833b004a 0x17c0fb827d0022 0xdca012c2330af6 0x50e04e85550732))))) (q (q (q (q (w 0x3cc06083ed072d 0x17c012851f0286 0xadc15a84490a96 0xbdc17e82fb0572) (w 0x7dc119857b0022 0x10ec0e78492804b 0x5ac22941438882 0x139c0fb8143004a)) (q (w 0xaec00882b705f6 0x1c2c00c41cf892a 0x5e40c581890552 0x139c0fb814304fa) (w 0xaec00882b705f6 0x114a0c4c1cf092a 0x139c0fb8143004a 0xaec00882b705f6))) (q (q (w 0x6240b7818b892a 0x904072869682df 0x1114249827d0316 0xaec0fb82b702de) (w 0x125400882fb09ce 0x14ec12481de8313 0x125c0d381930a42 0x5f4038833b0ef6)) (q (w 0x124c0dd84770a92 0x15ec13f816f088a 0xbec27381f70466 0x125415d8011056e) (w 0x9422981890b5a 0xadc15d84950286 0x7dc273801105f6 0x16ec12785ac804b)))) (q (q (q (w 0xadc1cb80e5004a 0x32c00881f70572 0x8c2012c0250b76 0xf5c23c85bb0982) (w 0x9601284ef09da 0x942ac85510aad 0x187c0c08556804b 0xbf417d82f7004a)) (q (w 0x8c07b40718022 0x135410b40cb81ea 0xb5405040f58962 0x22419480808143) (w 0x50e23284228113 0x1b9a0b7c1950925 0x1c941c983ab0656 0x26a0c0c4c106ae))) (q (q (w 0x26e1b0810b0962 0x1c12085c05f02e9 0x5d20c4c4c105aa 0x62e17082df0d1a) (w 0x80c0c9c1f50a25 0x9ac32a82a9055a 0xfd43734195848e 0xc94185883e834f)) (q (w 0x33c00c41bb8756 0xf0c41f40cf81ae 0x76e0cc85dc839f 0x20fa0efc3fd04c5) (w 0x99c46e41f78212 0x1194387423183d2 0x1de4215881f103a 0x29406781570032)))))))) (q (q (q (q (q (q (q (w 0xe6c1b980bf016a 0xebc25c40bf86ae 0x24604780910722 0xeb40c080950971) (w 0xd5c048837106e6 0x282048c41b0982 0xfd404d40958982 0xd5c1b583670dce)) (q (w 0x28600480908137 0x12e4249819d0419 0xebc0ec84450fee 0xd5c413881f05b6) (w 0x20220c0c2f90982 0x2840c080190782 0x60620d83570b2a 0x20fc37383d106dd))) (q (q (w 0x1f320c0c3570302 0x13041ab818105aa 0x6761e985dc8303 0xcec06080f301e2) (w 0x130402f86bd0316 0x176c1ab85b70da6 0xe6c2bb83990ba6 0x11140b787e08317)) (q (w 0x106c042874b061a 0x212436686fc82df 0x6403c816f03ae 0x1d41ba80a90176) (w 0xff4203883f076a 0xe5c1eb83f507f6 0x157c16582bd0316 0x17c02b86d30d7a)))) (q (q (q (w 0x106c26083570b6e 0x174c19d839b0aee 0x15e2ed81810732 0x5ac19783fd0925) (w 0x13041c284410876 0x20fa0b5c4490836 0x7c10583010d56 0x145421e853d08b2)) (q (w 0x125c02a805108ee 0x22c2ed833b05d2 0x117c2ff81490596 0xe5c16a809b0846) (w 0x5ac06e83570982 0xe6c2bb83990ba6 0x6040b8814f0032 0x7e02b84490836))) (q (q (w 0xe54028c0dd0135 0x6404a8495085a 0x7c2238171029e 0x1b9c1ca40558836) (w 0x125421680550122 0x5c40a78019012a 0x165420d801f088e 0x244373837280ab)) (q (w 0x15e1ab839b014a 0x20fc028c0510141 0x1ae40ab8465084e 0x111c04a841b0b2a) (w 0x22e0048055003e 0x119c21180510dcd 0x25420d85950116 0xb9a028c01f088e))))) (q (q (q (q (w 0xb2c02f81830db2 0x177c455884f02b6 0x111c24a841b085a 0x125421683948117) (w 0x6940df85348123 0x60c2e5813d0a82 0x5dc23b82d3030a 0x1cd421d831b02b6)) (q (w 0xb6c02f82e71116 0xaf41628019006e 0x10b41bc85d90122 0x144223841b0982) (w 0x7c02a85b70116 0x15c3e382fc80a3 0x165416286e7019e 0x2fa02bc4c106ae))) (q (q (w 0x22e22388a908ce 0x15dc045839b00ad 0x111c04a805500a2 0x13141cb401f803e) (w 0x141427a405581ca 0x173a02bc3270376 0x22e06a839706ae 0x136426d876d0b9d)) (q (w 0x7e4040409189a6 0xbec126806f00d2 0xe3c06e80e301ca 0x9cc38d83d3074e) (w 0x16542bb812f0abe 0xca419185d30376 0xc8c0dd808b0137 0x66425e80568117)))) (q (q (q (w 0x28613e822280af 0x3542db812d02c6 0xca42ca809b0b62 0x13042eb81bb0802) (w 0x26e0cc84c50b96 0x197c04080670c7d 0x4b412a8105021a 0x6ec2ca80d5024e)) (q (w 0x4ca033c3290332 0x75c0338577037e 0xbd42fc813d0936 0x172c04d850d0bb6) (w 0x176426084c50bae 0x19e0cc84010662 0x177c03380910115 0xed4198840d00ae))) (q (q (w 0x174a02bc1990802 0xc2c0e78057079a 0x213c02482dc80af 0x15e02b85dc8093) (w 0x19e1fa83fb107d 0x8c2045c0dd0031 0x12f445f40918a1a 0x19c1c7409b8a0a)) (q (w 0x111c04a40a581aa 0x2fe03085a8812b 0x33e20d844902e1 0x11aa072c4bd0f69) (w 0x21ac2db41498a1a 0x214026806303ae 0xc4c18480790b52 0x19c3e0836f0abe)))))) (q (q (q (q (q (w 0xd5c071838f07ae 0x17e20a7c7f70b96 0x175c0b184310292 0x17542e785dd003e) (w 0x175c1e9814e803f 0x17542e785dd019e 0x1a8200fc01f0b6e 0x21c1a6883f00ce)) (q (w 0x197a067c7c10abe 0x1654040812d00e6 0x5243ef855e8293 0xfc02182cb07ae) (w 0xb5c0fd80cf008e 0x33e023803f0086 0x10d409e81bd0265 0x17e419d816d0b96))) (q (q (w 0xb2c2ec80cf0bb6 0x21a067c2db0bae 0xcf42ed855f03fa 0x17c17486d30662) (w 0x10c16580cf0b6e 0x2d40154043807e 0xaf43e580188057 0x74416582e70056)) (q (w 0xe6c1ab8067014a 0x1982052c3d1009a 0x2961cd80a50d12 0x354052868901f9) (w 0x2ec0b240a58736 0x22e071808a816b 0x33e1ab819d06e1 0x33c05a8043003d)))) (q (q (q (w 0x2d200fc0a50aee 0x172c26283930086 0x15dc0678357003e 0x221200fc5d3014a) (w 0x177400f81c30612 0x7c07180b4803f 0xf041d9401f819e 0xb5c07ec83f0087)) (q (w 0x19c071838f106a 0x7c0678357016a 0x1fc0f88126803f 0x1fe071807903de) (w 0x1c3403d828f0259 0x7c2ca87a10d26 0x46404040cf816a 0x22c037811103f2))) (q (q (w 0x165403f80b5019e 0x20fc0fc88b680ff 0x157c03f80570782 0xb2c175804d0f52) (w 0x174c44585b705ca 0x7c05285770732 0x4461e088ac819f 0x20c02b832300fd)) (q (w 0x134088883f00fa 0x2942bb805b0abe 0x6416b807e8267 0x1f40938105021a) (w 0x157c037808b009a 0x436052857700b6 0x43441f83c10f41 0x33e06782bd0266))))) (q (q (q (q (w 0x1e416b81f7024d 0xda405a807f01c6 0x13402d855f019e 0x1fe00f80a50aee) (w 0x7bc03987d70031 0x49c09681050cbe 0x1294021883f00fa 0xb2c2af839703f2)) (q (w 0x3cc174812f0182 0xd5c2ca807f01ee 0xe642e980a50aee 0x284096407f803e) (w 0x175c41f816300fa 0x172c25284c10086 0x157c0608055072e 0x1e8c02c80f30596))) (q (q (w 0xd5c03f85b700be 0xe642e980a50aee 0x1cc1a3407f803e 0x4b408381f50cbe) (w 0x28603e838b024e 0x3cc037804d0105 0x4c2041c0c10116 0x1bc3dd80cf83d6)) (q (w 0x41408382d70032 0x2840418127072e 0x15dc1ab859500fa 0x49a00cc01f014a) (w 0x1cc08840838106 0x1e403d80b50346 0x42402184d10106 0xd5c2ca8019107e)))) (q (q (q (w 0x176c19880a50aee 0x1fc19e855f0676 0x6600f83990ba6 0x1bc0888089107d) (w 0x22c034809d03f2 0x4bc41540438032 0x8a42a1816080d3 0xc841a3888c80ff)) (q (w 0x9f409581070eaa 0x98441f807d00fe 0x16dc126806f0222 0x6c034855f0086) (w 0xe2402a808b0b96 0x15dc1ab85950182 0x6404e84e7014a 0x6e00f83990ba6))) (q (q (w 0x4b4094807d03ed 0x47c02b80848087 0x1cc137810f022e 0x10c142865f0eaa) (w 0x6c034855f0b2a 0x7c1cc85d3013a 0x15e00c80a50aee 0x1ea417480390195)) (q (w 0xf6c2a3407f867a 0x1494021833304fa 0x401c809f05d2 0x604680ed0bb2) (w 0xe5c25280a101f9 0xb9c35e82cb0bb6 0x1fc2af80010196 0x15c07680eb066e))))))) (q (q (q (q (q (q (w 0xd5c2ca80190036 0xe642e980a50aee 0x9cc2ee4001803e 0x6e03a81170033) (w 0xe605280f70aed 0x1e72021c0510ba9 0x176c2fc833b0342 0x33c042405187b6)) (q (w 0x41c13e8051069a 0x38c03c8127025a 0x14603a83010b2a 0x174c02880b50035) (w 0x41e8801f0732 0x605285770086 0x10341da86e90f51 0x16c19e8039013a))) (q (q (w 0x15dc000855f025e 0x7c1cc85d3014a 0x45c0f5870c8003 0x6e2ca80b500ea) (w 0x6e00d80790109 0xcec2ed88190bb9 0x19c00f83990ba6 0x7f400d40398002)) (q (w 0x44a00dc075069a 0x1ec09080b50e1a 0x1b52021c59500f2 0x1460f387550e1a) (w 0x93428987db0ed9 0xaa415780630e96 0x45408b8123016a 0x165402880430102)))) (q (q (q (w 0x144042830d0032 0xed403a801b0086 0x157c0338039080e 0x41eb83870f82) (w 0x139c00f83990ba6 0x605285770b2a 0x1e7a00cc2c50f41 0x1fe42ee401b8a0e)) (q (w 0x20ba000c0010bbe 0x74c249401f81c6 0xbc18982c68073 0x9c01d8554805f) (w 0xa144484027811e 0x8b413d40438eaa 0x8e2028c201042e 0x130c0b9871103a6))) (q (q (w 0x106c2c785e080af 0x85a033c35f001e 0x1fe10082510456 0x2643a2821111a1) (w 0xd6c25780090836 0x10f2004c09706be 0x24c004807f00ce 0xb72004c41b0986)) (q (w 0x10f411c832d01be 0x12e412b800f0bc2 0x130c20d82010012 0x1d141098134801f) (w 0x3c02880ab011e 0x12e412c825304ae 0x80420d84c30012 0x6d4053821a8013))))) (q (q (q (q (w 0x5cc0d18153084a 0x2400a82010836 0x10942338038801f 0x12e40d1821309e6) (w 0x24c02b8239046a 0x2400a8201011e 0x3c21e85e1065a 0x86a007c4c30836)) (q (w 0x1460a98425036a 0x1440d180db00ad 0x106c00a8009001e 0x4d414e40098402) (w 0x8ec270855502aa 0x24100841b0516 0x54c09a8050801f 0x4a00ac2010836))) (q (q (w 0x12e41ac86e70286 0xb74023823904ae 0x1fc40d182010872 0x3c09d841b0946) (w 0x15ea033c4830986 0x196411f807f8f16 0x5040aa854b0572 0x2060bb815b0836)) (q (w 0x20e21386f10569 0x17cc040822d0fa5 0x19c22081770106 0x128c3f882010012) (w 0x130c007813b0836 0xadc0aa808280cf 0x106c21e843b02ee 0x130c007813b0012)))) (q (q (q (w 0x226038859a8103 0x109a045c08302aa 0x12e40a9805106ca 0x8e422d84f3052e) (w 0x5dc2f0804700ae 0x24100841b0116 0x204261800f0276 0x15ea007c08100ce)) (q (w 0xadc39687350f26 0x5340aa87a70a96 0x24041808b0282 0x146008841b001e) (w 0x15e26182db112d 0x34132848308e9 0x1e9c161821b084a 0xce20d82b50066))) (q (q (w 0x13ac1eb824300fd 0xbdc2cd86470a96 0x109c0a08155004a 0x540d186ab0066) (w 0x7240ad817308ee 0x130c22085f30876 0x15c02880090402 0x11d2012c41b001e)) (q (w 0x12e40b9848509ae 0x34355835d0346 0x109409a82c30436 0x5415b8155084e) (w 0x14400482010986 0x9416a841b00ae 0x4fc4124009801e 0x144004800b0272)))))) (q (q (q (q (q (w 0x2620d800f00ae 0x80411d828b1099 0x49a005c009086e 0x86a007c10907d2) (w 0x49200ac15304ee 0x97c38580258e86 0x130c11d85190dc2 0xce00580110402)) (q (w 0x1d9a028c4c301c1 0x15e14a870b02a6 0x5dc222801103a6 0x144005841b0986) (w 0x73402b40518402 0x8ec00884c30e8a 0x1c2c134802480cf 0x23c044860304be))) (q (q (w 0x8ec019805100ce 0x111c00882010986 0x222004c00b0012 0x82005c0a70172) (w 0x1a44423402182a6 0x5ec1e682790ca2 0x3a409b850b0006 0x9b428786fe804b)) (q (w 0x14612382a88067 0x4aa033c0d1040d 0x1414379407f820e 0x20e28384868103) (w 0x15a045c011031d 0x12fc01840578512 0x2361a281868063 0x1052047c17d036d)))) (q (q (q (w 0x222049c3bd07d2 0x9e408b4097801a 0x2cc44d4099879a 0x118c3a98728813f) (w 0x142c40040a18a1a 0x1874001860c814b 0xa440f382a8816b 0x54c1ba82930346)) (q (w 0x226c25b8203022e 0x91c32a819f0cb6 0x16f2065c0bd04d6 0x1852067c5c70006) (w 0x123436040d1873e 0x346068810281b7 0x1c4a070c1a90531 0xae399802b096e))) (q (q (w 0xac07f40eb8206 0x18b41cf80b701a2 0x3ac07f402b848e 0x142068c247016e) (w 0x20e4149849101c2 0x16cc06583d10782 0x226c32a84b10956 0x18ea065c0b704d6)) (q (w 0x56c23b86b30d4a 0x9f4111851b0c9e 0x32c326819507be 0x16cc32a84ab096a) (w 0xe6c311802b0802 0x16cc06940cb81a2 0x193a069c0cb0bde 0x34c261863b07be))))) (q (q (q (q (w 0x17bc1cd86230c9a 0xae068802b0196 0x3a401584e70ccd 0x54c32f402b8196) (w 0x4041f681d08197 0xac30a40d1873a 0x34e1ef837e8057 0x6a070c3d30f55)) (q (w 0x111c01840eb8526 0x76c00085ce8063 0xbe01781b88003 0x1dba07bc50d1191) (w 0x20c02440fd83ae 0x2440cb81f48093 0x20e15981fb04da 0x436000824708c1))) (q (q (w 0x12841958445089d 0x187c0e98343118a 0x13240f486c701ee 0x17dc08d8469094a) (w 0x200441d86750ed2 0x10fc13685a1078e 0x446136800081ef 0x17600185b300b9)) (q (w 0x153208dc7b10bdd 0x9ac05e821d0196 0x188a065c5b306f2 0xac2c580cb10a6) (w 0x32e08d85c704fa 0x1d5432485fb0ad9 0x162c2d982a903ea 0x87410181410056)))) (q (q (w 0x32c13580bd042e 0xc9c35840cb8b8e 0x106c22387f08237 0x9a40f982ae823f) (w 0x48e285869e8243 0x1c32092c3c10df1 0x197c03f4127851e 0x22203fc75503e6)) (q (w 0x9b40414129819a 0x2ec05480888107 0x2ee00186128153 0x4a2096c3c90825) (w 0x52c094c8c70d76 0x2ec32441319136 0x4ce11d80008177 0x37e07380df0111)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,180),(1,16980287575),(2,1157564203730337832),(3,139102516609205),(4,127008962437301),(5,131953543258246),(6,119860593524869),(7,123709756194958),(8,163),(9,119860593524871),(10,9335083925129450070164),(11,119860593524883),(12,8449599695888791535749),(13,1148550411634589886),(14,26391030702085),(15,9076798001593970188423),(16,9335083949869669720237),(17,37934694834182),(18,9335137995815922622489),(19,116558367203465),(20,846777897163235461),(21,16912916633),(23,71334445664062866655125668),(24,9408924972111030050978),(25,1139534413132374178),(26,140754468642997),(28,1144046262788145343),(32,139104396083413),(33,797226204553945230),(36,1148550411634647254),(37,8449568153646822473861),(39,247720521641435143),(40,855787295441551513),(41,3911146644473366822944),(42,999917328870719671),(43,1031429330310701218),(44,436871705521192977),(46,117110136447063),(51,828746454008995975),(52,53327991848977),(53,16980517077),(56,80273342496881),(63,999896434928132238),(64,140204712779959),(65,9445872508948515823778),(68,131951194325124),(69,1139537714687156393),(70,9335065931074389024913),(71,1080989812233936913),(72,1139543212245262498),(73,140752589643984),(74,1085494519158989007),(75,8855419053362740609158),(76,1139534412930777228),(77,77078356178959722744570018),(79,846776246755074181),(80,9335137994714465665188),(82,9335137998564702724284),(84,131955690741894),(86,1013430327178862800),(87,1139546507760279705),(88,16980385975),(90,139103657705574),(93,16107044951),(95,936832844864520327),(100,16979878041),(101,1135024216435237032),(103,11275001896),(104,8302003208254521524359),(105,69825498636310),(108,139103322169497),(109,9408970012505484394658),(111,1080982120351064196),(112,1139528917520515253),(114,9408924967162288111778),(117,140203907670238),(119,120960574783635),(120,66498853138067003025858581),(122,9482766002593493065876),(123,633901773564549397149853851734),(124,1013430876934627473),(126,97309530816537),(133,609133602644441458769637146649),(134,140203907104921),(136,2072765),(141,77078097798430905121358003),(143,1085494519158710445),(144,1153025970359607441),(145,76473450434700799750308045),(146,120410818969748),(147,12819341474),(148,594278926599042270773055225988),(150,1153045214564909269),(152,4868332966699354367756655903580308),(153,1515703),(155,1139537711398584407),(162,1315073633730756612),(172,1026915284316102788),(174,76171440408285519812329668),(180,9445872500154771898583),(186,609133602644441458769033109512),(188,819750800968704134),(191,74356280566225577106915463),(196,8523409190731657134287),(200,8855401004872927723568),(201,77682855991259632810467490),(203,8412562077158187901096),(205,1130522268155822230),(207,117110136447129),(209,102266259734690),(211,8449613206687674122437),(213,1031427681043259561),(214,123709488275637),(216,999917878962077875),(217,1135030815786934417),(223,8523227183),(224,140204713017532),(225,1139534415213011140),(226,1153025970560942242),(227,139103254085719),(229,990909028627521669),(239,1148553161084690594),(240,33853833920188962826453008),(242,1139543212379906212),(245,1085481871150817420),(250,132503634845858),(255,1335320),(260,999912929481638033),(268,828762948898160788),(275,56628540153878),(279,855785096552431766),(283,1107989974220185750),(286,9076870067985173766183),(302,10268876934),(307,139100905914530),(323,1013423728363749521),(330,105015642783906),(332,1148517422460141730),(333,114910844297326),(355,116561924366468),(364,97315973308454),(395,99517145038996),(396,131957302001805),(398,69825498570784),(400,7010609527006506008721),(425,1071984270166769830),(426,9445872480910767833233),(433,1139534415213011077),(438,4787215711312250152694669966196900),(475,477432693832400972),(497,69825095983126),(507,9408965512754617868478),(519,77380144799411771899838671),(537,56629546901545),(543,139103321890985),(545,83572547723273),(558,463918594066292761),(569,108309479432200),(584,1148555360443424943),(585,1144046262788145326),(635,9445881522749001294014),(637,1153061708313116862),(638,125355601207437),(650,213856219611140),(663,10201579544),(667,7969948287086235811880),(674,1153045214430691535),(678,125356472975401),(680,17114833111),(682,116558031536260),(683,138548264091780),(713,1148557008569884834),(724,936828446482432135),(725,963850593599782998),(728,1153060604170485913),(742,1008886589873487968),(762,81915294171144),(768,860283745827127432),(793,22542538678277),(808,1139543211977179343),(811,56631157776406),(813,1026941673467609241),(814,116558501437572),(815,12819202210),(818,140204712886453),(823,1112492474403037332),(825,1139534412930949282),(826,9445872508951536042172),(827,1153060608666992819),(830,139100570427539),(831,959370087072440467),(832,9445800442560935329997),(834,8302016734450324963473),(835,5152341178370925285346085134778534),(836,1253525),(837,117108190126104),(839,9445872477612232949908),(840,1153060609002676412),(841,65592084914381524554621062),(846,9335052421375286984858),(852,972878685924434053),(858,16980336855),(862,62128917086216),(865,140749837828258),(868,436871705521209361),(869,38487470710809),(871,117661570228361),(872,62128917102600),(873,508960088904769561),(877,62128917102660),(878,8117522258917231566982),(881,8707709976289488437393),(883,1031444175731146949),(886,1139537711398125655),(896,69826572509278),(897,990895283725566097),(899,9076811514592278274246),(900,77077322882042025806602388),(902,12685000866),(906,10134208599),(907,1139511872942538905),(908,62126970576913),(910,1139543209225412770),(911,3579060193706555678737),(915,120958897053844),(916,9445872513900143747260),(919,1022420481855627428),(922,8892371100950437871782),(924,1153054008040399010),(926,8523224525002509566087),(931,138548532461622),(937,1130533264211607716),(938,102266460979345),(940,954862636805177476),(943,74357498236005668643004591),(944,391843405828882440),(945,14429888659),(947,103366375415972),(949,999917327528108167),(952,1139529467276443829),(953,122609976639614),(954,140204712902839),(961,8412706206640183353512),(962,140203907317905),(963,9408924967160140701858),(964,1135025315879510148),(966,139100503318676),(977,43985163067417),(978,12645793054724),(980,53330877554705),(981,990910129817288885),(984,14295687349),(985,9335115471767049961634),(987,1153054008510218385),(988,999917878961684551),(989,936845489248256133),(990,9445872508951535780027),(992,53332622385169),(996,17593863929873),(1000,990904630581035153),(1002,792713258406576263),(1006,9335065912380409266324),(1012,8855513613009849483408),(1013,9445872500154570481852),(1014,972878684850651271),(1015,626473226191728016115015000226),(1017,62128917299292),(1021,26391030824977),(1024,9445872506202488479932),(1026,47833453879321),(1027,9224480049372071608498),(1030,140754468946140),(1037,9335178527112722751676),(1040,999917878962151559),(1041,9076838537839242788999),(1044,1139543212782297220),(1048,139102651064473),(1049,846777896827977890),(1056,47832447107097),(1059,119860996194508),(1060,1144046262788145329),(1061,122603130593312),(1067,67707742059747067812823188),(1068,1139534412930891929),(1071,131951059804241),(1074,140204712927415),(1076,391843406902665236),(1077,463901001410486280),(1078,9445881521099197178046),(1080,572010484828921881),(1081,116561924366485),(1086,968375085223280776),(1087,572019281593335895),(1089,1013430876867567824),(1092,463901000940683289),(1093,43985028849689),(1095,74357129229057799958372487),(1101,846776246755074196),(1108,1085497268072390852),(1112,981897982156013608),(1132,17114833116),(1135,77380587498733948458254481),(1136,139104060399804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2741185,get4 s2741185 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2741185 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2073c7390001 0x1ec400041358f0e 0x7d438687268277 0x174065413d83d2) (w 0x27a02ec6230c2a 0x71c30c40cb82a2 0x72c0778070827f 0x50e2a6800081df)) (q (w 0x5261e183d5108d 0x86a0a7c0b90eb1 0x138a055c2050156 0xefc1ac8807041e) (w 0xa8409541518992 0x1cc14c407b80f6 0x212039c07b021e 0x216424849303aa))) (q (q (w 0x25e00b8013012d 0xf5404b41578756 0x9ac00041618786 0x5ae373836e82cb) (w 0xdca07fc0d501fd 0x6b4000416d895e 0x2f605e800082df 0x22a2091c3490245)) (q (w 0x22c20b8c4630dce 0x814000417387f6 0x4fc42c86ec82ef 0xb64154417b86f2) (w 0x304110827d0202 0xf7c06983a109de 0xde4123817b0066 0xc2e7826d0b3e)))) (q (q (q (w 0xabc14d86128203 0x4fc2878025082e 0x34c1eb827d09d2 0xe8c063837f044a) (w 0x9b41bc81010afa 0x522012c0030b9e 0x199428284bb09ee 0x182c01286170b26)) (q (w 0x96001859f0b9e 0x4fc2cf86730dd9 0x14da069c00306f2 0x4a432e825d00ca) (w 0x92c2d8850d0d52 0x10041d0859f026e 0x9406780d306f2 0x22c30540658006))) (q (q (w 0xc01280cf00ca 0x1961678804804b 0x99a045c2470001 0x211c348807503d6) (w 0xd3c28586510126 0xe8a049c3cd0b3e 0x413c81130d12 0x34e1e681090d6a)) (q (w 0x234080c50f0829 0x2361e683ed0d6a 0xe8a094c34b0d09 0xfbc04b8075017e) (w 0xf3409481010252 0x236069808d0126 0x23405fc00b0db9 0x24c1e6800104f2))))) (q (q (q (q (w 0x243b085e2811b 0x1b3c01e835308a6 0x16a42be804d00c6 0x26405f809d0d12) (w 0x1c0430686ed04f2 0x25c3038075010a 0xfa41f686170252 0x184c20083d707e2)) (q (w 0xf3404680f90126 0x1114032860c8013 0x11c02280390bc6 0x3c095857d0fde) (w 0x238403c86890632 0x9e405f8113022a 0x3e4049859f0002 0x181c20985030992))) (q (q (w 0x1a7425984a90d6a 0x23420881290212 0x2004c009079a 0x51c000400f84ea) (w 0xf610a80008073 0x2022c2170001 0x86c000404d816e 0x21610e800080cb)) (q (w 0x2046c0b90001 0x28c0004093814e 0x28e05980008133 0x2053c2450001) (w 0x80400040b38296 0x2e61018000816f 0x205fc2650001 0x54c00040d3829a)))) (q (q (q (w 0x4060aa800081f3 0x2014c0290001 0x1dc400041098e5e 0x4a63b18000822b) (w 0x2095c1970001 0xd5400041378d1e 0x52611b8000828f 0x20a5c78d0001)) (q (w 0x1d9c000414d8f56 0x55610c800082a7 0x20bdc19f0001 0x1c240004035806a) (w 0x61e32d80008303 0x20c5c2990001 0x10fc000418f8356 0x65e3ee8000832b))) (q (q (w 0x20ccc66f0001 0x1c5c000419d862e 0x1e0038000833f 0x2057c0af0001) (w 0xdb400041a18cfa 0x6b63c180008357 0x20dac89b0001 0x19fc00040f581ea)) (q (w 0x15e02b8000836f 0x2019c0330001 0x54000405180a2 0x2e0058000802b) (w 0x2025c04b0001 0xac00040218042 0x38607080008057 0x204fc09f0001)))))) (q (q (q (q (q (w 0x20c00041318262 0x17602e80008107 0x2090c1210001 0x32c00040ab8156) (w 0x53e0a780008197 0x207bc0f70001 0x544000411f823e 0x6039800082a3)) (q (w 0x25a039c495011d 0x25a0dcc3c107a2 0x6ee28787eb0a8a 0x5ae1cc835702d5) (w 0x6000807b0e19 0x1ee30680250c0d 0x184c2cf877301c9 0x21cc03240e58c2e))) (q (q (w 0x1ca4050830f0962 0x286088850d0cea 0x2941b188290385 0x6f60ee87fa814b) (w 0x6f431081e91065 0x13404281410b42 0x19c2b241bd8116 0x2e42d581a3037a)) (q (w 0x1140db810101f2 0x22c02685a1010a 0x19e0b2817b0b7e 0x6f608886890089) (w 0x181a0e1c3a10fd9 0x11c0bf406780ce 0x15c099822e808f 0x71e07c806482ff)))) (q (q (q (w 0x3fa0b9c3f502e5 0x1361cd804d0116 0x5d20e4c3d10fa1 0x1daa0bac7c107ae) (w 0x1574160869302e6 0xaf41538719035a 0xd40708007000a 0xf4c1ab8591022a)) (q (w 0x33c2df88310aea 0x45a002c5c704e6 0x3ea037c06f011a 0x16f2030c06101ae) (w 0x4040324005800a 0x3e43a984de811b 0x444008865f08e2 0x33e0888091055e))) (q (q (w 0x4561e5868109c9 0xce064808b0065 0x1ec22e81950009 0xce019857d0c0e) (w 0x2840678101058d 0xfb408a859f0c16 0xce28780330222 0x184c2b1808f0c15)) (q (w 0x65400280330012 0x11c4001861a8013 0x4440dd83991002 0x143c1e3880d0992) (w 0x75c00181908067 0xcc32f82af11be 0x117c00881bb0732 0x203426481111002))))) (q (q (q (q (w 0x3da019c50f078e 0x143c01980a50006 0x12004c0090222 0x31428a4033831e) (w 0x2c42f2408f8186 0x19c30d40a58012 0x136304804d00cf 0x28c026839d01fd)) (q (w 0xaa051c0670116 0x143409b40c381b2 0x33e0b28084818b 0x173206cc1110089) (w 0x19c05180c30252 0x236418a81c08147 0x34c00240c38222 0x35c068804c81a7))) (q (q (w 0x136033808b0146 0x1b2051c00f0195 0x21f41fd8029111e 0x31425b816101aa) (w 0x1a240de80af030e 0x32408880670116 0x11bc03b406d8056 0x101c1da84e3022e)) (q (w 0x3ec01f839707ae 0x3e442f808901ae 0x31407a84b70202 0x6f40cf80af026e) (w 0x44404586890342 0x19c015806d0192 0x1434041403f809a 0x2640bb80d8809b)))) (q (q (q (w 0x40404f406d8116 0xaa430081a280ef 0x1d5401480a3005a 0x67c03080b90112) (w 0xfc0268689037a 0x32408880670116 0x672016c02b00da 0xb407481ff0d12)) (q (w 0xde40e18554805b 0xfc001802a807f 0x20ca01fc08b005a 0x5ec01c813103f6) (w 0x4e401683790116 0x33442b404d836a 0xb41bc803f036e 0x4ac0c9403f8116))) (q (q (w 0x40c15683a10006 0x1dc014865f1066 0xb41bc803f0146 0x6d409c804d0116) (w 0x1862588044807f 0x432033c08b0089 0x3ea036c1b50272 0x13f4014810f023a)) (q (w 0x1b9c1ba402982b2 0x2243f683a10372 0xffc0d4802900ee 0x13fc026805107ee) (w 0x66401683790526 0x4e40c0808b00c2 0x19c0bb84b7036a 0x6a43f4402980da))))))) (q (q (q (q (q (q (w 0x13414980510642 0x6d409c81810116 0xa403680670172 0x4e40cb802a8053) (w 0xa401f808b036a 0x44a014c68902ca 0x178a015c1050126 0x12016c5e50006)) (q (w 0x118c020403f814e 0x155c03580888083 0x146014852e809b 0x2082030c0bd029d) (w 0x131c04d406787f6 0x1b60f6800480d7 0x1201cc0390009 0x7e4002407783c6))) (q (q (w 0x2260fd80048107 0x12045c2410009 0x2cc002406380c6 0x2660b380048127) (w 0x5e2002c18d0009 0x5f4228409b82fa 0x1360268554813f 0x4b2051c0570291)) (q (w 0x29e1cc851107da 0x961bc80250169 0x3c40b7833b0c59 0x130404f815c815f) (w 0xf441fd8143072e 0x18541ab814d0372 0x222c3d182bd0596 0x185204fc6230182)))) (q (q (q (w 0x27c19d862d02de 0x192407988690c46 0xc141db409f80be 0xfc02e40b38d7a) (w 0x13ec06d84f8818b 0x32e05e80ce8193 0x15f201dc03b010d 0x15e2043c58b0006)) (q (w 0xfec10440cd8162 0x2160498084819f 0x1f52049c0d302a9 0x154409f406380c6) (w 0x4425e81de81a3 0x35e167843281ab 0x103a06cc1630861 0x2c42f140db87d6))) (q (q (w 0x11742f740f18012 0x3402640f38c76 0x62a006c0170026 0xa4c154806d00ee) (w 0x162a009c03f02ca 0x1dc0e24017819a 0x167c00940cd8562 0x3de00485e281eb)) (q (w 0x32207dc00f038d 0x11c437140c98526 0x1b4a07fc11101f2 0x15f430483a70f72) (w 0x4162a886148207 0x23c076852d0289 0x55c46c408f8c66 0x18543ba80810186))))) (q (q (q (q (w 0x141414981468103 0x2042f1871f0ac6 0x1824303859f0c2a 0x3d408280290afa) (w 0x20407b88650103 0xa42be40818c2a 0x141c2cf80e68187 0x1e142b140e78102)) (q (w 0x3c113808f00b2 0x139c07280290afa 0x3d40b18081092a 0x3c06b8606801f) (w 0x3d430680e70bc6 0x3ac040400f8c12 0xe0a047c00f07fa 0xf5c2568841047a))) (q (q (w 0x31c149801b10da 0x141c2f180290afa 0x20400784810976 0x182a00dc08f0c0e) (w 0x167c007801b0062 0x3c430a400f8102 0x132007c00f0037 0x4400940318252)) (q (w 0x20609787c88027 0x1d54032811b0f75 0x6e408381190202 0x374057800100e2) (w 0x59404f80bd01c6 0x42c165856d072e 0x192419d86d100e6 0x17c0078357097a)))) (q (q (q (w 0x1440a1806b0526 0x44009837909ce 0x12c06f400181aa 0x1d1c0998135016e) (w 0x50c03580010bde 0x4c00784e706f2 0x18b406880018022 0x5bc00740018002)) (q (w 0x69a000c3fd0002 0x36c006401387f6 0x146285812302d2 0x132035c28f055d) (w 0x208a038c0a90032 0xfac0b5408f8982 0x1d7c006409f87ce 0x138c47087b3095a))) (q (q (w 0xe5a054c0110982 0x440d140af81ba 0x356008865e81a3 0x1c3206bc0110d85) (w 0x4438e40db8022 0x37e008883281bb 0x62a072c0110529 0x4402b40e78022)) (q (w 0x10e008804280af 0x4f2048c0110121 0x4403f40eb8022 0x3b6008812680ff) (w 0x28a078c01102fd 0x4406640a38022 0x4600880c8819b 0xe641e3809f00a1)))))) (q (q (q (q (q (w 0x1b406a82ac80a3 0x6fc0c2409f81ae 0xf1400640c982be 0x27c07680cc81af) (w 0x3541518702819b 0x33628980cc81db 0x3d616683350f45 0x2b644180ad01ad)) (q (w 0x1c1a052c0a50c45 0xcc40d987a30596 0x3de047804c81af 0x5e00b80090b15) (w 0x406097833d02e9 0x41632680010c45 0x1b2c0ad82cb0e69 0x22a40a082bd0306))) (q (q (w 0x41e02f846303ca 0x17ba02dc05b0201 0x2540b84101805a 0x189405886348217) (w 0x29605286188163 0x13200dc01b0c11 0x1b9c00c8013003e 0x3c30b401986ae)) (q (w 0x4940e4800c803f 0x32e01f80ca821b 0x9fc0f0410f81a6 0x194255805b0446) (w 0xd5c3208165017a 0x6940a080c902c6 0x32602f886b1112 0x324053c0a70c59)))) (q (q (q (w 0x2f408640c9892a 0xd5c02d81650ada 0x130404a80a700b7 0x188c2c580c90c76) (w 0x2560878029020a 0x1924053c47901b1 0x1eec04d86868193 0x23c03f804d00d6)) (q (w 0x5941fd807d0252 0xd5c200805b0a26 0x16e260821f0002 0xe640c480d70159) (w 0x1cc2b6805b0c5a 0x32431d84c10836 0x4142c580950c92 0x43c014862306ae))) (q (q (w 0x4cc025878880b7 0x17bc26280b70146 0xaba025c62300b6 0x14441e4816501d6) (w 0x21a406a862d013a 0x47c024864d10e2 0x4cc2f780c501e6 0x162c025837900ba)) (q (w 0x2cc43f40498052 0xea02dc0f500be 0xfbc03e828700fe 0x43407780ed0366) (w 0x18b41e48165024a 0x27432083e300b6 0x17bc06380c510d2 0xee1bc805d0266))))) (q (q (q (q (w 0x12dc24880fb01cd 0x5941b9816d021a 0x100435e83a5057a 0x17bc02f8869013a) (w 0x15b401d864d0976 0x3cc024864900e6 0xde4062805d0266 0x16e02580290b16)) (q (w 0xfc414981210021 0x12ec02d862d0a12 0x1cc2b6803b0c9a 0x4cc024864901e6) (w 0x12c1bc80c500ba 0x792008c0290b16 0x118c260810b02a2 0x19425580188093))) (q (q (w 0x1ad41e980bd01c2 0x4c07b40198156 0x33a025c357058a 0x4a4038810d01c6) (w 0xc202dc3d3017a 0xb140098055008e 0x2dc07284c506ae 0x5605b801501c2)) (q (w 0x60c06a87b70885 0x12b40d5814101f2 0x44433a87290cee 0x1242c281630a1a) (w 0x29c2c2403188c6 0xc42c480010b1a 0x12c00980ae8003 0xd5c15e86db0596)))) (q (q (q (w 0x162400080e10982 0x1a2c00a40018062 0x43c00880010af2 0x5c2c040018052) (w 0x42000c0290002 0x50400c40138082 0x38200ac2731112 0x5e31c86bd057a)) (q (w 0x107c0d784210151 0x38408b80190582 0x5400b83d3017a 0x17b200ac05f04e6) (w 0x5409d80e108e6 0x4008801300be 0x12b40d54015821e 0x444394867709ca))) (q (q (w 0x118c44481410a1a 0x4cc02b82aa802f 0x179c28680910222 0x1440838627002e) (w 0x440878001002a 0x1cc02d85668003 0x44401a862b054e 0x43c008816f000e)) (q (w 0xdda000c001002a 0x1af415e83d3017a 0x188420083a500be 0x42bf810f0026) (w 0x29401480110006 0x600880030002 0x202008c0bf0f79 0x4e3d480690046)))))))) (q (q (q (q (q (w 0x33200ac0010185 0x34200bc00f0802 0x143400880f900d6 0x408880a10122) (w 0x5a008c0010c2a 0x1dc1544017807e 0xf405c80d501a2 0x8200cc03f01a6)) (q (w 0x64238806d005e 0xfc00b81110212 0x1e9200bc00101a6 0x77402c86c9003a) (w 0x7600086148033 0x1004071884b0205 0xf8c02940218c26 0x181c06383df063a))) (q (q (w 0x158c037804d0042 0x183c074804f0032 0x3c30b802b0c26 0x206c00640198222) (w 0x3541d380cf0336 0x38c16d804301fe 0x13403c80010d6a 0x1ec088802b00de)) (q (w 0x100c2b187010c1a 0x3a42008019025e 0x184c00b800f0c2e 0x441da8001003a) (w 0x234026400d802a 0x6c406080e30bea 0x1b441eb82cb0206 0x4a41d3805f0fe6)))) (q (q (q (w 0x430980e90802 0x3c43f86168033 0x181c0888018801f 0x5c00e800d001e) (w 0x5400880010c26 0x6a006c0010bc6 0x3c2006c00d0002 0x1dc04c8005004e)) (q (w 0xcc069800101b6 0x6006808b0126 0x54c154814101f9 0x4cc02b801502ca) (w 0x37a000c00d0002 0x34403b800582ca 0x59401c80450172 0x3601f80bd0196))) (q (q (w 0x15f2007c0850099 0x12008c029001a 0x27c01c85130112 0x1c0b2803f0196) (w 0x1e2738005807e 0x158c03a808300c5 0xdc0338013012e 0x4c005800e8027)) (q (w 0x4a435a850d074e 0x44401f8029013e 0x2e00880070c2a 0x139c00580050c11) (w 0x2e0008142800b 0x16000861b000a 0x3e00180010c69 0x404099800300b9))))) (q (q (q (w 0x3e00780048023 0x185406386570049 0x178c09980dc8027 0x185404380bb0026) (w 0x3c002802907be 0x1b2401d856c801f 0xc0148087018e 0x440028007001e)) (q (w 0x1cf2003c00506f2 0x2d403080b70e2a 0xb4099814b0e02 0xde430a83df0026) (w 0x3c00280290afa 0x160008625000e 0x18d405880090bd1 0x1600280010802))) (w 0x2c002800d003d 0x7c0018634800f 0x8005000e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h52 h58 h59 h60 h64 h78 h79 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2741185 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1265 121),Z2435,Z4096⟩,⟨(R Z400 u80 80),Z1571,Z2837,(R Z400 u80 80)⟩,⟨(R Z616 u80 80),Z1905,Z3292,(R Z616 u80 80)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3931,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z43 1),Z1358,Z2586,Z4129⟩,⟨(R u78 Z486 78),(R u79 Z1599 79),Z2910,(R u78 Z486 78)⟩,⟨(R u79 Z765 79),(R Z1983 u167 167),Z3328,(R u79 Z765 79)⟩,⟨(R u85 Z1069 85),(R (R Z2270 u100 100) u124 124),Z3998,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1425 96),Z2644,(R Z4158 u62 62)⟩,⟨Z512,Z1755,(R u121 Z3039 121),Z512⟩,⟨Z883,Z2031,Z3645,Z883⟩,⟨(R u21 Z1133 21),(R u78 Z2362 78),Z4025,(R u21 Z1133 21)⟩⟩,⟨⟨Z172,(R u96 (R u78 Z1529 78) 96),(R (R Z2778 u50 50) u62 62),Z172⟩,⟨(R u79 Z555 79),(R u36 Z1822 36),(R Z3207 u122 122),(R u79 Z555 79)⟩,⟨Z944,(R u121 Z2109 121),Z3902,Z944⟩,⟨(R Z1206 u32 32),Z2390,Z4052,(R Z1206 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1277 121),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4115 u42 42)⟩,⟨(R Z405 u80 80),(R u96 Z1584 96),Z2841,(R Z405 u80 80)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1932 101),(R u96 Z3300 96),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1022,Z2205,Z3936,Z1022⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2592 u122 122),Z4136⟩,⟨(R u78 Z492 78),(R u96 (R Z1653 u80 80) 96),(R u121 Z2937 121),(R u78 Z492 78)⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1988 101),Z3469,(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1103 85),(R u37 Z2278 37),Z4006,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1434,Z2677,(R Z4163 u62 62)⟩,⟨Z528,(R Z1761 u100 100),(R u121 Z3137 121),Z528⟩,⟨Z922,Z2051,Z3668,Z922⟩,⟨(R u85 Z1157 85),(R u78 Z2368 78),Z4033,(R u85 Z1157 85)⟩⟩,⟨⟨Z179,(R u96 Z1537 96),Z2793,Z179⟩,⟨Z565,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3231,Z565⟩,⟨Z968,Z2156,Z3911,Z968⟩,⟨(R u96 Z1217 96),(R u79 Z2412 79),(R Z4057 u50 50),(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1325,(R Z2483 u80 80),(R Z4119 u42 42)⟩,⟨(R u65 Z440 65),(R u96 Z1588 96),Z2852,(R u65 Z440 65)⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1937 101),(R u96 Z3310 96),(R (R u78 Z719 78) u80 80)⟩,⟨(R u21 Z1044 21),Z2219,Z3982,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1389,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R Z4143 u50 50)⟩,⟨(R u78 Z498 78),(R u96 (R Z1657 u80 80) 96),(R u121 Z2941 121),(R u78 Z498 78)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z2011,Z3517,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1109 85),(R u101 Z2320 101),(R Z4013 u62 62),(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1475 85),(R (R Z2698 u100 100) u124 124),(R u36 Z150 36)⟩,⟨(R u79 Z543 79),(R u36 Z1774 36),(R u121 Z3150 121),(R u79 Z543 79)⟩,⟨Z926,(R Z2060 u100 100),Z3816,Z926⟩,⟨(R u85 Z1169 85),(R u78 Z2373 78),(R Z4040 u26 26),(R u85 Z1169 85)⟩⟩,⟨⟨Z285,(R u96 Z1541 96),Z2797,Z285⟩,⟨Z576,(R u37 Z1876 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z576⟩,⟨Z972,(R Z2166 u122 122),Z3920,Z972⟩,⟨Z1221,(R u79 Z2418 79),Z4064,Z1221⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1338 u122 122),(R Z2487 u80 80),Z4124⟩,⟨(R u65 Z450 65),(R u79 Z1595 79),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u65 Z450 65)⟩,⟨(R u79 Z761 79),(R u101 Z1941 101),Z3319,(R u79 Z761 79)⟩,⟨(R u85 Z1064 85),Z2250,Z3986,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1393,Z2639,Z4150⟩,⟨(R u78 Z502 78),(R u101 (R u65 Z1703 65) 101),(R (R u121 Z2945 121) u122 122),(R u78 Z502 78)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2025,Z3545,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1128,Z2356,Z4018,Z1128⟩⟩,⟨⟨Z158,(R u85 Z1490 85),(R u101 (R u85 Z2736 85) 101),Z158⟩,⟨Z548,Z1810,Z3198,Z548⟩,⟨Z932,(R u121 Z2096 121),Z3868,Z932⟩,⟨Z1189,Z2383,(R Z4044 u26 26),Z1189⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1545 78),Z2811,(R u79 Z331 79)⟩,⟨Z607,(R u101 Z1891 101),Z3260,Z607⟩,⟨Z983,Z2170,Z3924,Z983⟩,⟨(R u96 Z1225 96),Z2425,(R Z4088 u50 50),(R u96 Z1225 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1268 121),Z2439,(R Z4100 u62 62)⟩,⟨(R Z401 u80 80),(R u96 Z1580 96),Z2838,(R Z401 u80 80)⟩,⟨(R Z617 u80 80),(R u37 Z1907 37),Z3293,(R Z617 u80 80)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3932 u50 50),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R Z2588 u122 122),(R Z4131 u62 62)⟩,⟨Z488,(R u96 Z1633 96),Z2911,Z488⟩,⟨(R u79 Z766 79),(R u101 Z1985 101),Z3412,(R u79 Z766 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2273 u100 100) u124 124),Z4000,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1426 96),Z2645,(R Z4159 u62 62)⟩,⟨Z515,Z1757,(R u121 Z3040 121),Z515⟩,⟨(R Z906 u50 50),Z2045,Z3661,(R Z906 u50 50)⟩,⟨(R u21 Z1142 21),(R u78 Z2365 78),Z4027,(R u21 Z1142 21)⟩⟩,⟨⟨Z173,(R u96 Z1530 96),Z2790,Z173⟩,⟨(R u79 Z556 79),(R u36 Z1825 36),(R Z3209 u122 122),(R u79 Z556 79)⟩,⟨Z945,Z2112,(R Z3907 u42 42),Z945⟩,⟨(R u96 Z1213 96),Z2394,(R Z4054 u42 42),(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1280 121),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4116 u42 42) u50 50)⟩,⟨Z406,(R u96 (R u79 Z1585 79) 96),Z2842,Z406⟩,⟨(R u78 Z651 78),(R u101 Z1933 101),Z3304,(R u78 Z651 78)⟩,⟨Z1024,Z2206,(R Z3938 u62 62),Z1024⟩⟩,⟨⟨(R u65 Z65 65),Z1372,(R Z2593 u122 122),Z4137⟩,⟨Z495,(R u96 Z1654 96),(R u121 Z2938 121),Z495⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1995 101),Z3470,(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z4007,(R u85 Z1106 85)⟩⟩,⟨⟨Z139,(R u96 Z1437 96),Z2680,Z4164⟩,⟨(R Z533 u15 15),Z1765,(R u121 Z3138 121),(R Z533 u15 15)⟩,⟨Z923,Z2052,Z3670,Z923⟩,⟨(R u85 Z1159 85),Z2369,(R Z4034 u26 26),(R u85 Z1159 85)⟩⟩,⟨⟨Z181,(R u96 (R u78 Z1538 78) 96),Z2794,Z181⟩,⟨Z566,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z566⟩,⟨Z969,Z2158,Z3914,Z969⟩,⟨Z1218,Z2413,Z4058,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1328,(R Z2484 u80 80),(R Z4120 u42 42)⟩,⟨(R u65 Z441 65),(R u96 (R u79 Z1589 79) 96),Z2856,(R u65 Z441 65)⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 Z1938 101),(R Z3311 u124 124),(R (R u78 Z720 78) u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2220,(R Z3983 u26 26),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1390,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),(R Z4144 u50 50)⟩,⟨Z499,(R u96 (R Z1658 u80 80) 96),(R u121 Z2942 121),Z499⟩,⟨Z830,(R u36 Z2016 36),Z3519,Z830⟩,⟨(R u85 Z1110 85),Z2325,(R Z4014 u62 62),(R u85 Z1110 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1482 85),(R (R Z2699 u100 100) u124 124),(R u36 Z151 36)⟩,⟨(R u79 Z544 79),(R Z1791 u33 33),Z3187,(R u79 Z544 79)⟩,⟨Z927,(R Z2062 u100 100),Z3820,Z927⟩,⟨(R u85 Z1170 85),(R u78 Z2374 78),(R Z4041 u26 26),(R u85 Z1170 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u96 (R u78 Z1542 78) 96),Z2802,(R u78 Z287 78)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3252,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z980,(R Z2167 u122 122),Z3921,Z980⟩,⟨(R u96 Z1222 96),Z2420,(R Z4082 u42 42),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨Z35,(R Z1339 u122 122),(R u121 Z2516 121),(R Z4125 u50 50)⟩,⟨Z455,(R u79 Z1596 79),(R (R (R Z2884 u52 52) u64 64) u184 184),Z455⟩,⟨(R u79 Z762 79),(R u37 Z1959 37),Z3321,(R u79 Z762 79)⟩,⟨(R u85 Z1065 85),Z2253,Z3992,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1421 96),Z2641,(R Z4152 u62 62)⟩,⟨(R u78 Z503 78),(R u101 (R u65 Z1704 65) 101),(R u121 Z3036 121),(R u78 Z503 78)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2028 36),Z3546,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1129,Z2358,Z4021,Z1129⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1493 85),(R u101 (R u85 Z2742 85) 101),(R u36 Z159 36)⟩,⟨(R u79 Z550 79),Z1811,Z3200,(R u79 Z550 79)⟩,⟨Z936,(R u121 Z2100 121),Z3895,Z936⟩,⟨Z1195,Z2385,(R Z4046 u26 26),Z1195⟩⟩,⟨⟨(R u79 Z334 79),(R u78 Z1546 78),Z2814,(R u79 Z334 79)⟩,⟨(R Z612 u80 80),(R u101 Z1894 101),Z3261,(R Z612 u80 80)⟩,⟨Z985,Z2188,Z3927,Z985⟩,⟨(R u96 Z1226 96),(R u79 Z2426 79),Z4090,(R u96 Z1226 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u121 Z1271 121),Z2444,Z4102⟩,⟨(R Z403 u80 80),(R u96 (R u79 Z1582 79) 96),Z2839,(R Z403 u80 80)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1910 37),(R u96 Z3294 96),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2201,Z3933,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R Z2589 u122 122),(R Z4133 u50 50)⟩,⟨Z489,(R u96 Z1636 96),(R u121 Z2935 121),Z489⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1986 101),Z3415,(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1077 21),(R (R Z2274 u100 100) u124 124),(R Z4002 u50 50),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1431 96),Z2646,Z4160⟩,⟨Z520,Z1758,(R u121 Z3041 121),Z520⟩,⟨(R (R Z908 u26 26) u50 50),Z2046,Z3663,(R (R Z908 u26 26) u50 50)⟩,⟨(R u21 Z1144 21),Z2366,Z4030,(R u21 Z1144 21)⟩⟩,⟨⟨Z175,Z1533,Z2791,Z175⟩,⟨(R u79 Z557 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z3210 u122 122),(R u79 Z557 79)⟩,⟨Z959,Z2152,Z3908,Z959⟩,⟨Z1215,Z2399,Z4055,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1282,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4117 u42 42)⟩,⟨(R u1 Z408 1),(R u96 Z1586 96),Z2850,(R u1 Z408 1)⟩,⟨(R u78 Z706 78),(R u101 Z1934 101),(R u96 Z3305 96),(R u78 Z706 78)⟩,⟨Z1036,Z2217,Z3939,Z1036⟩⟩,⟨⟨(R u65 Z67 65),Z1375,Z2594,(R Z4139 u62 62)⟩,⟨(R u78 Z496 78),(R u96 (R Z1655 u80 80) 96),(R u121 Z2939 121),(R u78 Z496 78)⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1996 101),Z3488,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1107 85),(R u101 Z2310 101),Z4008,(R u85 Z1107 85)⟩⟩,⟨⟨Z141,(R Z1444 u124 124),Z2686,(R Z4167 u62 62)⟩,⟨(R u79 Z539 79),(R u36 Z1770 36),(R u121 Z3143 121),(R u79 Z539 79)⟩,⟨Z924,Z2053,Z3742,Z924⟩,⟨(R u85 Z1166 85),(R u78 Z2371 78),(R Z4037 u26 26),(R u85 Z1166 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u96 Z1539 96),Z2795,(R Z190 u100 100)⟩,⟨Z567,(R u37 Z1873 37),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z567⟩,⟨Z970,Z2161,(R Z3916 u62 62),Z970⟩,⟨(R u96 Z1219 96),(R u79 Z2415 79),Z4061,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1336 u122 122),(R Z2485 u80 80),(R (R Z4122 u42 42) u62 62)⟩,⟨(R u65 Z446 65),(R u79 Z1591 79),Z2859,(R u65 Z446 65)⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 Z1939 101),Z3317,(R (R u78 Z721 78) u80 80)⟩,⟨(R u85 Z1060 85),Z2221,(R Z3984 u26 26),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1391,(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z4146 u50 50) u62 62)⟩,⟨Z500,(R u101 (R u65 Z1692 65) 101),(R u121 Z2943 121),Z500⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2017 36),Z3521,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1111 85),Z2329,Z4016,(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1487 85),(R u37 (R u21 Z2710 21) 37),(R u36 Z156 36)⟩,⟨(R u79 Z545 79),Z1808,Z3188,(R u79 Z545 79)⟩,⟨Z929,(R Z2063 u100 100),Z3854,Z929⟩,⟨(R u85 Z1171 85),(R u78 Z2375 78),(R (R Z4042 u26 26) u50 50),(R u85 Z1171 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1543 78),Z2803,(R u78 Z288 78)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1889 101),Z3258,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z981,(R Z2168 u122 122),Z3922,Z981⟩,⟨(R u96 Z1223 96),(R u79 Z2421 79),Z4084,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1340 u122 122),Z2579,Z4126⟩,⟨Z459,Z1597,(R (R (R Z2885 u52 52) u64 64) u184 184),Z459⟩,⟨(R u79 Z763 79),(R u37 Z1961 37),Z3322,(R u79 Z763 79)⟩,⟨(R u85 Z1066 85),Z2256,(R Z3995 u42 42),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1422,Z2642,Z4153⟩,⟨(R u78 Z504 78),Z1712,(R u121 Z3037 121),(R u78 Z504 78)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z2029 36),Z3632,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1130 21),(R u78 Z2359 78),(R Z4023 u42 42),(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1496,(R u101 (R u85 Z2746 85) 101),(R u36 Z160 36)⟩,⟨(R u79 Z551 79),(R Z1813 u100 100),(R Z3205 u122 122),(R u79 Z551 79)⟩,⟨Z941,(R u121 Z2102 121),Z3900,Z941⟩,⟨Z1201,Z2387,(R (R Z4048 u26 26) u62 62),Z1201⟩⟩,⟨⟨(R u79 Z335 79),Z1553,Z2815,(R u79 Z335 79)⟩,⟨(R Z613 u80 80),(R u101 Z1898 101),Z3262,(R Z613 u80 80)⟩,⟨Z989,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R Z3929 u42 42),Z989⟩,⟨(R u96 Z1228 96),(R u79 Z2427 79),Z4093,(R u96 Z1228 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1274 121),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4114 u42 42)⟩,⟨(R Z404 u80 80),(R u96 Z1583 96),Z2840,(R Z404 u80 80)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1913 37),(R u96 Z3299 96),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2203,Z3935,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R Z2591 u122 122),Z4134⟩,⟨(R u78 Z491 78),(R u96 Z1639 96),(R u121 Z2936 121),(R u78 Z491 78)⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1987 101),Z3422,(R (R u79 Z772 79) u80 80)⟩,⟨(R u21 Z1080 21),(R (R Z2275 u100 100) u124 124),Z4004,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1432 96),Z2674,Z4161⟩,⟨Z522,(R Z1760 u100 100),(R u121 Z3132 121),Z522⟩,⟨Z920,Z2047,Z3665,Z920⟩,⟨(R u85 Z1156 85),Z2367,(R Z4032 u62 62),(R u85 Z1156 85)⟩⟩,⟨⟨Z178,(R u78 Z1536 78),Z2792,Z178⟩,⟨Z558,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3211,Z558⟩,⟨Z967,Z2154,Z3909,Z967⟩,⟨(R u96 Z1216 96),Z2409,Z4056,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1319,Z2482,(R Z4118 u42 42)⟩,⟨(R u65 Z434 65),(R u96 (R u79 Z1587 79) 96),Z2851,(R u65 Z434 65)⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z1936 101),(R u96 Z3306 96),(R (R u78 Z718 78) u80 80)⟩,⟨Z1037,Z2218,Z3981,Z1037⟩⟩,⟨⟨(R u65 Z68 65),Z1388,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4140⟩,⟨(R u78 Z497 78),(R u96 (R Z1656 u80 80) 96),(R u121 Z2940 121),(R u78 Z497 78)⟩,⟨Z795,(R u101 Z1998 101),Z3505,Z795⟩,⟨(R u85 Z1108 85),(R u101 Z2316 101),Z4010,(R u85 Z1108 85)⟩⟩,⟨⟨Z149,Z1447,(R (R Z2697 u100 100) u124 124),Z149⟩,⟨Z542,(R u36 Z1773 36),(R u121 Z3144 121),Z542⟩,⟨Z925,Z2057,Z3756,Z925⟩,⟨(R u85 Z1168 85),Z2372,(R (R Z4039 u26 26) u42 42),(R u85 Z1168 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R u78 Z1540 78) 96),Z2796,(R u78 Z284 78)⟩,⟨Z570,(R u37 Z1875 37),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z570⟩,⟨Z971,(R Z2164 u122 122),Z3917,Z971⟩,⟨Z1220,(R u79 Z2417 79),(R Z4063 u62 62),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1337 u122 122),(R Z2486 u80 80),(R Z4123 u42 42)⟩,⟨(R u65 Z447 65),Z1592,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u65 Z447 65)⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z1940 101),Z3318,(R (R u78 Z723 78) u80 80)⟩,⟨(R u85 Z1062 85),Z2222,Z3985,(R u85 Z1062 85)⟩⟩,⟨⟨Z88,Z1392,Z2630,(R Z4147 u50 50)⟩,⟨Z501,(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121),Z501⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2022 36),Z3525,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1112 85),(R (R (R Z2354 u14 14) u42 42) u62 62),(R Z4017 u26 26),(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1488 85),(R u37 (R u21 Z2716 21) 37),(R u36 Z157 36)⟩,⟨Z547,Z1809,Z3193,Z547⟩,⟨Z930,(R u121 Z2093 121),Z3866,Z930⟩,⟨Z1182,Z2382,(R Z4043 u26 26),Z1182⟩⟩,⟨⟨(R Z296 u69 69),Z1544,Z2806,(R Z296 u69 69)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1890 101),Z3259,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z982,(R Z2169 u122 122),(R Z3923 u26 26),Z982⟩,⟨Z1224,(R u79 Z2424 79),Z4086,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1341,Z2583,Z4128⟩,⟨(R (R (R Z484 u14 14) u26 26) u42 42),(R u79 Z1598 79),Z2907,(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨(R u79 Z764 79),(R u37 Z1971 37),Z3325,(R u79 Z764 79)⟩,⟨(R u85 Z1068 85),Z2262,(R Z3996 u42 42),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1423,Z2643,Z4155⟩,⟨Z505,(R (R (R Z1737 u33 33) u42 42) u50 50),(R u121 Z3038 121),Z505⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z2030 36),Z3633,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1131 21),Z2361,Z4024,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z161 36),(R u96 Z1527 96),Z2753,(R u36 Z161 36)⟩,⟨Z554,(R u36 Z1819 36),(R Z3206 u122 122),Z554⟩,⟨Z943,(R u121 Z2106 121),(R Z3901 u26 26),Z943⟩,⟨(R Z1203 u32 32),Z2388,(R Z4049 u26 26),(R Z1203 u32 32)⟩⟩,⟨⟨(R u79 Z343 79),Z1566,Z2832,(R u79 Z343 79)⟩,⟨(R Z614 u80 80),(R u101 (R Z1904 u69 69) 101),Z3263,(R Z614 u80 80)⟩,⟨Z995,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3930,Z995⟩,⟨Z1231,(R u79 Z2428 79),Z4094,Z1231⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
