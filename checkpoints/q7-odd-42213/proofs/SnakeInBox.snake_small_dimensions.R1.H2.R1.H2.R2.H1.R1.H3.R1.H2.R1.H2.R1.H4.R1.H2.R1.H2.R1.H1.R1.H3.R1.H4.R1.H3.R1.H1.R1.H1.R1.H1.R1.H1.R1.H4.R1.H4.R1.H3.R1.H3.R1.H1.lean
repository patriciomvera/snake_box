import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s2749552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227955796) (lf 57349) (lf 57349)) (lf 828759099802173576) (lf 14832738445) (lf 1126034062429536434)) (node (lf 11342585993) (lf 11879653521) (lf 1098995421161226388) (lf 3195139)) (node (lf 118209782145171) (lf 4501284810151336230938) (lf 15101321431) (lf 3318163)) (node (lf 55528088969221) (lf 15369674949) (lf 66527500738601) (lf 17046986878))) (node (node (node (lf 1597587) (lf 15772418144) (lf 1597587) (lf 1597587)) (lf 1925307) (lf 16040845519) (lf 16712106168)) (node (lf 7674638256168252850312) (lf 33538661720085) (lf 6376104027) (lf 3277079)) (node (lf 101165808402568) (lf 4094074925) (lf 53332622835744) (lf 3219847)) (node (lf 6641602578041397330052) (lf 14430036103) (lf 16980484269) (lf 12080144436))) (node (node (node (lf 13221666949) (lf 16644923512) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 14027432081) (lf 9445872513900345131228)) (node (lf 3556941843) (lf 1499191) (lf 6241869909) (lf 3195179)) (node (lf 414364153214615564) (lf 12819292335) (lf 486445941139456068) (lf 136349106503696)) (node (lf 96218610196615) (lf 745549) (lf 140203773452495) (lf 123157516910646))) (node (node (lf 13355901063) (lf 11745419407) (lf 14698602707) (lf 1153061709118554302)) (node (lf 1237015) (lf 101717107974313) (lf 1135030266232471756) (lf 3211591)) (node (lf 1843361) (lf 565315) (lf 61029808136231) (lf 14362632278)) (node (lf 468396903785332744) (lf 1053962173398220994) (lf 1007699) (lf 15435874371)))) (node (node (node (node (lf 155655) (lf 139652204838996) (lf 155655) (lf 155655)) (lf 385059) (lf 6376005711) (lf 16712114357)) (node (lf 112161729937549) (lf 3959857203) (lf 52232641372183) (lf 3260675)) (node (lf 118209782145159) (lf 12819325083) (lf 140202699612375) (lf 3178861)) (node (lf 88253503491431971867082756) (lf 125907840311429) (lf 876643) (lf 13087604776))) (node (node (node (lf 4630585349) (lf 126459138850916) (lf 4630585349) (lf 4630585349)) (lf 4094042157) (lf 1712209) (lf 8523833403)) (node (lf 3422724115) (lf 32988905898004) (lf 8255168603) (lf 3178789)) (node (lf 14698111123) (lf 138551150198956) (lf 1153045214564941984) (lf 9663963152)) (node (lf 1368103) (lf 8486466157489704943750) (lf 9298226494919463764140) (lf 123157382692916))) (node (node (node (lf 1543577607) (lf 17047576702) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 15101206673) (lf 9335178535360133824700)) (node (lf 5704425477) (lf 34638307581975) (lf 6241820749) (lf 3326251)) (node (lf 855771900466610318) (lf 1144019321196298414) (lf 486445941139210276) (lf 11275624488)) (node (lf 127004935774343) (lf 876623) (lf 16040960209) (lf 15772074038))) (node (node (lf 22541129293829) (lf 16040452239) (lf 1744981) (lf 141304359002361)) (node (lf 1252047976952643590) (lf 136901614297257) (lf 53332690001999) (lf 3342663)) (node (lf 319523) (lf 1614019) (lf 495453140528185382) (lf 15302156388)) (node (lf 101716168335525) (lf 7315529805) (lf 679987) (lf 1597547)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362173526) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609442) (lf 7449862223) (lf 16443547861)) (node (lf 13892722831) (lf 92484965266054652776169490) (lf 51682885550102) (lf 3350935)) (node (lf 12416458903) (lf 9224227824150620029082) (lf 14967038159) (lf 3260783)) (node (lf 95119098552453) (lf 56630687948871) (lf 1925347) (lf 125355600674856))) (node (node (node (lf 9463472261) (lf 16913301604) (lf 9463472261) (lf 9463472261)) (lf 7315365933) (lf 15101206735) (lf 16980598971)) (node (lf 10403094675) (lf 101716973625493) (lf 14832853147) (lf 3326245)) (node (lf 4093861909) (lf 4228309039) (lf 1859683) (lf 9664225296)) (node (lf 56628540153895) (lf 13960265924) (lf 13503516619794991923246) (lf 15772057652))) (node (node (lf 4764917767) (lf 7449468967) (lf 5839167571) (lf 69827243532351)) (node (lf 12147925139) (lf 34088551759894) (lf 123709890928845) (lf 3309875)) (node (lf 999903581619536014) (lf 4094042145) (lf 1062975421309026468) (lf 12215148598)) (node (lf 6715398561535624495238) (lf 1695949) (lf 17248690353) (lf 14227767363))) (node (node (lf 11342520455) (lf 3288703017) (lf 46734747664404) (lf 17249067233)) (node (lf 1237127) (lf 16711622837) (lf 69825364418639) (lf 3293515)) (node (lf 1368227) (lf 1613893) (lf 130857387704518) (lf 1925155)) (node (lf 101716705222821) (lf 7315628109) (lf 2007251) (lf 2064451)))) (node (node (node (node (lf 1204359) (lf 139652339056726) (lf 1204359) (lf 1204359)) (lf 1925293) (lf 14027448463) (lf 141303956283577)) (node (lf 927837190414786694) (lf 12550856883) (lf 118211594469526) (lf 3178773)) (node (lf 828750302433935496) (lf 4094124085) (lf 1843297) (lf 3252619)) (node (lf 125905424130181) (lf 14430101703) (lf 16980484325) (lf 136350717116456))) (node (node (node (lf 10000375941) (lf 136354877866086) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 123709085573265) (lf 139105067180221)) (node (lf 12013756563) (lf 9002857885867424759956) (lf 9224371956933029675162) (lf 3260711)) (node (lf 6241624097) (lf 11732696719070832541742) (lf 8634112179769926238370) (lf 123154966773776)) (node (lf 88858040197222780681601030) (lf 13960265864) (lf 16040911023) (lf 12214362166))) (node (node (lf 13355786375) (lf 11879702695) (lf 5839151123) (lf 69827176415294)) (node (lf 14295408773) (lf 855785096552530070) (lf 1008927827197329612) (lf 3227973)) (node (lf 6509830161) (lf 34088887386144) (lf 1892455) (lf 1597603)) (node (lf 1384489) (lf 1794255) (lf 1153052362329948336) (lf 15033172035))) (node (node (lf 11342520453) (lf 11879702697) (lf 121510330671253) (lf 17249018081)) (node (lf 14429642887) (lf 4094124083) (lf 140202833862875) (lf 3342673)) (node (lf 29140078370853) (lf 11953940561512599404548) (lf 1071983720075411622) (lf 16644333688)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 2056371) (lf 117661971955796))))) (node (node (node (node (node (lf 155653) (lf 15772319828) (lf 155653) (lf 155653)) (lf 828759099802157192) (lf 8707854109071898083468) (lf 16980582645)) (node (lf 1384585) (lf 797232803100295312) (lf 9003002017000365523092) (lf 3219847)) (node (lf 12282159239) (lf 12819341499) (lf 140202833862863) (lf 3195235)) (node (lf 55528894341157) (lf 14295801989) (lf 1925227) (lf 98967321215016))) (node (node (node (lf 873787397950718084) (lf 136354475212896) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430754) (lf 14966972559) (lf 17181909176)) (node (lf 7674638256168252833928) (lf 32988906012708) (lf 6241869907) (lf 3293463)) (node (lf 101165808386184) (lf 139100906021045) (lf 53332488618016) (lf 3277179)) (node (lf 8412490009117514285188) (lf 15503777927) (lf 15906480301) (lf 13087703092))) (node (node (node (lf 13221798021) (lf 2064491) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 15101206733) (lf 9445872513900345131196)) (node (lf 5704425491) (lf 34638307680295) (lf 53332555767885) (lf 3244331)) (node (lf 12819112091) (lf 140200551833775) (lf 486445941139456036) (lf 16912613392)) (node (lf 127005338443943) (lf 876621) (lf 140203773452463) (lf 125356540198966))) (node (node (lf 13356032135) (lf 16040452263) (lf 14430134419) (lf 1153061709118423230)) (node (lf 47832446984211) (lf 12416639157) (lf 1826911) (lf 3227975)) (node (lf 15100813457) (lf 581699) (lf 495453140528414790) (lf 15033172003)) (node (lf 468400752277372936) (lf 1679437) (lf 1007667) (lf 15436636262)))) (node (node (node (node (lf 286727) (lf 123159664394326) (lf 286727) (lf 286727)) (lf 483375) (lf 7449747535) (lf 16980549861)) (node (lf 112161729912964) (lf 3557187603) (lf 51682885648454) (lf 3293443)) (node (lf 10805764245) (lf 16845889723) (lf 14967070935) (lf 3309933)) (node (lf 88255274378863047984037892) (lf 125908377182341) (lf 1007723) (lf 116559507521576))) (node (node (node (lf 2483200005) (lf 15301697636) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 53331750412305) (lf 13946306040904549089338)) (node (lf 3422740499) (lf 99517816152213) (lf 4501428942933745877018) (lf 3195173)) (node (lf 14698373275) (lf 1564735) (lf 9445746397716005126304) (lf 10939924496)) (node (lf 30239724216359) (lf 14027382981) (lf 1957999) (lf 125356405981236))) (node (node (node (lf 2617319431) (lf 16913465464) (lf 2617319431) (lf 2617319431)) (lf 7449485359) (lf 1712273) (lf 9445872510601273245884)) (node (lf 5704687637) (lf 34088551858214) (lf 123709890978005) (lf 3211569)) (node (lf 999887088542466190) (lf 4228358193) (lf 125909316706469) (lf 12080021539)) (node (lf 127005875364007) (lf 745539) (lf 17248936145) (lf 136351656640566))) (node (node (lf 1188959098322862084) (lf 1450033) (lf 51132995510293) (lf 17249067261)) (node (lf 1237139) (lf 16711622839) (lf 69825498701911) (lf 3162443)) (node (lf 417827) (lf 1630403) (lf 495452590436827174) (lf 15435874339)) (node (lf 101716705222823) (lf 6241755205) (lf 67076786634802) (lf 1925315)))) (node (node (node (node (lf 1106053) (lf 15772336214) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 14027448519) (lf 16443547829)) (node (lf 11745222791) (lf 12282405043) (lf 118211661586583) (lf 3178761)) (node (lf 12416376969) (lf 1548349) (lf 17114587351) (lf 3285391)) (node (lf 125905692598437) (lf 56630687883271) (lf 2056427) (lf 126455112319016))) (node (node (node (lf 10000343173) (lf 139653278580836) (lf 10000343173) (lf 10000343173)) (lf 11879686309) (lf 1712335) (lf 17114816731)) (node (lf 14161191059) (lf 103915996881045) (lf 14967070875) (lf 3162407)) (node (lf 6241624091) (lf 8523341879) (lf 6913040483) (lf 13087408144)) (node (lf 56627600613383) (lf 114362498449544) (lf 13503584176538449985582) (lf 136351522422836))) (node (node (lf 4765048839) (lf 4228243471) (lf 6107603027) (lf 69826438225983)) (node (lf 14295408787) (lf 105015777091751) (lf 139103322218709) (lf 3162431)) (node (lf 999903581216882830) (lf 34088887386144) (lf 1099004218327990436) (lf 548899)) (node (lf 8486322024707362447522) (lf 1679555) (lf 140753462198480) (lf 14228676692))) (node (node (lf 1122439) (lf 3288702993) (lf 414377900465750036) (lf 17249050873)) (node (lf 1499287) (lf 16711622825) (lf 12913288357932669026382) (lf 3342667)) (node (lf 1466531) (lf 55531042086981) (lf 130857387704486) (lf 1335403)) (node (lf 97318121808009) (lf 14027432133) (lf 2007219) (lf 2064579)))) (node (node (node (node (lf 1335431) (lf 125359358771296) (lf 1335431) (lf 1335431)) (lf 1532079) (lf 14966972615) (lf 17181909236)) (node (lf 7674566190327676371080) (lf 12282388627) (lf 122060220711062) (lf 3293461)) (node (lf 87970997764232) (lf 4094074925) (lf 53332690051105) (lf 3162491)) (node (lf 125906229502117) (lf 15503843527) (lf 15906676941) (lf 16912810024))) (node (node (node (lf 11074117765) (lf 16913317990) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 14027448465) (lf 141304224653533)) (node (lf 14161240211) (lf 9002839869819446395028) (lf 1810525) (lf 3309863)) (node (lf 6241624085) (lf 12819325111) (lf 1876069) (lf 125353990062096)) (node (lf 88859811084653856798556166) (lf 13960249480) (lf 17114718415) (lf 13087719478))) (node (node (lf 11208351879) (lf 12819243183) (lf 14430150867) (lf 69826371108926)) (node (lf 14295670933) (lf 828762948696850582) (lf 1135030266232520916) (lf 3293509)) (node (lf 794657) (lf 4161142816) (lf 61029942616135) (lf 14227767331)) (node (lf 26940786663461) (lf 1925327) (lf 140753461969072) (lf 15033983072))) (node (node (lf 1122437) (lf 11879702673) (lf 1098999269653364932) (lf 1157564759124410592)) (node (lf 14429905047) (lf 8254890043) (lf 15101321435) (lf 3211615)) (node (lf 55528357437477) (lf 14295867589) (lf 66527500755045) (lf 2064419)) (node (lf 828759099802173604) (lf 15906480325) (lf 1859795) (lf 123159530176596))))) (node (node (node (node (node (lf 286725) (lf 136353669906516) (lf 286725) (lf 286725)) (lf 385069) (lf 1695823) (lf 16712114405)) (node (lf 3020038157) (lf 1466419) (lf 1098999269653250196) (lf 3227907)) (node (lf 14429642887) (lf 12685107355) (lf 15101321423) (lf 3309923)) (node (lf 55528357404677) (lf 15369543813) (lf 893035) (lf 100066832859176))) (node (node (node (lf 1409359877) (lf 16913268832) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 16040714383) (lf 2056315)) (node (lf 1204243) (lf 32988906012692) (lf 8255152219) (lf 3326231)) (node (lf 1269787) (lf 139100905971885) (lf 1153045214564942032) (lf 3309947)) (node (lf 8412526037914533249156) (lf 127008023109831) (lf 139104127590605) (lf 116560312827956))) (node (node (node (lf 7231862348606289805445) (lf 2064619) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 123709085556881) (lf 9445872513900345000124)) (node (lf 46732801122323) (lf 34638307680279) (lf 6510321749) (lf 3260715)) (node (lf 14966595739) (lf 17114325175) (lf 468429893160960036) (lf 139647641436176)) (node (lf 100616656707719) (lf 647235) (lf 9372022478413690945710) (lf 126456051843126))) (node (node (lf 7305658333200028598407) (lf 12819226767) (lf 14698569875) (lf 1153061708313116862)) (node (lf 47832446984199) (lf 136901614297269) (lf 53332690034775) (lf 3260743)) (node (lf 1335331) (lf 680003) (lf 495453140528414758) (lf 15033720928)) (node (lf 468400752277356552) (lf 5436448837) (lf 811091) (lf 876611)))) (node (node (node (node (lf 548871) (lf 125358687682646) (lf 548871) (lf 548871)) (lf 876591) (lf 6375989319) (lf 16980549845)) (node (lf 9731956871) (lf 3959873587) (lf 51682885648406) (lf 3318163)) (node (lf 10134659209) (lf 12550824091) (lf 17114587355) (lf 3342701)) (node (lf 88255274414894044026257412) (lf 8412670172895966150788) (lf 1941739) (lf 117659019165736))) (node (node (node (lf 4630683653) (lf 15772450916) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 53331750395921) (lf 17114833147)) (node (lf 3025491222364862709779) (lf 103916265447589) (lf 14967087323) (lf 3227941)) (node (lf 119859250946194) (lf 4228341815) (lf 1153045214564843680) (lf 98965710602256)) (node (lf 56628003282983) (lf 13356277897) (lf 69826438291535) (lf 126455917625396))) (node (node (node (lf 4764803079) (lf 139654620758136) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 15101206673) (lf 2089087)) (node (lf 46732801122309) (lf 34088551858198) (lf 139103322218715) (lf 3227955)) (node (lf 999903581619568790) (lf 4228358177) (lf 1099008066820260036) (lf 12080930868)) (node (lf 127005338427527) (lf 876635) (lf 17248936113) (lf 16912924726))) (node (node (lf 9731907719) (lf 3288719401) (lf 50583239802948) (lf 141304359002337)) (node (lf 12282159251) (lf 12416622761) (lf 69825498701903) (lf 3195211)) (node (lf 811043) (lf 1728707) (lf 131407143526567) (lf 15436374118)) (node (lf 97318121824393) (lf 7315497029) (lf 2056437) (lf 16643981379)))) (node (node (node (node (lf 1335429) (lf 136353804124246) (lf 1335429) (lf 1335429)) (lf 1417379) (lf 14966989007) (lf 16443416757)) (node (lf 13892706439) (lf 12550840499) (lf 122060220809414) (lf 3326217)) (node (lf 10805747849) (lf 4094124085) (lf 17114587343) (lf 3309935)) (node (lf 99517145063557) (lf 12027664488512300269574) (lf 1941613) (lf 11275165736))) (node (node (node (lf 11074084997) (lf 15435915366) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 14027448465) (lf 17114816699)) (node (lf 10403111059) (lf 6936804533563976614036) (lf 14698569883) (lf 3211559)) (node (lf 4093911061) (lf 8523341871) (lf 106993846205060452603936802) (lf 116557896908816)) (node (lf 56628540203047) (lf 114362498449544) (lf 17114718439) (lf 16912908340))) (node (node (lf 10134560903) (lf 7449600047) (lf 5704933395) (lf 69827176546398)) (node (lf 117110136283283) (lf 101717107859607) (lf 139103322218701) (lf 3350935)) (node (lf 1318945) (lf 4161241136) (lf 9003074083391570215076) (lf 1597475)) (node (lf 8486285992611741450374) (lf 1794253) (lf 140753462198448) (lf 14362001475))) (node (node (lf 11342520455) (lf 3288670225) (lf 50583239688212) (lf 141304224751841)) (node (lf 1761431) (lf 1116994424628740264) (lf 12913288357382577635406) (lf 3178833)) (node (lf 1859747) (lf 55531042021381) (lf 127008761233574) (lf 1925283)) (node (lf 101716168319113) (lf 14832771277) (lf 2056419) (lf 17046683715)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 1925295) (lf 16040714439) (lf 140754200461496)) (node (lf 7674638247921714299016) (lf 1482805) (lf 999917328870719638) (lf 3211543)) (node (lf 101165808402580) (lf 499765) (lf 53332622934096) (lf 3187075)) (node (lf 125905692565637) (lf 13893165191) (lf 15906676909) (lf 139649252048936))) (node (node (node (lf 13221601413) (lf 139653412798566) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 15101206733) (lf 141304224522429)) (node (lf 7748434236364146507923) (lf 9002857884217955877012) (lf 53332555817045) (lf 3326247)) (node (lf 270233571573268492) (lf 140200551866551) (lf 55531981545509) (lf 126453501706256)) (node (lf 88859811120685952352403462) (lf 647245) (lf 17114718383) (lf 116560447045686))) (node (node (lf 13355835527) (lf 16040468655) (lf 14698586323) (lf 572024230268092478)) (node (lf 117110136283269) (lf 855785096552431766) (lf 1135030266232520908) (lf 3342661)) (node (lf 6509830161) (lf 4026925088) (lf 57731273252903) (lf 14228414548)) (node (lf 57727649128485) (lf 1794243) (lf 140753327751344) (lf 15301640259))) (node (node (lf 11342585993) (lf 11879686313) (lf 990909030104334484) (lf 3162371)) (node (lf 12282159251) (lf 4228341811) (lf 123710025162959) (lf 3277151)) (node (lf 29139809902597) (lf 15369609413) (lf 57731273498665) (lf 2064547)) (node (lf 792726454291169416) (lf 13758931085) (lf 1859763) (lf 125358553464916))))) (node (node (node (node (node (lf 548869) (lf 16913170516) (lf 548869) (lf 548869)) (lf 483373) (lf 5436465223) (lf 16712114389)) (node (lf 9887797121270329483268) (lf 3691421747) (lf 1761367) (lf 3252619)) (node (lf 14429905047) (lf 16845873339) (lf 17114603743) (lf 3342691)) (node (lf 55528894275589) (lf 125908377247941) (lf 909419) (lf 11274838056))) (node (node (node (lf 2483101701) (lf 139653010145376) (lf 2483101701) (lf 2483101701)) (lf 3288703013) (lf 8781650092566125265038) (lf 8523833435)) (node (lf 1543675923) (lf 29140413874196) (lf 6376087635) (lf 3244315)) (node (lf 1270064576834265106) (lf 103916332548268) (lf 1013431976714698912) (lf 3342715)) (node (lf 8412526040113556504708) (lf 127008023044231) (lf 139104127590573) (lf 117659824472116))) (node (node (node (lf 1105927) (lf 17046683755) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 1843409) (lf 9445872513899808129212)) (node (lf 3556941829) (lf 30239992635415) (lf 6510321741) (lf 3309867)) (node (lf 14966841505) (lf 17114325167) (lf 486444291670442020) (lf 11274616867)) (node (lf 127005875314855) (lf 745551) (lf 17248936173) (lf 12214689846))) (node (node (lf 1122313) (lf 16040583343) (lf 8043744303020015894674) (lf 1148555359906676926)) (node (lf 1252030384766599174) (lf 12416639145) (lf 69825498701915) (lf 3293511)) (node (lf 303139) (lf 811075) (lf 468430992672604198) (lf 15301640227)) (node (lf 97318121824421) (lf 6241787981) (lf 811059) (lf 1925187)))) (node (node (node (node (lf 548883) (lf 126458199326806) (lf 548883) (lf 548883)) (lf 876603) (lf 7449731143) (lf 16980549813)) (node (lf 11745239183) (lf 3691405331) (lf 47834259308566) (lf 3326211)) (node (lf 12416376981) (lf 16845856923) (lf 140202699579599) (lf 3211631)) (node (lf 99517413531813) (lf 1630279) (lf 1958123) (lf 123156577386536))) (node (node (node (lf 4630814725) (lf 136354743648356) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 1513254010252525584) (lf 16980599003)) (node (lf 10134659219) (lf 103916265447573) (lf 16846135515) (lf 3309861)) (node (lf 2214813717) (lf 8523341883) (lf 1153045214430625952) (lf 100065222246416)) (node (lf 30239321546759) (lf 14027366537) (lf 69826438291503) (lf 12080472116))) (node (node (node (lf 2617434119) (lf 17047715966) (lf 2617434119) (lf 2617434119)) (lf 3154436111) (lf 1728595) (lf 69827243663423)) (node (lf 10182981059645083369476) (lf 30239925518358) (lf 139103053766869) (lf 3277107)) (node (lf 999903581619568782) (lf 4228259873) (lf 1099008066820260004) (lf 12214255651)) (node (lf 127005875298439) (lf 12175328519692063703106) (lf 16040730801) (lf 139650191573046))) (node (node (lf 9731907719) (lf 3288719377) (lf 50583239802900) (lf 17249067257)) (node (lf 14429642899) (lf 136901614280873) (lf 69825364451415) (lf 3244363)) (node (lf 1351843) (lf 1859779) (lf 131407143297191) (lf 876579)) (node (lf 101716168335497) (lf 5167947789) (lf 2007267) (lf 16644595832)))) (node (node (node (node (lf 1597573) (lf 16913186902) (lf 1597573) (lf 1597573)) (lf 1532077) (lf 16040730831) (lf 2039929)) (node (lf 13892968591) (lf 12148170899) (lf 122060220809366) (lf 3293453)) (node (lf 12416458901) (lf 499771) (lf 9371954918371161194702) (lf 3342703)) (node (lf 125906229469349) (lf 12027736546106338197510) (lf 1639370194860736556) (lf 15771959336))) (node (node (node (lf 13221568645) (lf 15772467302) (lf 13221568645) (lf 13221568645)) (lf 11879686285) (lf 15101206735) (lf 16846119099)) (node (lf 14161207443) (lf 9002857885867424759972) (lf 16846119067) (lf 3227943)) (node (lf 6241394709) (lf 69823216672815) (lf 15504023779) (lf 117657408552976)) (node (lf 56628540137479) (lf 13289160840) (lf 16040911055) (lf 139650057355316))) (node (node (lf 11208302727) (lf 4058562945784431820814) (lf 6107619411) (lf 69827176546366)) (node (lf 12147925125) (lf 855785096552530086) (lf 139103053717709) (lf 3178821)) (node (lf 270353) (lf 4161241120) (lf 1099008066820014244) (lf 1335363)) (node (lf 8486322024707295297670) (lf 1695939) (lf 130857723101360) (lf 14362894422))) (node (node (lf 9731907717) (lf 11215841098488869093392) (lf 117112149942421) (lf 17249050849)) (node (lf 12282159239) (lf 4228358203) (lf 123710025195735) (lf 3293521)) (node (lf 1351717) (lf 11953868503918561476612) (lf 130857387475110) (lf 16643981347)) (node (lf 101716705222793) (lf 15906513101) (lf 2056403) (lf 17047249022)))) (node (node (node (node (lf 1335443) (lf 15033262176) (lf 1335443) (lf 1335443)) (lf 1532067) (lf 13893165199) (lf 140754200461496)) (node (lf 7674638256168252850316) (lf 33538661834773) (lf 1794139) (lf 3227927)) (node (lf 101165137297544) (lf 499757) (lf 53332622934048) (lf 3195259)) (node (lf 125906229436549) (lf 15503909063) (lf 16980484301) (lf 100067638165556))) (node (node (node (lf 11074183301) (lf 16643981419) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 1712333) (lf 139104127525053)) (node (lf 1220629) (lf 9002857885867424645268) (lf 6510321755) (lf 3162411)) (node (lf 414348759649124364) (lf 17114325179) (lf 57731139018789) (lf 15771762704)) (node (lf 100617059377319) (lf 630851) (lf 16040714415) (lf 117659958689846))) (node (node (lf 11208417415) (lf 12819226791) (lf 14295916691) (lf 1153061709118554334)) (node (lf 954862087049461892) (lf 855784546461073558) (lf 1135028616763703500) (lf 3162439)) (node (lf 1319057) (lf 1597507) (lf 61029808365639) (lf 14362001443)) (node (lf 468400752277372964) (lf 1925339) (lf 1007715) (lf 15302418532))) (node (node (lf 1187977) (lf 11879686289) (lf 1098999269653364884) (lf 3187075)) (node (lf 14429642899) (lf 8254906427) (lf 140202833862871) (lf 3293535)) (node (lf 55528894308389) (lf 13758931077) (lf 66527500754985) (lf 17046683683)) (node (lf 828755251310133384) (lf 15906611405) (lf 1728691) (lf 126458065109076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122a315c58b0c55 0xafa428c39109d2 0xb6215ac2b50be6 0x114424642bf8526) (w 0x21562f0865890a7 0x191e32585ed0c8d 0x192e2b385e7059d 0x15462a885ef0aad)) (q (w 0x15ca2abc2690131 0x17dc32f48578bfa 0x216e2f182cc90b3 0x11f242ec5e90919) (w 0xb3223ec4850be2 0x18b43204485850e 0x1144237485f8c1a 0x218e07a849690c3))) (q (q (w 0x219607580f10045 0x219e27e83990935 0x21a606e83830901 0x1eaa35cc7130d71) (w 0x1ff2435c7b50b32 0x482436c8070b32 0x14cc2b1486f82c2 0x21ce06d847e90e3)) (q (w 0x1bb243ac4510915 0x18b432248778e42 0x21ee303861a90f3 0x191243ec1610235) (w 0x21fe336862d064a 0x192440c3470445 0xd1416e48838742 0x221e1a282d8910b)))) (q (q (q (w 0xe04444c5990a99 0x22360e385749117 0xe7c24c488f873e 0x224e28084969123) (w 0x190a44ac37b08f5 0xe8424d48978c5a 0x21ca44dc5131133 0x20b411148738c2a)) (q (w 0x22760b7818f032e 0x226244fc3330cb1 0x19b443c48a189fe 0x228e2bd881a90f3) (w 0x3a2452c69d01cd 0x93c16548a78d3a 0xdec23e424f84a6 0x22a6223852e84a7))) (q (q (w 0x1ed2455c287054d 0x126a456c6090c06 0x36c40248af8a26 0x166432348b18f66) (w 0x1a3634686a29167 0x1a8e301860d1009 0x202245ac60d0f49 0x22d245bc7b701b6)) (q (w 0x1c0437848b58c1e 0x22e610883cf0d8e 0xb6a45dc5bd0445 0xa5c15c48bd838a) (w 0xe8401148bf81aa 0x84434886c89183 0x18842f884988d93 0x116c23f48c38742))))) (q (q (q (q (w 0x231e0e282dc918b 0x88a464c5e70a89 0x144c43148cb8c62 0x1e3417687a690c7) (w 0x1a7e38c869e919b 0x1e7a467c60d08fd 0x1e12468c78305ce 0x234646882ed05c6)) (q (w 0x234e1db83f30771 0x88a352c6910d49 0x1fbc01148d58466 0xb9c3e347ef8ef2) (w 0x167c32348d78f2a 0x236e1d0849891b3 0xb7246ec29b0045 0xcf411148df837e))) (q (q (w 0x23061b588c0867b 0x23860b7817103fd 0x11c2471c5950c8d 0x13dc44c48e588a2) (w 0x23a6280849a91cf 0x174a475c6270cb1 0x17fc16d48ed8b32 0x23c631784b891df)) (q (w 0x802479c4d50a49 0x17a423848f584fa 0x1b1e363821091ef 0x23e60b085070a59) (w 0x171247dc1c90401 0xfec2e948fd883a 0xe8c46e82da91ff 0xfe41f048dd838e)))) (q (q (q (w 0x14b4297841b095a 0x168413e85dc9203 0x241642a848c9207 0x3d43b087d710c9) (w 0x5cc16d875090cb 0x3b4011490782e2 0x24263fb87cf01ee 0x1802485c2870549)) (q (w 0x1fc08d44af895e 0x243e17887a4921b 0x244617582f10f3d 0x154a489c3330595) (w 0x18dc30049158702 0x246621f83ba922f 0x17a4152491b86f6 0x247e19582ca923b))) (q (q (w 0x227a490c17703bd 0x248e27589130bc6 0x1a12492c62d0cbd 0x4436189278e32) (w 0xc8c19282229253 0x4449386ee9257 0xbc0f04927879e 0x1a0434188a4925b)) (q (w 0x17e433346838022 0x24c614382a2925f 0x122a499c7190ddd 0x574291493589d6) (w 0x24e6199835a926f 0xb2a49dc5a50a99 0xa1c165493d8bce 0x25060bf8544927f)))))) (q (q (q (q (q (w 0x2f2347c6910d1d 0x17942a04691852e 0x8ec111494388da 0xafc15d82b90676) (w 0xa6430049458526 0x11b41b8854c928f 0x252e0bf81de9293 0x24fa4a6c2990445)) (q (w 0x18bc300494f8666 0x254e065846e92a3 0x5dc1534955898a 0x25661cf87a692af) (w 0x175420985a307c1 0x174a4adc36b0bb6 0x16a44aec5db0472 0x7ac0e8495f8ba6))) (q (q (w 0x18d4111496184b2 0x2596285849692c7 0x424b3c4290a45 0x1532342c6870d0a) (w 0xfdc2d446878c0a 0x24d22d4c5d50bb6 0x118448b496988a2 0x25ae3648716922f)) (q (w 0x5c40e5894d05b1 0x25be05f847492db 0x1ec24b8c293056d 0x70c11149738526) (w 0x25de195865692eb 0xa92494c9290421 0x1b0c10849798bc6 0x1bbe37783ce8d87)))) (q (q (q (w 0x25ee3378673109d 0xae24bec4c508e9 0x169c2a7497f8476 0x260e2f186589303) (w 0x19f400849859226 0x5fc418467d8cfe 0x11ba33fc605115a 0x13144304987898a)) (q (w 0x262e262851e9313 0x199a4c6c0e10921 0x2646271898f868a 0x199a4b1c59312c5) (w 0x19824c9c6330a1a 0x5c44b049958c5a 0x265e228848e92c3 0x9542d8832f12d5))) (q (q (w 0xb3a4b5c6550cb2 0xe2c2a94999850e 0x17cc30c82d89337 0x267e0d4894e933b) (w 0x125a4d0c2850549 0xa1416c49a389c6 0x117c14d8600934b 0x26a619f8666934f)) (q (w 0x19a43db892312b1 0x6a448882f10f6a 0x22b430d88ad0c42 0x248e06589889223) (w 0x18824acc0f30231 0x25a44bd49ab8c0e 0x180c40389ad902e 0xe3c1cf86210c46))))) (q (q (q (q (w 0x186a4d7c2eb1356 0x267c3e649b18ce6 0x26ce1798620933f 0x26c4488899f12f5) (w 0x188a488c61b135e 0x97c0e8899f85e6 0x205c4b4884f0cc2 0x15bc031838f02e2)) (q (w 0x181c40389af0bda 0x26be1cf89110c06 0x1fc4dac15f0241 0x26bc1cf89ac936f) (w 0x24443018607100e 0x32c1524911871e 0x26be4a78808935b 0x26aa4dcc2eb0c41))) (q (q (w 0x116c24b49bb85e6 0xc3c1868600937b 0xf3c43b86fa937f 0x18d44d444f589ea) (w 0x98613080988c6b 0x123a43bc0830245 0x9d41ae49a981c2 0xd1449788869383)) (q (w 0x17c4431492f81e6 0x271630486209387 0x2dc23349c785e2 0x272e07982d89393) (w 0x186a4e6c2eb0c45 0x16a24e7c6610bda 0x180c30281d10426 0x186c17582f312c2)))) (q (q (q (w 0x16a60b888490c46 0x188c17582f303a1 0x5c42d489cf04be 0xb9430e45a980c6) (w 0x15bc2d449cf8c12 0x274628085268b53 0x16a44888679104d 0x27561b8847c93a7)) (q (w 0x274a4ebc4130a4d 0x12022d4c5a90cde 0x5541ab49d388b6 0x272e17589ca93b3) (w 0xa9c4edc5e70a85 0x176c1fb85d493bb 0x158c2ef865c93bf 0x1fac4e486008cbb))) (q (q (w 0x27262c983df0b22 0x190c2fc8233056d 0x23c05049e18472 0x279622383b293c7) (w 0x88a4f3c5370ae9 0x13f424a49e98b86 0x118427b849493d7 0x404231849893db)) (q (w 0x27c605f82b893df 0x85c14a81a3056d 0x18403182da93e7 0x16b42d788b893eb) (w 0x27e62f2856693ef 0x7524fdc5370ae5 0x23bc16c89fd84be 0x15c09049ff8bfe))))))) (q (q (q (q (q (q (w 0xb644fa89fc9403 0x27f607d849905b6 0x35c09180350575 0x135421e852e9407) (w 0x281e21b852c940b 0x241a504c5010a59 0x27f64fe8a0b81f6 0x283609080330239)) (q (w 0x188a507c6050c41 0x72c16b4a118cf2 0x27e64fc848e9427 0x285601980350569) (w 0x235250bc5990c85 0x36c24048d584b6 0x17bc2fe82b69433 0x17bc2fe82ba9437))) (q (q (w 0x185422d8a18943b 0x1a3e3478010943f 0xb6a510c4ff0935 0xd0c19e4a23839e) (w 0x184c0cf82ba867b 0x289e13182d6944b 0x28a631683430cc2 0xa4c15f825f05b5)) (q (w 0x28b631882231457 0xaea517c5330ac9 0x13fc24b497f92fe 0x28ce19e82be9463) (w 0x192251ac5330acd 0x28ac4a24a378c4a 0x28e60488426928b 0x28a61498a291255)))) (q (q (q (w 0xaec24083810345 0x28f622383b89477 0x11fa505c2c11415 0xdf42a64a3f89a6) (w 0x14dc2b84a418b36 0x291601b84809487 0x258a523c3a31479 0x292633286630b7a)) (q (w 0x24ce1e789330db1 0x3cc4434a4b86f2 0x22045244a4d8526 0x1552440c5b50c6a) (w 0x198a527c6410bea 0x29464b18223067e 0x9822abc4250aad 0x5c40e9426180b6))) (q (q (w 0x17162c785c483a7 0x14e21d4c36b0751 0xdb4233453986de 0xe361b4838c88cf) (w 0x75a0e8c17103a1 0x5c40ea41d782e2 0x68e0b781a283ab 0x6920d0c16f0341)) (q (w 0x5bc0d341a582de 0x23f62c788fc834f 0x293233fc6030cfd 0x5bc46a4a4d85c6) (w 0x165e2c2859691ab 0x6f20dcc1690371 0x5a40dd41bd82d2 0xa460b582908377))))) (q (q (q (q (w 0xe521bcc36106f1 0xd8c1cb439586c6 0x6260b38188872f 0xdda2d9c5870b65) (w 0x161c2d8437786c2 0x14d62c485348b63 0x6320c5c1670315 0x183c43f418d82ce)) (q (w 0x226e082889a90ff 0x242247dc07511f5 0x184448a49098f02 0x26063058980922b) (w 0x28624cdc6111335 0x182c5274a198c2a 0x278619289e0949f 0x256a480c3691201))) (q (q (w 0x87c4f9495b8432 0x23761b588dc93e7 0x27f24fbc58713ed 0x1a2c00849fd8582) (w 0x1a0634080108d17 0x842008c6890021 0x1b0410846898d7e 0x84636282108d7f)) (q (w 0xa42360c6cd0521 0x1b4414846c58d9e 0x1b3637583ce8523 0xf3a367c6ed079d) (w 0x1bcc1e746d18de2 0x1bae3838534879f 0x14d2376c7030a69 0x1c8c31545358e0a)))) (q (q (q (w 0x1bce393862a8de3 0x18aa381c71f0c55 0x1c6c31547058e4a 0x1b4e38e86d28c57) (w 0x1b7a359c71d0d65 0x1c7434446df8e3a 0x1b3638e86cc8d13 0x1aaa315c71d0c55)) (q (w 0x1c8434046ab8e42 0x1afe39086be8d03 0x1bb2367c7210d9d 0x1c8438146ed8e42) (w 0x1ab638c86ac8e07 0x1b6235bc7190d6d 0x1c6437146d98e32 0x1b0638c86c08dc7))) (q (q (w 0x1b92383c7130e21 0x1c4c00846e58e26 0x84638982108023 0x1a6a34bc7010d2d) (w 0x1c0436d469b8e02 0x1b9e38086e68db7 0x1bfa37bc7010ded 0x1c0434546ff8e02)) (q (w 0x1b4638086d08d17 0x1af2358c6d50d61 0x1b5434a46bd8daa 0x1b563f580228d2b) (w 0x8a1ebc3d70045 0xda4011436d86da 0x1c063aa802286d3 0x8a388c7e90045)))))) (q (q (q (q (q (w 0xdac011435f86be 0xdbe1b7802286d7 0x8a1e9c3d30045 0x1e2401143dd87ba) (w 0x1c663ef80228e27 0x8a38dc7d30045 0x1fdc011471d8fe6 0x1c863eb80228e3f)) (q (w 0x8a391c7bb0045 0x1f6c01147258fc6 0x1d563d180228e4f 0xf82011c7330045) (w 0x1d641f040218042 0x5e00b83e08e67 0x1cca00ec01d07c1 0x1dd436a43e18eea))) (q (q (w 0x14e60ba85388dab 0x1c42380c1650e01 0x1d5c1af47118ee6 0xdbe0ba836e86bf) (w 0x14d2375c16d0dd5 0x5b4376453582da 0x1c4e3a487128ddb 0x1c6a38cc7690e31)) (q (w 0x1df438e471b8eba 0x1c7e3c0871e8e3b 0x1c8a390c7610e41 0x1db439247238ea2) (w 0x1c9e3b287268e4b 0x8a399c74d0ea9 0x183c4f040238e56 0x1d564b682dc8e57)))) (q (q (q (w 0x15223acc17f13b9 0x2324151478982fe 0x1cc52347a382fe 0xa2c14489288f77) (w 0xaa4152817d0fa7 0x1f6e1c083ba8faf 0xd40d147df888e 0x1fba3f1c2bb12fe)) (q (w 0x210400b801d0042 0x111c1c283ba8fd3 0x3dc07683688fd7 0x18c413e83268fe7) (w 0x166432386410bba 0x90c32247f78c16 0x7fc11981a69193 0xb624b6c1c911f6))) (q (q (w 0xc741ae49dd867a 0x291e065847093c3 0x294e06980d90e25 0x161411583ed1171) (w 0x175252ac5430a8a 0xdac1db4a578b6a 0x296607680f70fe6 0xa4c52dc1950575)) (q (w 0x7141b64a5d8c1e 0x117c1b44a5f91de 0x1502530c47d10e6 0x71c2b94a6386e2) (w 0x299e25d851e94cb 0x227a534c3710905 0xfc15b4a6b8c52 0x27ce4f9829514db))))) (q (q (q (q (w 0x249e22a8453124d 0xa92537c1770a89 0x8e44654a7191ee 0x24a211cc6470c8a) (w 0x198a465c1ad0366 0x8fc0d14a738c5a 0x17e415b82b9007e 0x77a53ac6470c8a)) (q (w 0xae253bc1770352 0x23aa4f9c29513e6 0x6c451748eb89ce 0x5a40b381de94f3) (w 0x29f61cf857894f7 0x11c253fc28f0599 0x12f42364a81817e 0x2a16273851e9507))) (q (q (w 0x6f40ef4a87897a 0x2a2e2898a729513 0x199a546c5090fd1 0x18c43224a8f8a26) (w 0x2a1625f8a849523 0x19621fec3fd0115 0x6c42b34a9389c6 0xd7a54bc533152b)) (q (w 0xeea54cc0d501ba 0xffc3224a9b88f2 0x2a7e26b8894953b 0x125c288850b0fd1) (w 0x2a8622d8a9f020e 0x1c7a551c5e30595 0x2a964248017003a 0x1924553c4bb08dd)))) (q (q (q (w 0x5b42a187669553 0x41444c4aab82ce 0x2abe05f847e955b 0x17aa46dc10511b5) (w 0x144424d4ab1851a 0x21a630a88689567 0x41607f81050fdd 0x2ad6124824b0cad)) (q (w 0x2ade1b2836108d9 0x2ae62c585870cad 0x161436687090b2d 0x2ad255ec22b1577) (w 0x2a8e12482471546 0x1bd255fc02d0a91 0x125237ac42f0d9a 0x8ac2cb4ac1873e))) (q (q (w 0xddc34786dc9587 0x2492562c361005a 0x2b262da8ac78cd6 0x150a565c34514e5) (w 0x19ac5394acd8b12 0x2b462f38566959f 0x2b4e124824705a1 0x2b560b4816703c1)) (q (w 0x159a56bc6f7085d 0x91c5174ad980a2 0x14cc2a14adb8496 0x11d41b9892695bb) (w 0x158a56fcab708de 0x2b62570c40d0822 0xf941bb4ad9809e 0x2b8e289884e86ef)))))))) (q (q (q (q (q (q (q (w 0x1502572c5b50bb5 0x60455f4ae78a66 0xfac1f88548957f 0xaf42fc86448a93) (w 0x2b0c364870c95d3 0x161c32a4aeb8b0a 0x18a432c4aed8b16 0x2b12578c32f15df)) (q (w 0xfc42a04af388d6 0x2ba63078ae895eb 0x175a57bc615100d 0xe7c2b84af98896) (w 0x2b6257ec5b515f7 0x19ac5454aff8a66 0x148420586549603 0x16145664b0389da))) (q (q (w 0x2c160218368959b 0x1c62583c02b03c1 0x2c2600b8021003a 0x199a585c3e508d9) (w 0x116c4484b0d8b6a 0x2c463358644961f 0x2c563078b138c5a 0x15da57bc60f15ed)) (q (w 0x5bc5824b178b6a 0x2c6608382de960b 0x250a58dc4e30935 0x2c6a4a1c3e507d2) (w 0x16242a04b1b871e 0x18a432b4b1d8b0a 0x2c864de87d0963f 0x2c8e24083f909b9)))) (q (q (q (w 0x225a592c5bb1249 0x2c9e30783250b42 0xdaa594c1a905bd 0x1c5c2d84b2b8042) (w 0x298e5318482965b 0x1b1a597c5b50ae5 0xd6a598c26d04e2 0x72c2b94b33866a)) (q (w 0x19ac5934b358b72 0x5c00e8720966f 0x199a59cc8130042 0x25fc51d4b3b8bea) (w 0x21a430a829701aa 0xe8408484989477 0x2c9c19e8662967b 0xd5a59fc62d0cd6))) (q (q (w 0x6a40f04b41862e 0x2d1657888b89687 0x15125a3c45308d9 0x5dc5a14b498a66) (w 0x2d2e38a85b09687 0x15f453c840f0acd 0x2b025a6c1b10a66 0xe7c1dc4ac188b6)) (q (w 0x10cc21f87e8969f 0x2d4e318864296a3 0x29cc492826714a1 0x16e42bb4b27964e) (w 0x24ac2d0864296ab 0x745824b578446 0x197c2fa857296b3 0x15c25adc66f0b6a))))) (q (q (q (q (w 0x16d4488865f0bea 0x1b425adc66f16b6 0x2a0a5aec4ed09ce 0x845524a8388a6) (w 0x144c4044aa59092 0x2d862d5865a96bf 0x2a5a5b1c5130fe9 0x41c4434b658afa)) (q (w 0x2da6334889696cf 0x2dae261842d0a45 0x2db60b9816f056d 0x2dbe24e85fb0ae9) (w 0x2cae1cc83a11655 0x126a5b8c37f0775 0xe341db4b73873e 0x25441f04b7591a6))) (q (q (w 0x2dde1b7836b02e6 0x15d42b8826303a1 0x14e62c8853896f3 0x2dee1dc80370761) (w 0xb04249890713fd 0x241e53682b88927 0x2da2536c1b103bd 0x1541d94b7d953a)) (q (w 0xe84084849a96ff 0x2e0e231836c9703 0x2e162cf84d710bd 0x2e1e2de83470cc1) (w 0x186a509c3411425 0x11e415e4b898cde 0x2e361c783b89717 0x14825c7cab70fa1)))) (q (q (q (w 0x14c1ca4ae195c2 0xcc40da82ca9723 0x2e560db82ce9727 0x2e5e20584070ac5) (w 0x142424a4ae195c2 0x62611781889733 0x15ca5cdc5b50ae1 0x19342b885a98b52)) (q (w 0x13841ea84da973b 0x136e1c081a287ab 0x27c05080310115 0x13860ad898a8063) (w 0x281a5cfc08b0145 0x99404c4a078a0a 0x22a04cc14d0296 0x28411b80390802))) (q (q (w 0x181c24040398136 0x9960398712846f 0x2e8603d80d70245 0x122a5d1c6770c81) (w 0x16643204ba589c6 0x2ea607a8892974f 0x15025d5c59b0bb9 0x125a5d6c5330b2a)) (q (w 0x19cc30f4baf81f6 0x19bc3114bb18c06 0x2ed6039836c9767 0x57c5dbc0f10241) (w 0x3ac389406d80da 0x138c5564bb99742 0x47402a81229777 0x136e1c184da977b)))))) (q (q (q (q (q (w 0x2efe33e86d706f1 0x68a2abc5570ccd 0x103c1cb4bc192fe 0x155e2fc85569787) (w 0x153a5e2c6150571 0x15ca5e3c59d0336 0x272a5e4c5711222 0x14dc2a74bcb8682)) (q (w 0x289e1338a26979b 0x11f25e7c45b0931 0x14dc5e44bd189b6 0x2f5622d847a97a7) (w 0x19943318a2712c5 0xe0423d4a27867a 0x2f66269864697af 0x11ba5edc4470a59))) (q (q (w 0xb2a253c4a1094e 0x18025eec16902d6 0x10423f4bdf8a6e 0xb3a5f0c60708f6) (w 0xa5c5824be38362 0x1f425f2c2b50572 0x2c41af4be788e2 0x2fae0b0852897d3)) (q (w 0x13825f6c15b0a3d 0x16f43324bef89d6 0x1994134815097e3 0x2fa606c8be897e7) (w 0x11fa5fac9350fa9 0x25543d04bf797d2 0xd94306860f0fa2 0x13145c74bf98fe2)))) (q (q (q (w 0xe043ee4bfb8fa2 0x12d45fb8bfa97fb 0xa925fccbf90962 0x30061438bff863a) (w 0x2fc54c8c038f42 0x301610886f09533 0xcc4199832d044e 0x56c1ab82a306ba)) (q (w 0xf2c3f28753063a 0x2a6423f4c07850e 0x19dc226852a9533 0x302e33b8bea9813) (w 0x2fe43ec84b30962 0x2c343f04bf98fe2 0xf141b185b30ad6 0x46a606c7f506ce))) (q (q (w 0x18b43334c0f80ee 0xd941b189a89823 0x21418f813c9353 0x1bc434c8211019e) (w 0xb142f58c070c56 0x1d4c1b28363091e 0xd9c00780070fca 0xcc409280858796)) (q (w 0x21209ec32d0666 0x21619683330662 0x15c234cc60d1531 0x304e2e08a998736) (w 0x2ec01084d70d31 0x303c1af46998fce 0x57c0a880910d32 0x26a4195813d0e62))))) (q (q (q (q (w 0x56c3e88be90fe2 0x4f61b28363174a 0x17ac37887071819 0x123c27182c50592) (w 0x4f43f8862d10ea 0xcc4199832d0fea 0xd9c1b283630656 0x25c0a8413d8796)) (q (w 0x18b43068b108d33 0x2e962c085449623 0x1a6c04380cf027d 0x1d4c59882750d2e) (w 0xefc00780070fca 0xa5414b812c800f 0x1c3c382ed0572 0x12ec18e83170f42))) (q (q (w 0xd6c18982291622 0x2fa4234812506ae 0x16d432f40878c1a 0xd941b18934819f) (w 0x1fd40438bfa827f 0x2fe40ad813d027e 0x56c1ab413d8f72 0x4f609e87f0877f)) (q (w 0xc542f582471809 0x2c543d08287127e 0x19340438b8f0976 0xd9c3f2875306ca) (w 0xd5c11483130796 0x1b0a043c7f106b6 0x121418a80e90d3e 0x3c00687e50ea6)))) (q (q (q (w 0x1f4422d8bf68d2f 0xae234dc4bb098a 0x1c5f4878705da 0xa1434d846d171e) (w 0x84435080e9059a 0x343f2875306ca 0x1f540928361001e 0x1a5c3d0860f0626)) (q (w 0xd5c1ad82291546 0xbec55840078fe2 0x1c1b38365001b 0x116c431400786ae) (w 0x1c04387f4801f 0x21e2628ab6800f 0xccc5b180f51642 0x1f543ec815b000e))) (q (q (w 0x1a5e14385ea800f 0x1a34dc36706ca 0x2fe43dc87d9027a 0x4f627e89d6800f) (w 0x219c293843d002d 0x149a34fc0f50a02 0xd7a4ebc4fd0862 0x274234fc7e70d3e)) (q (w 0x275c34f8021087a 0x123a34fc1610fce 0x1f424e8c36506c6 0x46c05f80d911ca) (w 0x2744070836100f6 0x1c34f87d502c2 0x1bfc38249d797f2 0xcb416284f30bd6))))))) (q (q (q (q (q (q (w 0x4ec09b83570666 0xd941e288e5171e 0x1f441e5836706c2 0xd941b183c58916) (w 0x20c17a43cb8a32 0x298437fc11b023a 0x275c1af80b10796 0x185c3ab89d101c2)) (q (w 0x1c0b0869f0faa 0x19921e5c7b917f2 0xd7a34fc5bb0a06 0x23e24ebc021002e) (w 0x134c3f84ab18ce2 0x1e00383cb1623 0xa1c590c0cb17fd 0x1f4425d8ab697d3))) (q (q (w 0x1202003c3cb000e 0x2fa43d043cb8702 0x14b420c8150956f 0xd840bf8ba48833) (w 0x8fc0d04ba586ce 0x3016041811e97ef 0x1f8234cc5050d31 0x141c3324c0d946a)) (q (w 0x16ec28a8664981f 0x305e2238526982b 0x29445be8515002d 0x4b410b821b060a) (w 0x19a430187e70eae 0xc1409642178c5a 0x2f842fb864516fb 0xd7c301867509a6)))) (q (q (q (w 0x30661c1835e97c3 0x306411b845b17e9 0x1f6406c82170fea 0xd7c1b2836317c2) (w 0xd940658472842f 0xbc4483423786c2 0x131418282370f42 0x2e1a239c603025a)) (q (w 0xccc1aa4be18c5a 0x1f44239835e97eb 0x2fe400387ed042e 0x11ce0b08a06842f) (w 0xc3c32284d5002e 0x1f6433a8b7d025a 0x180c5fc87e7042e 0x85e1af80070fda))) (q (q (w 0x2fe410b830d0259 0xc361cc8498842f 0x1f9c01080b50176 0x16944488538861f) (w 0x180c05c86010c92 0x1e8229cc0b50176 0x51411b811d05e2 0x14e425d84d70fa2)) (q (w 0x2d405d80b1092e 0x19cc322430f861e 0x2df60af890c8a73 0x186a60cc2f10571) (w 0xd8c49a87f50cd2 0x2ada60dc60306ca 0x1f6426987d11832 0x180c05880b91836))))) (q (q (q (q (w 0xc3c3ea86030a72 0x1a6c60c87a0861f 0x2e605880b90c06 0x231229cca93092d) (w 0x2e2549c7d109ae 0x46205cc30f0c4a 0x29ca187c15f00fa 0x4fc3fa4ab78cd2)) (q (w 0x50c3ec8ab71833 0x2c408e8161028a 0x4fc3ec4ab7816a 0x2ec0588603147e) (w 0x28fc4d687d0947f 0xbc43d082870626 0x26b443d87d0947f 0xa1c51f87f50cd2))) (q (q (w 0xc4c55b82f10f42 0xbc411b87a0947f 0x5143ec811d098a 0x2ec24b80b11126) (w 0x106c0108a93016a 0x28fc3ea84970932 0x2ec05886030fce 0xd5a05cc0b9016a)) (q (w 0x2e410b41458666 0x1c3f68bf90f72 0x11fc1fc8480800f 0x85e591847e8173) (w 0xd6a11bc6cb04ed 0x122c3ea427784ea 0x1b2e302861a8837 0x224e33c86090c3d)))) (q (q (q (w 0x195a003c0070fe1 0x18424b4a3f8666 0x180c4d84a93892a 0x72591c7f1156f) (w 0x126424d841508c2 0x15c02f83b911a6 0x306e2cc854e97f3 0x12625fccbf90ae9)) (q (w 0xccc1664c1d80be 0xbc45084c1f850e 0x308e1c0854c9843 0xae2612c0bf0549) (w 0x286423e85ff0c7a 0x2141ad4c2781b6 0x1fd433587f0810b 0x36c6014c29827e))) (q (q (w 0x18441e54c03817e 0x12ec5dd851e8797 0x2a7a5ddc45b08fe 0x30ae22d8a9f8c1a) (w 0x12de31884b70259 0xc743d080db1775 0x18343e8833306ae 0x56c3ea80870fa2)) (q (w 0x1fd428c867b1777 0xe845b1849a985b 0x1f54616864d01f2 0x1ee459180071852) (w 0x30a621983ba96c7 0xe84469438d871a 0x121c5dd87f0985b 0x2eec00787f49777)))))) (q (q (q (q (q (w 0x2eee3dc800717f6 0x46a617c32b17e1 0x1e82601c0f11806 0x7f41ab8197063a) (w 0x15ec0d482c90fba 0x16d43f085630ad6 0x21413582750f0e 0x57c33287310b56)) (q (w 0xd9c60181550286 0x1cc4e887d1024a 0x122c27189350fea 0x11fa042c36506c6) (w 0x212092c4b50962 0x1c5dd87d5010e 0x2d8c3dc8b230fda 0x21e214851c810b))) (q (q (w 0x21ca2b5c5111559 0x90c0968327096a 0x12dc3228641060a 0xeda5b1c60d09a6) (w 0x19dc5b14bbb8746 0x2143ec80070032 0x2e9e3058ba696c7 0xd941b183c513a1)) (q (w 0xf1604287b916c6 0x1f5407c85011131 0x2143ec8007078a 0x27443ea40078fe2) (w 0x10f41be83b2810b 0x22660cb82ba878b 0x1fc25b1c25d0ba5 0x300e223852f0cee)))) (q (q (q (w 0x30c606d838108f9 0x14ba601c1611805 0x2f2619c44702c2 0x3bc068829708c6) (w 0x219c473801c986b 0x30de04183ba91cf 0x2d4a4ebc01d13ad 0x2c445c74b538b32)) (q (w 0x275a5c7cc030976 0x96c2ec49d78fce 0x1fae03d87ea9807 0x3e41d083c511cd) (w 0x117c1e543c580e6 0x30e629b855291cf 0x21261dc5050a4d 0x285a042c0e101ea))) (q (q (w 0x105c3324a178c16 0x140420d4c3d882a 0x106e1b2836309c6 0x15da61fc07b0765) (w 0x1cc1d44c41873e 0x3116069835e9887 0x2de2623c4631121 0x31125fcc39f17f2)) (q (w 0x14dc5fc4c4981b2 0x313604187e29897 0x2f82627c4330bb5 0x19ac5934be18cd6) (w 0x314605f890a964f 0xe6421983810761 0x31562df85d498a7 0x278262bc4e317d9))))) (q (q (q (q (w 0x314c4eb4c5982b6 0xd7a62dc4d7099e 0x2e943d08b7b186a 0xee403980830f0e) (w 0x1fb400383990866 0x275c62d87dd1646 0x174a62dc4d7099e 0xf2a62ec66b0b76)) (q (w 0x17ec1ce8035188a 0x15342a883b10776 0xe6c1dc4c458702 0x1e1c3f0808318bf) (w 0x2c8c3f685810af6 0x18342cc8c4498c3 0x31743fa4c458866 0x31842a089350b2a))) (q (q (w 0xd8c2198c450fba 0x1f641b3836106ca 0xcac1df4c45971e 0x316c62287d498bb) (w 0x311626b84cf13ae 0x1fc262dc07307ad 0x1e41af4c45988a 0x30f42ec4c6180e2)) (q (w 0x311423687d0987b 0x31161b083650976 0x15c2631c1d10ae5 0x301c34d4c658746) (w 0x1a6e5c787d90f72 0x9a43dcc92b1629 0x1fc43f387571822 0x1e0038153188a)))) (q (q (q (w 0x138c00383470f71 0x1f9c3ab83630916 0x1a6c3d08c4506ca 0x1f6460c89a90fe2) (w 0xa1c4d64007971e 0x231606d88c48f73 0x1a6c3d0860f17f6 0x1fc46228b8f0fb2)) (q (w 0x2f52003c0070faa 0x316c1db469b8702 0x1d5c59589d713de 0x25924d6c0070fce) (w 0x3ec4d6896588c2 0xbac50749ad800e 0x26b648c89ac93df 0xcac16f81a903c5))) (q (q (w 0x2e3e13a815d06b6 0x15fc5c78ba90fb1 0xa6c23188910fc2 0x1cc3c3873106be) (w 0x26b4033808300fe 0x1c4f787ed01f6 0x2e3e2308496935b 0x104c4b2843f13ad)) (q (w 0x3ec03d83bb076e 0x2f9a4d6c9ad000e 0x17ec2a64bd581b6 0x154c01a835e97cf) (w 0x17cc2fe829b00ae 0x301e00382d905ba 0x17ec2a98bf70a99 0xd945234c118be2))))))))) (q (q (q (q (q (q (q (q (w 0x31163e88c1986c2 0x1f6262dc4470775 0x159c26981db18b2 0x14dc3f087f10afe) (w 0xd8c15481770aa6 0x319e18e861106ce 0x1844240847b017e 0xb9c3c38c190fa2)) (q (w 0xb8c3d082eb0fda 0x18ec26e4c69800e 0x24d43fa833d0cc6 0x122c2718b110fb2) (w 0x3640ce847d07fe 0x117460885530a9a 0x184463485f70bf6 0xb9c3d08c190fa2))) (q (q (w 0x1f9c3ab836305c6 0x26b43ea800706ca 0x154c05f8956833b 0xa142f985fd023e) (w 0x1fd41a28887180e 0xd8c247893501c2 0x1f540ce800706ca 0x29343fa4957935a)) (q (w 0x1e84245800709d6 0x1f541b2836312ae 0xd5a4abc7d9135a 0x26a44374b11863a) (w 0x255c4d687d5033a 0x3044633847a9353 0x18440698c610f0e 0x283405f84710fa2)))) (q (q (q (w 0xd8414e8161023a 0x26a40ce836512ae 0xd9405f8bd4935b 0x9d43984bd586c2) (w 0x5540b1835d0f0e 0xaec08e8313032e 0xa4c3098bd50572 0x67400389ad0f42)) (q (w 0x1ec1af473192ae 0x26a4398805501da 0x71c0ff4731800e 0x239e06988e692af) (w 0x3dc4d4c0730241 0x1cc450787ec935b 0xcac1aa419d833a 0x301e33b88b28e63))) (q (q (w 0x18b42cc866b0c81 0x25a43fa4c618c16 0x31a60d4856698cf 0x187e30186690c3d) (w 0x3032635c34505ad 0x24ba606c1a9038e 0x138c27587f50b6a 0xd8c3f0848b000e)) (q (w 0x6a4442492f86ca 0x123c51a87f501c2 0x1c1b28363126a 0x319a442c92f0af6) (w 0x26ac3e886230cde 0x1f7444287ed06c6 0x2e943c34885833a 0xb9c3d087ed125f))))) (q (q (q (q (w 0x2214633c2e305d6 0x22160ce87dd000e 0x27f2633cc67000d 0x120408f85f30106) (w 0x3ec59e88911892 0x6743ee8c67000e 0x221644287d508b6 0x1e1a497c083125d)) (q (w 0x15ec2c087e1038e 0x22145fd4c49800e 0x319e041886e910b 0x1c636c2eb1421) (w 0x30da637c8850fb2 0x16043c38c71888e 0x22143ec819d0fba 0x1fb2639cc6f0fda))) (q (q (w 0x6743ee8c6f125e 0x221644287d918b6 0x24be269860d08f5 0xaea637c1c705b5) (w 0x1fc263ac0db0c2a 0x15140bb82bb0c1e 0x1f741b3836117aa 0x1e841718293033a)) (q (w 0x6766398007110a 0x472442c5f11121 0x10c3f98bd582c2 0x6743ab80db18ea) (w 0x47a639c0070526 0x26aa01bc0370082 0xd8c6064c7785d6 0x9ac1aa4c0d800e)))) (q (q (q (w 0xb9c3c34c798656 0xebc3ee8121174a 0x1c0b085270702 0x1fc420d84d3033a) (w 0x1c1718c72875f 0x106c1d787a08837 0xb9c60682dc875f 0xe043ee8ba50f0e)) (q (w 0x1c1a2819d000e 0x14441bd89d68837 0x1f5422d84970a16 0xd8c20d87f5126a) (w 0xebc3ec819d06ca 0xb8c06d8944875f 0x1f9c3ab83af0f42 0xebe3f8860d000e))) (q (q (w 0x1fb220dc2eb1761 0x15d21d7c3af1646 0x1f843c385fd11ba 0x31242bd858105b6) (w 0x1fb41c083830fba 0x67400387571356 0x16045fe47e1875e 0xbac17387ed0f0e)) (q (w 0x67400383af0fc2 0xebc1c187f2875f 0xebe0ce80070eae 0xaea3f0c4bb0c91) (w 0x2fea4ebc2930c26 0x34415d4b23875e 0x4825fdc613032e 0xd945404bfd8106)))))) (q (q (q (q (q (w 0x2f541d787d106c2 0x67400387570fe6 0x672540cb230fb2 0x47a540ca81070a) (w 0x1cc4374c0d989a 0x183c60680d106be 0x2c8c3ec8085006e 0x1c149819d1502)) (q (w 0xebc62240858fe2 0x2c92042c0850f42 0x30643d0419d8a06 0x1f44003808505c6) (w 0xbfc1aa4085875e 0x2a0611e81a0875f 0xd5a591c0cb11c9 0xb8415c4b2585fe))) (q (q (w 0x311642e82ce9833 0x7400b80210e35 0x35c38d4c499006 0xe9c5c14c4d81a2) (w 0x24a25c1c49b092e 0x2e4c167832d014e 0xa5415b4c738596 0x9e410042b7832e)) (q (w 0x10746214c7b8386 0xf3a621c3b10776 0x68263ec3f10942 0x9640ff4c7f8086) (w 0x24ac1598c818406 0x159c12881b89907 0x10d451c4c858ac6 0x314066868e9473)))) (q (q (q (w 0x3226184812c990f 0x322e218843d0039 0x88a646c33d1329 0x19041218c8f8606) (w 0x1f4c1524c918c8a 0x1a6e308869a8fa7 0x4625ccc4611731 0xbc3414c9380fe)) (q (w 0xa9415482870516 0x134444a468388d6 0xb3c029848e912b 0x101c1cb4c9581ca) (w 0xccc2758904992f 0x32660af8118920b 0x229264dc6d10e09 0xcac4e54c9d8d9e))) (q (q (w 0x224e17288929397 0x12624e2c2e51389 0x37452d4c9f81f6 0x42445e4a5b8c2a) (w 0xdde4998376917b 0x2972499c10705b5 0x323a52ec2e101ae 0x1e415a8203046a)) (q (w 0x323e3b88165032a 0x8d4650c0830405 0xad430783030652 0xa4c07982bf0576) (w 0x17c405e4ca385c2 0x63c1118309128a 0x59464787011946 0x71415f8a2b0ee2))))) (q (q (q (q (w 0xb8414980f305b6 0x34406b87008613 0xb6c0e28309191f 0xc26170829301e6) (w 0x328e0df834105b9 0x175a652c0f31455 0x72c4fd4ca7888e 0x32a62ca854293f7)) (q (w 0x1d9c655c39f13cd 0xb8c6524cad8b02 0x118c4a88020994b 0x153c2a68b0506fa) (w 0x41c24e49518b32 0x16dc4a8877a995f 0x32b41cf81cf0ae2 0x16043b385370ee2))) (q (q (w 0x11b24a8c57f0ed6 0x18c42288cad8fc2 0xdc41c082230eb6 0x16642a7854d0336) (w 0x25443af877b1256 0x3294149877102ca 0x16043b385370c26 0xc243a3857f0ed6)) (q (w 0x2824a8c9c50eee 0x1bd24e2c44d02c6 0x11d4291845307ca 0x1d8c262815b08de) (w 0x103c13a8729138a 0x1d6c3b585670aca 0x323c06d81cf00b6 0x1dbc3a9816d017e)))) (q (q (q (w 0x7840338a7b04d6 0x1d1c4a8816702d2 0xb8c14982db0612 0xae4307877a88a7) (w 0x4640aa83570626 0xa4c15f832b08a6 0x59c0b481e100ce 0xb8c184874712a2)) (q (w 0x14dc57e430981e6 0x5ac0b4891288a7 0x188a3a9c3090e9e 0x17fc15d475b8cea) (w 0x2546070886e8edf 0x32960b58169059d 0x32944a8806715a9 0x32c6184874f0e8e))) (q (q (w 0x1c40b08c8f0239 0x1d3a4a8c0e112a2 0x32c44a88309194a 0x24ac6478be492a3) (w 0x20c63d87bb0776 0x5942bd876b088e 0x1d6c3bb860f0ee2 0x20c6414ca592a2)) (q (w 0x16642a78a1d1436 0x65c307877102ca 0x32966528c838ece 0x15342dc892b17c9) (w 0x1eec2cc85d3191e 0x1dac3b384470a6e 0x32943a3857f0b02 0x183c3b8816512a2))))))) (q (q (q (q (q (q (w 0x1d6e33b875b0eee 0x5c00e80210e01 0x14bc2118401095a 0x11344e280a30a5a) (w 0x9ac13a872902c6 0x1dc456a8a7b00ce 0x2d4c11144018cee 0x174c156819b0b72)) (q (w 0x111c29b85990a9e 0x15fc2c0876b0ece 0x1ddc3a386770802 0x5943ad82f105da) (w 0x188a0b2c60f0ee2 0x66c4c0440185e2 0x1c0622d83ca8847 0x1aa3adc5b51329))) (q (q (w 0x16cc13a87170d2a 0x159c1c881e114f6 0x1dac3b3c57f0aca 0x1dfc545875f0eb6) (w 0x1d1c5ee89130656 0x140b5816905da 0x8240b681670016 0xc243a784010eee)) (q (w 0x140b487668ee3 0x8240b681670016 0x14840ae8728800b 0x2aaa005c4290896) (w 0x2c2e985950b32 0x15942b385ab0912 0x320a005c16d02d2 0x143a3800b0af6)))) (q (q (q (w 0x5943b18a8b0ebe 0xb3c195877f0ee2 0xc243a784010eee 0x1d3c5ee816b02d2) (w 0xcac5ee40058612 0x1dfc002876b0eb6 0x163a983090e9e 0x1dfa005c3130c91)) (q (w 0x16002866b0ea6 0x12720b2c4e30cc9 0x143bd41698bee 0x5b60e18b54800b) (w 0x4620e1c45f1475 0x15ca104c0f700e2 0x16ec62743098bde 0x1d1e2da8b9c8e53))) (q (q (w 0xa8a3a7c2e90c41 0x59c0b58753863a 0x238a002c0050e96 0x1b841cb41678626) (w 0x1d2e05f89d482d7 0x24d23afc0830235 0x1d8e58184070bc2 0x223a3b3c4290a41)) (q (w 0x3bc623476b8a6e 0x167c22185dc8ee3 0x1dee22d88ce8eef 0x14b23bfc32b14e5) (w 0x14d2447c163089a 0xd9c375453586ce 0xd9e1b386ec8dd7 0x1d6a376c60316d1))))) (q (q (q (q (w 0x36c626475b8cd6 0x231630a88c4919f 0x28ba471c57b1469 0x15ec57f49518af6) (w 0x27563088bd6938b 0x31f251dc60b16a5 0x184c15b4a7b8b0a 0x2aae1768bfa856f)) (q (w 0x82256ac2f11355 0x15ec56e420985ce 0x70e00f81c296a7 0x25b2550c60d1541) (w 0x36c530496d8026 0x29d63078a7494c3 0x2d5a5aac615184d 0x15f453c4b578c1e))) (q (q (w 0x2aae14b8aaa94f3 0x250a4b6c07512d9 0x1045ba494387ce 0x16044144b69876e) (w 0x15ec39e4b9d8afe 0x5fc4554bdd8e76 0x12f426183ce97cb 0x2506299894097f7)) (q (w 0x25025acc02116b1 0x2b644944c278af6 0xa8c12482f7014e 0x24fc16781df054e) (w 0x24a600281b1050e 0x24a40ef82290545 0xa9a114c1b1050e 0x1c1438229004a)))) (q (q (q (w 0x61c15342298582 0x2efe0028bbe9253 0x1772623c66d1249 0x1902626c5a104fe) (w 0x24f42b24c4f954e 0x2c2263ec24b0492 0xc943234b09905a 0x29344274c838b42)) (q (w 0x32963da87cd191f 0x32c603881c503fd 0x32ce07c80ef0e3d 0x37a65ac5810f39) (w 0x13ca65bc0190026 0x211c65cc6cf0df6 0x4b40a94cbb8fea 0x38c14782ce82a7))) (q (q (w 0x32fe113818c997b 0x472660c6a90319 0x31d2661c0ef01a2 0x2f0606d86151782) (w 0x1c9a662c5c30ccd 0x27a2663c0f101d6 0x8bc2cb49e98b1e 0x33262f285450a82)) (q (w 0x3a260cc2931831 0x332e16682cb009e 0x333602a80590935 0x19524f6c39f13d9) (w 0x195a667c62709de 0x1ba41cb485b90b6 0x334e553852699a3 0x1427784f11171)))))) (q (q (q (q (q (w 0x111421c801699ab 0x33663368aca99af 0xf9e29083e70a3d 0x27da4b5c00512d5) (w 0x143eb49f7800a 0x232e00288ca8faf 0x19f252ac00514a9 0x14008467d800a)) (q (w 0x1a0600286808023 0x1a3a493c005124d 0x14342468f800a 0x1a2e002868a8d0b) (w 0x1b22363c0050d8d 0x1436146c9800a 0x1a2600286888d87 0x84235fc0050d7d))) (q (q (w 0x1456f4211800a 0x2d160028b4495bf 0x2cc245cc0051171 0x145794b31800a) (w 0x2b160028ac495e7 0x31ca575c00515d5 0x143414c73800a 0x1f4e00287d28d07)) (q (w 0x802002c005190d 0x201a643c071038a 0x1aec0dd4cdb8ce6 0x15ec3e24cdd8d16) (w 0xb9c3e64cdf8f86 0x338e34586c699c3 0x339637a82731171 0x7e2673c52107ce)))) (q (q (q (w 0x8cc2eb41f980fa 0x19f43494ce9847e 0x62c34586ae8d27 0x1b0c35b81b899d7) (w 0x33be278865a99db 0x17ac56f84a51935 0x326e275865a95bf 0x8400b801d0e4d)) (q (w 0x10fc2e94cf19042 0x1a3c1e74cf38b3e 0xd741968b3099eb 0x179c2b24cf786ae) (w 0x40424b4cf9859e 0x16642ee4cfb88c6 0x33fe0bf82a699fb 0x3406100803503f5))) (q (q (w 0x28aa4bac17112e9 0x12d40964a2b85c6 0x3ec4de4d038176 0xa940158cea9a0b) (w 0x1a044524ceb8546 0x341e1708970914b 0x34260e483a70ae9 0x342e27484e50ddd)) (q (w 0x25322d8c24b0b61 0x253616e89dd037e 0x289606b82e31449 0x34361c180d908f9) (w 0x472687c2e114b5 0x18446114d1181c2 0x3192611c5910b1a 0x1b52632c5910b1e))))) (q (q (q (q (w 0x241c15c86010166 0xe5a689c5910b26 0x48a68ac6ef0dc6 0x24fa68bc121015e) (w 0x39467a4d198362 0x347616b87c89a37 0x78a68fc0d30da9 0x3640914d218362)) (q (w 0x33463478cd09a47 0x263616f838f1319 0x31fe2a78c7f0a99 0x34962c8858d0432) (w 0x148a693c0e30919 0x35c36a4d298976 0x1740a94d2b81a2 0x2802696c01900c2))) (q (q (w 0x11342e94a0180be 0x163c5e488210cf2 0x200a697c5910b1a 0x113c22886010c2a) (w 0x204a698c5910b26 0x3ec0904d33873e 0x174c33b88449a6b 0x163c2c68d37889a)) (q (w 0x34e610e82190506 0x34ee2c785910ae1 0x26462c785931321 0x34c63d882931a61) (w 0x8841a483df1a59 0x55449c4d2d843a 0x2c41b5493984d6 0x13ac2484d3d8082)))) (q (q (q (w 0x53469e8b7c9a7f 0x1fc1dd8d3f01c2 0x145c696844b1272 0xf7c1ed8775090e) (w 0x8641418d391042 0x1f244248d3b071e 0x24e610e82210692 0x24e440983a718c5)) (q (w 0x34ec2c8821d0b1e 0x318e1cf8d3a9273 0x48469e82d30299 0x3cc0af83bb16fa) (w 0xa0c225877500fe 0x318c28b821d0432 0x163c49c857318ca 0x34e42c883df07b6))) (q (q (w 0x5fc69847759a76 0x308c416858103be 0x264424584511006 0x6a41c78d2f1082) (w 0x34cc2c785910ae6 0x1dd42b98c6503a2 0x9ac2c8858f1a76 0x87410c82830f2e)) (q (w 0xa4c1718bc08eeb 0x20b444e854e9273 0x16442c68221043a 0x16442c78a64913b) (w 0x29960ad835a9323 0x21244c887c90666 0x2f063ba882104d6 0x199c631c32b14c9)))))))) (q (q (q (q (q (q (q (w 0x163c2c988211782 0x311c4224bc184d6 0x4b25e0cbc10b1e 0x38415a814d0162) (w 0xd6c168831302aa 0x21241a4833317ea 0x6a40f581e71782 0x9ac1ef8221043a)) (q (w 0x163c2b982c10eea 0xc741aa40b18b22 0x21221a4c26b025b 0x164c19583330cce) (w 0xd243d84bc18b1e 0x24ba058cbc10162 0x23bc24b434988b6 0x2c44c887c8925f))) (q (q (w 0x36468f40b18eea 0x384401811f1783 0xe3c2718c4510ea 0x6a40f581ed1026) (w 0x1f24058839f0746 0x15cc3ba8d3b1322 0x21ba058c5910b1e 0x2646041877581e6)) (q (w 0x574622c2810e7d 0xa040ab873e9a3f 0x9ac1998d2d86b6 0x34c60ab835a9a5f) (w 0xb72622cc4504d6 0xcac699c2e701e6 0x311669787c9188a 0x200c42284511551)))) (q (q (q (w 0xbb415c80bf01b6 0x2aa6189858d0b26 0x1bc2697c5d10769 0x116424685eb0952) (w 0x1f9c16781b70d0a 0x160c10886c30a66 0x3941648c728423 0xcb40c181870422)) (q (w 0x160c1aa82a3054a 0xa1c5c9826b0fce 0x3472108c0b1106e 0x7c41518285050e) (w 0x182c42241f182ee 0xcac0f8854f0de3 0x16442c6831d06aa 0x2a3c42441f184d6))) (q (q (w 0x34cc3e48d1d8666 0xd54195858f0b26 0x1f2269cc26b063a 0xcac1998d3b9a66) (w 0x212428386669a7f 0x163c2c9832b1a7e 0xd6a096c26b025a 0x4b4410826b1a3e)) (q (w 0xc741088d3a825b 0x204c096832b1a7e 0x4b60f8882d1a72 0xd720f8c1950da9) (w 0x2084135821182b6 0x163c2c986670a0e 0xb5a398c26b0e62 0x2fd43e482e10526))))) (q (q (q (q (w 0x9ac398884918f2 0x2272398c12d0f62 0xb4244ec82d0c26 0x34e64718c798912) (w 0x34ee3d8860f1089 0x27244fa8477076d 0xb6c689860103e6 0xb841498c1912e2)) (q (w 0x7fa0f9c5910b26 0x11de3d8817705da 0x138c28385211041 0xccc1a688490cce) (w 0x27262c785930656 0xbb408c82ab03fd 0xd6c166815501c2 0x1f24554828504d6))) (q (q (w 0x1cc469d831303e6 0xaae09687b11026 0x138c1c784570915 0x2e5c33383b50da2) (w 0x272436388490852 0xaac195832d0666 0x150c1b883ed0462 0x163c2c984770a8a)) (q (w 0x2e4c29987e70b06 0x7cc3e48aa9050a 0x15ec39883131a76 0x1ec40588837113a) (w 0x1b520f9c813025a 0x7cc0fb8a1500ea 0x34ec1898aa9052e 0x4b43d888130e62)))) (q (q (q (w 0x164c1958d1c80eb 0x8c42a141f38b1e 0x7cc69642ab845a 0x7c40ff445784d6) (w 0x4041708293117a 0x1f24170829305b6 0x1d409687b108ae 0x115e149893283e3)) (q (w 0xd6c0ab807d0e7d 0x7dc22b87c903e6 0x4b43d8807503e2 0x308c416407584d6) (w 0xbcc30e412d8af6 0x210442286030cd2 0xc6c364407580ea 0xbcc5d841f1862a))) (q (q (w 0x115e07982da83ef 0x311442444778be6 0x6c44a5407580ea 0x1fc1dc461d8afa) (w 0x1cc617886208cd3 0x20b430e89c70f61 0x1e5c058883704d6 0x18143988d248c3b)) (q (w 0xa2c465461d8c3a 0xbac3e447318512 0x11dc31048bd8c3a 0x1d430e87c9117a) (w 0x6c4568891288ef 0x22f634786e88c3b 0x1fc1da49c9872a 0x2b4649c87b09553)))))) (q (q (q (q (q (w 0x16342c78d371041 0x1d410e82190506 0x238c22c88ca988b 0x344e3f38583126a) (w 0x38408189050f91 0x1be037808d00ca 0x1a1451785af0d85 0xe4c36a80a51196)) (q (w 0x604689838f00de 0x20b4299854502f6 0x1f9c2c18c230706 0x2bc410e82190506) (w 0x20dc3cb857f09d6 0x11dc42080750162 0x200a037c371188a 0x1be622806f17de))) (q (q (w 0xa0c554c44b1551 0x1bc03a821d0432 0xcac0a9406f9026 0x24d400c808d10aa) (w 0x1bc1c783a900c2 0x884409851709d6 0x86414183df07b6 0x2c403a864d043a)) (q (w 0xb7a00ccc450a32 0xd6c19589e112e6 0x1f24083826b02b6 0x20dc3cb857f0c3a) (w 0x311423b88410162 0x19a200cc01900ea 0xa0c2258019071e 0x6603a821d0432)))) (q (q (q (w 0x792037c681114d 0x38416f415382fa 0xf7e33885d28443 0x27e223bc69300d5) (w 0x211228bc39301ca 0x163c22585d30cd6 0xa0c00c88490b1a 0x6610e821900ea)) (q (w 0x261203ac0f50935 0x6c430e86939636 0x2fc48648a781ea 0x3144524973854a) (w 0x187463c898493f3 0x75258dc1b10666 0x30720f6c05703da 0x79c2a74c1d80c6))) (q (q (w 0x308e00c85910b1a 0x309c5684c458c22 0xecc1b88381105a 0xa0c22581d303da) (w 0x75403180130432 0x20dc3cb8019043a 0xe3c51e4ad18162 0x8740f681a911c6)) (q (w 0x31e605888370032 0x344e5688c45105a 0x9542d986c90e2d 0xd741ad82f70556) (w 0x9ac2c1873f02ba 0x238c517840f0a66 0x20b40968d131042 0x2c441b8ad1188a))))) (q (q (q (q (w 0x2b4414080190352 0x12841f88aba9a27 0x15042918521045e 0xee41b884290a8a) (w 0x7b43f3815d076e 0xe3c2d68533043a 0x28bc140873f11c6 0x20b400c81a9025a)) (q (w 0x2c441b8d13188a 0x28f4410422f95a2 0x20b4471838f045e 0x7b40d48ad1188a) (w 0x2c441b821d0032 0x11c406587b0845f 0x159c0ea85e5113a 0xee41b8838f00c6))) (q (q (w 0x6a42238c7918b6 0x20dc10e801903da 0xfc611788030162 0x20b4378c6f11845) (w 0xfc42bf857b0f2e 0xfc641080b1106e 0x184c3cb89210a9d 0x9ac2c8858d113a)) (q (w 0x227629d80190352 0x21143058c231a49 0x1bc43cb489d913a 0x2c441b889d0afe) (w 0xc7468f835c8de3 0x252c3cb83f104d6 0x15ec00c81a904d6 0x2c441b86f1105a)))) (q (q (q (w 0x8740f68b68913b 0x20b4471838f045e 0x6a405888370de2 0x79c44e87b1056a) (w 0x8420f3c01903d6 0xfc413581e70626 0x16cc329851e83cf 0xbdc364871717f6)) (q (w 0x56c1ae835b04aa 0x79c3cb81df02f6 0x200c13587e70b06 0x238c517840f045e) (w 0x1bc441683f10af6 0x640d480b1106e 0x2114376884883cf 0xd741ad83130666))) (q (q (w 0x79c420826b0b1a 0x8bc0aa8a00845f 0x2c410e82c103ae 0x125a117c01903d6) (w 0x4842f8899d028e 0x2c40f680fb0e9e 0x1f2400c81eb043a 0xfc60f38841045e)) (q (w 0x8740f68b69023d 0xfc41d481eb1356 0x27bc1ed80b1038a 0x210411787c90032) (w 0x8bc3e480f303ce 0x7ac0f388410c46 0x1b414141ed8032 0x74c10c82eb03aa))))))) (q (q (q (q (q (q (w 0x2c400c821d03da 0x175400cc1e71082 0x2114339858d0b1e 0x74e4b385d68163) (w 0xaa20f3c17f0545 0x231440141ed82ee 0x3d45068b828433 0x6a44a8421d82c2)) (q (w 0x15140c48540845f 0xf6e14682ca8313 0x159a1f8c9c50d15 0x9c40f246ed9196) (w 0xdd42a246f182f6 0xe4c47147e78302 0xcac332489d8366 0x232e1898646918b))) (q (q (w 0x1ad2490c37111c9 0x1b1a4a5c1bb0d7e 0xd5a4e2c335065e 0x29f441b4a0182ae) (w 0xaa40bc87d694fb 0x308e09b835695a3 0x6e2622c40f079d 0x163c6534c798d7a)) (q (w 0x208641080190b1a 0x329e67582270545 0x112c290815d0e7d 0x163c2eb88210852) (w 0x13ac689c0190b1a 0x278268ec8491042 0x177c2b24d1f84ea 0x34963058d249a5b)))) (q (q (q (w 0x208269bc15b0a45 0x163c57c4d3b877e 0x208257cc0190b1a 0xcac0b24d3f82b6) (w 0x3506072868482cb 0x2116422866b0cbd 0x21126a1c1b70a2d 0x138c68e858f0b26)) (q (w 0x9542b248459a26 0xcac69d4255849a 0x204c07d82e3057e 0xa145944d13908a) (w 0x47a594c2a303be 0xa9436a80bf00f2 0xb74142829b038a 0x47a36ac2e705b2))) (q (q (w 0x349433d4d1d81b2 0x642c6858f0baa 0x20b441085190162 0x1e5c68987b102fe) (w 0x14841f38ad6905b 0xd3c13a8b311606 0x20b41518b290bc6 0x3ec2c1884915e2)) (q (w 0x208419588451026 0x2a3c3cb8d130f62 0x2114409858f0b26 0x204c07d86d50656) (w 0xcac68987b1108a 0x163c2c98a8e8b07 0x21244c189728b27 0x204c07d85930dab))))) (q (q (q (q (w 0x57439f8155108a 0x1ec42c1882106ae 0xd1436a45939a26 0x5540ae873f0b26) (w 0x204c07d882106ae 0x160c68987b1108a 0x204c0f98d3a8b07 0x160e2c187c9108a)) (q (w 0xd5449f81db0545 0x443504593850e 0x34fc4c546d59996 0x20b641080db1006) (w 0x163c0d481b114f9 0x262c41048498b22 0x574486873e92e7 0x86253ec82102aa))) (q (q (w 0x29f428f89730976 0x204c3d8882d1042 0x211440980f5108a 0x86418e85828433) (w 0x14cc11481e08433 0x2be439f422982fe 0xcac69f835b04ea 0x160e3cb82e3057e)) (q (w 0xe7c2f38567106d 0x212424d82cb071e 0x86427188451026 0x1ec42c187c903e6) (w 0x7ce3cb88451026 0x25522c1c15d04ed 0x7cc3cbcb210bd2 0x1740a541f39042)))) (q (q (q (w 0x1f264de880280bb 0x138c422881303e6 0xe841d941f38432 0x34ac23a807106e2) (w 0x30144228813017e 0x7cc17685230852 0x7ce41084c502b6 0x20840f987970f61)) (q (w 0xcac0d4893e83e7 0x204c0f987c88f63 0x3d410c84e3108a 0x74a0f9c8451026) (w 0x16342c7815b098a 0x1a120e9c8210032 0x2f0423e4219819a 0x15c463284bb0756))) (q (q (w 0x10a439f815d0a46 0x16342c785d715f2 0x4b441b80190b22 0x20840f981d31006) (w 0x78a00cc0b11082 0x2c61cb804d00a6 0x4b61ae831f1389 0x606012818103c9)) (q (w 0xd520e9c50719b1 0x325a09ac35b026a 0x19b453941f3917a 0x163e1c9848e8b1b) (w 0xf3c1bc84a1168d 0x271467745918dba 0xd841bc8a4b0db6 0xdcc57a846c8e7f)))))) (q (q (q (q (q (w 0x83c36285ea8f93 0x16cc2b246c58b16 0x204e25285ea9007 0x1d6a410cc970915) (w 0x16c458f482d868a 0x1b0c41bc9c509e2 0x21164a185229083 0x33d2424c37308d9)) (q (w 0x6c453c8cbd0b0e 0xbf617e8290917b 0x7840f282470379 0x29f602981e092e7) (w 0x2a3e0c682070521 0x2bd632486250ca9 0x6340f182050379 0xd4a57cc973197e))) (q (q (w 0x81c102822d0672 0x2efa0c6ccbf031a 0x158432b420586c2 0x6bc66842078c52) (w 0x27441998b1b05a2 0xce6228848f081a 0x6c46908cbf03c1 0x18a63458cd10d5e)) (q (w 0x27460f08cbf03c5 0x2efa581c3eb177d 0xf942914b298052 0x4b6096835a968f) (w 0x31965788bc19662 0x1ed43d481d30f6d 0xc741544c978f3e 0x1cca66cc17f197f)))) (q (q (q (w 0xe4445c4d138042 0x34ae34582909a4b 0x344a604cc090e59 0xaa2689c017003a) (w 0x311269dc31b0306 0x271432c865b094a 0x1b9c5a54c458d16 0x17ac2998b4b872e)) (q (w 0x227c19a88a50156 0x1440428659199e 0x114425283c70916 0x271244fc37510a6) (w 0x4e403583550de2 0x1a545988c6502ae 0x2bc404283cf0da2 0x34fe17182be8273))) (q (q (w 0x22a26a2c17b03bd 0x5843e68d478cee 0x34fc3e04d499a7e 0x33bc19583331a92) (w 0x12ec0708139081e 0x1144245805107d6 0x351a09cc37510a6 0x1ea43da8d4982c2)) (q (w 0x11bc25d889f0272 0x265209cc45108e2 0x28ba44fc5c3068e 0x2af42d98b5303b6) (w 0x1f0452688269a97 0x28ac4958a749a9b 0x643e7878105c6 0xb6c0b88a3294eb))))) (q (q (q (q (w 0x28ce00c82e30526 0x29d26a7c4470761 0x19b46194a758cee 0x16d428389249867) (w 0x305e2838c169aa3 0x35564278d5382c2 0x4e423784bb1a92 0x2e1c4954d5788a2)) (q (w 0x2094316866b162a 0x12ec6ab8765104e 0x64228846f0272 0x1ea41c78d4e8273) (w 0x11c424583710272 0x10fc1d8413988a2 0x3566039871c9aaf 0x4436288bd19a1))) (q (q (w 0xf342c485eb0156 0xdd409c858b0792 0x11bc23883eb010a 0x214c228848b00a2) (w 0xe5c2af85ea8023 0x4e61e384a5199e 0x319457c815700d5 0x1a5409c8a4b0722)) (q (w 0x1b6c35986df0d62 0xde405586d70dba 0x1441f58085177e 0x38c5df46c58916) (w 0x1441f580850d8a 0x1b1642984510916 0x19b4632c62d174d 0x2d865b085769ab7)))) (q (q (q (w 0x1b040de81391a49 0x4e635f86b50d86 0xccc58d8bc30cb5 0x9c459886e70272) (w 0x7940f0824715e2 0x1b140018029005e 0x122c02883eb010a 0x292a09cc85308a2)) (q (w 0x6f61f583910982 0x18ac0c6820b1511 0x1ac2f5827502ae 0xe5c57c8535078e) (w 0x1b6c0558451037a 0x2140288bbf01c6 0x1b5c36f86b30da6 0xde436e86950d62))) (q (q (w 0xb8c16d418d87d6 0x1edc6ad87aa837b 0x21464e420b8f6a 0x82e10587a88c57) (w 0x1aec359c68d01cd 0x1304315839112e6 0x2c5c40e462b80a2 0x18ac0d88d4f104e)) (q (w 0xa401781e10352 0xdc4429818d0006 0x1144245838f07d6 0x24b45df41398272) (w 0x11c20c6cb290362 0x44228846f0272 0x19c463288428273 0x12ec57688470c57)))))))))) (q (q (q (q (q (w 0x207c415845108de 0x3112008c0110272 0x351436141398d1e 0x345438a8d4a8d8b) (w 0xeba369c26d0da2 0x150a1d7c70505f6 0xc0416585df03b6 0x2cc41a78351051a)) (q (w 0xd5417d85ea8603 0xb24163853d0d8e 0xc040f181e50356 0x39a0f1c6f10b2e) (w 0x2fec52586a50006 0xc0625e83eb010a 0x114423784c50021 0x1b7600c8a2c8023))) (q (q (w 0x33d2378c1cf0ae9 0x24b606484c10992 0x792516c025160d 0x24b2544c0250056) (w 0x214199865b081e 0x11442458051014e 0x1f3257ccaed10a6 0x1acc5984b0785c6)) (q (w 0x1440538a890d67 0x2bc457c8bc3914a 0x44053808515da 0x214c228848b00a2) (w 0x21406488a4988b 0x11442458051014e 0x16242f54c9d90a6 0x211c67b4cf58b16)))) (q (q (q (w 0x324345813b026e 0x58425d8c169a4b 0x5ec1c886ea982f 0x77c2f5892d0d86) (w 0xb14164870519ea 0x11441a9832d0662 0x1a3c260813b026e 0x29c064868b0d0a)) (q (w 0x207c67b44c180a2 0x4ec09b8d25182e 0x14405380c90d16 0x21442984510916) (w 0x1bae0088c45193a 0x144452492d853a 0x4d260bc0850916 0x2bb457883331662))) (q (q (w 0xb4053868b182e 0x144042892d08da 0x4442984510916 0xc6c154492d853a) (w 0xd2c4c14c4582f2 0xbc15382a903ca 0x3344fc4d258052 0x4e26a2c08513f3)) (q (w 0x11c462283eb1a4a 0x2cc418d8bf48273 0x3496342868b0d86 0x29c02880851785) (w 0xb46684bc395e2 0x2be432d846d081e 0x29c5e183331636 0x24b404280110f5e))))) (q (w 0x214c228848b00a2 0x103c31383ce925b 0xde2313c65b0cb2 0x5fc5df46598db6) (w 0x122c02880e31156 0x11bc23883eb10a6 0xaf988a2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,1491011),(5,9335178535360133824573),(6,441397847553171511),(7,17114521813),(8,31435539689726116253474836),(11,1053962173398220933),(12,235),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(24,62871669684270893737582734),(27,108314244595845),(28,66800826099900788803485832),(46,8191250673024153862279),(54,12349218951),(55,3173137230899041058820),(58,14899929286),(66,67),(67,114905475432540),(76,67102983767830900373586054),(88,98531291680769657035685929),(92,1098995421161300116),(103,1153061709118496990),(130,1117010915222388856),(146,1098998719897100436),(150,1819524075559976992),(154,4161142805),(156,95042366073918660532663837056264637277470116053925894),(158,8302025743298712887456),(159,69825498636355),(162,69823015346208),(169,3837161484502867968005),(178,1153061708312076351),(179,1153060607592603709),(180,1130525566690705558),(181,1765467134257324038),(182,127006881996969),(192,3837377657284981858309),(196,722988418740655753939327975428),(197,10773348923201055662084),(198,17282053281004062463399841271317151750),(206,1153061709319774415),(208,810742502202318980),(209,1026915284316102788),(210,1026919682362613892),(211,1026919682631049348),(220,10846928735012546469894),(221,10847144907794660253702),(222,824258249557852310),(225,959367887847751827),(232,819750800968704134),(233,140204712927415),(234,1035923583082487942),(235,1035927981531652230),(241,302341941022952954635913863569640141253538067542892552),(243,454896551270432809),(246,90713736257556),(248,1842030525804879918),(249,30830597092504843537399812),(251,16980582569),(252,6789194545579406164113),(258,3689691126247949647876),(259,4685936904520669290535),(260,824251651279978631),(261,8117378109641073623092),(264,6510051376),(267,76171329655755785862004884),(268,119989023840511190087385094),(270,8523409194030191804578),(272,855784546461073431),(276,262474724200294771623815618598),(279,752167665607172197),(283,14462468055461750177808),(284,5192923329947815094563755007525026),(295,30239925592079),(297,120960574922900),(298,468430992672546863),(304,113260906021007),(306,756685010942066728),(315,34087612186641),(328,14905230450026009223186),(341,468429893160902701),(346,846777897163456660),(347,8449455565305607004329),(351,855785096552554646),(382,14905252968024146075666),(384,17614299425298978765985462970919084038),(388,134706148204710),(390,118211594543254),(391,828755250236260497),(412,21103604038919223993065111063061741572),(414,9408893424920318804130),(420,1139534415213011140),(431,80273342496835),(435,216060880781411),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(443,2150158272584579369157601102675972),(444,1459221259950268420),(454,8412670174545702879364),(458,1468220762757849094),(459,1468229558850871302),(468,1035945575865442438),(471,1819523526945357872),(479,6510067772),(482,1053968221987332231),(485,125908377288852),(487,15053020595190753755202),(489,923326993851793540),(490,138553499295956),(491,932334193106534532),(493,34088820334630),(494,986377388634980484),(495,1148548762702717136),(496,119860593524899),(499,53332622811168),(504,1002768005627685544232784904196),(510,108313439215748),(512,17181909173),(524,77379554490082365961142422),(525,16980582583),(529,1139536614974202029),(553,140203236565207),(555,101167352135846),(563,981902380739747986),(569,17181712591),(571,2435051291319650533380),(574,120960574849172),(578,34088551882774),(585,569517405619501529370367164550),(595,52232909922324),(599,9003029042996780351666),(603,139105066508434),(608,1405088520426108599423983279877927377972682773),(621,959375034069352613),(624,6510329941),(634,311992929939422362203222278210),(651,3837386685925653004295),(666,222108194734179),(668,7933045790088750907454),(676,468429892825489444),(680,129757741613220),(683,77077212210583682084364422),(693,14430101639),(705,53330475032593),(710,1148557008301703358),(711,463918595878076423),(712,8275485591804860788177345702281220),(713,279256165937225769),(715,200118431744044),(724,9187550532427432124542),(728,1648378493358686257),(729,1648386740299874350),(738,1144045712428351662),(782,4685941425713019543593),(783,140204713124024),(787,1010197459362776192571587182654),(788,1159774876231773952154741563768845182663966724),(789,1148543814162153579),(794,140203706269883),(803,1153060608667254972),(805,3837386676579804168214),(812,1824012829767278596),(814,38387453524891684802445374),(820,13960265873),(830,1751936540138848260),(831,136905639665701),(832,1769950938648330244),(833,230282539526695494737429979142),(834,1787965337157812228),(835,1121526064957112516),(836,1751958533056086060),(837,1823994134176776196),(838,3318039),(839,1842008532686258180),(840,7748447747163028619411),(841,64985297399504620505980966),(842,3350793),(843,549493036112338997),(844,8301967182757513920662),(845,125908847091925),(847,1153061707440578750),(849,139104663568468),(850,3350807),(853,3219749),(854,3252517),(856,3350821),(857,262460819745354089285552324614),(859,3252519),(860,3285287),(862,3350823),(863,1769972931565568044),(864,14646976032994075500562),(865,1783483730447679532),(866,8032096677770187802019807749283878),(867,1819512527466643500),(868,1842030525603495980),(869,17181909221),(870,14352044320389790793794),(871,14499618272979467206722),(872,14942340130748496445506),(873,11510674733362377170723416136162595693002643283974),(874,212945636320753039272520499204),(876,3252549),(877,3318085),(878,626473526762809314453939830934),(879,3187015),(881,3252551),(882,3285319),(883,3318087),(885,257520545859436616736412434473),(886,144297005627753958997277645950011090026500),(887,14610298737421724516418),(888,1040455772025577607),(889,1837537925454839866),(890,32039854998555396720312336),(891,3318097),(895,9150404814658904178836),(896,125908511531156),(897,1769983931044282426),(898,1819523526945357882),(899,3285359),(904,80273342496875),(905,756685010740740136),(908,1026900988382969956),(909,954843394345042004),(910,138548264091780),(911,1143994578694602878),(912,963850593599782998),(913,819735405523927094),(914,1035908187637710950),(915,1008886589873487968),(916,140754602811568),(917,9445872477612233072813),(920,2150190453584401461496005454520324),(921,810728206269186100),(927,21103725760615455960891343508947173380),(931,140204444541154),(933,120960573808661),(935,136905573720233),(937,3557179428),(938,70730683699002957085638806),(940,3984965149811403989012),(941,140204712976574),(943,92919471194260),(945,4685909891720273322016),(947,114905475432480),(949,1040457422433869993),(951,9002961468658854166676),(952,15503909011),(954,123707407655048),(955,1153060607928934576),(957,1139531666433941652),(959,1153061709319749695),(964,3984965149812410720297),(971,6510256181),(977,3837377668281373466665),(984,105014568083509),(988,46733271162933),(989,15503990919),(996,3837377684775725842509),(1001,2150098844208105591415719610859524),(1003,2150098844208105591415721020260358),(1005,125908377272456),(1007,125909182619784),(1008,9335178535360133562461),(1009,604183654732200676539210301577),(1011,3837377684775725506565),(1012,1117012568181407864),(1013,15369773189),(1015,1116972980930379896),(1017,887309742778802308),(1019,77380587539282839121330345),(1025,906210193757602914019672703014),(1033,441403896880578610),(1040,98531217857769513719308294),(1046,140204712976567),(1051,67133437463521998369287479569699708972),(1056,549962109153704294039309749282246177964076),(1058,31435797989182994966487072),(1060,454914145604223053),(1064,463924093772251215),(1065,51682885672982),(1066,69825297276990),(1067,130857387319462),(1068,1153061708313116883),(1069,572017629976780822),(1070,51682885394454),(1071,9445881522748330311893),(1072,50583374045204),(1073,17114521810),(1074,10134519894),(1075,123709488226454),(1076,117112082702469),(1077,130304208306228),(1078,130306355789908),(1079,123707407384712),(1080,495453140528439366),(1081,120960574963893),(1082,51682885673030),(1083,101166412464276),(1084,9408979022453115945148),(1085,17181909205),(1086,123705125666952),(1087,9408979012007419617453),(1088,77380661348783180349800610),(1089,7932847631706153353351),(1090,134705678311574),(1091,1148519072331612310),(1092,1139544861513105604),(1093,1139544861513105621),(1094,1040455772025577641),(1095,140752589668497),(1096,127008023134358),(1097,136904298651829),(1098,1099002018432434381),(1099,9445881522748867313852),(1100,73752924434039987816964244),(1101,17114521735),(1102,4464575992130506661895),(1103,1153061709319823535),(1104,1148541614467235975),(1105,8412724170455587283040),(1106,2435213424755130548228),(1107,64984448745712030623129641),(1108,140752589652128),(1109,30240126828564),(1110,16712114228),(1111,140202162569366),(1112,1116974629257904180),(1113,1153060608197492924),(1114,139104663273524),(1115,1143996227424780340),(1116,262470492037476332793191841836),(1117,9408915966558156980386),(1118,140213118500505720982149428001397092171780),(1119,9002970478057333629075),(1120,968383332164452484),(1121,1121514517064499335),(1122,1153061708313116735),(1123,7010591510957722353799),(1124,77380587633871627382128813),(1125,1153060608667254845),(1126,963872030854643752),(1127,99515802632276),(1128,101708449873960),(1129,13758939272),(1130,1053947328648847525),(1131,101712006660136),(1132,1153060607593390268),(1133,14430126215),(1134,571988448998597585581366231172),(1135,7010591510958125162646),(1136,101166412488840),(1137,544992186539229222),(1138,47834460618772),(1139,15369674899),(1140,123709488152726),(1141,69825498669118),(1142,1153060608801546448),(1143,950360688727212182),(1144,9335052421375286984858),(1145,9445872500154973159629),(1146,828757450534731912),(1147,46733808001044),(1148,140754602959056),(1149,1040432680804884615),(1150,1144045712428294318),(1151,1153052360450875589),(1152,77379886544987041975279776),(1153,1153060606787821737),(1154,572010484828921878),(1155,9002857885867424759941),(1156,1143997327339405366),(1157,32989040254996),(1158,87970997764241),(1159,1121512867863625780),(1160,1121523314164293729),(1161,69822679760934),(1162,125909249728676),(1163,9003029041897000100018),(1164,13758922888),(1165,14295867528),(1166,45633759518740),(1167,105007051849766),(1168,108307734503444),(1169,53332153114677),(1170,1153061709319880926),(1171,262468981064678267941168398340),(1172,454892702778163205),(1173,9335106447525834768546),(1174,314468205591994818534587138089),(1175,8191322743814277611670),(1176,32989040255012),(1177,968375087236792486),(1178,572010484829143110),(1179,53332488618001),(1180,8412674664949647474820),(1181,9335151505515361181892),(1182,54429986775078),(1183,34088551882790),(1184,3837386693623106936873),(1185,468429892288651341),(1186,604185468120939107331091906708),(1187,9224471039422762541239),(1188,73753182891143736221933650),(1189,262474118076930293647676858374),(1190,5172593862300327173842513933123734),(1191,69822679785510),(1192,544996034964398118),(1193,50583239802933),(1194,53332018872373),(1195,8523224525001905701000),(1196,828762947488743560),(1197,9445804942310728138925),(1198,140753461969069),(1199,77380550686334786272362700),(1200,833265998501306502),(1201,1148555905367113890),(1202,14698602646),(1203,114905475416096),(1204,572010484829167686),(1205,38387896255756103330676780),(1206,8523422683936004055175),(1207,81919790981188),(1208,9002857885867559002276),(1209,727940178934492589958258294790),(1210,8634116660276118233255),(1211,105011884277870),(1212,67623992074260),(1213,17249017982),(1214,53332018757652),(1215,9002839869819446468756),(1216,1139536614974136484),(1217,69825297104947),(1218,572008833883758630),(1219,53332018872340),(1220,53332153114644),(1221,53332622876704),(1222,60151070112832410555760727),(1223,1148555359906676919),(1224,123707407655081),(1225,140203706245310),(1226,1153061709319880894),(1227,47834460635158),(1228,30240126844950),(1229,1031448573777313925),(1230,9482747984896851370134),(1231,17181909161),(1232,98410317651988),(1233,118211594076255),(1234,855785096552300595),(1235,9224471039422963835027),(1236,101165808402567),(1237,16711852216),(1238,101167351988359),(1239,9371900798748634554406),(1240,16980582644),(1241,16712106153),(1242,101165137272968),(1243,12349259921),(1244,16712106167),(1245,16711852201),(1246,122060220833942),(1247,1099002567986733211),(1248,32988100558865),(1249,17114767575),(1250,1819524075560099884),(1251,2039989),(1252,25994783133581884581265412),(1253,136901480038463),(1254,17181909175),(1255,140754199961781),(1256,722988418703555085364703068164),(1257,1098996520874180756),(1258,125908847075538),(1259,8449437548707872800916),(1260,10805035068),(1261,486445941139071012),(1262,631420148985217471730276384918),(1263,140753461944496),(1264,3557163040),(1265,7674638264415596716168),(1266,123708347285640),(1267,127008962560166),(1268,9408915964908889538722),(1269,1013428127752904902),(1270,127008694296791),(1271,16711983287),(1272,9002857885867424759829),(1273,73752887558569537844977832),(1274,896317493198864519),(1275,314470321470415540720478142508),(1276,25692108880252118103138310),(1277,1071983720276615343),(1278,69521167673649961752740008),(1279,569516195697485668369336287366),(1280,4161241105),(1281,9002839869819446362245),(1282,1153060607928934560),(1283,140752589545632),(1284,1153045214095081632),(1285,118209849516195),(1286,101165808402565),(1287,16711983288),(1288,16711950520),(1289,1040432681274720431),(1290,846777897163235461),(1291,1153060609606852796),(1292,117112082825397),(1293,1022420481855627428),(1294,1022418282630906004),(1295,118211795779765),(1296,1148541614467629206),(1297,8523224525002509566087),(1298,1031424932129947781),(1299,5192928278685214803058177340702882),(1300,5192928284428055190603983178080418),(1301,100617462079638),(1302,468396903785209861),(1303,495453140528439334),(1304,1148541614467727510),(1305,1148518522441531542),(1306,468430992873930790),(1307,9335151509363249086587),(1308,1071978770998018193),(1309,1153060608197230779),(1310,15101116552),(1311,69827176546359),(1312,134155788370125),(1313,130857387729094),(1314,9002970490149545255045),(1315,46734747664437),(1316,9445881505702812680354),(1317,262473514794756239832709087236),(1318,17114259637),(1319,77380587570812985120686244),(1320,77380661348778229326250146),(1321,959359089606967336),(1322,17282012711237326575327518455906025508),(1323,1153061708178972848),(1324,824247802385203332),(1325,7859141737249454235781),(1326,1139511323186765957),(1327,522466313918402277334697787524),(1328,8117526758669507674244),(1329,4949452701291341344346171952111714),(1330,6510067760),(1331,121502545199136),(1332,9003002017000365129797),(1333,69825297080375),(1334,3837386668332997222436),(1335,743151119899574340),(1336,382843355748802580),(1337,1153061709319749822),(1338,42208120880369470946182497397355036726),(1339,752191854459879465),(1340,495452590638030889),(1341,15053034108739421585474),(1342,3837242545447534395399),(1343,34088551628819),(1344,810740302977540228),(1345,53332421550148),(1346,69825498669088),(1347,572010485097603104),(1348,468400752277233669),(1349,1153061709319692478),(1350,77078171589914098054824056),(1351,8194816467083355486296141260275716),(1352,9445872510600199241915),(1353,122060220809351),(1354,3837386691973973729321),(1355,3837386693623241170985),(1356,130857387704527),(1357,995412629597102216),(1358,77380587633871627382005948),(1359,139102516822221),(1360,9335169512216416673912),(1361,69822679752751),(1362,1144034165945630846),(1363,121501739794452),(1364,13289160849),(1365,125906229469331),(1366,14899929223),(1367,1098999269653364757),(1368,17114603728),(1369,118211393142934),(1370,69827176046639),(1371,2072825),(1372,8523702334),(1373,4021795574921199894572),(1374,4021795574921199894577),(1375,3984965149810598518789),(1376,127008492937429),(1377,200118431744049),(1378,3099395315889445421062),(1379,140204713033950),(1380,140204712976606),(1381,1153061709319749815),(1382,58830852235300),(1383,140204712902846),(1384,262463237818372264576912883718),(1385,30239858483222),(1386,16711852213),(1387,1824002384541089808),(1388,468430992672219143),(1389,468430992873758767),(1390,486445941273698340),(1391,94294077202159563629329497809289752055072775804600324),(1392,3837386691975785865248),(1393,138553432137854),(1394,1153061707843240112),(1395,486445941273698372),(1396,77380587498732848476881044),(1397,4021732513529488326700),(1398,8523702366),(1399,69825297104955),(1400,8523595835),(1401,3431436709216217350150),(1402,626471413061253009550160543838),(1403,16443154516),(1404,1906761930002201560774593006960644),(1405,130857387704535),(1406,140203236540631),(1407,468430992873545735),(1408,140204712845502),(1409,30226576895548098724544516),(1410,108312969494662),(1411,138550881722422),(1412,1026940575633997924),(1413,414377900465856589),(1414,1148555359436914878),(1415,127008023158934),(1416,4161183776),(1417,1148557009576755388),(1418,1148557007965880501),(1419,140203236311206),(1420,968378385771675814),(1421,4685941425714160394281),(1422,58830852235332),(1423,69826370846779),(1424,5704687666),(1425,47834460618805),(1426,67623992123424),(1427,9408979016955356160162),(1428,30225949706249592599814150),(1429,70730204196258027511496836),(1430,1837529677708247086),(1431,140203236540582),(1432,1819512527466668073),(1433,69822209974304),(1434,127008761110703),(1435,140204712566957),(1436,981902380337037398),(1437,1148548762098712766),(1438,118211594346631),(1439,77078356106898277798420642),(1440,4161232928),(1441,752191854459822088),(1442,2576128491365168170659189658861612),(1443,436899746557763616),(1444,468430992873914404),(1445,4095636594411230838790),(1446,463926292258414633),(1447,127008023117960),(1448,136354073288824),(1449,544994935452770340),(1450,9482765981703577469109),(1451,633901773896631307477961785506),(1452,8634058124478226407589),(1453,1148554809681100897),(1454,122408425186410819356295234),(1455,1004420928631717972),(1456,8523287566048020906046),(1457,1153051260939018415),(1458,463926291654434857),(1459,1148536114828992690),(1460,1026937276561793160),(1461,436895898266763281),(1462,1098981675520925859),(1463,8523395679381877997718),(1464,114362967720069),(1465,127008492937366),(1466,1026937276561686660),(1467,5132053807939250390002940544860292),(1468,8523413684433464918150),(1469,13960265861),(1470,10067542161),(1471,936857587298787463),(1472,122060220588167),(1473,8523395679379461947524),(1474,1153061709319676109),(1475,140754603163823),(1476,17114800372),(1477,604181540181999570305777287332),(1478,13959757895),(1479,122060489285782),(1480,1468220762757849127),(1481,56628540227631),(1482,463901001544548359),(1483,468430992672694351),(1484,140202431144134),(1485,140203236540614),(1486,1035953266741813289),(1487,515044718053547161498277707908),(1488,101167217770629),(1489,9335178535360133865692),(1490,544991084745760809),(1491,1153060609606852828),(1492,15101255890),(1493,1153047412648550576),(1494,1067410293204492356),(1495,122060220809399),(1496,16980582584),(1497,17114800312),(1498,950348591616041092),(1499,101165808287879),(1500,55617266180320333357170728),(1501,127006747459719),(1502,101165808386183),(1503,30225949706249592599789572),(1504,14905541226988002680864),(1506,7859159753297432559764),(1507,1099004218327867565),(1508,1121527164602957921),(1509,136901480038575),(1510,1099008066954502308),(1511,118211795796118),(1512,8117526753722108256404),(1513,1121527164602982497),(1514,123707407384724),(1515,1099004217925476562),(1516,9445872506202488479932),(1517,140752589668512),(1518,8486529173794392449040),(1519,9224471042172816867506),(1520,17114833071),(1521,463901001544704022),(1522,454893802491289620),(1523,1099008066820137156),(1524,5704704053),(1525,140752589668572),(1526,6510329948),(1527,69825498636373),(1528,1153061707239112879),(1529,77380661294717441678770326),(1530,69823015346224),(1531,1067452079008948356),(1532,8634116682269236576424),(1533,123314344747336099095494722),(1534,101166412464278),(1535,3557179412),(1536,3691421716),(1537,9445804952206936891567),(1538,101166412382356),(1539,1139536614907412668),(1540,626465670147101001601880850448),(1541,139103322226908),(1542,73752887540551840397705364),(1543,1153061708313141438),(1544,8449559153044570308740),(1545,140203236540623),(1546,140754602811582),(1547,28412966863737468869558276),(1548,9002857885317668872340),(1549,1139544861513105572),(1550,118211594215559),(1551,69822679785494),(1552,16711950517),(1553,51131451932693),(1554,81917643235378),(1555,4464575992129231691817),(1556,13893140616),(1557,139102651064525),(1558,118211258417287),(1559,1153061707238989887),(1560,125908847075509),(1561,140204712927452),(1562,118209647952019),(1563,13960249513),(1564,1099005318040944804),(1565,1013430876397756576),(1566,77380661366800326631866544),(1567,114362498449541),(1568,130857387614374),(1569,1076486769141743812),(1570,29140078370836),(1571,1148557009174143198),(1572,981901280825409620),(1573,8634116683918504018088),(1574,1153060606787821713),(1575,633901773896676370955582980116),(1576,81917643251765),(1577,125908511531215),(1578,1153051260871901359),(1579,14966071388),(1580,6509994032),(1581,15101100168),(1582,12818587708),(1583,127007553347720),(1584,140204712960220),(1585,12818587696),(1586,1153061709319807196),(1587,123707407540374),(1588,752158319288533062),(1589,1148519072331612326),(1590,16711950519),(1591,8523224525002509721750),(1592,15101100201),(1593,17614360195764021198591594200123359236),(1594,959367887847833764),(1595,16711852215),(1596,15089679871965743341574),(1597,1040432680737775752),(1598,3837386668333064380454),(1599,73753182891143742128226472),(1600,828758550046343304),(1601,1153060607593193645),(1602,727940178971584252433408524294),(1603,828762948562657415),(1604,119859586490514),(1605,1053966022494265479),(1606,633902378470239620021729198242),(1607,138550747504766),(1608,5192923331761572821935160869372066),(1609,828750302433935505),(1610,391858251249369095),(1611,810717208602132532),(1612,828744804741554312),(1613,572017632325853246),(1614,423386199433330709),(1615,118211594469559),(1616,101166882300068),(1617,828762948495548566),(1618,138546921259060),(1619,2028404386586195586889184733970438),(1620,1067410293070250020),(1621,127008962699430),(1622,626473226745202394264494555204),(1623,999917328870719671),(1624,828762948092854407),(1625,1144032512986611838),(1626,9371702663459204046949),(1627,116560313360519),(1628,311992929976338370547801489474),(1629,76771438557433324471173196),(1630,47832447107091),(1631,3557064724),(1632,14315123789751604518916),(1633,968375087102427283),(1634,9408965504507206680751),(1635,123155436830816),(1636,13429698115552707969092),(1637,10256777048639016419346),(1638,122060220211335),(1639,69826371084375),(1640,30830486412040401280090116),(1641,68010268644528307246350356),(1642,2576128491667288936085707345477676),(1643,8634089656273022886021),(1644,55528894308372),(1645,141303956013140),(1646,252559716987521837668862312452),(1647,8486529194685113376822),(1648,138550881624118),(1649,262463237744553761983627837444),(1650,2150158271677774314969489413120046),(1651,17614238570641620622588732232777973792),(1652,130855843766437),(1653,2028404386586195586886435954900998),(1654,262460819745340580137078677510),(1655,572017631654699070),(1656,1008926177124515936),(1657,140754468847821),(1658,7181320242),(1659,14905446626106859135008),(1660,4058752127205888016406),(1661,122060220588179),(1662,1153060608197394608),(1663,454892702778335252),(1664,828759099802173573),(1665,14161494171),(1666,122060220833975),(1667,9002857885317668872356),(1668,1040455773166313607),(1669,119687567288493311217205314),(1670,14765695109),(1671,7859137233649826865285),(1672,101165808386071),(1673,8634058124478226268212),(1674,262474119257666047147430658054),(1675,101165808377992),(1676,463904850171043881),(1677,17614096576439607659654618920056406020),(1678,959367885767114885),(1679,29139809861649),(1680,3837386668332997222408),(1681,959367886438203525),(1682,172881056005563541084963209872382269374468),(1683,423386199232012307),(1684,121502545084448),(1685,163425616602537183589726994436),(1686,554003234286264358),(1687,1157533969040154760),(1688,4161142801),(1689,104465886945446),(1690,968375087236645000),(1691,6510313552),(1692,299612623073587295913683378214),(1693,55528894341140),(1694,7342691439533838475398),(1695,104465887043734),(1696,119989097627488584571437060),(1697,468430991934283783),(1698,3136189716049103593478),(1699,139103322210464),(1700,16980386012),(1702,1008905830789808182),(1703,15101116612),(1704,1153061709319823585),(1705,17114603740),(1706,138553566396542),(1707,13758939332),(1708,138548264116356),(1709,1148557008570163420)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749552,get4 s2749552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc44a781ab1a49 0x11442458051010a 0x3140668aed10a6 0x5f457c4bc3925a) (w 0x2144524af99156 0x305a6a5c0511a4b 0xa2c60bc85308a2 0x11c40bf8375054e)) (q (w 0xa2c5904d5d88a2 0x305e0be8c171abf 0x4e6153828b0271 0x1440428aed182e) (w 0x114423788530916 0x358602889f8982f 0x122c60b8d63810a 0x2be260bc85308a2))) (q (q (w 0x2144968c171786 0x101c1f2842e925b 0x1be4236851d02b2 0x21434784c51316) (w 0x29c228848b00a2 0x1c542d846f990a6 0x130c32d840f0da2 0x11b454182c90362)) (q (w 0xb40158a8903c2 0x4464e86f9004a 0x11442458853010a 0x292a012c92d15da) (w 0x2bb468a46f990a2 0x1cfa5e1c4c3097a 0x5e437c8bc3081e 0x122c028808502fa)))) (q (q (q (w 0x130c25e847110a6 0x2bb4228846f1aba 0x2bb4042846f0272 0x214c228848b00a2) (w 0x122c028808513f2 0x334209cc85308a2 0xccc68c865b081e 0x4e40718af9019a)) (q (w 0x122c0288085004a 0x96496885308a2 0x20ca09cc5b51485 0x1be63e1881b03a6) (w 0x144042817d1149 0xa435981e48e7f 0x1cfc15382891a96 0x1144245847100a2))) (q (q (w 0x1b641bc46b390a6 0x14d42f546d98d86 0x1ace6af86b28e7f 0x211c3ac862b1055) (w 0x12ec3598585103e 0x94228801108de 0x1ace2cc85508c57 0x18aa496c0a71a49)) (q (w 0x6ac361462b993a 0x2c0c23849f983be 0x6c46394af988de 0x129417d86f29607) (w 0x182c31f855485f7 0x3340be88aa894b 0x11445f28af89787 0x2cc44fc4c179786))))) (q (q (q (q (w 0xa1c151831b062a 0x2140658c1693f3 0x220260bc0e501c6 0x20cc3b488290a0e) (w 0x13042364c738032 0x11dc0ab8140993b 0xef41e08629024e 0x1144260846d177e)) (q (w 0x39407186850d4e 0x4c41a94127810a 0x55c2f182c50956 0x2df43a141319606) (w 0x16cc53c414181c2 0xd4e347871719a2 0xbfe16582ff0bd5 0x12ae6688adb06a5))) (q (q (w 0x1b0c1f7822d024d 0xcb45df81df19ea 0x11b416482c50662 0x1a1422884c1026a) (w 0x122c04280e501c6 0x2efa093c85308a2 0x1bac314846d077a 0x38c042827508ee)) (q (w 0x305c008812701ca 0x18ac42984510916 0x5ec0984127804a 0x22f40ef858708ee) (w 0x33440d88a791a42 0x11ac04280e301ca 0x11442458c170022 0x49c1b9862b10a6)))) (q (q (q (w 0xb160bd86c28263 0xb24198832d0d89 0x4c41e483ef826a 0x305c00881270d0a) (w 0x18ac42980e301ca 0x305c0088c9d010a 0x214c228848b004a 0x78a098c0850c56)) (q (w 0xcb418b8357025e 0x1a2c13a8b3108ee 0xf24042868f0e1a 0x4409383730956) (w 0x11442458025182e 0x18ac42980e301ca 0x33da012c131010a 0x11b458e813b026e))) (q (q (w 0x44093868b004a 0x38c0728451182e 0x324042862b10a6 0x18ac4298c170022) (w 0x2efc59481528023 0x49e28683e0804b 0x1edc3d58c610f69 0x2fb42628010825f)) (q (w 0x318437c40118022 0x354c41241318976 0x2cc2098c4bb0262 0x4c423741378512) (w 0x19ac565413188a2 0x78e63087c302a7 0x5f40128137054d 0x1b4452580030002)))))) (q (q (q (q (q (w 0x13a40f18843004b 0x129c27180850262 0x11c423783eb0976 0x7b4527413188a2) (w 0x301c33b81e38626 0x78c45944778b32 0x13a401241e38b32 0x213c4198477104e)) (q (w 0xfac1b88131108e 0x11bc23884a70976 0x22ea012c08508a2 0x8ec52489250606) (w 0x18b450b86b302de 0x92098c66b0032 0x1f02012c0110196 0x5845ed44ab9596))) (q (q (w 0x18a60268a7c8983 0x123c027804903c1 0x32c66c46298c52 0xd52012c0250c57) (w 0x271418e8b21026e 0x11dc42141378da2 0xfac09b881f1056 0x11c462284bb06e2)) (q (w 0x19dc5ed413788de 0x32c09b447782c2 0x4427584ef09e2 0x4de2288085004a) (w 0x1a3c1e785491091 0x2b3431480cd018a 0x13c409b817f19b2 0x214228802509de)))) (q (q (q (w 0x12ac41340258022 0xee01d8a80826f 0x2be4056c0e30159 0xa9464a8bc30266) (w 0x32c228846f050e 0x1982255c025010a 0x1a144fc45498b6a 0x5fc45580c50d16)) (q (w 0x2f0c67a8c950956 0x2142288025050e 0x12ae29b8b2e804b 0x123a353c1b10ad1) (w 0x1a7407384f3040e 0x1aec4b986cf0df6 0x81e0f080850da2 0xbe4103851b06ad))) (q (q (w 0xbc014829105fa 0x1b3436b83790006 0xfac25380850da2 0x81e228846f08e2) (w 0xbc01486b912e5 0x2ac07388a50d42 0x1034208848f0ac6 0x11c42f38085040e)) (q (w 0x1abc547420788a2 0x2400086290cb2 0x11bc23883eb040e 0x3dc393420788a2) (w 0x9410380108523 0x190407986dc840f 0x301c2cc8677064a 0x207c171860f0ee6))))) (q (q (q (q (w 0x114423784bb098a 0x211a17cc8430f8e 0xbe44154659967e 0x81e10380250f5e) (w 0x1b7217cc3eb1971 0x2e9c3c087cf05c6 0x209a350cc651906 0x1a8435cc66b0cee)) (q (w 0x325c65280e10df2 0x21417c840d091e 0x19dc3d442f98976 0x9d40ab812c8d43) (w 0x15844e28b1e825b 0x78424782711662 0xa4073897303ca 0x292c35d8003005e))) (q (q (w 0x13c436886cf0d3a 0x33d4012808505f2 0xfac00884a7040e 0xbe6228846f08e2) (w 0x27441bc86db0d5d 0x10342478049009e 0x452586af8002 0x129c1f582f90d8b)) (q (w 0x114467a846f08e2 0x81c0128011010a 0x19643e342079312 0x2f6a17cc0190ee6) (w 0x1ea40b084e30d42 0x1b6e0428a4a8cb3 0x5dc31446eb805a 0xb8c0548d2b13ae)))) (q (q (q (w 0x2141078cf51056 0x17d42a6470d817e 0x229627184c09093 0x1d9417180f31289) (w 0x183c05f88a51177 0x13043e048a58032 0x2f52260c4e3114a 0x19dc45d48a581e6)) (q (w 0x22ee00c860f017e 0x22ec4b9c6770f81 0x2292260c6590982 0x1ed43e68825160e) (w 0x4405f84c10cb3 0x1e7a260c207004a 0x13ac27187b702a6 0x1bac1f28d369177))) (q (q (w 0x13a4228870d0dd7 0x1c36016846b09ca 0x11ac38687c70dd5 0x11b2386c4e509d2) (w 0x114438689d7898a 0x13042758ca51176 0x81e0128011040e 0x1306368812d1811)) (q (w 0x138c0b0820b09e2 0x129c3d787a90976 0x1144237847107d6 0x194632885ea8e1b) (w 0x31ca386c0850e19 0x19143208243174e 0x206a45dc60f0c5a 0x18b433588bb174e))))))) (q (q (q (q (q (q (w 0x20f429b88889177 0x1a9c30788bb1066 0x207a4fcc40d0822 0x32ec65c882b1ab6) (w 0x38c53f49f993f2 0x9c441b8b3094fb 0x1a3c017802903ca 0x1b1436883cf0e2a)) (q (w 0x29f455c871589e2 0xdc44fc83331636 0xa3c3288a7c906f 0xbc01481e08ca3) (w 0x1c32014ccbd0d1e 0xfac25d84a7106e 0x214228846f08e2 0x20de6aa88248e1b))) (q (q (w 0x6c429a86510e29 0x13c436883cf0052 0x1c3442186c5106e 0x11c425384bb07d6) (w 0x1946042845108de 0x6bc386c04d13a1 0x16445df86b10e2b 0x30c01687af010a)) (q (w 0xb1c39f49f98ca2 0x19c35489d10362 0x39408c867d0d16 0x12a44fc848f01c2) (w 0x2fc04284510782 0x1ea40b080c3005a 0x1c3424744a98ca2 0x1aac34080e5035e)))) (q (q (q (w 0x1bec25484f28d57 0x194401680c30d56 0x344a254c451010a 0x135426684a9080a) (w 0x12a600c87a90416 0x1ec2d3c5a70341 0x14dc091854d0aa6 0xdc42548b1b0f5a)) (q (w 0xb0417a8651017e 0x5843d5860b0c2e 0x943d48011040e 0x1c362d585768953) (w 0x1224168885b0352 0x123a39fc333071e 0x2c6c3d6873f1a22 0x12a423684bb0416))) (q (q (w 0x185c3d482f502c2 0x194405f82c108a2 0x82e0088025040e 0x1b7c254c1b1072d) (w 0x1ac436b87150052 0xf041e6859106f2 0x19921e6c02d010a 0x159c2d585e7123e)) (q (w 0x2efa2c8c1b10d4e 0xf3424780a701ca 0x4404284510782 0x123a1e0c02d004a) (w 0x240718cbd0952 0x1bec37e86ab0dca 0x21422883c109e6 0xf0601680250022))))) (q (q (q (q (w 0x1abc24780a7177d 0xb41e083bd081a 0xf06328808508a2 0xf360088025040e) (w 0xb442f383311005 0x32ea254c1b1059e 0x1c1c25488bb0992 0x103424484f30dfa)) (q (w 0x1aaa254c4a10976 0x128427986fb0192 0x11b4254848f014e 0x13ce3288451010a) (w 0x1a9c45d8d49104d 0x12ec25484f30822 0x81c22883cd08da 0x82e1058011004a))) (q (q (w 0xce61998a7d0671 0x16c4420858b0cad 0x1a2c09a826d04e2 0x1c3c19c80e50d0a) (w 0x214228802d0d56 0x2c6c1998a7d09e2 0x4ee09d8c22879b 0x114419983cd08da)) (q (w 0x81c1e083cd8ca2 0x20da1e0c011004a 0xf0423684a98976 0x81c22883cd0416) (w 0x1532105c011004a 0x21ac30583c18a6e 0x88a1e6c7ab0f5a 0x6448042238032)))) (q (q (q (w 0x16c600c875489e7 0x257a328c0191289 0x6444046af8032 0x1b7e00c88d48d63) (w 0x24aa19ec0190679 0x6452846e58032 0x1bf600c8a288df7 0x5a383c01913b9)) (q (w 0x6411c40178032 0x7600c801c8473 0x2cfa010c0190041 0x6459347158032) (w 0x1d5600c8b568e7f 0x289a401c0191655 0x641e248378032 0x210600c8c90878b))) (q (q (w 0x3232435c01917f1 0x6462548818032 0x235600c8c8a9177 0x2d62480c01919ad) (w 0x644ba492b8032 0x6600c894c928b 0xbfa4a6c1d90415 0x2d1c1e742ff851a)) (q (w 0xb4042868f02b6 0x148c1a780b092bf 0x1b1424782d107ca 0x1b844af80e5035e) (w 0x21401284510d56 0x4427284e9040e 0xd3e016846b129a 0x5ac1b387030bd5)))))) (q (q (q (q (q (w 0x2a453e848f065a 0x11441a7800901c6 0x139427584e9040e 0x20d20b5c011129a) (w 0x17aa1a7c8471592 0x2cc4382835b0586 0x5ac4eb400d801a 0x2534275834f08a2)) (q (w 0xa20b5c01109c6 0x1b1429a8cf7001a 0x146c2618bfb0da2 0xd3c0b5846f08e2) (w 0x138c042802508a2 0x139427584e9040e 0x2efa006c94d0022 0x56c236852307ca))) (q (q (w 0x5ae0428a2d098a 0x11bc23884c30319 0x6c465e851702d6 0x1144103894d001a) (w 0x3b4148400d810a 0x6361cb848e82d7 0x2f6a103c0eb0e39 0x35343d442918ce2)) (q (w 0xd9e00b87328587 0x145e27284e90dd5 0x257a355c3310d8d 0x11b41f280c30d8a) (w 0x56c262852308de 0x210c042802508a2 0x82c00884e509d2 0x32e2006c00d03b2)))) (q (q (q (w 0xa443e7420b810a 0x38c45e818c8523 0x924363418d8012 0xa34168817b0162) (w 0x6bc314889d091e 0x63434280e5192a 0x139468586d10dc6 0x1f9c45e40b189d2)) (q (w 0x14cc5a6889d0f92 0x636006808508a2 0x17aa005c00b06b9 0x1b4c68a8533075e) (w 0x24b44af848f0152 0x2c92054c0850da2 0x2d021d7c705062e 0xebc2f586c105fa))) (q (q (w 0x24314853d02b6 0xdcc68586d10152 0x1144237846d06ea 0x13a40068085004a) (w 0x131400884e509d6 0xdd41b980b08013 0x214008845108da 0x2c2054c009001a)) (q (w 0x214008845106ea 0x2a42618009001a 0x6045618abe85fb 0x1c2c17e84710162) (w 0x2405484c30da2 0x4422884e909ca 0x3292004c00d010a 0x19b45f540a9804a))))) (q (q (q (q (w 0xb8c0798c0c8163 0xbf63e781818526 0xebe00b80210e45 0x58447c8a0711aa) (w 0xaec0b786fc8d83 0x1b0414982e30572 0x19b405884cd09aa 0x9430782c305fa)) (q (w 0x2429d801109c6 0x34228846f017e 0x240128c970152 0x4640af873885fb) (w 0xb8c07987e3025a 0x183c0ec87c10526 0x11244b9852c8d83 0x138c0b0812d0e5e))) (q (q (w 0x11b41b984f10da2 0xbf432c808509de 0x34228846f017e 0x60400880250012) (w 0x1b4429d860f0d82 0x13bc236837309e2 0x2fc17e8659010a 0x24006845108de)) (q (w 0x1cb2224c011004a 0x1e7c0798b7d025a 0x13bc27886d10892 0x11b405f837305fa) (w 0x94008845108de 0xa4217ec00d010a 0x28ca148c4e302c2 0x123c0708a7510fe)))) (q (q (q (w 0x112629d81d9081a 0x128404284c91971 0x6f408585288d8b 0x20dc0b781710576) (w 0xa4c307866d10fe 0x1124362410b85c6 0x114405482c30522 0x2417e84bb001a)) (q (w 0x9464b80250022 0x1fc43740a98012 0x1324368812d0e86 0x1f344128b0701e6) (w 0x2404280250f6a 0x4427882fd0942 0x168432441bd8152 0xcec25b86e50446))) (q (q (w 0x2340a8814b0682 0x35c39c872702be 0x1b44360812d01a2 0x1f043b280f30992) (w 0x2562096c60f0976 0xa4617182930fc6 0x138c0428d490259 0x12ec004800d0a76)) (q (w 0x4427882fd0942 0x1302096c1bd0152 0x4b43d481610992 0x128405484f1037a) (w 0x21401282fd0976 0x2a6004801109c6 0x11b41b980090415 0x44206800d08a2)))))))) (q (q (q (q (q (q (q (w 0x6f6010871c825b 0x10f421888d5002e 0x4b424f8ab10417 0x4b60048825109e) (w 0x504342827507dd 0x4b424780e301ca 0x11bc23680bf06ea 0x2a4006808508a2)) (q (w 0x1ac2096c0090952 0x20740a0c66b166e 0x2a400884e3031a 0x943d48765025a) (w 0x164217ec009104e 0x2074122889d06a6 0x2c541a9c6b10dca 0x1d94042866b166e))) (q (q (w 0xd4c44b43ef904e 0x13641ff866b166e 0xf1c24f80c307de 0x1ea4413860f05fa) (w 0x21401284690eca 0x2a4004801109c6 0x11b41ba846f025a 0x1c9217ec00d08a2)) (q (w 0xd4e00b8021003a 0x4b400884e308ed 0x231469c42fd85fa 0xf1e53c81b10b56) (w 0x5021f7c66d0a51 0x2074413876509c6 0x940048d490f52 0xbf425d84a1031a)))) (q (q (q (w 0x2600880a9025a 0xdd41b98d1b0671 0x13c4277800d010a 0x241998a7d0022) (w 0x4ec238412d8152 0x24199812d08da 0xbe2004c4510152 0x44271834f14f2)) (q (w 0x943d78587001a 0x1f1a054c0091086 0x11bc05f8291147e 0x183c2c3858b0a76) (w 0x351a096c81f02c2 0x207c0b0812d0976 0x1ebc42180a909d6 0x44012800d0012))) (q (q (w 0x3252004c45103b2 0x46002800d850e 0x96010801d06cd 0x64c054c59d0a9d) (w 0x661a28018825b 0x155c0a8414181e6 0x3cc1a28887061e 0x84389418d8412)) (q (w 0xa4646a8209802e 0x2fc217ccb870df5 0xce637282fd868e 0xbe63168b3705f1) (w 0x1bea1a7c3470445 0x112615a818f17c2 0x2b4a008c4510021 0x29f41ad868501ca))))) (q (q (q (q (w 0x9cc37a44a98662 0x29c072895e896f 0x20c1da838f091e 0xdc4228879b0f9a) (w 0x155e56c8c848983 0x242148a4d0981 0x11b443084e509d2 0x1ed2260cd3708a2)) (q (w 0x1e6a260c4c10f2e 0x130442746b185da 0x1b060b088768983 0x2092362c0090f36) (w 0x1304004879b0d82 0x243588861017e 0x5c00e81bc8983 0xc5418d86c6837b))) (q (q (w 0x1b4e06587b48d63 0x130622884c108de 0x28f2371ca4d0f39 0x89c52a46eb8106) (w 0xa3445c82ab06ba 0x12a44af8c950bce 0x243c2815b0186 0x13942748861005a)) (q (w 0x114423683731a16 0xe3c1da46fb810a 0x20c470873e8dfb 0x29541ae470385da) (w 0xae415d831302ee 0x325414285e7051a 0x56c06184a912be 0xb405f84c10c1e)))) (q (q (q (w 0x342c27284e910c2 0x214228846d06e6 0x12a438187ce8953 0x130427186fb05da) (w 0x114428b846c8953 0xa42254c4a910c2 0x13540b088f9140e 0x19b40588291899a)) (q (w 0x138c004879d0f1e 0x209a28bc4a90982 0x5bc15d46fb98ce 0x1b04413470382e6) (w 0x2fc381873e8e0b 0xbe2385c60f05da 0x1c1241bc60f0e06 0x130427180bf0e16))) (q (q (w 0x218428b82ed0952 0x145e1a38bf28953 0x1b8c0df83411a65 0x2fc15c87030dca) (w 0xa4c307800910c2 0x12a626084a905c6 0x1e7a371c3471989 0x1bf424747058f2e)) (q (w 0x148c04180e50852 0x56c061878312be 0x241b983cf0022 0x11bc2368371000e) (w 0x139427484510952 0x443cb87aa8023 0x138c09884a90e0a 0x114423683710982)))))) (q (q (q (q (q (w 0x3ac07883668023 0x14a43af8a05099a 0x1ea43368161140e 0x2406584e30f06) (w 0x12a423780bf0982 0x1eda008c01108a2 0x1bf623783678196 0x4600884510952)) (q (w 0x130400884e302a5 0x4622884a90dfa 0xce633583391629 0x21ba254c4c50021) (w 0xce441244c180e2 0x1b92382c4e30eca 0xce43cd45178a2e 0x1c0c28b470b8e92))) (q (q (w 0x1b14307866d10f2 0x123c070870b05da 0x242718451081a 0x1306260871c8a2f) (w 0x123c070870b05da 0x34400484e3081a 0xfbc228851701ae 0x132465c870502c2)) (q (w 0x4425084bb09c6 0x207228bc0070952 0xb5c0d481c70ad2 0x32e41a2840d0822) (w 0x4425084c90fb2 0x1e3c28b82e30526 0x3292362c4a90012 0x4425d86c50216)))) (q (q (q (w 0x42e28b82c109c6 0x145e08584a90f51 0x145a362c4a11971 0x12ec27187b50162) (w 0x231a058c10b0022 0x9f4111410b81ee 0x1c160fe851784f2 0x2094271866b026d)) (q (w 0xa9418a8ade826f 0xdd429986850516 0x12a409b487988e2 0x62a09bc0b117d2) (w 0x2fc3af487f8d52 0xfbe1f787cc917b 0x63444380bf1341 0x58409b418d81e6))) (q (q (w 0x1e6c0e98784918b 0xb9c0c648c78012 0x231418e88c707de 0x2c400884bb09c6) (w 0x14f40c54137826e 0x19f437986a90bd6 0x4cc19080ad0d1e 0xa94238802f0632)) (q (w 0xa1c00380cb1156 0x2c409b82c1001a 0x44250800908a2 0x184c0cb8d068163) (w 0xd0419d8222826f 0x12a43fa86c4831b 0xc6605880110992 0x4dc69983410dc9))))) (q (q (q (q (w 0x21c42b488330352 0x20f420684110f02 0xb9c52e890918de 0x1f3c004879d0526) (w 0xc86058884f0632 0x179c56c8c6f1079 0x291c5908683050a 0x103424780e1063a)) (q (w 0xb9c19087b70632 0x1e7400884510f9e 0x4605887f50012 0x103424780e10df5) (w 0x1e7422882ed0632 0xc6625480b10012 0x4418c8be90f6d 0xbec2f540118162))) (q (q (w 0x21c2058c68f0a7a 0x97437242fb8b56 0x33cc32185dd0633 0xc86307859f087e) (w 0x1b9428b85bd0bb1 0x190432183f50646 0xfbe307862d0b3e 0xa9c15289290161)) (q (w 0x112c39640b188e2 0x192208c3b502ba 0x122a049c1c10126 0x1ec43ad44a99ac6) (w 0x21e418044c9962e 0x44270453d8dde 0x1ec60bb85428d8b 0x21e6286851519e1)))) (q (q (q (w 0x1d94335883707de 0xbb423780bf106f 0x24228878f104a 0x141c148870a918b) (w 0xbe2148c79b0cda 0x183c33687030a0e 0x1c2e1768c0485f3 0x38423780bf0522)) (q (w 0x2422888c510a6 0x31c2148c0110d8a 0x58445e48c586e2 0x1ea442980e108de) (w 0x2422882910f06 0x20da148c0110d8a 0x243c7883785da 0x24c3728b14917b))) (q (q (w 0x34406b872700e2 0x384245838f117a 0x1e3c3b2882510a6 0x24e25d800908a2) (w 0x1d243cd85070671 0x12ec070870b0a0f 0x35c26048bd8012 0x141c17688bd01a2)) (q (w 0x130600484bb01c2 0x11c217cc2ed05f1 0x130417c80bf118a 0x114404988530a0e) (w 0x12ec00886c50012 0x30cc3da40938522 0xa4425d80930f52 0xbc57c40938d8a))))))) (q (q (q (q (q (q (w 0x11c423782a70162 0xc6c0c182a28163 0xbe614d8c6e8523 0x1a0a260c0cb0125) (w 0x141e0288085063a 0x1a0e228847108de 0x2814104c01d0411 0x22f66708bfc8d8b)) (q (w 0x122a1d7c01d075d 0x130400888530d06 0x31ba049c09308a2 0x138437d44c18526) (w 0x214c07080090f3a 0x1e7417680930022 0xd9c341c0930012 0xe4429e46fb8126))) (q (q (w 0x11c41f580510fea 0x14f6228846f097a 0x231663785fd1119 0x231441e86fb0a79) (w 0x122c1c787cf05ce 0x1edc42980e108a2 0x243ce80110d06 0x1bac413453d8126)) (q (w 0xe3c004879d0a7a 0x24c00884510916 0xa1c07180b08a7b 0x122c02887f50a7a) (w 0x1a0c3db885308a2 0x4637d80110126 0x88a049c1771951 0x2ef45dc40b1837e)))) (q (q (q (w 0x26b229ec161023a 0x3c44d4468382c2 0x1aec37383968df7 0x94402983978376) (w 0x123c42d82d10ac2 0x4419984f108a2 0x11dc3cd46bb8012 0x44275878f09c6)) (q (w 0x2fbc00848c78012 0x14f6468853c91ab 0x103c2b08251072d 0x24199865b130a) (w 0x214c228848b00a2 0x1a0c38943978022 0x1e1429e80d101ae 0x23543c7839711a2))) (q (q (w 0x1f0229ec009118e 0x63469946838d82 0x25fc37281bf0d83 0x183c38182931832) (w 0x13ac32c868305da 0x196629e82ed0022 0x42c683818f0319 0x7240ff46838dca)) (q (w 0x20940b088bc918f 0xbb400d8682917b 0x319c39346838c1e 0x42c1a0868291ab) (w 0xbb407988bd11aa 0x5840418bb68d07 0x35c34187c10e46 0x44275865901a2))))) (q (q (q (q (w 0x1c2a32cc53d05da 0x1c2c29e48bd81c2 0x23e632c86bb01c2 0x7fc40e853118d1) (w 0x184c0cb88c70aa6 0x2354038886f1036 0x1a3c1ba837105da 0x218423883eb079e)) (q (w 0x23e405f80d101ae 0x29f4070848901ca 0x21432c83330d76 0x114427584ef09e2) (w 0xd6232cc53d0022 0x16bc4fb8ce70556 0x28ba155c5330cb6 0xaac19a864f0372))) (q (q (w 0xc0405585330bd6 0x39e25e83eb01ce 0x14f432c88bd10a5 0x1a0c63387c08373) (w 0x2fbc42980e105da 0x14f40dc80d101ae 0x1f220dcc0110cb2 0x65c61c42ab8a66)) (q (w 0x19641cb81b88603 0x1e0c46889908373 0x13ac3d4879f0012 0x30121acc1b90022) (w 0x384004878311a2 0x11444298471017e 0x301229ec1b906b2 0x3840048783017e)))) (q (q (q (w 0x1044073464f90a6 0x1af4041805115e2 0x1bac3d48bfb0d4a 0x23143d6839106e2) (w 0x1e8442980e1071e 0x122c468864f10c2 0x243c1879f08a2 0x440dc83590a7a)) (q (w 0x2fc2238cd281cf 0x1ea407081610ebe 0xe5c27184eb0d76 0x11440dc878301ce) (w 0x2c8c073c0110012 0x19dc21b852a8373 0xe46173899086b3 0x271466a8ab506a9))) (q (q (w 0x32c43043979a76 0xbc1cb83788823 0x2c8415485e30512 0x1b4423580e7063a) (w 0x13c41f586cd0dae 0x254c1b0801109de 0x4607384510372 0x122a0b6c16d1081)) (q (w 0x21442984711ac2 0x6e600880e708a2 0x214c22885070915 0x6e60dc801101ce) (w 0x2e9c2cc860b1091 0xe5e46e88c486c3 0x11bc00884a910a5 0x4607381b908a2)))))) (q (q (q (q (q (w 0x460088be901cd 0x442c3858b147d 0x13ac4c8881e81cf 0x1e542c3858b0caa) (w 0x39c3e382e30012 0x20d2073c0110f5e 0x161c0d481c70aca 0x1e5463581b98b12)) (q (w 0xa4c07388470012 0x443d787c705c6 0x3840dc82da88d7 0x24008879510a6) (w 0x20ac05f88988953 0x2efa277cb1d08e2 0x2fc01682bb0f62 0x211c3b9833889e3))) (q (q (w 0x2184283c4bb09c6 0x210c30784ef09e2 0x1e543f283c30b0a 0xa1407387af0012) (w 0x16242c585eb051e 0xf0e228846b0022 0x2c7427786131055 0x11bc37289f089df)) (q (w 0x18b430785070dc6 0x123c1c988351086 0x211c3b983c301ca 0xa14271846b01ce) (w 0x11442c4858b0bd6 0x1ebc17680110f5e 0x39e00880090f2a 0x210c415860f0601)))) (q (q (q (w 0xdc441a8cd106ea 0xb1c24584ef0aca 0x38c07285eb050a 0xf242c5845110a6) (w 0xbb43f285890b0e 0x1e543d7846b01ce 0x1f1a073c0090022 0x211a163c7951322)) (q (w 0x207a180c4eb18d6 0x1e540dc8301058e 0xa1414387c70012 0x39c2c4858b0bd6) (w 0xa14254801108a2 0x162c2f582870f8e 0x44073858908a2 0x17ac143800911ae))) (q (q (w 0x39c2c484510b16 0x3cc32840098022 0x39e0c989808023 0x6e607580f10fdd) (w 0x802163c5b90ae5 0x6e2180c2790382 0xdd663381611742 0x17621acc50506b1)) (q (w 0x1b9431f82790b7e 0xf2628687e88787 0x2e9a235c50d0cc9 0x260411144a98cee) (w 0x96437282b71436 0x1c8a15bc1ff0406 0x350c34744ef81d6 0xe32278c851079e))))) (q (q (q (q (w 0x141e1d4838d87a2 0x1ce2295c6091365 0x584091453d82ae 0x65c47082b68bd7) (w 0xa540c78222856f 0x172327c2b9056a 0x12c345405d80c2 0x1e4038836e8097)) (q (w 0x65c55582b71836 0x166c1be85508cb3 0xf2628a83c88d07 0x16f4100825f0cc9) (w 0x112419186e50a2e 0x2fc1e4844985da 0x11bc041877907de 0x145a1f7c4c508a2))) (q (q (w 0x12b426c468f867e 0x135401246bb87fe 0x3c410346bd899a 0xeec20983a8840f) (w 0xe142a847b1876e 0xbc53847c98332 0x13be07884ee8fcb 0x75a428c9f506d5)) (q (w 0x80c0ff886184b2 0x22f60d482ce9133 0x111c37584f318e1 0x2086410851c918b) (w 0x2842463c34105bd 0x60c45c48d585e6 0x235e0db8ce28307 0x1f2a386c38f0e19)))) (q (q (q (w 0xbc23848dd983e 0x215a47cc2a715f2 0xb5e16b829913d2 0xc496c4c31495) (w 0x253647c847108de 0x1fa2496c0011259 0x1fa24acc4cd09aa 0x28142948a07099a)) (q (w 0x2814411495f82c2 0x281c27d87e892eb 0x26465f7884c9303 0x208a355c32d0d55) (w 0x17d460d495f92be 0x26024d0c60b0952 0x208c0b0895f12ea 0x64c2fe8c1a92bf))) (q (q (w 0x182c0798141110e 0x25d613082de8327 0x17f414c82c70445 0x24aa4c0c18d05be) (w 0xd8431784370886 0xd8625489a10fee 0x1fde2868515075d 0x163a495c16f1835)) (q (w 0xccc68c458f81ca 0x19842108a729343 0x133410449d18c5a 0xaa40b3875893bb) (w 0x1d662db857682cf 0x27a63ad85a10679 0x12324f8c5b70bb5 0x169c2a949f981ca))))))))) (q (q (q (q (q (q (q (q (w 0x154a2d3c60b0a9a 0x15d2513c385033e 0x143744a2980be 0x2086228846f1042) (w 0x28b63c785811035 0x1da4519c60b1835 0x5bc0ba87490b02 0x292e65a8832948f)) (q (w 0x15ca528c08311c1 0x16043c145c38b86 0x1aec44b4a718f56 0x32402881f28d77) (w 0x24d4429851d014e 0x1314275845108de 0xa9409980ac83e7 0x1144065846f11f2))) (q (q (w 0x17d44a440ad850e 0x16644598a170976 0x111c67e41338c16 0x22ac29f88e494eb) (w 0x12ec0f14a7f8012 0x106628284189503 0xaa2282c39b0eb1 0x25142e147598a7e)) (q (w 0xdf449d45c38446 0x251621989f09277 0x27c62da85b71549 0x2cd432385a10445) (w 0x2a3e32285f50c62 0x175255ac33f0445 0x278a55cc5a1046a 0x19ac4c849e384f6)))) (q (q (q (w 0x2a6255fc6771046 0x15f456e4a998b6e 0x2b2621980249587 0x2e22569c5bf0ba5) (w 0x281c35e4adb8c06 0x2b2a56ec1611152 0x18ac3d94adf8792 0x1aa57ccab7105e)) (q (w 0x18b4627406b82ba 0x2be430589b09607 0x182c2288b02963f 0x2562581c9910b32) (w 0x153a592cc65033a 0xa0a593cc7f0466 0x171411a8421111e 0x2c9c2fa8537142e))) (q (q (w 0x111c2e9825d164a 0x1664305882314ea 0x2c940658b02964b 0x2be657c8b1f0f66) (w 0x208a581c1a90e19 0x2afc57c4b259322 0x248c3c14abf963e 0x281c50289dc95f3)) (q (w 0x19cc4eec1611152 0x2c7c57c878e963f 0xd3a55fcabf0f32 0x2cd4111434f867e) (w 0x46a57cc5f50c62 0x3cc5be4b1f81e6 0x2cae4aa881a9653 0x2b2a2d8c18d0b61))))) (q (q (q (q (w 0x24b4238487990f2 0x822496c94d08de 0xcac68c494d8a1a 0x2d1e2868352967f) (w 0x231a5abc303064d 0x12d423348c78396 0xa644a383110176 0xf601e83fc8177)) (q (w 0x28921fec2931a1d 0xb9c08544678526 0x12d617084c08217 0x2bca260c0f309dd) (w 0xb9c65844ef87d6 0x676336819c928f 0x1dda4a0c57d1281 0xb9c64347778cee))) (q (q (w 0x24ae0ba892a944b 0x29d2513c613144d 0xd944934a758cee 0x249e289873e86cb) (w 0x3482575c22b15d5 0xd8c6684af38afe 0x506173814096b3 0x193a32cc2ed0cb1)) (q (w 0x74c43c464f96da 0x1946381865090f3 0x345210ec5010439 0xbb41ba4bb786c6) (w 0x2ee60da8c7c86eb 0x189a0c9c2e70325 0x2bb44b5436386c6 0x24ae305892a8c4f)))) (q (q (q (w 0xd8a32cc60b0cb1 0x19d430d436395da 0x145449246758c06 0x2ef619f875492d7) (w 0x2ef230fc2f10c3d 0x2efe3168769068e 0x2f5627d84cd0a49 0x100655f86730801)) (q (w 0x15c24dbc9b70e79 0x16fc2ed4bf18826 0x7dc2004bf38866 0x58450386c497f3) (w 0x2ff62fc82de8d8b 0x1ecc22889551045 0xe4655f839117f2 0x16ec394868f0cc9))) (q (q (w 0x1f2c5f487b28d1f 0x19221c8cbf90722 0x1ca625d83711092 0x2fe44118bf91321) (w 0x257451c82829093 0xee2141c39b128a 0x2fe44af495580e6 0x212642486770a32)) (q (w 0x302621e8431002d 0x2fe4424866b12bd 0x2a9c19c4c1789c2 0x114460b84e30ef2) (w 0x21265fc83911092 0x18b444f8bbd0eb5 0x2a7444b489f8cd6 0x2a9e02387ee953b)))))) (q (q (q (q (q (w 0x74218cc3190ba5 0x305e282894504b2 0x305c00b4c1b8f76 0x56c0a24c238026) (w 0x2c962008b249867 0x27ce307832313e5 0x2c9430fc61f157d 0x313e5268abe9897)) (q (w 0x15f4236837309e1 0x127c25680cf1072 0x2c5444b83ff09b2 0x183c316845108d2) (w 0x30c06487ed107e 0x13c633584c51092 0xb16162857d14d9 0xb14342839316c9))) (q (q (w 0x167c2ec826b05fe 0x6c429983c9087e 0x227c1a388390cca 0x1de43f6883f08a2) (w 0x1b942de82450cd6 0x30c064877909e2 0x20bc62787cb1092 0x312c3cc8b25157e)) (q (w 0x96c2568664858b 0x166419085d509b2 0x285c37285bd174e 0x11a4190c66b0c5a) (w 0x2afc62582c50ef2 0x187c41142c5964a 0x1e7a162cb25058a 0x32c3d643938196)))) (q (q (q (w 0x187e06587aa89e3 0x2126162851912bd 0x21223f1c7e3023d 0xb1616286770802) (w 0x2fe4411866b07dd 0x8021f7c2c50722 0xc8c3728517037e 0x2642200c60f1832)) (q (w 0xfbe5fc882307de 0xfba327c6e50c9d 0x2fe41c882c506ea 0x1e442bd8792858b) (w 0x1ca42374375973a 0x20721c8c45111ca 0x28b21f7c78f0afe 0x265a394c00917de))) (q (q (w 0x176c1c7825b0442 0x8860e585b90aee 0x21263ce857f1079 0x2ae42b985ef0c85) (w 0x16d419e82d30b42 0x190e316866b0eb6 0x196c6a2834d12f1 0x101c20785210caa)) (q (w 0x13ac246893500a2 0x12f45db434d88a2 0x123402888210986 0x13ac49a834d08a2) (w 0x12ec6a444bd88a2 0x12f4516861f08de 0x156404284511056 0xb140048a7106ea))))) (q (q (q (q (w 0xc743ac88e48c3f 0x292c30fc61f0196 0xb041718a710c86 0xb140048375148e) (w 0xdd4523889e8eb3 0x185c3ac82f50012 0x2c0c32d4821858a 0x257e2758935130a)) (q (w 0x5845028bd51611 0x28b433b84471836 0x11443e1833312be 0x25e6162800906ea) (w 0x257c3c7867713b9 0x25e42c088d10666 0xbd414e88211496 0x185c22883750eb2))) (q (q (w 0x23923acc2c50012 0x14dc2a6837106ce 0x189a410c60b0b32 0x13ac49a8af5081e) (w 0x189e324862508a2 0x182c54c893b19e1 0x32c3d449918a6e 0x4cc25d86770c4e)) (q (w 0x8ec41088e508da 0xb8c3218c7f044a 0x2f342ac8a4708a2 0x182c29b854d06e2) (w 0xb1400487590b32 0x18bc54c8aa48c87 0x16643058cac940b 0x25841d585d69573)))) (q (q (q (w 0x16e41638571039a 0xab455c86310446 0xdc432182f50846 0x114429b8bcd0a9a) (w 0xb140048a470c2e 0x7363ac85990c16 0x12ec22884f108dd 0x254c46842c798c2)) (q (w 0x318425d82c70afe 0x240e6875908a2 0xb1e17182c1058a 0x174c27889211885) (w 0x12f41f78677088e 0x21424387ad106a 0x24b21d5c2c50012 0x333c32a85e31a8a))) (q (q (w 0xd3442980510ab6 0x2422884eb126a 0x310c0658920869b 0x1e3c33b84470ba6) (w 0x15fc3ca88d1069a 0xb8c16388490756 0x14ec04284870582 0x240e687590b32)) (q (w 0x16f42e942c7858a 0xc8450b84470dca 0xeae2cc862d0cd6 0x111c53a83190265) (w 0x21245f783ef0cee 0x73416382f50756 0x114423487590b32 0xb140048a470c2e))))))) (q (q (q (q (q (q (w 0x13ac57684bc839b 0x12ec31d8948858f 0x10c461d43198c16 0x190e25d8bec8ab7) (w 0x15c412f85ef1082 0x1144245838f162e 0x138c2da875b148e 0xdd4316866b019e)) (q (w 0x8223acc2c50012 0x67427c8b090b02 0x33c6798759145a 0xdd4316866b0b6a) (w 0x257a3acc2c50012 0x1ca4162492d8666 0x292c30f8a708e53 0xb0416280090eb2))) (q (q (w 0x168439585dc8c3f 0x27cc14982210446 0xdd40e68a470c3e 0x292c39484470cee) (w 0x88616280090eb2 0x25e45ea85810d89 0x1ca433b84470442 0xb1400487591496)) (q (w 0x2c9c52b88208443 0x88429b85990c16 0x1b9457c8ab88c3f 0x182c2a683710846) (w 0x1b1629b8b350b32 0x884410866b0c3d 0x291c19088268c3f 0x15341b8861f13ae)))) (q (q (q (w 0x2422884690a6e 0x8842cc860b058a 0x1441f282048643 0x1234245851d014e) (w 0xb41b8813109c6 0x318425d846f08da 0x114419083ef1092 0x88429d82c50012)) (q (w 0x189c3178990814f 0x1564112823b1572 0xdc423684bb179a 0x166430585370a9a) (w 0x4c605384510442 0x7ce003855903e5 0x7cc3e083330275 0x15341b888e508da))) (q (q (w 0x4c463f86c5014e 0x8842cc860b0a6e 0x11441628009148e 0x4ee2fe82d88263) (w 0x240988bef07dd 0x822053c2c5014e 0x13542dd83530afe 0x111c63085d3099a)) (q (w 0x4c633b85991092 0x174c5d184cd13e1 0xdf422383ab140a 0x4c429b861f0a9a) (w 0xb140048a4708d2 0x19dc11085990c16 0x8ec63f4131814e 0x53a0f9c537179a))))) (q (q (q (q (w 0x10841958155060a 0x10941aa835d0446 0x9ac11a825d0b8a 0x7cc2238a750ba6) (w 0x19dc2cc860b148e 0x29d20a7c3130c9a 0x53c372844716c6 0x29c33b81310266)) (q (w 0x291c22882210b32 0xb1a053c2c50012 0x4c60428451125a 0x1eda099c3a306d5) (w 0x20b4413882d1246 0x1f3c1b38a7e829f 0x170a110c8330f6e 0x15c4286851712b6))) (q (q (w 0x1d6c2da80cf067e 0x15ca163c62d0cd6 0x8842da82c702e2 0xb1e0a780a7058a) (w 0x145c11185a114ad 0x19ac3ad8be1067e 0x53c05382c50442 0x265a0a7c2c702ea)) (q (w 0x260444680e1071e 0x17bc5474221838e 0x1f3c15482210626 0x11bc53f853f0976) (w 0x111c481836711ca 0x114441987810f6e 0x19dc16280a70012 0x53c33b8d51029e)))) (q (q (q (w 0x88609584b8829f 0xb1e419857b1079 0xd4c154859f1195 0x12ec595857b0a7e) (w 0x246a288e508de 0x14341a289d10582 0x138c246848b00a2 0xb14228866b1596)) (q (w 0x1eac2bd87ac8643 0x1f142788a7e86cf 0x241b384f18af6 0xc84595853f858a) (w 0x53c1b382c708a2 0x2072190c2c50012 0x13c400445c39146 0x3405644f1858a))) (q (q (w 0x11440e984f10df2 0x2141908519058e 0xb14004814f06ce 0x53e0b088c4815b) (w 0x20c36082e711e9 0x71c2ac81310eca 0xb7c195865a8643 0x15d42bb85fd0b56)) (q (w 0x24d4246838f01c2 0x11443d484f189d6 0x151a190c321038e 0x177c1b9846d14f6) (w 0x33bc32b82a1079e 0x9445fa8ccf0cb6 0x3340028cdd1546 0x253c53f800d14fa)))))) (q (q (q (q (q (w 0x4c440f87c10666 0x4c6003855908a2 0xa863cf892d0f51 0x4c440d892d0f85) (w 0x76419084510542 0x4c616280ad014e 0x53e33b814f014d 0xb0425e41318262)) (q (w 0x15ec29f8835103a 0x240988367010a 0x253a150c2c5015a 0x206c1a689350aba) (w 0x2422888291056 0x4c41b382a1010a 0x53c16280ad0012 0xb9c3f98396815b))) (q (q (w 0x248c0c988268263 0x64e05380ad1256 0x64c4918be90f81 0x9ac4b385dc8327) (w 0xc4c0ad82a186ba 0x1ea433588970976 0x14ec0c987b7025e 0x64e05685990c16)) (q (w 0xdc415481770d65 0x11441c884710626 0x2b406585990c16 0x64c5f787a88643) (w 0x107437541938642 0x111c2e983610d7a 0x16640c986770642 0x2422056c0a7015a)))) (q (q (q (w 0x209a0c9c2c114ba 0x5b2190c451130e 0x11bc24584bb071e 0x2b430780a708a2) (w 0x19ac06784e30eb6 0x5d42b9416d8c5a 0x16d40b6834d82e2 0x31ec327416d8642)) (q (w 0x183c3c082ed0106 0x5b405f80a7015a 0xc86307864e82db 0x16d41a6889f0159) (w 0x1f4224416d82da 0x14740ae84e317ba 0x16f42ed84290a46 0xbb4381832104f2))) (q (q (w 0x170c262846f017e 0x11440b682c70cd6 0x183c05382c50012 0x34bc11c416d815a) (w 0x34439388fb0746 0x31ec372832101ae 0x11bc25d82ed0106 0x2fbc3b288e506e2)) (q (w 0x2b430780a708a2 0x20c63d423982da 0xbb4381834d8642 0x2fc056860f014e) (w 0x2fbc2e142398472 0x8e40b682c50012 0x29e05680a70cb2 0x183c3728a910445))))) (q (q (q (q (w 0x1da42bd876c815b 0x5d4597878082db 0x53c053423982e2 0x8400b836e814f) (w 0x17bc322414f803a 0x336441743618bea 0x1c6c339887a8723 0x7c00a801b0ef2)) (q (w 0x59e0bf8166897b 0x34ec15481870fa5 0x18ec01f8bd08a7f 0x186c34385a7047e) (w 0x82211fc381122a 0x176a2a3c4cf09ae 0x167c1f0455d8b72 0x191c1b08a8f1532))) (q (q (w 0x217a1b0c6450c5e 0x177e306862d1192 0xa9430fc32b1349 0x9b4599462786ae) (w 0x193e33588268c77 0x2174247840d16b1 0x3122206c5e90516 0x245232cc4cd09aa)) (q (w 0x135c3f446c58a6e 0x96c11146f9899e 0x18bc54f87e884b7 0x143401247298bee) (w 0x150e57585428e57 0x1d6629b81991335 0x16ac2bb88571319 0x178442a86550656)))) (q (q (q (w 0x2232278c4eb09e2 0x14fa3e9c36f06d6 0xc7c36348218d62 0x71c2784849862e) (w 0x223614482a490bb 0x9ac1a581ed03f5 0xaa4113835c9147 0x21544af48c58636)) (q (w 0x14c24848c989d6 0xda2465c0e5059e 0xe1c1f0801d0042 0xe0c1b443878716) (w 0x23d626b80248717 0x2e1c420850d0a2a 0x1d34335875b019e 0x133c47a48fb8c5a))) (q (q (w 0x2a8c0ed81ba91eb 0x1ad418e81350546 0xccc14380850d02 0x11646934135929e) (w 0x116619988c88377 0x196c0d4870d1269 0xccc275891310aa 0xcdc0d5893e8e1b)) (q (w 0x240e26388b88357 0xbe617380ed05f1 0x1c9a484c0c10d15 0x1d7a491c0d301b2) (w 0x105c00e475f82c2 0x2fc600492d87e6 0x19dc26988a89293 0xe5a4a9c1611153)))))))) (q (q (q (q (q (q (w 0x79a1cbc2e7141a 0x206c2ca817f13b6 0x29a24adcba70c82 0x18340b387a3017e) (w 0x1e8c3a582a892bf 0x1e3c40d8a2d02fe 0xaa42fb8aae8e97 0x2f340f981770c92)) (q (w 0x183418e874b0b32 0x18a4692840c8e97 0xaa42f4828b005a 0x10360bf81e70f46) (w 0x25863c7881b145a 0x16645938bf10bad 0xc742db89610a6e 0x1d2c26784d719e2))) (q (q (w 0x1d943068559072e 0x2cb23a5c0f30582 0x71c69949618d92 0x1ce413a878f12f3) (w 0xd5c1ae832b02be 0x1d2e3a58155063a 0x242c151802b0269 0x29f4072831d050e)) (q (w 0x156409ac333183e 0x209c411874b0f82 0x254c3d4474b92a6 0x1d2e30689b10e96) (w 0x29d2206c5810819 0x1ff43058537164e 0x1e2c18e840d10da 0x156416080f3072e)))) (q (q (q (w 0x20143d287fb0eba 0x1ef21cbc0a70e96 0x1e942ac8397026a 0x4d6053874b1012) (w 0x4d21cbc60b1799 0x29c3a587fb02c2 0x29c3a587fb0cea 0x103614381e6826b)) (q (w 0x79a33ac0d308fd 0x2f9c1e5474b863a 0x260630685990702 0x2b12494c0c71251) (w 0x11ea4c6c2a90516 0x264630684cf08ba 0x2f8a4d2c4b90fd1 0x16640f949d1850e))) (q (q (w 0x16cc014871683e7 0x1c5e5c585548053 0x17624ebc33f1829 0x276e20a85a1046a) (w 0xd1e31683471081 0x256a4f9c62f174d 0x256e306895f0bee 0x165424183710f11)) (q (w 0xc4c32286470bee 0x18340b380bf12b6 0x120c05f81e28f13 0x2e1443c41e38c1a) (w 0x22044ed892492b7 0x13e4067495f8b76 0x1d945f086e493b7 0x33c42dd896a940b))))) (q (q (q (q (w 0x28145c28b15099e 0x281628a82fc92d7 0x9d42ec843b0e71 0x231c41e4a4784d6) (w 0x117453148c781c2 0x305440e8cf10a66 0x18344a483470eb6 0x217c2ca8b850eca)) (q (w 0x69c12f870494af 0x20c68688410606 0x177c3b285c30eb6 0x295c306862d0c8a) (w 0x206c3d4895b0f82 0x295c06d883694af 0x88c2d085d4906f 0x281460a833f0a2e))) (q (q (w 0x33c441385bb0eca 0x209c5c28837099e 0x133c26b8cf0867f 0x145c62a82228b43) (w 0x16642fa863101ce 0x11fc1898c24906f 0xdb252bc60d0c8a 0x320c0564a5d87c2)) (q (w 0x8a60d88228815b 0x305c1cd8095084d 0x298e4ae833c884f 0x2ad24b5c96b0f51) (w 0x79a534cc15140a 0x165444b8313131a 0x22746138b5307da 0x2c2253dc0a702fe)))) (q (q (q (w 0x1e4a53ec5150a1a 0x1d2c1044a7f8e96 0x29fc06785150a1a 0x33a53fcb850c5a) (w 0xa1c53f882914fa 0x1a2a53ecb850c5a 0xa2c0168b310c52 0x1e8c15485e90512)) (q (w 0x16040bf8acd03ce 0x199417e8bbc94ff 0x2a4628a8b46951f 0x133c3aa89d706a5) (w 0x1eb4548833905fa 0x275e5c2862d0eda 0x133c557c50d0671 0x2ad65df8c151612))) (q (q (w 0x1fdc5474ab98f56 0x1fde59b862d1102 0x22060bf8acd0451 0x2a3e143874b0f39) (w 0x29fe18e8a7f13c1 0x9ec0184abf82b6 0x33da566c213158b 0x131c2914af59092)) (q (w 0xcc4136835a9607 0x1b445e04b2595ea 0x21241ae4b2b950a 0x46c22f8bb4965b) (w 0xda2599cd0d08fe 0x2ccc23e80f101d6 0x343449c4b339a1a 0x305422e8208968f)))))) (q (q (q (q (q (w 0x18b4306834714ae 0x31725acc749170a 0x2d642a38c15063a 0x2a3c53e857b1102) (w 0x30544a64a8f850e 0x1e145c283451596 0x2e9455f494d8f3a 0x2ef2547ca8f129a)) (q (w 0x28163168c15140a 0x28141048547155d 0x1d243ce8783170a 0x29e45a685b2955f) (w 0x16ac2354b598e1e 0x1eb460a8a79004a 0x1d345c288fb068e 0x15021a3c60d0f6e))) (q (q (w 0x6c453c8b4d0052 0x1d6c4eb8533113a 0x1604042832b0662 0x11ae06d8b328053) (w 0x16541898029077d 0xa61a3885f162a 0x2ba43a283131381 0x343459981a302be)) (q (w 0x56c3c0860d01b6 0x2abc1a38c830052 0x33c1e389d68053 0x12ec5f6862d09c6) (w 0x10b43688af4868f 0x28e416887450662 0x238c2d5838f0912 0x211c04281b114f2)))) (q (q (q (w 0x1394271840502b6 0x20f44f88426878f 0x147c29184e3078e 0xd1c552815b0866) (w 0xa425d84cf09ae 0x2b2a014c2c1155e 0x1d343cf895f0e56 0x1fdc0938664868f)) (q (w 0x2b0c0ed8a2f0b56 0xcac3ad8c1513ae 0x16542c0835706ba 0x19141a3831310be) (w 0x56c5c2862d0c1a 0x1e7c50283ae824f 0x147c2718acb0ea2 0x49c25d84cf02b6))) (q (q (w 0x231c2484127970a 0xd1e205840710e2 0x1b4437a88491381 0x147c1f384bf068e) (w 0x1fd442385810a42 0x25421a3c24502b6 0x20f20edcac303b6 0x1d1422581db0aba)) (q (w 0xd741358275157a 0x1b4438788490b66 0x9143fa88470d9e 0x14cc59a883c878f) (w 0xf941f485410a62 0x13941e384c70a46 0x56c2c0834709d2 0xd7412a8848868f))))) (q (q (q (w 0x1b4437a82750b06 0xfa42a043c782b6 0x160429983c707ca 0x20f44f88282878f) (w 0x13a42728429078e 0x147c2918aa509c6 0x2b425d84cf09ae 0x1edc149815b068e)) (q (w 0x211c3fa87810f9e 0x2a3c014894d024e 0x9442078b4a8053 0x260c16589350ac2) (w 0xccc07288550cb6 0x60a093c4eb120a 0x60e2998b5315c2 0x18e42b689a70e25))) (q (q (w 0x17742ed8d0d039e 0xa0e306836109e2 0xa0c1ba81830f25 0xd7419a826b15d6) (w 0x4fc18e8a8506ae 0x49c3c28af115da 0x13ac290842907ce 0x2afc275864302b6)) (q (w 0x12ec5a34283827e 0x1e143c1815b0a3e 0x1d8c595434789d6 0x2bb409f852107ce) (w 0xa0c1a384eb15e2 0xa6014815b024e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,1491011),(4,66527433515093),(5,76473782561670216290795552),(6,391858251249393671),(7,17114521813),(8,9002839870919159333012),(11,119860593524869),(12,77075810226505036154028182),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(18,981897982156111924),(20,5192923325111336818630123143831639),(24,62871669684270893737582734),(27,108314244595845),(28,66800826099900788803485832),(29,98967322140813),(30,13221855373),(37,14942159958721828036612),(46,999908529421893767),(53,9740317738225044078596),(54,12349218951),(55,3173137230899041058820),(58,14899929286),(66,67),(67,114905475432540),(73,1067443828376248418),(76,67102983767830900373586054),(83,16979255381),(84,1099004218327802020),(86,9445872497403442348194),(88,6863013048721104756898),(92,1098995421161300116),(93,5071206583964293841118646878298295),(103,1153061709118496990),(115,1139536614974136489),(130,1117010915222388856),(133,104465886945415),(146,1098998719897100436),(147,69825498636343),(150,1099004218327802025),(151,990890882524545076),(152,8523283071797061501060),(153,1040440926202380420),(154,9372085527155850346583),(155,1031427681043259561),(156,140203236565190),(157,1022421581367271574),(158,8302025743298712887456),(160,1148518521837527202),(162,69823015346208),(167,124809201172684),(169,140204712902839),(178,1153061708312076351),(179,633901772789241148365995319316),(180,1130525566690705558),(181,1008906931979452512),(182,1035953269560516713),(192,1099003665686372500),(193,90552815754057151285873903819585771687967514843004960),(196,722988418740655753939327975428),(197,10773348923201055662084),(198,105015642783906),(201,76776124422288498580709502),(206,140204712927439),(208,810742502202318980),(209,1026915284316102788),(210,1026919682362613892),(211,1026919682631049348),(213,571987392802971689),(220,136349576364152),(221,51682885427219),(222,138553096519884),(225,959367887847751827),(230,1139512421825306709),(232,819750800968704134),(233,140204712927415),(234,1035923583082487942),(235,1035927981531652230),(237,36574064813484140019458089),(241,633901773121805020832730742837),(243,454896551270432809),(246,90713736257556),(248,1842030525804879918),(249,76473561142190686250369192),(251,16980582569),(252,6789194545579406164113),(258,3689691126247949647876),(259,16912670852),(260,981897982156013608),(261,138553566380241),(264,6510051376),(267,76171329655755785862004884),(268,119989023840511190087385094),(270,1040455223410622626),(272,9224371956933029675195),(273,102266259734690),(276,32040371606481295364235305),(279,752167665607172197),(283,14462468055461750177808),(284,15503483006),(287,626472924513715986309120950440),(295,30239925592079),(297,120960574922900),(298,468430992672546863),(301,860289795288826018),(304,113260906021007),(306,756685010942066728),(315,34087612186641),(328,55528894382125),(336,9445795868583838318624),(341,3837386693624248025165),(346,846777897163456660),(347,9335083926778918805640),(351,855785096552554646),(353,1008875592206434356),(354,139096274690133),(355,9371981942711529709673),(363,631419242512218195991316447394),(380,127005875314835),(381,1076417492459233350),(382,140754602934447),(383,441397847418920998),(384,828758550046113927),(388,134706148204710),(390,118211594543254),(391,828755250236260497),(396,77682818994189795821527122),(400,76471347307691621823561876),(412,9408979010358152175778),(414,1148522920622260386),(415,5192923325111742849688117942624352),(420,1139534415213011140),(422,76473081315149197694222484),(423,140200551743650),(425,1035947774888738918),(428,1139534415548506272),(431,80273342496835),(433,15053115172981817532478),(434,32039670540121858879045636),(435,8486529193585601749044),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(442,1035953269896061033),(443,2150158272584579369157601102675972),(444,1459221259950268420),(451,1031444175731146949),(453,959375033398083718),(454,1026937277165666436),(456,9150611947249232846868),(457,819754093932625941),(458,1468220762757849094),(459,1139540463600836772),(468,1035945575865442438),(469,9408979014205906002082),(471,981897982156128310),(479,6510067772),(480,1099008066954502340),(481,5192923322995532342541559224672418),(482,125909182636167),(483,20106723626711016703542345012829765673),(484,1148554259388268664),(485,125908377288852),(486,9334935305786890158132),(487,15053020595190753755202),(489,923326993851793540),(490,138553499295956),(491,932334193106534532),(493,34088820334630),(494,986377388634980484),(495,1148548762702717136),(496,119860593524899),(499,53332622811168),(503,8486511172590022500448),(504,1002768005627685544232784904196),(510,959367338091946117),(512,626453277218428267470848688264),(518,454896551404675113),(520,50583374045237),(524,9445746389467654258838),(525,16980582583),(529,1139536614974202029),(548,5192928284427612432709169383112840),(553,140203236565207),(555,101167352135846),(556,1040401339421220919),(563,125906363785349),(565,9003002016998419087520),(569,17181712591),(571,16980386014),(574,120960574849172),(578,34088551882774),(585,569517405619501529370367164550),(594,76473007717346079250292900),(595,52232909922324),(596,1139548160047980764),(597,140203236565158),(599,9003029042996780351666),(602,1040432131384615062),(603,262470492148165809932798926893),(606,139099160641620),(608,10134519862),(612,9408979015304477073461),(621,959375034069352613),(624,6510329941),(631,418872699906048006),(633,9445746390018014355616),(634,311992929939422362203222278210),(642,15503843494),(643,569521334739154296395780898948),(651,102266461036706),(661,16711590057),(666,222108194734179),(668,7933045790088750907454),(670,123154966773793),(671,262473816140686350512724017158),(673,257522057164208510473557360676),(675,9335047913926496157736),(676,1153061709118496958),(680,129757741613220),(683,727940178971584252433408524311),(685,123709823770784),(693,14430101639),(705,53330475032593),(710,1148557008301703358),(711,463918595878346759),(712,633902377325937933076073472041),(713,279256165937225769),(715,200118431744044),(720,9335061429123894853728),(723,76473007717332334281031812),(724,9187550532427432124542),(728,8523224525002107011222),(729,1648386740299874350),(737,8486529217774857560160),(738,1144045712428351662),(751,9445881522747256512685),(757,123707407368328),(782,4685941425713019543593),(783,828762946816958515),(787,55617339886176852743815188),(788,3837314625581896466439),(789,55531041890345),(794,140203706269883),(797,69822142816288),(803,1153060608667254972),(805,3837386676579804168214),(807,1157564207488548960),(808,9002839870919159234708),(812,9335065932723455115348),(814,38387453524891684802445374),(820,13960265873),(826,1098999269653364883),(830,1751936540138848260),(831,136905639665701),(832,1769950938648330244),(833,15369609380),(834,1787965337157812228),(835,1121526064957112516),(836,1751958533056086060),(837,1823994134176776196),(838,3318039),(839,9445881505703953506466),(840,7748447747163028619411),(841,64985297399504620505980966),(842,3350793),(843,549493036112338997),(844,8301967182757513920662),(845,125908847091925),(847,1153061707440578750),(848,1157564204535513140),(849,139104663568468),(850,3350807),(851,4058752127206894788649),(853,1819512527802261548),(854,3252517),(855,9445868003702574022860),(856,1819512527668027438),(857,139103590449316),(859,3252519),(860,141304223744096),(861,5192928284428424283132887354212540),(862,9335065932723052249140),(863,1769972931565568044),(864,824253301151547554),(865,1783483730447679532),(866,127008962683044),(867,1819512527466643500),(868,1842030525603495980),(869,17181909221),(870,14352044320389790793794),(872,14942340130748496445506),(873,138550545391637),(874,212945636320753039272520499204),(876,262473514278206863475046973444),(877,32040223973969267557703684),(878,626473526762809314453939830934),(879,105015844151461),(881,1148555359436914863),(882,1139514621721690274),(883,3318087),(885,15101116585),(886,144297005627753958997277645950011090026500),(887,14610298737421724516418),(888,1040455772025577607),(889,1837537925454839866),(890,32039854998555396720312336),(891,3318097),(892,9335169515514951745656),(893,12349341831),(894,9371756706652786171986),(895,9150404814658904178836),(896,125908511531156),(897,1098979476296196244),(898,6862949995027451101320),(899,77075810226508334890238102),(901,99517144940692),(902,8522967772538641768498),(904,80273342496875),(905,756685010740740136),(906,9408979010355669147810),(907,40546241087151246373718810008516706468),(908,1026900988382969956),(909,954843394345042004),(910,138548264091780),(911,1143994578694602878),(912,963850593599782998),(913,819735405523927094),(914,1035908187637710950),(915,1008886589873487968),(916,9335183041157240832120),(920,2150190453584401461496005454520324),(921,810728206269186100),(927,1148557008100040866),(931,140204444541154),(933,55528894382121),(935,136905573720233),(937,3557179428),(938,77380587633839737786450082),(940,1040457422299537541),(941,140204712976574),(943,123706400751764),(945,4685909891720273322016),(947,114905475432480),(949,1040457422433869993),(951,9002961468658854166676),(952,15503909011),(954,123707407655048),(955,139103322087600),(957,1139531666433941652),(959,1153061709319749695),(964,42540427869410668184249657636258488361),(971,6510256181),(977,3837377668281373466665),(984,1035945575193837702),(988,46733271162933),(989,15503990919),(996,129757741392005),(1001,69822218352273219801628804),(1003,2150098844208105591415721020260358),(1005,125908377272456),(1007,125909182619784),(1008,9335178535360133562461),(1009,604183654732200676539210317972),(1010,3136216737647807332357),(1011,3837377684775725506565),(1012,1117012568181407864),(1013,15369773189),(1015,1116972980930379896),(1017,887309742778802308),(1025,8043748802220791185540),(1033,441403896880578610),(1040,1000287592003346619396503273478),(1046,140204712976567),(1051,77380587638366978658607266),(1056,633901773896676362166604251298),(1058,31435797989182994966487072),(1060,222108462850094),(1064,60150848751903525773131908),(1065,51682885672982),(1066,69825297276990),(1067,130857387319462),(1068,1153061708313116883),(1069,572017629976780822),(1070,8523220013702877814871),(1071,9445881522748330311893),(1072,1035927981732978822),(1073,17114521810),(1074,10134519894),(1075,123709488226454),(1076,117112082702469),(1077,1040455773166420136),(1078,130306355789908),(1079,123707407384712),(1080,495453140528439366),(1081,120960574963893),(1082,51682885673030),(1083,101166412464276),(1084,9445881522746182525024),(1085,17181909205),(1086,123705125666952),(1087,14315123785353289572356),(1088,3837386693622234521641),(1089,7932847631706153353351),(1090,134705678311574),(1091,1148519072331612310),(1092,1139544861513105604),(1093,1139544861513105621),(1094,32989308690452),(1095,140752589668497),(1096,127008023134358),(1097,136904298651829),(1098,1099002018432434381),(1099,9445881522748867313852),(1100,69520023849408354581545094),(1101,17114521735),(1102,4464575992130506661895),(1103,1148557008704020642),(1104,1148541614467235975),(1105,55616823449402032181878804),(1106,123707407655060),(1107,64984448745712030623129641),(1108,139103322153120),(1109,30240126828564),(1110,16712114228),(1111,140202162569366),(1112,1116974629257904180),(1113,1153060608197492924),(1114,139104663273524),(1115,1143996227424780340),(1116,262470492037476332793191841836),(1117,1040457422433861800),(1118,91812912316438),(1119,9002970478057333629075),(1120,968383332164452484),(1121,1121514517064499335),(1122,29140078297108),(1124,8522967772538641825847),(1125,423386197420032007),(1126,963872030854643752),(1127,99515802632276),(1128,101708449873960),(1129,13758939272),(1130,16711950505),(1131,17614360195764928077432756408097587204),(1132,1153060607593390268),(1133,14430126215),(1134,9150404785519160893462),(1135,7010591510958125162646),(1136,101166412488840),(1137,544992186539229222),(1138,47834460618772),(1139,15369674899),(1140,123709488152726),(1141,69825498669118),(1142,1153060608801546448),(1143,950360688727212182),(1144,9335052421375286984858),(1145,9445872500154973159629),(1146,9335047913926496256052),(1147,46733808001044),(1148,2028451434957260068077355105665030),(1150,1144045712428294318),(1151,1153052360450875589),(1152,1013429776952729733),(1153,2150175606465544500002193808932908),(1155,9002857885867424759941),(1156,14942159966418610733060),(1157,32989040254996),(1158,87970997764241),(1159,1121512867863625780),(1160,1121523314164293729),(1161,69822679760934),(1162,125909249728676),(1163,9003029041897000100018),(1164,13758922888),(1165,14295867528),(1166,45633759518740),(1167,105007051849766),(1168,108307734503444),(1169,1008923424519667808),(1170,1153061709319880926),(1171,1148557007630278818),(1172,55528894382085),(1173,16980418723),(1174,1076480171736342663),(1175,8191322743814277611670),(1176,32989040255012),(1177,968375087236792486),(1178,572010484829143110),(1179,53332488618001),(1180,8412674664949647474820),(1181,1139544861513105613),(1182,54429986775078),(1183,34088551882790),(1184,463926291520200745),(1185,468429892288651341),(1186,140752992198832),(1187,100616656683143),(1188,9999671349),(1189,262474118076930293647676858374),(1191,69822679785510),(1192,544996034964398118),(1193,16980386005),(1194,13960265863),(1195,8523224525001905701000),(1196,9335169517714511872120),(1197,9445881522746786504800),(1198,140753461969069),(1199,77380661434338376915804322),(1200,33551602663459632861003820),(1201,1148555905367113890),(1202,14698602646),(1203,114905475416096),(1204,572010484829167686),(1205,77380661434347724374540340),(1206,8523422683936004055175),(1207,81919790981188),(1208,9002857885867559002276),(1209,1157564204669730870),(1210,62266690297158010538164367),(1211,105011884277870),(1212,127006345191593),(1213,17249017982),(1214,53332018757652),(1215,9002839869819446468756),(1216,139103590588564),(1217,69825297104947),(1218,572008833883758630),(1219,53332018872340),(1220,53332153114644),(1221,53332622876704),(1222,207996898736437491427413622790),(1223,1148555359906676919),(1224,139102919499972),(1225,140203706245310),(1226,1153061709319880894),(1227,47834460635158),(1228,30240126844950),(1229,1031448573777313925),(1230,9482747984896851370134),(1231,17181909161),(1232,572013781216305193),(1233,118211594076255),(1234,5071216486275903656476699322957944),(1236,101165808402567),(1237,16711852216),(1238,101167351988359),(1239,9371900798748634554406),(1240,16980582644),(1241,16712106153),(1242,101165137272968),(1243,1035929079432134672),(1244,16712106167),(1245,16711852201),(1246,122060220833942),(1247,1099002567986733211),(1248,32988100558865),(1249,17114767575),(1250,1819524075560099884),(1251,2039989),(1252,25994783133581884581265412),(1253,136901480038463),(1254,17181909175),(1255,140754199961781),(1256,463901001746030614),(1257,1098996520874180756),(1258,125908847075538),(1259,77380661434351022909472820),(1260,10805035068),(1261,9445881521098727366875),(1262,1153060607928631336),(1263,140753461944496),(1264,3557163040),(1265,936844940499099784),(1266,123708347285640),(1267,127008962560166),(1268,9408979018605227597986),(1269,1013428127752904902),(1270,127008694296791),(1271,16711983287),(1273,1153060608197492955),(1274,896317493198864519),(1275,314470321470415540720478142508),(1276,423386199232012295),(1277,1071983720276615343),(1278,69521167673649961752740008),(1279,569516195697485668369336287366),(1280,4161241105),(1281,9002839869819446362245),(1282,9445881522746383835298),(1283,140752589545632),(1284,1153045214095081632),(1285,118209849516195),(1286,101165808402565),(1287,16711983288),(1288,16711950520),(1289,1040432681274720431),(1290,846777897163235461),(1291,1153060609606852796),(1292,117112082825397),(1293,1022420481855627428),(1294,1022418282630906004),(1295,118211795779765),(1296,1148541614467629206),(1297,8523224525002509566087),(1298,100617126486151),(1299,125909249466501),(1300,1040455772025315463),(1301,100617462079638),(1302,8412724196295184293984),(1304,1148541614467727510),(1305,139103590695076),(1306,468430992873930790),(1307,9335151509363249086587),(1309,1153060608197230779),(1310,15101116552),(1311,69827176546359),(1312,134155788370125),(1313,130857387729094),(1314,9002970490149545255045),(1315,633897239908253894097582301225),(1316,9445881505702812680354),(1317,9371972902526926135401),(1318,17114259637),(1319,77380587570812985120686244),(1320,12349415587),(1321,959359089606967336),(1322,17282012711237326575327518455906025508),(1323,633901773896568271928530739250),(1324,824247802385203332),(1325,7859141737249454235781),(1326,65894242622850078675615876),(1327,522466313918402277334697787524),(1328,8117526758669507674244),(1329,77380661366784932395278498),(1330,6510067760),(1331,121502545199136),(1332,1153061706232332450),(1333,69825297080375),(1334,3837386668332997222436),(1335,743151119899574340),(1336,8412526037911579992116),(1337,1153061709319749822),(1338,139103590686896),(1339,752191854459879465),(1340,495452590638030889),(1341,42540468506037647926854836087169654825),(1342,5192928284427833937752688190480437),(1343,36573732677494876886343712),(1344,77380587539269637263237140),(1345,53332421550148),(1346,69825498669088),(1347,572010485097603104),(1348,468400752277233669),(1349,1153061709319692478),(1350,77078171589914098054824056),(1352,1148544363783618662),(1353,122060220809351),(1354,3837386691973973729321),(1355,3837386693623241170985),(1356,15503999183),(1357,995412629597102216),(1358,77380661434362020106969276),(1359,139102516822221),(1360,9335169512216416673912),(1361,69822679752751),(1362,1144034165945630846),(1363,1116972980796063751),(1364,13289160849),(1365,125906229469331),(1366,14899929223),(1368,17114603728),(1369,118211393142934),(1370,5192928284427833937772484702257252),(1371,2072825),(1372,5192928284427833937772483426680884),(1373,4021795574921199894572),(1374,4021795574921199894577),(1375,36573732722542418904653865),(1376,127008492937429),(1377,486445391383175204),(1378,62871669679767294110212238),(1379,140204713033950),(1380,981899631423553588),(1381,1153061709319749815),(1382,7674764365205163090062),(1383,140204712902846),(1384,262463237818372264576912883718),(1385,1153051260939264175),(1386,16711852213),(1387,1824002384541089808),(1388,468430992672219143),(1389,17114833145),(1390,1153060607928729652),(1391,77380661434360917910806648),(1392,3837386691975785865248),(1393,138553432137854),(1394,1153061707843240112),(1395,486445941273698372),(1398,8523702366),(1399,69825297104955),(1400,8523595835),(1401,4464575966839121977352),(1403,16443154516),(1404,9335183031809378451618),(1405,130857387704535),(1406,140203236540631),(1407,468430992873545735),(1408,140204712845502),(1409,53331683287072),(1410,108312969494662),(1411,138550881722422),(1412,1026940575633997924),(1413,414377900465856589),(1414,1148555359436914878),(1415,127008023158934),(1416,4161183776),(1417,1148557009576755388),(1418,1148557007965880501),(1419,140203236311206),(1420,968378385771675814),(1421,4685941425714160394281),(1422,58830852235332),(1423,100616052572296),(1424,5704687666),(1425,47834460618805),(1426,1819512527265275936),(1427,73753182891143742128267432),(1428,12282134673),(1429,2576128492271419804499695160860704),(1430,1819512526795554848),(1431,140203236540582),(1432,1819512527466668073),(1433,9003002016997144002708),(1434,127008761110703),(1435,140204712566957),(1436,981902380337037398),(1437,1148548762098712766),(1438,118211594346631),(1439,860244157368016937),(1440,4161232928),(1441,752191854459822088),(1442,2576128491365168170659189658861612),(1443,8412706206639847809192),(1444,468430992873914404),(1446,463926292258414633),(1447,127008023117960),(1448,136354073288824),(1449,544994935452770340),(1450,9482765981703577469109),(1451,105016045502636),(1452,118479379365666524575940649),(1453,1148554809681100897),(1454,122408425186410819356295234),(1455,1004420928631717972),(1456,8523287566048020906046),(1459,1148536114828992690),(1460,1026937276561793160),(1461,436895898266763281),(1462,1098981675520925859),(1463,8523395679381877997718),(1464,114362967720069),(1465,127008492937366),(1466,1026937276561686660),(1467,5132053807939250390002940544860292),(1468,8523413684433464918150),(1469,13960265861),(1470,10067542161),(1471,936857587298787463),(1472,122060220588167),(1473,8523395679379461947524),(1474,1153061709319676109),(1476,17114800372),(1478,13959757895),(1479,122060489285782),(1480,1468220762757849127),(1481,56628540227631),(1482,463901001544548359),(1483,468430992672694351),(1484,140202431144134),(1485,140203236540614),(1486,1035953266741813289),(1487,515044718053547161498277707908),(1488,101167217770629),(1489,9335178535360133865692),(1491,1153060609606852828),(1492,15101255890),(1493,1153047412648550576),(1494,1067410293204492356),(1495,122060220809399),(1496,16980582584),(1497,17114800312),(1498,950348591616041092),(1500,468430989786751023),(1501,127006747459719),(1505,382836208453361669),(1506,7859159753297432559764),(1507,1099004218327867565),(1508,1121527164602957921),(1509,136901480038575),(1510,1099008066954502308),(1511,118211795796118),(1513,1121527164602982497),(1515,1099004217925476562),(1516,9445872506202488479932),(1517,140752589668512),(1519,9224471042172816867506),(1521,463901001544704022),(1522,454893802491289620),(1524,5704704053),(1525,140752589668572),(1526,6510329948),(1527,69825498636373),(1529,140751381332143),(1530,69823015346224),(1531,1067452079008948356),(1533,123314344747336099095494722),(1534,1130507972356915350),(1535,3557179412),(1536,3691421716),(1537,9445804952206936891567),(1538,101166412382356),(1539,1139536614907412668),(1540,123709689569413),(1541,139103322226908),(1542,73752887540551840397705364),(1543,1153061708313141438),(1544,8449559153044570308740),(1545,140203236540623),(1546,140754602811582),(1550,118211594215559),(1551,69822679785494),(1552,16711950517),(1553,77379775832995202162032773),(1556,13893140616),(1557,139102651064525),(1558,118211258417287),(1559,1153061707238989887),(1560,125908847075509),(1561,69825498415159),(1562,118209647952019),(1563,13960249513),(1564,1099005318040944804),(1566,77380661366800326631866544),(1567,114362498449541),(1568,130857387614374),(1570,29140078370836),(1571,1148557009174143198),(1572,981901280825409620),(1574,1153060606787821713),(1576,81917643251765),(1577,125908511531215),(1579,14966071388),(1580,6509994032),(1581,15101100168),(1582,12818587708),(1583,127007553347720),(1584,140204712960220),(1585,12818587696),(1587,123707407540374),(1590,16711950519),(1592,15101100201),(1594,959367887847833764),(1595,16711852215),(1596,15089679871965743341574),(1597,1040432680737775752),(1599,73753182891143742128226472),(1600,828758550046343304),(1602,727940178971584252433408524294),(1604,119859586490514),(1607,138550747504766),(1609,828750302433935505),(1612,828744804741554312),(1613,572017632325853246),(1615,118211594469559),(1616,101166882300068),(1617,828762948495548566),(1618,138546921259060),(1619,2028404386586195586889184733970438),(1621,127008962699430),(1623,999917328870719671),(1625,1144032512986611838),(1627,116560313360519),(1630,47832447107091),(1631,3557064724),(1632,14315123789751604518916),(1633,968375087102427283),(1635,123155436830816),(1636,13429698115552707969092),(1637,10256777048639016419346),(1638,122060220211335),(1644,55528894308372),(1645,141303956013140),(1647,8486529194685113376822),(1648,138550881624118),(1650,2150158271677774314969489413120046),(1652,130855843766437),(1653,2028404386586195586886435954900998),(1654,262460819745340580137078677510),(1656,1008926177124515936),(1657,140754468847821),(1660,4058752127205888016406),(1661,122060220588179),(1662,1153060608197394608),(1663,454892702778335252),(1664,828759099802173573),(1665,14161494171),(1666,122060220833975),(1668,1040455773166313607),(1670,14765695109),(1675,101165808377992),(1676,463904850171043881),(1678,959367885767114885),(1679,29139809861649),(1681,959367886438203525),(1684,121502545084448),(1686,554003234286264358),(1688,4161142801),(1689,104465886945446),(1690,968375087236645000),(1694,7342691439533838475398),(1695,104465887043734),(1696,119989097627488584571437060),(1697,468430991934283783),(1698,3136189716049103593478),(1700,16980386012),(1703,15101116612),(1707,13758939332),(1708,138548264116356),(1713,3136266277794537988117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c4c885df0079 0x30540af8b090146 0x9d439d844b00fe 0xd5c1ae832b04d6) (w 0x2e140148791063a 0x56c3b48b851572 0x9d437a403d8052 0x1d8c18e8a8506ba)) (q (w 0x1f74415852107ce 0x28e275815b0f22 0x1eac0938b470f85 0x20cc2758a670146) (w 0xa6014815b007a 0x29ec53e895b0f81 0x206c3c7860d12d6 0x18bc678403d8052))) (q (q (w 0x16e4322894513be 0xd6c40e831304d6 0x28e1998b1b06ae 0x2b40518b470f81) (w 0x1d9430687890f52 0x209c40d8a2d0f1e 0x2512051c029007a 0x2c6c1ad881d04d6)) (q (w 0x36c0c0413f8666 0x29fc3d4813f0f82 0x1f6430680a30b42 0x209c40d8a2d0f1e) (w 0x1ea2051c029007a 0x1d94306878908d6 0x2c6c40e413f82aa 0x22c0798c230f82)))) (q (q (q (w 0x28401c827f0236 0x1ce4048807f0136 0x135c2d0843302ae 0x28c0aa813f099e) (w 0x206c516803d104e 0xc2014c0290f1e 0x522018c09f0482 0xf61938b57060a)) (q (w 0x2e9c2fb838103c5 0x293c15984828117 0x1edc04dc3810c1a 0x2e9c2fb8c610b32) (w 0x1d9c2ec409f9166 0x4fe1ae826b0147 0x166432a85ab02b6 0x22cc1898ba70c4a))) (q (q (w 0x27e045809f09d6 0x16640ad831d0541 0x2fb20a4c09f0976 0xcac61e418189d6) (w 0x16ec1ae835704d6 0xc4c2cc87b7004a 0xd5c0b2813e83c7 0x2a941f086e50b7a)) (q (w 0x1b9209fc3130b32 0x5962df85bb0f02 0xd7413589670bb1 0x16640f1813f02ca) (w 0xc4c26b84cf0976 0x174a09fc09f0292 0x88c2df85230852 0x2a943db87170336))))) (q (q (q (q (w 0x225c2fa85f90f02 0x56c09f8a171476 0x133c25d85990c1a 0x6040a4809f09ae) (w 0x27e014809f0976 0x207209fc7651409 0x1ea40f98c15167e 0x16844af87c1027e)) (q (w 0x16643068c61112e 0x27c3c787650052 0x52613d8222827f 0x1ea2045c08b0051) (w 0x2e9c2fb808b0136 0x22e04f80290b32 0x105c212815f0061 0x9ac13a8a470e72))) (q (q (w 0x8d401e409b93c2 0x10ec04880f30062 0x26c0aa81570e72 0x20741f78b1b0f82) (w 0x1e3c2cc87a903e6 0xf621985d28063 0x55c39c843b1599 0x291c04b835d02aa)) (q (w 0x168401886e50b7e 0x1834189808b09ae 0x1e3c3b280290b32 0xc604f813f104e) (w 0x9ac52384170bb9 0x16dc01e408b86ba 0x3134111403d87de 0x1ce421d8091159a)))) (q (q (q (w 0xc74045815502ae 0xb7a045c7650b32 0xcac19987c102d6 0x1ce421d8ac48137) (w 0x26c1ad815502ae 0x291c0ef81a9012e 0x67c0cd82230b7e 0x22c3d4871702ee)) (q (w 0x17e426b85a1007a 0x285c51d88b30bea 0x1e3c09f88270062 0xa42cc809f0eca) (w 0xdbc25240298c1a 0x7400b83870042 0x1d32018c4d7099e 0x6c467c403d96da))) (q (q (w 0x27143b18ad68117 0x9d41ab852107ce 0x25e275835d04e2 0x4606d82e30021) (w 0x1464014866b0f39 0x1d2400887828137 0x12dc4e2409f8f0a 0x27c18e835d06ae)) (q (w 0x14843b186d1024e 0x26c2758a8507ce 0x56c3ca87870c1a 0x79c4c687a28137) (w 0x1d8c290409f82fe 0x29841d18954827f 0x12ec1e3883d1a1a 0x1484214851f097e)))))) (q (q (q (q (q (w 0x21455f87b702b6 0x21ca0b2c781108e 0x594203848b089e 0x14840428abf0f6e) (w 0x5960ad851f0976 0x2bb4578813f1655 0x5920b5c15b07ce 0x5ac28c80290cd6)) (q (w 0x211a0b2c09b010a 0x443e7416b95da 0x131c0c0c6d1164a 0x1e04423815b010a) (w 0x211c0ad818083c7 0x21455f87b70f02 0x3845c6848e8303 0x15042f2807f16fa))) (q (q (w 0x10b41f483e50e8a 0x78c29184290302 0x29c33588b70f6e 0x13ac28c80290c1a) (w 0x56c0b284e509d2 0x26c0428581157e 0x23e0478acc82cb 0x25e0ad831d012d)) (q (w 0x24e4171838316a9 0x49c3e180970f56 0x19ac419882b0136 0x25e0b285190052) (w 0xd7204dc4eb027d 0x12420b2c31f04e2 0x12fc28f41818aae 0x30c460841e389ca)))) (q (q (q (w 0x147c25d8d0d17ae 0x32fc45b41f38702 0x1acc4c08177017e 0x7cc275866b0702) (w 0x1464014860d014e 0x1b1a04bc15b012e 0xcb43458ceb163a 0x13bc0158249044e)) (q (w 0x242c151835d06ae 0xa1c465831d050e 0x6ec042809703b2 0xc0453041f38a3e) (w 0x2b417680831a1a 0x21cc2a087aa815b 0xe3c245844f0bca 0x20c1dd83b906e2))) (q (q (w 0x2b2120c85f0b2a 0x7cc12087b70f02 0x12ec2908429012e 0x61c33e40ad8a3e) (w 0x21cc2a287090f6e 0x39422785e51992 0xdc41c784910916 0x20cc04183bb0772)) (q (w 0x10a425d80ad0cd6 0x25c290851f07ce 0x49c0ad81bb010a 0x1f0c3e38182815b) (w 0x2d4c0bb8ca08307 0x60e042818305ce 0x7ce3e7875b0f89 0x1504107818706ed))))) (q (q (q (q (w 0x2b8455e818316a6 0x60e13580850a66 0x20cc0a0866b0bbd 0x620a0c7690f86) (w 0x71c41e866b0bbe 0xb9c69980f302e2 0xcac0a0818303e6 0xc744f083570492)) (q (w 0x2b404b80a703c6 0x147c25d83e70a42 0x16f42ed401982b6 0x30320a0c2790cd6) (w 0x5043e782930326 0x183406d87030642 0x1edc33582408283 0x147c21484bb0282))) (q (q (w 0x56c0ec88d10a42 0x6605680970032 0x27841ab824919c9 0x2145788a85063a) (w 0xf9c290813f15da 0x60e06d84008283 0x1eb41c785330301 0x1e7c041885d0772)) (q (w 0x2cb20c0c1d90f56 0x1c0c190824519ca 0x1b4435b818101b6 0x2143068a850dde) (w 0x10a41f3813f15da 0x2bc40ec88d10a42 0x6404b80ad0282 0x1fcc08f401982b6)))) (q (q (q (w 0xe0461b40ad88fa 0x25c2908429027f 0x660ad80190283 0x5bc0b881f90045) (w 0x60600f80150036 0x21dc09080d90981 0x35020c3c1550106 0xc4c150419381c6)) (q (w 0x31843358a170976 0x25e20f9c5990c5a 0x10d462f41f9868a 0x9062fd893a841f) (w 0xc4c141c77f06ad 0xa86306866b1626 0xcc419682270d91 0x131c1ab82a3079e))) (q (q (w 0xc1614389e1063a 0x138c18e866b0505 0x10b411b42838032 0xa0a11bcce50d7e) (w 0x1a3c012428382b6 0xc9e041866b0892 0xc9c3a682ed11c1 0x148c21483bb08f2)) (q (w 0x20c15084bb099e 0x138c04b866b170a 0xa0e0ad82830032 0xcc41968227046d) (w 0xc141ab82a30a46 0x56c14389e1063a 0x1c7c0ca8c808543 0xc8408f80eb01e2))))))) (q (q (q (q (q (q (w 0xa843db88b705da 0xa0c42387810106 0x21404b81d9014e 0x6427284e909d6) (w 0x47c05f86268543 0x42a182c2e701e6 0xc7438f83570656 0x47c06c80d3116e)) (q (w 0x20c17380f3030e 0x13ac15082830f9e 0x6604b80a70032 0x1a3a085c42d1605) (w 0x54c3e342838cd6 0xe0409983b68543 0x4ce3ac808311ce 0x6ec4658ca706b9))) (q (q (w 0x2c4c66f8313050e 0x1c28f84bb18c2 0x295a0ddc57b0ab2 0x2c24193c4cf08ba) (w 0x1564316816d0506 0xa1c3358b850af6 0x6ec27181f319be 0x6404b81d90c1a)) (q (w 0x2b2409f41bb8ab2 0x6ec1b3812f099e 0x15ec2ac864d012e 0x4be3358b850032) (w 0x2a44347832706a5 0x1f143d6876d050e 0x19ac5c2862d012e 0x9ac3b385da8377)))) (q (q (q (w 0x33c19584e306b6 0x19ac0dd85b50eb6 0xfcc2a641bb8c5a 0x5bc099428387ee) (w 0x4bc0dd41338d8a 0xb1c0938cde825f 0x31444c041bb8ab2 0x50427587cf063a)) (q (w 0x1eda0a0c0190376 0x4bc0a0879f024e 0x1f14093883c8283 0x7f40c988bc824f) (w 0xcc419681770d86 0xd741ab82a304d6 0xa440418929063a 0xa1c38688471066))) (q (q (w 0x117433a4327812e 0xe8c1cd83af0e46 0xeec1dc8d0d06f6 0x148428f84290976) (w 0xc9c3e784eb0106 0x1c04b860d024e 0x49a193c141025e 0x4bc04b83270266)) (q (w 0x11643d641338282 0x4bc099879f0f6e 0xe04359412f8282 0x1da455a4133832e) (w 0x24920a0c66b170a 0xc41e185bb082a 0x65c4958c61142e 0x25c0a0866b0c5a))))) (q (q (q (q (w 0x6ea018c0190af6 0xc400c80970266 0x29441a64031825e 0x19ac4eb413381b6) (w 0x4ce17681328283 0x19340a08239113d 0x4cc04b4141853a 0xc40978141024e)) (q (w 0x36c176834c8063 0xc60ad8030824f 0xea400e8241153d 0x4fc4c883b70826) (w 0x4be1c0860d0106 0x1d6449581310a99 0xc12098c5990a6e 0x9f40d34133863a))) (q (q (w 0xd9a0a0ca25128e 0xb9c0c380830266 0x25c01882c10032 0x25c17380830306) (w 0x6600c816d0062 0x64097c487025d 0x6443604019812e 0x25b404187d312ae)) (q (w 0x71c17382f914a2 0x4ce04b80310032 0xbe452880f70fa5 0x4cc17083fd096a) (w 0x4c404b80310032 0xc404b860d0032 0x1f0458d86b88033 0x2074014878f0063)))) (q (q (q (w 0x25e4a983750032 0xa43c783ef0061 0x2752018c019103a 0xc42698ba30bee) (w 0xc630680970b32 0x2b0c1f6831d013d 0x29c0bf8941113a 0xaa405f8980812f)) (q (w 0xe043598177063a 0x1e3c3d480971036 0x25fc26d40978032 0xb8c06d8c7516aa) (w 0xfbc04b82930c1a 0xc400c881d0052 0x554588403192a6 0x252407080830236))) (q (q (w 0xd5a04bc333183e 0xc740e2835d1146 0x48405f892302aa 0x1d940418d0d015a) (w 0x4c600c80f305ce 0x20c2198a9b023d 0xb9c07981310b42 0x4c600c80970f82)) (q (w 0x32042d0819514c1 0x9e40418bf30602 0x1d9417680db0642 0x4c600c81310f52) (w 0x343405681411245 0x2b617380830eca 0x4c600c8131067d 0x2d5418080eb0715)))))) (q (q (q (q (q (w 0xbb40418321023e 0x1d9404b87a901b6 0x30a204bc0190d72 0x2b408f85a108f2) (w 0x3cc173829d0106 0x6409880970f82 0x36c6518320815b 0xb9c07980ad0f52)) (q (w 0x4c43b280970f82 0x2e5204bc0310032 0x1aac361868b0326 0x254c04b40ad865a) (w 0x10cc21f8016812f 0xc409780968263 0x25e1358bf48063 0xa600c864f0051))) (q (q (w 0x193400c81350061 0x168403f820e825f 0x5540ab8b330e72 0x1682099c7650c1a) (w 0x112c0508b330122 0x9d439c807f02be 0x1834099835b04d6 0x36c19987650062)) (q (w 0x643c78029025e 0x4ce3268134825f 0x4401880190052 0x1d94306812f0f82) (w 0xcbc5a040118032 0x4400c833e8053 0x4cc00c88270cd6 0x49a097c0190062)))) (q (q (q (w 0x4401880190eca 0xcd41aa4011825e 0x464a980108033 0x222a093c31313b1) (w 0x4401885370c1a 0xc65c28ade8023 0x1e12097c313146d 0x2242099c79d0666)) (q (w 0x13fc24a414181f6 0x60e03d8d1c82db 0xa820c3c57f0ac5 0x204442388430a26) (w 0xb642ff89a28327 0x25dc326816b01f6 0x5420b5c5870b16 0x5842ff841912ea))) (q (q (w 0x3ec5d48677111e 0x83e0ae89c08377 0x20040dd8797103d 0x195c271832b1a0a) (w 0x5ac17187af15da 0x1f1c2c3858b1086 0x6ee271865a82d7 0x16242c3857f0ac9)) (q (w 0xa862db8a428483 0x11ba180cb7b06d1 0x5ac0c94305923a 0x1714674416b9022) (w 0x64e10983d1087e 0x149a190c6791049 0x20c2193c4fb0996 0xcfe41288070fbe))))) (q (q (q (q (w 0x2e5c20485e50915 0x15c403181d0868f 0x13345f5434d8ae6 0xd860ab8d1e86ab) (w 0xdde0b981750c01 0x1e9a1c3c06305bd 0x1a8a1c5c7a5014e 0x1c6a162c815058a)) (q (w 0x12521e1c011014e 0x34b432b43c78732 0xf1e27e83c687d3 0x1e3440a85811019) (w 0x2ce40538c4887df 0xff62fd857887e7 0xda2200c4f706a9 0xb62202c1090202))) (q (q (w 0x63408382df03d6 0x102e27f858c83d7 0x105e09c80630955 0x14e2150c39b0541) (w 0x1bd220cc5f70c4a 0xdb424a426f84de 0x29c3de442786d6 0x13ec1aa44358f7e)) (q (w 0x11ae0798d3e8893 0xbac23ccbb1100d 0x251c03c87d28907 0xbe417381c703fe) (w 0x29c00887fa8913 0x12d65ad884e894b 0x12de0b881750ae9 0xc02260c761073e)))) (q (q (q (w 0xe7c3b883b1183a 0x1e9c008838a8603 0x154c5fb86868717 0xbfc35f44db8c0a) (w 0xe541b286e105ff 0x2b0c11581de86cb 0xa3435f44ef82f6 0x16cc56c870f059e)) (q (w 0x2722146c00906ca 0xb44165804d0156 0x6c45dc825515e6 0x9564a787228157) (w 0x6c4e387331416 0x9521b2c01f002a 0x271c399836505d6 0x95600d8015003e))) (q (q (w 0x9521b2c9c31711 0x21ac39187250362 0x7c17982eb0e26 0x9560ba801b002a) (w 0x1e0412a8bb10ef9 0x12f43be425586ca 0x12f4053877c897b 0x9563bc82550ec2)) (q (w 0xe5a25ec5c70c35 0xb8c50543978b32 0x14e61738a0a89e3 0x150622d860d06ed) (w 0x216a2a2c4ff188d 0xfd41f0455d8666 0x58c200852d0a52 0x2194457456d8cda)))))))) (q (q (q (q (q (q (q (w 0x6c00f80150e42 0x1df41e184c08af3 0x1db400d8015003e 0x163605f887c8b13) (w 0x7c00d83c30ef9 0x1cc22e3c255002a 0xe645bb45df805a 0x17e600d8015003e)) (q (w 0x1254312c51107c1 0x18342a0862f0bf2 0x1c6c22d877d1856 0x6c00f80150e42) (w 0x189e2bf861c8a83 0x1074681856d0131 0x189c38f854510c6 0x14040b0849b071e))) (q (q (w 0x1624391821f01ea 0x151600a801f0036 0xcac1998b010e3d 0x15143b2815b06ae) (w 0x1c8c10f82150652 0xc4c00f801b002a 0xaec17687130a8b 0x1c840b78173057a)) (q (w 0x543a682550b8e 0x24f22b6c01f0036 0xe3c0a685670656 0x5439085790a26) (w 0x1624391801b003e 0x340c00d8015003e 0x1df410f862d06ee 0xccc3498626829b)))) (q (q (q (w 0x53438f46278362 0xf408781170c4e 0x1c842c481b10a8a 0x7c00d80150e46) (w 0x53600a8864821f 0x5344c38c670ec9 0x2fc3168377089e 0x55c0c0414d8a82)) (q (w 0xccc5fa835704d6 0xc4c194814d0f02 0x43c3a482ed007a 0x1d34391821f042a) (w 0xf600a801f0036 0x15fc3a482ed14a1 0x536307877c821f 0x16243a6810f007a))) (q (q (w 0xf40a6856c807b 0x13c412a874d0b8e 0x542e387210e9a 0x2b4201ec01b003e) (w 0x1dcc3ab831d0196 0xdf42d28554821f 0x536305817502de 0xe642fc846107c1)) (q (w 0x18920c0c14d0c16 0x60424c849b08c2 0xe64559414d829a 0x23ac14889f68303) (w 0x1d944c18af10cb6 0xcac3ab87810a02 0x1c6424d857909c6 0x3ec2c4877d029a))))) (q (q (q (q (w 0x1c840b981711632 0x85600f801b002a 0x16bc47181b3021d 0xe3c1a28781030e) (w 0x14e438983e3042a 0x1df40a687190a66 0x2c6407d85890a82 0x54390817302e2)) (q (w 0xf82087c01b003e 0x3ec0c0810f12ca 0x6c00f80150e42 0x18b43358a16821f) (w 0x31406686d4829b 0x2fa42a04173850e 0x171c01e810f0e46 0x6c00a801f04aa))) (q (q (w 0x6e0628218802b 0x52a01ec45508dd 0x26624d8099083e 0x43e0ba816f1229) (w 0x52e2b28b910ac5 0x23a20bac4cb0a51 0x13f4549418181ea 0x85627b8a928367)) (q (w 0x120210cc6ab06b5 0x35c390421f81b2 0x3dc390425581a2 0x36c5e2432981da) (w 0x1c403c872086ef 0x2c8406588f687c3 0x10e42228aa489e3 0x1edc56a880889fb)))) (q (q (q (w 0x13a43684529909a 0x7b618e81ec8a73 0x25ec14e86cb0349 0x117409883ba8a83) (w 0x10c06c86070902 0x15064268541006a 0x15062a089bb1099 0x14a22a2c1290971)) (q (w 0x1f3a294c8090a82 0x239c455871f167a 0x2fc22d8177116e 0x15064048701007e) (w 0x27aa2b6ca2916f1 0x183424043a5874a 0xfc021845b109e 0x20f22c4ccb30af3))) (q (q (w 0x287c1b888911692 0x20cc22d8177034a 0x14a42a085891496 0x69640485791012) (w 0x224441e82c71691 0xdc4419845b02ee 0x20242a080431966 0x264442745418a52)) (q (w 0xeec1cc843f154a 0x6942a08083076e 0x8ac1ae41a59012 0x1024217422b8462) (w 0x213a118c5230a3e 0x20240d288190022 0xdc454041a58a52 0x2e3a217c47108de)))))) (q (q (q (q (q (w 0x181461c452989ee 0x15e61cf8d4e8a83 0x290a10fc383043d 0x33622c4c5370b52) (w 0x1ec418811b017e 0x2e0467d84270fd6 0x5843be8009102e 0x104440b442781e6)) (q (w 0x20c441d87eb1706 0x12ec21385810afe 0x138c0b080f30a4e 0x1046223879b0efa) (w 0x1446a78d451241 0x11442458853071e 0x1fac38e8771102e 0x140440b40518f76))) (q (q (w 0x20ea213c009084e 0x16042bf883100a2 0x1e6c20882c1084e 0x10463388ae480a3) (w 0x109e31d8b5d0d8d 0x5a2d2c0ef0931 0x922d4c8030732 0x171e256841507ea)) (q (w 0x2ea22fcc4cb0049 0x3ec19582d90bfe 0x189e2fb8ba88c4b 0x3e431cc0ef0e65) (w 0x1ed445689b08c87 0x193e13382228c8b 0x26f428585a90931 0x1956083845b1856)))) (q (q (q (w 0x146e32d851b06b5 0x17742ed82430c9d 0x2214310464f8606 0x2f242f786208ceb) (w 0x1a1e21f8baa8cfb 0x15e44f6837b0049 0x17e21d2c45b074a 0x184434d8c53112a)) (q (w 0xe9622d83a506ce 0xec22bcc59b0781 0x171e560839f0b8e 0x1cb40ac8d290d35) (w 0x1e0c09f84290896 0x1a6c2e387ad0afe 0x20c5a7413f8702 0x105428580248b8f))) (q (q (w 0x29c456085c7087e 0x1ea209fc13f06ce 0x175a09fc13f074a 0x6641b343a584d6) (w 0x125c24a8643073e 0x112c49b872c882b 0x111c25d87a90852 0x17e607a8b8e8b8f)) (q (w 0x1d21e0c59d0781 0xd243d4459d89c6 0xf941b9851d0f4a 0x19143d9838b07d6) (w 0x2e521a4c3710f6a 0x131429143eb95b2 0x1d628580748a3b 0xf3402186431121))))) (q (q (q (q (w 0x14ec3058599179a 0x1ecc1c5855908c2 0x1d4098468f8c8a 0x4fc04183b916ea) (w 0xd9c1c5839f14e2 0x9203ac6450f66 0x17742e3843313e6 0xd9e03a85990d0e)) (q (w 0x112c396815d0a39 0x1d453a87a90852 0x1ecc1c5813f0f4a 0xc642a246878c8a) (w 0x28fc32d85e109c6 0x152c1b488d10666 0x190c10087051106 0x16ac3a68083186e))) (q (q (w 0x9a410d862f08c2 0x1eb42bf87830f92 0xf6434785c504c6 0x1edc2cc86870bae) (w 0x4fc3d283670cd6 0x19143d980750716 0x7a40fa8882827f 0x118c52f8a330e66)) (q (w 0x1d340838caf0bf6 0x1ecc1c585990f92 0x126a0f4c0750c8a 0x16a42d5855d01c2) (w 0x4fc01284210e9a 0x1e7c2cc86870bae 0xe2c1b3866b0f6e 0x7a432287b300ea)))) (q (q (q (w 0x10943d6857f0f06 0x16a401284210542 0x1a1c2eb874d027e 0x1ecc1c580750b32) (w 0x138c20a413f8c8a 0x2c643cf83330cb6 0x15fc13182670f06 0x17ec29b83cd0b8a)) (q (w 0x24ec341837d0bfa 0x175c2d5813f07a2 0xd9c33587b70d0e 0x1d42cc860b0a76) (w 0x4fe32287b30716 0x7a628585110049 0xe143c1857f0799 0x1d42cc853b0f92))) (q (q (w 0x1eb210dc6450f66 0x1e0c593857f0a6e 0xd9e0ae835a84d3 0xe2c3d486a10801) (w 0x1eda1e6c6450f66 0x1e7c1b3833303e6 0x333431c436782ba 0x941dc842110ce)) (q (w 0x1354223874d0b52 0xf3422384a90ba6 0x18c410d87a90d42 0x182c2cc82690a2e) (w 0x1ecc1c5874d00ea 0x7aa012c13f0c8a 0x941b381eb8532 0x9f414085170e5a))))))) (q (q (q (q (q (q (w 0x166409f826b04d2 0xe2c3a680750c16 0x7aa012c6450f66 0x1d63a6851704fa) (w 0xe2c25488670d79 0x1ea209fc6450f66 0x18c403a813f06ce 0xa0428b86430e5a)) (q (w 0x1ecc1c5874d0f92 0x1d613585990c8a 0x6c43cf8c6305bd 0xe3c3d485670352) (w 0xe2c0128499027e 0x1e0c07a86450f66 0x4fe32287b30716 0xe2c34d8c5311e9))) (q (q (w 0x1eb20f5c6450f66 0x17ec2988537027e 0x1d459385f50bfa 0x1d613585990c16) (w 0x2e2cc860b0015 0x4fe2f285310631 0x52c0298c790dd1 0x194c09f85630aca)) (q (w 0x148c28f85dd0812 0x9424384bb0b8e 0x1d453a87a90b32 0x1eb40ec81eb0f4a) (w 0x19143d9838b0ed6 0x39c058413f8f3e 0x19242fa863117fa 0x1664305874d027e)))) (q (q (q (w 0x153a058c79f0656 0x39e2fa8bfd14ee 0x77c3638a890095 0x89422a847503ca) (w 0x31fc18c837102ee 0x1ebc3d0854d0a9e 0x12e25d87830c16 0x138c02585fb175d)) (q (w 0x2c50b84bb0a3e 0x41c058878301ce 0xbdc19983350f3e 0xd6c18987b70656) (w 0x182c1c5835d03e6 0x29d43d480250b32 0x1ecc0f587a500ea 0x56c3d4400b8c8a))) (q (q (w 0x3392025c07514ea 0x158c12285e51616 0x175c3d685ab11fa 0x1674214838f073e) (w 0xa44c5852309da 0x2a1c3d787a1098a 0x1ecc1c587b7004a 0x12c00581f30c8a)) (q (w 0x1e9403a8a750f52 0x2df2005c59903d6 0x2c141db402981ea 0x1d603d8bb48097) (w 0x126a058c0bf130d 0x2d72073c0f503d2 0x55c3d787a10216 0x111c35e85248217))))) (q (q (q (q (w 0x212209fc7a90d42 0x5643d783570216 0x194c1cc84e3027e 0xe2c1cf87ad0b5e) (w 0x23c2085c6450f66 0x30ac23d85a91a7a 0x1d343d288b508b6 0x19143d9838b0742)) (q (w 0x42c56387b68297 0x9443884e30b56 0x1eb41c7800b0f56 0x19143d9838b073e) (w 0x12ec0a5877a8217 0x5644c5851f0f4a 0x1ecc1c58399027e 0x5644c5413f8c8a))) (q (q (w 0x140461587a90f4a 0xe2c085813f03d2 0x42e39686450f66 0x16a409fc107171d) (w 0x1ecc1c5874d0b3e 0xa6458c414b8c8a 0x9ec13f82230676 0x52c3cf41598e9a)) (q (w 0x2b1c3db87830c3a 0x2c3d588710b56 0xe7c3d68025071e 0x175c32287b30716) (w 0x1e0c30e879f02b2 0x159c0d4810b0896 0x16ac56387b70a66 0xe3c00587ab10e2)))) (q (q (q (w 0xe2c1cf87ad004a 0x7f20a5c6450f66 0xa0404085d70126 0x159c2d581a90296) (w 0x14cc1c7802510e2 0x1ecc1c5839f0f5a 0x112c00587ab0c8a 0x29bc0fe40938216)) (q (w 0x28d20a5c0810502 0xdc4299814b0352 0x1eac01280810776 0xe7c3d6838f0016) (w 0x1ecc1c5810b0896 0x5643cf40818c8a 0x9ec0ea85670362 0x14cc1d0838f004a))) (q (q (w 0x1ecc1c5839f0f5a 0x42c00587ab0c8a 0x176a0a5c0810f06 0x2c3d5802505f6) (w 0xe2c1cf87ad071e 0x42c22586450f66 0x127c4fb41598296 0x2b9c2d4817b0692)) (q (w 0x175c2ca859f16a6 0x1edc0c38af10b56 0x1e840a581590cd6 0x14cc1c780250e9a) (w 0x1ecc1c5839f0f5a 0x112c00587ab0c8a 0x1e0c04984e30216 0x1a8456e400b8102)))))) (q (q (q (q (q (w 0x13843d240258f52 0x1ecc012838b1856 0xe2c005859d0c8a 0xe2a012c6450f66) (w 0x19143d9800b01ce 0x143c563400b804a 0x40416d40258b76 0x36452240818536)) (q (w 0x2e00587b48127 0x2492073c66b1709 0x18b4331884104ce 0x52e306866b0217) (w 0x2dd20acc3330b05 0x1e6a0bdc083073e 0xeb42a0418785e6 0x14dc0f781f50aea))) (q (q (w 0x1dc41cf804a83cb 0x7a620383468097 0x7ae07b80ed0e35 0x7be181823504b5) (w 0x15420fac5ef165d 0x155a10dc9e71686 0x8d6248848b0bca 0x9162ad84fb0379)) (q (w 0x12ba12dc3a30de1 0x14dc5e3426988ca 0xb54348427b8c26 0xb7a140c2930572) (w 0x99e0e589fb04ce 0xb5620e8a410041 0x119430985370aea 0xc0c16982b88633)))) (q (q (q (w 0x2a6401042d38526 0xc0e2a9854f07f6 0x14dc05d82bf055a 0x118c22f85f70c26) (w 0x15ca05bc465016e 0x2cc05b82d30632 0x15ca059c6130a6e 0x180431b857505aa)) (q (w 0x184c29b82930166 0xafc1588302816f 0xc2c05b8281015e 0x18044df83070c6e) (w 0x184c14985370166 0x72c5e382228167 0x2cc00f86130a6e 0x88c15880a8816f))) (q (q (w 0xa4c057826705b6 0x2dc059801f0c26 0x90c15e40a98a6e 0x2be309819b0a9e) (w 0x2bc11180fd04cd 0x14dc00f80b30152 0x14dc12d401f8526 0x1c6c0e687208153)) (q (w 0x2a6170801f0152 0x2ce3be816f072d 0x1b941118af90175 0x63430982931426) (w 0x2a205bc5370846 0x2a629b80b7144e 0x9ec38e81030b61 0x2cc0548b07144e))))) (q (q (q (q (w 0x2a600f85370582 0x154c020825b06d1 0xa4c29b819b015e 0xda2057c01f0c26) (w 0xdac0cf85531336 0x14dc2b98571039e 0x2a4087801f0c26 0x15342e483b08167)) (q (w 0x96c513838106d6 0x14dc054810f0166 0x1bc2054c01f0c26 0x16dc00b40b3874e) (w 0x1c7205bc3690712 0x154c2a6819f0b32 0x2bc1118917016e 0x15d42b884b70396))) (q (q (w 0x2cc00f86130526 0x2a41cf85370152 0x67c1c48554803f 0xc9415e40a98c26) (w 0x288a057c6130336 0x29c3c640b381ee 0x29c40a40b78f16 0xec20140bb900a)) (q (w 0x3f614c86de8077 0x40e30883810781 0xeda0b7c161064d 0x244a0e5c36b06d2) (w 0x18445ef41cd8bc6 0x90e2948900839f 0x1962133c6030589 0x134c2d0428189a6)))) (q (q (q (w 0xb4e07d8328858b 0x341216ac615117d 0x142c2fc43038a02 0xc2e305893a860f) (w 0x169210ac4610429 0x24ac41b431988c6 0xca60f7864e864f 0xc021a3c58712c1)) (q (w 0x15f4277417182e2 0x836106826e8603 0x220211fc605047d 0x15f4114426f8afa) (w 0x8361068ce48453 0x20c20b9c08502e5 0x10421a4c83b0af6 0x3843af4367888e))) (q (q (w 0xdc44728997017e 0xe263758c71071e 0xee2cd803b0d05 0x7c3da838900a1) (w 0x9142934051814e 0x29c59187b4848b 0x584122438b86e2 0x1b4c23784bb0076)) (q (w 0x111c22880a70716 0x9d469842458712 0x1d0c1d3c3330717 0x1c7406880eb16fa) (w 0x15e21d6c0a70f76 0xeb43e643c186fa 0x1441c480a70f36 0x1461228537144e))))))))) (q (q (q (q (q (q (q (q (w 0x7400b836b0271 0x2a64122caa50042 0xeb602882390a6e 0x175c2b982590699) (w 0xf342da884e879b 0x111c05383ad0b36 0xeb602883890a6e 0x12ec37e85b507bd)) (q (w 0x9141be859b0076 0x11441d6801f1532 0x8e41c48537088e 0x18cc4ed401f80a2) (w 0x29c427403b8ce2 0x7e028801f0076 0xdc4030858d11c9 0x20c3758c710752))) (q (q (w 0x15fc41d403b890e 0x29c004803b0f36 0x2922028c3d9003e 0xf4426f4245867a) (w 0x11a401d81610ab6 0x20ec2bf879b00a2 0x7e0538009003e 0x1e6a01dc0150679)) (q (w 0xe24028c8310b02 0x7e00f8009014e 0x15ca1c4c8ff0d5d 0xeb62fa896304b2) (w 0xdac1b68c9f0e45 0x206c4a0881c879b 0xf6605387fc87a3 0xe142a943df901a)))) (q (q (q (w 0x100e33b8bd887f7 0x101e05380110ffd 0x4ec46f812d0445 0x6f2096c2d90532) (w 0x4ee2f686330782 0x1f320bac4fb02e9 0x2fa43da44158606 0xbac3e682f10843)) (q (w 0x6f4268852e8847 0x108c40381750416 0x5d63118161140e 0x5d2105c0f5102d) (w 0x316a0bac5190642 0x6c4325442389e6 0x57c09144258afe 0x21a2237c0d708cb))) (q (q (w 0x12461bb847b8bfe 0x205c28980f516e5 0x20ec24888070012 0x5640ef884f0362) (w 0x1d0c13a835d0626 0x35c2f5882508de 0x67c02881770f36 0x554091446f8f6a)) (q (w 0x11be3da80d708de 0xc4c10784650e85 0xa743cd846f056a 0xc4c107446581ae) (w 0x119403b8a150e86 0x7c42544658f36 0x17cc096446f82ea 0x11bc5f78824825b))))) (q (q (q (q (w 0x26244124491909e 0x1c7224fc0bf08de 0x1082257c0d701a2 0x14d2210cce105da) (w 0x11b41b986971726 0x2fec1e786f30d86 0xc5418d86850d16 0x24c406280cd000a)) (q (w 0xa1c3f888431156 0x5dc0c787b5001a 0x18d411185170406 0x11443be84e309ca) (w 0x16d423788250c9a 0x10841a48c7b0922 0x1642580090106 0x3623784e11049))) (q (q (w 0x24dc06483e50db5 0x1d0c262898708da 0x114407080c9861e 0x210c2728421093e) (w 0x209427480050a76 0x322187c00d08de 0x108424f84511086 0x13a4002853b09ca)) (q (w 0x3262378825001a 0x1e40cc81391131 0xe3c064820701e2 0x13a4002830f132e) (w 0x108424882c1001a 0xd22002c46f104a 0x7e41a28887025a 0x143e6877d01e6)))) (q (q (q (w 0x1084248884b0012 0x1b8c4c7834c800b 0xe3c24584e30276 0x16d429b81391826) (w 0x1e6c028857f1076 0x212c0048491000a 0x272c32d400588a2 0x26e433e85f30b56)) (q (w 0x2094275800505d6 0x2e24427400d88de 0x2094228848d09d6 0x2b2064c00508de) (w 0x163c47c40ad9726 0x1fc406480e308a2 0xa1c002867f02fe 0x210c3558d188193))) (q (q (w 0x1fc40be868b02f2 0x163c3cd80c9018a 0x1aaa064c4510f6a 0x1a2c49888430636) (w 0xa9c071c7f1019a 0xa1c2c7879b1a32 0x32f406484510f6a 0xa9a064c79b0362)) (q (w 0x12d2096c287018a 0x11bc41284e309d6 0x16ac64d413b800a 0xe3c58b8577109e) (w 0x4ec237882510ea 0x4ec42981a90592 0x38c165417d9076 0x4b40be82a7050e)))))) (q (q (q (q (q (w 0x4ec143845113f2 0x38e3da80c91076 0x20c45e984bd1799 0x38c0bb867f02fe) (w 0x20943da80c91076 0x3263cd800508de 0x9da071c07b1ab1 0x2df408e874302aa)) (q (w 0x3244e38004825b 0x18cc28686628193 0x27d402b8b688277 0x2f2c16d81d5025a) (w 0x27bc175879b01e6 0x17cc4e589b90be6 0x188c4bd89b9001a 0x3243e6846905d6))) (q (q (w 0x61c5d9400d800a 0x326002800d03b2 0x213c096c4eb1315 0x32623788250192) (w 0x324237815b1049 0x5f62838b748193 0x3014103847b14b5 0x61e17680c9100e)) (q (w 0x81c04985ff1405 0x66608e81230127 0x142c24e8caf0ad9 0xe7c33441f988c2) (w 0x117401f83ca84ef 0x10cc1d181bd0e3a 0x239c07183bb076e 0x18441e083810d8a)))) (q (q (q (w 0x20ec164c0c9100e 0xc3e028879b0afe 0xa6431b845d039d 0x2cd454c8223037a) (w 0xf0408185370efa 0x10fc1da41038c22 0x15c0fc81bd06fa 0x32ac1cf81cf96f2)) (q (w 0xc3c40b85370542 0x1e6c2bf883b00a2 0xf3e1be8d56869b 0xf3c0de84610281) (w 0x205c1cf82a1069a 0x1442bf883b061e 0x14dc0fc40518f36 0xed4033821a83f3))) (q (q (w 0x6f41be843f0b36 0x201c002881703f2 0x185c3cd81031532 0x73a002c53700a2) (w 0x1429b8cab0542 0x40e1648816800b 0xe7c0814005800a 0x3bc38e4005800a)) (q (w 0x36c5be410381f2 0x44c1c18c5a839f 0x213a0e7c1cf040e 0x1d0c2238ab1074e) (w 0xbb43cd8b07039e 0x24c08e41cf904a 0x185406d81610bd6 0x662049c1cf104a))))) (q (q (q (q (w 0x85a0ccc61501b6 0x185422f86910252 0x146406d811b01c6 0x4c41d941298126) (w 0x113c22e848f071e 0x3d41c18869102e 0x4a40708113040e 0x70c07141138332)) (q (w 0x4a606d811f180a 0x44c08886150c41 0x664232884a8333 0x3cc40b87cd030e) (w 0x36c088820701ea 0x14e20ccc1130126 0x148c29084a1098e 0x10ac0f188b88387))) (q (q (w 0x2c9419881c3085a 0xd7418f83170b06 0x55404987f11086 0x36c0c3879b04ea) (w 0x44e089815f0e86 0x6640898b070251 0x116c4b282168227 0x36c0cc8113102e)) (q (w 0x24e04985190c2a 0xa4c06b80d110a1 0x4a63268c8e8227 0x24c40380c90415) (w 0x6662e78afa830f 0x70e44c8b7b0406 0x70e0e1839f1131 0x32440b80f50e15)))) (q (q (q (w 0x21a0e7c093100e 0x28f441283b9098a 0xe8424d84e30106 0x35c08180d10e3a) (w 0x24c40380c9102e 0x17c43b74087839e 0x73e07c89a88207 0x205a0fcc29305b5)) (q (w 0x24c40380c9039e 0x82e30e883a840f 0x16ac41d83fd1121 0x261432d81a90362) (w 0xccc1d0849b09c6 0x205c07c8207160e 0x24c403879b0192 0xff2103c84f010e))) (q (q (w 0x16ac41d8891073e 0x261432d81a90362 0xe3c1cf820a8437 0x61c10d84e30936) (w 0x1e6c02880c9102e 0xccc0498807010e 0x3ec08e420b909e 0x12bc10587cd160e)) (q (w 0x201c0648817040e 0x4a43e642078126 0x113c4d184e08253 0x201c06488170162) (w 0x2bcc41d40b18126 0x19c07182750ee2 0x2c4486811b0e86 0x205c4128129030e))))))) (q (q (q (q (q (q (w 0x24c403879b0192 0x28c2058c207010e 0x46a094c0ef08c6 0x4a407188a1095e) (w 0x32440b82070162 0x2c60c38093100e 0xbc466180e30241 0x32440b80b11096)) (q (w 0x205c07a8093100e 0x2c604988070192 0x812071c9c71095 0x192c03480490186) (w 0x2bcc1c784a71506 0x126c65284f50362 0x1427184271076 0xc7c216842b1316))) (q (q (w 0x9d41ae8523062e 0x57c4128743098a 0x210c29d816101ea 0x32440b829d0fe2) (w 0x201c05881550f36 0x38c04380510126 0x20ec0d888e2800b 0x109c1c7839f194a)) (q (w 0xbdc271842d0936 0x5944c5820f0a46 0x57c3a184c50716 0x205c3f8884301ea) (w 0x1e6c14e81550192 0x21c04988070162 0x16002883101c6 0x2c400281611049)))) (q (q (q (w 0x1462238ab0800b 0xc22034c27f0291 0xe22043c74f038e 0x15a2049c38f05f6) (w 0x1a22058c2470496 0x166c2eb40c38662 0x61e270880a8293 0x1762102c67711d9)) (q (w 0x16ec21b866503de 0x133426a8b390a06 0x1d842548599142e 0x1d6c40742078c5a) (w 0x133426a8b388417 0x13e42818b388437 0x6c40e68656848f 0x6cc00e41cd8666))) (q (q (w 0x19dc47941b3842a 0x47403e82f4842b 0x441ec424b8236 0xb262878a8c84ff) (w 0xbde14982e318e9 0xc2640b80c9100d 0xf2c48a803f09b5 0x2a8c12b403f8702)) (q (w 0xcdc12785af036a 0xb3c12688d6836b 0x2e3a126c287090a 0x1344129424f8a12) (w 0x95e1cf8b7a84a7 0xc3e40c801f1011 0xcde02b805505b9 0x404202836b0761))))) (q (q (q (q (w 0x7c3ff434d8212 0x1d540054389901e 0xf2e2d4849c874f 0x202a1e7c407101d) (w 0x9fc40643d9894a 0x1b2c33987cc87cb 0x5d441243fd93de 0x41c121852682eb)) (q (w 0x3ec33a42438a02 0x32202c7c105d6 0x202c3fd80a703b2 0x363e08c77080a) (w 0x2c1404385cb186d 0x25b424482f9133e 0x1f041fe82e9053a 0x36006878f0eca))) (q (q (w 0xb944e78bb10641 0x363e0800d0016 0x1824005839319b1 0x1ef41fe87c30c36) (w 0x108a043c67910f6 0x31b400642e5888e 0x2354043878485f3 0x1f32006c00d05f2)) (q (w 0xbe64e68087956e 0x2242190c9b9010d 0x19cc0438309069a 0x2f242e586070be2) (w 0x5400683210bde 0x244422b434d85f2 0x17cc043834d16f6 0x17bc5e485cb0c32)))) (q (q (q (w 0x3617c800d0642 0x15c043c5cb0771 0x3416089e716f2 0x29c06442f98a6e) (w 0x70a190c8190193 0x5ec4b685ef0096 0xb0417989b30106 0xc842958469001a)) (q (w 0x17ec07a88908097 0x34160804b10d6 0x794043404b8642 0x16243658a0f1176) (w 0xb04190839f0096 0x26ec404404b801a 0xa1c3a540878096 0x271c3ce800b02f7))) (q (q (w 0x6943628833010e 0x12e006804b1012 0xedc2bb892d0771 0x394015868a810f) (w 0xa8c15282910d56 0x1c49f82cf197a 0x11e2072c2870582 0xc220e1c2f31376)) (q (w 0x11a417986210c06 0x13c0b941c38386 0x307c4a782a702e7 0x12520f2c2870666) (w 0x244a190c3330376 0x5cc165434d8352 0x2dba0b9c287059a 0x307c4a780e10352)))))) (q (q (q (q (q (w 0x17bc3a3804a8727 0xd342b9404b9366 0x12c4d985ef050e 0x6ec5c1434d801a) (w 0x15bc680836b01de 0xd342d585cd0642 0x17c4684804b0666 0xbcc4d986230bde)) (q (w 0x70c006852b0016 0x271c005404b802a 0x2e0c06b87e28377 0xc8655b81748387) (w 0x2aca1a6cc210015 0x56439a43fd81ea 0x6f411f83f2880b 0x1b2c17c841d0782))) (q (q (w 0x181429b8bd31176 0xc84025800d0582 0xbe655b8830847f 0xfa11fc9c7047e) (w 0x2adc184403f88ba 0x14dc4e3803f0643 0x22ec17c804b047e 0x12c00682c105f2)) (q (w 0x8fe18b88b8807f 0x5fc00682870ea5 0xfc30b80e30016 0x360258ab70f36) (w 0x297201fcc0916f5 0x17c043404b802e 0x74025405580aa 0x17e177800a8097)))) (q (q (q (w 0x21e23180ff092d 0x1ec2061c32d0185 0x142c11040e38706 0x249c005422188c2) (w 0x17602e83a885df 0xff217cc9070015 0x3fc24d43fd8732 0xd6c058884881ff)) (q (w 0x852058c653077e 0x300c33042158886 0x18c249441d8b7a 0x3ec5d7892f0936) (w 0xc1c1fe82088843 0x108e2888208860f 0x21ea14bc2970015 0x4440044278cf2))) (q (q (w 0x3e4587442b9086 0x63e0c7800a885b 0x2a178c2f10015 0xafc00542bb8576) (w 0xae615c800a857f 0x2a06dc0db0015 0xad400542bd857a 0x37e14e80de856b)) (q (w 0x2a068c0d10015 0x35c00540d581aa 0xabe157800a81af 0x2a06ec0dd0015) (w 0x183c00542b18562 0x115e30a800a88a3 0x2a22fc6130015 0x65400542ed85da))))) (q (q (q (q (w 0xb86170800a832b 0x2a171c2e30015 0xa5400542938526 0xc8e191800a852b) (w 0x2a0cbc1970015 0x67c005419b8336 0xbd614e82f4833f 0x69a0d0c29d0341)) (q (w 0xab400541a7853a 0xace159800a855b 0x2a192c3250015 0x25c4005446590e6) (w 0x11e6328800a88df 0x2a23dca4d0015 0x287c00544899432 0x12364bf800a8917))) (q (q (w 0x2a247c6e50015 0x287400544919436 0x125657b800a8927 0x2a24ec7150015) (w 0x2c54005449f966e 0x1296434800a8943 0x2a257cba10015 0x233c00544b5986a)) (q (w 0x12f6348800a896f 0x2a263caab0015 0x330c00544db95aa 0x13be14e8cb689cb) (w 0x2a279ca2b0015 0x1b74005446788ce 0xce619c800a89f3 0x2a27dc73f0015)))) (q (q (q (w 0xa742d34137826e 0x141e44f800a8a07 0x4d21d5c3ab0015 0xadc0054135853a) (w 0x11ae235800a856f 0x1bfa287c8930015 0xddc0054517853a 0xb5616a800a86ef)) (q (w 0x2a054c0a90015 0x7e400540af815e 0x16002800a83f3 0x2a081c1030015) (w 0xbdc00541138226 0x95612a800a85ef 0x2a125c29d0495 0x70c005427b84f6))) (q (q (w 0x201400687fe8017 0x48403982548387 0x14dc1fd429d823a 0x3343f282a887f7) (w 0x15cc4ef814e819b 0x70c053880e829f 0x14be27f8bda8a57 0x271215fc2e3057d)) (q (w 0x56c36883bf02ca 0x14d61f38b448a63 0x2f3a29cc0150799 0xdaa2a0c3a116fe) (w 0x151668680d3002a 0x3434069801507a5 0x94c21e837b0a82 0x2f3c08689e484a7)))))))) (q (q (q (q (q (q (w 0x116c0d9854506d2 0x540698d0d04a6 0x10f600a8368821b 0x4340d9847d0706) (w 0x12e20d9c25308b6 0x8427b8b8f016a 0x11fc2f683c70366 0x2d622d8253021a)) (q (w 0x13440de845b078d 0x2d605a84d30996 0x43626684d50b51 0x1e2c0d88b89135d) (w 0xd3440286a311aa 0x2d243fe41b3900a 0x94e42c8496837b 0xf1e31985090cbd))) (q (q (w 0x201c4128415102d 0xb3c1f5806e882b 0x27f2167c5e908aa 0x1efa25cc2e30526) (w 0x20343c6817b18da 0x20541a6881511aa 0x134619983e88997 0x205426586790d95)) (q (w 0x13de061887e8997 0x7de40b81f71029 0x31622a0cb891029 0x2054178854584ea) (w 0x57c39b84cb1016 0x205c5d881f70f1a 0x106c40a44cb902a 0x26540f785d48837)))) (q (q (q (w 0x99c2a088188a97 0x106c3df81b1129e 0x1e3440a800d101e 0x1efa0fbc81703ee) (w 0x1e34142829317c6 0xa742578864850b 0x20540fb82f10996 0xa7614b82b883ef)) (q (w 0x131c1f082b7102d 0x205c189814c856f 0xccc23587be87c3 0xf8619583e11032) (w 0xf841ad81550df5 0x53440c43e184aa 0x5541ad8333102e 0x1efc39080730232))) (q (q (w 0x67c149829710ca 0x117c1f082b50572 0x67c43243e18626 0x95415a81190837) (w 0x57c03f80a1011a 0x9ac13a87370896 0x1e321f0c31307c2 0x21921f0c3e1056e)) (q (w 0xfec407446b8026 0xaec0708721050a 0x117c15b846b04aa 0x11ac12a82bb052e) (w 0x952142c41b08be 0x1fc0508119011a 0x9d439b815f0896 0x1e341f0835d04d6))))) (q (q (q (q (w 0x324a15bc285056e 0x952142c28502aa 0xa1615b828500da 0xadc14281570e6d) (w 0x43c03a87da850b 0x12fc48142b791ce 0xfdc209804a87c3 0xe04308854d076e)) (q (w 0x43c03a845d0bf6 0xdaa025c2b711ce 0xade1dd83b100e6 0xcfc291815500b9) (w 0x12b425884cf0742 0x1cc00e8bbb076e 0x10a425d84690a76 0xadc21989d507ea))) (q (q (w 0x43c4738611043e 0x140a02ec3810096 0xdbc1db84dd0106 0x111c02e836b07ba) (w 0x275410f82b707ea 0x43c473804b0912 0xf62025c3810c22 0x1841c3405d89a6)) (q (w 0xade28a8b3a821f 0x24d21c0c5ab0749 0x2b4c24743878ac2 0x8341ae43a58c7a) (w 0xfee338869e87ef 0x108a209c0110f35 0xff42a3441b8a16 0x108e209878d0f36)))) (q (q (q (w 0x1dec20d8aad14a5 0x116c3cd8a9f0846 0x1e62209c4130f1a 0x104e3cd8413156e) (w 0x2232029c05319d9 0x13843c5441b862a 0x189c5d144238826 0x182c2cc84230f1e)) (q (w 0x1e2c064879b0f1a 0x14045f544238826 0x89c498446b8cee 0x12fe0658304895b) (w 0x32c59085e9085d 0x131e605879a885f 0xe061ad83810cad 0x17dc3178a410795))) (q (q (w 0xc1a1e5c60b0bea 0xc4c1ae820d07c6 0xcbc08383cb0c92 0x182c32687490266) (w 0x13b40ad879b0b32 0x138c263878f09ce 0xc1e3ca87870846 0xc1c1ab812f0701)) (q (w 0x1e6c2cc860b0852 0x138c263878f02b6 0x1e3c0ad851d0846 0x138c209878b098e) (w 0xa0c2d4412f8846 0x154c01a83b70776 0xe1423085fb0be2 0x2ab41b643078e92)))))) (q (q (q (q (q (w 0x138c3a48463060e 0x4bc3ce88630846 0x4bc064878c825f 0x1082097c4130f16) (w 0x13c242430785c6 0x254032404f927e 0x256171847880cb 0xc7c18b8aa3046d)) (q (w 0x1e140998c3306b6 0x2a1432687870f2a 0x104c3c5898b09da 0xe7c183813382b6) (w 0x262c29184e30936 0x56c05b80f50f2e 0x12ec209878b07aa 0x7b211bc519025e))) (q (q (w 0xfe405485550196 0x17ec26c871307fe 0x2ebc1278b8119f6 0x182c05b878b01f6) (w 0x138c209812f07aa 0x1e2c11b879d1316 0x2a60ad84130a32 0x2a43c28be90755)) (q (w 0x1464097874907aa 0x104c3c582370f3a 0x2de4b782bc8153 0x7b620980c90f15) (w 0x3bc3898385187d 0x434104843110ce 0x4bc3a484d5099a 0x1e34054878f078a)))) (q (q (q (w 0x2dd2054c79b03da 0x2a4209831904ca 0x82655b879a825f 0xdd41cf8257025d) (w 0x1e640f6878d0152 0x27743cd412f8412 0x148c25c8132846f 0x218c07a879d1122)) (q (w 0x7b43c6846d089e 0x56c209878b098a 0x1e745ae80b084af 0x1e4c43885ab04a6) (w 0x3d424d838f073e 0x148c2718429025e 0x1e443c3879509c2 0x13140f6878d0152))) (q (q (w 0x1e3c0ad84130f16 0x1e4412b8373046e 0x1e3c209878b0152 0x8dc3c78797046e) (w 0x1e6a058c4130f16 0x27fa097c0b10cee 0x2e0414982e30016 0x138c09980f5175e)) (q (w 0x19ec22884e10a46 0x1e3405487490c9a 0x56c26280b103da 0x4bc3c782090f2e) (w 0x1e6a005c4130f16 0x2c4005879d0cd6 0x2a61cf81808017 0x2ea058c4d511b1))))) (q (q (q (q (w 0x13c4a5412f9152 0x7b64a980ba8267 0x1ef209bc1370015 0x29c40c4209898a) (w 0xe7c0b642379012 0x1cd4053873684a7 0xfbc006852a84af 0xf7c0ec857d0b02)) (q (w 0xc1e5208b3884cb 0x123a18cc61703ed 0x9ac2ec842f0b7e 0x1d8410d843706ba) (w 0xdd618986770b32 0x17d43178359060d 0x182c3fc8375174e 0xc2a183c04b0cee))) (q (q (w 0xdd633b8ba70bea 0x18bc1ba83591671 0x123a1acc677174e 0x55c39b808f097e) (w 0x12ec26a821b086e 0xc1c45487f906b2 0x23e0b083130ec2 0xc1e14282e30f7d)) (q (w 0x2c39b838b0666 0xd640348a7486b3 0x81c40c8761085e 0x301c10d83271476) (w 0x100c3fc8677142e 0x11ca047c599011e 0x86c6a442078cee 0x80c0054207840e)))) (w 0x65e0cb800a8407 0x86e06882970575 0x1fba193c4c10395 0xe7c1cf09ca))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2064436),(3,1491011),(4,66527433515093),(5,1376296),(6,2040039),(7,17114521813),(8,139102516093015),(10,163),(11,119860593524869),(12,69823015288879),(13,14647097636781151133702),(14,119860593524871),(15,123703179010133),(16,119860593524883),(17,657604719426961424),(18,140204712845519),(20,14429618321),(24,77380661434360918514786424),(27,108314244595845),(28,66800826099900788803485832),(29,140200551833772),(30,50583239294995),(31,123709689479301),(37,1876181),(39,34088551882759),(40,2089185),(41,262464748901864310168371920935),(42,1040451373978804359),(46,9335047914476721348704),(47,136901614182452),(50,7637843850511506276487),(52,102266460979345),(53,9740317738225044078596),(54,12349218951),(55,3173137230899041058820),(58,116009349562505),(64,968375087236694163),(66,67),(67,14899929235),(69,4058752127205888040982),(71,1139536614907363414),(73,5192920849231073920082206341783653),(74,1098978924459884596),(75,97315302375479),(76,67103315809224227145515142),(77,572010484829118496),(79,257522056647699677509469937670),(81,77380034168461628520775712),(83,16979255381),(84,15503990999),(85,1349336659091540145284924876972799051866382340),(86,17614360247760827874246398087079804932),(87,9335083923479846879284),(88,1153060607928934588),(89,1040432681274720391),(90,15101255893),(91,604171565252566992884712636468),(92,1098995421161300116),(93,1139547059529613432),(97,1751958533391704108),(100,712789),(102,46733271146501),(103,1153061709118496990),(104,10000425012),(106,117107988783156),(107,10000310324),(109,14295408692),(110,117107988668468),(111,954845044417790005),(113,8486466161333767291013),(114,32040260853936719080628262),(115,140204712829133),(126,860288146155643045),(127,122060220711059),(129,950360687451996212),(130,1117010915222388856),(133,77380661434358720095813794),(134,9335065932723656384674),(135,896320791733747847),(137,7342632904284024512564),(146,1098998719897100436),(147,12684894270),(148,140202833797267),(150,572010484829167648),(151,9335169517714041733240),(152,14631444613),(153,17614339903451804111510816558892253223),(154,9372085527150213128245),(155,1031427681042202664),(156,140203236565190),(157,140754602909886),(158,8302025743298712887456),(159,122060489285815),(160,127008023134391),(162,69823015346208),(164,1071982619355881648),(165,9408979010358152437922),(166,140204712960188),(167,77380034145966727443644582),(169,140204712902839),(172,572010482681323537),(178,3020234784),(179,633901772789241148365995319316),(180,1130525566690705558),(181,7181353014),(182,1148541614467727558),(183,123709756711120),(184,1040449725517136039),(185,3173222820734921252885),(186,16913473632),(189,55529028624425),(190,69521647307025666718875780),(192,15101255878),(193,117110337618053),(195,1008923970584100949),(196,722988418740655753939327975428),(197,10773348923201055662084),(198,105015642783906),(199,95119098552372),(201,1144040762948034725),(202,92919806599220),(203,125905154768936),(204,1040455773166641329),(205,125905692565556),(206,140204712927439),(207,125905155432500),(208,774711505958502453),(209,1026915284316102788),(210,139649050722388),(211,1026915284114505781),(213,571987392802971689),(217,76472860080287563211505719),(218,572013781216280623),(220,136349576364152),(221,2039860),(222,68916593605952107541200932),(225,116556286443604),(229,729663413110751364),(230,572017632728244265),(231,74961333744809005164724276),(232,819750800968704134),(233,140204712927415),(234,1035923583082487942),(235,1035927981531652230),(237,36574064813484140019458089),(241,53332421566496),(242,4685860351023115575332),(243,454896551270432809),(244,468430991934496847),(245,954863736451006548),(246,1139547060267827320),(247,105016045478050),(248,1842030525804879918),(249,1148557008569114656),(250,140204176105638),(251,14362280022),(252,828762947891413044),(257,828759099466383400),(258,1139541562978214096),(259,139103322161238),(260,954863183070994486),(261,9408979005958091751510),(262,262470492148165809932799000625),(263,53330340814865),(264,6510051376),(266,139103322226893),(267,76171329655755785862004884),(268,14905446623357610328096),(269,1098979475155214388),(270,1040455223410622626),(271,134154714497157),(272,1126020867820282043),(273,102266259734690),(276,3911173669917072728105),(277,7315234848),(279,752167665607172197),(280,12396648917279309037584),(282,727940178971566247381821734952),(283,1144053407936053374),(284,15503483006),(287,262470492037476332793393168428),(288,544994385696464934),(289,68010194889089859217137797),(290,9445881505702342918306),(291,9408852910117939150934),(293,74960116151608252793233461),(294,17614360195764928077464281604348329988),(295,140202431144086),(297,1148544913673740498),(298,963852242866847796),(299,1139528367697166352),(301,127008761110663),(304,113260906021007),(306,76472970769809782392668201),(307,139104664338552),(308,9003029042996780089491),(311,463926290647785513),(315,127008023117969),(317,127008962355252),(319,1139536058171293783),(320,1139534415615606868),(321,1099004218328096973),(322,1031441974760751156),(326,6328060360181297961070076001270360651977022056877330660638724),(328,55528894382125),(329,12282388532),(330,12550823988),(331,12013690932),(334,9002857885865209913396),(336,15504023759),(341,3837386693624248025165),(342,103916265316404),(343,103916265185332),(344,101715899752500),(345,103914923008052),(346,846777896022474804),(347,1148548762098589886),(348,9002857885867223187508),(349,9002839868169239298100),(350,9002857882567748780084),(351,104465886789684),(353,1008875592206434356),(354,1139532216055480416),(355,9371981942711529709673),(356,9408956492909435781240),(359,17282053276055325211179734345282011140),(361,100615448461398),(362,959370087072161844),(363,631419242512218195991316447394),(368,101717107875892),(369,12416639028),(370,1153045213020946568),(374,12416524340),(375,1148557007630123060),(376,16711622708),(378,1116994424628641845),(379,117110270623796),(380,9002857885867223064628),(381,1076417492459233350),(382,140754602934447),(383,973052911028459847600014983206),(384,463926289976598566),(385,123709488275639),(386,414377898989232148),(387,1031441968183820340),(388,16913187028),(389,139103590695117),(390,118211594543254),(391,9371959417022582866041),(396,16711860310),(400,16711860436),(401,139100906020916),(402,139100905906228),(403,8523053362375193296982),(404,1153035866635477154),(411,855785096552194183),(412,9408979010358152020020),(414,1148522920622260386),(415,1134981879599726676),(419,4095636594410358423596),(420,1135033565236371561),(422,16711950388),(423,140200551743650),(425,1035947774888738918),(426,1153060607929073883),(431,80273342496835),(432,3557105681),(433,15053115172981817532478),(434,17114800343),(435,140203236532400),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(443,959370087072415796),(444,1459221259950268420),(451,38387490413872933589631015),(452,8486515701484524347494),(453,4161085457),(454,1026937277165666436),(456,9150611947249232846868),(457,69823657405496341939281973),(458,1468220762757849094),(459,139103724937380),(466,626468994656157425334517776436),(467,77380587633839737316589620),(468,1035945575865442438),(469,9408979014205905846324),(470,77078282337941328869294242),(471,981897982156128310),(479,6510067772),(480,134155922612429),(481,9334710100518767632471),(482,125909182636167),(483,1153061708313092311),(484,1148554259388268664),(486,7932829615108083712054),(487,1139537163924217958),(488,69521647351997886754103337),(489,923326993851793540),(490,138553499295956),(491,932334193106534532),(492,1139533865389334624),(493,34088820334630),(494,986377388634980484),(495,1139536064413335652),(496,262472608211071987804788867116),(498,1139536064412590180),(499,53332622811168),(500,4685968447862754230310),(501,3837386691972967055367),(504,1002768005627685544232784904196),(505,9335034403677772824780),(507,2150158271677774314969489547411488),(509,140202833731774),(510,1761487),(512,1153060607929049303),(514,64078381673879059237888041),(515,1139537157682937943),(517,1148557008301646014),(518,454896551404675113),(520,1148544913673683120),(522,1134959888427548726),(523,140203236565127),(524,1130521714037350462),(525,3959857172),(526,9445881521099062771887),(530,4464575975085928947734),(531,16711950549),(533,66527634841684),(534,127008023158919),(535,1153060608196386869),(538,1139528367697477686),(542,108311694327940),(548,140754468741339),(552,16980549684),(553,140203236565207),(555,16443416628),(556,1040401339421220919),(559,16443547700),(562,120960574963764),(563,125906363392052),(565,139103322210519),(567,9002857885867558862900),(569,17181712591),(571,16980386014),(572,9002839870917078843444),(573,17114259508),(574,120960574849172),(577,136903426236500),(578,34088551882774),(580,117112082825268),(581,118211795779636),(582,9002839868169843277876),(583,1139514621251829812),(584,1022420481855488052),(585,1022418281489924148),(586,16442359860),(590,9408979010355668992052),(591,140204712501300),(592,1148557007965880372),(594,117112082309172),(595,52232909922324),(596,1139548160047980764),(597,140203236565158),(598,270246217769164845),(599,101165808263220),(602,118207835955252),(603,81922609545268),(606,7748326147773932134452),(607,50583239622709),(612,9408979015304477073461),(616,4685968447862754172966),(621,16711852084),(624,6510329941),(626,968375085693034548),(631,116558232870965),(632,5704810549),(633,100617059221556),(634,311992929939422362203222278210),(635,262473513798528459466831339524),(636,626473526762809309505466318900),(637,1148557008099885108),(638,9371959419221404950654),(642,15503843494),(643,1148557008703864884),(647,136904298651700),(651,9150404803663116795957),(653,4685968444013792444464),(660,123709756727446),(661,9335088446873300566118),(663,1153061707440644256),(664,2576128492271862535370161540005929),(666,21103644608692307258302842932247756832),(668,968354193227153462),(670,123154966773793),(671,262473816140686350512724017158),(673,257522057164208510473557360676),(674,53329871052817),(676,1153061709118496958),(677,77380661434355422500200610),(680,129757741613220),(693,14430101639),(705,53330475032593),(712,633902377325937933076073472041),(713,279256165937225769),(715,200118431744044),(724,981902929958592674),(729,1648386740299874350),(737,8486529217774857560160),(738,1144045712428351662),(751,17614360203194986091019809019274780693),(782,4685941425713019543593),(783,828762946816958515),(786,1013428126007877695),(788,3837314625581896466439),(789,55531041890345),(797,69822142816288),(803,1153060608667254972),(810,1139528917520408738),(814,38387453524891684802445374),(832,1769950938648330244),(833,15369609380),(836,1751958533056086060),(837,1823994134176776196),(838,3318039),(842,3350793),(844,8301967182757513920662),(850,3350807),(851,4058752127206894788649),(853,1819512527802261548),(854,3252517),(855,9445868003702574022860),(856,1819512527668027438),(857,139103590449316),(859,3252519),(860,141304223744096),(861,5192928284428424283132887354212540),(863,1769972931565568044),(865,1783483730447679532),(866,127008962683044),(867,1819512527466643500),(870,14352044320389790793794),(872,14942340130748496445506),(874,212945636320753039272520499204),(876,262473514278206863475046973444),(883,3318087),(886,144297005627753958997277645950011090026500),(887,14610298737421724516418),(891,3318097),(892,9335169515514951745656),(893,12349341831),(899,77075810226508334890238102),(904,80273342496875),(908,1026900988382969956),(909,954843394345042004),(910,138548264091780),(911,1143994578694602878),(912,963850593599782998),(915,1008886589873487968),(916,9335183041157240832120),(941,140204712976574),(947,114905475432480),(952,15503909011),(954,123707407655048),(955,139103322087600),(957,1139531666433941652),(971,6510256181),(977,3837377668281373466665),(984,1035945575193837702),(988,46733271162933),(1003,2150098844208105591415721020260358),(1008,9335178535360133562461),(1011,3837377684775725506565),(1012,1117012568181407864),(1013,15369773189),(1015,1116972980930379896),(1033,441403896880578610),(1040,1000287592003346619396503273478),(1046,140204712976567),(1058,31435797989182994966487072),(1060,222108462850094),(1065,51682885672982),(1066,69825297276990),(1067,130857387319462),(1072,1035927981732978822),(1073,17114521810),(1074,10134519894),(1075,123709488226454),(1078,130306355789908),(1079,123707407384712),(1084,9445881522746182525024),(1092,1139544861513105604),(1096,127008023134358),(1099,9445881522748867313852),(1101,17114521735),(1102,4464575992130506661895),(1106,123707407655060),(1107,64984448745712030623129641),(1109,30240126828564),(1110,16712114228),(1112,1116974629257904180),(1115,1143996227424780340),(1120,968383332164452484),(1121,1121514517064499335),(1122,29140078297108),(1124,8522967772538641825847),(1126,963872030854643752),(1129,13758939272),(1133,14430126215),(1134,9150404785519160893462),(1137,544992186539229222),(1141,69825498669118),(1143,950360688727212182),(1150,1144045712428294318),(1156,14942159966418610733060),(1157,32989040254996),(1159,1121512867863625780),(1161,69822679760934),(1164,13758922888),(1165,14295867528),(1167,105007051849766),(1170,1153061709319880926),(1172,55528894382085),(1176,32989040255012),(1177,968375087236792486),(1178,572010484829143110),(1183,34088551882790),(1185,468429892288651341),(1188,9999671349),(1191,69822679785510),(1192,544996034964398118),(1194,13960265863),(1196,9335169517714511872120),(1198,140753461969069),(1202,14698602646),(1204,572010484829167686),(1209,1157564204669730870),(1214,53332018757652),(1218,572008833883758630),(1220,53332153114644),(1221,53332622876704),(1225,140203706245310),(1226,1153061709319880894),(1228,30240126844950),(1230,9482747984896851370134),(1232,572013781216305193),(1234,5071216486275903656476699322957944),(1237,16711852216),(1238,101167351988359),(1239,9371900798748634554406),(1242,101165137272968),(1243,1035929079432134672),(1244,16712106167),(1256,463901001746030614),(1257,1098996520874180756),(1264,3557163040),(1265,936844940499099784),(1268,9408979018605227597986),(1270,127008694296791),(1271,16711983287),(1275,314470321470415540720478142508),(1280,4161241105),(1284,1153045214095081632),(1286,101165808402565),(1287,16711983288),(1288,16711950520),(1296,1148541614467629206),(1305,139103590695076),(1309,1153060608197230779),(1310,15101116552),(1311,69827176546359),(1312,134155788370125),(1322,17282012711237326575327518455906025508),(1324,824247802385203332),(1329,77380661366784932395278498),(1330,6510067760),(1331,121502545199136),(1332,1153061706232332450),(1333,69825297080375),(1334,3837386668332997222436),(1337,1153061709319749822),(1338,139103590686896),(1340,495452590638030889),(1345,53332421550148),(1346,69825498669088),(1347,572010485097603104),(1349,1153061709319692478),(1354,3837386691973973729321),(1355,3837386693623241170985),(1356,15503999183),(1358,77380661434362020106969276),(1359,139102516822221),(1360,9335169512216416673912),(1363,1116972980796063751),(1364,13289160849),(1366,14899929223),(1371,2072825),(1373,4021795574921199894572),(1379,140204713033950),(1381,1153061709319749815),(1383,140204712902846),(1384,262463237818372264576912883718),(1388,468430992672219143),(1389,17114833145),(1392,3837386691975785865248),(1393,138553432137854),(1395,486445941273698372),(1399,69825297104955),(1400,8523595835),(1401,4464575966839121977352),(1406,140203236540631),(1407,468430992873545735),(1408,140204712845502),(1410,108312969494662),(1414,1148555359436914878),(1415,127008023158934),(1419,140203236311206),(1420,968378385771675814),(1421,4685941425714160394281),(1423,100616052572296),(1426,1819512527265275936),(1428,12282134673),(1432,1819512527466668073),(1438,118211594346631),(1444,468430992873914404),(1446,463926292258414633),(1447,127008023117960),(1448,136354073288824),(1449,544994935452770340),(1452,118479379365666524575940649),(1454,122408425186410819356295234),(1455,1004420928631717972),(1456,8523287566048020906046),(1459,1148536114828992690),(1460,1026937276561793160),(1461,436895898266763281),(1464,114362967720069),(1465,127008492937366),(1466,1026937276561686660),(1468,8523413684433464918150),(1469,13960265861),(1470,10067542161),(1472,122060220588167),(1476,17114800372),(1479,122060489285782),(1481,56628540227631),(1484,140202431144134),(1485,140203236540614),(1486,1035953266741813289),(1487,515044718053547161498277707908),(1494,1067410293204492356),(1495,122060220809399),(1497,17114800312),(1505,382836208453361669),(1517,140752589668512),(1522,454893802491289620),(1524,5704704053),(1525,140752589668572),(1527,69825498636373),(1530,69823015346224),(1535,3557179412),(1536,3691421716),(1543,1153061708313141438),(1545,140203236540623),(1551,69822679785494),(1557,139102651064525),(1558,118211258417287),(1559,1153061707238989887),(1561,69825498415159),(1568,130857387614374),(1570,29140078370836),(1576,81917643251765),(1579,14966071388),(1580,6509994032),(1581,15101100168),(1582,12818587708),(1584,140204712960220),(1595,16711852215),(1602,727940178971584252433408524294),(1604,119859586490514),(1609,828750302433935505),(1612,828744804741554312),(1621,127008962699430),(1625,1144032512986611838),(1631,3557064724),(1632,14315123789751604518916),(1635,123155436830816),(1637,10256777048639016419346),(1644,55528894308372),(1645,141303956013140),(1647,8486529194685113376822),(1656,1008926177124515936),(1657,140754468847821),(1661,122060220588179),(1662,1153060608197394608),(1663,454892702778335252),(1670,14765695109),(1675,101165808377992),(1676,463904850171043881),(1679,29139809861649),(1681,959367886438203525),(1690,968375087236645000),(1697,468430991934283783),(1713,3136266277794537988117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749552 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ca14ec0d10539 0x1c4005435981f6 0x2ce14980b280e3 0x2a1bac04b0f85) (w 0x1dc419341ff83fe 0x56c3934327890e 0x1d0400f87348703 0x5544d643cb8e6e)) (q (w 0x7c3f443ef85c6 0x14e41ee850f04aa 0x34425b83d307ae 0x229400a82c101ae) (w 0x14f21f7c2e307de 0x35c08c807702b6 0x3cc1f782e302aa 0x1ce41718c9280ef))) (q (q (w 0xfbc0aa80f302ae 0x344036838087f3 0xb8c0ab873907f2 0x1de0ad807707de) (w 0x2c20abc4470409 0x18b454e40b18cee 0x1efc0088434840b 0x72e04181ca8703)) (q (w 0x6c44cc80e10931 0xf341608b7906a6 0xdac1e1872106de 0xf4c1ee83d706da) (w 0xdac0c043c38016 0xaac0ac828c87df 0x2a545a682cf0156 0x1c9c18087e714f2)))) (q (q (q (w 0xf0c245871b07de 0x6c4243835f0e22 0x2aa4011800b0afe 0x14cc55b87ef06d2) (w 0xb045bc83530e32 0xf741eb836f06d6 0x182c444402387a6 0xaae05f8bfe8157)) (q (w 0x10f41e6894913a5 0xd4e38e860d002a 0x1c840088ab70fd1 0xf4c1ee83d706a6) (w 0x10f4244871d002a 0xf321a9c01506da 0xd4c1f981cb0046 0x541eb83d307ba))) (q (q (w 0xdbc21e871d0156 0x72e064842a8047 0x882123c4ff048d 0xf3c29542218c6e) (w 0x2ce17180b286a7 0x44a1afc04b0755 0x19ac2a5411385c6 0xe9631f83a486d3)) (q (w 0x2a037c08500dd 0xeae31182f385e6 0x2a13ec27d0015 0x63c00541918322) (w 0xba6174800a831f 0x2a13cc2790015 0x20c005407d80fa 0x1e603c800a8107))))) (q (q (q (q (w 0x2a0cac1950015 0xb8400542e785ce 0x6fe0df800a85c3 0x2a0e0c1c10015) (w 0x71c00541c98392 0x7160e2800a838f 0x2a176c2ed0015 0x7ec005405f80be)) (q (w 0x806100800a83f7 0x742005c1fd0015 0x7640ea41d183b2 0x68e0ec81a283ab) (w 0xbd20d0c1d90341 0x20c1db41d983b2 0x45408b820283fb 0x45e12f81d0822b))) (q (q (w 0xbd614982e306ed 0x16d411c836b0ae1 0x18a211cc71f06de 0xa8e151809f0bd2) (w 0xdae17380f30305 0xdbe173808303fd 0x24ca1bbc447169d 0x115c15e43b785ce)) (q (w 0xf0e0e28022857b 0xf3613e82790445 0x3a435480030315 0xc5418d868d0d12) (w 0x6dc15282a70d62 0xa1c1658173059a 0x38e00980e28317 0x1b620dbc0830771)))) (q (q (q (w 0x1fe2152cc4519b2 0x3dc01142a78a02 0x8a165cd170242 0x1f409042cd80e2) (w 0x3dc076802287a7 0x3c4075802281ef 0xb641a181d487af 0x8c3b8829b0102)) (q (w 0x47c03d808300e6 0xf342eb434381f6 0xfbe5c081d487bb 0x16ac2f3891f0ccd) (w 0xfe60d886a7152a 0xeaa1ffc2f3141d 0x7242bb44038cde 0x3ac05e43a38746))) (q (q (w 0x85c10f81250472 0x7d42b988570bf6 0x2f62da83a30c9a 0x68202fc05f0c41) (w 0xa641e640eb8326 0x49617383b70402 0x35a0c9c37d1231 0x85e08d812103b2)) (q (w 0xeaa10fcd230595 0x65415a42398ce6 0x22b402f42b581ae 0xb2e174862080bf) (w 0x75204ac4570129 0x21840ff425f84be 0x3f4100437d8406 0x88a07ec2dd05b6)))))) (q (q (q (q (q (w 0xcf414c82dd037e 0x9f4101433d8e0e 0x10c079837c876f 0x121c00987b1006e) (w 0xde04182f3001a 0x27bc0e28c7702f9 0xee2021c083001a 0x10c1be80630ba2)) (q (w 0xbcc00681ff0406 0x17a0bec3ab0106 0x18c1008233034e 0x345ba838d0752) (w 0x17e0be808305e6 0xe3606d8cc7023d 0x75c0788949023d 0x69c10982330402))) (q (q (w 0x1f041ff805f071a 0x5f404182f3001a 0x3f202fc487006e 0x5f402f8a590086) (w 0x1d941798083006e 0x3243fd4037890e 0xe2c39c40439356 0x6c44a782f080bf)) (q (w 0xdc02182eb0f82 0x2e2201bc00d103a 0xdc413882504ce 0x209201bc617090e) (w 0xdc411848707b2 0xbc01688aa806f 0x2cc435583da805b 0x3f40ff402f84e2)))) (q (q (q (w 0x3c60e280710087 0x2aa0bec04b0b85 0x142467840ab8a6e 0x1834162847e834f) (w 0xfd420e41d788b6 0x167c1028641091e 0xbba133c4510c5a 0xbce41283d90eca)) (q (w 0x79c4a885df19b1 0x207c3ec881b07a2 0x1fea1c5c31d103a 0xe2c630842f099e) (w 0x34643e08245044a 0x33c2d5832b103a 0x1d9428483c714e6 0x206a067c62d07b2))) (q (q (w 0x32c65f817f085e 0x33c67880e70ff6 0x209417983d9004a 0x1fec05f81d6819f) (w 0xc741ec8be91216 0xb140d3810a83af 0x943b2860d01ce 0x191c1948a8a834f)) (q (w 0x12ec43c859f087e 0x75c3e080cb060a 0x1fec0128765063a 0x69e41283d9034e) (w 0xe8a09fc509027d 0x63c10141d78b6a 0x7060e080570446 0x8a112c04b0691))))) (q (q (q (q (w 0x5e00b801d0042 0x2bca00ec4d5099a 0xc7425f402184ea 0xb160cb8550848b) (w 0xbce3f583c50045 0x4fc5c7811106f9 0x316c582837f09be 0x6dc04183a11182)) (q (w 0x446094844709fe 0x4fe208895d0759 0x8a0e0c1c103f5 0xf0a194c07100f2) (w 0x11ba07ec0fd0322 0x34423c4191831e 0x4240fc434981da 0x642084c2e1038a))) (q (q (w 0x64622882e1064a 0x1efa1bfc0371015 0x5ca1c5c7bd0012 0x128c409438d8656) (w 0x209433581a68747 0x13dc1f8824c8753 0xc221d6c32d0d56 0xb9c69a43c383a6)) (q (w 0xa161768284878b 0x7210ac215002d 0x1f32085c10b033a 0x42a1e8c01505de) (w 0x199a085c4ff0ce2 0x1e5c3e043db8b56 0x3f414d8b6687e3 0xd0c19e827d022a)))) (q (q (q (w 0xfc417380fb078a 0x3f65f48083002a 0xff407a824f002d 0x6dc0868110822b) (w 0x111c3388beb0a5a 0x44627f8015021b 0x9400e40fd81fa 0x43627f810c849f)) (q (w 0xc745ff861f077d 0xb9c07d8343017e 0x30411383ac8687 0xac0ad89e1077e) (w 0x1ef418e890b1262 0x1fec3e888010686 0x5408680fd0ffe 0x4363cb837e81fb))) (q (q (w 0x74c1c5434381fa 0x81c18441d38612 0x3f41a1801f075b 0x1ff40ad81f28687) (w 0x16ac11743c5900e 0xcac13589950402 0x56c18e83bf13c2 0x8be403866b05ce)) (q (w 0x2ffc49489090d55 0xa441f8c31d077e 0x8bc3de82871a86 0x1ffc3e88801078a) (w 0x3f43fc80830ff6 0x2b2a07ec0510686 0x4ea117c66b18ae 0x1a0c26c83bf0656))))))) (q (q (q (q (q (q (w 0x8bc3de893102ee 0x53463083130976 0x201c09dc7fb0cd6 0x3f42bd80510ffa) (w 0xeda07ec3430ffe 0xbbc002418f831e 0xbbe07e8015045f 0x1d840c384e309f5)) (q (w 0xbbc07e83090012 0xdc42fe80b68687 0x2de22f85510a9e 0xbea088c1110685) (w 0x24c1dc42fb871e 0x111c338820718b6 0x240418285101a 0x241a18111101e))) (q (q (w 0x15ec406409381fa 0xd0e13c82028223 0x29c1e7835f0221 0x24c07e8309002a) (w 0x56c0f1409385de 0x8ac1f68aba814f 0x4463e88b53037a 0xbb40ff806316e9)) (q (w 0x5dc1be80130106 0x9fc2998ae10222 0x56c053880703e6 0xbb404187f90ffe) (w 0xbbc04987fb01fa 0x1ff41af88068027 0x1d7407e80130af6 0xdf2009c0930ffe)))) (q (q (q (w 0x2d22031c1ff00c6 0x5dc0cb87fd0af6 0x316c0db837100c6 0x24c3ff8013088e) (w 0x11ec07e82ed0106 0x142400b401381fa 0x8cc01d82d68127 0x20c173836f0402)) (q (w 0x1541b6403b838e 0x94c510803f08c6 0x1f3201fc9ed073e 0xda444b405597d2) (w 0x3f62da866b13d2 0x5c41938b990261 0x16d462081d70106 0x4c57e85fb073e))) (q (q (w 0x71c0fa80fc8263 0xe6c2868016837b 0x33cc0de87bf0992 0x324184866b124a) (w 0x4c400985b5002a 0x99c1e38016837b 0xc220f1c0250cd6 0x4c40de80150a0e)) (q (w 0x5401d41318026 0x6a40a7403b8026 0x1454286893f04fa 0x1d6c492832b069e) (w 0x5440385b50cd6 0x4c401d87bd0026 0x53e28388068077 0x4c400a80130076))))) (q (q (q (q (w 0xe3c0b486628077 0x27442c8832b01c2 0xe3c1fc41319a32 0x5a624b849b0bee) (w 0x75201ec0c50079 0x43c33382df04c6 0x14dc185410f8bfe 0x22c19583da837b)) (q (w 0x5b2045c1b105a2 0x1094045838f0bee 0x13fc0b480e109fe 0x5a607a81688117) (w 0x126a045c57f0115 0x43e07d8baf021e 0x11c467f84c306f1 0x31422a803d0516))) (q (q (w 0x82c18440038006 0x2e743ad8830818b 0xea20b6c03b0b02 0x12820eac31d0422) (w 0x2b3c1ae83130d76 0x140ad866b08a2 0xcac0ea864d0586 0x7ce22987c283ab)) (q (w 0x1f120fac2830291 0x290400b41f383e6 0x8ae07d82be8417 0x30c03786d70005) (w 0x12412081df02f2 0x2f0c57989d10362 0x126580883a8007 0xc024875b00a9)))) (q (q (q (w 0x754160832b0076 0x114c0244055890e 0x1be01d857f02da 0x2b3c01282670125) (w 0x15400280938cd6 0x156195801500de 0xa32037c0c31981 0x14cc47183010fce)) (q (w 0x30e0d88a79169a 0x1ba001c57f0005 0xcc419686bf16b2 0x1bc116821080df) (w 0x6c40ef80270006 0x314408857f15e6 0xec195864d0192 0x24a001c05503aa))) (q (q (w 0x2094405866b034e 0xcac00180150192 0x206c229837e8007 0x1f342fb8bae80ab) (w 0x19c420584ff0cc6 0x1efa037c0030656 0xc00f806f0786 0x24e11981a080df)) (q (w 0x19c42da813f0a91 0x22c41d413f888e 0x13fc33285b50117 0x5b601d86710816) (w 0x5e6406808f0611 0x16ac2da838914f2 0x19c4195816d181e 0xc00f806f0076)))))) (q (q (q (q (q (w 0x17d4319820a8007 0xfc3318b9d0bda 0x19c401d801509fe 0x4fc1c4406f87f6) (w 0xec00a857f00de 0x4fe56587c280df 0x45a0b6c00314c9 0x209208bc4ab082e)) (q (w 0xec067c0cf0cd6 0xd5410a416d82da 0x67627f8671033a 0x69e1ad81550a5d) (w 0x7560b680030ce2 0x5b40ea80090759 0x2bf42f780fc83ab 0x160400a84531062))) (q (q (w 0x45c3e141df8076 0x15fc1a287c48417 0x5b40ea806f0076 0x82c2238a628423) (w 0x160400a82110b6a 0x75403786710076 0x4a4179420b82da 0xc0d383888253)) (q (w 0x75401d86710afe 0x45c406400382da 0xb04001803f034f 0x5b400f806f0416) (w 0xec00a81d50b02 0xa241b985428007 0x5fc0f387a30bce 0x33c3cb822e80df)))) (q (q (q (w 0x12720b6c03b002a 0x543cb84e109c6 0x5b41c5880b0612 0x19ac67e416d8012) (w 0x9d439e844b1076 0xec0b6857f173a 0x123a0eac00304d6 0x82e0a681e30b7a)) (q (w 0x84600a8be9000a 0x2f92098c5130261 0x4c44148049071a 0x20d2024c03b0012) (w 0x16142c3882b03b6 0x20ec11488308263 0xc09880490cd6 0x84411780498076))) (q (q (w 0x138c6174131802a 0x2fa42478187077e 0x2400a814d0626 0xb3c17f41db8cd6) (w 0x14cc2d987e70e1e 0x76c4068b4d14f2 0x203c40883090362 0x9b413880cf0262)) (q (w 0xb0400380030c9a 0x4c6004803b03aa 0x53410583131261 0x536064883b101e) (w 0x4c42bf81dd173a 0xc01d801503aa 0x3f630580fc8263 0x2c3400b85ed03e9))))) (q (q (q (q (w 0xa843ad8ae31326 0xec3268537022e 0x4c42da800304d6 0x28a0eac16d0582) (w 0x5c2c9859f06a2 0x2b1c1e3832b09c6 0x19ac012875b03c6 0x5ca051c5b504d6)) (q (w 0x76e2068be50696 0x7540518831000a 0x240988003002a 0x141a0eac03b02da) (w 0xc2408b83df03b6 0xc00a81d5018a 0xb0400481310ab2 0xec067803b02da))) (q (q (w 0x5b62258276819f 0x16042ac81df03e5 0x3f440641d58076 0x540ea87bf0612) (w 0x20c207ec03b0b02 0x28e00a84530146 0x28c2ac81a70189 0x4c406480fd0582)) (q (w 0xec00180cf0b02 0x4c4067858100aa 0x28e09480558076 0x19c4051813f1061) (w 0x7c0bc805509fe 0x18ac1e840a380aa 0x9b418e806e818b 0x1bc24e800480df)))) (q (q (q (w 0xc01d8015018a 0x74c02a84ff0146 0x93c630406f80aa 0x3f441d83891052) (w 0xec037857f0b02 0x1142037c055003e 0x93c0858c610092 0x22c0378055002a)) (q (w 0xd9c01d805500de 0x12602a800304d6 0x77401f814d1051 0x54024857f0b02) (w 0xc01d806f00aa 0x17741b98bac807f 0x11341b383890186 0xf2c047826507be))) (q (q (w 0x9b401f88110612 0x9ac326861704ea 0x154338801f0006 0x201c001c06f0076) (w 0x1261078734807f 0xc3de8153007d 0xc3268b5f007f 0x2d7c0b4803a80ab)) (q (w 0x1ffc02a80030c9a 0xa7c1d140558006 0x5fc0b3809f0222 0x31843fe889d0a66) (w 0x14841f384bb03d2 0x201c335803b0a3e 0x11ec271815b0006 0x1ef401f80030ffe)))))))) (q (q (q (q (q (q (q (w 0x15400187fb0ff2 0x8a409d87fc807f 0x15600188010076 0xc44102812b002d) (w 0x123c1a78a69052a 0x15424f8451074e 0x54316866b05fa 0x1be001803f0ffe)) (q (w 0x201a017c02f0431 0x122037c00300de 0x1774189832300d2 0x167c02a8451040a) (w 0x1fec01d80150cd6 0x5c403843f0006 0xfc037850d0a2a 0x201a01fc0030ffe))) (q (q (w 0xc01f8049905a 0x1a60bf82a280ab 0x15600180550f79 0x1d6c195831d0b25) (w 0x15401f8003100e 0xc00a814f0076 0x1ffa01fc051007e 0xec01f857f0092)) (q (w 0x10fc0a440498006 0x74412c8993002e 0x12ac2da8049022e 0x1ff409c839b082e) (w 0xfc2bf87ff0b02 0x5a001c0030076 0x3c001403b899e 0xfe06c8022801f)))) (q (q (q (w 0xec2024c0831235 0x13144044051873e 0x494040832880ab 0x28fc0b5406f838e) (w 0x5a040c58b0b0e 0xb4340408b8876 0x332c0b9869d08ea 0xf41438085009e)) (q (w 0xf600a806e805b 0x540a580e70591 0x27e46d802280df 0x634111829905b1) (w 0x23f41ee40a3802a 0xcec0c6843f0b46 0x259416c80170682 0x17c42f98499061a))) (q (q (w 0x3417482cb020e 0x268442740c3802a 0x10e42228016818b 0x38407d88dc819f) (w 0x42e0b183d281fb 0xc3424b84b30fd1 0x9437c806e8223 0x1be550884a804b)) (q (w 0x88a08bc965002d 0x542474129802a 0x4c600a8a588257 0x16a209cc015074d) (w 0x5427c413b802a 0x52600a821c827f 0x6320a6c0150671 0x5403a414f802a))))) (q (q (q (q (w 0x52e00a814a80eb 0x44a0a9c01503dd 0x5432a4113802a 0x5e600a83a482cf) (w 0x29a20c6c0151181 0x5409241a7802a 0x74e00a83cc824b 0xcf20e0c0150381)) (q (w 0x5410541d5802a 0x76e0698328802b 0x77631784b10c91 0xd1443185f7021d) (w 0x31c36a410f8a26 0x2132063c2870182 0x212c18e80251866 0xf6173803c804b))) (q (q (w 0x5120efc95908d5 0x21340f1c15b063a 0x168c13e85d683df 0x4940df80a30b8a) (w 0xff407a808305ce 0x1a0c03d80ea824b 0x32c1c880eb8326 0x1fa4092806f100a)) (q (w 0x7bc3e5896516a2 0x1fba037c0f507fa 0x454043843f16e2 0x7ce04185131136) (w 0x64a0fac82300de 0x218c08a808700ea 0x2f9441781158a26 0x9601288050196)))) (q (q (q (w 0x7d4012810f0f95 0x2d3a012c82300de 0x25944488b5100ea 0x96012877101ea) (w 0x2e642fd8b5102e1 0x77a037cb9b162e 0x212c01280fd10ce 0x67442540fd909a)) (q (w 0x6da012c02501fa 0x1ba07ec4330732 0x32c4be406f873e 0x43e24187bc8197) (w 0x2adc0b8c1e3109d 0x2adc06187cc833b 0x97c16d40c3833a 0x188c46185f3133a))) (q (q (w 0x3407d82eb1372 0x34062883a833b 0x6743e680c3156e 0x2adc0ba8ab70186) (w 0xc2012c02506ca 0xd0434c40318cd6 0xd5c19a853e8187 0xe7403240c5863a)) (q (w 0xfe069803e80cb 0x51c0a18a9f1349 0x1be416e88ef0e52 0x1fbc42581c500ca) (w 0x60c10f811f01a6 0x21340ae812d100a 0x20c1738025102a 0x1960f787cb01e6)))))) (q (q (q (q (q (w 0x3cc03289b50e81 0x20c0f787cb05ce 0x36455380c480cb 0x1d045be80bf01a6) (w 0x2014025882f0a8a 0x20fc3f6815b17de 0x1940128815109a 0x1960f787cb01e6)) (q (w 0x16ec219895d034d 0x212c335814b0df2 0x31603280490792 0x57c036803f0245) (w 0x316413a874100fe 0x2012036c0c503b2 0x205403680c58192 0x3c401f406d804a))) (q (q (w 0xc442540d3823e 0x2054062806500da 0x76c10f4031804a 0x1961738161114a) (w 0x1dd2036c0ed0651 0x4bc42540d98106 0xc4411802502c2 0x3b602588308063)) (q (w 0x3c606080ad077d 0xc2091c2e50771 0x1f32096c1710472 0xc40968c770472) (w 0x4b466d83aa825b 0x4b601884030062 0x5c4097cab70061 0x4bc63b87cc8287)))) (q (q (q (w 0x181c5c480310286 0x6c44d7412f8062 0xc400687ff021e 0x50c56d83088287) (w 0x94018812d025e 0xdfc2138030825b 0x5d2097c025025a 0x4bc3ff810f0366)) (q (w 0xc4006812d06fe 0x940fb80c9004a 0x961e7883a801b 0xc62b180530ac9) (w 0x14e00b822103a5 0x43e41e800f101d 0x4b63df800f0f9d 0x4be427800f102d))) (q (q (w 0x50e405800f104d 0x51e408800f108d 0x2fd20a5c3810f99 0xea0aec31b095a) (w 0x4cc4a7403b89ae 0x3c40641338666 0x14045ed41719066 0x138c5b0417592e6)) (q (w 0xccc4a783930352 0x304c2e082b68307 0x22e220808a833b 0x10340bb86c51061) (w 0x72c0b541b39262 0x72e0e5881083a7 0xfa20efc003046d 0x15fc2d781ad066a))))) (q (q (q (q (w 0x32142d68394835b 0x1ad436386e70062 0x5f43fd40318d7e 0x209c05a880882fb) (w 0x39c12341ef801e 0x206433684470a4a 0x77c1ec801100ba 0x8a02ec00d03de)) (q (w 0xc404408d811a 0x13a40f4852083eb 0x1efc05a87bc83d3 0x15ac07f802283ef) (w 0xec1c1813b0a22 0x116c3bd8481099e 0xe7c0c140ff8c1a 0x81661580fe8307))) (q (q (w 0x20c021836b05a5 0x205a105c1c705ce 0xdda103c37f040e 0x31c5ff42118106) (w 0xccc0278287010a 0x1ddc1898096818f 0x84410340978162 0x189418e8a008163)) (q (w 0xb9c07d810b0e7a 0x42c06387c48217 0x81c058800d021e 0x1f040c181428163) (w 0x2c4006881d007a 0x5bc00b403d840e 0x111c51e80490736 0x2c601e80370106)))) (q (q (q (w 0x482085c1350611 0x15d20b7c11d03b6 0x42a030c1c900c2 0x121c00680b10006) (w 0x9400640b1807a 0x2c601e80b1090e 0x1efa021c0f30085 0xe0c193410b8416)) (q (w 0x20c1cf842d03fa 0x92a085c10b0307 0x52a0e4c72f02be 0x42e006810b090e) (w 0x8040aa826b13c1 0x42c17381c7043e 0x78c058410b8106 0x80608581db8ab2))) (q (q (w 0xc7462e875b1031 0x82e0c185590162 0xcac0ce8993002d 0x146405e81a9127e) (w 0xfc2da80490216 0x20642ac80b103ae 0x2f20c1c1830416 0x2ffc07280bf0352)) (q (w 0x3b41438519063a 0x15640588843109e 0x340c180110216 0x94428d40bd8402) (w 0x106c005813304d6 0x7940b9802d02ee 0x244c46481a90ff2 0x72c11b833302ba))))))) (q (q (q (q (q (q (w 0x156405880830612 0x3414380bd0006 0xc06588088017 0x2c1cf81fd06e2) (w 0x342ac80b1017a 0x71c021400b83b6 0x2f4184404385ce 0x2c402184348163)) (q (w 0x2e05e800b0106 0x13ac4c48d6310a5 0xff408b404392d2 0xe7c46980b181ea) (w 0x2e00580bd8106 0x24a407840cb9076 0xa44042831d17fe 0x2b424240e5850e))) (q (q (w 0x242c07089290182 0xdfc0b0831d0a2e 0x3b44a4829101ca 0x21430b80cb0396) (w 0x3400882870582 0xa4404283f0815b 0x11a440b805d050e 0x15ec29983eb1022)) (q (w 0x43c143804b02e2 0x176006800b015a 0x1b610f806d02dd 0x34a032c06506fd) (w 0xb9c04180e30262 0x174056c00b0296 0x58428b405d801a 0x307c07280e106fe)))) (q (q (q (w 0x3b40e586171292 0x9400680110296 0x32e006805d0016 0x1240db82fb0d5d) (w 0x13ac290867b0852 0x17432686170a32 0x12c0058225004a 0x44036815501da)) (q (w 0x19406582e7001a 0x31c02e40658196 0x17600680ad00ca 0x17400980c91011) (w 0xe1a032c00d0016 0x13ac4c2865b10aa 0xaac28b406d8666 0xa1c30b8c1f01c2))) (q (q (w 0x3403683d902c2 0x2c18480250296 0x2b6032805d001a 0x26c29083e707ed) (w 0x2bc40ad8a85063a 0x72c032808509d6 0x3641ec4065801a 0x174006830900ca)) (q (w 0x1972032c0ad05ce 0x7c44fb8b5d06c6 0x242c20d88210986 0x23ac0b9818b005a) (w 0x57440887f9010a 0x13c4078287036a 0x4c03288190666 0x81c006800b00ba))))) (q (q (q (q (w 0x15ec0c5402d80ca 0x20443fc81b5005a 0x20641998287101e 0x2c02e801300ca) (w 0x1e5c3fc4013801a 0x13e02e8065005b 0x19402780d91015 0x34009814b05ce)) (q (w 0x13dc57f868a8027 0xcb411386c7049a 0x56c1df80c106ba 0xa1c5c98847010a) (w 0x24c4485802b107a 0x4b4005800f063a 0x7bc0068013090e 0xae006801308d2))) (q (q (w 0x13e0098487018e 0x231413980bf0391 0xc202ec00d0c2e 0x3fc299803f008e) (w 0xcbc02e8375153e 0x56c1df835d066a 0x1f143e680f5063a 0x2c2438081009e)) (q (w 0xc6015801308b6 0x31a027c1f70f81 0x13c02ec013090e 0x11a400984870062) (w 0x1e5c3de402b8056 0x13e015805d0063 0x1964048be90259 0x4c0078487009e)))) (q (q (q (w 0x5d2027c00d0056 0x1f3400987c102c2 0x3c032804f00ba 0x4c243802b001a) (w 0x15ec3dc833e8057 0x4c243800d007a 0x5f201ec083063a 0x13e006800b17d2)) (q (w 0x2d424382a708ed 0x4c01e804f0f72 0xf601581e3063a 0xac66f804b0061) (w 0x1002018c00b001a 0xebc01887c112e6 0x337c041819301fa 0x2c006803d0f9a))) (q (q (w 0x2022018c02b0026 0x4b4163804b17d2 0x121c005802b0062 0xae0068013001e) (w 0x2c058843f0249 0x4c015800d001e 0xaa40bf83748017 0x2fc005831d1216)) (q (w 0xae20287bc8027 0x4c3cb81e30f79 0x3430b81d9023e 0x300409640138016) (w 0x47c05f84870026 0x2c006861703b2 0x83c397401381ea 0x2c0f1831d0063)))))) (q (q (q (q (q (w 0x1d1201ec01300fe 0xf441e812d0042 0x1ec03980230ee2 0x121c009806700fe) (w 0x4e006800b001e 0x1fec361801b17c9 0x32ac58783151036 0x6a40d7881d0b26)) (q (w 0x6ac4d0833301ea 0x50c40f815d129e 0x121c04280130f82 0x1d0a009c00d0016) (w 0x59c014831d041e 0x116c0058b3d007e 0x347c39a401b8026 0x2df40ad87970016))) (q (q (w 0x3ac3fe402181f6 0x3c3cb800b19b2 0x2c401080bf001a 0x1d9a01ec01b0026) (w 0x37c02083b302b6 0x2dcc03a84e30042 0xf43b8839f0282 0x6e00d801301f6)) (q (w 0x121c23481670829 0xd8439c40218582 0xf607d800b16fa 0xa940de81ad1039) (w 0x336441280cd1036 0x2fc20d831d09e2 0xf8c01087fb007a 0x4c160816b0162)))) (q (q (q (w 0x6c006800b090e 0x2c13680188037 0xf6306812e8033 0x13e4048055097d) (w 0x15640480550609 0xc3400b803d0171 0x3ec006848708b6 0x3c413831d009e)) (q (w 0x3ec00d800d12ca 0x924568403d8026 0xfc023835706ba 0xb040b5800b010a) (w 0x15418e80bf090e 0xf405f815b063a 0x34007801b104e 0x643eb40138026))) (q (q (w 0x6e0058c45010a 0x4f42938443002d 0x2a01ec5010302 0x31c3e6403f86c2) (w 0x9144034047890e 0xc0c294803d0976 0x4c0b080f5008e 0x42f386ec807b)) (q (w 0x31145ff87c5014a 0x31c011801b0836 0x283402c80bf063a 0x7640a4886f023a) (w 0x58407a80850c2e 0x2040098181071e 0x600684870016 0x33ec0b080750235))))) (q (q (q (q (w 0x6e2808baf01ea 0x54458c841f04c1 0x11e67d80991912 0x33c01c80910039) (w 0x37c01980470486 0x14a42ff801b09de 0x41818cfb175e 0x58407a8181007a)) (q (w 0x472000c0130a02 0x185c0ec812d18a2 0x4ba01ec00b001a 0x13f401c8091003a) (w 0x37c02380330486 0x6c29485ff09de 0xf41818cfb175e 0x5842808001063a))) (q (q (w 0x3c243818101ea 0x8a000c013001a 0x30b2009c07b0ee2 0x3ac5ce401b80e6) (w 0x234a00ec00b001a 0x6c00e8013073e 0x4006800f0162 0x20ec13788308003)) (q (w 0x9bc1f2400f8016 0x34005800f004a 0x5ec406400f8002 0x4e02580010016) (w 0x4c008831d0365 0x34005804b001e 0x3e00680010296 0x7941a98177072d)))) (q (q (q (w 0xc11b800b1342 0xc2400087f9001a 0x5fc0f240138002 0x2c3fc801307ca) (w 0x3400182370716 0x6e00780010612 0x21541a3840f1269 0x26841998a6b0cb6)) (q (w 0x6ac00d84eb02ba 0xc0058309046e 0x4007837f0716 0x4103401b801a) (w 0x26841a98135003b 0x14641c5800b0612 0x3c001801b061e 0x1fe2007c001001a))) (q (q (w 0x1cda00dc0010096 0x336401f80bf1652 0xf940058001001e 0x440b800d0036) (w 0xce02583e48037 0x6e000810d0035 0x6e00d85190039 0xef42f3828914a9)) (q (w 0x9b40bf806903ce 0xc740ad89e101da 0x2c0048085014e 0xdfc006801b0022) (w 0x1fc58f40398002 0x33643a180bf02c6 0x4400580ed007e 0xe4007800d0036))))))))) (q (q (q (q (q (q (q (w 0xe61f0851e801f 0x56c00c81650136 0x2bc44008085063a 0x2c000837f09d6) (w 0x2400780031012 0x48a00cc00d0036 0xfc12b816100fe 0x3c33b8001088e)) (q (w 0x6c004800f100e 0xca007c019001a 0x3400785810002 0x3c2c080ed0016) (w 0x4c00cc00b001a 0x3c2bf802508b2 0x6418481df0016 0x29d2009c00d0002))) (q (q (w 0xdfc3f583970126 0xc24012814b0026 0x34007857f0002 0xc22009c0190016) (w 0x3c2c0801307ca 0x400680190016 0x400c802c8027 0x18bc13486488037)) (q (w 0x2c141f9823b0536 0xe5c54c83850342 0x1604064886d0156 0x6418481bd0c16) (w 0x94009853704b6 0x34005857f0002 0x6c00e402d801e 0x10c1bf401b805a)))) (q (q (q (w 0x1ff44068833003e 0xc00982c10036 0x400785810032 0x14c2000c00d0016) (w 0x3ec04a400b9092 0x41918a3a801b 0x4e0008284801f 0x414b80d50575)) (q (w 0x6e00083068033 0x3600080db0019 0x7ec0ff8153066d 0x7600081c505c2) (w 0x422f87e1016d 0xb600082ec803f 0x9e40e080d10045 0x124c09583230082))) (q (q (w 0x166451982c50922 0x80a019c001032e 0x3f4041868300a6 0xdf201ec001032e) (w 0xf201fc02300f2 0xcc28c804b07aa 0x2c2009c013005a 0xce000845f0782)) (q (w 0x1201ec57f14d9 0x15fc45340418002 0x20243ff80438666 0xac4157801e808f) (w 0x1cf407a80290832 0x419981590086 0x13e34180b0803f 0xf413a80290e89))))) (q (q (q (q (w 0x43c02781770562 0x16640258047003e 0x63200fc0010066 0x126c027819f010e) (w 0x1ef407a84e109c6 0x7e000804b003e 0xe5407486a50dd1 0x16b42af828f15b2)) (q (w 0x73430e891305a2 0x632023c3330362 0x4140888499096a 0x1a0c35985fb070a) (w 0x1d02027c0011466 0x77425e405382b2 0xee40c6813b08c6 0x117c03f844b0326))) (q (q (w 0x41402980010b32 0x13c0cf82b1055a 0x7c3e58001109a 0x7e08a80130082) (w 0x1acc2fd8385013d 0x422f821b1466 0x3440c683b880ab 0x19c3a2811f0896)) (q (w 0xf40f08cb304ea 0x42bf81b10086 0x56443289b680b3 0x5dc0cf8059021e) (w 0xc019804100aa 0xc202cc0010096 0x34414e8b7d0626 0x154556819f0046)))) (q (q (q (w 0x56c4c5800509c6 0x117c02c87bd01ea 0x14a018c0010096 0x21340cf81cf02be) (w 0x40028015009e 0x4c00f80310f96 0x9ac1f18b9e803f 0xd6c5ae819b033e)) (q (w 0x13140ad8b25016e 0x1042cc812b030e 0xccc03f844b13c6 0x1efc0ac873702be) (w 0x4c40880031032 0x205402587f90a32 0x4e000801f000e 0x124403883430255))) (q (q (w 0x86c1cb8a33007e 0x14000819708be 0x101a00fc001005a 0xccc58d80319192) (w 0x13c2bf8030809f 0x12c24383090666 0x12018c4870296 0x121c00f803103be)) (q (w 0xc600080130096 0xc4009804b0189 0xc600081ba8027 0x32418c40138026) (w 0x16ac0ab8004809f 0x1fec0fa801f039a 0x14e000804b0026 0x4025890f1421)))))) (q (q (q (q (q (w 0x4a42dc815680b3 0x9ec0028677001e 0x201402987ff0002 0x4c02587fb00b2) (w 0x14e00082ba800b 0x34202cc0010571 0x406a405d8002 0x19e00080d680cb)) (q (w 0xa5a034c00101b9 0x445640718002 0x1d6000845080e7 0x117a03cc00108ad) (w 0x4149407b8002 0x24e000819a8123 0xc9204ac0010565 0x423240998002))) (q (q (w 0x29600088b0813f 0x11ba055c0011199 0x448740ad8002 0x2d600084788163) (w 0x123205bc00108f5 0x409540b98002 0x31600084928183 0x127a063c0010929)) (q (w 0x409c40cb8002 0x33e00084a4819b 0xbe2068c001095d 0x426d40d38002) (w 0x35e00084e481ab 0x4fa06cc00108cd 0x40a640dd8002 0x38600088b681bf)))) (q (q (q (w 0x622071c00105a9 0x405740e58002 0x3a600081f8815f 0x44a075c0010205) (w 0x417b40ed8002 0x3f6000825481e3 0xb8a07fc001096d 0x417841038002)) (q (w 0x36e00080da8217 0x5e2086c0010699 0x40cb41118002 0x456000829c8227) (w 0x652059c0010165 0x403b41178002 0x46e000835880ef 0x4da091c0010435))) (q (q (w 0x417a41258002 0x4be00082b48257 0x642098c0010691 0x40c741338002) (w 0x4de00082bc826b 0x52084c0010211 0x411540158002 0x10e02188228003)) (q (w 0x1c402e80af0251 0xbcc007807184ba 0x19dc057ca7502ae 0x81c55b80430253) (w 0x10400980050192 0x1c4179401f803e 0x544138a7502ae 0x1ae400780c9040e))))) (q (q (q (q (w 0x7c00280410026 0x8c02e811c802b 0x7e37d80d107ae 0xcc1bf407182c2) (w 0x5600a8013103a 0x32404781290081 0x1600280150082 0x143e08973015d)) (q (w 0x102009c0410026 0x140258013086a 0xc2402780ba800b 0x560fa88048027) (w 0x2062019c1431045 0xca027c8150006 0x48c011408f806e 0xb9c089807b01b2))) (q (q (w 0x494089801d000a 0x24c051401d800a 0x14081811b00aa 0x15600281070082) (w 0x4a045c08b0139 0x6a009c30903be 0x6e02a80050582 0x13ac04d80a70a69)) (q (w 0x33406182808137 0x19dc00780050952 0x24c04c80ac801f 0x1fec0b0800f01ba) (w 0x1ec31d81650136 0x74400801b00ee 0x1402580f30206 0x15402580150612)))) (q (q (q (w 0x3e00d80c9010a 0x1600789ef0009 0x812007ca99002d 0x76020801b81b6) (w 0x11c3ff816d0055 0x143de87fd0b02 0x2da41d080fe8057 0x140168083023e)) (q (w 0x7407a802b0097 0xac00e88048057 0xeec1c183d68057 0x36c03f844b16fa) (w 0x2ac02ac1590e6e 0x45c1c1804480f7 0x4d40af83d70112 0x20c024801f023e))) (q (q (w 0x1ec02a804581b6 0xae01587bf0ff2 0xac3fd801d1015 0x38c0698022803b) (w 0x57c00f402b80f2 0xcac02585830e6a 0x3408381030002 0x1a408b8052801b)) (q (w 0x3400e404980f2 0x12e0818044801b 0x9d40798c990e6d 0x12c0d1835d006a) (w 0x4ac08180b90626 0x1dc04880db01e2 0xaa01ac00500f2 0xb740df81c50182))))))) (q (q (q (q (q (q (w 0xb9c0488133029e 0x3401a87f88057 0x40405a400d803a 0x424024802300ca) (w 0xd603c809105ce 0x343fd80211015 0x6345ba400d803a 0x20c016812f022a)) (q (w 0x7c093801d800a 0x250c106401f805a 0x1384291835b09da 0x1d400f4021862e) (w 0x3419984690082 0x56c0108c32803f 0x8619988eb098a 0x6dc08f809500c5))) (q (q (w 0xb4041801d16e6 0x138429184e30852 0x10403a820902b6 0x34234801f01ea) (w 0x138c5b98828803b 0x3d400284e10042 0x340408047000e 0x8fc2984047803a)) (q (w 0x18ec29184ed1286 0x56c542816509c2 0x7402387c3098a 0x140068081000e) (w 0x5640b6873a803b 0x7400f8581173a 0x160405e401f800a 0x7400f87c319be)))) (q (q (q (w 0x6345b4401d800a 0x20c08f805d00ce 0x10c40e401f800a 0xb400f404382da) (w 0x17a023c0f508d2 0x1f0402383330086 0x211200ec00d003a 0x6645a740438986)) (q (w 0x45c01f8203018a 0x3e4077810500ce 0x7e0168083003e 0x28410b805d0119) (w 0x57c03f80290896 0xd6c0ac826b0e82 0x208c07a87cb0666 0x208c0ad8469003e))) (q (q (w 0x25f200ec01d001a 0x1f40af8119017e 0xa60338022803f 0x3ec041811f00ba) (w 0x3a201fc10905ce 0x40c08d8b7307de 0x41c27084e3008f 0x2d4076849a80ab)) (q (w 0xfa02ec0750206 0x17e00e800d00aa 0x16c11e850b0115 0x2b401181a300ae) (w 0x1d402e813101a6 0x9d418987390082 0xfc1ad835704d6 0x3ec00080e90656))))) (q (q (q (q (w 0x1403b80910206 0x1cda000c01d00be 0xdcc5b58865003e 0xc4c18b820d025e) (w 0xefc276835b0a46 0xb40c384c502b6 0x23ac40887d5101a 0x76002880b0666)) (q (w 0x1f5400e85810041 0x20540068811101a 0x7600280011016 0x71406080fd00b1) (w 0x4cc0a782dd037e 0x40c048804100ea 0x2d74005401f81e6 0x18ec021818709da))) (q (q (w 0x20343ea801f0b02 0x202c03b8a871022 0x205400e87bf000a 0x42c000c00d0002) (w 0x600080730c42 0x112005c1b109a1 0x1b4000400d805a 0x422c87fe803b)) (q (w 0x4064801d001a 0x2b9c0c28596801b 0xed41b880e51692 0x1adc3848235071e) (w 0x1bbc36684290d5a 0x29c1f385210106 0x13ac2bd853303d2 0x52c13f807703a6)))) (q (q (q (w 0x7aa00ec005090e 0x3fc16d8053022e 0x7401280b3038e 0x52c008802d0122) (w 0x1d40648085090e 0x3dc015401d8082 0x7440287cb06d6 0x3400080410192)) (q (w 0x3411c8040801b 0x4dc10981a2801b 0x764aa811103a2 0x17ec22e837b001d) (w 0x72007c09f08fa 0x2a6421985fd16f6 0x3c01d85050736 0xe2007c839000a))) (q (q (w 0x5142d785ad063e 0xccc2be800b15de 0x20bc41f800f02b6 0x29427580050582) (w 0x2e00080110192 0x2e40d18a671a19 0x244081807701e2 0x44052800b0f96)) (q (w 0x3427580850082 0x1400080c9018e 0x59431d809a8017 0x32440087d102b6) (w 0x2e000800b001a 0x121c190400d81aa 0x2e000800b001a 0x600580370001)))))) (q (q (q (q (q (w 0x35c0908a0d0599 0x2e016816101ea 0x2822006c097002d 0x433b844702c2) (w 0x428c82070082 0x11cc224800c801f 0x3600080410cee 0x340a5810300e1)) (q (w 0x360078001090e 0x10424381ed0001 0x4086800d001e 0x20cc02280028003) (w 0x4002802d105e 0x45c07580ce801b 0x20c08f8865001f 0x7e016801d81b6))) (q (q (w 0x20c08f800f0371 0x4423480a5005a 0x47a007c041003e 0x13d425380bf0106) (w 0x56c270804315c2 0x15ec00580f5011e 0x4c2998007028e 0xb400680150192)) (q (w 0xa2003c001001e 0x2ab4041811f010e 0x1c426851301ea 0x3c00a8013005a) (w 0x143406f40078002 0x32c0d3803b002e 0x752005c0e70cd6 0x12405c881905a6)))) (q (q (q (w 0x24403c803501b6 0x13a006c00105ce 0x36000800d007e 0x5400182c70011) (w 0x1c2ac800d0096 0x2132006c001000a 0x1c0068001016e 0x1c05e883c800f)) (q (w 0x8a006c0011032 0x20c067811f00c2 0x6407580c5005a 0x540d280e100f2) (w 0x40168007107a 0xa006c00d0192 0x5e006802d003a 0x5c00180110081))) (q (q (w 0x7cc426400d801a 0x5e0068001102a 0x3c0e184870025 0x40068007002e) (w 0x6c40c40078062 0x406a884d0022 0x3600088090082 0x2e006800b0081)) (q (w 0x400a80b11765 0xba005c00d0016 0x1ba4373869500d6 0x2d34013804d072a) (w 0xf41808af3152e 0x1c0b881470362 0x2a006c0050002 0x144087400f88d2))))) (q (q (q (w 0x9d4541800d06e2 0x10a420482310da2 0x2c9429180430dee 0x2426284e102b6) (w 0x1c00580010b02 0x2409687f5108e 0x1c00088330b02 0x2c02a80050016)) (q (w 0x240278033000e 0x2c42688330b02 0x140038001001e 0xe3c54b883c801b) (w 0x1c41981810152 0x4b402780050002 0x20cc42685810012 0x2c00280070002))) (q (q (w 0x14040234011801e 0x13c008800701f6 0x213441985810012 0x3c0038001001a) (w 0x5a2000c0050016 0x1f2c03788390a26 0x3c00380010006 0x3c0008003102a)) (q (w 0x15f403788388013 0xc41788150012 0x1400780070002 0xc064800a8007) (w 0x188001016e 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h32 h44 h58 h59 h62 h64 h76 h79 h100 h108 h116 h120 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4118,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1040 u116 116),(R u101 Z1940 101),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u100 Z186 100),(R u120 Z1227 120),(R Z2167 u108 108),Z3319⟩,⟨Z554,(R Z1470 u157 157),(R u79 Z2415 79),Z3756⟩,⟨Z899,(R u100 Z1752 100),Z2662,Z4016⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1073 85),(R u101 Z1998 101),(R (R (R Z3102 u108 108) u116 116) u123 123)⟩,⟨Z404,Z1305,(R u37 Z2278 37),Z3427⟩,⟨(R (R u76 Z616 76) u108 108),(R u14 Z1517 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3868⟩,⟨Z930,(R u100 Z1800 100),(R u120 Z2794 120),Z4036⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4157,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),(R u100 Z2050 100),Z3205⟩,⟨(R u14 Z465 14),Z1341,(R u14 Z2336 14),Z3519⟩,⟨(R (R u14 Z695 14) u142 142),(R u79 Z1596 79),(R (R Z2562 u58 58) u178 178),Z3915⟩,⟨Z968,(R u37 Z1875 37),Z2849,Z4056⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1167 85),(R u121 Z2102 121),(R Z3259 u123 123)⟩,⟨Z512,Z1422,(R Z2381 u78 78),Z3644⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 (R u1 Z1666 1) 37),Z2613,Z3998⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4123,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1049 21),(R u37 Z1960 37),(R u121 Z2976 121)⟩,⟨(R (R Z297 u69 69) u78 78),(R u57 Z1242 57),Z2188,Z3323⟩,⟨Z558,(R u85 Z1487 85),Z2420,Z3810⟩,⟨Z904,Z1757,(R u37 (R u21 Z2719 21) 37),Z4021⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4141,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1078 21),Z2011,(R u57 Z3118 57)⟩,⟨(R u1 Z414 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3488⟩,⟨(R u79 Z657 79),(R (R Z1550 u78 78) u96 96),(R Z2484 u108 108),Z3898⟩,⟨Z936,Z1817,Z2804,Z4041⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4161,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),(R u100 Z2055 100),Z3209⟩,⟨(R u14 Z477 14),Z1358,(R u14 Z2347 14),Z3525⟩,⟨(R u79 Z771 79),(R Z1601 u96 96),(R (R Z2567 u58 58) u178 178),Z3982⟩,⟨Z972,(R u37 Z1880 37),(R u120 Z2888 120),Z4060⟩⟩,⟨⟨Z153,(R u85 Z1171 85),Z2117,Z3291⟩,⟨(R (R Z534 u12 12) u15 15),Z1429,Z2387,Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R (R Z2619 u59 59) u179 179),Z4002⟩,⟨Z1017,(R u37 Z1908 37),(R u57 Z2928 57),Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4127,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R u121 Z2980 121)⟩,⟨(R u79 Z335 79),Z1256,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u76 Z597 76),Z1496,(R u79 Z2426 79),Z3822⟩,⟨Z921,Z1782,(R u101 (R u85 Z2745 85) 101),Z4026⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4146 u62 62),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1085 21),(R u100 Z2042 100),(R u121 Z3138 121)⟩,⟨(R u65 Z437 65),Z1328,(R u101 Z2311 101),Z3496⟩,⟨(R u14 Z677 14),(R u32 Z1558 32),Z2488,Z3904⟩,⟨Z945,(R (R (R u100 Z1865 100) u108 108) u116 116),(R Z2829 u56 56),Z4045⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1142 21),(R u57 Z2067 57),Z3227⟩,⟨(R u76 Z488 76),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2366,Z3560⟩,⟨(R u79 Z775 79),(R u32 Z1620 32),(R Z2590 u116 116),Z3986⟩,⟨Z983,(R u101 Z1889 101),(R u120 Z2905 120),Z4081⟩⟩,⟨⟨(R u76 Z175 76),(R u32 Z1193 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3298 120)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u76 Z1436 76),Z2399,Z3668⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,(R (R Z2641 u116 116) u123 123),Z4006⟩,⟨Z1026,(R u37 Z1913 37),(R u121 Z2933 121),(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1064 85),(R u101 Z1988 101),Z3091⟩,⟨(R Z349 u69 69),(R u121 Z1274 121),(R (R Z2220 u108 108) u123 123),Z3412⟩,⟨(R u76 Z612 76),(R u14 Z1506 14),Z2435,Z3854⟩,⟨Z925,(R u100 Z1796 100),(R u120 Z2790 120),Z4031⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4151,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),Z2046,Z3193⟩,⟨(R u65 Z449 65),Z1337,Z2325,Z3503⟩,⟨(R u14 Z687 14),(R Z1579 u15 15),Z2537,Z3909⟩,⟨Z957,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2839 120),Z4051⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1156 85),(R u57 Z2080 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z500 76),(R Z1390 u123 123),(R Z2377 u78 78),Z3635⟩,⟨(R u14 Z792 14),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2594,Z3992⟩,⟨Z989,(R u101 Z1895 101),(R u120 Z2909 120),Z4085⟩⟩,⟨⟨(R u76 Z181 76),(R u120 Z1215 120),Z2161,(R u120 Z3307 120)⟩,⟨(R u76 Z547 76),(R u21 Z1452 21),Z2411,Z3696⟩,⟨Z894,(R Z1735 u36 36),(R Z2646 u123 123),Z4012⟩,⟨Z1036,(R u101 Z1936 101),(R u121 Z2941 121),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4119,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u116 116),Z1957,(R u121 Z2973 121)⟩,⟨(R u100 (R u76 Z187 76) 100),(R Z1229 u96 96),Z2168,Z3320⟩,⟨(R u79 Z555 79),(R u85 Z1475 85),Z2416,Z3767⟩,⟨Z901,(R u100 Z1753 100),Z2700,Z4017⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4138,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨Z405,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3428⟩,⟨(R (R u76 Z617 76) u108 108),Z1533,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3870⟩,⟨Z932,(R u100 Z1801 100),(R u120 Z2795 120),Z4037⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4158 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),(R u120 Z2051 120),Z3206⟩,⟨(R u14 Z466 14),Z1352,Z2340,Z3521⟩,⟨(R u79 Z753 79),Z1597,(R (R Z2563 u58 58) u178 178),(R Z3916 u62 62)⟩,⟨Z969,(R u37 Z1876 37),Z2850,Z4057⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1168 85),(R u121 Z2106 121),(R Z3260 u123 123)⟩,⟨Z528,(R u76 Z1423 76),Z2382,Z3645⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u59 59) u179 179),Z3999⟩,⟨(R (R Z1014 u28 28) u148 148),Z1905,(R u57 Z2925 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4124,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1050 21),(R u37 Z1961 37),(R u121 Z2977 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R u57 Z1245 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u76 Z592 76),(R u85 Z1488 85),(R u79 Z2421 79),Z3816⟩,⟨Z906,Z1758,(R u37 (R u21 Z2720 21) 37),Z4023⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4142,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),Z2020,(R Z3129 u62 62)⟩,⟨(R u1 Z420 1),Z1322,(R Z2299 u173 173),Z3489⟩,⟨(R u79 Z660 79),Z1553,Z2485,Z3899⟩,⟨Z941,(R u100 Z1845 100),Z2806,Z4042⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4165 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1133 21),(R u120 (R u100 Z2056 100) 120),Z3210⟩,⟨(R u14 Z478 14),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2356,Z3546⟩,⟨(R u79 Z772 79),(R u32 Z1608 32),Z2577,Z3983⟩,⟨Z980,(R u37 Z1882 37),(R u120 Z2893 120),Z4062⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1182,Z2135,(R u120 Z3292 120)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u76 Z1430 76),Z2388,Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R (R Z2620 u59 59) u179 179),Z4003⟩,⟨Z1020,(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4128,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),(R u101 Z1985 101),(R u121 Z2981 121)⟩,⟨(R u79 Z343 79),(R u121 Z1265 121),Z2211,Z3351⟩,⟨(R u76 Z599 76),Z1500,(R u79 Z2427 79),Z3823⟩,⟨Z922,Z1785,(R u101 (R u85 Z2746 85) 101),Z4027⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4147,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1103 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z3143 121)⟩,⟨(R u65 Z441 65),Z1331,(R u101 Z2317 101),Z3498⟩,⟨(R u14 Z681 14),(R u32 Z1560 32),(R u57 Z2490 57),Z3905⟩,⟨Z946,(R (R u100 Z1866 100) u108 108),(R Z2830 u56 56),Z4047⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1143 21),(R u57 Z2070 57),Z3231⟩,⟨(R u76 Z489 76),Z1372,Z2367,Z3606⟩,⟨(R u79 Z776 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R Z2591 u116 116),Z3989⟩,⟨Z984,(R u101 Z1890 101),(R u120 (R Z2906 u116 116) 120),Z4082⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u32 Z1196 32),(R (R Z2142 u58 58) u170 170),(R u120 Z3301 120)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u76 Z1440 76),(R Z2406 u15 15),Z3670⟩,⟨(R u85 (R u65 Z873 65) 85),Z1729,(R (R Z2642 u116 116) u123 123),Z4007⟩,⟨Z1027,(R u101 Z1932 101),(R u121 Z2934 121),(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4133,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1066 85),(R u101 Z1995 101),(R (R (R Z3099 u108 108) u116 116) u123 123)⟩,⟨Z401,(R u121 Z1277 121),(R (R Z2221 u108 108) u123 123),Z3418⟩,⟨(R (R u76 Z613 76) u108 108),(R u32 Z1511 32),Z2439,Z3865⟩,⟨Z927,(R u100 Z1797 100),(R u120 Z2791 120),(R Z4032 u62 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4152 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),(R u120 Z2047 120),Z3198⟩,⟨(R u65 Z450 65),Z1338,Z2329,Z3505⟩,⟨(R u14 Z690 14),(R u79 Z1591 79),Z2541,Z3910⟩,⟨Z959,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 Z2840 120),Z4052⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1157 85),(R u121 Z2093 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z501 76),(R Z1391 u123 123),(R Z2378 u78 78),Z3639⟩,⟨(R u32 (R u14 Z793 14) 32),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2600,Z3995⟩,⟨Z990,(R u101 Z1896 101),(R u120 (R Z2910 u116 116) 120),Z4086⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u120 Z1218 120),(R Z2164 u108 108),(R Z3313 u96 96)⟩,⟨(R u76 Z548 76),(R u21 Z1456 21),(R u79 Z2412 79),Z3752⟩,⟨Z896,(R u100 Z1749 100),Z2649,(R Z4013 u62 62)⟩,⟨(R Z1037 u116 116),(R u101 Z1937 101),(R u121 Z2942 121),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4121,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1044 21),Z1958,(R u121 Z2974 121)⟩,⟨(R u14 Z261 14),Z1235,(R Z2169 u108 108),Z3321⟩,⟨(R u79 Z556 79),(R u85 Z1481 85),(R u79 Z2417 79),Z3773⟩,⟨Z902,(R u100 Z1754 100),(R u37 (R u21 Z2710 21) 37),Z4018⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4139 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R u101 Z2000 101),Z3105⟩,⟨Z406,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3430⟩,⟨Z618,Z1544,(R Z2482 u108 108),Z3871⟩,⟨Z933,Z1808,Z2796,Z4039⟩⟩,⟨⟨⟨Z87,(R Z4159 u62 62),Z87,Z87⟩,Z1129,Z2052,Z3207⟩,⟨Z469,Z1353,(R u14 Z2342 14),Z3522⟩,⟨(R u79 Z754 79),(R u79 Z1598 79),(R (R Z2565 u58 58) u178 178),Z3917⟩,⟨Z970,(R u37 Z1878 37),Z2858,Z4058⟩⟩,⟨⟨Z139,(R u85 Z1169 85),(R u121 Z2109 121),(R Z3262 u123 123)⟩,⟨Z532,Z1424,Z2383,Z3647⟩,⟨Z830,(R u37 (R u1 Z1677 1) 37),(R (R Z2616 u59 59) u179 179),Z4000⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1906 37),(R u57 Z2926 57),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4125,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1052 21),(R u37 Z1969 37),(R u121 Z2978 121)⟩,⟨(R u79 Z331 79),(R u57 Z1248 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3326⟩,⟨(R u76 Z593 76),(R u85 Z1490 85),(R u79 Z2424 79),Z3817⟩,⟨Z908,Z1763,(R u101 (R u85 Z2736 85) 101),Z4024⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4143,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),Z2026,(R u121 Z3132 121)⟩,⟨(R Z429 u137 137),Z1325,(R u101 Z2304 101),Z3491⟩,⟨(R (R Z669 u69 69) u78 78),(R u32 Z1554 32),(R Z2486 u108 108),Z3901⟩,⟨Z943,(R u100 Z1848 100),Z2823,Z4043⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4166,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),(R u120 Z2057 120),Z3211⟩,⟨Z479,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2358,Z3557⟩,⟨(R u79 Z773 79),(R u32 Z1609 32),(R Z2588 u116 116),Z3984⟩,⟨Z981,(R u37 Z1885 37),(R u120 Z2894 120),(R Z4063 u62 62)⟩⟩,⟨⟨(R u76 Z172 76),(R u32 Z1187 32),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3293⟩,⟨(R u76 Z541 76),(R u76 Z1434 76),Z2390,Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),Z2633,Z4004⟩,⟨Z1021,(R u37 Z1911 37),(R u121 Z2931 121),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1061 85),(R u101 Z1986 101),(R u121 Z2982 121)⟩,⟨(R u79 Z344 79),(R u121 Z1268 121),(R (R Z2217 u108 108) u123 123),Z3359⟩,⟨(R u76 Z602 76),(R u32 Z1501 32),(R u79 Z2428 79),Z3824⟩,⟨Z923,(R Z1787 u36 36),Z2753,Z4028⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4148,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),(R u100 Z2044 100),(R u121 Z3144 121)⟩,⟨(R u65 Z443 65),Z1335,(R u101 Z2320 101),Z3500⟩,⟨(R u14 Z683 14),(R u32 Z1562 32),Z2511,Z3907⟩,⟨Z954,(R (R u100 Z1867 100) u116 116),(R u120 Z2837 120),(R Z4048 u62 62)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1144 21),(R u57 Z2074 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z495,Z1375,Z2369,Z3613⟩,⟨Z777,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2592,Z3990⟩,⟨Z985,(R u101 Z1891 101),(R u120 (R Z2907 u116 116) 120),Z4083⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1199 32),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3302⟩,⟨(R u79 (R u76 Z545 76) 79),(R Z1442 u96 96),(R Z2408 u15 15),Z3689⟩,⟨(R u85 (R u65 Z875 65) 85),Z1732,(R (R Z2644 u116 116) u123 123),Z4008⟩,⟨Z1029,(R u101 Z1933 101),(R u121 Z2939 121),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1068 85),(R u101 Z1996 101),(R (R Z3100 u116 116) u123 123)⟩,⟨Z402,Z1288,(R Z2222 u123 123),Z3424⟩,⟨(R (R u76 Z614 76) u108 108),(R u32 (R u14 Z1512 14) 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨Z928,(R u100 Z1798 100),(R u120 Z2792 120),Z4033⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4153,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u100 Z2048 100),Z3200⟩,⟨Z455,Z1339,Z2330,Z3506⟩,⟨(R (R u14 Z692 14) u142 142),Z1592,Z2551,Z3911⟩,⟨Z962,(R u37 Z1873 37),(R u120 Z2841 120),Z4054⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1159 85),(R u121 Z2096 121),(R (R Z3237 u59 59) u191 191)⟩,⟨Z505,(R Z1392 u123 123),(R Z2379 u78 78),Z3641⟩,⟨(R u32 Z797 32),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2604,Z3996⟩,⟨Z1002,(R u101 Z1898 101),(R u120 (R Z2911 u116 116) 120),Z4087⟩⟩,⟨⟨(R u76 Z184 76),(R u120 Z1221 120),(R Z2165 u108 108),Z3317⟩,⟨(R u79 Z550 79),(R u21 Z1458 21),Z2413,Z3754⟩,⟨Z897,(R u100 Z1750 100),Z2651,(R Z4014 u62 62)⟩,⟨(R Z1038 u116 116),(R u101 Z1938 101),(R u121 Z2943 121),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4122 u62 62),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1046 21),(R u37 Z1959 37),(R u121 Z2975 121)⟩,⟨(R Z270 u5 5),(R u57 Z1239 57),Z2170,Z3322⟩,⟨(R u79 Z557 79),(R u85 Z1482 85),(R u79 Z2418 79),Z3774⟩,⟨Z903,Z1755,(R u37 (R u21 Z2716 21) 37),Z4020⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4140,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1077 21),Z2009,(R u57 Z3117 57)⟩,⟨(R u1 Z408 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3445⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1547 u78 78) u96 96),(R Z2483 u108 108),Z3872⟩,⟨Z934,Z1811,Z2797,Z4040⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,(R u21 Z1130 21),(R u120 (R u100 Z2054 100) 120),Z3208⟩,⟨(R u14 Z476 14),Z1355,(R u14 Z2344 14),Z3524⟩,⟨(R u79 Z760 79),(R u79 Z1599 79),(R (R Z2566 u58 58) u178 178),Z3981⟩,⟨Z971,(R u37 Z1879 37),(R u120 Z2887 120),Z4059⟩⟩,⟨⟨Z141,(R u85 Z1170 85),Z2112,(R Z3263 u123 123)⟩,⟨(R (R Z533 u12 12) u15 15),(R u76 Z1428 76),Z2385,Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),(R (R Z2618 u59 59) u179 179),Z4001⟩,⟨Z1016,(R u37 Z1907 37),(R u57 Z2927 57),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4126,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1057 21),(R u37 Z1970 37),(R u121 Z2979 121)⟩,⟨(R u79 Z334 79),(R u57 Z1251 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u76 Z594 76),(R u85 Z1493 85),Z2425,Z3820⟩,⟨Z920,Z1765,(R u101 (R u85 Z2742 85) 101),Z4025⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4145,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),(R (R Z2034 u36 36) u56 56),(R u121 Z3137 121)⟩,⟨(R u65 Z434 65),Z1326,(R u101 Z2310 101),Z3495⟩,⟨(R u14 Z672 14),(R u32 Z1557 32),(R Z2487 u108 108),Z3902⟩,⟨Z944,(R u100 Z1857 100),Z2824,Z4044⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4167 u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1141 21),Z2064,Z3226⟩,⟨(R Z483 u12 12),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2361,Z3559⟩,⟨(R u79 Z774 79),(R u32 Z1614 32),(R Z2589 u116 116),Z3985⟩,⟨Z982,(R u37 (R Z1888 u5 5) 37),(R u120 Z2895 120),Z4064⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1190 32),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3295 120)⟩,⟨(R u76 Z542 76),Z1435,Z2394,Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),Z2639,Z4005⟩,⟨Z1023,(R u37 Z1912 37),(R u121 Z2932 121),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4131 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1062 85),(R u101 Z1987 101),Z3052⟩,⟨(R u79 Z346 79),(R u121 Z1271 121),(R (R Z2219 u108 108) u123 123),Z3378⟩,⟨(R u76 Z603 76),(R u32 (R u14 Z1503 14) 32),Z2429,Z3825⟩,⟨Z924,(R Z1788 u36 36),(R (R Z2777 u56 56) u62 62),Z4029⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4149,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1105 85),(R u120 Z2045 120),(R u121 Z3150 121)⟩,⟨(R u65 Z447 65),Z1336,(R u101 Z2322 101),Z3501⟩,⟨(R u14 Z684 14),Z1571,(R u121 Z2516 121),Z3908⟩,⟨Z956,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2838 120),Z4049⟩⟩,⟨⟨(R u65 Z117 65),(R Z1154 u151 151),(R u57 Z2076 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z499 76),(R Z1389 u123 123),Z2372,Z3632⟩,⟨(R u32 (R u14 Z791 14) 32),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2593 u116 116),Z3991⟩,⟨Z988,(R u101 Z1894 101),(R u120 (R Z2908 u116 116) 120),Z4084⟩⟩,⟨⟨(R u76 Z178 76),(R Z1205 u56 56),Z2152,(R u120 Z3304 120)⟩,⟨(R u76 Z546 76),(R u21 Z1449 21),Z2409,Z3694⟩,⟨Z883,(R Z1734 u36 36),(R (R Z2645 u116 116) u123 123),Z4011⟩,⟨Z1032,(R u101 Z1934 101),(R u121 Z2940 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1069 85),(R u101 Z1997 101),(R (R Z3101 u108 108) u123 123)⟩,⟨Z403,Z1294,Z2276,Z3425⟩,⟨(R (R u76 Z615 76) u108 108),(R u32 (R u14 Z1514 14) 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3867⟩,⟨Z929,(R u100 Z1799 100),(R u120 Z2793 120),Z4034⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4156,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R u120 (R u100 Z2049 100) 120),Z3204⟩,⟨Z459,Z1340,(R u14 Z2333 14),Z3517⟩,⟨(R (R u14 Z693 14) u142 142),(R u79 Z1595 79),Z2557,Z3913⟩,⟨Z967,(R u37 Z1874 37),(R u120 Z2842 120),Z4055⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1166 85),(R u121 Z2100 121),(R Z3258 u123 123)⟩,⟨(R Z510 u78 78),(R Z1393 u123 123),(R Z2380 u78 78),Z3642⟩,⟨(R u79 (R u76 Z808 76) 79),Z1659,Z2606,Z3997⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1901 101),(R u57 Z2923 57),Z4088⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u120 Z1224 120),(R Z2166 u108 108),Z3318⟩,⟨(R u79 Z551 79),(R u21 Z1462 21),Z2414,Z3755⟩,⟨Z898,(R u100 Z1751 100),Z2656,Z4015⟩,⟨(R Z1039 u116 116),(R u101 Z1939 101),(R u121 Z2944 121),Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
