import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456051843126) (lf 57349) (lf 57349)) (lf 12684992677) (lf 14698586323) (lf 2089087)) (node (lf 6198790635083801870468) (lf 1396146124410372118) (lf 139103053766869) (lf 3326245)) (node (lf 118207768879251) (lf 2621502) (lf 1859683) (lf 3424597)) (node (lf 125905424130181) (lf 1794255) (lf 1648386740299874350) (lf 3506557))) (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 11879702671) (lf 52232641470535) (lf 1153061709118554302)) (node (lf 7674638256168252850316) (lf 136901614297269) (lf 9298154428528259072156) (lf 3178801)) (node (lf 101715631349911) (lf 125908377215173) (lf 1044961022799544484) (lf 3375457)) (node (lf 10847144912193109417990) (lf 13758931085) (lf 2056371) (lf 100065759117336))) (node (node (node (lf 13355786375) (lf 139653010145376) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 6241869851) (lf 3293443)) (node (lf 14295474323) (lf 16845889723) (lf 8523604055) (lf 3350935)) (node (lf 12684894365) (lf 12027664488512367419398) (lf 1044962122311188646) (lf 3424615)) (node (lf 1333091880732508196) (lf 16040730831) (lf 140754200363192) (lf 117658213859356))) (node (node (lf 40133852274697) (lf 20669964338) (lf 68725718605853) (lf 3358995)) (node (lf 1237015) (lf 516155) (lf 1585320401457348688) (lf 3424585)) (node (lf 123156108116112) (lf 44535120453641) (lf 1941613) (lf 3539315)) (node (lf 483375) (lf 123709085573321) (lf 68727732019293) (lf 1376296)))) (node (node (node (node (lf 1106053) (lf 139650191573046) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 14698569875) (lf 1720444884831944766)) (node (lf 95118293082253) (lf 101717107957911) (lf 139103322218709) (lf 3326247)) (node (lf 118209782145171) (lf 46734412161093) (lf 15436906723) (lf 3359063)) (node (lf 810742502202318980) (lf 6241787981) (lf 139654017630414) (lf 3408255))) (node (node (node (lf 1351813) (lf 139652204838996) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 1540278906820018198) (lf 141304359002361)) (node (lf 10109185075051814371347) (lf 101716973658265) (lf 6510338139) (lf 3375413)) (node (lf 3959660571) (lf 125907840311429) (lf 56631493189671) (lf 3514795)) (node (lf 100616656707719) (lf 8707854109071898083468) (lf 137454121795762) (lf 123155503644696))) (node (node (node (lf 11208417415) (lf 138553766936676) (lf 11208417415) (lf 11208417415)) (lf 3959873587) (lf 14832853203) (lf 3449251)) (node (lf 14295474329) (lf 139100906021045) (lf 123710025162959) (lf 3506497)) (node (lf 4228079639) (lf 113812943986823) (lf 128108608659657) (lf 3178861)) (node (lf 101716168335525) (lf 13893165199) (lf 8389615675) (lf 1277980))) (node (node (lf 79791760605864921497911300) (lf 12416622771) (lf 68725987057741) (lf 3408153)) (node (lf 1677910023) (lf 8523341879) (lf 193520556802128) (lf 3162443)) (node (lf 29139809902597) (lf 1477224663142154248) (lf 1639378441399271468) (lf 3424633)) (node (lf 1532079) (lf 114912724066449) (lf 1711436586065690716) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 125357748158536) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 186923151433810) (lf 141304358985951)) (node (lf 113809185431687) (lf 105015642742935) (lf 139103322218653) (lf 3457321)) (node (lf 1253401) (lf 55531042086981) (lf 1603340847750594628) (lf 3490135)) (node (lf 30239724216359) (lf 7315497029) (lf 1007699) (lf 83572547584016))) (node (node (node (lf 1543577607) (lf 136353804124246) (lf 1543577607) (lf 1543577607)) (lf 3288719401) (lf 122060220809414) (lf 141304291885280)) (node (lf 1728659) (lf 833265998702641304) (lf 69825498701903) (lf 3506485)) (node (lf 119859250946194) (lf 1026937276964839556) (lf 1612345298024710182) (lf 3342691)) (node (lf 127005875298439) (lf 5436465167) (lf 3080313) (lf 136349643374616))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 12282405043) (lf 14698569883) (lf 3383707)) (node (lf 12147990661) (lf 139100905971869) (lf 140202699579599) (lf 3227973)) (node (lf 1288081174635429902) (lf 127008023109831) (lf 128108608430249) (lf 3342701)) (node (lf 6789194545579406164104) (lf 8781650092566125265038) (lf 13946306041455445753914) (lf 98967321215016))) (node (node (lf 110511187370119) (lf 12685058213) (lf 51132995575837) (lf 3522841)) (node (lf 47830433718279) (lf 69823216705591) (lf 141302345490593) (lf 3293515)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 139104127393965) (lf 3539321)) (node (lf 3288702989) (lf 1728595) (lf 141304224768189) (lf 1474612)))) (node (node (node (node (lf 2483134469) (lf 138551887888456) (lf 2483134469) (lf 2483134469)) (lf 7449600047) (lf 121510330785989) (lf 140204578824415)) (node (lf 44533509398537) (lf 855785096552431766) (lf 139103053652125) (lf 3195179)) (node (lf 153933305790472) (lf 11953940565911115702276) (lf 130307766132933) (lf 3244381)) (node (lf 56628540153895) (lf 14832771277) (lf 679987) (lf 138548129792016))) (node (node (node (lf 4764917767) (lf 126458870415456) (lf 4764917767) (lf 4764917767)) (lf 3288670225) (lf 999917328870719638) (lf 3187075)) (node (lf 10537345171) (lf 4228341811) (lf 6376087639) (lf 3424567)) (node (lf 1279072873654468620) (lf 56630687899719) (lf 127008828350631) (lf 3506533)) (node (lf 1384489) (lf 7449862223) (lf 17181909224) (lf 98966515908636))) (node (node (node (lf 22541666164741) (lf 2080894) (lf 22541666164741) (lf 22541666164741)) (lf 12282388627) (lf 68725987057755) (lf 3178765)) (node (lf 810733705035399300) (lf 1135011022429847708) (lf 1144037465621446862) (lf 3227975)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 136904835670185) (lf 3342703)) (node (lf 8560118009301034123400) (lf 53331750395977) (lf 17114816731) (lf 117659019165736))) (node (node (lf 110511187370117) (lf 34638307680279) (lf 105181121517887267174711324) (lf 3522847)) (node (lf 5838659591) (lf 105015844192430) (lf 1153045214564941984) (lf 3293521)) (node (lf 99517413531813) (lf 745551) (lf 69826438291535) (lf 3375485)) (node (lf 11879686309) (lf 6107619411) (lf 1153060609606910140) (lf 116560447045686))))) (node (node (node (node (node (lf 155653) (lf 1490998) (lf 155653) (lf 155653)) (lf 11611185293) (lf 14295916691) (lf 69826438225983)) (node (lf 7379454317793297612932) (lf 1396149973036613654) (lf 121510733455517) (lf 3211559)) (node (lf 100615582834823) (lf 21475344432) (lf 6913040483) (lf 3473749)) (node (lf 125906229502117) (lf 14631420108) (lf 140203773452495) (lf 3539325))) (node (node (node (lf 13221568645) (lf 1736788) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 47834326425623) (lf 1153061709118423230)) (node (lf 7674638256168252850312) (lf 101717107875993) (lf 1826911) (lf 3211569)) (node (lf 12416458905) (lf 117111478853765) (lf 1062975421309026468) (lf 3408225)) (node (lf 100617059377319) (lf 15906611405) (lf 1859795) (lf 109961363914776))) (node (node (node (lf 10134610055) (lf 126459138850916) (lf 10134610055) (lf 10134610055)) (lf 3691421747) (lf 6376087635) (lf 3326211)) (node (lf 14295670931) (lf 12550824091) (lf 8523604047) (lf 3375425)) (node (lf 14832378013) (lf 12027736546106405347334) (lf 1071984270166769830) (lf 3457383)) (node (lf 1333088032240467976) (lf 14027448463) (lf 2056315) (lf 123155772080156))) (node (node (lf 40134926016521) (lf 169328347856932) (lf 53332555767885) (lf 3391763)) (node (lf 1677910035) (lf 8523341883) (lf 193520556818524) (lf 3457353)) (node (lf 1351717) (lf 44535120437257) (lf 68726792429645) (lf 3252619)) (node (lf 163831125229612) (lf 114912858284177) (lf 1711436586065690716) (lf 136350717116456)))) (node (node (node (node (lf 1204357) (lf 116561655005256) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 981902380739747986) (lf 1720444884026638398)) (node (lf 112710479126669) (lf 105015777091751) (lf 123709890928797) (lf 3375401)) (node (lf 118209782145159) (lf 55530505183301) (lf 1876069) (lf 3408215)) (node (lf 1026919682631073957) (lf 7315529805) (lf 131407076245678) (lf 3441023))) (node (node (node (lf 1613957) (lf 123159664394326) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 1540282755446259734) (lf 141304359002337)) (node (lf 1237139) (lf 136901614280873) (lf 53332690001999) (lf 3391797)) (node (lf 6107144219) (lf 125908377182341) (lf 61029808136231) (lf 3539297)) (node (lf 127005875314855) (lf 5436465223) (lf 2039929) (lf 125354526933016))) (node (node (node (lf 13355901063) (lf 139653278580836) (lf 13355901063) (lf 13355901063)) (lf 3691405331) (lf 16846135515) (lf 3482023)) (node (lf 12147957893) (lf 139100906021021) (lf 140202833862871) (lf 3522881)) (node (lf 6375858203) (lf 127008023060679) (lf 128108608659625) (lf 3195245)) (node (lf 101716705222823) (lf 16040845519) (lf 8523833435) (lf 136349911810076))) (node (node (lf 84122371432583) (lf 103916265447589) (lf 53332555702301) (lf 3424537)) (node (lf 3691192343) (lf 516143) (lf 141302345490653) (lf 3195211)) (node (lf 55528894308389) (lf 1477224663142137864) (lf 139104127590605) (lf 3449251)) (node (lf 12483674284) (lf 123709085556881) (lf 208915598770268) (lf 109963242962996)))) (node (node (node (node (lf 872488965) (lf 126457259802696) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 186922681647172) (lf 141304358985919)) (node (lf 113261375774854) (lf 855785096552530086) (lf 139103053717709) (lf 3506473)) (node (lf 153933305790472) (lf 55531042021381) (lf 1603340847750594596) (lf 3539287)) (node (lf 25841275035655) (lf 7315628109) (lf 1007667) (lf 92368640737296))) (node (node (node (lf 4764803079) (lf 138552827412566) (lf 4764803079) (lf 4764803079)) (lf 3288719377) (lf 122060220809366) (lf 141304291852512)) (node (lf 10403111059) (lf 1116994424628740248) (lf 6510338127) (lf 3522869)) (node (lf 1286173) (lf 1630279) (lf 1612349146650951718) (lf 3391845)) (node (lf 819750800968704134) (lf 6375989319) (lf 3080313) (lf 138548666662936))) (node (node (node (lf 22541666164743) (lf 139653412798566) (lf 22541666164743) (lf 22541666164743)) (lf 12550840499) (lf 9224371956933029675162) (lf 3178761)) (node (lf 14295474309) (lf 139100905906333) (lf 1008928926708973774) (lf 3293509)) (node (lf 1288081174635397134) (lf 127007486173319) (lf 136904835899593) (lf 3211631)) (node (lf 8560118009301034123428) (lf 1712209) (lf 17114833147) (lf 100066832859176))) (node (node (lf 110512261111943) (lf 846777897163571364) (lf 68725718556701) (lf 3490077)) (node (lf 47832447000599) (lf 8523341879) (lf 141302345474209) (lf 3342667)) (node (lf 10773132750418941878276) (lf 1044945627757707400) (lf 130307430383788) (lf 3187075)) (node (lf 7315267629) (lf 5839167571) (lf 139105067180221) (lf 136351522422836)))) (node (node (node (node (lf 4630618117) (lf 139651399532616) (lf 4630618117) (lf 4630618117)) (lf 7449468943) (lf 14295916741) (lf 140204578824383)) (node (lf 6493974569610265067656) (lf 855784546461073558) (lf 9298167940976811344076) (lf 3244331)) (node (lf 153933305790472) (lf 117111747322053) (lf 130307766132901) (lf 3277149)) (node (lf 56627600613383) (lf 15906513101) (lf 1666398938913718322) (lf 85772107743256))) (node (node (node (lf 4765048839) (lf 1835104) (lf 4765048839) (lf 4765048839)) (lf 11215841098488869093392) (lf 1794139) (lf 3195139)) (node (lf 12147957907) (lf 8254906427) (lf 8523604059) (lf 3473719)) (node (lf 156136825397260) (lf 47833655336967) (lf 131407143297191) (lf 3539301)) (node (lf 26940786663461) (lf 7449731087) (lf 140754200363192) (lf 100066027552796))) (node (node (node (lf 40133852209157) (lf 138555109113976) (lf 40133852209157) (lf 40133852209157)) (lf 837769598330101906) (lf 53332555816989) (lf 3326221)) (node (lf 954848893111255172) (lf 1135011022027194524) (lf 1144036915530088654) (lf 3342663)) (node (lf 123705863905425) (lf 1035945575865442438) (lf 1117020816129425608) (lf 3482023)) (node (lf 8560118009301034107016) (lf 53331750363153) (lf 17114816699) (lf 123156577386536))) (node (node (lf 92919001391241) (lf 30239992635415) (lf 123709890978005) (lf 3178789)) (node (lf 5838921751) (lf 139650796044462) (lf 9445746397716005126304) (lf 3342673)) (node (lf 125905692598437) (lf 181425459019852) (lf 69826438291503) (lf 3391869)) (node (lf 12685025453) (lf 5839151123) (lf 1153060609606779068) (lf 117659958689846))))) (node (node (node (node (node (lf 155655) (lf 136351656640566) (lf 155655) (lf 155655)) (lf 15906218149) (lf 14698602707) (lf 1720444884832075870)) (node (lf 9887797121270329483268) (lf 11437260579116744491030) (lf 139103053766813) (lf 3227943)) (node (lf 118207768879239) (lf 2621488) (lf 194620404039779) (lf 3490133)) (node (lf 125905692565637) (lf 1679437) (lf 140203773452463) (lf 3359103))) (node (node (node (lf 1155205) (lf 136353669906516) (lf 1155205) (lf 1155205)) (lf 12819226791) (lf 1540282755446358086) (lf 1153061708313116862)) (node (lf 7674638256168252833928) (lf 136901614297257) (lf 53332690034775) (lf 3326257)) (node (lf 828750302635278472) (lf 125907571875973) (lf 1062977070777794724) (lf 3440993)) (node (lf 96218610196615) (lf 14832738445) (lf 1859763) (lf 116558433779736))) (node (node (node (lf 11208351879) (lf 1867876) (lf 11208351879) (lf 11208351879)) (lf 3959857203) (lf 6376087579) (lf 3350935)) (node (lf 10537345157) (lf 9224227824150620029082) (lf 123710025195735) (lf 3408193)) (node (lf 14832345229) (lf 118211393167559) (lf 1071983720075411622) (lf 3506535)) (node (lf 1333091880732508168) (lf 14966972615) (lf 8523849851) (lf 125354795368476))) (node (node (lf 40134926082057) (lf 20669964324) (lf 68725987057749) (lf 3490067)) (node (lf 30238247673875) (lf 4228309039) (lf 1585320401457348688) (lf 3490121)) (node (lf 29140078370853) (lf 1477224663142154308) (lf 68726792429613) (lf 3375481)) (node (lf 1433773) (lf 123709085573265) (lf 208915598884972) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 117661166649416) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 1744981) (lf 14093884496544365527102)) (node (lf 918828892453707908) (lf 105015777091735) (lf 139103322218701) (lf 3408169)) (node (lf 819738705199775878) (lf 55531042054213) (lf 55531981545509) (lf 3424599)) (node (lf 1026915284316102788) (lf 5436448781) (lf 139654017433774) (lf 3506559))) (node (node (node (lf 13221798021) (lf 126458199326806) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 122609976631495) (lf 141304358969569)) (node (lf 1269907) (lf 136901614280857) (lf 69825498701911) (lf 3424565)) (node (lf 102265051635858) (lf 954875284611965060) (lf 1612349146651181126) (lf 3162467)) (node (lf 127005875364007) (lf 6376005711) (lf 3080313) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 1884262) (lf 13356032135) (lf 13356032135)) (lf 3959840787) (lf 14967070931) (lf 3514795)) (node (lf 14295441541) (lf 103915996946589) (lf 140202833862863) (lf 3547567)) (node (lf 6375858199) (lf 118210990497927) (lf 136904835915977) (lf 3244397)) (node (lf 101716168335497) (lf 14966972559) (lf 8523833403) (lf 138548935098396))) (node (node (lf 110510650499207) (lf 12685090997) (lf 68725987057693) (lf 3473689)) (node (lf 5838675991) (lf 8523341871) (lf 141302345490641) (lf 3244363)) (node (lf 55528088969221) (lf 1044949476249747652) (lf 139104127590573) (lf 3473785)) (node (lf 1417261) (lf 123709085524113) (lf 141304224768237) (lf 117659824472116)))) (node (node (node (node (lf 2483101701) (lf 1638472) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 1531274456545771588) (lf 141304358887647)) (node (lf 44531361898505) (lf 855785096552530070) (lf 121510330736797) (lf 3522857)) (node (lf 153933305790472) (lf 11953868503918762827780) (lf 1603336999258325028) (lf 3178845)) (node (lf 56628003282983) (lf 7315496973) (lf 811091) (lf 109960827043856))) (node (node (node (lf 2617368583) (lf 139652339056726) (lf 2617368583) (lf 2617368583)) (lf 3288703017) (lf 118211594469526) (lf 141304157634784)) (node (lf 12013756563) (lf 1116994424494424216) (lf 8523620447) (lf 3359031)) (node (lf 156132597514252) (lf 47834058006599) (lf 131407277777095) (lf 3424613)) (node (lf 1035923583082487942) (lf 7449731143) (lf 3080313) (lf 139648178307096))) (node (node (node (lf 40133852209159) (lf 2031736) (lf 40133852209159) (lf 40133852209159)) (lf 12148170899) (lf 1810525) (lf 3227913)) (node (lf 14295670941) (lf 851282596235411612) (lf 1144037465621479638) (lf 3342661)) (node (lf 88521223381137) (lf 127008023044231) (lf 136904835899561) (lf 3285391)) (node (lf 8560081976655523119240) (lf 53331750412361) (lf 16980599003) (lf 109962437656616))) (node (node (lf 110510650499205) (lf 1499191) (lf 68725718491165) (lf 3522845)) (node (lf 5838659603) (lf 140200551866551) (lf 1153045214564942032) (lf 3178833)) (node (lf 10773348923201055662084) (lf 1044949476249747592) (lf 138554371571884) (lf 3219847)) (node (lf 7315234853) (lf 6107603027) (lf 141304224653533) (lf 138550545711156)))) (node (node (node (node (lf 4630814725) (lf 117661971955796) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 120960574963908) (lf 140203773386943)) (node (lf 7674566190327676371080) (lf 101717107974313) (lf 8265136760400524181660) (lf 3309867)) (node (lf 18790686728) (lf 125907840344261) (lf 1062977070778040516) (lf 3342685)) (node (lf 56628540203047) (lf 14832738501) (lf 2056419) (lf 92369177608216))) (node (node (node (lf 10134560903) (lf 136354475212896) (lf 10134560903) (lf 10134560903)) (lf 97318390276241) (lf 6376104027) (lf 3227907)) (node (lf 14295441555) (lf 12819341499) (lf 69825364418639) (lf 3506487)) (node (lf 10805813403) (lf 56630687948871) (lf 1071984270166999238) (lf 3359079)) (node (lf 26940786663433) (lf 14027448519) (lf 17181909176) (lf 109961632350236))) (node (node (node (lf 40134925950981) (lf 139654620758136) (lf 40134925950981) (lf 40134925950981)) (lf 1482805) (lf 68725718605909) (lf 3293455)) (node (lf 954862087519273106) (lf 1564735) (lf 1843297) (lf 3375433)) (node (lf 88521156264080) (lf 1646665) (lf 1117020816129425576) (lf 3359091)) (node (lf 385069) (lf 12396576851988690042896) (lf 1144052860663316666) (lf 125355600674856))) (node (node (lf 110511187435657) (lf 1396149973036711974) (lf 139103322218715) (lf 3227941)) (node (lf 47832446984199) (lf 21475344432) (lf 1153045214564843680) (lf 3375445)) (node (lf 99517145063557) (lf 1695949) (lf 61029808201775) (lf 3416479)) (node (lf 11879686285) (lf 6107586579) (lf 1139548160517701820) (lf 123157516910646))))) (node (node (node (node (node (lf 141838207991812) (lf 138550679928886) (lf 141838207991812) (lf 141838207991812)) (lf 15906349229) (lf 14430134419) (lf 1720444884832075838)) (node (lf 86321394720901) (lf 101717107957927) (lf 123709890928845) (lf 3309863)) (node (lf 118209782161559) (lf 1613893) (lf 15504023779) (lf 3539285)) (node (lf 125906229436549) (lf 5436448837) (lf 131407143362735) (lf 3383707))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 1540282755446358038) (lf 1148555359906676926)) (node (lf 3422740499) (lf 136901614297241) (lf 69825498701915) (lf 3309875)) (node (lf 1946378259) (lf 125908377247941) (lf 1892455) (lf 3490145)) (node (lf 127005338443943) (lf 15906480269) (lf 1728691) (lf 117657945423896))) (node (node (node (lf 13355835527) (lf 136354743648356) (lf 13355835527) (lf 13355835527)) (lf 3557187603) (lf 14967087323) (lf 3416479)) (node (lf 12147990681) (lf 103916399665309) (lf 140202833862875) (lf 3440961)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 136904835916005) (lf 3539303)) (node (lf 1333091880732491784) (lf 16040714439) (lf 8389615707) (lf 126454307012636))) (node (node (lf 79791760533807327459983364) (lf 101716973740197) (lf 53332555767837) (lf 3375385)) (node (lf 47830433718291) (lf 516151) (lf 193520556818512) (lf 3539273)) (node (lf 55528357437477) (lf 1477220814650114056) (lf 1639370194458083372) (lf 3408249)) (node (lf 1532077) (lf 123709085556937) (lf 208915598884956) (lf 139649252048936)))) (node (node (node (node (lf 9798992004) (lf 123158724870216) (lf 9798992004) (lf 9798992004)) (lf 3288719399) (lf 1531274456545771588) (lf 141304358985967)) (node (lf 9961593105863934074886) (lf 101717107859607) (lf 123709890863261) (lf 3424553)) (node (lf 963853893275631750) (lf 46734143692805) (lf 59930162274341) (lf 3473751)) (node (lf 1368103) (lf 6241755205) (lf 1007715) (lf 3539327))) (node (node (node (lf 1105927) (lf 1753174) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 118211661586583) (lf 141304224751841)) (node (lf 1466515) (lf 136901614182553) (lf 6510338135) (lf 3473717)) (node (lf 119857237680274) (lf 1026932878649892996) (lf 1612349146651181094) (lf 3309923)) (node (lf 127005338427527) (lf 7449747535) (lf 3080313) (lf 1245208))) (node (node (node (lf 7305658333200028598407) (lf 136354877866086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11289668611578937106450) (lf 16846151899) (lf 3547567)) (node (lf 14295670937) (lf 139100905971885) (lf 140202699612375) (lf 3178821)) (node (lf 1288081174635429910) (lf 127007083520135) (lf 136904835915945) (lf 3309933)) (node (lf 128104447402121) (lf 16040714383) (lf 8255135803) (lf 139648446742556))) (node (node (lf 92919001325703) (lf 12416622757) (lf 68725718556749) (lf 3490073)) (node (lf 30238247673863) (lf 1040447) (lf 123710025113761) (lf 3260747)) (node (lf 55528894341157) (lf 936859236700815496) (lf 130307497500845) (lf 3506553)) (node (lf 3288703013) (lf 1008921229322190992) (lf 141304224768221) (lf 123157382692916)))) (node (node (node (node (lf 4630585349) (lf 136352864600136) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 186923151433796) (lf 141304358756543)) (node (lf 26939175837705) (lf 828762948696850582) (lf 139103053717661) (lf 3162411)) (node (lf 18790686742) (lf 11953940561512800755716) (lf 1603340847750348836) (lf 3195229)) (node (lf 30239321546759) (lf 14027432133) (lf 811059) (lf 1179664))) (node (node (node (lf 2617434119) (lf 125359358771296) (lf 2617434119) (lf 2617434119)) (lf 3288702993) (lf 122060220711062) (lf 3162371)) (node (lf 14161240211) (lf 1531963) (lf 69825364451415) (lf 3408183)) (node (lf 156136825397274) (lf 56630151028807) (lf 128108608413863) (lf 3457381)) (node (lf 1035927981531652230) (lf 5302181903) (lf 141303956185273) (lf 92369446043676))) (node (node (node (lf 40134925950983) (lf 2064508) (lf 40134925950983) (lf 40134925950983)) (lf 12550856883) (lf 53332555817045) (lf 3326217)) (node (lf 14295670917) (lf 1135011022429913244) (lf 1144037465621479630) (lf 3211591)) (node (lf 123705863938201) (lf 963883583378350214) (lf 128108474212521) (lf 3309935)) (node (lf 8560118005452542083208) (lf 53331750412305) (lf 16980598971) (lf 116559507521576))) (node (node (lf 92919001325701) (lf 34638307680295) (lf 105181121531399715726917660) (lf 3359007)) (node (lf 47832446984211) (lf 140200551833775) (lf 1013431976714698912) (lf 3211601)) (node (lf 10773348927599370608644) (lf 1044949476249731208) (lf 1957999) (lf 3309947)) (node (lf 7315234829) (lf 5704933395) (lf 1153060609606910172) (lf 109963377180726)))) (node (node (node (node (lf 1122437) (lf 123159530176596) (lf 1122437) (lf 1122437)) (lf 12819243183) (lf 1761367) (lf 1153061709118554334)) (node (lf 7674638247921714299016) (lf 101717107974297) (lf 9298167940976811278492) (lf 3326251)) (node (lf 10805780631) (lf 112713432342661) (lf 1062977070778040484) (lf 3318163)) (node (lf 10846928735012546469894) (lf 15906480325) (lf 2056403) (lf 98966247473176))) (node (node (node (lf 11208302727) (lf 138553498501216) (lf 11208302727) (lf 11208302727)) (lf 97318457409704) (lf 8255152219) (lf 3252619)) (node (lf 12147990675) (lf 12685107355) (lf 6376054863) (lf 3522871)) (node (lf 103914654638235) (lf 56630687883271) (lf 1071984270166999206) (lf 3408231)) (node (lf 10920688686960707141640) (lf 14966989007) (lf 16712007864) (lf 116558702215196))) (node (node (node (lf 22541666230281) (lf 139654889193596) (lf 22541666230281) (lf 22541666230281)) (lf 169328347856932) (lf 51133398294557) (lf 3326223)) (node (lf 954862087519273092) (lf 4228341815) (lf 53332690051153) (lf 3408201)) (node (lf 123156108116120) (lf 40136939708425) (lf 1049465172316979368) (lf 3391859)) (node (lf 483373) (lf 12396644407632502292496) (lf 2072701) (lf 126455112319016))) (node (node (lf 110512261243017) (lf 1396149973036711958) (lf 123709890977949) (lf 3309861)) (node (lf 100615582834835) (lf 21475344432) (lf 1153045214430625952) (lf 3391829)) (node (lf 125906229469349) (lf 1794253) (lf 1648378493358686254) (lf 3441021)) (node (lf 15906250925) (lf 14430150867) (lf 1153060608667254972) (lf 125356540198966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1092430c2e70601 0x12ac21248638672 0x1dac3924865867a 0x138c434c66b10cf) (w 0x21b6128829490d7 0xbcc437c5c50c11 0x21ce1f9842690e3 0x21d62f18591081d)) (q (w 0x3a43bc5910c11 0x1cca03cc07100f2 0x1c2421548798efa 0x21ee08d86670ca2) (w 0x12bc215487d895e 0x2206121826090ff 0x1c22441c4d10861 0x165c14048858f0e))) (q (q (w 0x19343a186bd0a62 0x10ac38787110c96 0x1ad2325c3390332 0x222633388878f0e) (w 0x222e121811704fe 0x1c8c446c77d0ef5 0x14c02c8006911f 0x224e2d2853e9123)) (q (w 0x27a44ac0f3022d 0x2461c1808d0122 0x4b244bc59f0c3d 0x199a09ec13d015a) (w 0x226e2138899910a 0x2276304859304fd 0x1924326878b0d7a 0x109a44fc70d0e22)))) (q (q (q (w 0x30400748a18b32 0x229620e802b1147 0x229e07d824304fd 0x1042454c5d30bed) (w 0x32c00748ab87e6 0x1e12457c0bb115b 0x18243bc88b18f0e 0x22ce2e284c10bce)) (q (w 0x22d61f980fb0851 0x3ec260889f084d 0xd1421b48b787e6 0x166413048b98992) (w 0x21fe076887e9177 0x14b245ec6291151 0x1e1c3b248bf8a06 0x1702460c5b10f0a))) (q (q (w 0x1e1c37e48c38ab2 0x1df436248c58e12 0x23263ba86ea918f 0x1c82465c5d30bf5) (w 0x233e3c288cd8f0e 0x231420948d189ce 0x19443ae859a91a7 0x174c16785fa8ebb)) (q (w 0x18a42dc48d58c56 0x23663b586ac91af 0x1c3a46dc34d009d 0x1aa246ec7430eb6) (w 0x1df437f48df910e 0x1472471c72311c3 0x233438448e58aae 0x239e1a58540919b))))) (q (q (q (q (w 0x1b24474c7290e4d 0x23b646386aa91d7 0x1c8c27248ef85fa 0x23ce1a5843491e3) (w 0x181247ac76b0e01 0x23e621288f78b22 0x107247dc64d0f19 0x174c2fc48fd8636)) (q (w 0x24061a6843691ff 0x1b0a481c2e90c11 0x18ac46549058f0e 0x24262eb82c4920f) (w 0x992485c8870d85 0x243617e86c711b2 0x98a487c6b504f9 0x15642df49118486))) (q (q (w 0x1fcc06788249227 0x245e3268672922b 0x1fc448cc0cf1045 0x16c4326876e9237) (w 0x1c7c378491d8e4e 0x247e0f1837b0d3a 0x3a490c0c3001d 0x191434f4923869a)) (q (w 0x1df43b3469f83c6 0x21dc21249258d56 0x24a60d48298924f 0x17ea495c5970a29) (w 0x12541c1492d85a2 0xa8c3f444838906 0xa7c3e944958fa2 0xdd224ac4950552)))) (q (q (q (w 0x7aa497c373072e 0x1df435541f983f2 0x1c1439486b09263 0x104c49ac2631267) (w 0x1cdc3ad8702926f 0x24ee28a84131273 0x3a49ec8e309d1 0xbd40f5493f84b2)) (q (w 0x241648287849283 0x23b418249438606 0x24f649e8416928b 0x16ea4a3c7290e09) (w 0x1dac3b449498c52 0x25362d7894b8d8e 0x23843b3494f8606 0x2406262890092a3))) (q (q (w 0x182239ec7870e79 0x169c14b49538b96 0x255e2ea845292ab 0x104a242c4850705) (w 0x1a740f149598b32 0x24fe49f82968d3b 0xf14223839d0705 0x16b24adc4fd09fe)) (q (w 0x21dc213495d92a2 0x414080800e92bf 0x258e236813a92c3 0x259608180ff001d) (w 0xa024b3c90b0601 0x1dfa4b4c6510d6a 0x179c13088d991b2 0x120c452496b88da)))))) (q (q (q (q (q (w 0x25be3b5877e92db 0x9944b8c8d90bcd 0x25d606b892092e7 0x3a4bbc46d0bcd) (w 0x25b64b6840301a6 0x25e606680bd001d 0x25ee1e9805106ed 0x7a422786110bb9)) (q (w 0x1e7c15087a08c23 0xa9c15687e892fb 0x128c481497d92fa 0x9f407085930866) (w 0x194435a87850506 0x25fe17483030d86 0xc024c0c2e904f9 0x2e400749838d86))) (q (q (w 0x259c13e4985818a 0x1dea4c4c2e9130f 0x262e18088c7918e 0x1b1a4c6c77d0d19) (w 0x15d24c7c68f0ed6 0xc842904991873e 0x265620083829327 0x3a4b8c97104bd)) (q (w 0x10cc01589978156 0xffc225844f083a 0x266614382b08897 0x23261bd88c90ea5) (w 0x2676176899b8afe 0x19343c58711124d 0x9f435c86bd0c92 0x1c32493c2e9095a)))) (q (q (q (w 0x267e3c5870d8ed6 0x164c2cc8903084a 0x1b82493c4ad124e 0xda4370c7250ed6) (w 0x174c30f49a189ce 0x1e2c3b586b89347 0x1e4235cc60904fa 0x1d8c31e406380c6)) (q (w 0x2696003869b0f23 0x147429082050ae9 0x26a616781ea934f 0x26a24d5c76b0d1d) (w 0x1e4437649a98592 0x26b61bd80070f23 0x179a4d7c01d0385 0x1d8c37649b1911e))) (q (q (w 0x1e463c8837a9367 0x1b7a4dac4ad0849 0x243a4dbc6ff0efa 0x94c0f5490f8ca2) (w 0x26ee2b5851c9373 0x147a4dec2e90605 0x90c13e49bf8ad6 0xb2c16981ea9383)) (q (w 0x121624c84848597 0x14524e1c2270125 0x233c30449c582d6 0xbbc25a84e7138f) (w 0x190e32286429393 0xdec32c87730dd1 0x14840ff89908c8b 0xaac0bf851f03b6))))) (q (q (q (q (w 0x27362ca85109397 0x191c37f8733081e 0x273e05f800e8e67 0x138a4e8c2570b51) (w 0x1ca438849d38e46 0x138a4ebc6bd13ab 0x99c4cc49d98e42 0x276e12b81ea9333)) (q (w 0x2776384865113b1 0x17142f149df884a 0x278e2ea85a893c3 0xc024f2c4670821) (w 0x238c27148eb91d6 0x27a61f9842493cf 0x179a4f5c5370b71 0x23b418049ed9316))) (q (q (w 0x138a4f8c26113df 0x21fc41749b19362 0x27764ee887e93e7 0x72e10e81cb0365) (w 0x17924fac5db03d5 0x90c4c449f7918e 0x27e64eb82809313 0x19443ec0ed10f9)) (q (w 0x27ca4fec7d113f7 0x27ce36186510e12 0x19a24ffc9fb0fc1 0x1b92500c5eb111a) (w 0x193c33846e58e52 0x280e070811a8ce3 0x1fc2502c30d081d 0x23d43bf4a078556)))) (q (q (q (w 0x179c2c8841091eb 0x19343bf87051413 0x1ab635686b10c92 0x1c1631f863d000d) (w 0x166432487010821 0x1ab42f382610efe 0x1c06334811c8c93 0x23144da4a0b8c8e)) (q (w 0x1bfa506c3f30822 0xc3420b81c3131a 0x283e2cc8410931b 0x1fc2435c86b0239) (w 0x19408e4a118542 0x147c4c885209427 0x285625a84e29323 0x46a50bc34b1029))) (q (q (w 0xb40c44a1980be 0x287603283669437 0x45a50fc69f0eb1 0x1dd431d4a2181c2) (w 0x288e2bf80070ea6 0x240c30380ef0962 0xc343fb4a258506 0xe442f14a278ffe)) (q (w 0x28ae11783029453 0x1a3a516c25104e5 0x1a52347c4e910ce 0x193c35f46958c9e) (w 0x219e0d381ea8d7f 0x27ac2ef84dd0c61 0xc3440a4a2f8c02 0x193e32786b29463))))))) (q (q (q (q (q (q (w 0xcb2359c9a503c5 0x147c2908023073e 0x16fa4d2c17f1396 0x7a40d989cb8542) (w 0x9541bf85a90bba 0xb4007832d080e 0x28ce026851d0a3e 0x6fa51ac6e109d1)) (q (w 0x1e5c11c83db0d1e 0x27c3f0881500ca 0x7ac0dfc227043a 0xe842d48a330bb6) (w 0x20c2038255072e 0x5fc0c1800f065a 0x147428f802d02c6 0x6fa347c04d031e))) (q (q (w 0x15d40f583a70736 0x16a442c818f0bb6 0x3c041840704aa 0x1340b18183030e) (w 0xac19641bf8bbe 0x6fc2908a33873e 0x6fe2ef868f134a 0x164c347c6ad04c1)) (q (w 0x1ab623286498c92 0x14dc51781bf0fe2 0xd2c20687af0a72 0x1a6c0f141bf88ca) (w 0x6ac07588028d37 0x47408b80650fc2 0x105c37f86470cd2 0x26962328845061a)))) (q (q (q (w 0x178a517c8f50821 0x205251bc4110b22 0xdea4d2c34b134a 0x26943d74a398dda) (w 0xb1c0f541bf837e 0x231c2f542c7859a 0x103c2c885e6859b 0x231e32386ff0ef6)) (q (w 0x20544d2c0650fc1 0x128c07084329477 0x13a43708364947b 0x29063148856947f) (w 0x29162dc8a4390b2 0x2912523c1e705f1 0x1df43344a458a6e 0x7244cc4a498d56))) (q (q (w 0x1f84032898c9333 0x8040c5498d908a 0x1a540e1418b84d6 0x10ca135ca1d0dce) (w 0x180426e828f09ae 0x292e1a881bf148a 0xe5c1d08083013d 0x1b941b24a4d805a)) (q (w 0x70c1e98693061a 0x21140108027013e 0x1e5c526851d031a 0x194401897f0472) (w 0x1f841998163102a 0x6cc0f28227043a 0x16a42ea83831496 0xd4429c8537009a))))) (q (q (q (q (w 0x7244cc81bf148a 0x9e3d7818f0696 0x17f422a898d1029 0x3c016851d0316) (w 0x134013859f080e 0x58c0e485390a6e 0x9e0c787af0696 0x70c28b88790d19)) (q (w 0x1f844228065061a 0x10141c1856b102a 0x9c2b085ed0b52 0x14e40c781c91332) (w 0x58c3d783510696 0xc34135402793d6 0x16fa0c5c065108a 0x200a013c537004e))) (q (q (w 0x6ac0e4c18f1312 0x9ae3f881bf148a 0x14dc13582ab0b7d 0x1a4e3ad86e284d7) (w 0x2d412d46e38cda 0x82e044820a816b 0x104a4bfc6e30239 0x164c4814989936e)) (q (w 0x263635a87851302 0xc0a4ccc2a11459 0x1843c949b78d8e 0xa84436479380ca) (w 0x29362b6851e9497 0x62a527c0eb0505 0x1fc40c5c84502d6 0xa841c189bf0fc2)))) (q (q (q (w 0x294619984050b7e 0x16a42f6851f0315 0xa8414387e10fe2 0x29440c785b90b7e) (w 0x14e429b818f0666 0x164c304418b86a2 0x472529c98114a3 0x26343288a558cce)) (q (w 0xa0c444811a94af 0x128c21980e114b3 0x1f84174806514ae 0x285c0c5818f1006) (w 0x9c13581bf148a 0x92c5124a578f5e 0x1ad43c289810b26 0xba450e86dd0ca2))) (q (q (w 0x211440187e1061a 0x3c1c18011137e 0x83452b8407080a 0x9ac50b818b0366) (w 0x63c2938333004e 0xd4429c8537009a 0x9e3d781bf148a 0x1a0c5c8e10cd1)) (q (w 0x293a135c6390c6e 0x9c42b46dd85e6 0x1bfc2084027837e 0xa0a0dfc6690c8e) (w 0x193435e86ff85ce 0x201c07984290e22 0x19361f9818f0666 0xb1c4cc8029139d)))))) (q (q (q (q (q (w 0x119c5068a428f0b 0xa842dd87850f9a 0x14dc0268333035a 0x1ebc32680271066) (w 0x1aa2326c0271066 0x24442148785910a 0x1a424dfc3f301e6 0x285e33689cf8eb6)) (q (w 0x128c42f8a430c49 0x14ec1998425136a 0x29160768116944b 0x289438486510cce) (w 0xccc4df88070516 0x2264214428b87e6 0x26fe1f980f3112a 0x1bf4328870910fd))) (q (q (w 0x212429083070826 0x201c0d587e502d6 0x14e429b8333137e 0x1fd4145816307e6) (w 0x1ebc01388330c9a 0x1c4447d86048517 0x139c2c989b5075e 0x5ac25582631486)) (q (w 0x1b3c376831706f6 0x18dc31e86390c7e 0x14c02c80e7000e 0x1c8408e81170826) (w 0xfcc33386a90dfa 0x16fa326c45708c6 0x138a145c5370516 0x27e421448fb88ce)))) (q (q (q (w 0x295e0798243144b 0x277252dc64f04c5 0xccc23289dd895e 0x10440c5811694bb) (w 0xa2c52e882e94bf 0x274a145c7af004e 0x46a4e9c6470946 0x28344174a5d81de)) (q (w 0x277441a4a618666 0x2986314833314c2 0xdea531c5df1485 0x1bb4326806907ae) (w 0x18f431c863f0ca6 0x5c1b180070c6e 0x104c27380e701e2 0x1bf43908117023a))) (q (q (w 0x26d438486510cce 0xccc1f98a63095a 0x298422b84630bbe 0x18de3b5866a86c7) (w 0x18f608b86398d8e 0x3a1b1c363105d 0x1f2431fc0bf01a2 0xd8c3f8804d0c9b)) (q (w 0xa2e3d780270516 0xccc145846713b9 0x9e013882f0f5e 0x2792145c5d30c41) (w 0x16e21b1c46713ce 0x20ba013c537004e 0xb8c50f466b86a2 0x181430482190afe))))) (q (q (q (q (w 0x27764ff88148ddb 0x208a4f3c2430501 0x14408d49ff804e 0x124c2408382943f) (w 0x29961ff843294c3 0x14dc2df828f105e 0x277619989dc94cf 0x1f84032897f1439)) (q (w 0x16a42f7841d060e 0x299c417842d102a 0x27fc29c833313ba 0xa1c0d587af13d6) (w 0xe0a216c5370b7e 0x16a42ea85ef11fa 0x4744bd84e692ff 0x25fa4bdc7210cce))) (q (q (w 0x25ee4bd831b132a 0x1c244da83f112fd 0xd1c417897b0ca2 0x16fc143842d0696) (w 0x12d429c85370666 0x10b63d789eb13fe 0xba44c686511305 0x25fe177830092f7)) (q (w 0x63c25a897b1005 0x27ac2ef8a43085a 0x26360268974885b 0x265621485990501) (w 0x10a2195c32b0a41 0x1c244ca4a678b32 0x19440a47098d6a 0x29a612a810c932b)))) (q (q (q (w 0x46a535c02d001d 0x29b603283050c72 0x27b2384c0f30e11 0x208a537c5c505d2) (w 0x70a013c027131a 0x259c4e0498d82d6 0x28f651e84e294e3 0x2824b6c04d12d9)) (q (w 0x164c2f34a738112 0x1dec53bc26114eb 0x27c253cc6470d56 0x189c53dc24105ba) (w 0x29f620085d90b52 0xb7453fc6c50601 0x170c35586270c8e 0x1aaa540c96b04c2))) (q (q (w 0x11b41308a8113a6 0x1944384866a93a7 0x19ae19985e70ef2 0x2292384c1db0fc1) (w 0x167c2e1866b08aa 0x63c53882dd0c4e 0x1ebc4ff853b009a 0x13744b68631078a)) (q (w 0x1f2440189ff085a 0xffc51e82808cd7 0x191c41a86b50e46 0x1aa43558a570ca2) (w 0x274c4b582610b22 0x63c199866b08da 0x90c0e489ff0a76 0x72452187af1006)))))))) (q (q (q (q (q (q (q (w 0x10ac46684e68393 0x19ae371811a8ca3 0x215a355c2410529 0x285c4c646b5885a) (w 0xc9c03287c5023a 0x1154236841d0f6e 0x112c4b683831362 0x10cc2d484a30b86)) (q (w 0x20542df828f050e 0x63c1a5835107fe 0x27fc29c8537009a 0x1ad43d781c90356) (w 0x1dec0288a0a8897 0x11541cc85e706ee 0x170c2cf831b083a 0xe0c2ec86308dc7))) (q (q (w 0x13426e83570dc6 0x1ef44fd87b68dc7 0x13419988a50f82 0x45c0a68300914b) (w 0x1dec32386690d8a 0x229422a85e71362 0x1b8c1a385c30b3e 0x7240d586b50896)) (q (w 0x14dc3d7842d13fe 0xb744f983008c8f 0x1b8e26e86310c4e 0x1ebc1a38a3b0239) (w 0x1f6425687e6914b 0x229633488a492d7 0x1dec2f385c30dc5 0x14ec19988a50efa)))) (q (q (q (w 0xd441e2842d0f5e 0x9642d4477b8d6a 0x191c37148a58806 0xccc35a877b08da) (w 0xd441e2842d0a76 0x27f43f5442d8f5e 0x1ebc199842d0fda 0x10b61a38351004e)) (q (w 0x6ac0e4c1c90fe1 0x10b64f58027085a 0x9c1ab844b0fe1 0x13429b842d0b72) (w 0x16e401381c88897 0x9c3f841c98a6e 0x1e043588a76804f 0x25ac3c888908c8f))) (q (q (w 0xddc18d838314fa 0xe341e984a30956 0x138c02880e7088a 0x45c09b813b09d2) (w 0x19bc3398727023a 0x11b441786470e52 0xa941a5853b0a72 0x16fc21687af0392)) (q (w 0x9c4ff85370896 0x27fc216896d0f92 0xab43f840278d6a 0x14dc2df80270393) (w 0x111629b85be885b 0x1472225c2a70b7d 0x10141c145399436 0x1ad617988b68ce7))))) (q (q (q (q (w 0x97a371c2e71381 0xbbc304472793de 0x1e4615785be8ef7 0x1fb612182e7130d) (w 0x10a2448c2390609 0x1fb2142c28513ae 0xa9c40148b7831e 0x9e01388b7088a)) (q (w 0x1fc4222c2ad0b7d 0x9e013842c916f 0xb5e16b81e705b5 0xa0a16dc8df04c1) (w 0x16ea216c3031216 0x19b408d496b8542 0x1a460e286910eb6 0x20ea4b6c63d0609))) (q (q (w 0x27ac42c89878c5a 0x11cc347498d804e 0x1dee260877a8d1f 0x274e13185970a25) (w 0xba44f5c0eb14b1 0x27ce03281c493df 0x27ee21485950a59 0x10424fec4731155)) (q (w 0x4ac48f49ff88e6 0x79c17d4a0b8252 0x141c2a04a1b83ca 0x43a51ec5471477) (w 0x7aa52bc00b0012 0x25bc39a4a778b0a 0xb62540c5e514fb 0x34451682d9857a)))) (q (q (q (w 0x13242184a838052 0x2a1e0148998950b 0x2a2620284c50861 0x2a2e08484070869) (w 0x1042546c109001d 0x1e52547c873118a 0x4523cac06500be 0x6fc08a4a918ce2)) (q (w 0x2a4e2a985be837f 0x28be2398a2f0bcd 0x79c129818d04e5 0x12c0268296952b) (w 0x2a6625084f4952f 0x247a54dc3c70b19 0x14c254ec5790af6 0x141c29f4a9f8b2a))) (q (q (w 0x2a8e2a685be9543 0x21c2552c03f0249 0x1d142984aa78982 0xa1438885970e52) (w 0xf9c27f42858852 0x23d42f44711891a 0x1dac39a4745882a 0x2aa639487388e6b)) (q (w 0x1d0a49cc9390a21 0x11fc27c47438eb6 0xccc2a24aab898a 0x29f42f44aad8aee) (w 0x14dc14b4aaf8a2e 0x38414b4ab1886a 0x1d6c39b4ab3831e 0x1d6e2a385be8e6f)))))) (q (q (q (q (q (w 0x179c3b4c96f0ed1 0x2ad62e2896f8b5a 0x10ac55bc8850ec9 0x109a55cc3390b5a) (w 0xfcc55dc5ad156e 0x2afe4cf8872957b 0xdd2560c8c110dd 0x25442084ac38102)) (q (w 0x1240d949518b5a 0x2b1e1128291158b 0x20bc564c3391029 0x7e610f81f89597) (w 0x3ec2608abf154d 0x2afe0208540954f 0x13fa566c5a504e5 0x190c0034acf8736))) (q (q (w 0x2b4626584368c87 0x200a569c1b1052d 0xaf417d4ad581f6 0x22ce17788b295af) (w 0x18824a0c2f71281 0x8a41494ad98aee 0x174c17b862115b7 0x21b4112829695bb)) (q (w 0x24143054adf84a2 0x175c56f81ea95c3 0x2b96281852e95c7 0x2b5e4368adf15ad) (w 0xdd24aec95d13fd 0x132c2194ae7869e 0x26264c4836695d3 0x22ca575c2390f2d)))) (q (q (q (w 0x1b343654aed88e6 0x2bbe16e82928d97 0x14c2578c94110d9 0x2bd619c8af38a06) (w 0x13043bd899f084d 0x17142f34af78b8a 0x94456e89a895f3 0x2aa6554866e95f7)) (q (w 0xa4a57ec0b10b51 0x1dac3a04aff8092 0x1dae2d086208e83 0x19e2547c3f3151d) (w 0x14642fb46798d9a 0x2c0e2e286069603 0x253a582c5c50ef5 0x26cc3684b0785de))) (q (q (w 0x148a4d9c31706f6 0x27fc42b4b098b3a 0xc344244b0b8f92 0x1144e14b0d9032) (w 0x2d616180b49387 0x1a161c0fb0dfd 0x18ec00346418c82 0x18ee33080a8800f)) (q (w 0x2a2330c6630151 0x1a5c0f140a98cca 0x78e34c81e28cc7 0xdea127c6a7049d) (w 0x1bac1bd46658dd2 0x1a66377837a8d2f 0xdea353c6f106f5 0x1cc4282437b8de6))))) (q (q (q (q (w 0x1bae39785048dd3 0x166a282c72d0a09 0x1d842cd46ef8ebe 0x17463bb85d08b37) (w 0x18ea33bc7870ced 0x1df4330463b8f0e 0x1bbe3be86ee8cc3 0x2a2337c7290cdd)) (q (w 0x1b3433a40a98e52 0x198e3b986628ceb 0x1412332c7730cc9 0x1dd438b45058ee6) (w 0x1bc63ba874a8d9b 0x78a003c775000d 0x1dd434b41e38eea 0x19563b186548d2f))) (q (q (w 0x1a1233ec7630cf9 0x1d8c36846858ec6 0x1b663b186d88da3 0x197234cc7550d31) (w 0x1c7c369465d8e3e 0x1bce38f86f88da7 0x1a9a320c71f0c81 0x1b0432f46a78e3e)) (q (w 0x1a0636086808cbf 0x195a344c6c10d11 0x1b0432d46578d82 0x1a9636086a48cb7) (w 0x274a048c0090121 0x253418246c182d6 0x5ac495825e8df3 0x91c12286b28e2f)))) (q (q (q (w 0x99413081690e3f 0x24c443c87168e53 0x1cb643c85128e2f 0x1cbe17380fb04fd) (w 0x9fa398c1ab0a81 0x1d563c7874b8d7e 0x1d7e26384cd0705 0x15cc3b0c2070bf5)) (q (w 0x16bc49282608ec7 0xa523bac2430ee7 0x252c18047779282 0x1e1e177877d8b62) (w 0x14540f98391123d 0x8ac17c492b8a26 0x252e2e989a30c46 0x10ac1fd833b0e09))) (q (q (w 0x12e435349d3884e 0xc3440d4b0f897e 0x90c3974b119096 0x2c563f888031627) (w 0x3a4a6c94d10c1 0x6a40074b178206 0x1d8e3b185f69633 0x1d8a58dc2e70fed)) (q (w 0x174c58ec41d073e 0x18ea58fc4891152 0x229a31dc247024e 0xb9c16dc24305b6) (w 0x25164a2825e9643 0x94c591c02904e5 0x1b3c18a4a95952a 0xfdc1fa89ac964b))))))) (q (q (q (q (q (q (w 0x4740c58416964f 0xdaa595c4671653 0x8142b94a35946a 0x2cbe4708416965b) (w 0x24c4470895904c1 0x6540cd86b29663 0x2cd62e986229667 0x10d24a9c4a712a5)) (q (w 0x6645724b378b3e 0x2cee25484e29673 0x190a59ec0e5022d 0x2cf408e805900a6) (w 0x254c46784e2967f 0x9fa467c457094e 0x103a5a0c0e50496 0x129c2714b4388ae))) (q (q (w 0x2cea5a3c457168b 0x38c08b4b4988ae 0x2d361d185729697 0x238445888770821) (w 0x2d3e27187230e42 0x133c1c14b5188aa 0x2d562cc827e96a7 0x199c47088870822)) (q (w 0x2d5e07581170cd2 0x18225a2c45b1689 0x6642984b598946 0x182a5aec50316b7) (w 0xc0a5afc2f3096a 0xd241b74b6185ce 0x2d961d185fa96c7 0x23f25b3c3451105)))) (q (q (q (w 0xc341b54b698926 0x65c1404b6b80ca 0x21c03a80a496db 0x21e22a841080eb) (w 0x2dbe02980e90235 0x51a5b8c0650235 0x22c444e41318262 0x1cac39086bf028f)) (q (w 0x2dce23284e8913b 0x2a325bac5c90bcd 0x84c3034a8d8216 0x1a5c37b4b778422) (w 0x2de611c83dc8def 0x15a25bdc6f707b9 0xe2c5bec6650e92 0x7cc5be4b7f83e6))) (q (q (w 0x2e0e1a584309703 0x46a5c2c1f30ad1 0x165c2984b8781d6 0x158c18887329713) (w 0x2e2e254891e8e67 0x2b925c6c0390a61 0x4725c7c213041e 0x1cdc3b64b9180b2)) (q (w 0x2e4e28185b30a26 0x104420b8311164d 0xecc1dc852c972b 0x2e3601b8b8c972f) (w 0xc525ccc6710ee1 0xb7413e4b9b870e 0x2e7e2818510973b 0x2125d0c3d51471))))) (q (q (q (q (w 0xe4c28b4ba3871a 0xe4c5c04ba5871e 0x2e1434f8750974f 0xb8c2e686089753) (w 0x2eb61c985109757 0x14f25d7c671022d 0xb841804bb18696 0x2dbc382869b1767)) (q (w 0x16d45d78770976b 0x8d40718bb4976f 0x16d43b886710d96 0x19c45c88231176e) (w 0x18125dac5b50ee2 0x2ee625884e7075e 0x139a5ddc2e30601 0x14c52e43b18762))) (q (q (w 0x2ef60f985ea94bb 0xc0a5dfc3ff11e5 0x1b2c1824bc185d6 0x2ed65da86f89787) (w 0x3a5e2c66f022d 0x273c0e24bc781ae 0x47450b81c69793 0x2f2e372876e942f)) (q (w 0x1bea5e6c58f1771 0xe3404283dd0cb6 0x196e2e68606871b 0x1bee2d987430ed9) (w 0x1db61c3838b10e9 0x2d245b78b4b1359 0x1d3c2b348759722 0x2d2c3594bcf8d4e)))) (q (q (q (w 0x19c45d98b9116de 0x1ace11a82310d96 0x2dd43b683ad123d 0x1e0c27484e31692) (w 0x8c435987070e56 0x1caa359c465046a 0x11945e1c4e31786 0x2f4e434811a97a3)) (q (w 0x2f5611882350d39 0x1b8627386e106d5 0x182636188b10c11 0x21d431b86c70609) (w 0xc0c4c781c490eb 0x171425a89b0931f 0x1ccc3628b6097af 0x2d8627483ad10ea))) (q (q (w 0x2f661a6810b0869 0xc025edc6cb0601 0x17362e686098c12 0xc025eecbab123d) (w 0x4725efc6370d8e 0x2b841814be18c72 0x2ed65da885495c3 0x19aa0a3c887028d)) (q (w 0x15fa5f1c36b01d6 0x23c306865d0eae 0xd40cc81910b26 0x22c40a986dd04fe) (w 0x46c3338677110e 0x1442306c2f301d6 0x158c1c385e314fa 0x2ce41da85308cbb)))))) (q (q (q (q (q (w 0x2e0a5f2c1990a06 0xccc21b4b8387fe 0x2f425f4c0e117cf 0x2fae25a8bd18d66) (w 0x6341028b510bfd 0x2d461508a2d150e 0x1b724c5c98b15f1 0x1b2c35f8303037a)) (q (w 0x2cfc4448b40837b 0x2cfe51c837b0e0a 0x1a4c5b584df1651 0x21b4070811b0cda) (w 0x28b226fc30d0542 0x2d0606882d1031a 0x2b7c56b8a9505f5 0x2f7452142fb9496))) (q (q (w 0x8c411a845708ca 0x273c39281c509c6 0x199c33686371162 0xa4c070818f0236) (w 0xf54150825110da 0x2b5e18686e107b2 0xa845168a870319 0x2fbe5f0830297db)) (q (w 0x10cc218804b0219 0x21d6474887497e3 0xc0c25983d90d92 0x11943598bd1146a) (w 0x2d2c5c88704946b 0x15945574b6f96de 0x64c0e24aaf82ce 0x2fce35f87468327)))) (q (q (q (w 0xc025fac46d13d9 0x129c35349f793ee 0x129c51c4bf78962 0xec40a94bf98962) (w 0x199c31b86770e4a 0x2d3a1d8c0eb0236 0x8e44db467788ce 0xec408d860d0c6e)) (q (w 0xfd45a143b181d6 0x1a2e487868a8c1b 0x294a392c6931439 0xb9c4f54a539162) (w 0x2d0e0858bc693d7 0xa5a5fdc62911fd 0x1b1c0c786371406 0x28b24c7c303131e))) (q (q (w 0x2bec47f8b41040a 0xa8442c8a4310ae 0x2f4416e84de97fb 0x2cac3e48bfd146a) (w 0x6e44228803061a 0x2b5c5a844df976a 0x1f245a082d11436 0x2fac1508b2b10ae)) (q (w 0x6e44228803061a 0x137c17784b50c02 0x157c5a18ab089bf 0x200c12882a10b7e) (w 0x6e441183ff0186 0x28d426f8bb4946b 0x137e5da8995102a 0x2e1a51ac6291669))))) (q (q (q (q (w 0x137c4ca82e717be 0x138c2318b3e89bf 0x11942714ab1968e 0x2cae23684e295af) (w 0x10e259fc46716ad 0x139a5a0c0e10666 0xe0a434c11d10d2 0x23a45b04b43868a)) (q (w 0x2f4435983030d92 0x3543e44b5188ca 0xb9c5a8882296c3 0x180440188451486) (w 0x139c1d78b5e96a3 0x6f4395878f1562 0x208c1d8805900a6 0x216440182f3096a))) (q (q (w 0xa845b08b51037b 0x221c13f43b1976a 0xc042c98ab18d86 0xb9c0758b5197ea) (w 0x2d465a88a4096bf 0xd2c5c186150a85 0x2d461738b5097d7 0x2ff6150880301d6)) (q (w 0x51c5ffc6c310c1 0xb9c0758859096a 0xa845fe88031803 0xc121d8cbb50762) (w 0xd2c21b42cd859a 0xd34036837497fb 0x51e17481469807 0x8a40d94c058cce)))) (q (q (q (w 0x26da603c5410a7a 0x8c1b649b78c6e 0xcc41b6402386ea 0xffc5ec89209813) (w 0x302e26f880301ae 0x2d42606c1990859 0x2d461ff843501c2 0x2d845a8834d1241)) (q (w 0x2ed46058c0101ae 0x1acc5204b5189be 0x1ccc43a46b39046 0x12cc18286c50d92) (w 0x208c520846517a2 0x2d445da86b3108a 0x17c4543800e8d67 0xbbc33b45f18b52))) (q (q (w 0x208c42c87c9096a 0x104243ac00f01a2 0x2f4627188e391c6 0xbec0858a8b10e9) (w 0x10bc2f848758372 0xbec08588750212 0x9442a685090372 0x1acc2df84dd0c62)) (q (w 0x2d4426f8bb50762 0xec435981bc8763 0x259c14141bd96a2 0x213407582e70332) (w 0x16f415088030a9a 0x8ac2c543b18b72 0x1ace59a89a30be3 0xdba43acb6517f5))))))))) (q (q (q (q (q (q (q (q (w 0x15cc5fd4b51807a 0x2ed41d884de96cb 0x42c21b41bd837a 0x101c00743b1869a) (w 0x2ed62e2860489bf 0x30061508afb17d9 0x16f20dec1bd105d 0x8144cc4c0b8c62)) (q (w 0x174c57d8c010bf2 0x2b82600c2a10c52 0x16a2570c4b505de 0xf042c644498892) (w 0xd941d984e6981f 0x8cc5e04c1187aa 0x304e48e84e28467 0xc0a60ac91d09d1))) (q (q (w 0x158c2884c17971e 0xb9c13f4c198616 0xccc2184c1b81d6 0x307e1cf832e983b) (w 0x1d3a5cbcb9709cd 0x30862b383170da6 0x308e172819d04f9 0xebe1d783ab0a59)) (q (w 0x1d4c2c04b97972e 0x309e25984e6984b 0x45a614c1a30525 0x133c2184c2b8cd2) (w 0x1bfe07586fe985b 0x14fa617c59112dd 0x180429e8c31931a 0x30d61e383589867)))) (q (q (q (w 0x1d242b34c378a6a 0xa6261dc6631873 0xf8427e4c3d81c2 0x310631785bc987f) (w 0x232621c62d0b79 0x7f401283a5028a 0xd6a012c09d0146 0xfcc4a84145878a)) (q (w 0xe96251842483fb 0x1d162c785950e89 0x164439c89470829 0x10563a285e90a22) (w 0x2afa2f4c30d06cd 0x223c2724745807e 0x254623687e4911f 0x109a55fc591084d))) (q (q (w 0x10ca466c4e3119a 0x11b46094c45820e 0x8a429d81b4988f 0x2214431453b809a) (w 0x41c4aa84349893 0x3136038800e9897 0xd62627c4af1199 0x10d4628c433078a)) (q (w 0x4140924c53880e 0x21ca035c06b18ab 0x16444664c5781f6 0x1b3c18b4c599362) (w 0x2a7c4314c5b84d6 0x14f4013853e953f 0x317625784e6804f 0x231643188c51409))))) (q (q (q (q (w 0x109a62fc7650b59 0x141c28e4c61910a 0x8ac56d4c638a8e 0x31961ff843495b7) (w 0x292a633c1b11479 0x318257fc25115fe 0x139c4e487210b22 0x318602481b49393)) (q (w 0x9a4e3c9c709c5 0x2df2634c5470a0e 0x3c43214c6b83ea 0xdec4e98c6d81ce) (w 0x23742964c6f9472 0x23742984c718856 0x31d61a5836c98e7 0x27d263bc3ff0839))) (q (q (w 0x2504312862315b6 0x140c186893a98f3 0x31f6190841c98f7 0x27ee442873d13f5) (w 0x104a63fc4890bfd 0x42c63249399272 0xbee08582fa9903 0x144a641c30d082d)) (q (w 0xfe44664c858a06 0x321e22c84a5119b 0x181a5decbbd0609 0x1042644c5c51182) (w 0x10a2645c43d0886 0x2adc2d84c8d81e6 0x16c44438764991f 0x324e28385a89923)))) (q (q (q (w 0x10725e2cbc50d61 0x1c943364c958056 0x325e2398a6e8e4b 0x227a64cc467082d) (w 0x31a264dc4ad05d2 0x12b447d4c9d8aee 0x327e07d8c4e91f7 0x14f2650c4731315)) (q (w 0x1092651c583068e 0x2f2c1b34ca5991e 0x13343124bcb8b62 0x32a6192836e994f) (w 0x3022655c2050311 0x19f40ba4c098046 0x1d2e3a58712995b 0x13f2657c2af1225))) (q (q (w 0x226408b4cb187ca 0x10cc1e284349967 0x3ac44e84e2996b 0x1aa41304cb785ce) (w 0x16e265dc75d1973 0x1cdc28a4cbd8a9a 0xd444414cbf8d5e 0x330e26884329983)) (q (w 0xc0a558cab10601 0x15344974cc58472 0xba43034cc78696 0x332e2a385b89993) (w 0x10ca666c62d0b71 0xffc667c4310096 0x259e173896699a3 0x14f40d783cb0b19)))))) (q (q (q (q (q (w 0xefc3394cd38a82 0xdd44978435086e 0x10da66ac03f0092 0x15040248ad119a6) (w 0x12421a4cd386aa 0x33660ab84f899af 0x336e1e984a309e9 0x337630f85f10c45)) (q (w 0x249a66fc6bf1301 0x1a8411d49278332 0x33861ff8b688d43 0x333a671c34f06e5) (w 0x2b3c2ff4ce58b3e 0x324664888a699cf 0xdba674c3e709ed 0x240a675c3e7063a))) (q (q (w 0xe0a481c5c51182 0x33ac480c8b91202 0x33ae0388105069a 0x1482676c2090ae9) (w 0x13144ab4cef8a0e 0x131c2ec845299e3 0xefc1e0862499e7 0x33de2cf85f699eb)) (q (w 0x33e61cb839b083a 0x16fa67dc405199d 0x1e042f54cfd8a9e 0x340620388f299ff) (w 0xd2c6038cd50a81 0x23443054cd58a9a 0x34162838cd49a07 0xc02683c32106d9)))) (q (q (q (w 0xefc1b74d0985ba 0x342e082843700e2 0x31da686c4af09c5 0x10142194d0f8642) (w 0x1484655851c9a23 0x1c40924cab8b46 0x345631485bc9a27 0x107268bc4551825)) (q (w 0x18ac4544d198912 0x6ac14b4d1b8912 0x347e1bf84d69a3b 0x492690c5530895) (w 0x8bc4a74d2380fe 0x349e15d82fe9a4b 0xdb4011839f0661 0x34ae45082809a53))) (q (q (w 0x10dc219835509bd 0x34b6111858c89bf 0x34be0bf825304e5 0x34c61c9843d06f5) (w 0x14b42988217033d 0x34d628387309a67 0x33c269bc465118d 0xe0a678c47d080a)) (q (w 0x34ee1f08d3987ce 0x9fa69ec9410515 0x221444380f31142 0x81c15e81ea9a7f) (w 0x9826a0c5fb0bee 0x1014616471f8e3e 0x25de2e28976985b 0x2aee1f980ed1575))))) (q (q (q (q (w 0x148a6a1c107086d 0x6141948d458ade 0x6162ec89f50706 0x23f269ac54b1a69) (w 0x2db40ba4d47890e 0x1a6c320867d01fa 0x7d42f5467d8d3a 0x8b41e7858a96db)) (q (w 0x24c45b6825e9a93 0x27544394b6d911a 0x229c07d8d4b8d7a 0x353e35385d09a9b) (w 0x323c21388c110ed 0x10aa647c4c105de 0x354619c8af511ba 0x2bf26a9c46d1361))) (q (q (w 0x2f7c08b4afd8582 0x19419c887c97bf 0x17c11c8bee90fb 0x35562658d4297df) (w 0x2e662d88b990239 0x1df2647c0ed191d 0x22c443b4d5785ba 0x2a860d68aa09ab3)) (q (w 0x109a6adc5610a25 0x17c08e48f791ee 0x357e66f87129abb 0xd926b0c1831499) (w 0xab42de4d638722 0x15dc25186249acb 0x35a631685ba9acf 0x35ae2e284ad0c09)))) (q (q (q (w 0x13a26b6c5670bc9 0xf1c1ab4d6f87b6 0x1472398c7310a7e 0xa942df4d718736) (w 0x35d61538c409ae7 0x26d26bbc3bf09fd 0x35e65dc83ab0b22 0x339a680c1011a01)) (q (w 0x2f9c2984ce7891a 0x5641f6807497cf 0x33b61d38cec9af7 0x330a57fc2a115fd) (w 0xe6467c4cc387fe 0x1cce237873299f3 0x21d2629c00d18a5 0x18ac58f48758ba6))) (q (q (w 0x19761c4865c963f 0x27220c2c59d0309 0x2c06f49c9895a 0xe0426c40dd81ba) (w 0x18a443a40df89aa 0x1366237876c89ab 0xdea17dc2a105f5 0x27123b6c45708c6)) (q (w 0x18c3d148758a06 0x2cc43b340638f2a 0x90c52d49c58b66 0x86434581c09afb) (w 0x1a2e59c8199171e 0x90c346893104c5 0xfdc2cd4b3982d6 0x2e1432083150b8e))))))) (q (q (q (q (q (q (w 0x24ac00b835f0722 0x35f439d85150a26 0x2ce40e181c10066 0x1a7433186d30e92) (w 0x140c0cc853117ca 0x1a2e0b582430d16 0xff62e783fd0b35 0x172418a8b270b35)) (q (w 0xe4451c8b7d0da2 0x9ac1fa8b249aff 0x35fc2e783fd0b36 0xd7c1c881f30d16) (w 0x35f439d85150a26 0x70c01981c117ca 0xfd628181990a62 0x268a1fec17104c5))) (q (q (w 0xa942dd459b8c56 0x2c9649982648b9f 0x35f62fb84550822 0x17fa6bfc5090b51) (w 0xa842de4d81873e 0x221c4428d2a9b07 0x361644c8c8c9a57 0x10a26c3c3ed09fd)) (q (w 0x362619c83fb01ce 0x21ca65fccbf04c5 0x27fa6c5c1171132 0x164c2cc85e711ea) (w 0x363e19c852c9b1b 0x3cc08c4d918a06 0x36562e985a89b27 0x26b26cbc0e7084d)))) (q (q (q (w 0xce42144d99867a 0x367620284389b37 0x367e07b824b0501 0x23842378a29081d) (w 0x7bc0bb4da1911a 0x12d425788349b47 0x369e30785a89b4b 0x205253bca770a89)) (q (w 0x7d42b44da987b6 0x36ae2ca85150a22 0x268a6bbcd7709f1 0x133427d4dad8c52) (w 0x13421b44fb87c2 0x10421b4daf8092 0xd2c5444db1807a 0x172c25b86049b67))) (q (q (w 0x3b425c84269b6b 0x190c36d83429b6f 0x36ee0768bb69b73 0xe0a6dec24504c1) (w 0x46a6dfc3eb07ca 0xe242714dc181da 0xf5448f4dc389ce 0x371e2aa8d729b8b)) (q (w 0xbbc25a8a5113e1 0x1ecc15188069b93 0x373634c871a9b97 0x373e3dd8dc70f89) (w 0x37463208687033d 0x26d41da833b1445 0x2b2c42649b590c6 0x2a8a511c54f0ab2))))) (q (q (q (q (w 0x152c29f4dd3854e 0x150a6eac5070356 0x2a8c5df834b051e 0x2f6c3c74dd78a9a) (w 0x37261778dc91bb3 0x21d428983910ad1 0x194a6edc16b0a06 0x67a329c06904d6)) (q (w 0x182a6eec69b0d0a 0x12b45a74ddf897a 0x2e5421f8d4e969f 0x492377c8e10dde) (w 0x25946a7c00f00de 0x378e0798d8a9bc3 0xc0418282df17a9 0xf5419a83649bcb))) (q (q (w 0x101c08484329bcf 0xe761ce8d809bd3 0xdba6c0c16b04c5 0xc6c64a801f0732) (w 0x37b62d085f69bd7 0x236a6f7c29f15bd 0x236e0828daf1b62 0x10da6f8c10714c9)) (q (w 0x362a6f9c4df06b2 0x7a416a4df581da 0xa745164df783ca 0x15fe109857e9bf3) (w 0xa643bb81a313b5 0x37ee4a0862693b7 0xdba6fec3091359 0x9fa6ffc323003e)))) (q (q (q (w 0x71a700c24301e6 0x1b641a14e0382d6 0x41c14b4e059472 0xa1607d82849c0f) (w 0x2702704c0ab0249 0x6645274e0b8332 0x2aa65548510949f 0x181c43784bb1539)) (q (w 0x383e2cb8d8e9c1b 0x31861498c610529 0x10aa708c8dd10c5 0x14e428f4e1381e6) (w 0x385607b84268a73 0x492552c0491549 0x2b40074e17820e 0x326c21540ad8056))) (q (q (w 0x1afc5294e19895a 0x16c4529c7710eca 0x2d565aa8c8c9c37 0x325270ec3ff1a31) (w 0x38862448e1f87fe 0x218a4aac9550865 0x388e44288b110ee 0x389612282471665)) (q (w 0x1afc0cc8b891301 0x2e263b2873d0ee2 0x389e16e80e10535 0x178a54fc339153d) (w 0x21ea714c5c708ba 0xb7461e4e2b81da 0x38b611786f8987b 0x2a7a66bc04d19ad)))))) (q (q (q (q (q (w 0xd6254fc8850e7a 0x17142f24e2f809a 0x22843aa860a9c63 0x12b407982e91936) (w 0x34cc32086869c67 0x228429586b89c6b 0x38cc2568c9b1c32 0x2a7235cc0f305d2)) (q (w 0x90c3934e1988b2 0x38de197841c9c67 0x1d0443185951b1d 0x12b46b5878b0e1a) (w 0x35ae2698cdc8e83 0x1d526c7cbe10609 0x21c444f87559142 0x281271cc2e901e6))) (q (q (w 0x250c43848f591ea 0xfc42084e3b85d2 0x11e02383589c7b 0x384a71fc30d0825) (w 0x15e43024e13895a 0xc345984e418962 0x391659985309c87 0x391e0b38235038d)) (q (w 0x4621efc6f707bd 0xc4c28a46f781ce 0xcfc5794e4982da 0x12f451c4e4b8336) (w 0x13a2726c705096e 0x393e1ec836b071e 0x13da728c2e30cb5 0x65c3824e5387da)))) (q (q (q (w 0x10f42f14e558d36 0x17242f24e578b8e 0x396e23184e89cb3 0x397617682e30d39) (w 0x130407d814718bd 0x39861f98da09cbf 0x398e13281650e51 0x1cba732c58f0a5d)) (q (w 0x399e25780fb1142 0x39a617f81bb1381 0x39ae10a82190a5d 0x39b611983d7123d) (w 0x39be130859913c9 0xd0c019803b0389 0x39ce3158b349ce3 0x31b4321833f0851))) (q (q (w 0x93c15c82fe9ceb 0xc445d6840e9cef 0x2bcc1da8580975b 0x2e145c981bb15ca) (w 0x2bce5c787510eb2 0x10945c2c3b51769 0x1c6c23b4e79897a 0x85417e46998d32)) (q (w 0x3c4029811a8e37 0x11742e3896e9cf7 0xeac22b8a389cfb 0x139c2128dc309c6) (w 0x15942f24e7f87e6 0x6646cf89ac9d03 0xae615c824e9d07 0x70c0e3820f0341))))) (q (q (q (q (w 0x3a1e02f81c69d0b 0x11da744c03b0385 0x77c1274e8b8e2a 0x17246b641df82ee) (w 0x199448f8749049f 0x7740d04d6d88ba 0x3a146d18177038a 0x3a363448e8482ef)) (q (w 0x3a2e3328d6d1d15 0x1904341867f02ed 0x368c0e24e8f800e 0xd7c62d4da38386) (w 0xd7c4d94e91802e 0x10a408c83b3002e 0x104c1c788731916 0x1be2749c3f30822))) (q (q (w 0x3a5e5d58e9597aa 0x39fa74cc16b04c9 0xeac2734e9b8e0a 0x3a7e0b782649d3b) (w 0x1d9421f88b10ef5 0x1a9c74b4ea18b66 0xed41778dde9d2f 0xe3c4588ea11d2e)) (q (w 0x1d9444284250822 0x16cc3b388e10826 0x2bcc73b43b587e6 0x1d7405386410c86) (w 0x682579c73d0a06 0x19c11c81c10e36 0x1a2432b850d1d0a 0xd0c05386db0eba)))) (q (q (q (w 0x68601c8af31b72 0x14361c78885084a 0x92432bcbd505f9 0x36e4281875d04f2) (w 0xe428680f70c82 0x10fc22e8885084a 0x2af46dd83f306f2 0x1dc434a86cb0eca)) (q (w 0x9e618683130b66 0x2b921bccdbb0f5d 0x2e042c08b930376 0x78415d82ff0377) (w 0xd0c281875d0dde 0x190c36c8753014e 0x1b2c1bd8a390d2e 0xe3c3b2873d0ee2))) (q (q (w 0xc3418980390822 0x16cc3b388e10826 0xa7c57841e187e6 0x216446a88030687) (w 0x54409486568a1b 0x9ac16e871508ee 0xa7c07a886d0c82 0x1b2c070850d100e)) (q (w 0xe3c22a87710cf2 0x1d9444284250072 0xc4c55e83f30b66 0x7841db8c5704f2) (w 0x1044209827906f2 0x2af41da876711c2 0x16cc3b28885084a 0x2ec007450d87e6)))))))) (q (q (q (q (q (q (q (w 0x94414b80cb0362 0x1ff232bc839053e 0xcf4286865718ae 0x109455e80e103c2) (w 0xed413c8765110a 0x1d9c47084110826 0x1fc41bc83f30b66 0x1fc406387c883c3)) (q (w 0x23841bc81e113fa 0x5da0f0c5b30ece 0x199451c867b0d0a 0xed607a8c5a84f3) (w 0x368a286c4c70705 0x5da13dc75d04f6 0x1414374867b0d12 0xe41c783b48a0b))) (q (q (w 0x1d7421f8278876b 0x9e674780a70a0a 0x1ba433f843f04f5 0x190c320837b04f7) (w 0xd7c19c827901ee 0xe3c1f983b5066a 0xa7c14b45058072 0x1d7412088030caf)) (q (w 0xb840a8467b887e 0x197c23b808f1416 0x19941bd891f0e2a 0x14a474686e88db7) (w 0x4a40a845298386 0x1b340f1847705c2 0xedc19e8e850d06 0xfcc294867b0db6)))) (q (q (q (w 0x63c107803901c2 0x71c11a82390386 0x5c00e87f118ae 0x19e434a8abd0a0a) (w 0x2214212838f0ee2 0x5461f985b30eca 0x78a1dbc45d1d15 0x3a1434186f1049e)) (q (w 0x83c11a83b7067a 0x5c00e81c70386 0xce413c424f871e 0x93c1da833506be) (w 0x1dc434a876507e6 0xe3c2d98767111a 0x26bc62d424f8072 0xed674883390332))) (q (q (w 0xede18783351359 0x5444fe8c57049d 0x1d9c47084110826 0x16cc3b28885084a) (w 0x7843d78abd07e6 0x190413d41519b76 0xfcc18783b70c86 0xe407b83b51d22)) (q (w 0x3a7448f41e1871e 0x247a127cbab0462 0x93a13dc33d032a 0x23a445886f9046a) (w 0x1d9444284250ede 0xe3c22b83f30b66 0x38143ab81ba849f 0x1f3a0ddc2310d4e))))) (q (q (q (q (w 0xeac62e43b5818e 0x17420ddc1bb0a0b 0x141435381a11a4e 0x68601c873d0376) (w 0x1b2c0d080f71d35 0x1dbc47487710d2a 0x22142128039071e 0x2af41f985b30eca)) (q (w 0xc34189846508ae 0x9e20d0cdbb049e 0xc3c19a835f03c2 0xe3c44283f310c6) (w 0x2de40e341bb8072 0x1bd400b801d18ba 0x115c1c786651366 0x1a540d081bb0a0a))) (q (q (w 0x10943b788e90ee2 0xfcc2d98765110a 0x10442098151157a 0xfcc2d9876711c2) (w 0x6860d8854082a3 0x201c0ddc2510cad 0x93e128829683c3 0x98213cc16504c9)) (q (w 0x2f545e04505848e 0x1d74122869b0a53 0xce41db86eb087e 0x5ac382864118b6) (w 0xe41c783f302d2 0x193c365827904ca 0x238420884130ee2 0x1d9444284250ece)))) (q (q (q (w 0x3d455e83f30b66 0x1a6a0a8c151157a 0xbf42e8c2e105d6 0x1b362e883008cf7) (w 0x1be236dce5917a9 0xe3c62d46e9846a 0x1d72377c4110826 0x2af215dc27d0576)) (q (w 0x14141db46f181f6 0xfcc22b84630826 0x1c6e3278e988e2b 0x5a413249ad8ee2) (w 0x3d407c837b0c86 0x250459a49af897e 0x174c2fb88030ada 0x2bce315883a93fb))) (q (q (w 0x9145ea4b7993fa 0x2cd416e826105fa 0x2de441b862b0d4e 0x10a41d9885708aa) (w 0x193c36584a3135e 0x322c3b288850ee2 0xfcc2098411071e 0x12bc2d9876711c2)) (q (w 0xcec1db49af90b2 0x26bc0a84b818612 0x10a40198e88935f 0x26b42d94bc181f2) (w 0x5424d7c9af135b 0x10a24d7c9af0982 0x2ccc2974c5781f2 0x36e602b83689a4f)))))) (q (q (q (q (q (w 0x34c46efc2470c85 0x104c36082630626 0xfcc25f816b0822 0x90c35f872e8d83) (w 0x14ca698c5b30ee2 0x180e0cc8e0b0c06 0x11da4d7cd31135d 0x30e2698cba5087a)) (q (w 0x9940b4827904d6 0x64a135c261048e 0x1a9c48f805717aa 0x8c433141939366) (w 0xdc2b381c50e92 0x64c1d984290062 0x164c12285e504d6 0x9e4132826102d2))) (q (q (w 0x10442098c8b08de 0x22343b8864f0d2a 0x1d9c4708765110a 0x159a0c9c3f30b66) (w 0x15c1b3426b8722 0x8c46b64c398676 0x5426b6c6f908de 0x1b020c9c9af0326)) (q (w 0xfcc0c9816b1782 0x1dc4327869502a2 0x22143b3887911c2 0x14ca0c9c5b30eca) (w 0xd7c0bb46c18332 0x190c05384291b36 0xae418040a7862e 0x1a1c36780a70006)))) (q (q (q (w 0x1a9c332837b0cfe 0x1dc434a86cb110a 0x1044209838f1916 0xfcc2d9876711c2) (w 0x19fc0ef4003897e 0xecc1d68db8814f 0x29c36986a7062e 0xc00280011782)) (q (w 0x10442098c8b071e 0x1dbc34a88e10dca 0xfcc2d987710ece 0x317c0c98151110a) (w 0x49c07a80a88007 0x8d45058134814f 0x3a140e181c7032a 0x190c00e80170036))) (q (q (w 0xdec34c8687014e 0x1dbc25f838f0d4e 0xc3b886750d2a 0x104420981511916) (w 0xfcc2d9876711c2 0x29e19d8c568007 0x368c18b86d30cfd 0x10a4018803706d2)) (q (w 0x2a600083b3075a 0x15c6d180370851 0x1a9c4d9867f0676 0xe3c00180010152) (w 0x1b9420884131916 0x1dbc34a88e1110a 0x16cc3b887670eca 0x12bc0c9815107e6))))) (q (q (q (q (w 0x2594578400382a2 0x92c1db8e04806f 0xb0c39784290332 0x15e1f980fb097e) (w 0x1dc435f82c3032e 0xe3c6458765110a 0x23841f984110826 0x166a054c5b30ece)) (q (w 0x15b40c441358b0a 0x544054800282ef 0x2a612482ba8007 0x35b20e1c4af02a1) (w 0x65c16141df8dd2 0x223425f81de8573 0x23841f9841102a2 0x1a720efc5b30ece))) (q (q (w 0x77c00142bb85ca 0x9ec5c781c08007 0x15943ae824d0d3a 0x140c39e85130bc2) (w 0x8cc03381c483bf 0x1a9c48f865517aa 0x19e702827b1472 0x1f0a126cadb1bf5)) (q (w 0x9ee3d487ef018e 0x59c2878e5900cd 0x3d42148e0503be 0x1421e88850d4e) (w 0x5446dd83f3097e 0x21e43b886950d96 0x1d943b38733111a 0xc3418981fd0b66)))) (q (q (q (w 0x1b6c73840058006 0x392c5e084290a1e 0x1a9c36c870501f2 0xc3400284bf1472) (w 0x1dc434a83f30626 0xc3b38733111a 0x16cc3b2873d110a 0x104c0a881fd087a)) (q (w 0x16cc3b388e107e6 0x144c2c785e4800b 0x2eb47248e8280cf 0xfcc2818be51c96) (w 0x21e447087710d7e 0x16bc3b2873d0ece 0x1442b41678006 0x17dc1f3857283bf))) (q (q (w 0x18ac2e988d509ea 0x23544a0862285cb 0x1ecc3d0862b0ba6 0xc5e3cf87a90f6a) (w 0x38141b985270ab9 0xb244a5435f8666 0x128c404862b120e 0x23541a1455d88aa)) (q (w 0xecc21480e110b2 0x18ac46a8c788687 0x10a22b9c29f04a2 0x1c438280f506be) (w 0x2ec065800f005e 0xc3451c81b91036 0x11c420983070626 0x15741a18573076a))))))) (q (q (q (q (q (q (w 0x16ac1f981df1076 0x1d9c47080030a16 0x10f42d98765110a 0x70c0fe8455062e) (w 0x64c0a884a3000a 0x13040c987f11b76 0xae4702419382a2 0x64c3b886bf02ce)) (q (w 0x23842078311140a 0xc1f985b30ece 0x1cba0b3c1510766 0xfcc34c8bad0b2e) (w 0x1dc435f80050006 0x16cc3b3887911c2 0x54421e81930386 0x11f424683828007))) (q (q (w 0x12e40b38428800b 0x22140a883f301f6 0x59e0c985b30eca 0x65c23880570825) (w 0xfcc25f82c30006 0x1d9c47087710d7e 0x64c2d98765110a 0xe0a88167087a)) (q (w 0x281202bc59d0c3d 0x2e34699415191c2 0x64e019842882cf 0xde20e1c59304bd) (w 0x253440141df853e 0xb0e2a58cee8573 0x179a1a1c0030fc1 0xcec214435f8386)))) (q (q (q (w 0xed628185148677 0xcea126c5d30499 0xb2c465433b81fa 0x1f222aec62b0922) (w 0x9344d4467f82ae 0x3c0d48292849b 0x3446fc81791282 0x1b3e12882d1017e)) (q (w 0x20ea369c0f3176d 0x5fc16146d9895e 0x12bc6dd87a88587 0x5e40be80368db7) (w 0x37e4167824c806f 0xdc13d8473107e 0xc3ed86db0222 0x94425781fd0946))) (q (q (w 0x30a2126c2b903be 0x34940e8427b9282 0xa4c16e894102f2 0x94408781a9007a) (w 0x34400781a9052e 0x9440ef8343017e 0x1e6a0efc41f0572 0x7f423981df1b76)) (q (w 0x195e0d4865683bf 0x2ec065800f0206 0x9441a181df0db7 0x15cc1bc41df8572) (w 0xc5a2b9c0030fca 0x15cc36d82751b76 0xae4128824d03be 0x7f422a84a3095e))))) (q (q (q (q (w 0x3146f041df8fe2 0x9360ab82a30172 0x188c18bc2f71a81 0x24a22b9c62b0ba6) (w 0x141438246db8206 0x141647084130626 0x104c130830f1bbd 0x12fc1bd83f3014e)) (q (w 0x179428789b2814f 0x9841328593003a 0x11bc25f80a70826 0x1dc4327843d07e6) (w 0x22143b3888d11c2 0x7f40ef85b30eca 0x29c2b98856814f 0x1b6422a84a31006))) (q (q (w 0x29e0ef877503fa 0x21620efc17f1bf1 0xf2c26940a7814e 0x276a36ccb350516) (w 0x31c3fa46e99282 0x31c3e8479f8f9a 0x1b3c40147c38f6e 0x5e46fc46cf8fe2)) (q (w 0x1eec3dc8af1059e 0x12543cf87c30d9e 0x2af400180fb01c2 0xde4609846708ca) (w 0x141442246cf814e 0x39fc1e983710aae 0xc1c212833309ce 0x1fc47083f30826)))) (q (q (q (w 0xfcc2128039102a 0x238438a876f11d2 0xe43b8864f0ece 0x1d944428425157a) (w 0x304c36783f30b5a 0xdc61a18379014e 0x17ea100c2010bfd 0x31c3db45059352)) (q (w 0x3c12886568d9f 0x31c05d80cb0f76 0x11cc07080030d9e 0x195e0fe8abd01f6) (w 0x9363e8824d0fd1 0x195c3f787b901f6 0xc55e81fd08e6 0xdc16782728caf))) (q (q (w 0xde154825115e2 0x38401b80fb0ff9 0xc3ed883f157a 0x1b3e3158856806f) (w 0x38456f8d4110d9 0x1f9455e85d30c56 0x78238ac0030fa6 0x32920f0c8071632)) (q (w 0x744110804f0666 0x26a4007806f034a 0x32c0f0890704e2 0x1c5455e80e10176) (w 0x115400183f3092a 0xde432b81fd006e 0x29c37880a706e2 0xfcc5c08412806f)))))) (q (q (q (q (q (w 0x162c30f404f88be 0xdbc2a884ef07c2 0x494209830706e6 0x1ee402787eb00fe) (w 0x22142128333049a 0x16b43b3876511c2 0x1fa437481e507e6 0x3d400184950fa2)) (q (w 0x1fbc3fa862b0ba6 0x7f401b8abd01c2 0x29c1b883790cae 0xe0538abd01f6) (w 0x2e042f2850f0ddd 0x104c2c98247003a 0x39f41f9826104ca 0x13e1b8883a806f))) (q (q (w 0x21420d2c03d03a1 0x1eba0f0cb0d1a6a 0x34720fec0a71576 0x7bc182422184b2) (w 0x1dc43278036849b 0x16cc3b3888d11c2 0x69c16540378072 0x152c28389070a82)) (q (w 0x3a7c36641a78922 0x2e0400e87050dde 0x98422f824704ca 0x1dc432786cb0cfe) (w 0xfcc20984110072 0x12562d9876711c2 0x4446e58d231031 0x13e4388850c89df)))) (q (q (q (w 0x4c227dc62b09f6 0xb4c10484c70172 0xa5417a88a90ae6 0x1ba431582610482) (w 0x13bc27d87f70546 0x3841f9841108aa 0x38427784fb0f7a 0x4c61f9841108aa)) (q (w 0x20020f0c1e1100d 0x35020d3ca27034e 0x174c151829515ba 0x8240d387ba8413) (w 0x1904375875d0482 0x10fc0f0862b01ea 0xcd4186830f0d32 0x384098835d0672))) (q (q (w 0xe3c22a80390666 0x4c61f984130822 0xcf41518d1d1025 0x1c1427d8a390fee) (w 0x9945c0801d09de 0x98422f8241048e 0x38424a83430262 0xdc01c87710c9e)) (q (w 0x2af43b28885084a 0xdc402781fd014e 0x104c208838f08aa 0x16cc3b388e107e6) (w 0x1dc432788810006 0x3472001c0030b66 0xc42c403784a2 0xe616281ea8007))))) (q (q (q (q (w 0x37f2027c9a91459 0x1e1c00140a7861e 0x23842818bac8007 0x15fc17f413190f2) (w 0x2ddc17f41a78c0e 0x7f610281ea83c3 0xd92104c6851471 0x237457a42f58712)) (q (w 0x1b7c1b343439b36 0xe262aa8d6886e3 0x38421fc3f315ed 0x13be0788640892b) (w 0xc7e1f3831f06dd 0x2bda27dc2ef169d 0xc42a457381da 0x23ec23388e28aff))) (q (q (w 0x1714517465787e6 0x36e52b80da8cff 0xa4c10f81a5021d 0x9c412882c70346) (w 0x272404a808e834b 0xe3c1bd86990cbe 0x182c220821b0776 0x4540a781530826)) (q (w 0x19c433c88e10f1a 0x21cc389870b13aa 0x1ebc1f984c1151e 0x43c0178aff05ba) (w 0x107c07080bf092a 0x2562bf80c70266 0x25414b81a90c7d 0x2fc0d2409584a2)))) (q (q (q (w 0x31ec489881a822b 0x24ec4898b10829f 0x214c2a785410a02 0x2a5c4a0884b029e) (w 0x5e40878aff0352 0x4544cc81df02c6 0x2fc12883f3083e 0x53e58c8296822b)) (q (w 0x25405f80d1022a 0x2562bf8251018e 0x36c05581031159 0x25420f840d0156) (w 0x21419a864481b7 0xe542e381f70852 0x1e0409d85e70bd6 0x251c0308675110a))) (q (q (w 0x27fc0df87070dfa 0x1eb43e3881308e6 0xd0c6e7411587e6 0x4c08a41a58f7a) (w 0x19d40ed813b0ab2 0x27fc0df870700a2 0x1eb43e380ed08e6 0x244c0d2411587e6)) (q (w 0x6961f9879b01da 0x6920dfc5550b7d 0x86e1f98115145e 0x212440c80ed0685) (w 0x86c1a1c7b310a2 0x170c309896b0ab2 0x286c0df85090b52 0x9d41f980bb0162)))))))))) (q (q (q (q (w 0x2b2429843bb84a2 0x163c4ff86fd0e7a 0xfcc08a821b034a 0x76c2aa85590686) (w 0xeec0a780cb003e 0xaf44d481eb03f6 0xdc13a83f304e2 0x292c56f8297031e)) (q (w 0x2bf4007401f84a2 0x77c0bc850903d6 0x6a400f8a871332 0xdc5258adf052e) (w 0x9442bf809501b6 0x18a4465401f8fe2 0x23843918d0c806f 0x153c2dd40958822))) (q (q (w 0x4560bd8a4c81b7 0x7c152829d0fe5 0x23d457c401f8006 0x2384209414f88e6) (w 0xb9c0798bde834b 0x9c66398c8c8437 0xd0e2568c9b10e5 0x238433789d51d25)) (q (w 0x313a1ddc6b70d7a 0x7aa220c46507e6 0x29340f545018ada 0x1a661bf84da8c27) (w 0x26a46978acd0c25 0x76e0eb81db043a 0x179a309c0f7014d 0x53c3dd46cd91ea)))) (q (q (q (w 0x310c40483f3018e 0x21620a7c8070fee 0x53c42b8c43154e 0x3a0a7c57f003e) (w 0x288c22246eb80de 0x1a040b9801506ce 0x306428a837b0aca 0x1b342c785c70a22)) (q (w 0x1cdc2bf81b9083e 0x379c1f98a050e06 0xc3423288c70dbe 0x53e0a788151076) (w 0x215a0b9c0770dd5 0x1554222414f829e 0x32bc2bf814f108a 0x379c635414f8afe))) (q (q (w 0x1a4c30685150a22 0x1c3c47088790262 0x213428188630e16 0x205425683f3061a) (w 0x136c27a45119076 0x17dc1be837f0736 0x153c22244db8ec6 0x14462ef85110d9b)) (w 0x15dc2518dad10b1 0x213419c8d9113d2 0x104c37e88850e7a 0x378c3f3061a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,139103322218702),(3,216055242866692),(15,824251646380515380),(17,1044949476249747589),(18,8154397717272777048200),(19,9187550532977523703905),(27,1148557009912299708),(28,75564874335436931207626906),(35,1035941177416278159),(39,9334881264245931360420),(43,1153061708313157854),(49,900803498021822473),(51,14021128846213328445476),(53,7932928701997742432391),(58,62871559003799854209179781),(60,110511187443849),(67,186931808477266),(72,4422080338314117699579800034803847),(74,436899747228983378),(83,27203967239142594794635270),(84,124833028297934009629335590),(86,13221716102),(90,100067639189659),(109,1153058409308160169),(110,116560313417880),(111,139653010940118),(138,9335097462319832473769),(152,15385048483766427336781),(154,9408979015306290380975),(158,12483567771),(162,1035950524204638342),(163,1860056471401062422),(167,623977397066016478629557084212),(168,15385039471619370270793),(179,886453927976544622506294968343),(185,92919001399433),(187,76473302878739515617616004),(194,9408970007006248550533),(197,2793753),(201,12617964804666367746055),(208,8560329705973257527431),(210,229253879316548),(211,945896818533013499996260646974),(221,824258248752439446),(222,8412530502476195242009),(223,136904567095465),(225,169333045501988),(228,136901614051380),(229,833265998501306502),(237,626467786025377615198645682312),(239,1031427681043259561),(240,14094753694022032146479),(241,216057927548972),(252,105015844151461),(254,130304611565733),(256,9445872506202152607909),(260,162184005533772),(261,71333560125763489279221905),(269,5838921753),(272,8523224525001905586323),(281,21475221521),(294,21475205157),(295,828762948898177174),(309,1639370194458026028),(312,255045269985471697525504524313),(316,169328347815977),(317,77075810226508335091646633),(322,31133049957879183223218214),(325,1153061709319880894),(348,1491065),(349,1819488887966720044),(353,1040457421158785193),(355,103915996954781),(357,139100905914525),(358,68726725247024),(363,138551150149788),(364,1135012122142802076),(365,47832917008437),(370,631425893006363295082123698357),(378,12101482989454908506180),(381,628948804001927862463782781063),(395,77380661434362018496241847),(399,8301958181607116439685),(405,8560320698775009263749),(413,12617964804669790674951),(417,4685909891720541560854),(431,14020912673430140526628),(433,436900846606368797),(440,1873537581858717704),(444,10201538647),(445,224306412503116),(452,9408960999808268959913),(454,24483625863555102978187268),(462,1153060606586691772),(466,1540353673946349638),(471,1612345298024800335),(472,999917328266616967),(474,1603338098971279396),(475,1825632291587963895034968969199622),(477,11474325221644538421270),(495,3542180230654153293840),(506,59488956659663841706005026728650768388),(510,1387164214124494853),(522,114852565035852490252918852),(534,279253416688271382),(543,572025877991956502),(544,563003285574426646),(546,136904768397465),(548,1126024166489415858),(549,136904768413849),(577,121510330744989),(578,139103053660317),(586,680113371110629461),(618,1148557009912176828),(620,14021056788617746849869),(621,633902076238838756264248049878),(623,1040453574142902404),(631,14942254526617757040644),(637,572010485164728405),(640,1139541013222080686),(642,9445872513898734067886),(646,1148541615004565708),(648,344407132089113512475296586969297332133973),(660,1819630175210823721),(668,71335183677961894102401192),(669,131404995559591),(686,1148557008301310109),(697,572025877991931929),(703,16643711061),(717,1148557009174143198),(742,69825297104955),(743,1153058409375260841),(744,26575626284),(756,12101519022649973981192),(760,131407076245695),(769,7261870199318850177467665080557609),(772,69827176415294),(774,1531277205727518788),(776,1157563659545469103),(777,1825632291588037682010163356295174),(795,3449113),(796,2629913),(797,15237379929192538488851),(798,21542150166),(799,12147990662),(800,222652312633348),(801,224851335888900),(802,147890354372684),(803,235303877705781),(804,68725651447861),(805,31133308234815862091358230),(806,12147802140),(807,3547445),(808,3579091736498750930966),(809,21762140573662811898560516),(810,3252489),(811,572010484829167645),(813,1720444884026376251),(814,4612235513113841639501),(815,3350799),(816,15384953880132746133523),(817,213858904293420),(818,213861052039244),(821,180871340670984),(823,3514649),(824,3547417),(825,118211661643980),(826,3547421),(827,4685909895568832315421),(828,3547423),(829,217724777529388),(830,421966752096624259329823143097241952206852),(831,572025877857714205),(832,3350821),(834,3252519),(836,3350823),(837,886396201694690895436865437737),(839,562996686222671901),(840,1771072099553237975048),(841,3481929),(842,3547433),(843,216060075294796),(844,1144036915261587661),(845,217707194990636),(846,222105241501740),(847,224854020571180),(848,14314894102872073764880),(850,3350833),(851,222657145061452),(853,855785096552300595),(854,68725986992181),(857,9445881522747927675086),(858,69824827531319),(860,38387896242242555199545369),(863,3547447),(864,13208364209364596613161),(869,3547457),(870,1121523312956350617),(871,141304358772860),(872,3252549),(873,66526292402201),(876,77380661434347724711051454),(877,7010591510957722378375),(878,1396185707164516377),(880,3579091732649990455304),(881,170427993727014),(882,3514697),(884,9408668240540165546134),(885,761192459464155268),(886,115457101795687044351639596),(887,841829452995864779944466890756),(888,626472923996743212755701112905),(889,3318097),(891,1261055726097424392),(892,991280),(893,2941049),(895,170427993604121),(896,27917492232),(898,218254266122244),(900,8560118009300698333224),(902,3449175),(904,9445872500153832251552),(907,1878056574514536489),(909,238051045842985),(911,11363433065477054709764),(914,10367398970685036765209),(915,34088417640484),(916,11363433065477054996486),(918,1878060425020194852),(919,170430141227058),(920,4706091024657542299553403883536518),(921,1878069770868924493),(922,3449189),(923,3481957),(926,3383655),(928,38388006954235494054682697),(929,3481959),(930,1044962122310688903),(933,1544768760739938326),(938,115767265224433358701256726),(941,136904701681848),(943,140202833862860),(944,9445872513899875238061),(945,9445872513899271258316),(948,3121529),(949,1153061708312854707),(950,1837521980522930254),(953,8120606770),(954,8120623157),(955,9408668240540568223894),(957,210015244730455),(958,991294),(962,2810165),(963,1040505),(968,136904768299161),(969,756683907134595081),(970,900799093062967305),(1014,3691421734),(1072,2621495),(1073,12618036868861838114889),(1074,12618036870511105556559),(1075,1040433780048076967),(1076,436900846270357512),(1077,436900847075663880),(1078,855785096552554646),(1079,1720444885033271358),(1080,1720444885033271351),(1081,1540282755446382614),(1082,13134545706772720951337),(1083,1720444882952806462),(1084,3416421),(1085,3468379737509561810952),(1086,3800466176181677662233),(1087,1540284404713701401),(1088,20669980725),(1089,1148536116574019782),(1090,3383639),(1091,3383607),(1092,2547993),(1093,279253417023709206),(1094,3416445),(1095,1715924790651093072),(1096,21475172369),(1097,1071984270166614182),(1098,153937466810393),(1099,1153061708313116883),(1100,2810137),(1101,1265563178176757782),(1102,13023973324872827199510),(1103,12655038443398636167190),(1104,1540282755446104086),(1105,117108525547652),(1106,1126024165952250003),(1107,1396163717401862197),(1108,1153061709319864540),(1109,186923151450197),(1111,12147957894),(1112,3383679),(1113,69827377725527),(1114,1540278907021344823),(1115,136904768167988),(1116,1013428127551529110),(1117,20670210101),(1118,1148557009912430812),(1119,1612349146651205702),(1120,3137657),(1121,1153058407294894249),(1122,255046176938135870873455444041),(1124,201766424133708),(1126,3579091739248268337174),(1127,572010485097603134),(1128,210562987049040),(1129,188571949088836),(1130,9408979012007419617453),(1131,140204713124072),(1132,3121461),(1133,8191322753158112985223),(1135,2548021),(1136,3416405),(1138,8707894651363880632489),(1139,8560329705974398525606),(1140,3514721),(1141,2891838),(1142,2629941),(1143,20737146928),(1144,1873550777609060432),(1145,1040449725517078678),(1147,115465033918161135642271766),(1148,115465033918161135642271814),(1150,990909030104408265),(1151,1153061709319864508),(1152,8302003219252859027591),(1153,572025880273731639),(1154,3137857),(1155,1148557008301686972),(1156,9334908288592877338778),(1157,2629943),(1158,34088417624100),(1159,1860020734655873062),(1160,169328482099236),(1161,136902688047273),(1162,1116976828281159732),(1163,3514653),(1164,12147957844),(1165,10268344372),(1166,2891897),(1167,3320765255823988736044),(1168,117110136160388),(1169,968384434159108228),(1170,3088693),(1171,38387195238940657773371433),(1173,7220787912409933663545093641322532),(1174,9445872513898734067869),(1175,1044947826982305928),(1176,3416373),(1177,2793781),(1178,187470289715236),(1179,3136315825087020679204),(1180,3984951637365402255428),(1181,3726683702387559399460),(1182,436899747094724676),(1183,6789226069126456328324),(1184,140200551833772),(1185,25703202864),(1186,29140413972516),(1187,3514709),(1188,1148557009912398008),(1189,9445881522747390509238),(1190,991287),(1191,8120680496),(1192,9297915671219567656989),(1193,1720444883154198590),(1194,8191322743814277611670),(1195,9335052421375286984858),(1196,186922681532467),(1197,9445746390018014355616),(1198,563016479579717661),(1199,115465033918152339079282710),(1200,118207768879236),(1201,1279091020159754252),(1202,100615582834820),(1203,2547767),(1204,1860016886029533206),(1205,1153058409375260853),(1206,3221430294),(1207,68727665008732),(1208,4612235508163019161636),(1209,563017029805056036),(1210,14295670918),(1211,1711437685778554909),(1212,14295441542),(1213,69825297047590),(1214,1121498015665127448),(1215,2621567),(1216,1396185707164614694),(1217,3375166),(1218,10537345158),(1219,141304358969440),(1220,3136315827836940746760),(1221,69827377725502),(1222,1121523314164293758),(1223,455617249380587450256148602888),(1224,9298203974172413362340),(1225,8560320698775009566884),(1226,109953914445833),(1227,10134536324),(1228,1121499673590669476),(1229,4095636601008770613294),(1230,38387490409365485067534399),(1231,3137879),(1232,3579091732649990471688),(1233,1153061709319880926),(1234,92363875885065),(1235,9298203974172413624516),(1236,139100905971886),(1237,3449129),(1238,66527231909929),(1240,563017030140936284),(1242,465527381693864558343302455483131960115204),(1243,18858098736),(1244,99517816225964),(1245,9335097462319832735940),(1246,175930383720496),(1247,391859901523484697),(1248,1396149973036736550),(1249,13825794191),(1250,66526158290997),(1251,4686022487209388245054),(1253,136904768413877),(1254,1603340847750471748),(1255,3481897),(1256,1126024165750956215),(1257,119998505593084561550655492),(1258,3514711),(1259,2810167),(1260,226505905651804),(1262,7379593938175154380825),(1263,3579091739247999860806),(1264,1711437685778645084),(1265,1139534965237235890),(1266,1531277205324840989),(1267,1396146124611698710),(1268,1540282755446382662),(1269,30239120105480),(1270,68727664771134),(1271,571987391796158472),(1272,4161183794),(1273,10920801280799883444249),(1274,140204578291884),(1275,68727664902206),(1276,1544764912113598486),(1277,15237506057473788264470),(1278,77380661434350473758605366),(1279,1531292598487629853),(1280,154489773195356),(1281,153941761531912),(1282,12544240884268099321929),(1283,136901614182452),(1284,1711554783766872149),(1286,4685909894469455093830),(1287,186923151433779),(1288,136901614297140),(1289,153936527171609),(1290,193522570109020),(1291,216195324518277128),(1292,1261030437330010129),(1293,17047216301),(1294,12101392913613734617113),(1295,153940822007830),(1296,18791718937),(1298,26297162157928486757777430),(1300,14020088513049064480837),(1301,21476286526),(1302,846777897297813668),(1304,109957941469253),(1305,130306356609221),(1306,1148557009912316094),(1307,14021056788619290443861),(1308,217709342736460),(1309,1044962122512515238),(1310,1121523316177813670),(1311,3579082725450735730756),(1312,141304358969468),(1313,141303955308668),(1314,18791194649),(1315,105015575691437),(1316,2531609),(1317,1121500773102297238),(1318,9335097462319832473764),(1319,11437445230550092947481),(1320,1720444882952634419),(1321,13909417040410885677094),(1322,27649056776),(1324,2287643984011888607240),(1325,238047824592932),(1326,1261038134985170951),(1327,414377900465397782),(1328,139103053717710),(1329,141304224751742),(1330,122060220833942),(1331,1540278906014556182),(1332,6715430092779323318406),(1333,108312969494662),(1334,328789163828781078),(1335,69827377725495),(1336,34088551882790),(1337,62870636653085369849487502),(1338,208915598639155),(1339,77077544414117043620905126),(1340,229256563753013),(1341,12819259445),(1342,3121509),(1343,3407934),(1344,196271215165548),(1345,76169374120720743953432709),(1346,1013428127752904902),(1348,123709756727494),(1349,118210789040275),(1350,118209782145156),(1352,238045945315336),(1353,136904567234744),(1354,8412562077158187901096),(1355,896317493198864519),(1356,5192920848324896149781944565596316),(1357,139654017376430),(1358,38387490413869084560539692),(1359,15237474527328594370598),(1360,8781695141208258961583),(1361,136904701452472),(1362,828754151395762311),(1363,572025877991956535),(1364,1265570875697807428),(1365,9445746396066401747101),(1366,1040455769877504071),(1367,37783433323425291303231529),(1368,34088551858198),(1369,828762948695810071),(1370,69827377963100),(1371,3088727),(1372,4464575988282216226838),(1375,1540298698834763798),(1376,572025880273731646),(1377,4706034071859358359526735292186756),(1378,819750800968704151),(1379,105014636109975),(1381,117661166788679),(1383,9445800442560800989344),(1384,1148541614467629206),(1385,8523224525002509566087),(1386,12214525975),(1387,1585335794821480533),(1388,1153061709118161007),(1389,1076461478293684399),(1390,77380661434325732129390767),(1392,69826371133488),(1393,76473819184913246393303190),(1394,1612349146651205670),(1395,8560329696077853819015),(1396,1148541614467727510),(1397,9664077865),(1398,572025877991956509),(1399,828762948696850495),(1401,141304359002208),(1402,13208332683068834390054),(1403,572025877991931926),(1404,208915733127260),(1405,77380661434328480975610037),(1407,1121500773102297223),(1408,77380587633865579531305157),(1409,1720444885033402430),(1410,210015244755031),(1411,8523817008),(1412,1130533264211607716),(1413,1531362422240747602),(1415,222657480679500),(1417,170430141227061),(1418,170436517593175),(1419,824242854582960260),(1421,109963377180735),(1422,633901773896644841369205645522),(1423,9408979013657022865618),(1424,5838921781),(1425,846777897163571333),(1426,22884556836),(1427,3136320334185749331972),(1428,414377899525873672),(1429,1585335794821480477),(1430,130307430383781),(1431,229254349103172),(1432,229253879201845),(1433,31131979875570177766735876),(1434,1153061709319749822),(1435,138003139313814),(1436,1337624618357661737),(1437,193520556802139),(1438,153935319080979),(1439,3579051190356531191833),(1440,999917328869679127),(1441,981902929958609095),(1442,1585336894333083677),(1443,1585336894333083733),(1444,193520556793941),(1445,18790686739),(1446,130307430523052),(1448,7674750867053080666247),(1449,1148540514956067020),(1450,846844681832268996679970267158),(1451,414377899123466265),(1452,1720497661725851710),(1453,13208332681418425950249),(1454,13208332683067693391913),(1455,563003283426484249),(1456,14295670812),(1457,7674777890300112208007),(1458,77078356174455572153204908),(1459,1148536116574019785),(1460,1139527817807634633),(1461,99135643833552435346219033),(1462,15385147558008279416877),(1463,218271848931353),(1464,1261048030589820950),(1465,1585335794821406800),(1466,208915598639163),(1467,1720444884831576111),(1468,77078356084380282143899702),(1469,3320778767723590647824),(1470,4575283472122610548780),(1471,4575283472122811891761),(1472,27204041057644087159070738),(1473,1040453574143418569),(1474,14093884498192559104071),(1475,153935319080968),(1476,13909417045359224873001),(1477,29319956358351318570876972),(1480,153934379556869),(1481,544994935452770340),(1482,102762421323924269376258052),(1483,13209454080476299665487),(1484,8120377352),(1485,11953868506667541897220),(1486,1396220891536703526),(1487,1603340847884836932),(1488,14610258205025279508553),(1489,9887819639268466335748),(1490,1603336998922854436),(1491,4575283473772683313201),(1492,37480722140567033904218156),(1493,210015244501051),(1495,29058342934),(1496,8781695141208057897161),(1497,2621499),(1498,1720444885033402462),(1499,8120377366),(1500,14094897809210108289103),(1501,21475876923),(1502,1711543788650594349),(1503,1040449725718405270),(1505,53332622934064),(1506,20736843798),(1507,117110136258694),(1508,1914056232663302152),(1509,544975691784421384),(1510,14094897809208564785231),(1511,4021840617514677665836),(1512,436900847076155474),(1513,194065480204296),(1514,222105241526313),(1515,69827377766492),(1516,968389382095954055),(1517,3547198),(1518,945824576877196547209141010476),(1519,4160954390),(1520,21542150152),(1521,2951807851953412841480),(1522,13208332683068297371689),(1523,108207052178234428346875942),(1524,122060219670551),(1525,636378257774015593834987724966),(1526,75264044833085625088704680),(1527,34087612129297),(1528,8191322758107861549202),(1529,2941239),(1530,563017030140674077),(1531,1824027674583752780),(1532,1783495277937418316),(1533,1148557009912430780),(1534,1040453574143320214),(1535,3375159),(1536,77078356174455570743861416),(1537,8560257638483815964807),(1538,1265581320588156950),(1539,70126220951332925597876358),(1540,70126110207823587592184006),(1541,1144052860529148088),(1542,3800308532600855928854),(1543,139654017458350),(1544,12987985061900918005828),(1545,66526963810396),(1546,66526963794000),(1547,13209309965288424849455),(1548,13134644785966536564809),(1549,170427993702425),(1550,122060220809287),(1551,1067478469435760772),(1552,32946918275626545650696196),(1553,1396172513025081391),(1554,1765480330611507246),(1555,193520556703823),(1557,27917492246),(1558,140202431144134),(1559,68727597662291),(1560,75264413966151874183225470),(1561,9408961004756541432034),(1562,1076486768202145926),(1563,1076488417469587590),(1564,12101455965657785245703),(1565,4021840609816753848364),(1566,828762947890700311),(1567,9445746397715132653728),(1568,139104932864184),(1569,140204444491960),(1570,999917328870596761),(1571,563016480385122333),(1572,15237474527328594444361),(1573,7932991765588678590617),(1574,905307647540011140),(1576,69521167673658758919274630),(1577,1035946125218201747),(1578,7932928701997742358663),(1580,4612122919274464075798),(1581,30225949719762040749342724),(1582,193520556761168),(1584,69520245219352135872135336),(1585,1121526065091354820),(1586,118211795796118),(1587,9187519006128649724039),(1588,1121527164602982497),(1589,4575283472122610548773),(1590,1842020078028251140),(1591,6936816844380297962602180143947780),(1592,33249260510085932839911446),(1594,8560329699926614810820),(1595,120960709206212),(1597,3800484189481279758372),(1598,1031445275242807497),(1599,9445872506202488479932),(1600,968391031162069127),(1601,1531279404817883209),(1602,1603340847884836900),(1603,563003285842878486),(1604,572025880273862718),(1606,12617964804669589348377),(1607,69827109249049),(1608,544983387828838453),(1609,1126026915805282482),(1610,120960574963845),(1611,572025877857493021),(1612,1531277205324726301),(1613,12655038445049581330454),(1614,1121523316177100897),(1615,436899747228958775),(1616,572025877857550365),(1617,9408884439714182586569),(1619,9445881514501254799550),(1620,8449545644995674964101),(1621,70126147096801536703266948),(1622,14647165178680061501444),(1623,136902687924377),(1624,9445746397715132317841),(1625,23018545174),(1626,118211594543254),(1627,4685909895569302020121),(1628,27649286194),(1629,549493036112322610),(1630,140754200355017),(1631,3726683693039764258852),(1632,1148544913002610895),(1633,1148536116775346326),(1634,175926021529617),(1635,9187518998432538239112),(1636,1720444884832075831),(1637,140754200355045),(1638,140204444549345),(1639,122060220809351),(1640,122060220833927),(1641,8560329705975069728903),(1642,75264155684704446714396840),(1643,118211594215559),(1644,9445746397716004708505),(1645,1153045214429700177),(1646,9445881521098660233422),(1647,1950128461331185702),(1648,1139528917520589001),(1649,8560329692229227577479),(1650,138003609215111),(1651,9445872500153832145056),(1652,8302034753246612496544),(1653,8449622213886123122823),(1654,16913375373),(1656,1139534415481462938),(1657,9408852908469007302810),(1658,1153061706366836926),(1659,1153060608667254995),(1660,1153060607123661005),(1661,122060489285767),(1662,136904701313193),(1663,235303877836892),(1664,1040449724912705683),(1665,4685968444013859700798),(1666,75264155698215245596508328),(1667,8560320691627848442054),(1668,2621631),(1669,64987400661665223802036359),(1670,193520556802135),(1671,1031445275377049801),(1672,122060489285782),(1673,7416419867933875028103),(1674,140204713124024),(1675,121504155836510),(1676,1139534415078768836),(1677,1148557009039925461),(1678,8523224525002509721750),(1679,1144037465621381325),(1680,1121522214787014809),(1681,7416419872882147139734),(1683,7261375016049396473581712483434500),(1684,71637415128354257066598598),(1685,15237433991081509568534),(1686,139654017433777),(1688,7221399462647764378350742264905756),(1690,1040457421293019305),(1691,1878069770600489028),(1692,1013429776953229513),(1693,123709689569481),(1694,9445881522748464226476),(1695,15237433991081979469849),(1696,9445872513898734149806),(1697,999917328065290393),(1698,8449626711987856973988),(1699,1013427028241260745),(1700,16040902799),(1701,1400671166997897238),(1702,3468379745758382317621),(1703,55616823422429918951260292),(1704,31133566520765789206003734),(1705,563017030140936221),(1706,9408852905718818726041),(1707,1564793),(1708,1860056471401291838),(1709,1603411766250586148),(1710,153934379556881),(1711,1544804494867841062),(1712,9335097462319832539309),(1713,12101555048698482335814),(1714,140754199945369),(1715,1153061705090981983),(1717,633902378359523121287243940046),(1719,1585320401322975249),(1720,8560320698774741164228),(1721,136904768413865),(1722,1139547610023387289),(1723,1153045214430617760),(1724,945892588104301574292467490895),(1725,8301940153461960220805),(1726,633901773896640259145234554916),(1727,1126026365982359730),(1728,1387164214124494889),(1729,140754199961781),(1730,10367462027677024051225),(1731,9445746396615218036881),(1732,12618036865012607426579),(1733,423386199433093142),(1734,563000536660860957),(1735,3221430280),(1736,13208364209366677250121),(1737,1261055728110739464),(1738,1148557008368713906),(1739,12617996332616565071891),(1740,255042852133805447216663412740),(1741,12618036865013211799574),(1742,999919528229519510),(1743,1396163716931960851),(1744,15385147574503101579341),(1746,139652338819167),(1747,9482775003198496850098),(1748,109957673000977),(1749,110025384225213620800815172),(1750,1148557009912447198),(1751,122060220457095),(1752,122060220211335),(1753,1040455223679312073),(1754,1720444884026613847),(1755,1540281106178916377),(1757,8120885273),(1758,20670013493),(1759,123709689569425),(1760,153937466564616),(1761,193520556818509),(1762,240187571441019956135555612716),(1763,136904567087273),(1764,8523620405),(1766,191870819483724),(1768,16322195845417701916852228),(1769,1121523314298642585),(1770,1071983720276615337),(1771,75264413961639477590433975),(1772,3137598),(1773,901327947572958998693593579561),(1774,17531416839961858464342022),(1777,423386199433338905),(1778,222122824097833),(1780,122060220588179),(1781,7859258844035449143429),(1782,1153060608667254963),(1783,824258249356419222),(1784,999917329071923353),(1785,67103316016415098771914884),(1786,51682885672985),(1787,103915929854108),(1789,9408965508355497320620),(1791,959381083329708165),(1792,11437373172956055117849),(1793,10920927384338698674184),(1795,7932928714643804045465),(1796,828750302635253896),(1797,11437445230550093045801),(1798,7748194943148349920961368431214636),(1799,13208364209365737611315),(1800,13245226167367962869833),(1801,103367843486942513972305945),(1802,12617996332616565317651),(1803,7932928714642595979400),(1804,2576175538225075449395465706487852),(1805,4686017981958345646118),(1806,1139534415213011140),(1807,120960709206149),(1808,1139534415213011077),(1809,124826276812127629019258942),(1810,31131795439656287464644612),(1811,824256599484260375),(1812,1711436585126027349),(1813,423386198426460168),(1814,1450105),(1815,1035941177416278183),(1816,208915733127276),(1817,34088551882788),(1818,7261357683376656168054850616082436),(1819,68916889244808478203641988),(1820,4686035996358532849689),(1821,572025878461472816),(1822,186931137445973),(1823,1531279404348096585),(1824,14093884496543895789647),(1825,1878056575655551029),(1826,7261357683376656186071449692422148),(1827,1333121018059104264),(1828,13134536697925339521029),(1830,38386900045993431342825476),(1831,12987985061900783788040),(1832,210015244632123),(1833,8302034753246343725201),(1834,143617668984422448746939432964),(1835,1711436585126060123),(1837,1585320400853270605),(1838,222109872152620),(1839,69827109249079),(1840,15385147574503235821645),(1841,1387137825375592454),(1842,1612356293946564646),(1843,1540401503373287479),(1844,96725502829749450922336293),(1845,1612345298024652847),(1846,792310944914547797315796959249),(1847,12545173132139743846429),(1849,1148557008301703358),(1850,1012738319093439253095324467204),(1852,115465033918169381509677135),(1853,1261055727171215367),(1856,1711436586065633325),(1858,732949363068065805943653335046),(1859,10920688686960572833809),(1865,846853755896494440585397215254),(1866,222109469458473),(1868,169331569106985),(1871,169331569106989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef440784670129 0x31c36683f30de2 0x184a288cc410a22 0x21946cd8365094a) (w 0xfcc19d833910c6 0x144628888448677 0x53a309c4d516c9 0x20ea288c57f0a22)) (q (w 0x5fc0ed46cd9882 0x155405d817303b7 0x32bc0a7857f0a22 0x11cc3e4414f8afe) (w 0x200c10d87ae82e7 0x1c4a00fc14f003e 0x28cc28f414f9522 0x3cc220421b8a42))) (q (q (w 0x7e00f87f08883 0x144623f848f0705 0x7e00f82ab0afd 0x1fc2378c9b70235) (w 0xcb44d3401f803e 0x1d7662188588e2b 0xe2442147819076 0x383c13f438990a6)) (q (w 0x1c4c38786bf0e86 0x119c52f479f9b36 0xb742bb879e8f73 0x27a23cfca351b5a) (w 0x12f419a8871133e 0x78617681e08f87 0x99474f81710e3e 0x1b143c487070c9e)))) (q (q (q (w 0x33fa3e8c4131662 0x1fa64ff8473128e 0x23846918a310825 0x1dec57b878901c2) (w 0xfcc33f87c902ae 0x171442c47eb90b2 0x15408c47eb8fd6 0x390c3e8866901e2)) (q (w 0x20523e8c3f3061a 0x21642e287d11226 0x1fac3d7801f0c5a 0x237c70047f58c5a) (w 0x200c400c2e91102 0xabc41fc8590f5e 0x18b400f87f5054a 0x219619984248feb))) (q (q (w 0x215a456c6b5100d 0x150a3fac57f0fea 0x31b41bd48c78aee 0x10941db88109197) (w 0x23843868d230826 0x1e2c070846f08ba 0x130407a80f90f12 0x55c3bd8af71166)) (q (w 0xfcc33f87c50b8a 0xedc2b987aa876f 0xede316884b07e6 0xba407983bb1c01) (w 0xa9415787ff0f56 0x1fd4424884b076e 0xede2bf862d003e 0x1ec442d857310b9))))) (q (q (q (q (w 0x29e25e80a68777 0x221433789471d25 0x15ce44086a90d62 0xa5224ac49510b1) (w 0x2b5421f467f9a12 0x1c3600e8b30887f 0x55c06280b91a9d 0x3cc2b9478b855e)) (q (w 0x1a3c3e7878b0f6a 0x371c21f88090486 0xedc285801f092a 0x22b221fc57f0c5a) (w 0x18b421f885f1b8e 0x18d41dbc3b70afe 0x12561db8630887f 0x7a1dbc3b71075))) (q (q (w 0x3a1dbc3b70d5a 0xfcc4624573952e 0xedc52084948f17 0x24cc13043b7887e) (w 0xc344698862887f 0x12bc6fa449587e6 0x6de10e81b68feb 0x87625782e71a99)) (q (w 0x1c0c44286930675 0x117448f433b8dfa 0x32b42e848ad88de 0x10fe21f89fe9167) (w 0x1742462cdc910b9 0xccc1d248dd8e0a 0x1ac43378a44874b 0x23d67218c2a91c7)))) (q (q (q (w 0x23d41c48cb31b35 0xe2615280ed07e6 0x98418982471ce9 0x24c4598888506f6) (w 0x199c237845d097e 0x45c52f8d8b0cd2 0xe24408881301da 0x173a1c4c01f07e6)) (q (w 0x3fc14b45cf8aaa 0x15543f5884491f7 0x15fc1db82af0b82 0xabc62147eb8f5e) (w 0x1fae3f587af0afe 0x1cba489c2af0b79 0x1eca45ac8b513ae 0x15fc1db87eb1226))) (q (q (w 0x21142e287d08fd7 0xe223e8c01f10b2 0x230c2e780db0c02 0x1f441db857f054a) (w 0x1fac1db857f0b9e 0x15fc15288c3102a 0x2c844014389876e 0xe261c4801f0fa3)) (q (w 0x222a3f5c2a501b5 0xe2442b488b85ce 0x1194257878a8713 0x1fac40a884d1076) (w 0xedc461857f076e 0x173c422857f054a 0xede1c483b70afe 0x1ff22e7c2a50b79)))))) (q (q (q (q (q (w 0x7c356801f1642 0x1fae47188808f17 0x215c1db83890f15 0xede0b7891e8713) (w 0x231a3c5c33f1b31 0x7420948c38666 0x24c447082630dde 0x12bc6a5872e803b)) (q (w 0x1d2c43946ef81f6 0x1c2c0c981188e97 0xaea0c9c0f10cd2 0xce445a42bb85be) (w 0x231e2608df4916b 0x15fc1c4862f1075 0x177c521801f1b92 0x1d2a471c57f0712))) (q (q (w 0x200c12182e901f6 0x7c471857f0b9e 0x173c40149138982 0x24a61578c408b9f) (w 0x173e2bf88e30b9d 0x1d8c1be837f1ad5 0x210449487b49267 0x310c06d88389253)) (q (w 0x153c2dc40db855e 0x36e49480db0f5a 0x16e415785590f45 0x90c06d88b50b7a) (w 0x238c2bf83890dde 0x7c2e782431226 0x7e00f85cf0fd6 0x1aa4189873d07e9)))) (q (q (q (w 0x140c59c8263197e 0x109a06dc24302d6 0x180c212438993f2 0x173e44388850e7a) (w 0x180e0b5830d126d 0x2a2377c9350821 0xf2c59a40a9910e 0x337245ac5d30c42)) (q (w 0x31c24e8381088e 0x151c2e984d50bf6 0x128c70886c091c7 0x174c3108b350aee) (w 0x24c474c46218672 0x180c2cb893a9227 0x366a301c16b061a 0xbcc3a5414f829e))) (q (q (w 0x193c132474b8982 0x5ac43987131253 0x24d62a985b890e7 0x1d2a49bc30d1271) (w 0x65c1c4474b81f6 0x90c3a540fd81fa 0x14740bb85208713 0xc940c3852082ef)) (q (w 0x12602485408e97 0xfd249cc5850a7d 0x21e44e787431c92 0x5ac28186b70d76) (w 0x24a43b8499f8486 0x26ce5248264935f 0x24e60f588671271 0x1c1a4dbc31d1375))))) (q (q (q (q (w 0xfcc208871b8e36 0xba44cf8e0a9377 0x237e46f8e0a933f 0x272612182e904c2) (w 0x1abc2b087371909 0x275e0b582651afa 0x38414d82dd1219 0xb540998d3110e6)) (q (w 0x376c0e081ed031e 0x190438e875117aa 0x91c12289bb1cea 0x22144e787370326) (w 0x1abc49883131976 0x16842e185d70d52 0x140c4eb82651276 0x7062ef83f302d6))) (q (q (w 0x1cea38ec90514a1 0x276e64288739252 0x26ec22a85ff0ac2 0xb7c33e49bb82d6) (w 0x1afc7058c231b3e 0x1bbc383816502d2 0x66412183f30822 0x230e0c788c28cfb)) (q (w 0x39124f4c21d0fa5 0x9842cb8247048a 0x249e19c892693f3 0x64c37b8e4d0849) (w 0x1bf44708671110a 0x29a0c9c3f30e0e 0xfcc214842501e2 0x221413082471702)))) (q (q (q (w 0x47433486671262 0x115c5ee40a788be 0x12b4506827908c6 0x9842c98e408853) (w 0x32f440a44298852 0x21646ad8bfa88af 0x1cdc0b586ef0b2e 0x16f2377c4110e06)) (q (w 0x19f43ff86f7854e 0x1fd437788430f56 0x13ee41d84fb07e6 0x14c4106833f0e51) (w 0x9144218b330596 0x5a40b58597048e 0x9e427d826504c2 0x1c1c37e864f0e7a))) (q (q (w 0x200a27dc3f30822 0x267c377c7af0dee 0x115422b84fa93ff 0x34f42c282ca89f7) (w 0x90c0b587ff1096 0x282e169826104ca 0x21642e989d71099 0x24ca511c3f313af)) (q (w 0x107c511884b0ba6 0x289e6e4883a9267 0x13ee27d84571266 0x34f2499c9ff1099) (w 0x1c6c42249ff8b0a 0x20dc4f287c48e37 0x289c1f9871b1446 0x229a27dc4fb08ae))))))) (q (q (q (q (q (q (w 0x1aa458d87f7110e 0xb4c50585851a7a 0x32f440d89070aba 0xfcc4eb871b8922) (w 0x128c6fa87aa914f 0xdf43888cdd02ae 0x204442585d30ec6 0x1c6e248871b114e)) (q (w 0x36c4dd81c11005 0x70626e884d1266 0x35d43d548a78e36 0x229c1c488c70ffe) (w 0x1c6e27d871b08ae 0x288a145c58b0515 0x29143d5458b88ae 0x1c1c3ff86711aea))) (q (q (w 0x229e1f984110cfa 0x37dc1be8d410515 0x229c22a89070ec6 0x162c421884b0ba6) (w 0x704422458b88ae 0x13ec38d858b08ae 0x17dc56787628383 0x1e7437b89e889f7)) (q (w 0x37d43ce458b8fea 0x1c4427a81570946 0x174c2fb87630736 0x35d43ce471b8922) (w 0x1f9c1c488c70fa6 0xc4c73a43898e36 0x4c40d2888506f6 0x199c25c84bf0c76)))) (q (q (q (w 0x29146fa80ed0cd2 0x2c843e9413187e6 0x1f7c098879d1aea 0x1f741c487b7197a) (w 0x7043ea858b0fb6 0x107c6d28df48263 0x70610e8808834b 0x298a10ec05f142d)) (q (w 0x4c41c4c62f144e 0x12e649a88148263 0x2f42280c5d70a01 0x12e4098458b87e6) (w 0x18a40d288408973 0x34840e041a58c5e 0x210440d81a50f6a 0x4c425c862f0c52))) (q (q (w 0x15ac24c85f6834b 0x35dc28684f88383 0x1c6e3538e5c8c77 0x210e69088c70f5d) (w 0x382c3058c9d1099 0x3dc00e86b70f12 0x90c174834301fa 0x142c1f988431006)) (q (w 0x20ec40a87e1095a 0x4c40d284b90c5e 0xc3c4fc401d8fe2 0x1d0c13c841301ef) (w 0x1c2c387864f11c2 0x213419c88630e26 0xfcc30188451996 0x4c6032886881fb))))) (q (q (q (q (w 0x247a07ec4af01f9 0x3f43f041a5848a 0xd0e6fa87ae81fb 0xfcc3018ccb1089) (w 0x210e1cd87628973 0x17fa425c15709fd 0x140616585fb0a02 0x2de46ba84a30685)) (q (w 0x21142488b211006 0xd0e1f986031076 0x2cc43a1827901ed 0x1c4c385870f0c9e) (w 0xe0424e8d4081ef 0x28d466e822b06fa 0x3dc21284a31b5a 0xfcc20688390672))) (q (q (w 0x29143d7470b8ba6 0x200c3838d750ce2 0x350422a867d1156 0x128c6d68a350456) (w 0x213419c80f7084a 0x3de1f986030ba6 0xb52145c8b50515 0x3dc385467d857a)) (q (w 0x22d428640f78686 0x12e407b88588687 0x17da07bc7e101fa 0x180c42240fd9086) (w 0x834214450d87e6 0x1154327878d0a02 0x218c506871313aa 0x12b41f9884d0672)))) (q (q (q (w 0x1f241f98603108a 0x3dc41d86570972 0x180e19681768853 0x22aa385c0651b1d) (w 0x19a44708b31014e 0x1f243d78065023a 0x1c3e0058602814f 0x8062b682011499)) (q (w 0x11dc35484b71891 0x64c38c88ab1cc6 0x39c184830f0e0a 0x8340a7898901e2) (w 0x1ebc280833900ca 0x14342ef83f3109a 0x4ce26e84910266 0x218c12181991abd))) (q (q (w 0x13e4251884d1006 0x12440998d7502ae 0x173c65c413387e6 0x213440183390486) (w 0x4cc0538d7507e6 0x1f8407b84290972 0x7600e87f10712 0x2a82053c4910a01)) (q (w 0x22c1d440f78b0a 0x15ac18e849907d2 0x53e38e89f08267 0x102a0c9c583112d) (w 0x367205bc0b708a2 0xa8c36d4309899e 0xe260f98ba8863b 0x36321d4c3f91b6d)))))) (q (q (q (q (q (w 0x3ac44543e988e6 0xfd60b583f48853 0x25aa228cc0110b1 0x177c22885471486) (w 0x115452f4477803a 0x12e63178cbc8933 0x115a286c0f314bd 0x3cc3dc44578c52)) (q (w 0x35022e7c83b0f92 0x128c22a8b35026a 0xfcc0798de314be 0xab462141358ba6) (w 0x115e22b88588db7 0x17ec12984490705 0x174c4d481eb09aa 0x30cc2c185850c52))) (q (q (w 0x126624c8d408893 0x2ca238cc0651b25 0x21143d7830d00ca 0x1eba38ec92d08aa) (w 0x173e1f988030b9e 0x173c40181350f5d 0x4d631485d30e3a 0x1afc2e7c8851ccd)) (q (w 0xc3420987070dfa 0x310c42288031076 0x4d61f98135055a 0x151c2838d610891) (w 0x1f8422b8859026a 0x2fea09ac01d08ee 0x300457d89410ada 0xa843148add18c2)))) (q (q (q (w 0x4d400e885904a2 0x115e2338c9e8893 0x11de1f980ed14bd 0x115417284a31be9) (w 0x1fd43fe893508ee 0x18a412e897d0fee 0x2cd4115849885cb 0xfcc6f184a31b5a)) (q (w 0xb9407986290ba6 0x112442c8d150f5e 0xab468a42e5803a 0xb9600e885905ca) (w 0xfcc31082dd0509 0x21340cc83390c52 0x2df2142c8591006 0x7d425584a507b2))) (q (q (w 0x31ec24a833b126e 0xcee1f98e3f0a06 0x238c16884570f6d 0x25243ed833b0fba) (w 0x26fc3ce82ad1886 0xa143ef87d30672 0x112442c862905ca 0xfcc20685df026a)) (q (w 0x195c3e44135803a 0x1b343fa87af018e 0x7609a801d0542 0x4d400e86b51005) (w 0x20ec493884c803b 0x7600f801c826b 0xfd200fc0610239 0x14c2142c73d139e))))) (q (q (q (q (w 0x742bf42e58f16 0xcee02586e8803b 0x26a21facbf30a61 0x112648388d513fe) (w 0x9cc47f8a9503f9 0x7f614f8add15f6 0x30fa22bc9690ccd 0x9440fe4477899a)) (q (w 0x53e0a7830083fb 0x3cc13885971449 0xd3c0d78a3c84e3 0x126602f86f0892b) (w 0x30ca310c1991099 0x195e28385470b06 0x36b2366c62f0b71 0xaf417c46e98946))) (q (q (w 0x316a378cdf70516 0xd3c007471d870e 0x169412b89388f17 0x1e360d589410526) (w 0x1ee63d7807f1029 0x1f761808e27022d 0x226a0a7c2ef029d 0x4723efca4501da)) (q (w 0x2ee44ce47f59366 0x1e3c6e188770c0a 0x208a302c5910e56 0x226c08b4843803a) (w 0x39c5e282629117 0x39c445489b848e 0x1b3441d488b87f6 0x19a452248a790aa)))) (q (q (q (w 0x1fc43f088451226 0xa40bb48c78f5e 0x208c46ac3211326 0x238e2a38507003a) (w 0x182c6e183d50e35 0x22c42568db50262 0x474338872b0cce 0x8c448f471b80ca)) (q (w 0x7ac22d870b056e 0x115428082010f92 0x4c42718dc307aa 0x290c42c80f7095e) (w 0x24c439582790e36 0x19408e86690ce2 0x141c2ef88151006 0x238c63485770a8e))) (q (q (w 0x21544638547114e 0x8063d787f10fc2 0x2e62280c0290655 0x1d84454470b80ca) (w 0xb74355471b8ba6 0x8066dd82008d57 0x1eba3b0c1ad03d5 0x5a474242018402)) (q (w 0x141c2a48992914f 0x15ac1938522918f 0x249e2a78d7291c7 0x12b421383f90c09) (w 0x80449388548c0b 0x9842cc87de8403 0x87e10f81ea925b 0x1512100c2011005)))))))) (q (q (q (q (q (q (q (w 0x24b2499cc0f077a 0x24b608b86691262 0x199a398c1ab0e61 0x130452287df1ab2) (w 0x9043ee47df85de 0x60419547dd84c2 0x36ec10041818a0e 0x169c58e8dec8403)) (q (w 0x39c27749378b42 0xcba277c3fd022e 0x5c28a4969872e 0x80610087ae8a2b) (w 0xb742a285a50525 0x23dc43b83330aee 0x221445884270856 0x34ac46188f692fb))) (q (q (w 0x93413248c39c26 0x8063f58200849b 0x3cc44288b11185 0x8043f848c3895a) (w 0x23de65e880e8403 0x1a62100c2010f5d 0x15dc47c469986fa 0x23e669a8dd50666)) (q (w 0xe0a4c4cc8f10a9 0xbb44da499d864e 0x31bc1fc8db512a6 0x393c27384ad07aa) (w 0x26ce25686e511d2 0xc1418082e317a9 0x1dc435f8b14936b 0x306a4ddc8550b62)))) (q (q (q (w 0xdfc26949bf8486 0x247468644d386fa 0xb524eac455123b 0x3e44e949d7857e) (w 0xfec70a40f98e0a 0x139c5a28ba093d3 0x134c4a549f99b86 0x347453d829889a7)) (q (w 0x27fe0d582a312ca 0x782505caad0849 0x22c41308e630b26 0x1dc43b286cb0c9e) (w 0x1f8400785b1005e 0x2f44ff885510b2 0x1f820f0c201019a 0x3fc11049ff95d6))) (q (q (w 0x282c30542218546 0x7843f8487790ee 0xcbc68c41e19376 0x136c67c859f1377) (w 0x334091854709fe 0x1b34244862f0972 0x78441d84db9882 0x208c0f0c201083e)) (q (w 0x23bc6c04a0b803a 0x28361218d8091df 0x120450bc4010839 0x1adc4988d809447) (w 0x15a2517c243144f 0x4bc1624a318e9a 0x173e44385ce858b 0x291a519c4010b51))))) (q (q (q (q (w 0x19f43094a3583ca 0x29262b58382948f 0x321439d864f1b01 0x354239dc24302d6) (w 0xa4c14a818f01c2 0x199c44288a094a3 0x295e5e28d809143 0xfd2335c66b06d1)) (q (w 0xfd651282810b2a 0xfd425185990f3d 0x1e7e19c81990c96 0x9c6138859907e9) (w 0x3702512c59f0839 0x66457a4a5f80ca 0x10ac5598af494c7 0x29ee19c88850e7a))) (q (q (w 0x2a1e3d68d910f45 0x26ee2448c951375 0x27ea138c0f304e1 0x66413849fb9ace) (w 0x33c06489d6951f 0x1224483840119e6 0x66419c827093af 0x33d4067867c84e3)) (q (w 0x13346bb84f502ae 0x6bc1a985449523 0x2a441c141af8b0e 0x2ac06c49d793ae) (w 0x1c460a087109523 0x2a5669f86671b81 0x291a54bc16b0fe9 0x22d46b286f7146a)))) (q (q (q (w 0x160c3748d3e955b 0x1e7c08d88390cce 0x1fbc60087fd01e6 0x20dc3ed8065152e) (w 0x1fbc1558d148dd3 0x22d416e86e90fd6 0x174c27d46e994c2 0x310424484db0246)) (q (w 0x13ee2cf89ba89b7 0x307c3cfc59f1a31 0x35c41bcc7f0bf6 0x2ace244883984da) (w 0x122407e8cf909f5 0x17545808a229577 0x17ec28c879e957b 0x34623cfc48918fe))) (q (q (w 0x12244ce8a4919ee 0x1e7e3cf86cc9493 0x2b2635d805f1791 0x50433e8df70515) (w 0x2b3624489070e36 0x1cbe39785991b35 0x221c442833316a9 0x46c0c786670a86)) (q (w 0x38aa52cc0f314b2 0x133427e4acf8982 0x237e46f8a0c95bb 0x2b7e1ec83d506f5) (w 0x13a2578c6a717a9 0xc0a57ec3d908d6 0x1a9c74a4b018462 0x218c3764b0d968a)))))) (q (q (q (q (q (w 0x71a588c3f90b96 0x17428b836b16fe 0xc2c61c864102da 0x1d544af4b158d4e) (w 0x3ee17980fb113e 0x140c5c98b97076d 0x1dbc47487650e7a 0xbb458043b78b62)) (q (w 0xfc4432836e8eab 0x1fc2432cb6900fa 0x1f8444fc8451d32 0x257e2da87710c9e) (w 0x37944f483d51629 0x7f44328803102a 0x211457583d30bbe 0x1446e041fd860a))) (q (q (w 0x7f43d7815f014a 0x116c3b183a7073e 0x21643e485d31152 0x139c1e987e115d6) (w 0x21e434a867109c6 0x1b943b288850ece 0xc14117876f11d2 0x3542da87710d96)) (q (w 0x7f64ea84af12be 0x1f8444f8b0d16c1 0x193c2738dc31af2 0x22143b788e90ee2) (w 0x1d9445884ad1756 0x1fc20fec1fd0b6a 0x28942fd43a796c2 0xf5463e881490cb)))) (q (q (q (w 0x10ec20082e1123e 0x139c6e182dd0db2 0x8d436588e90602 0x1be43b8876f0462) (w 0x1f840fe841f0b62 0x7f642c84af1a2e 0x1bcc3538b1107b9 0x139c6e18e5d1af2)) (q (w 0x221445888e90602 0x1dbc11a82390d96 0x16c437c87710eca 0x20ec0fe87e1095a) (w 0x274c07a80f883fb 0x3e66e6847881eb 0x138a21dcc6d176d 0x35e427340f981f2))) (q (q (w 0x1fc223cc8b1110a 0x1f844d686f3819e 0x22a606487c8913f 0xdea4afc231129d) (w 0x2e6c6d5443b8876 0x10ac63686d50ea2 0x10ec1d583d5084a 0x1dc433887af1722)) (q (w 0x1d94442876710f2 0x16c43b788e91b86 0x177c27184e708b6 0x16c43b788e9003a) (w 0x274e44f87e1095e 0x1dc43388b910875 0xe1c28b443b8b62 0x3e21c3c4e90716))))) (q (q (q (q (w 0x742ef87af0752 0x1dbc4748765110a 0x3e62d889d3113e 0x1ebc27383ab10fd) (w 0xea46e180f88753 0x1dbc4748765110a 0x1eba07cc89f0b62 0x1f84255889f0876)) (q (w 0x1fc207cc0f9094a 0x10ee0b583a981aa 0x1f2421d8ba5070d 0x21e447489d301f2) (w 0x1f842d887670ede 0xe1e11a830481f3 0x5da07cc0f91089 0x5de19080cf019a))) (q (q (w 0x165429681950b01 0x22144318339153e 0x5a448d41958e7a 0x402e81951d0a) (w 0x28e4343875701ea 0x7430087e10d4e 0xf5431984af110a 0x173c6868c5d08b6)) (q (w 0x1dc434a84dd0b56 0x1dbc4748afd0eca 0x59c21541958b6a 0x10ee43183390b2a) (w 0x65626e819503f9 0x21fe252845b09c5 0xdba0cac1951029 0xfc42128333189a)))) (q (q (q (w 0x11541e980cd18fa 0x1d9444284e309ce 0x2f4190876f11d2 0x9341188728913f) (w 0x3c3f8802f0df2 0xbe05e80cd019e 0x16d40ca84af113d 0x3e61bc88a901f2)) (q (w 0x6562da85cf0ec9 0xedc00782211099 0x200c1c4831d019a 0x84416e82e1108a) (w 0x1dc436586f90602 0x177c43f891b0b6a 0x1dbc47481951b86 0x22a400e80f90b6a))) (q (q (w 0x45419d88588443 0x152c47c8d350e62 0x1a2421d884d0a0e 0x116c40182a306f6) (w 0x139c2718dc307aa 0x1cf444281b9083e 0x1dbc47487651162 0x88407c835d0b6a)) (q (w 0xdda0cac8a9032a 0x1ee440a83210aae 0x3e427383d30222 0x8842da876f11d2) (w 0x85c61240f9832a 0x6566c88af50d2e 0xda41b280170631 0x1ebc25780f88443))))))) (q (q (q (q (q (q (w 0xb3c13d89a881f3 0x14b213dc251053a 0x3e218cc5950842 0x5c428a40f99b76) (w 0x155c4c9431d823a 0xc843c583728677 0xda60c0807f017a 0xaa405d86eb03b5)) (q (w 0x16a21dbc7af03b7 0x174c49c82530836 0x10ee4d785b08843 0x231c1b4817f0401) (w 0x145607c883a86d3 0x297a344caeb0609 0x1a5e2da87710ce2 0x13fa375c0cd1955))) (q (q (w 0x18ac06780fd159a 0xdb2394c4890ba6 0xba398c3770082 0x16bc3b886cb0c9e) (w 0xbe3f08dbb0f5e 0x216237dc6fb150d 0x1ebc28a87291cbe 0x145439488588f73)) (q (w 0x37dc38886fa8e53 0x1d8c145827b0aee 0x241c38d8d3d1282 0x1e843da85d30c56) (w 0x122401787290f56 0x1bee3c387b90a2a 0x2b9445f833f1ba1 0xfee1fd8d968e23)))) (q (q (q (w 0x1c42277c24709dd 0x67c34384ef063a 0x39ac57288bf067e 0x362471a419f8a06) (w 0x2bcc56c431d8672 0x174c16e8859033e 0xbc0dc80f910b2 0x21e43b8864f0ce2)) (q (w 0x16d43b2873d0ece 0x1fc20cfc2e70df6 0x1224483880304f6 0x1454173819f10b2) (w 0x394a0cfc77d005e 0x67c422427b82b2 0x275a0cfc6fb191e 0x15ac24489070c56))) (q (q (w 0x188a277cd1b0ada 0x346c315856b0686 0xb7442c83438ba6 0x1e82343c515033e) (w 0x15b464883431282 0x1a1c42c8d1b09de 0xd0e3c3819f0a2a 0xd0e1a1801d1235)) (q (w 0x1a1e63e85a30675 0x21021a1c3430f5d 0x5fc34346fb991e 0x1dc435f89be8d0f) (w 0x15ac3af47118b6a 0x216468d862b13fa 0x145438887298912 0xd0c6478343033e))))) (q (q (q (q (w 0x2214079872e8e23 0x1dc435f85150e52 0x1fc2394c5b50eca 0x122439488150d0e) (w 0x67c3888c8f0a2a 0xbe4268343005e 0x3e40fe8af31081 0x67c3008a0a833f)) (q (w 0x2b520cfc02f01f2 0x128c33e8427052a 0x13d4064811f0246 0x3f449b83f109fe) (w 0x18ac4838207163e 0x3e40f085d31a36 0x145401782010912 0x33c2d78765110a))) (q (q (w 0x1f9c315844881fb 0x26546e0411f8fa6 0xd0e385881483fb 0x67a07ec0fd06f1) (w 0x297c3d4419f819e 0x16d43b88671033e 0x67e07c880f0fb6 0x2c4c3fe82a30f19)) (q (w 0x7842d887710d7e 0x45407c82010fde 0xbc07e85070a96 0x1ea421086fa86f3) (w 0x4541bc82c303b6 0x3e40cf854b0302 0x67e01780fd0a0e 0x3e410084ef03c1)))) (q (q (q (w 0x47a07cc0fd005e 0x1224017879d191e 0x76e52f87ae823f 0x16d43b88671023e) (w 0x67c07c80cf129a 0x3e40cf411f902a 0x224c11181d481f3 0x3c43381eb0e8a)) (q (w 0x16a20cfc25504a6 0x5fc0cf851f0be6 0x456283854b022a 0x200c2a586d3076d) (w 0x60420d811503be 0x47c07c854b0586 0x80207cc02f01fa 0x15241b4850702ee))) (q (q (w 0x45607c80fd005e 0x3c69d834f06d9 0x61c28a8a230186 0x231c1908549022a) (w 0xbe01780fd01f2 0x1d1c07cc64f1419 0x1f8c42787f314c6 0x16e40178817108e)) (q (w 0x1f8409a8a4281fb 0x177c07e8855102a 0xbc42a40fd805e 0x4542258802822b) (w 0xc7207ec55f01fa 0x1c8408fc8850e7a 0x2684273805500b6 0x21f43d741358672)))))) (q (q (q (q (q (w 0x20ec07e884d0fc2 0x14c19f887a81fb 0x3f440a40f181e2 0x5de317885481fb) (w 0x157c0bb85b90229 0x3f607e802f02ef 0x11420c0ca7b14a9 0xce45478803095a)) (q (w 0x67c0c08844833f 0x19440182a104a2 0x1ebc41d8339151e 0x157c08a87e1088a) (w 0xf545ee40fd81fa 0x3f607e884c8303 0x3cc35c8c9b157d 0xb8c48f419f895a))) (q (q (w 0x5dc07e881483ab 0x221430240fd805e 0x5de08d86670ce2 0x1d5437685cb17b9) (w 0xcd40f0c6cb1162 0x268439587210616 0x88e25684e70dc2 0x78639581e10e41)) (q (w 0x139c5a282310301 0x23a40e38e4715fa 0x1b1c36488b11356 0x397418041818d86) (w 0xf640f08b450d4e 0x71e256822307aa 0x5b44d941e1870e 0x1b240c088851162)))) (q (q (q (w 0x5b603284ad0d86 0x3cc3ff87bb03c2 0x199a0c0c06501ce 0x786079811b0b9e) (w 0x1ebc228880300ca 0xb2426942238402 0x1f82129c7630bf6 0x174c12942238446)) (q (w 0x454111881484a7 0x1ba43fe422381fa 0x1ea44208c0104a6 0x107c100822311ee) (w 0x1b62111c0fd022a 0x1d8c1bf80c9148e 0x4546b2841f0e36 0x2ab41c142538ba6))) (q (q (w 0x94c24b84810926 0x23b46c04253822a 0x94c42c42c3860a 0xba471942238446) (w 0x21143f8880302d6 0x45410086f70fc2 0x5da129c22301fa 0x20543d780650302)) (q (w 0x35943ef87ae8303 0x88e08a822304a6 0x94e1008aff12e9 0x1f4a164c18110b1) (w 0xb24185c7e705d2 0x3f429382dd04a6 0x1f4c079817684a7 0x1ebc4d282c90fce))))) (q (q (q (q (w 0x1f540c0881a8593 0x5b40e341818592 0x8d407388450f92 0x1ebc032898f02ee) (w 0xa8440a87e11486 0x354129818104a2 0x3f429385df0402 0x37243f840e78c52)) (q (w 0x39c06785df1486 0x39e08a82231076 0x310455984db0401 0x39c07e841f0c5e) (w 0x3ea073c02f10aa 0x41c47940fb8982 0x5b6265843081fb 0xc3465f85991275))) (q (q (w 0x38bc14c417782d6 0x71e3b485ae8303 0x88e3b3888d0bc9 0x2fec26a851b1659) (w 0x94e4b58afb1332 0x27da164c3ff0861 0x23045da431d85de 0xda645d8410867f)) (q (w 0x13921bcc54d0a79 0x64472a43b78966 0x10862b085e48323 0x724213c24313e1) (w 0x1146375841c8893 0xa9c40182e70891 0x130617384268893 0xe5404244d39006)))) (q (q (q (w 0xeb42ca8424810b 0x1340d944db875e 0x1aca0d9c53f0a7a 0x4fc09644ef8c56) (w 0x2ce2fd80b3057e 0x4fe2ea837f0ec5 0x101467880b30865 0x20bc23e84f90baa)) (q (w 0xa3c29f40b3803a 0x114c15f813c8a2b 0x208c23e85d50802 0x11f427c85d50bf6) (w 0x13414d40b38166 0xafe1a28430827b 0x2e7a28dce2101b1 0x132415f45cb861a))) (q (q (w 0x37a4011800e857f 0x13241f083450762 0x104c2b089cc8be7 0x181647088790bfe) (w 0x1a1e28387610a89 0x1ae621885a30a89 0xe0a369c3bd0705 0x132465846d987d6)) (q (w 0x1ba626280b28dc3 0x432375ca211171 0x1945e946ed8012 0x10d422684d68df7) (w 0x5c20b444d886e 0x23843958671023a 0x18dc08b47118e46 0x1ca62658e728e37))))))))) (q (q (q (q (q (q (q (q (w 0x1cbe28385470a79 0x167c2e18b590865 0x1fec00e87f88ebf 0x1d8e2a385208ec3) (w 0x30646cd84430329 0xeb443c88850e7a 0x46c33586690cce 0x65619c850310f6)) (q (w 0x1492087c0ab021d 0x9840b185930842 0x22ec6cd442184ca 0x19a43338931110a) (w 0xbc40f4443822e 0x6f43ec4525803a 0x5dc2ca8e3e8ed3 0x1e762688b528f1b))) (q (q (w 0x90c3d0c16b0e4d 0x1f4e314828a8f73 0x1f561fc843d0849 0x166a17ac38f05e9) (w 0xcdc1b247df8996 0x148a3f1c3af06cb 0x123c67447e78ad6 0x1fbe2518c1c891f)) (q (w 0x196a3f9c3bd06b1 0x164c3b942f185e2 0x23844468a368cb7 0x1aba3fcc5b10ece) (w 0xa1612186a9050a 0x29923c2c7851919 0x333454d47ff8996 0x207e2a38a3d0a7e)))) (q (q (q (w 0x20da423c39909f1 0x2aec06c84ff0282 0x30bc4ae48378912 0x11742f3484f88e6) (w 0x14f4114858c90cf 0x1534603487f8a82 0x1c640c58e3e9127 0x164c4b7489f87e6)) (q (w 0xfe472b84249153 0x23062648cce9177 0x28ca476c4c5199d 0x18ac05948f78bb2) (w 0x23e66b889a68167 0xaee5ea82bb0605 0x241e2818e6b182d 0x35dc27f84c71a71))) (q (q (w 0x220249bc62d09f2 0x30223c2c3f30f0a 0xd7a49cc54d068e 0x29d46c0435f911a) (w 0xd7a4aec931111a 0x163c2f3435f9262 0x16c02a811e8b1f 0x25ae2368a42823f)) (q (w 0x25be255833510f5 0x263e1ec846909d1 0x37024c9c19913cd 0xf0c04d49958cd2) (w 0xce41fa43c3814a 0xf5432843f58332 0xf2c21846518956 0xf2c21b49a58a7a))))) (q (q (q (q (w 0x12460349b3878e 0x26fe1a88a848093 0x20da4e6c1f30df1 0x18bc2dc854f18a6) (w 0xace71082b30562 0x27c14d81cd0105 0x7ec50d800d0126 0xb5428d8df702ba)) (q (w 0x37b44ad85d70282 0x307c24485f70bfe 0xe841cb837d1c42 0xacc21a8e1d1376) (w 0x1314688408387fe 0x73628387628127 0x1cba159c0c90f9d 0x215a16ac5071862))) (q (q (w 0xba4213451b9882 0xa3429a8ad0884f 0x14d626586230c3e 0x5b461b828d0c49) (w 0x14d42cf8ce515d2 0x310c265862d197a 0x1a9c294891e82db 0x13a45a483d907aa)) (q (w 0x1b243958b75177a 0x19a43378671111a 0x171c2f3452988ca 0x11941ec83d51472) (w 0x2ef433d4535911a 0x14d4274872b0d96 0x11944468b7517aa 0x13a45a48ade8a6b)))) (q (q (q (w 0x190432185350e46 0x2d2c5c88b7101d2 0x14a6232852916de 0x14d63aa8bf70d39) (w 0x17fe1be8381093d 0x24e233dc5531a0d 0xde443f837d0782 0x1bee37d84e686f3)) (q (w 0x13d409083bd086d 0x262a3b1c4c91aee 0x18b40c9493985de 0x256e23989388327) (w 0x1ce202bc0570a89 0x2406c473991d2 0x20dc0608a909377 0x31043178e210106))) (q (q (w 0x20de1aa8c808107 0x6422c5c4650b15 0x65c22b49d38492 0x3be2cc8a5d01de) (w 0x65e38c818b1155 0x16a222bc94310dd 0x2ac0578433089e 0x30b467d8358815f)) (q (w 0x16c02a8704889f 0x22ae44b888290df 0x126a4a1c3c1077a 0xe641c083bd0592) (w 0x275625a84e68937 0x165421883330a59 0x8a42a049d787e2 0x16341a585070a92)))))) (q (q (q (q (q (w 0x132c27745898b12 0x279e1be8d1e89df 0xa5a4f4c3550869 0x26824fec2590212) (w 0x10d421983330946 0x282e4f3832e9343 0x265e668899714c9 0x114a4ddc00d1375)) (q (w 0x3372056c41d015a 0x8ac4d145d98bb2 0x28862e986231a82 0x288e1ff8c95132d) (w 0x232512c3d5184d 0x23604f80a302aa 0x2efa519c22b0b19 0xa4a191c323151a))) (q (q (w 0x136a2d0c6270b42 0x12b423c44db8756 0xaf40fd821e88f3 0x2b44203810c83f7) (w 0xc5210fc4cb0862 0x16540b34315802e 0x1cf4442842b084a 0x28de0178856884b)) (q (w 0x237607180e911b9 0x291e07180e90e09 0x198e17582e10cc5 0x29560ac848b1b0d) (w 0xa6a531c34f0341 0x6b45508a758456 0x21b4137899094f7 0x16a42eb82c10156)))) (q (q (q (w 0x94428381e70162 0x215411185b48baf 0x2c442b85a90b86 0x147c2b082071332) (w 0x6b40f581831ac2 0x88e2eb82510a0e 0xa6c2d4861b1465 0xf1c12880ab0162)) (q (w 0x141c111853f0a82 0x61c3a5821a8447 0xd4c53d858c8baf 0x6c42a0853f0096) (w 0x88c007850704a2 0x3a4c8c5070bae 0x141c29f81b10bae 0x26a401c45d78446))) (q (q (w 0x174c2c28941016e 0x141c6b089911b2a 0xcb201cc5d704a2 0x147c0c38a6b14c6) (w 0x102c1bf8575134e 0x94428389f50b52 0x3a4c8c0390446 0x1484015821b14c6)) (q (w 0x86e11185070306 0x141c0d88a9b0a81 0x2644111800f0bae 0xca42ba49918436) (w 0x26440c385210a3e 0xe610d80390a0e 0x12c007874b06ad 0x6b42c38a7b0a82))))) (q (q (q (q (w 0x88c12885070072 0xcac00740398bae 0x6c410dc00f030e 0xe411185070a7e) (w 0x175e0c3800e8657 0x16a40c1841b0a41 0xa6c54d861b1282 0x6c42a0804b14f6)) (q (w 0x88c12885070436 0x2f2a01cc32b0072 0xd540d0432b80ca 0x186e015800e8343) (w 0x88c30d85d70a41 0xe628380390342 0x158442b81730ff1 0xe0c29185d5017e))) (q (q (w 0x151c42a8351065a 0x101c2d485491046 0x94401c8355001e 0x25042ee42238a0e) (w 0xdfc160856f0ad6 0x36543af88588baf 0x1d9445882dd0212 0x215412884070b66)) (q (w 0xdfc13782228c37 0xd54007853713fa 0x60c29142238072 0x17742eb82f713ea) (w 0xc1c30d82230706 0x16a43d782c10656 0x424203829f0536 0x944283800f13fa)))) (q (q (q (w 0xd441aa85370666 0x151c42a854b0fc2 0x88e01c8549102a 0x16a2160ca030535) (w 0x25040c2856f0ce6 0x19c429182c105ee 0x16cc1958771060e 0x14dc19982510a0e)) (q (w 0x2054032818706a2 0x215406587af0a92 0xe42a587e10a8e 0x148c2b08e30830b) (w 0xcac3b38307111a 0x215c0c288590b62 0x152440a83330a0e 0x215406587af030e))) (q (q (w 0xe42a587e10a8e 0xb0620289e2830b 0xcae1c183290fcd 0x88c0c381850582) (w 0x6161a882510a0e 0x15ca111c1870655 0x944065829f11f6 0x15be2a388548657)) (q (w 0x614411857f105d 0x1eba0c2c0390a8e 0x1f8429b832b0d2e 0x20542a388550a96) (w 0xcae41780390a92 0x614195835512e9 0x28ca195ca8b030b 0x151414d83cb0c32))))))) (q (q (q (q (q (q (w 0x10e608581b10872 0x10e406b832b001d 0x94428383ff0b52 0x6b453a432b830a) (w 0x61412881eb0d0e 0x17741c0858c8873 0x15be2b780388a6f 0x32244198c8f0f65)) (q (w 0x7f43f0457f85de 0x60c6a241fd905e 0xa4c13682c48baf 0x7a42c685db1282) (w 0x1ed2162c1b104a2 0x20c22bfcbb70afe 0x16a41f8857f0776 0x2b6c13788e30bba))) (q (q (w 0x29dc21c81eb01c2 0x6c42a28577058a 0x35c06780d5001e 0x61401c854704a2) (w 0xdfc1be80c30656 0xb1628383270bae 0xeee42c8c8910ad 0xeec21cc02f105d)) (q (w 0x15dc42a885905de 0xcac0c285070a8a 0xcae0d880390a8e 0xeee2c188f70705) (w 0x6140d885450656 0xb162838251058a 0x2f1a195c10315a5 0x1eba162c0c3058a)))) (q (q (q (w 0x175e083857f9426 0xac59182070a45 0x21b40078a83030e 0x94428385d715a6) (w 0x152440a854b0fc2 0xa7c2bf42078072 0x19c4001882f040e 0x152c3f085b30ee2)) (q (w 0xb144118549102a 0xc4178a8b0072 0x81e16281851046 0x32c14f832b001d) (w 0x175e05d857f84a2 0xe42a3820710a9 0x6b4147804e840f 0x15b448481ea809f))) (q (q (w 0xac146812f0a46 0x161c4d482730c7e 0x61c111804f0a8a 0x141c160810b001e) (w 0xae103818504a2 0x13e3d2801d0f4d 0x2072097c01d105d 0x19c4097880b14be)) (q (w 0x13e02785b50ee2 0x9ce3eb801d0fb1 0x15fc015804f809e 0xb1401c854b0a92) (w 0x13a015c56f040e 0x1524015810901fe 0x81c16280390a96 0x2a2c027402b8ade))))) (q (q (q (q (w 0x614162856f0bae 0x81c01c85490a96 0x1514519829a8a47 0xb04111800f0362) (w 0x15bc01585d7009e 0x15242a58185058a 0x141c12882070072 0x2bac0e2457f8a46)) (q (w 0x132421b406380c6 0x15bc01585d7009e 0x15242a58185058a 0x7162bf82070072) (w 0x6c4282863f0939 0x2cdc4d98545035a 0x15fc1be81c50c66 0xac2eb804f0582))) (q (q (w 0x152c0c282c50ade 0x81c01c85490a8e 0xa6a0e2c50704a2 0x6c4282c5450c3a) (w 0xb042688223001e 0x15bc01585d7009e 0x15242a58185058a 0x141c12882070072)) (q (w 0x13c21b81c50a46 0x81c2b7802b0bae 0x15242a58185058a 0xfa4347402b8072) (w 0x13e4ce851c8073 0x1f2441783f3087d 0x208a0c2c82310ae 0x20ba0e2c82f0006)))) (q (q (q (w 0x2c2c41142078402 0x2a6c0f485dc8447 0xfa63168d82858b 0x247a0fcc25703f1) (w 0xc042f582110716 0x10fe5de8b75060a 0x148e5c88e7b0e09 0x17940d383931191)) (q (w 0x179c21e85c5156a 0x22343b886cb0b8a 0x16bc3b288b10ece 0x15be6448ac10772) (w 0x371216ac54705a9 0x370c27184e708b2 0x175e3158a208aff 0x7ce17f81f30bc9))) (q (q (w 0xbd44f0838b1ac5 0x1dbc3728767111a 0x2c9420942f58b5a 0x2160fb80848bb7) (w 0x1e7a059c4c70165 0x101447646198c5e 0x64e26681928c37 0x2af230ec4d11285)) (q (w 0x18a412946338902 0x19ce1a889a484a7 0x126a343c4d11155 0x141c40f449b877e) (w 0xcd619a86508d1f 0x126210ec2390439 0x19408f44998472 0xb5e37882d6823f)))))) (q (q (q (q (q (w 0x19462e3843d0bcd 0x25fa2ebc4cb0bad 0x47234bcb05120a 0x1d7e5fc86f190de) (w 0x190a3cfc3d91cb5 0x47402d8055167a 0x1524192852080ab 0x190e082800e864b)) (q (w 0x1e96283854911cd 0x333a23fc47f19b1 0x376466447e78996 0xaac67e47f985d2) (w 0x46602c81188557 0x164c13b81f30321 0x13fa0c8c24b0492 0x9de55586e10db2))) (q (q (w 0x1b6600e802f1041 0x1b861f284c909ed 0x339421883e706b1 0xd662cf837d09ea) (w 0xa0a1d9c3b31709 0x646174827f0322 0x85610a82190a65 0x366a10ccd650fe1)) (q (w 0x38fa40fc3f311a6 0x19454a482187e6 0x13cc51148ab85ce 0x17c34844f389e2) (w 0x232651382808d23 0xfcc6cd889916e1 0x165c52d489981da 0x5ac3c681770e0e)))) (q (q (q (w 0x1e361ab887e82ef 0x31f2247c48f1685 0x39a2469c40108f6 0x11e2471c6bf0d96) (w 0x239e33386710e56 0x301c1be80090e29 0x301a476c50710fe 0x2ec2b9435786ae)) (q (w 0x344a47bc2510196 0x101c57448fb820a 0xd241ba49058202 0xeac7248b269213) (w 0x2dac50e859501de 0x238443c86931c7e 0x2ca4334866d08e2 0x3be032830d023a))) (q (q (w 0xf7e22e846f07bd 0xb32435c06510d5 0x38c2166c2350aca 0x31d24a1c88d0aca) (w 0x12b471c49918a9a 0x27861248ab0934b 0x221c4428a6704fd 0x2d605a85a893c7)) (q (w 0x271e17784b5138d 0x261621b834d1309 0x1b0c36488e908f1 0x2d605b80b488f3) (w 0xdea05bc7230f3d 0x1ccc05b4a0380aa 0xf5419b8a3e816f 0x12941fc89de866f))))) (q (q (q (q (w 0xdec2b38e2887f3 0x11b427447338ea2 0x7ac4fa89d09427 0x2d2c3788a3893a3) (w 0x28761ea84e693eb 0x83c1098e650bc5 0xbac483894f0ace 0x1d3c5d98bbd123e)) (q (w 0x28944fa45e38d4e 0xdea4facb490f3e 0x10fc27444db89b6 0x178a519c46d144f) (w 0x1d9c44687710d96 0x178e2da87650e7a 0x253c10782130a65 0x16d43b2873d042a))) (q (q (w 0x16b455b8d9a841f 0x85634f87328427 0x16541408b410a61 0x240a140c59907e2) (w 0x2fa41414533895a 0x1afc17481991712 0xe042ec47338ee2 0x11e1e480468bb3)) (q (w 0xf263b886cb12fd 0xe0a1c7c38f1451 0x209a30dc61b1182 0x238c488482788ce) (w 0x27a400748c18c9e 0x240e12589d291c7 0x228a488c4cf0bb1 0x66446449d381a6)))) (q (q (q (w 0xbc42148c98486 0x28fe1c88c209453 0x3a52dc4cf1a21 0x23ee06580bb11f6) (w 0x22a6130846d1151 0x22a252fca2910ad 0xdba454c5b1124a 0x38c2492c04d007e)) (q (w 0xc41441c7838e 0xfc01e829894cf 0x6c429d8ac294eb 0x2a2c0498b428363) (w 0x7d4132453b8212 0x119423687be94ef 0x1b6636c882c94f7 0x2072292c5251055))) (q (q (w 0x11a470c482d88ce 0x147c19385749507 0x2a162a38507039a 0x179446cc8d904c9) (w 0x1d6c13788c6950f 0x16340f28538952b 0x232c11a896c953f 0x2eec187845d115a)) (q (w 0x104c2088e790eaa 0x398444288b10d92 0x19a4333866f11c2 0x171403283f3023a) (w 0x247c1ea8130861f 0x2d1c6de87550a6a 0x1b2439582790f3e 0x19a433786711262)))))))) (q (q (q (q (q (q (q (w 0x2072098c065023a 0x20ba40ecde9114a 0x22b62a385070342 0x232e2a385070a01) (w 0x22b4007896d9046 0x9c3078615103a 0x332c31885470a0e 0xac3f886ad09ba)) (q (w 0x1fc4356896c903b 0x1ab441148ad8056 0x25b601587f10d5b 0x3c53189dd18cd) (w 0x2074456896d114a 0x141c013860f1b8e 0x137466586310a8e 0x2294465800e903b))) (q (q (w 0x207442b48ad8a0e 0x20762a3844b0f5e 0x14e24b6c4091925 0x1ab442b49dd8aea) (w 0x2a8607b89d094c7 0x1f82555c54711ad 0x1fc46e388150262 0xa3c4d941318056)) (q (w 0x2a4c3d28589155b 0x208c55588590262 0xac100882f0f5e 0x20742a38507004e) (w 0x4bc41141319006 0x151c22581308b13 0x140400741319006 0x79429c85ed114a)))) (q (q (q (w 0x6841ff86730b1a 0x151c0158dc70b72 0x81c40e45018a0e 0x235c28042078056) (w 0x9c098844b040e 0x200c40e85470a0e 0x9642038c92804f 0x151c28381a114d6)) (q (w 0xdf4004878c8263 0x7344d382050312 0x81e2a3850718c6 0x1fc442c85c5150d) (w 0x15840e6816310ae 0x1ba2280c02b18c6 0xe0c41d86738c5e 0x1e361a88c630ad6))) (q (q (w 0x1e962d3842f0535 0x3dc4e88941131a 0x141c3c685010c02 0x318c0e682050a8e) (w 0x185414784368a03 0x14f42a08ccb0eb6 0x1d6a3c6c5070a8e 0x14f43c6887f155a)) (q (w 0x151c28385010a82 0x2a6c0f289dc8a03 0x10bc1c18da70582 0xa241478a3d06a2) (w 0x151c2838ccb0eb6 0xca43ad85150056 0x14042a38507151a 0xb0404986308513))))) (q (q (q (q (w 0xca619483828a2b 0x79c2ee862f09ad 0x101c1cf85a90a72 0xca4007832d09be) (w 0x1d6c1438515133a 0x140401581a11996 0x30cc29f8bb10512 0x141c2a3853d06a2)) (q (w 0x2cdc3078a9a865b 0x147c29c813103ca 0x332c01585470a0e 0x21fc0f28a9a8263) (w 0x20ec3178ccd13ba 0x332c4d98131073e 0x141c2808289065a 0x200c013802b0a8e))) (q (q (w 0x208c3f487c88263 0x1c540d880a102b2 0x16a41f8840b0016 0xa1c1c083cf115a) (w 0x1634607853718ce 0x79c0ff8a9b0d1e 0x215c67689dd03ca 0x112c3ad85070c5e)) (q (w 0x1584665802b0a8e 0x20ac10086308363 0x6c61cf81b083ff 0x1443d787f50fe1) (w 0xdf4456871506ea 0x1634607853718ce 0xb40f281e71536 0x6c428f853902c6)))) (q (q (q (w 0x332c28381ff0c5e 0xb601585470896 0xb20d8c5930bc9 0x81a016cccb130e) (w 0xe6c20583771542 0x141c4d388cb06fe 0x624010800b0a8e 0x7340158c63040a)) (q (w 0x804317882a8043 0x81e34b882e83ff 0x8401682d510ae 0x151c2258ccb03fe) (w 0x7441540218056 0x4c4010402d9046 0xc72010c803004e 0x371c01040278b8a))) (q (q (w 0x249c40140219006 0x7fe1fd85228263 0xa1e2c183510d0d 0x1812144c3eb09fd) (w 0x474594866908aa 0x10dc2d1804885ab 0xc761a884c9137e 0x25e2196c25d0561)) (q (w 0x9821fdc3ff13d2 0xb645f641b18362 0x380a16ccaff1436 0x1f02205c9130d1a) (w 0x20a26bc7bf003a 0x1b3425c8d7502da 0x5dc411862f1b06 0x12e41008815105e)))))) (q (q (q (q (q (w 0x20e3f888451aea 0x2164177871714fd 0x140615387e11886 0x1fc428ac1771029) (w 0xdb229bc7e1108a 0x5641f684f7074a 0x88c208879708aa 0x221433789471aba)) (q (w 0x176c35486b1060e 0xfcc6e987af04ca 0x1534411884502d6 0x2a32111c0830fe2) (w 0x168c1f388f30046 0x33342f983790706 0x88c417834b1b66 0x1f8441185370a9a))) (q (q (w 0xffc275841c8447 0xc8e65e8b830646 0x81a1d2c8d915f1 0x153466688590646) (w 0xf9e49882648647 0x13741538b050f01 0x1e240ed83ff105e 0xffc41789130cd2)) (q (w 0x3114582882e8a6f 0xc1c28044eb89d6 0x205429b84eb083a 0x13743c087e10646) (w 0x244c3c486f7054e 0x1b144bf44eb8fc2 0x33340b681fc8a03 0x5b4280885882db)))) (q (q (q (w 0xc8c27587af0cd2 0x1f8404188570446 0x1fc448988450fe2 0x2f1a041c7e1108a) (w 0x35406183e905b2 0x5b604182a11882 0x20ba0fec4731651 0x216431f830f05f6)) (q (w 0x215c0fe87c907d2 0xc343f080651882 0xa845518815108a 0x5b60b688230106) (w 0x310c06382d9115d 0xa840b687af1aea 0x200c09880210106 0x1ebc19588ae8107))) (q (q (w 0x1caa0b6c2510542 0x2f7a0fec4e3175e 0x28ca111c0ed05ba 0xb6644686c90e56) (w 0x2dc4334866f0ce2 0x7f42558aa3102a 0x20ec42b8c8708da 0x88c57f864d03fb)) (q (w 0x30040de82a101da 0x88e0b687e11076 0x1f8417dc1bd1075 0x302a0b6c16d061f) (w 0x39a191c2a10bbe 0xcae00e88231546 0x5b4195832310ad 0x15fa0b6c2a10446))))) (q (q (q (q (w 0x2ecc18282350462 0x205448986c50e46 0x20ec42284af1546 0x20c0b687f10fc2) (w 0x4c419588571006 0x2a3447142238042 0xc8e08383fa8543 0x200a195caa30a29)) (q (w 0x19454b43238646 0x208c19187af07f7 0x211455188150656 0x20c0b687f10fc2) (w 0x20bc01081311006 0xbbc68142238446 0x128c2a183d30aee 0xa84218828f0046))) (q (q (w 0xde442c85a3086a 0x15341a588d71516 0x5dc1008815105e 0x1fc4422882314c6) (w 0xf2c1c14201854e 0x2e0c6eb8deb088e 0xa3e1ff8c950696 0xa3c191c3fb1029)) (q (w 0x23cc191428f908a 0x21141ff828f151a 0x5ac1f38994851f 0x8d42e843238fc2) (w 0x244c36283050602 0xc8c02c80530e0a 0x20bc3f0816b1136 0xa9c3d78201051e)))) (q (q (q (w 0x1f840b687f10446 0x4c401088451076 0x19aa010c0831006 0x268407086fb0fde) (w 0x6f43f8408380ca 0x5b62d188f28263 0x8a401f8c0f06e9 0x8413a8a3d1126)) (q (w 0x34a42fe42018a0e 0xac2111c45507a6 0x238a147c0cd01ae 0x2f4066832392c2) (w 0xb7c4f0432b87fe 0x153c3c887ae86f3 0x90c327826087cf 0x4be097885687f7))) (q (q (w 0xac2005c00b0dd9 0x12246208ccb1072 0x8413a862f0972 0x6cc54d82008563) (w 0x151c283802104ea 0x9fc481828289d7 0x7942c681b28a2b 0x14e642384fc8a6f)) (q (w 0x8229ec583194d 0x23bc2b3454185ce 0x266c3a781dd0462 0x10f41c983b90d4e) (w 0x7762f288710c0e 0xbf60ad8aeb05f9 0x90c3f087a11089 0x122455d84fe887b))))))) (q (q (q (q (q (w 0x864665843c8a9f 0x20ba21ec0210c5e 0xbf427c84cb1626 0x1aa449888870d8a) (w 0x843168845141a 0x1e3c0ee8af88b53 0x90c2e288c10f06 0x160c1de805683bb)) (q (w 0x11ec049818480af 0x14e402b838308fe 0x2b54417405789fa 0x63c07080570996) (w 0x1b1417e89c104fe 0x28343548931110e 0x90c13a85a9108a 0x215c0ee88590c5a))) (q (q (w 0x842a083e7087a 0x332c3d7883b0a4e 0x149c0ee88590c5a 0x20ec21e88570042) (w 0x1f841f387af0a82 0x1ac007405787ce 0x2ec66287970196 0x1b2c4708821105e)) (q (w 0x13c4438878f0f12 0x190c26f406b8946 0x9fe05d80cb03bb 0x1ac13f86b5105d) (w 0x1f8442288151046 0x1d6c5518781019e 0x15c3f882ad1aca 0x20ec21e88570042)))) (q (q (q (w 0x15e1f387af0a82 0x1ae64a80bd0645 0x40426f427f87fe 0x26e46d341dd83ba) (w 0x1d1457342fd8b0a 0x10f62328bd68647 0x1fc4257858b1231 0x20bc3d780571642)) (q (w 0x5b466a447f8042 0x17aa0b6c02104ea 0x22342b0853988ca 0x232c362851f1046) (w 0x1c9c0ee830102c6 0x18c43f886150486 0x151c6348ccb088a 0xb9c2ef84dd0a0e))) (q (q (w 0x11fc3d780570042 0x30445a48af088ff 0x1b7c3918bb30606 0xc3405b8d370d8a) (w 0x33c5518823102a 0x21143dc87f1055a 0xb9c3d787e108fe 0x33e02b802107ce)) (q (w 0x33c4228a411995 0x11fe46b8856855b 0x27c04682031499 0x24570822f15d6) (w 0x151c51e8c07007e 0x215c3f088450a0e 0x15dc1e783c70782 0x8406783e704ea))))) (q (w 0x1ebc02b82ad10b2 0x31a4422408d86fa 0x2a7a046c057011a 0x16162a38507088a) (w 0x13741f386310ad6 0x332c02b8c69055a 0x23442283830f5e 0x11b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,139103322218702),(3,216055242866692),(5,100065759912069),(14,16979255381),(15,153936527040529),(16,16711999542),(17,1044949476249747589),(18,8154397717272777048200),(19,8523849836),(21,127008962437301),(22,1139533865390080096),(23,139102516093015),(27,1148557009912299708),(28,68725181423645),(35,126457260597391),(36,70126220951332925597876375),(39,71335183677961896652873934),(42,1842126184121819161),(43,136904700592152),(49,10921373295134076379174),(51,14021128846213328445476),(53,8523386672183630250137),(58,62871559003799854209179781),(60,110511187443849),(65,64987510873690425371467801),(66,1207024624592855044),(67,186931808477266),(70,1121523315438813208),(72,4422080338314117699579800034803847),(73,123709756727446),(74,436899747228983378),(83,9445872502354197463197),(84,15237452002731508555814),(86,75566055071195379300712582),(87,1017933926739099795),(89,140204712927451),(90,75566202618122520841584795),(91,4612140935321771155529),(103,136904700829720),(109,3800484189479467655209),(110,116560313417880),(111,139653010940118),(115,9335079439123485098071),(119,30528513220554929404616729),(120,3800452665380647936007),(122,14648255077280830267396),(123,9408884439714383716527),(124,1950114167680049193),(125,8523538487),(126,8523364151435908800665),(135,117657945956486),(138,139104865656919),(140,1261030437330010117),(143,1022569605905532875518377140233),(151,14362312789),(152,8412152194057900466201),(153,9335083938325132976273),(154,17115798362060730315556576779221401625),(158,7342659925882862485639),(159,1153060608130384091),(162,1035950524204638342),(163,1860056471401062422),(167,8523595829),(168,15385039471619370270793),(179,886453927976544622506294968343),(182,9187518998432269533334),(185,85770296336469),(187,454910296507981865),(192,569514685130579030131716055190),(194,9298122900028573261874),(197,2793753),(200,7708108024709214460584566936748036),(201,9408961000907780808911),(202,2555893126203498307718970454753288),(203,27808503967451400672452633),(207,4685936918815998140441),(208,8560329705974398378119),(210,27203708975707367282163756),(211,945896818533013499996260646974),(215,1040455772629491847),(216,1711537191580958773),(217,71939646596776408078729384),(219,1035927981732978822),(221,824258248752439446),(222,8412530502476195242009),(223,136904567095465),(224,9445872513899338244253),(225,169333045501988),(226,14363033721),(227,69827377963116),(228,136901614051380),(229,833265998501306502),(230,1121523316177797284),(234,38386715538020300621201452),(237,1261091464386519081),(238,1040453574142926980),(239,1031427681043259561),(240,436896996301938696),(241,216057927548972),(249,14020966716627682312237),(252,860288146155643045),(253,12819341489),(254,41875732759212164046943246336210968598),(255,119998506430757941471944729),(256,5152348605708966458741217505624232),(259,14362337405),(260,162184005533772),(261,71333560125763489279221905),(263,66527366266927),(265,4464575984433589985302),(266,7707625164623737894349496530616364),(268,140754199715892),(269,70126147164364877029589126),(270,22542404493329),(271,77077323003648562936610950),(272,812186592452325406393152118854),(273,42041906543571972220648186152559026257),(281,21475221521),(294,175942530408493),(295,828762948898177174),(297,9408979025199143248053),(309,1639370194458026028),(312,3800421132487614603289),(313,1139528367697362984),(315,77379554481079562739622033),(316,169328347815977),(317,8302034753246343700625),(319,1040452474631790745),(320,886458768070675109866157563942),(322,93393320049403090404974596),(323,1153061707843297487),(324,9445746396615486472337),(325,9445881522747927412910),(327,959368437670674565),(336,8523364151434700537988),(341,136904701288617),(342,1148554809680101400),(344,76473745609629225933144216),(345,1144031413609152540),(348,1491065),(349,14906410395327604817961),(351,1013428127752904905),(352,1139534965237276850),(353,454892702778392617),(354,9372081034555299676359),(355,103915996954781),(356,122060220833990),(357,139100905914525),(358,563005484932898857),(362,633901771608636008054615384072),(363,77380661330745689411846300),(364,1069709564390414883594078634013),(365,47832917008437),(370,7261357683377394186456379252948996),(376,1720444884026351671),(378,4686036011201268883526),(381,8412724203439660539929),(382,636378258032270016914033909932),(388,1148538315932745878),(389,1144014372185038888),(391,8412724203445163835417),(394,11953868503918762827785),(395,77380661434362018496241847),(396,13208364209366274596947),(398,70126220946838673497178280),(399,8301958181607116439685),(401,8560329705973928763527),(402,8523427210626784854149),(404,1031444175261311109),(405,127008023158937),(406,833265997897203765),(410,436896997912944662),(411,3800466178930859647044),(413,8449626716386238996644),(415,572025880273862750),(417,109959283286041),(427,4706091024657542326584348369027206),(428,633901168695811224612172914893),(431,1878069770264682532),(433,436900846606368797),(434,12101528027100852330564),(436,1531393204271358005),(440,1873537581858717704),(444,3959873558),(445,224306412503116),(451,21475205161),(452,4575283464424686755886),(454,24483625863555102978187268),(455,1711436586065436741),(462,1153060606586691772),(466,572025878327238692),(467,14294614044),(468,14295474228),(471,1612345298024800335),(472,999917328266616967),(473,1720444885033148487),(474,1603338098971279396),(475,1585320401323032655),(477,77077839584555616085573810),(481,7637744768020833730696),(484,3088511),(495,37782474056700813969571856),(499,136904701190168),(500,1148554809278128309),(506,31133049917338539434254358),(508,436899747497435206),(509,29058588725),(510,1387164214124494853),(517,454892702644117512),(522,114852565035852490252918852),(528,114859317102700197466578997),(530,1022627332297918447693611843624),(531,8523276341),(532,3691421721),(534,279253416688271382),(540,139102583955577),(541,8120606756),(542,69827377766485),(543,114859759342597482706772046),(544,4612122915425703354393),(545,3800421132487480254486),(546,136904768397465),(548,16711622809),(549,136904768413849),(550,9371954913972309246102),(551,77077507502626044510847176),(552,574473397349116151990498689177),(555,572025878461530160),(571,9445881507353221210272),(572,1445725305884565583),(575,140204444549244),(577,121510330744989),(578,139103053660317),(583,557140121105158536195325821085),(586,9187519006128850985095),(588,279245718563242001),(589,9298167940976609992911),(604,1139547610426384585),(608,450613),(617,1490997),(618,1148557009912176828),(619,1139528367697264668),(620,14021056788617746849869),(621,1010267283535762680291636420684),(623,1040453574142902404),(629,76775977064535081444819112),(631,9408979014756534509774),(633,1157548813722493089),(637,76473819383094721889534152),(640,3407999),(642,5172586445541862751690318784282774),(646,3394592769464886288409),(648,123709890871453),(650,93694038664121072536961028),(653,136904298659964),(657,14647975850252555198482),(658,1139533865389334624),(660,4612122914325386305561),(665,4686036011202611175479),(666,792320012116512374461324165161),(667,628943666177924516972399534248),(668,1711436585126076501),(669,8302003219252859297939),(670,9445881510652964102334),(672,16711999551),(679,77380587534781988608737440),(686,1148557008301310109),(695,572025880273797182),(697,7342632904285098229892),(703,871547570167862399491385966636),(706,5152348605709114032693807517335705),(708,16980295892),(709,563003286044205141),(711,208915598696540),(717,1148557009174143198),(720,77077802650515278864507046),(741,13134568225872584286281),(742,69825297104955),(743,227055661408311),(744,26575626284),(747,1148557008301686999),(748,1153061707776245979),(753,37783396438944344615534668),(756,12101519022649973981192),(760,131407076245695),(767,1135030266232430748),(769,42041541452770861791971978035911262340),(772,69827176415294),(774,1531277205727518788),(776,1157563659545469103),(777,9408979025202096079020),(780,9335174023513430991036),(781,1013428127752880263),(782,1153061706769506511),(784,126447528517671),(793,9445872504553489522901),(795,3449113),(796,2629913),(797,9445881507354093650080),(798,21542150166),(799,12147990662),(800,222652312633348),(802,147890354372684),(803,235303877705781),(804,68725651447861),(805,31133308234815862091358230),(807,3547445),(808,208915598663771),(809,21762140573662811898560516),(810,3252489),(811,1148554809681158351),(813,8255381557),(814,4612235513113841639501),(815,3350799),(816,15384953880132746133523),(817,26105864236),(818,213861052039244),(821,2951807853050911178760),(823,3514649),(824,3547417),(825,1139547610023682263),(826,3547421),(827,4685909895568832315421),(828,3547423),(829,9187509990133973196998),(830,860291444757594268),(831,1441253048110694550),(832,3350821),(834,3252519),(836,21476016169),(837,886396201694690895436865437737),(839,9187519006130461589670),(840,1771072099553237975057),(841,3481929),(842,3547433),(843,8523849815),(844,139652943757517),(845,217707194990636),(846,222105241501740),(847,224854020571180),(848,14314894102872073764880),(850,3350833),(851,222657145061452),(853,828762946816958515),(854,116556621946933),(857,9445881522747927675086),(860,8781690632659889864870),(863,3547447),(864,13208364209364596613161),(869,3547457),(870,139104932921569),(871,141304358772860),(872,3252549),(873,119860794851527),(876,1139537163924217958),(877,1148554809278111897),(878,1396185707164516377),(880,8302025743298712567953),(881,170427993727014),(882,3514697),(884,1153060607929049303),(885,10331190109404900433945),(887,140754198904856),(888,1788082988593127442),(889,14295441460),(891,140754199961753),(892,991280),(893,29319919473868719998050326),(895,170427993604121),(896,27917492232),(898,218254266122244),(900,8560118009300698333224),(901,66525352763417),(902,1878047777414750213),(903,42041541452770861791971978035911262355),(904,1589821251701121029),(906,623991905946996022877976330372),(908,10330568534580795875353),(909,28253036566),(910,30226134187202777844858884),(911,11363433065477054709764),(914,10367398970685036765209),(915,34088417640484),(916,1148557008301646014),(918,1878060425020194852),(919,1121527164602982598),(920,1044949476249731207),(921,113949449821391272542658601),(922,3449189),(923,3481957),(924,2924897),(925,3984960646211910934569),(926,3383655),(928,38388006954235494054682697),(929,3481959),(933,8560320698774204096645),(938,175930383654953),(941,136904701681848),(942,136904298659966),(943,693284808973681952470400704530),(944,1139528367697477686),(945,77379554481079565893968025),(948,68916667739741308687400985),(949,1153061708312854707),(950,1837521980522930254),(953,8120606770),(954,8120623157),(955,9408668240540568223894),(957,210015244730455),(958,991294),(960,136901546721376),(962,3210116313280386867225),(963,1040505),(965,1040442028197036164),(969,756683907134595081),(970,900799093062967305),(974,140202699579596),(975,1585320400853246025),(978,7933050320630641516710),(993,38388006850642805812437047),(1000,12214526005),(1001,9408979025202230313134),(1002,1540282205959020614),(1006,96725430024628251178475545),(1007,1148557009174143191),(1009,108210962383546307593183300),(1011,1148541614467727495),(1013,47832447229977),(1014,3691421734),(1017,1035942826683719814),(1018,29139474259976),(1020,69827176546359),(1023,1148541614467752086),(1024,572004985123282969),(1039,3800421139085892550678),(1040,1531279404482338889),(1043,9298113844446847803421),(1046,7896161280001246412829),(1051,1040449725718257799),(1055,1144014371111493685),(1057,16980279383),(1061,9445746396615687774361),(1063,68727597604893),(1072,2621495),(1073,12618036868861838114889),(1074,9445872497405590012092),(1075,1711436586065551445),(1076,436900846270357512),(1077,3579091739247060000793),(1078,855785096552554646),(1079,1787969185918369801),(1080,1720444885033271351),(1081,23958298660),(1082,13134545706772720951337),(1083,7748727289405614060789395989651518),(1084,3416421),(1085,3468379737509561810952),(1086,3800466176181677662233),(1087,9371990951566763475142),(1088,20669980725),(1089,1148536116574019782),(1090,3383639),(1091,3383607),(1092,2547993),(1093,51682885181459),(1094,3416445),(1095,1715924790651093072),(1096,21475172369),(1098,153937466810393),(1099,1153061708313116883),(1100,3800421139085892329497),(1102,13023973324872827199510),(1103,30528587061584316315541529),(1104,1265563178176503830),(1105,117108525547652),(1107,6004321182253595136336352428212229),(1108,563016480384786461),(1109,3468379739160842674201),(1112,3383679),(1113,3689632565710375133188),(1114,1153061709319626942),(1115,136904768167988),(1116,1013428127551529110),(1117,114860570999345522087223366),(1118,1148557009912430812),(1119,1612349146651205702),(1120,1950092727203307561),(1121,1022608598670229528097451335705),(1122,1144050652847808565),(1123,1040457422299799716),(1124,3800484172986658922518),(1125,1121523316177936517),(1126,3579091739248268337174),(1127,572010485097603134),(1128,210562987049040),(1129,1031448024424554697),(1130,626467786025566783977328902312),(1131,140204713124072),(1133,8191322753158112985223),(1134,283750967458062340),(1135,3800484176835083935785),(1136,3416405),(1138,8707894651363880632489),(1139,1265581320789745743),(1140,3514721),(1141,2891838),(1142,42208100607865201329705560103686946984),(1144,1873550777609060432),(1146,3726625148993387307030),(1147,896317493198889113),(1148,9298203974172413665476),(1149,7933005276387426435225),(1150,990909030104408265),(1151,1153061709319864508),(1152,8302003219252859027591),(1154,1148541614467260563),(1155,1612464595372122159),(1156,8560226112736668483719),(1157,2629943),(1158,34088417624100),(1159,1860020734655873062),(1160,1153061707776221399),(1161,229254952820777),(1162,1116976828281159732),(1163,3514653),(1165,10268344372),(1166,66526963794007),(1167,3320765255823988736044),(1168,117110136160388),(1169,968384434159108228),(1170,936859236566360199),(1172,29058572324),(1173,7220787912409933663545093641322532),(1174,423386197285609494),(1175,1044947826982305928),(1176,3416373),(1177,76775312959219435050483878),(1178,140754200338633),(1179,9408960997608910299296),(1180,8523849820),(1181,3726683702387559399460),(1182,436899747094724676),(1183,6789226069126456328324),(1184,140200551833772),(1185,1878070871991296045),(1186,29140413972516),(1187,3514709),(1188,1148557009912398008),(1189,9445881522747390509238),(1190,991287),(1191,8120680496),(1192,9297915671219567656989),(1193,1720444883154198590),(1194,8191322743814277611670),(1195,9335052421375286984858),(1196,186922681532467),(1197,69827377668125),(1198,15385147562958699012137),(1199,66524614615081),(1201,1279091020159754252),(1202,100615582834820),(1203,2547767),(1204,1026935627428962436),(1205,9482747919469667655709),(1206,9224412494277478072467),(1207,29319661214948087363190792),(1208,4612235508163019161636),(1209,563017029805056036),(1210,14295670918),(1211,1711437685778554909),(1212,14295441542),(1213,69825297047590),(1214,8377207150223629689048501349703702),(1215,2621567),(1216,1396185707164614694),(1217,3375166),(1218,8191322753158381510806),(1219,141304358969440),(1220,136347965382681),(1221,69827377725502),(1223,1585335794821341257),(1224,9187518998432739565764),(1225,11437445226701668032534),(1227,122060220833924),(1228,1121499673590669476),(1230,1031444175731146949),(1231,38387195256953955764576297),(1233,1153061709319880926),(1234,4686035998007800291353),(1235,9298203974172413624516),(1236,139100905971886),(1237,3449129),(1238,66527231909929),(1239,25300475940),(1240,563017030140936284),(1241,131406069620886),(1242,222122824687657),(1243,9335097462319832735945),(1245,98966516727943),(1246,175930383720496),(1247,1040455223410835663),(1249,13825794191),(1250,66526158290997),(1251,69827176439900),(1252,572013781216305193),(1253,136904768413877),(1254,8121065517),(1255,3481897),(1256,9408857406568660320428),(1257,14295474310),(1258,193522570109008),(1259,13208868674098198011987),(1260,226505905651804),(1261,486445391383273508),(1263,3579091739247999860806),(1265,15237402456538739040278),(1266,1531277205324840989),(1267,139653010940109),(1268,1040449725516660871),(1269,30239120105480),(1270,68727664771134),(1271,571987391796158472),(1272,4161183794),(1273,10920801280799883444249),(1274,12987768889119206875161),(1275,68727664902206),(1276,119696643221686665119080477),(1277,8377269068684285226894576910385174),(1278,968375087236694163),(1279,11275468849),(1280,154489773195356),(1281,84628128138279867224875033),(1282,12544240884268099321929),(1283,136901614182452),(1284,1711554783766872149),(1285,76775202269755489650253956),(1286,1387164214258737193),(1287,186923151433779),(1288,136901614297140),(1289,1585335794821365789),(1290,193522570109020),(1291,120960977641668),(1292,1261030437330010129),(1293,17047216301),(1294,1585320401457242185),(1295,153940822007830),(1296,1153061709319749852),(1297,122060556394709),(1298,193520556695625),(1299,940940827135494306750731599950),(1300,16979533911),(1301,21476286526),(1302,846777897297813668),(1303,1400675013140848681),(1304,1783493629475127340),(1305,940940827135494306750597283869),(1306,12819284141),(1307,117106310848599),(1308,217709342736460),(1309,1044962122512515238),(1311,4021840607618468773892),(1312,141304358969468),(1313,141303955308668),(1314,18791194649),(1315,218254736023556),(1316,77380587539285588571758798),(1317,1121500773102297238),(1319,11437445230550092947481),(1320,3854113441943198152676959230550089),(1321,13909417040410885677094),(1322,9445746392766927315089),(1323,3726481021160122425366),(1324,589329584920166268654061821960),(1325,140202431144086),(1326,1261038134985170951),(1327,8322490455),(1328,139103053717710),(1329,138552692973621),(1330,122060220833942),(1331,1144030862041358423),(1332,6715430092779323318406),(1334,328789163828781078),(1335,69827377725495),(1336,34088551882790),(1337,62870636653085369849487502),(1338,855785096552194183),(1339,169332105977901),(1340,229256563753013),(1341,954848891298914397),(1342,3121509),(1344,196271215165548),(1345,314474553005990655443782287404),(1346,76171514154727767662756004),(1348,123709756727494),(1350,118209782145156),(1351,3800421130838347161625),(1352,810733705035440260),(1353,136904567234744),(1354,9187519006129656504501),(1355,454892702174224392),(1356,5192920848324896149781944565596316),(1358,38387490413869084560539692),(1362,828754151395762311),(1363,572025877991956535),(1364,1265570875697807428),(1367,37783433323425291303231529),(1372,4464575988282216226838),(1376,572025880273731646),(1378,819750800968704151),(1379,105014636109975),(1380,11474091009171993600017),(1381,117661166788679),(1383,572004986129686536),(1384,1148541614467629206),(1386,12214525975),(1387,1585335794821480533),(1390,9445881507353288368288),(1393,76473819184913246393303190),(1394,1612349146651205670),(1396,1148541614467727510),(1397,9664077865),(1398,572025877991956509),(1399,828762948696850495),(1403,572025877991931926),(1404,208915733127260),(1406,1585320400316342301),(1407,1121500773102297223),(1409,1720444885033402430),(1411,8523817008),(1412,1130533264211607716),(1415,222657480679500),(1419,824242854582960260),(1422,633901773896644841369205645522),(1424,5838921781),(1425,846777897163571333),(1428,414377899525873672),(1429,1585335794821480477),(1431,229254349103172),(1432,229253879201845),(1437,193520556802139),(1438,153935319080979),(1439,3579051190356531191833),(1441,981902929958609095),(1442,1585336894333083677),(1443,1585336894333083733),(1444,193520556793941),(1445,18790686739),(1446,130307430523052),(1448,7674750867053080666247),(1449,1148540514956067020),(1451,414377899123466265),(1453,13208332681418425950249),(1454,13208332683067693391913),(1455,563003283426484249),(1457,7674777890300112208007),(1459,1148536116574019785),(1461,99135643833552435346219033),(1462,15385147558008279416877),(1463,218271848931353),(1464,1261048030589820950),(1465,1585335794821406800),(1466,208915598639163),(1467,1720444884831576111),(1469,3320778767723590647824),(1470,4575283472122610548780),(1473,1040453574143418569),(1475,153935319080968),(1476,13909417045359224873001),(1477,29319956358351318570876972),(1480,153934379556869),(1482,102762421323924269376258052),(1483,13209454080476299665487),(1484,8120377352),(1486,1396220891536703526),(1487,1603340847884836932),(1489,9887819639268466335748),(1491,4575283473772683313201),(1497,2621499),(1498,1720444885033402462),(1499,8120377366),(1501,21475876923),(1502,1711543788650594349),(1503,1040449725718405270),(1505,53332622934064),(1507,117110136258694),(1510,14094897809208564785231),(1511,4021840617514677665836),(1514,222105241526313),(1516,968389382095954055),(1517,3547198),(1519,4160954390),(1520,21542150152),(1521,2951807851953412841480),(1522,13208332683068297371689),(1523,108207052178234428346875942),(1525,636378257774015593834987724966),(1527,34087612129297),(1528,8191322758107861549202),(1529,2941239),(1530,563017030140674077),(1531,1824027674583752780),(1533,1148557009912430780),(1534,1040453574143320214),(1535,3375159),(1537,8560257638483815964807),(1538,1265581320588156950),(1540,70126110207823587592184006),(1542,3800308532600855928854),(1545,66526963810396),(1546,66526963794000),(1548,13134644785966536564809),(1549,170427993702425),(1558,140202431144134),(1559,68727597662291),(1561,9408961004756541432034),(1562,1076486768202145926),(1565,4021840609816753848364),(1566,828762947890700311),(1568,139104932864184),(1569,140204444491960),(1570,999917328870596761),(1571,563016480385122333),(1573,7932991765588678590617),(1576,69521167673658758919274630),(1577,1035946125218201747),(1578,7932928701997742358663),(1580,4612122919274464075798),(1582,193520556761168),(1585,1121526065091354820),(1586,118211795796118),(1588,1121527164602982497),(1589,4575283472122610548773),(1592,33249260510085932839911446),(1595,120960709206212),(1598,1031445275242807497),(1600,968391031162069127),(1601,1531279404817883209),(1602,1603340847884836900),(1603,563003285842878486),(1604,572025880273862718),(1606,12617964804669589348377),(1609,1126026915805282482),(1610,120960574963845),(1611,572025877857493021),(1612,1531277205324726301),(1616,572025877857550365),(1617,9408884439714182586569),(1620,8449545644995674964101),(1626,118211594543254),(1627,4685909895569302020121),(1629,549493036112322610),(1630,140754200355017),(1631,3726683693039764258852),(1632,1148544913002610895),(1633,1148536116775346326),(1634,175926021529617),(1635,9187518998432538239112),(1637,140754200355045),(1638,140204444549345),(1639,122060220809351),(1640,122060220833927),(1641,8560329705975069728903),(1642,75264155684704446714396840),(1643,118211594215559),(1645,1153045214429700177),(1646,9445881521098660233422),(1647,1950128461331185702),(1648,1139528917520589001),(1649,8560329692229227577479),(1650,138003609215111),(1651,9445872500153832145056),(1653,8449622213886123122823),(1664,1040449724912705683),(1665,4685968444013859700798),(1666,75264155698215245596508328),(1668,2621631),(1669,64987400661665223802036359),(1670,193520556802135),(1671,1031445275377049801),(1672,122060489285782),(1674,140204713124024),(1676,1139534415078768836),(1680,1121522214787014809),(1683,7261375016049396473581712483434500),(1686,139654017433777),(1691,1878069770600489028),(1693,123709689569481),(1696,9445872513898734149806),(1697,999917328065290393),(1699,1013427028241260745),(1700,16040902799),(1704,31133566520765789206003734),(1705,563017030140936221),(1706,9408852905718818726041),(1707,1564793),(1719,1585320401322975249),(1722,1139547610023387289),(1723,1153045214430617760),(1725,8301940153461960220805),(1727,1126026365982359730),(1728,1387164214124494889),(1729,140754199961781),(1730,10367462027677024051225),(1733,423386199433093142),(1744,15385147574503101579341),(1746,139652338819167),(1747,9482775003198496850098),(1748,109957673000977),(1751,122060220457095),(1752,122060220211335),(1753,1040455223679312073),(1757,8120885273),(1758,20670013493),(1759,123709689569425),(1761,193520556818509),(1764,8523620405),(1772,3137598),(1774,17531416839961858464342022),(1778,222122824097833),(1780,122060220588179),(1783,824258249356419222),(1784,999917329071923353),(1785,67103316016415098771914884),(1787,103915929854108),(1789,9408965508355497320620),(1791,959381083329708165),(1795,7932928714643804045465),(1796,828750302635253896),(1797,11437445230550093045801),(1798,7748194943148349920961368431214636),(1801,103367843486942513972305945),(1803,7932928714642595979400),(1805,4686017981958345646118),(1806,1139534415213011140),(1807,120960709206149),(1808,1139534415213011077),(1809,124826276812127629019258942),(1810,31131795439656287464644612),(1814,1450105),(1815,1035941177416278183),(1819,68916889244808478203641988),(1820,4686035996358532849689),(1821,572025878461472816),(1822,186931137445973),(1823,1531279404348096585),(1824,14093884496543895789647),(1825,1878056575655551029),(1828,13134536697925339521029),(1831,12987985061900783788040),(1832,210015244632123),(1838,222109872152620),(1846,792310944914547797315796959249),(1847,12545173132139743846429),(1853,1261055727171215367),(1856,1711436586065633325),(1859,10920688686960572833809),(1866,222109469458473),(1868,169331569106985),(1871,169331569106989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfc19088d5134d 0x137406f89568b53 0x8413a85d5016a 0x32f41c085850bea) (w 0x151c22285a910ae 0xab4067808d0a0e 0x211463483e70f5e 0x58c39340b580ae)) (q (w 0x2d4204800f064a 0x11141a787f10486 0x8417483e70402 0x2343d782ad10b2) (w 0x211463485470a0e 0x96c64940b580ae 0x180c2c6840103d2 0xe0401082750baa))) (q (q (w 0x37e2a3850706fe 0x111406f80fb1065 0x1ebc1568859019e 0x24006805718d2) (w 0x141c2a380b506ae 0xf9c0468381108a 0x96a05ac02104ea 0x17d40f4827f0e1e)) (q (w 0xab42c282c10b1a 0x141c046837f0702 0x9d4682805718d2 0x151c22283e70042) (w 0x21143d780b51996 0xab44228ccb0c62 0x215a046c05709ba 0x18a451040b5819e)))) (q (q (q (w 0xba4251867681bf 0x31c52181dd0f92 0x5dc3f882190196 0x1f8440a832b1046) (w 0x33c01083e700ae 0x39c41740fb811a 0x2341f385890a16 0x2363d780fb016a)) (q (w 0x18a442c8dc900ad 0x1ebc22287f1197a 0x33c42b808d0a9a 0x32f431782fb00af) (w 0x8413a8d05083e 0x88c273408d8556 0x1f6c185889d09c6 0x32f431782d1011a))) (q (q (w 0x34142a688d710b2 0x128c0b680e10b3a 0x9d466a85a30862 0x2361a582ab0042) (w 0x1f5c18586770f6d 0x128c04682fb0fb6 0x33541a585a30862 0x8413a841f1a0a)) (q (w 0x32f431782ab00ae 0x2362a688d710b2 0x3c2ea825512d9 0x26dc24a85870706) (w 0x141c634874b09d6 0xb42a688d70556 0x2d665e862f011a 0xb405a88430379))))) (q (q (q (q (w 0x15c317808d04e6 0x82016ccbd0556 0x20bc41180570882 0x2363f8802d10ae) (w 0x2d62a682010e5d 0x208a011cd3b0045 0x844178857154e 0x33e3f8802d10b2)) (q (w 0x2d62a680b51811 0x1afc07dc1190321 0x1c4c36187790cce 0xba40798c8d13c6) (w 0x46428a417787e6 0x2344c380ce8233 0x331c1c1408d997a 0x21640288b67185a))) (q (q (w 0x1c8433881470236 0x1f943eb8ad70e56 0x107c0168057037a 0x128c0b680e11a0a) (w 0x9d466a85a30862 0xb61a582ab0042 0x34b42c6822d0141 0x72c11380a0819f)) (q (w 0x2040678543158a 0xdd405a83a1007a 0x13b427880231322 0x20ec6668db3063a) (w 0x5b42d18431005a 0x9d40468cd50696 0xaac02b81110042 0x1fc42a685bf197a)))) (q (q (q (w 0x1e3c3388b868047 0x150c2bb8bb5005b 0xd3c1ba8051007e 0x128c27680c3001e) (w 0x27fc216408181ae 0xfb4075808d85d2 0x150c0c7803f06ea 0x3409681e90b1a)) (q (w 0x167422980d5069e 0xd3c1c1887f08f6 0x216415580811a8e 0x8c25c8857199a) (w 0x15c3f8854d197a 0x8c06b89210042 0x17143fc40818fe2 0x150c05ac5770143))) (q (q (w 0xd1c1ba8921007e 0x215c06b808107c2 0x153466688590972 0x2063f880230042) (w 0x168c2a68323178d 0x2042008d3b0806 0xfba040c0230fe2 0xdb41b9839900da)) (q (w 0x1f6466b8bea80db 0x15c0078a95037a 0x35c2a68cbd0556 0x13a44b587c8819f) (w 0x199c33888c30e56 0x8407980d5022e 0x4b602b81bd00ae 0x2164274862912a1)))))) (q (q (q (q (q (w 0x199c33888c30e56 0x64602b8021112a 0x128c42c814717fd 0x5b45c180cf01c2) (w 0x1edc0c887d907fe 0x9bc06a88c7025a 0x32f4155802107a6 0x33e2a680c30b7e)) (q (w 0x843f081e10379 0xdd402882ab00ae 0x20ec2a680cf0cf6 0x204061828f0f16) (w 0x9d42a685bf0046 0x8e3f882ab0042 0x19c4032896f05b1 0x20543e486690cde))) (q (q (w 0x1f840de8c87022e 0x1f840de80f310ae 0x144073876880a3 0xcbc30a89e680a3) (w 0x15c02880208103 0x20ec2a380518556 0x4b60de87e0819f 0x15c067841f061d)) (q (w 0x33e2a380d50556 0x1420a3c9cf00c5 0x150a0b6c83b01aa 0xb2466b8c770102) (w 0x25d4004816d07fe 0x18c2040c0cf0b72 0x369c649851f0bda 0x16fc2dc826904de)))) (q (q (q (w 0x9bc0e6416d8a0e 0x1cbc0b6841b0323 0x20606785bf0102 0x33e3ad899d0321) (w 0x203c4158d850e31 0x33c06a80510fb6 0x15c01083f10802 0xd541a983330556)) (q (w 0x1c62067c9750102 0x1f6c407882b0e4a 0xaac02b802100a2 0x25d404083550666) (w 0x33c06a841d060e 0x151c0b6853e80a3 0x13406780510a0e 0x2a12028c9750102))) (q (q (w 0x13434781e504de 0x1d6c06185070436 0x1cba026c5470d9a 0x215c42c804d016a) (w 0x842a386cd199a 0x8bc71d404d80a2 0xf40218081813e 0xffc1aa843502ba)) (q (w 0x27e25181110d32 0x15140ae803f0101 0xe0c1e283cd0796 0xcbc20e8a170b46) (w 0x13d427f84a3013e 0xac442b804d0042 0x14415580570222 0x2442c87f10046))))) (q (q (q (q (w 0x27e1748dd88103 0x215c25180b590e2 0x216402b81110562 0x19452c40cf8042) (w 0x15dc40a87e1105e 0x5b617485c50ff2 0x2042db80cf132e 0x44415888570042)) (q (w 0x216402882ab00ae 0x1fc401180d50012 0x31dc1d0861a8103 0x16dc0b640cf87fe) (w 0x64602b802109ea 0x6442518e39105d 0x215c0108081019e 0xaac02b81110562))) (q (q (w 0x1fc4011885900a2 0x33e1f5815c8103 0x23403180f30fb1 0x6bc49983e5031e) (w 0x107450b85a30706 0x2442c8021065e 0x26ac06780570222 0xc042db86c709f2)) (q (w 0x128c4cb82e902da 0x215c42c809f10e2 0x8402b81110562 0x13406a80810012) (w 0x1fc401180510556 0x18e3f880c3178e 0xdf40c98c951c6d 0x265a040c04d00a2)))) (q (q (q (w 0x144417808d8996 0xe0c06a80ce82bb 0x13d427c8969142e 0x18b402680570222) (w 0x2052040c0510102 0x20425187e11156 0xaac02b802102ba 0x1fc4011806301ae)) (q (w 0x1aec1f2814680c7 0x63c022828307a2 0x181c25185770a8a 0x444174809f1c72) (w 0x11607983530b8a 0x1a9c3ab863d034d 0x27c71c84b7097a 0x20607985c505d2))) (q (q (w 0x20bc0228383070a 0x10041ff85270fc2 0x20441740458b46 0x301408940818a4e) (w 0x274067c795013f 0x128c070803d0086 0x2044cb89e909e6 0x215c42c85bd008a)) (q (w 0x15c1558c411886 0xe141d089690042 0x11420e87e1065e 0x215c42c80d7001e) (w 0x1340318c411886 0x15c01080c300a2 0x10e01187f10556 0x18b442c845514dd))))))) (q (q (q (q (q (q (w 0x116010848910ae 0x15dc2c180a110b1 0x27b2026c8570042 0x14f430f82dd0b86) (w 0x2162026c04d10ae 0x215c010804d14de 0x133405a8858809b 0x1154010804d0946)) (q (w 0xe0c022848910ae 0x20aa022c48708f6 0x1e4c04f404d8ed2 0xf3401e815f004a) (w 0x38400784a3077e 0xe0c65a80d7132e 0x39c2408493009a 0x11408886010c62))) (q (q (w 0x30c01082ab00ae 0x7f2028c5bd0eb6 0x20ec3e481bd01e6 0x10c02280570042) (w 0x1f8468a87f10eb6 0x132031c7f10556 0x18c402880e707fe 0xaac02b806310b2)) (q (w 0x1d6c0118043008a 0x8c40a87f10b7a 0x379464386a680a3 0x1b2439588571c9e) (w 0x19b433786710d26 0x6f4079811b066a 0x2054010883b00ca 0x1f82031c7e100ae)))) (q (q (q (w 0x43401e8025019e 0x128c1df83cd02be 0x330416480e110b2 0xe0c1ff8351196a) (w 0x39c2408493009a 0x11408880c300c6 0x8413a82ab00ae 0x18e022883a804b)) (q (w 0x147c20c82671925 0x141c2f785f518c6 0xe8c02740818a8e 0x99c17e83bb0802) (w 0x46a027c5070306 0x20bc03280f31402 0x15c010881510ae 0x1154027851f0ac2))) (q (q (w 0x31a404085470a0e 0x3c12a8c92809f 0x183c0278cd107fe 0x17fc0318c690c2a) (w 0x20446580450c62 0xaac3f080251996 0x1fc4011804300a2 0x4b2012c7f101aa)) (q (w 0xc3c3f84043883e 0xaac2a38045883e 0x46a027c0570fe2 0x11944228a050316) (w 0x3cc00e885707e6 0x20ec40a882300ca 0x84027804d0fc2 0x8c3f882ab00ae))))) (q (q (q (q (w 0x2112026c547004a 0x842a3804f913e 0x2054012882300ae 0xf4c5f140518046) (w 0x3bc3e4851109ea 0x132c4118845061a 0x1942a38021050e 0xb52031c62d00ae)) (q (w 0x20602b862f05a2 0x1e5a04ec1590511 0x286174809f97de 0x3ea05ac15904ed) (w 0x1b2c35f8671111a 0x3841b386e70dbe 0x13145448d110666 0xb443840cf80ca))) (q (q (w 0xe0c1f584f70946 0x462016c1590dc2 0x38438386bf0ce2 0x13241f88437081e) (w 0x144455789bf06a2 0x284067802d08aa 0x1f2404088570b8a 0xba4032830d01de)) (q (w 0x211402b802110b2 0xb64118815105e 0x151c40a882f00c6 0x1fc4012802300a2) (w 0x1fc415587e1009a 0x20bc2328196809b 0x8402b883b1046 0x215c3f882ab0fc2)))) (q (q (q (w 0x16240118815004a 0x944114051804a 0xccc476804e80c7 0x1f84010827502ee) (w 0x333442c82ab0046 0x14436688570fe2 0x18c02b8025009a 0x13e0118815105e)) (q (w 0x369a024c049086d 0x732028c42f14d2 0x137c031c1870652 0x142040c65714b6) (w 0x1854024808106aa 0xaac02b81111866 0x141c2dc802104ea 0x184416281b28093))) (q (q (w 0x37cc12a84071926 0x16e40498063001e 0xaac0108275063a 0x6ca028c50719a6) (w 0x324c16285dd03d2 0x3c38a825506fe 0x8413a88ed0a0e 0xdfc29b85748103)) (q (w 0x2040c380630a3e 0xc746698051085e 0x141c024863111da 0x16e4155802104ea) (w 0xaac01687e08093 0x1242dc8631083e 0x8c0248043130e 0x16e41558057004a)))))) (q (q (q (q (q (w 0xb602787f1009a 0x13c155804500ad 0xb43f885b90c5e 0xf546814043809a) (w 0x233c02a875f06f6 0xc0c11a8534808b 0x22c436482f10c16 0x12617486670cde)) (q (w 0x1245b880e50089 0x23ac3cf404585d2 0x31a42bb8823008a 0x94021881500ae) (w 0x216401082e90046 0x20ec026802d11ae 0x13401685b90c5e 0x8e3f882ab0fc2))) (q (q (w 0x2332012cda90f2d 0x2752016c4a508b6 0x3ac25a82f3113a 0x1162518a648087) (w 0x193c39b878300cd 0x15a024c25f0d5e 0x8401182431836 0x150418086c3110e)) (q (w 0x8e04e863a8043 0x18b449b84770a21 0xdf41e08a98809b 0x13e2ec8cdd0c3e) (w 0x1282028c3070841 0xdf427a84fd02ae 0x29bc40140578702 0xe0c69d890880c7)))) (q (q (q (w 0x175424080ac80cf 0x2761ff82be8103 0x28601084c70bb1 0x2b61898171197d) (w 0x31da067c481027d 0x39653080d5933a 0x134444183c71345 0x3be59187f081cf)) (q (w 0x1fca07dc3451a15 0x224539809b0082 0x194421f4047808e 0x11e11780468113) (w 0x114208cc3390849 0x11641fc411b8642 0x4fe2558a1c825b 0x1fc2063c0c70fe1))) (q (q (w 0x133c22741479496 0x694130415d8702 0xc041828211049a 0x171c22c89b082bf) (w 0x2fd42c989f082db 0x17940f781c282e3 0x28220bbc9cd060a 0x2ba20c3c7070f06)) (q (w 0x1fc20c5c0b10156 0x3443f8417982f2 0x64643687f081a3 0x1fc206cc25d01b1) (w 0x30c3f840bb8176 0x32e06587f08187 0x1fc20c9c26d0fe1 0xaa43f840d781ae))))) (q (q (q (q (w 0x5f60be87f0832f 0x1fc20d2c29d0fe1 0x9443f841a7853e 0x5fe0bf87f0835f) (w 0xad20c1c1830fe1 0x9740c441b384ba 0x6f616887f08313 0x1fc20e1c2cf0fe1)) (q (w 0x26643f841cb945a 0x78616387f0839b 0x1fc20f4c9a90fe1 0x2bfc3f841ef92ea) (w 0x37612e80dc83fb 0x37da100cdef0fe1 0x2b8c3f8421b84ba 0x6ee0dd87f08447))) (q (q (w 0x1fc20efc1df0fe1 0x97416b40bf817e 0x8b612e867c844f 0x1fc2128c2530fe1) (w 0x97454842539b06 0x96e1f487f084ab 0x26ea133c63f0fe1 0xac3f8426984ba)) (q (w 0x93e12787f08057 0x1fc2136c8f70fe1 0x23ec3f8426f9396 0x46e12e811a84e7) (w 0xff212ec6db0fe1 0x98a13bc31312b2 0x5c00a84130b32 0x1d9c3868264802f)))) (q (q (q (w 0x6d2131c7710c9e 0x49414b8aa5039e 0x160c00285d684ff 0x89c0f442878fbe) (w 0xdbc198851911fe 0x87c0048db100ce 0xf841be86e90996 0x18ac2ae84ef078e)) (q (w 0x2639487df0456 0x13f469d8db30bb1 0x1040f740678996 0x189a020c36d06ee) (w 0x160c2a886b9158e 0x168c2cf84371946 0x25da10fc34b0862 0x1052113c46d111e))) (q (q (w 0x2d9a144cb9f14fa 0x69c0c8428f87fe 0x221431b81fe853b 0x28e44da86c30d8e) (w 0x11ac22d84ad0d4e 0x39ec445870483ff 0x1d545c882e30d36 0x11e44738301070e)) (q (w 0x354a0ffc4ad03fe 0x22340d8429f8b22 0x23f429d41b19262 0xffc6a342a987fe) (w 0x2f6470f800e8557 0x3192154c2a907fe 0x2d0c21a42ad96a2 0xffc30d810d0126)))))))) (q (q (q (q (q (q (q (w 0xe0a086c2ab0552 0xaac05588b90126 0x41448040ab821a 0xaac06680bd001e) (w 0x171470640ab8156 0x11ec04e8382821b 0x2d0a04ec0ab090e 0x215a055c47d091a)) (q (w 0x24c4ce42a9803a 0x24e1ff8e1d196a 0x15a155c02b0261 0x23841b4405787c2) (w 0xe4c2b342b19262 0x1fb215ac5e70bca 0x1cdc1da42c18332 0xb1e16f868a858b))) (q (q (w 0xc043aa838703a9 0xdbc1a4897883ab 0xb3e19080bd00f2 0xa6c16e877d10a9) (w 0x200a168c35b0096 0xb4442a82d58eea 0xb3c1ad89250de6 0xddc1b785530a92)) (q (w 0x1e41ff85a70642 0xe6424f42cf817a 0xb5e2a9885485a3 0xb3c69d82d10236) (w 0xe6c2ba411b8802 0xc8419d88e502f6 0x46a16cc2cf0b46 0x29e208dc2d90192)))) (q (q (q (w 0x1d9c3e482d988da 0x215c41d82f18b5e 0xb3c69d80c905f7 0x1b4a08dc11b0802) (w 0xbf62d18373136e 0x154c1ff843910a9 0x1e4190811b05fa 0x1bcc05e8401059e)) (q (w 0xfbc21c85fe8237 0xb6441942cf8732 0xbea17ec82b0f82 0xb3c1b7834914c2) (w 0x34ec5b18382859f 0x31f419088d3090e 0x33405e800f00e2 0xf8c5b142fb8236))) (q (q (w 0xbf4686883a8607 0x1dbc474830314c2 0x115416785af0ece 0x152467142cf80e2) (w 0x298422382d085fb 0xd3407d843706de 0xb3c07dc071020a 0x2f400782fb0de6)) (q (w 0x46c0648c7d019a 0x369411342cf8642 0x20f43e5885b10ba 0x23c2113c9350bb2) (w 0x1f2c42d82d9095e 0xc0e4178449107a 0xc0c5498635044d 0xef45308383088e))))) (q (q (q (q (w 0x1c417e84550de6 0x2f400782fb01f6 0xb3c19080c9019a 0x46c63e839907a6) (w 0x3ec16b837281f7 0x2f400782cf00e2 0xdda07dc321019a 0x1c416780fb05ae)) (q (w 0x33419080bd001e 0x12e025813c80e3 0x3ee2e98617062d 0x39208dca1104a1) (w 0x34ec27a40e581ce 0xee01d8ddc827b 0x2cc2113c361041d 0x1d9c327888d00a2))) (q (q (w 0x1b4a028c5b10ee2 0x167c21884f506b2 0x30ec1dc8e5084a3 0x2bb415442cf979e) (w 0x2261d6808885af 0x333217ec5530d99 0x143c1af43038aa6 0x223423285eb1a6e)) (q (w 0xdac1d585e88617 0x26604c8304861f 0x18b40a180a10279 0xfcc2864317809a) (w 0x4f218ec2a908e6 0x2ce265862b0166 0x21942fd839d09f5 0x86c2fd413d8912)))) (q (q (q (w 0x1c0a10dc5d30516 0xa2e641830d058a 0xb162fc8b4d0bf5 0x219a0efc1df0fc1) (w 0x28945c543238b8e 0x225c21943258afe 0x18b462184cb051a 0xa344d985f08653)) (q (w 0xca60108c430652 0xcae53d88270f99 0x104c2f281f304d5 0x1b143c187491c7e) (w 0x24c43278665128e 0x220422e846f0d62 0xfcc2e287c30c92 0xac6158870084d7))) (q (q (w 0x51a197c0590fe9 0x289a087c1fd021e 0x1d9c44687710d96 0x8520a3c76f11d2) (w 0xe6c1b742159b42 0x5fc3f04331873e 0x806083820082ff 0xcd618683db1279)) (q (w 0x1f820dfc1bf0fc1 0x404629406f80de 0x2c742fb41018042 0xd1e49888808677) (w 0x2d0a0ebc1d70fc1 0xd341ff8ce10102 0x934108871e8103 0xc4365864f0602)))))) (q (q (q (q (q (w 0x2e645db86f90ee2 0xbc3b043498b62 0x7c1ef434f8ff6 0x18b40504351882e) (w 0xd4e01087d28143 0x337210fc4d1043d 0x162c15443558042 0x9b60d3826c86af)) (q (w 0x8a057c0b1015d 0xabc3f0402382b2 0xabe186881e8163 0x1f8211ec23d0fc1) (w 0x15543f0417982f2 0xd6e2ac87e086b3 0x1f821afc54b0fc1 0x15443f043618aae))) (q (q (w 0xa9615287e086cf 0x1f8203dc07b0fc1 0x1dc3f0407f80fe 0x1ce03987e080ef) (w 0x1f820bec17d0fc1 0x6943f042a38546 0x73e0e787e0834b 0x1f820d1c1a30fc1)) (q (w 0x5ec3f041ab8356 0x6a60d487e082f7 0x1f820cbc1970fc1 0x74c3f04369940e) (w 0x7460e887e083a7 0x6d20ecc1d90fc1 0x6e40c641b58372 0x6260dc8188831b)))) (q (q (q (w 0x157a11fc1b9047d 0x6e40d9436b8372 0x6e60dc832c8367 0x622196c4591675) (w 0x81628e8521040a 0xa4a1b6c0b10b7d 0x2b414243758ed6 0x26bc28789c4815b)) (q (w 0x1bf408f8370850b 0x22343288146823f 0x23a427483ad0ece 0x3a1b8cc130ede) (w 0xdde151807713fa 0x24a21bfc2a31c0d 0xd245cc8771002a 0x6a400743498b62))) (q (q (w 0xe6625a8cb68727 0x24fa1cdc1a91895 0xa8c03b806f039e 0x11cc1868288839f) (w 0xd601a808e873b 0x23e7048b170249 0x21da1cfc0ed0f45 0xa6414b82dd0b4a)) (q (w 0x22140d5897d01c2 0x17445343a19162 0x634280f50002 0x60202ecdbd03c5) (w 0x3d61ff8c65196a 0xffc0c0cbd91145 0xe8e07588c883c7 0x169c2d18505086d))))) (q (q (q (q (w 0xeae08380fd0696 0xeee14c86170b79 0x311415384351c5e 0x32d41dec021020e) (w 0x16e41b580b08783 0x6d21e2c0210b7a 0xd6417b86171b5e 0x1bdc2258297052a)) (q (w 0xf1e0108107054e 0x6d21e5c35906d9 0x41c07a43cd8762 0x3961ff80e481eb) (w 0x2d6a1e8c4491525 0x193c39e87830b1e 0x2e7431343db8d52 0x1b045ad85770b2e))) (q (q (w 0xf7e0cc88870e7a 0x31921f0cc5118c9 0x16fa1f1c34d007a 0xe6a1f2c35b06d2) (w 0x128c529439b9246 0x33404743e78e66 0xfae1ac844a87d3 0xfbe2b98c81001d)) (q (w 0x7ba1fcc35b0b7d 0xfe21fec3ff17b2 0x168c1024401854a 0xf861ff83e0840b) (w 0x6d21bbc1ab06ed 0x4244fe8295044a 0x6dc0eb440984b2 0x7e40ec41b78e12)))) (q (q (q (w 0x7aa0fcc299052e 0x250412b82990346 0x9ac15442578eee 0x2ec007426b85d2) (w 0x1df2207c06f00ee 0x22141098863029a 0x7f20a6c5b10eca 0x5f40bc800f1282)) (q (w 0x7e60fc81d682fb 0x7f614981fb03a5 0x84e176857b1605 0x32ec1238e2505c9) (w 0x10442b2845d0bc2 0x1cf439b8947190a 0xc4c35486af0d62 0x5ac49d82650622))) (q (q (w 0x91e15483f30a06 0x154c19082050839 0x15940b78512840b 0xbb62b28a8105cb) (w 0x172c1da87e318d5 0x58c0e843138a06 0x28d415e82c482c7 0x32a400742bd85f2)) (q (w 0xaf420388db00f2 0x187411585d31aaa 0x1f7c00283cf01ce 0x1ca405980ab0996) (w 0x643228084800b 0x6609b813b0256 0x2ae0b589290e8d 0x1df2162c25901b1))))))) (q (q (q (q (q (q (w 0x1dc432782610d56 0x5ec28f42f98b5a 0x1dc007417b8ada 0x41c17c406f80de) (w 0x270c04d42f98546 0x1c240ec82030786 0x200a04dc07b047a 0x73c09241d985f2)) (q (w 0x22cc18041cf8546 0x3c008843b049a 0x142c0e7810301fe 0x193c36585ab0ab6) (w 0x135a008c5b50ee2 0x2e460a8c5d105a 0x49404d806f004a 0x1dbc47482a304ae))) (q (q (w 0x38b4384409b8b6a 0x3fc037800f0052 0x44151809b0206 0x9462e882e8023) (w 0x135c7378822804b 0x1dc4327802502aa 0x1dbc474876711c2 0xd3c00885250b6a)) (q (w 0x72a008c1d90a4a 0x32c1c9402582f2 0x2052014c0bb0376 0x19c43d7809b93ea) (w 0x16d43b788e90ee2 0x93a081c83b1046 0x6ee0d281a90216 0x960d281c30049)))) (q (q (q (w 0xc8c2328a25028d 0x23a43b3888d10ae 0x208c40a85b50ede 0xa2008c83b0022) (w 0x460088803020e 0x712014c003105d 0x464a681030022 0x167c6728c350861)) (q (w 0xdc2081c6230c4a 0x1a8a0e1c5b508ca 0x5dc108823b00ba 0x193c36583010df2) (w 0x16d43b3888d0ee2 0x73e6ab8728838b 0x41c2d38d570529 0x201c0eccc450546))) (q (q (w 0xc41781cf0996 0x385a0e7c7750022 0x55c40182038546 0x241403780390f92) (w 0x16d43b8864f1102 0x73c0088003105e 0x8f66848728839f 0x8f414ac3490f65)) (q (w 0x73c2da87710d96 0xd243d342f98022 0x73e0e7800305f2 0x5d434087510569) (w 0x6c432d826503ea 0x223413187710c9e 0x1d9c72185b50ece 0x5d640a81cf0b6a))))) (q (q (q (q (w 0x1dc4365823d10ad 0x44001882f0b6a 0x200c0dd82668023 0x16d43b886cb10c2) (w 0x5d40e7c84f0f92 0x208c001882f0022 0x5d626581d88023 0xad4572803b117d)) (q (w 0x18943a485c30aee 0x84416e86630c46 0x7665d986f90efa 0x2e4062839b001d) (w 0x4473787c90546 0x1d9c47087710c9e 0x2534401883b0b6a 0x194c119869c83eb))) (q (q (w 0x93407480170c82 0x36f408b8b4b1732 0x193c33886cb0f5e 0x16d43b388e10ee2) (w 0x7d4008801786ba 0x194c119869a83eb 0x8ce5a580e9148e 0x200a002c62b0009)) (q (w 0x1dc4327888102ea 0x38f20bac1f50b6a 0x13bc05982bf08aa 0x440ba80168167) (w 0x54074806882eb 0x193c5cc8265176e 0x174432a85af0ee2 0x5d60ba882280d3)))) (q (q (q (w 0x7d66de8c3b0361 0x23a0bac1750051 0x23e03f82a3018a 0x7a20bac1751045) (w 0x2a3414980ef0346 0x69401287771282 0x215c401823d835e 0x178a17cc175056b)) (q (w 0x138c1d684d90952 0x20ec1b8c465182a 0x23a43b3888d11c2 0x213417c85ad0ede) (w 0xbe6001882f129a 0x44002823d0011 0x461368d548013 0x215a004c1750011))) (q (q (w 0xbe40ba8009039e 0x264118003105e 0x5d614881fb03a1 0x35240458b530c4d) (w 0x189a045c0a3014a 0x28c6a4808b09a2 0xa8c1bb81f88117 0x141c0d081ab020e)) (q (w 0x145a051c7af06be 0x253c5be822f02c6 0xc343068a250f3e 0x7b440a88450616) (w 0xa6412b806f05ba 0x238408382a313fa 0x1dbc474876710f2 0x6ac05187af0b6a)))))) (q (q (q (q (q (w 0x28e15c883b0012 0x1b2c338864f0fb9 0x240d585b50ee2 0x25043d289d0814b) (w 0x28ec07b850702f6 0x28a07bc1ab06be 0x28e01482b9014a 0x2112052c4291005)) (q (w 0x14442b417b9c86 0xb5400480f706be 0x41c151895480a3 0x3de0d584cb0f5e) (w 0x1442da817b0ecd 0x2e641198bb682f7 0x5ec40882771d3e 0x193c47080f71b7a))) (q (q (w 0x1dc43b386cb0ce2 0xb5400480510b6a 0x146001882f0146 0x30b410f892f0705) (w 0x5c1a5836700fe 0x5e014800900a2 0xad2028cd3b09fd 0x213c3e4407f802e)) (q (w 0x6ec00780d10147 0x200c0d281ab13fa 0x253403f80170012 0x3a5200bc8230052) (w 0x2894353877d05c2 0x23a440a8b490f3e 0x20ec03fc5b50ede 0x41c4c240d1802e)))) (q (q (q (w 0x1f40aa808a81ef 0xc043cb822f05ba 0x139c1e988910df2 0x1b2c2e980f70946) (w 0x16cc3b788e90ee2 0x17444af407d802e 0x36f45b782790d36 0x39bc3e4807d0f5e)) (q (w 0x1d9c338864f11c2 0x5c40185b30ee2 0x74417883b01a2 0x1f40e1885680fb) (w 0x1884371407d9076 0x5c2d887710d7e 0xccc1ef407d80fa 0x22e21984370b3e))) (q (q (w 0x15dc51089d7010d 0x21e265862b0b36 0x189c14d82290369 0x11c3cb404b8096) (w 0x55c662848f05fe 0x12c3e482dd1282 0x167c2d384050072 0x3554622810710ae)) (q (w 0x11e2658803010e 0x11c4c980e10115 0xd0a023c73d0996 0x12e3d788570166) (w 0x38940fa857d0a5d 0x11bc1428bcf0b2e 0x6c413183230ee6 0x193c13c804b0c92))))) (q (q (q (q (w 0x1d9c44688e10ee2 0x11c2d987650e7a 0x1d9436586bf11c2 0x5c2d987710ece) (w 0xc417884d00fa 0xb2c24285fc808f 0x6b41b183310f92 0xfc403c84a30706)) (q (w 0x2ff4184821f0756 0x174c1a58d0101fa 0x11c00b807f020e 0x2302025c8571076) (w 0x200c2d8877105ce 0x1df2025c0170096 0x193c382824d0ba2 0x38c07480590d96))) (q (q (w 0x16d45db8b990ee2 0x12e00b804b0f5e 0x12e02581c31075 0x215c06280390f91) (w 0x12c14384cb03ba 0x5ac51f4039808e 0x98c1328b310e16 0x193c3b381b104f2)) (q (w 0xe42da87af0ee2 0x5c025828710ae 0x64201cc029008e 0x200c0d381071a12) (w 0x16cc3b886cb0072 0x19c404d883a808f 0x16cc3b788e90ee2 0x7ac114829a8097)))) (q (q (q (w 0x82a03cc9411bf6 0x1f60de81830ada 0x2b5c42b81330d11 0x1fe41d84a30f3a) (w 0xadc03c810b04cd 0x8c411a807d0d36 0x2dbc34486f9045e 0x107c3d78131035e)) (q (w 0xe42e980171076 0x1ebc098804b00fe 0x1dbc474883b083e 0x16cc3b886cb0ce2) (w 0x215a03cc0170072 0x13a203ec83b06e2 0x32641fb80310e3a 0x27945db8b9908ce))) (q (q (w 0xd7403e80790f92 0x4c45c8850b0096 0x223447480470f5e 0x1d9c3b7867111c2) (w 0x107c42685b30ee2 0xe440180171076 0x1dc416e8bda8063 0x69c08385b50322)) (q (w 0x200c01882ab0f5e 0x5c41d841f0072 0x35ec5754031929a 0x37a400786f9045e) (w 0x132c38588150762 0x13ba023c0110f5e 0x213c40a88570dd6 0x19c402387c90e16))))))))) (q (q (q (q (q (q (q (q (w 0x443d785b30ee2 0x2dac1878350808f 0xc7a025c065061a 0x3c1c180e1143e) (w 0x87c1d88de915a2 0x12c40a834b1b66 0x1dbc33888e10dca 0x21142da87710ece)) (q (w 0x11c143802b10ae 0x1ebc265801709ba 0xae401c80310022 0xa72008c8230052) (w 0xe4461d4017820e 0x119429c8d3716ea 0x2cf43204029911a 0xe617083248063))) (q (q (w 0x33843ce80810591 0x3c039836e808f 0x30c24182d11246 0xc6c1ff80d7083a) (w 0x37c43d7404b8706 0x3d203cc01100e7 0x1e415c407d8546 0x446ab807c80f3)) (q (w 0x1c7a03fc2b90f5e 0x2edc5cc80e900b6 0x1dc432786cb049a 0xd2411e405b8b6a) (w 0x762040c07f0572 0x1dc432786cb02ee 0x1d9439e8767111a 0x28cc3e483a90b6a)))) (q (q (q (w 0x205442b832d144a 0x16ac0408635109a 0x1dc436582750022 0x1dbc4748767111a) (w 0x16a040c2b90b6a 0x1dc4338811d044e 0x8f442688150b6a 0x1dbc47484a309ce)) (q (w 0x7141d3405b8b6a 0x36a402d88571656 0x4404084a309ce 0xae42da876f11d2) (w 0x1e6a03fc83b00fe 0x1d9c3d487b305b2 0x2a3406985b5176e 0x11c5328df101c2))) (q (q (w 0x2f449140818022 0xffc08380cd086a 0x22e06981e2810f 0x1ea43d98c470f36) (w 0x26403483008137 0x23a4273824d023a 0x1dbc36586710c9e 0x26c1ae85b50ee2)) (q (w 0x12c04084a3010e 0xa3c2d586351222 0x4415c807f008e 0x263c01c404b9076) (w 0x1cc1a3880280d3 0x7bc00885b50ece 0x441ff804b0fce 0x443ff80e1176e))))) (q (q (q (q (w 0x2edc3d940738096 0x1cc0d587dc80ff 0x1dc432786710d96 0x1e615c80790b6a) (w 0x6ec4fe80d7001d 0x20615c81ab034a 0x1ce008807300f2 0x1e606980c11245)) (q (w 0x7ba043c94d100d 0x1c2c3d740998376 0x446f888150137 0x1fa059c2b900e6) (w 0x37c40238a6501c2 0x1fe05980110572 0x5dc180823100d1 0x22344748815060a))) (q (q (w 0x1d9c3b786cb0c9e 0x1fc03985b50ee2 0x10c403c82f080d3 0x1fc00883ff00d2) (w 0x26b43e240699076 0x7ba03fc8a900e7 0x1a400883ff199e 0x1a404e80b280d3)) (q (w 0x6ac14c40698022 0x1f6151810700fa 0x274c54682c50535 0x12c0d58c95106e) (w 0xffc24980fb00fa 0x133c1c184cb0022 0x215c1ae806909a2 0x26415c407d8572)))) (q (q (q (w 0xc9203ec01100fa 0x193c44688e902ee 0x1dbc17582e10d96 0x16d43be87710ece) (w 0x13442678383070a 0x132c41d806900fa 0x204025407d80d2 0x44034807d0996)) (q (w 0x1f2422d815e80fb 0x139c27183d50192 0x133c1c183850946 0x193c365806909a2) (w 0x16d43b788e90ee2 0x20603e809b0022 0x4404086f30135 0x1a4265883b00fa))) (q (q (w 0x1ecc67087a280fb 0x1a82035c3ff00d6 0x1df417580818cc6 0x2ecc0bb8e6d0df2) (w 0x22343b8864f0d96 0x1dbc474832d0ece 0x1154035809b8b6a 0x1dbc47484e309ce)) (q (w 0x128c008804b0b6a 0x133c1c183850996 0x1ae03e806909a2 0xb843b383890e59) (w 0x1df437c85af05d6 0x21c07e88510a06 0x3384038884902d6 0xe0c1c283ff102a)))))) (q (q (q (q (q (w 0x1f403484d1099e 0x311c3de40878022 0x1f403484a30192 0x1ca059c0870022) (w 0x1c404384a3188e 0x4403480b30192 0xab2035c06b0f5e 0xea40f7892305a2)) (q (w 0x338418d80c3083a 0x1bcc3d1807381ae 0x132c00883ff00d6 0x1a426884cf0706) (w 0x96414d406b80fa 0x32540d58a8d0542 0x26c40c805b01f6 0x138c27387f708aa))) (q (q (w 0x1dbc36588e910c2 0x128c1ff85b50ee2 0x13442678383070a 0x1f4034806b0022) (w 0x3845df804a80b7 0x1a4265806b176e 0x2052025c05b0022 0x1fc14a405b80fa)) (q (w 0x2edc070843500f2 0x23a427184551a1e 0x128c1ff85b50ede 0x16c670806b0222) (w 0x134426783830096 0x16a025c01100d2 0x441ff804b00e6 0x134426783830996)))) (q (q (q (w 0x132c41d404b80d2 0x2162025c04b00d2 0x75202dc5b50792 0x27c2034c4a707b2) (w 0x23a44fa406b848a 0x1ce36386c90c6e 0x215452182a50b79 0x9d46e4880308ca)) (q (w 0x1ebc0588d1480fb 0x372442c407f8852 0x200c42a807f010f 0x15e4681407d80fa) (w 0x2e5a03fc4b107aa 0x1cac3a3878f179a 0x1cfc39b83128137 0x98459886af0dbe))) (q (q (w 0x1f441140b3861a 0x1e740e0833a80fb 0x177c42c8a430ba6 0x3724060ca2307fe) (w 0x33622a885500fa 0x1e7410d85710459 0x22f406f80370c52 0x142405740378042)) (q (w 0x338468780af8706 0x9a406c83e1196a 0x282a068c3ff04aa 0x3441e580b107f2) (w 0x288c63b8c95006e 0x2154010807d07fe 0x1f626e8455019a 0x1bc2066c0c90f61))))) (q (q (q (q (w 0x289451c8bdf01c6 0x1b1c364863711d2 0x130440240d18602 0x34c03c8c65151a) (w 0xa9454683ba80f3 0x325442c880301c7 0x274c66b8a2307fe 0x3a62608dc907fe)) (q (w 0x2a3407181a907c1 0x372426087cf0f76 0xffc64a80e90042 0x1e7431840e39446) (w 0x3a61ad85b90636 0x31dc074846d01c5 0x215c26e84551446 0x3a6232882281c7))) (q (q (w 0x38e03e885501c6 0x215a07ac3590b75 0x237203ec07d01c6 0x12cc33886fb1722) (w 0xe448f872b07aa 0xe606882e105d6 0x251407082410eed 0x7b411a816514da)) (q (w 0x34417388050072 0x205c46281110366 0x20943e58079019a 0x1fd40b2803880f3) (w 0x21cc43a403980ca 0x267440880cd82d6 0x204c40d815d09a2 0xc1c0108dc90072)))) (q (q (q (w 0x202a068ca2318ee 0x116403c80d10072 0x1f4232846d08d2 0x604404403988aa) (w 0xffc6e484c10f9e 0x31dc64a831b0f3a 0x11b435683ff1446 0x1eb201cc03908aa)) (q (w 0x1f12068c7c70192 0x1ed2071c7ab0192 0xc9c3ce8dc90566 0xc1c06880cd01c6) (w 0x208c0108a2318ee 0x11a422c80790072 0x1f422a846508da 0x1e616981888073))) (q (q (w 0x37c31481c10f39 0x8442640d18ba6 0x208a07bc85501c7 0x115442b8dc90182) (w 0x115401b80868183 0x215401c80c110ae 0xf1c2d383c08183 0x276a07dcd21020e)) (q (w 0x3442b0884502d6 0x115442b8859117a 0x30423387c91b92 0x3dc42a803900fa) (w 0x2164251814e8073 0x1f6511883b0996 0x13d430e825106a9 0x30631680a10996))))))) (q (q (q (q (q (q (w 0xe422a807d1045 0x34601c883a80fb 0x273c4f9819b0e3d 0x19b40b281691262) (w 0x83400f821d0cd2 0x2bac17e80a7102a 0x7e31780b50f2e 0x17c00f840b1089)) (q (w 0x2d457587970f5e 0x1e4584401f8c5e 0x15ac0e0839719ce 0x34ec1c183c5018a) (w 0x7c0ab884b0ec6 0x17e31786731882 0xa9403cc0a50f5d 0x310402f80b1014f))) (q (q (w 0x8422a884d01a2 0x84006840880bf 0x25fc0328be0801b 0x8406040c5902a) (w 0x43207bc8590183 0x1b14458893114ee 0x9c4bf806b0d86 0x84426802785de)) (q (w 0x215c23780d101ee 0x17e22a807d00be 0x32d4687831b015d 0x9a412a80d907c2) (w 0x841ff8c77192a 0x2a74297406b9046 0x9846de85971c4a 0x19a433389310e7a)))) (q (q (q (w 0x1fd408e816502d2 0x28c4642407d80ca 0x19a411a873716de 0x3a64489890d0d5e) (w 0x205417e884502d6 0x117c23882ef00fa 0x8442687af0f92 0x115442b803710b2)) (q (w 0x2ca01bc1731076 0x205422f84710486 0x21343e48803108a 0x1b34152835906b6) (w 0x20ec01088571882 0x9c3e74037806e 0xdc239846f0f8e 0x1154035883b0182))) (q (q (w 0x9e02f80210072 0xc1c4ce80cd1089 0x288c63b84c9098a 0x20ec010884d1046) (w 0x13c40378c54806f 0x288c2de80bd12f2 0x20ec01b80b11046 0x35d44e48802806f)) (q (w 0x1f60b9885680d7 0x84426883b00d6 0x35d4160880880d7 0x1f3c429847310ae) (w 0x20ec060802100d6 0x310403e406b88aa 0xdc41d806b0162 0xe422a805f004e))))) (q (q (q (q (w 0x3a442b402790aa 0xf544688e40806f 0x131426480d48073 0x1ae261891e80bf) (w 0x1cac271808909d1 0x19bc338888d0d92 0x283c6c0407d8cd2 0x349a044c93111c2)) (q (w 0x21d42818a9d0036 0xcec0738a60815f 0x2f605e806e8167 0x982068c3d506c9) (w 0x1e0c327898b0d56 0x4a408640d595f2 0x49c05740e785de 0x4ec0fb812b0252))) (q (q (w 0x1cdc48b8c85026e 0x1abc35883110e7a 0x5ac13280cd0d52 0x49405c806e815f) (w 0x2db418580288173 0xc0453886c5033a 0x1a2014c24305ce 0x21ac08e83d50c72)) (q (w 0x1e613a807880d3 0x2fec1c282cb0939 0x15842b483531a82 0x95c3a685cb03ca) (w 0x5bc0708a470e6e 0x23d45948703002a 0x21141868c830516 0x1e440182a501ea)))) (q (q (q (w 0x24442e985df1046 0x56010884d0c52 0x1e641180650561 0x2ca074c3590b71) (w 0x3a400a85d307fe 0x137442a80270c52 0x1142714015810e 0x29e408b872301c2)) (q (w 0x5442b8a6300fa 0x39200ac7af004e 0x1a404140458c52 0x1a642c83ff00ca) (w 0x1a4022c15d0089 0x2112034c0790042 0x1a60328069152e 0x215c032807d0239))) (q (q (w 0x9c00a87af00d2 0x310200ac81510aa 0xaf2034c83b014e 0x174c39487df0456) (w 0x54034885480fb 0x215c49c885880d3 0xa94005808c8107 0x20c41d8c430ffe)) (q (w 0x1a400a8855004e 0x9c32488228017 0x2e005806910ae 0x3884244805f132d) (w 0x9c041805f9076 0x1b340414069802a 0x9c034836b1076 0x2154010800b002a)))))) (q (q (q (q (q (w 0x1ebc013800b00f2 0x5441d4069902a 0x16f419481b8802b 0x84265862d0206) (w 0x21540058069002a 0x56043883a8017 0xffc0838cc30779 0xa4426406989a6)) (q (w 0x19d400c40298042 0xa2c0c382890033 0x80c0aa80b70f92 0x35bc3cb80291006) (w 0x34dc36f872301a2 0x215c4118845061a 0xf2c0108069109a 0x2c468a810100de))) (q (q (w 0x215401380151076 0x39c09b40298016 0x200c10181570f92 0x22c439a8c1914de) (w 0x1e0c3bc877f0cea 0x171428185e705da 0x844268859108a 0x215c080806f0796)) (q (w 0xa462180b11882 0x2c42a80b1004e 0x27244264029902a 0x215442c80290042) (w 0x35d449c885680d3 0x216400a80691006 0x1a642a800b004e 0x112a03cc2c11099)))) (q (q (q (w 0x20e01080fb06d6 0x20c401802100f1 0xa442a800b00d2 0xa653c85008017) (w 0x2c3d784010149 0x126c398406990aa 0xc842a9848313a6 0xa442b40799a1e)) (q (w 0x7a014c83b05fa 0x213405787c90922 0x7e04e88230042 0x5ac00f83a510ad) (w 0x9c41d8029108a 0x21c42a800b00d2 0xe8c424401f90b2 0xa6010880710a2))) (q (q (w 0x18b4033814301b9 0x1645d1408d8182 0x198c08984e50cb2 0xe1c44881490296) (w 0x1b140b88963026e 0x1f24337891711d2 0x1e442b864714f2 0x298c49a862909ba)) (q (w 0xb1a03cc9350c52 0x211446f82cd0156 0x84014884d1006 0xa603c81b91a2a) (w 0x258c024801b0109 0x3344b989170b26 0x1b14448816b0c8e 0x22c3e4401b92ba))))) (q (q (q (q (w 0xc0433186590036 0x2114166895d0d8a 0x840238857109a 0x22d414684368037) (w 0x2e52042c34509a2 0x14c4a384e1075e 0xcbc35887230e7e 0x5ac13280890fea)) (q (w 0x213442288230a06 0x345404286b30946 0xa400d80210c52 0xa400d8a6300f2) (w 0x274046401b80f2 0x7c3d7801b1076 0x2154005802700d2 0x7e05883f88037))) (q (q (w 0x348442682c11005 0x2c00d801f0042 0x35442b402990aa 0x200c08382a71aea) (w 0x20ec04e8823133e 0x38c42c88451b92 0x2154005801b003e 0x208a029c029004e)) (q (w 0x140c0238a0d015a 0x172434540478486 0x25744b885650e7e 0x90c39d804710ae) (w 0xeda023c01f02d6 0x241c39b892b075e 0x1abc2e385c9060a 0x25cc36287230e7e)))) (q (q (q (w 0x345442b895d04ca 0x5ac0238803054e 0x2ba200fc503003e 0x19c1aa81210b3e) (w 0x132c3168c4300ae 0x7c41d809d000a 0xa402980e3108a 0x2154013800b0036)) (q (w 0x295c4508a44800b 0x2832005c4af01da 0x2a4345401b87b6 0x1aa439f85650846) (w 0x257439d85030036 0x264a00dc199141a 0xe8200fc68b17e6 0xa7c4ef40278546))) (q (q (w 0x3fc037402988da 0x14e0768442808f 0x20bc010884d0f5e 0x24b202bc00510aa) (w 0x15c3d184af073e 0x20ba02bc005105e 0x1bdc033c0050fa2 0x215400a862900ae)) (q (w 0x1441740159076 0x2b2c257802880af 0x1402b884d10ae 0x1f2400a88550042) (w 0x109c40140159076 0xd6c23f402990b2 0xb7c11a868a80d3 0x3e446f82c30e8e)))))))) (q (q (q (q (q (q (w 0x21345208935108a 0x215403480210486 0xa600a80291006 0x290449a800b1089) (w 0x2e42a80870802 0x21c0058a410ddd 0x54014827510aa 0x18c42c400b80ae)) (q (w 0x18e3f588028053 0x21541ad836d0f5d 0xb3400f406980c6 0x66453882df0036) (w 0x211403881848037 0x200c3d782430036 0x140318069109a 0x2c23685df002a))) (q (q (w 0x6e42a802100ae 0x7c400984ab0719 0x138c5098963012e 0x1c8c48b8305023a) (w 0xb6432386c50cd2 0x122009c46d06ba 0xf7432e838b0b26 0x198c27286f5075e)) (q (w 0x1cfc1808891095e 0xb344ae86c50e46 0x2114281840102d6 0x4c42687af1a42) (w 0x541ae88550042 0x6c005846d00ae 0x2132005c83b0f92 0x205442a802100a6)))) (q (q (q (w 0xfa2009c005105e 0x1f4200ac15b00f6 0x6e42a88571aea 0x20ba00fc6970f01) (w 0x7a024c0051642 0x14e153801f89ba 0x1ebc00d80491006 0x21540028013105e)) (q (w 0x33c02840138016 0x16e40dc85530246 0x6e31784891882 0x5142018dff01b1) (w 0xc1c27a82691a32 0x6c0668d3b1aea 0x154c1ad8845019e 0x213441184890b72))) (q (q (w 0x215c417801d0c5e 0x21540098021000a 0xb5c42c401b8016 0x4c2008066803b) (w 0x6e42df404990aa 0xb1a028c55305f6 0xfec2b28e0b0e8e 0x200c422873b145e)) (q (w 0x21540108051109a 0x12400d80130016 0x36c1e8884480a3 0x200c41187eb0f5e) (w 0x14028884d105e 0x12442a80130042 0x15e34b885880a3 0x174408986d10629))))) (q (q (q (q (w 0x158c1ae830101da 0x19bc36282e50a26 0x1abc35889310e6e 0x140c0b58e99019a) (w 0x15c3168935108a 0x213420680530f5e 0x91c42240538042 0x208c00e862d126a)) (q (w 0x144426882f00a6 0x14009801b0092 0x2e00588550042 0x1f22009c35b0b71) (w 0x34c102400b8016 0x37c251892c8037 0x12b4496401d90b2 0x208c42b8497003a))) (q (q (w 0x2154417800b0552 0x20bc076883b000a 0x3243d7401d800a 0x2c411801d0093) (w 0x76002882f0552 0x3a409e81410a9d 0x2922009c62f0026 0x186431981411aee)) (q (w 0x3a1a028c62f0922 0x2954346879715d6 0x21141b5816b1226 0x8400986cd00a2) (w 0x215442b862f0016 0x20bc1548823003a 0x1244114013800a 0x1441782a90026)))) (q (q (q (w 0x12bc41740138016 0x3b4496401d800a 0x20ec002882f003a 0x65200ec00b0092) (w 0x3a43cb884500c2 0x200442c862d0046 0x84426848b01e6 0x14606487af102a)) (q (w 0x14440182a5003d 0x2c00e8005105e 0x21ea00fc01310aa 0x18b4076866b19b6) (w 0x12403280570916 0x4c5658815003e 0x84426800b003a 0x7e002882f10aa))) (q (q (w 0x10040648ccd107d 0x3b450c405186b6 0x216431680230f2e 0x19a4024848b0d2e) (w 0x14400d88451226 0x74245882f003e 0x4c0058855000a 0x177c531883a8037)) (q (w 0x144200ec01b0026 0x5640118dbf15ba 0x4c0028206803f 0x390c08f88208027) (w 0x3d44228503061a 0x20543c28803054a 0x208c010884d1596 0x18b4002882f0036)))))) (q (q (q (w 0x7442a801310b2 0x128c56a8d8a8047 0xd6c2e08317054a 0x20bc00d88230046) (w 0x2164316800b000a 0x8e00e88550026 0x211449a88991029 0x21643168023048e)) (q (w 0x6c411801d0026 0x20bc42a8021109a 0xfac4014023800a 0x2134157826b108a) (w 0xb6a024c7af0042 0x2054047880305d2 0x2c405c80e10092 0xabc42240498f5e))) (w 0x216402683cb102a 0x2c405c80e10092 0x1ebc0ab8021109a 0x93)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65969876607802233397861450271364128809),(1,8120885333),(2,14429388853),(3,216055242866692),(4,1148544363044741160),(5,10469965877),(6,9187446923794593243177),(8,17114497145),(9,8523808821),(10,68009936495061238365167656),(11,968378385771470900),(12,1072089020644276048825069838352),(13,14295171125),(14,15033368629),(15,9445881507353959047313),(16,2040039),(17,8053497881),(18,1139511322648936488),(19,1022608294668004303447496777768),(20,139650191564892),(21,127008962437172),(22,436899197472710678),(23,139102516093015),(24,14943123737838648082436),(26,9961593105865477586959),(27,138552692973661),(28,38387896242242555669504073),(29,21460573363691889757585447),(32,8560248631284561641524),(33,572010484359159833),(34,631425893781149068024016969928),(35,824242854582886440),(36,616562147434142198836022804504),(37,17114521721),(38,9408960997607634895005),(39,5192928284126414216180811918114972),(42,1842126184121819161),(45,2080889),(46,1770083981904429100),(47,1139536614236266592),(53,38386900059504232909619244),(54,574471886228703599404045074567),(55,84122438541352),(56,125908377215129),(57,1445708812404727833),(58,62871559003799854209179781),(59,84121834528808),(62,77380661434349924204077238),(63,4685936918815461417022),(64,2324510454960865214480),(65,77078208447365200573833257),(72,4422080338314117699579800034803847),(73,9335083949321189236886),(74,436899747228983378),(76,968391030154362920),(77,1945624864925425743),(78,123709488275657),(79,79168998285337),(80,140204444491995),(81,85770296565845),(90,9445746396616157536401),(91,4612140935321771155529),(93,10268860468),(94,117108257136680),(95,10537295924),(97,14295392308),(98,109959685939225),(99,10537345076),(101,10268745780),(107,14295277620),(116,140754200338472),(119,846777896961876020),(120,3800452665380647936007),(122,1153058409173942312),(125,9408960999807597863065),(128,1121514518138265747),(135,9187442423493500796980),(138,139104865656919),(140,1022627332297918447693813170216),(141,1148557009911996468),(150,563003285842878534),(151,14362312789),(152,8412152194057900466201),(154,17115798362060730315556576779221401625),(159,1585320400987480137),(163,13909408034862911930446),(166,544992185599803465),(168,15385039471619370270793),(175,11807303365342601510965),(177,6789194543928124440613),(179,886453927976544622506294968343),(182,68725987065947),(186,472950223541218124266982146088),(187,114859760166774358537576493),(188,95118829191208),(190,77078208303230768560635944),(191,125905154768936),(195,237502900961365),(197,140202833797267),(198,1026915284114505769),(201,12685090868),(203,101715093651496),(207,4685936918815998140441),(209,100617059360808),(210,101717106917416),(211,101717107744820),(212,100616522227752),(213,127005875298344),(215,12282388532),(219,574473698252265853157117050920),(221,968374534258720808),(222,139100905775156),(223,136904567095336),(227,69827377963116),(228,136901614051380),(229,846777897297674292),(230,1121499673590530100),(232,6789194543930004275240),(233,8560118009300832780328),(234,11806488213810047451177),(235,8560118003803140194344),(237,1261091464386519081),(239,1031427681042202664),(240,103915527053364),(244,139100905914420),(247,14295285812),(249,14020966716627682312237),(253,12819341489),(254,574461306762619314506298589224),(255,38386973859997372802899993),(256,968374536943902772),(260,162184005533772),(263,66527366266927),(265,1720444885033345071),(266,567654128889528428613198018008348772122668),(268,140754199715892),(272,812186592452325406393152118854),(273,76473819184913245789143092),(287,97318457409577),(295,828762947891413044),(297,140754199961652),(301,1148554809278128180),(302,1148554809277882420),(307,10537189428),(310,109413689139252),(311,136904768413748),(312,3800421132487614603289),(313,7933005276386017091636),(317,8302034753246343700625),(319,4726370945686250496046484801396886),(320,886458768070675109866157563942),(325,3800484193329771782180),(337,101717107744808),(340,8322211925),(349,14906410395327604817961),(351,1013428127752904905),(359,7748194938311834949742509013975084),(378,4686036011201268883526),(382,1139547610292166857),(385,1148554809546907849),(395,9408960997609044517021),(396,13208364209366274596947),(398,391859900516638745),(401,208915598630997),(405,1135023664799686749),(410,3726679202636424093713),(411,3800466178930859647044),(415,572025880273862750),(420,8120606745),(423,1139528365683712054),(427,53332622893141),(428,136904835899432),(432,128108474212392),(436,136901613223976),(437,1049465172316979241),(442,77380661366775036320866470),(444,3959873558),(445,224306412503116),(447,7932924208294592192552),(451,21475205161),(455,1711436586065436741),(460,572010485164466201),(462,37782916823603375633932317),(467,14294614044),(468,14295474228),(473,1720444885033148487),(484,3088511),(485,136904566841384),(486,569519521387268814209994252329),(497,968391031363018887),(498,136902686965800),(499,933471774069917913164477177894),(500,7859141738347757772936),(503,64987621946024667106132100),(506,31133049917338539434254358),(508,136902688047144),(510,968391031363395636),(512,136902688038952),(519,84121833865256),(542,69827377766485),(548,16711622809),(549,136904768413849),(550,9371954913972309246102),(555,572025878461530160),(572,1445725305884565583),(588,279245718563242001),(617,1490997),(618,1148557009912176828),(620,14021056788617746849869),(621,1010267283535762680291636420684),(648,123709890871453),(653,136904298659964),(657,14647975850252555198482),(660,4612122914325386305561),(665,4686036011202611175479),(695,572025880273797182),(697,7342632904285098229892),(720,77077802650515278864507046),(742,69825297104955),(743,227055661408311),(744,26575626284),(767,1135030266232430748),(772,69827176415294),(777,9408979025202096079020),(780,9335174023513430991036),(795,3449113),(805,31133308234815862091358230),(807,3547445),(815,3350799),(816,15384953880132746133523),(823,3514649),(824,3547417),(826,3547421),(828,3547423),(831,1441253048110694550),(834,3252519),(840,1771072099553237975057),(842,3547433),(843,8523849815),(845,217707194990636),(847,224854020571180),(850,3350833),(851,222657145061452),(863,3547447),(869,3547457),(870,139104932921569),(871,141304358772860),(876,1139537163924217958),(878,1396185707164516377),(882,3514697),(889,14295441460),(891,140754199961753),(892,991280),(895,170427993604121),(898,218254266122244),(901,66525352763417),(904,1589821251701121029),(909,28253036566),(924,2924897),(926,3383655),(928,38388006954235494054682697),(929,3481959),(938,175930383654953),(942,136904298659966),(950,1837521980522930254),(957,210015244730455),(958,991294),(960,136901546721376),(963,1040505),(974,140202699579596),(975,1585320400853246025),(1002,1540282205959020614),(1020,69827176546359),(1063,68727597604893),(1072,2621495),(1076,436900846270357512),(1079,1787969185918369801),(1080,1720444885033271351),(1084,3416421),(1085,3468379737509561810952),(1086,3800466176181677662233),(1090,3383639),(1092,2547993),(1093,51682885181459),(1094,3416445),(1112,3383679),(1115,136904768167988),(1117,114860570999345522087223366),(1127,572010485097603134),(1129,1031448024424554697),(1131,140204713124072),(1136,3416405),(1139,1265581320789745743),(1140,3514721),(1148,9298203974172413665476),(1157,2629943),(1159,1860020734655873062),(1161,229254952820777),(1162,1116976828281159732),(1165,10268344372),(1166,66526963794007),(1167,3320765255823988736044),(1178,140754200338633),(1180,8523849820),(1184,140200551833772),(1185,1878070871991296045),(1188,1148557009912398008),(1189,9445881522747390509238),(1190,991287),(1193,1720444883154198590),(1197,69827377668125),(1202,100615582834820),(1203,2547767),(1213,69825297047590),(1215,2621567),(1216,1396185707164614694),(1217,3375166),(1220,136347965382681),(1223,1585335794821341257),(1234,4686035998007800291353),(1246,175930383720496),(1251,69827176439900),(1260,226505905651804),(1269,30239120105480),(1271,571987391796158472),(1275,68727664902206),(1276,119696643221686665119080477),(1277,8377269068684285226894576910385174),(1278,968375087236694163),(1281,84628128138279867224875033),(1285,76775202269755489650253956),(1288,136901614297140),(1290,193522570109020),(1293,17047216301),(1294,1585320401457242185),(1297,122060556394709),(1300,16979533911),(1301,21476286526),(1307,117106310848599),(1308,217709342736460),(1312,141304358969468),(1313,141303955308668),(1314,18791194649),(1319,11437445230550092947481),(1320,3854113441943198152676959230550089),(1326,1261038134985170951),(1327,8322490455),(1331,1144030862041358423),(1338,855785096552194183),(1345,314474553005990655443782287404),(1350,118209782145156),(1351,3800421130838347161625),(1353,136904567234744),(1364,1265570875697807428),(1372,4464575988282216226838),(1376,572025880273731646),(1380,11474091009171993600017),(1381,117661166788679),(1383,572004986129686536),(1386,12214525975),(1387,1585335794821480533),(1397,9664077865),(1399,828762948696850495),(1403,572025877991931926),(1406,1585320400316342301),(1411,8523817008),(1415,222657480679500),(1424,5838921781),(1431,229254349103172),(1439,3579051190356531191833),(1442,1585336894333083677),(1443,1585336894333083733),(1444,193520556793941),(1451,414377899123466265),(1454,13208332683067693391913),(1455,563003283426484249),(1465,1585335794821406800),(1466,208915598639163),(1467,1720444884831576111),(1469,3320778767723590647824),(1476,13909417045359224873001),(1487,1603340847884836932),(1491,4575283473772683313201),(1497,2621499),(1499,8120377366),(1501,21475876923),(1502,1711543788650594349),(1505,53332622934064),(1514,222105241526313),(1516,968389382095954055),(1522,13208332683068297371689),(1523,108207052178234428346875942),(1527,34087612129297),(1528,8191322758107861549202),(1530,563017030140674077),(1531,1824027674583752780),(1534,1040453574143320214),(1537,8560257638483815964807),(1542,3800308532600855928854),(1548,13134644785966536564809),(1559,68727597662291),(1565,4021840609816753848364),(1566,828762947890700311),(1568,139104932864184),(1569,140204444491960),(1580,4612122919274464075798),(1592,33249260510085932839911446),(1595,120960709206212),(1604,572025880273862718),(1610,120960574963845),(1611,572025877857493021),(1616,572025877857550365),(1638,140204444549345),(1647,1950128461331185702),(1653,8449622213886123122823),(1674,140204713124024),(1693,123709689569481),(1697,999917328065290393),(1704,31133566520765789206003734),(1727,1126026365982359730),(1744,15385147574503101579341),(1748,109957673000977),(1757,8120885273),(1761,193520556818509),(1801,103367843486942513972305945),(1805,4686017981958345646118),(1808,1139534415213011077),(1809,124826276812127629019258942),(1828,13134536697925339521029),(1838,222109872152620),(1856,1711436586065633325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x200c1218ad507e9 0x18b402688150dee 0x55c024801310b2 0x20bc41180230f5e) (w 0x2c00d801d109a 0x1642a8021000a 0x12005c4a502d9 0x1b6442840138f0e)) (q (w 0x7651b882e8037 0xce400289fb1571 0x14b401d852e8047 0x1260d182928077) (w 0x24a026c3490009 0x2102028ce21151a 0x27e2029c82b0096 0xd3c403405790de))) (q (q (w 0x2fdc50e86a680c3 0x136a031cafd168a 0xc61d82211176 0x1cf44428767111a) (w 0x16cc3b786e50eca 0x1a7c36a8339000a 0x1a6025885880cf 0x140098079905e)) (q (w 0x205404e882280f7 0x2034025881a810b 0x1f3c02587c0810f 0x22e00888288113) (w 0x2361c78563173d 0x58a026c04d0f5d 0x90412c825f00de 0x8bc16e864f0526)))) (q (q (q (w 0x16bc37c877d0ee2 0x13440182a30356 0x1be03d8b21000a 0x23e02680bd0249) (w 0x12049c06f1099 0x14cc42b409780f2 0x25e5908096814b 0x1341f48047011d)) (q (w 0x5dc23a8066808f 0x5345d98211185e 0x193c36586f90602 0x16bc3b3888d0ee2) (w 0x160418c4067800a 0x464002814d097e 0x83c02e86830ea6 0x193c365833902ee))) (q (q (w 0x22343b2873d0ee2 0x205400285af0ece 0x82202ec0970126 0x4646e187d5027e) (w 0x221419c84af123a 0x16cc3b788e90eca 0x59c011408f800a 0x16542e886cf0d0a)) (q (w 0xc040a6823705ba 0x20ec00a87990df2 0x1d94365873d011e 0xa8c19c85b30ee2) (w 0x6c030885f1032 0x25c037804d00ba 0x200a00dc005005e 0x11a40af4023812e))))) (q (q (q (q (w 0x1dc432786cb028e 0x139c1eb808080bb 0x5dc108805d0956 0x193c44688e90602) (w 0x1dc43b3876f0d96 0x142d8800b0df2 0xdd427885a08017 0x160419e8531031e)) (q (w 0xec34f85770eb2 0x21645d982370a06 0x1b2c39e8797108a 0x1dc43b282dd0422) (w 0x25c2d7877d0df2 0x54049804700e2 0x6c005883b0546 0x2e0268023000a))) (q (q (w 0x215a00aca370009 0x1e4002802f0016 0x20bc00a8697000a 0x2c0048a668017) (w 0x208a004c00500de 0x1e1c004400b8552 0x14034882f000a 0x28dc03d40098026)) (q (w 0x1c440a4013800a 0x1f24064804c802b 0x244c00a88448037 0x1400485af0ece) (w 0xe542f54015809a 0x2c3c0a584750272 0x8d45ea869b0002 0x1df437c82e105d6)))) (q (q (q (w 0x1a54269827500ce 0x1d9444287710cea 0x223400d8913002a 0x1ec00485af0ece) (w 0xc4118013000a 0x16d2000c00500f6 0x16174819907ce 0x30f2004c0010de5)) (q (w 0x7bc1808bb70352 0x16d43b886cb034a 0x5600487ae8027 0x200c00dc0010131) (w 0x30f45db4023929a 0x77c0f481a30efa 0x8c4a68061034a 0x8e0008857002a))) (q (q (w 0xffc0f78bd91005 0xf24043403b8002 0x253401d85b5005e 0x39743be403b90ae) (w 0x1dbc4748063070e 0xe9c2da87710d96 0x215c01780790002 0x20ea011c0230076)) (q (w 0x8c4a6880300a2 0x6fa00ec01d10ae 0x27ba011c00106d2 0xf8c1b9402f80ca) (w 0xc840f7834d0aa6 0x341f7403b8002 0x1360118854808f 0x840224051803a)))))) (q (q (q (q (q (w 0x2bf40ea40458076 0x1b24395809b168a 0x215202ec66f0ce2 0xec40a401d803a) (w 0x213402e811c80c3 0x18403287c910b2 0x401080450752 0x215c00a801d00be)) (q (w 0x64c30c404580a2 0xf92028c0011882 0x8940fe405d8002 0x6bc0ef810f03d2) (w 0x41ac836902fe 0x203c0cf87f680bf 0x15a030c0211026 0x3cc442887b0e42))) (q (q (w 0x222c19c88031c26 0x20ec3e4884d095a 0xea402e805f00c2 0x20bc00a80210012) (w 0x215c00e8051008a 0x9bc40140578002 0x2052030c001033e 0x8442680610aa6)) (q (w 0x2132030c0511076 0x19e010806390fa 0x5402b80611076 0x740288045105e) (w 0x235c42c405790ae 0x2162030c8150aa6 0x9c41b483591292 0x17c40440698002)))) (q (q (q (w 0x41b483591292 0x184004806910fa 0x20bc42b801500ae 0x3d202fc01d008a) (w 0x46c3fe827106d2 0x14402f88410c52 0x215c00a805700c2 0x400e8045105e)) (q (w 0x7600e8021109a 0x20ba022c94d10a9 0x259c37f4051810a 0x17e00080c280af) (w 0xea2030c0451005 0x7ec53a40698002 0x6a40d281d303ae 0x4009406f8002))) (q (q (w 0x20541fe882e8027 0x184009870b0002 0x215400a8dbb002a 0x1940cc89ea80f7) (w 0x213440188150103 0x1ec01d80230042 0x216011807a8077 0xee00a803b105d)) (q (w 0x34ea038c0710f5d 0xc842a9804111a6 0xea043c00100f6 0x192a047c01d0d2e) (w 0x1c440a8ad5095e 0x1e02038c03b010a 0x1ebc000807b0392 0x84426808f00e2))))) (q (q (q (q (w 0xccc036407180f6 0x2a3c1d4800f0bfe 0x23e42d180d7083a 0x154c02080870186) (w 0x1ec00e85df0642 0x1c413888150002 0x8442680850076 0x1ea00ec80300f6)) (q (w 0x1bc007403b9526 0x35c0bf81df00be 0x10603d83590002 0x450881af008d) (w 0x35c020882f008f 0x17e000801d00f6 0x8440a80630f5d 0x284401d805f0082))) (q (q (w 0x400e807b0012 0x96c567885880c7 0x205441d8acb00ca 0x401087af109a) (w 0x11c01d80630012 0x7450880d70082 0x76000805f00f6 0xee0078077036d)) (q (w 0x1caa020c01110a9 0x271c50a859319be 0x1b0c2c9890e808f 0x17e173886117ea) (w 0x215400e801100b5 0x18e5a38a0280b7 0x2dec470888d09b1 0x2dcc37f8b490d6e)))) (q (q (q (w 0x2dd45de82ba80cb 0x19c44468a5d0062 0x1cac39187110d96 0xd6445b87ae8063) (w 0x74411406d8002 0x1c600080c680df 0x1c43e48467008d 0x72468a819910b2)) (q (w 0x215c01087af109a 0x402d806f00da 0x1b402d40479006 0x17e02f87c880ef) (w 0x213403b819900e2 0x8402387af1006 0x1264032404780b6 0x2dcc1d680eb05ce))) (q (q (w 0xc6232803115ae 0x2dea032c07310c1 0x1b7424c86bf0136 0xba40cc80eb0086) (w 0x233c549836908c6 0xd74010884d05d2 0x7441189351486 0x24d452183990002)) (q (w 0x41b48a928087 0x1ec0cc803080f7 0x84426835d0086 0x18a018c01d1046) (w 0x18dc47480438f3e 0x2052031c6c70d92 0x74411803100ca 0xc602d80471006))))))) (q (q (q (q (q (q (w 0x408280cb001d 0x19600080ba808f 0x64a03dc0010195 0x40d740858002) (w 0x23e00081bc810f 0x246a049c0011229 0x40e540978002 0x26e00081cc8133)) (q (w 0x22da053c00103c1 0x40f440a98002 0x2b600081308157 0x862057c00101dd) (w 0x411140b18002 0x2e600080be8167 0x94a05dc0010235 0x412d40bd8002))) (q (q (w 0x30600081ee817f 0x93a015c0010055 0x413640c38002 0x326000826e818f) (w 0x69a065c00104e5 0x450840cd8002 0x346000825c819f 0xda2069c00104cd)) (q (w 0x40bf40d58002 0x366000819681af 0x69206dc001021d 0x40bc40dd8002) (w 0x38e000820081bf 0x77a072c001081d 0x401240e78002 0x3be000817c804b)))) (q (q (q (w 0x5a07ac0010375 0x33ac01d40018002 0x35c06c806506c2 0x63c51581d0802f) (w 0x128c5f3403b85d2 0x9f470d80470b2e 0x36403282e90076 0x1dc435f86cb01ae)) (q (w 0x3942d987650e7a 0x1b441788550f5e 0x310201dc06f0552 0x14023c8550892) (w 0xec41d87af105e 0x1bc15488570062 0x21640688854800b 0x1441d80790f5e))) (q (q (w 0x1603780310552 0x7cc2cc82490429 0xba44c082130766 0x1b2c2e281991712) (w 0x1d9c44687710d7e 0xee2d787651162 0x22340e38323059d 0x16bc3b288b10ece)) (q (w 0x3684295828080db 0x15ec0f9806d05ea 0x1afc446873d0946 0x1d945608c890d96) (w 0x171417487710ece 0x215440a80790b5e 0x142c20f83cb002e 0x20bc018883b0a4e))))) (q (q (q (q (w 0x1bc1e588550006 0x216200bc7af000a 0x7428580110076 0x1f2423980288077) (w 0x20ec62180710053 0xec42a80310892 0x1bc00287af002e 0x5e018883a800b)) (q (w 0xc642680210089 0x242c5274005800a 0x1c6a01dc2e912fe 0xafc288404581d6) (w 0x3c251840704f6 0xfb403a8c0310e2 0x8bc575878f02b2 0x3ac37f8c0d0d7e))) (q (q (w 0xa442b819905d2 0xbf42a980d510ae 0x144a688551526 0x180400e8823002e) (w 0x1b64a6804c8053 0x20540368199005d 0xa601880050052 0x8c40a80811099)) (q (w 0x216442a83030042 0x1420f802900f2 0x3cc57b4023802e 0x7441182a907e6) (w 0x24d413888148053 0xa442c862d01d2 0xc42a8021109a 0x5c4118023105e)))) (q (q (q (w 0x16401801d000a 0x209200bc0d51881 0x4441a40238116 0xdfc3d740299062) (w 0x68c03782a9105e 0x39c04388570156 0x1b2c33f402f800a 0x16c45db877101c2)) (q (w 0x13400280dd010e 0x29c051402f805e 0xc0416e82990346 0x16c407087710d96) (w 0x1406e80e7176e 0x134017806f00ee 0xc63c38854805f 0x13642a841f00f2))) (q (q (w 0x1ec06685731a85 0x1f2a036c005010e 0xefc04840759942 0x5841be8381047e) (w 0x113450d8437007e 0x31c007827f0186 0x2594038800101c6 0x2ec3d7807b0896)) (q (w 0x33c006802b010e 0x2c201fc02f000a 0x1ebc07d80778c62 0xfe0268005007e) (w 0x2ec039897f10b1 0x2a4c42b883b102a 0x1bc0268005019e 0x14a440a4073807e)))))) (q (q (q (q (q (w 0x1bc01780731076 0x1402680cf1526 0x13c413f403f807e 0x1ec4b280e300da) (w 0xae002802b010e 0xac3d78a930189 0xbc00685bd0192 0x140678c4310b2)) (q (w 0x208a006c04d007e 0x7441d84af06ae 0xaa2015c00d105e 0x34417802f8d2e) (w 0x1d72006c01d1046 0x16c0068005019e 0x16440a840058056 0x3650a89c70e46))) (q (q (w 0x3a00ec4670669 0x194007402b80f6 0xf34061403f80f6 0x13606680e317fa) (w 0x1ec04c8a1b0319 0x16e00080e30156 0x263a032c005019a 0x34a036cc190e72)) (q (w 0x1c8c021406f81ea 0x302021cb2f0cd2 0x1442240738352 0x18c406a85bc80f7) (w 0x1b1a040c0310c02 0x1161748301008a 0x325463b8a0b1445 0x3541fc83ff0c02)))) (q (q (q (w 0x11541cc408b800a 0x20bc40180150116 0x22e417801b0062 0x1db45d38aa900a9) (w 0x18c4de8043061a 0x208c186807f119e 0x177c1748503102a 0x22c03d80710f5e)) (q (w 0x200c018808100ba 0x84426882f00de 0x119c00640438062 0x17440a88230f92) (w 0x10c018808b00f6 0xfe07a803e801b 0x1eba006c00d1075 0x142248043815a))) (q (q (w 0x66425a897a80ab 0x340188021109a 0x18c02d880280c7 0x16f431880ad0f5e) (w 0xc4006860100aa 0x36417883b000a 0x3442a8a290149 0x297c04987b080ab)) (q (w 0x138a02dc00d0552 0xb8c4a188e91506 0x2b0419f87670ede 0x1442284ad0b5a) (w 0xdc01389d880c7 0x12b4004884d1006 0x215403187af0bbe 0x262402a800d00b6))))) (q (q (q (q (w 0x25c3d74027801a 0x3420f812f00ab 0x16c0cf884c80b7 0x16e0138021001a) (w 0x19e432f803502a5 0xf6410b871306f6 0x31c4215802d1b52 0x38409a807f1aa2)) (q (w 0x2b2c149829705ba 0x100403987c9102a 0x200c0348503010e 0x842568845109a) (w 0x4bc02d805501aa 0x140068027083e 0x3420f812f1046 0x180403b87ae805b))) (q (q (w 0x269401685df004e 0x8ea01ac02d001a 0x1a943bc84571d02 0x15ec6d4837b1c46) (w 0x1b401c812d05ba 0x1ebc5288741026a 0x100437b88151596 0x200c3188503010e)) (q (w 0x107c3008845109a 0x354010800d095a 0xb42e285df004e 0x208a013c005006a) (w 0x45442b402d887a 0x148c51c4035801a 0x7fc5e140399b86 0xe202dc4ad046a)))) (q (q (q (w 0x22c431b88e912a6 0x1b0c36386c908f2 0x222c2e6869b0eaa 0x209201cc05b095a) (w 0x3415480350f0e 0x17142568608806b 0xd601a800d05de 0x21a44a98dc316f5)) (q (w 0x239c02c88b10e56 0x148c38286670ce2 0x36c16e803917de 0x67c078888b1006) (w 0xd7442680690f92 0x44401084ad083e 0xe403388148073 0xd4013800d002a))) (q (q (w 0x9c016800a804f 0x200a005c83b001a 0x200a006c7af007e 0x343d7860100ca) (w 0x3642b882f129a 0x12ec2b7808d123d 0x32245608b770772 0x22c443c82ef160e)) (q (w 0x1dc43658bbb0eca 0x16bc3b3888d1d02 0x36006807b0b8a 0x9e005804710ad) (w 0x1c43e48c97012d 0x6c4ad8822805b 0xd603888050f96 0x200c08080f50055)))))))) (q (q (q (q (q (q (w 0x9c016803500ba 0x55c64b87c88057 0xdac04e80cb1046 0x215401080a90892) (w 0x1401580270016 0x20940388074805b 0x13201ac00905de 0xdac08380cb09e2)) (q (w 0x2c405484491006 0xac01680350042 0x1ebc002800b004e 0x35fa006c00d105e) (w 0x4244fe80b30356 0x94057800f080e 0x1404380dd01ea 0x96022800c801f))) (q (q (w 0x11842b2821700d5 0x15c3fc860908ea 0x171449c837913ee 0x200a013c2f301d6) (w 0x96417806f004a 0x200c239801b1045 0x943e480271272 0x215403d801710ae)) (q (w 0x34417800b0f0e 0x6645648a4e802f 0x2d44018aeb0f2e 0x21343178491017a) (w 0x27c00b401b8042 0x1822012c00d05de 0x1154012827b0946 0x200c064836b0b8a)))) (q (q (q (w 0xbbc00d88570076 0x2c417800d109a 0x5c3c388550042 0x6c42b8939000a) (w 0x1e1c42a82ef001a 0x6e00b882f0016 0x92c1fb81270cc1 0xcc1a086d7000e)) (q (w 0x39245f28b5d0226 0x1af443c87430cde 0x293c02886b70d76 0xdac401835d01d6) (w 0x140c31786cd017a 0x1e0028021109a 0x11cc2518a231045 0x171449c860908aa))) (q (q (w 0x6c3e4800710ae 0x3403d82ef002e 0x1e1c42a882f0016 0x112434b851a800f) (w 0x360058031000e 0xa0c35f878f0ef5 0x6642e180f305d2 0x35404285fb1006)) (q (w 0x18bc6208489017a 0xc4010884d000e 0x2e00687af0016 0x2c42b8697000d) (w 0x2c01788228017 0x12c3da4007800e 0x260a005c0070f4e 0x2d5a006c2e70b9e))))) (q (q (q (q (w 0xa200bc46505ce 0x1c0058009007e 0x5400180228017 0x4c00380610016) (w 0xbdc024400b80c2 0x2162009c0dd010e 0x68c577401b800e 0x21c00780ab0602)) (q (w 0x1bc044400f81ba 0x1b2c007885f109e 0x16c40018771106a 0x18400580230022) (w 0x5d404c4003800e 0xa4c01e894101be 0x21c06081a9052e 0xc42a400b81ba))) (q (q (w 0x3e2578c588007 0x2052008c2e7167d 0x61a011c00300ba 0xcdc145839d0032) (w 0x1f2400cc0b7003a 0xc06a8781006e 0x1ec0118007061a 0x6c68a885700e2)) (q (w 0x84426800301aa 0x1ebc04b80090006 0x6c52085bc803b 0x252a012c00301aa) (w 0x184c26a81e70f3a 0x2d7c3e44027811e 0x200c00e802500d2 0xa6621883a804b)))) (q (q (q (w 0xc06a801b004a 0x18a401340259046 0x1f22013c0050006 0x4bc42b80270022) (w 0x200c00e801b004a 0x200c00e8025002e 0x354014801a8023 0x460018011002f)) (q (w 0x3ba005c00b1045 0xc053809b0172 0x6a009c0110026 0x62005c0110016) (w 0x1ec42687c9061a 0x4c42b832b0042 0x2ec005840d0046 0x2e00180110036))) (q (q (w 0xe00580170005 0x2e00182390d21 0x4600180050159 0x154008800d1005) (w 0x36ec056400d9076 0x46002800300aa 0x1540088dbb00a5 0x2ec42b4011800e)) (q (w 0x3b4007401390aa 0x2b403487c908da 0x34008801300aa 0x20ec00280030036) (w 0x291444486fe801b 0x2154010884d0332 0x1544018051129a 0x152007c003001a)))))) (q (q (q (q (w 0x2fc02888551b76 0x208c006801b001e 0x440338854801b 0x20ec4118015015a) (w 0x3e0028003001a 0x84316836b0b71 0x76a008c003000a 0x16cc3b886710012)) (q (w 0x208c008885500f2 0x3c006835d10b2 0x1034003c0070006 0x3600d80410013) (w 0x1c4001819900bd 0x20ec0068021109a 0x112468a88571006 0x10a007c01b001a))) (q (q (w 0x140018011883e 0x132007c00f1076 0x20c08380010c2e 0xc00880030162) (w 0x34007883b000a 0x167c5f840018036 0xdac18b804f0316 0x18b4068802100fa)) (q (w 0x333462180cf0996 0xc006801b0002 0x252000c0050012 0x4bc232882f07e6) (w 0x1641d80070002 0x1eba000c001105d 0x14006801b01a2 0x1f2400f87968013)))) (q (w 0x24079831d0016 0x66400d862d0142 0xc0008005001a 0x34010884d000e) (w 0x6c05f88028003 0x8005001a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h74 h79 h108 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4058,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R u121 Z2096 121),Z3211⟩,⟨Z188,(R (R Z1365 u28 28) u59 59),Z2361,Z3496⟩,⟨Z542,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2488,Z3710⟩,⟨Z925,(R u101 Z1895 101),(R (R Z2830 u53 53) u56 56),Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1158 85),Z2181,(R Z3259 u123 123)⟩,⟨Z403,Z1424,Z2380,Z3545⟩,⟨Z597,Z1752,(R Z2591 u122 122),Z3758⟩,⟨(R Z962 u17 17),(R u101 Z1938 101),(R u121 Z2941 121),Z3924⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,(R u37 Z2285 37),Z3325⟩,⟨(R u74 Z492 74),(R u85 Z1488 85),(R u15 Z2401 15),Z3613⟩,⟨(R u74 Z709 74),(R Z1787 u33 33),(R Z2644 u123 123),Z3787⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1987 101),(R (R Z3104 u108 108) u122 122),Z3951⟩⟩,⟨⟨Z159,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z2339,Z3401⟩,⟨Z512,(R u32 (R u15 Z1556 15) 32),(R (R Z2457 u16 16) u44 44),Z3654⟩,⟨(R (R Z827 u79 79) u96 96),Z1825,Z2753,Z3841⟩,⟨(R u21 Z1050 21),Z2042,Z3166,(R (R Z4030 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),(R u121 Z2109 121),(R (R Z3234 u59 59) u64 64)⟩,⟨Z287,Z1370,Z2367,Z3506⟩,⟨Z554,Z1723,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3716⟩,⟨(R Z930 u81 81),(R u37 Z1907 37),(R (R Z2853 u117 117) u120 120),Z3882⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4123,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1168 85),(R (R Z2194 u44 44) u59 59),Z3291⟩,⟨(R Z429 u10 10),Z1434,(R u15 Z2386 15),Z3563⟩,⟨(R u15 Z621 15),Z1757,Z2610,Z3763⟩,⟨Z970,Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3931⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4146,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1248 57),(R u101 Z2307 101),Z3333⟩,⟨(R u74 Z498 74),Z1533,Z2413,Z3618⟩,⟨(R u15 Z736 15),Z1798,Z2676,Z3810⟩,⟨Z1017,(R u101 Z1997 101),(R u57 Z3112 57),(R (R Z3957 u56 56) u120 120)⟩⟩,⟨⟨Z164,(R u74 Z1317 74),Z2343,Z3433⟩,⟨(R u15 Z517 15),(R u32 Z1560 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3661⟩,⟨Z897,(R (R Z1843 u44 44) u52 52),(R (R Z2777 u53 53) u56 56),Z3860⟩,⟨(R u85 Z1066 85),Z2050,(R (R Z3183 u30 30) u58 58),Z4034⟩⟩⟩,⟨⟨⟨⟨Z35,Z4106,Z35,Z35⟩,(R u21 Z1131 21),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3240⟩,⟨Z333,Z1384,Z2371,Z3512⟩,⟨Z565,Z1729,(R (R Z2562 u52 52) u58 58),Z3722⟩,⟨Z941,(R u37 Z1911 37),(R u57 Z2924 57),Z3895⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4130,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1187 32),(R (R Z2217 u108 108) u123 123),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u74 (R u65 Z441 65) 74),(R Z1441 u96 96),Z2390,Z3569⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1763 u97 97),(R (R Z2618 u52 52) u59 59),Z3774⟩,⟨Z982,(R u37 Z1962 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3937⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,(R u121 Z1265 121),(R u101 Z2320 101),Z3341⟩,⟨(R u74 Z502 74),Z1545,Z2425,Z3635⟩,⟨(R (R u15 Z748 15) u16 16),Z1808,Z2683,Z3817⟩,⟨Z1036,Z2009,(R Z3129 u53 53),Z4017⟩⟩,⟨⟨Z176,(R u74 Z1331 74),Z2347,Z3439⟩,⟨Z521,Z1566,Z2471,Z3668⟩,⟨Z903,Z1867,Z2799,Z3864⟩,⟨(R u21 Z1079 21),Z2064,Z3188,(R (R Z4046 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4112,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1144 21),Z2148,Z3251⟩,⟨Z372,(R Z1392 u123 123),Z2375,Z3519⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R Z1737 u33 33),Z2579,Z3745⟩,⟨Z945,(R u101 Z1933 101),(R u57 Z2928 57),Z3916⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1199 32),(R Z2222 u123 123),Z3318⟩,⟨(R u74 Z486 74),(R u21 Z1458 21),(R u15 Z2395 15),Z3575⟩,⟨(R (R Z695 u16 16) u30 30),Z1773,Z2636,Z3782⟩,⟨Z989,(R u37 Z1972 37),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3944⟩⟩,⟨⟨⟨Z155,(R (R Z4164 u56 56) u120 120),Z155,Z155⟩,(R u121 Z1277 121),Z2332,Z3372⟩,⟨(R u74 Z506 74),(R Z1550 u96 96),(R Z2433 u79 79),Z3645⟩,⟨Z818,(R Z1814 u97 97),Z2693,Z3825⟩,⟨Z1040,Z2022,(R u121 Z3143 121),Z4024⟩⟩,⟨⟨Z182,Z1353,Z2354,Z3467⟩,⟨(R u15 Z530 15),(R (R Z1600 u79 79) u96 96),(R Z2484 u108 108),Z3694⟩,⟨Z920,(R u37 Z1879 37),Z2823,Z3873⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),(R Z3206 u122 122),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4061 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),(R u121 Z2100 121),Z3231⟩,⟨Z191,(R (R Z1366 u28 28) u59 59),Z2362,Z3500⟩,⟨Z546,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u57 Z2490 57),Z3712⟩,⟨Z927,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2849,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4120 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),Z2185,(R Z3260 u123 123)⟩,⟨Z404,Z1428,Z2382,Z3546⟩,⟨(R u74 Z603 74),Z1753,(R Z2592 u122 122),Z3759⟩,⟨Z967,(R u101 Z1939 101),(R u121 Z2942 121),Z3928⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u57 Z1239 57),(R u37 Z2287 37),Z3327⟩,⟨(R u74 Z495 74),(R u85 Z1490 85),(R u15 Z2402 15),Z3614⟩,⟨(R u74 Z710 74),(R Z1788 u33 33),(R Z2645 u123 123),Z3789⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1988 101),Z3105,Z3952⟩⟩,⟨⟨Z160,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2340,Z3403⟩,⟨(R u15 Z513 15),(R u32 Z1557 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3656⟩,⟨Z883,Z1831,Z2770,Z3854⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2044,(R (R Z3179 u58 58) u64 64),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4103,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,(R Z2112 u97 97),(R (R Z3236 u59 59) u64 64)⟩,⟨Z288,Z1372,Z2368,Z3508⟩,⟨Z558,Z1724,Z2541,Z3718⟩,⟨(R Z931 u81 81),(R u37 Z1908 37),(R (R Z2855 u117 117) u120 120),Z3883⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4124,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1170 85),(R (R Z2195 u44 44) u59 59),Z3293⟩,⟨(R u74 (R u65 Z434 65) 74),Z1435,Z2387,Z3564⟩,⟨(R u15 Z622 15),Z1758,Z2613,Z3764⟩,⟨Z971,(R u37 Z1959 37),Z3052,Z3932⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4147,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1251 57),(R u101 Z2310 101),Z3335⟩,⟨(R u74 Z499 74),Z1536,Z2414,Z3619⟩,⟨(R u15 Z740 15),Z1799,Z2677,Z3811⟩,⟨Z1020,(R u101 Z1998 101),(R u57 Z3117 57),Z3958⟩⟩,⟨⟨Z172,Z1325,Z2344,Z3434⟩,⟨(R u15 Z518 15),(R u32 (R u15 Z1561 15) 32),Z2464,Z3663⟩,⟨Z898,(R (R Z1844 u44 44) u52 52),Z2796,Z3861⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2052,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4107,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1133 21),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3241⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1389 u123 123),Z2372,Z3514⟩,⟨(R (R (R Z586 u10 10) u16 16) u28 28),Z1732,(R (R Z2563 u52 52) u58 58),Z3724⟩,⟨Z942,(R u37 Z1913 37),(R u57 Z2925 57),Z3900⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4131,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1190 32),(R (R Z2219 u108 108) u123 123),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u65 Z443 65),(R Z1443 u96 96),(R u15 Z2391 15),Z3570⟩,⟨Z671,Z1765,(R (R Z2619 u52 52) u59 59),Z3776⟩,⟨(R Z983 u81 81),(R u37 Z1969 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3938⟩⟩,⟨⟨⟨Z149,Z4153,Z149,Z149⟩,(R u121 Z1268 121),Z2325,Z3351⟩,⟨(R u74 Z503 74),Z1546,(R Z2430 u79 79),Z3639⟩,⟨(R (R u15 Z749 15) u16 16),Z1810,Z2687,Z3820⟩,⟨Z1037,Z2011,(R u121 Z3132 121),Z4018⟩⟩,⟨⟨Z177,(R Z1336 u122 122),Z2348,Z3456⟩,⟨Z522,(R u15 Z1572 15),Z2477,Z3670⟩,⟨(R Z904 u17 17),(R Z1868 u108 108),(R (R Z2802 u117 117) u120 120),Z3866⟩,⟨(R u21 Z1080 21),(R u57 Z2067 57),Z3193,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4113,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1145 21),(R u74 Z2152 74),Z3252⟩,⟨Z400,(R Z1393 u123 123),Z2376,Z3521⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1749,Z2580,Z3746⟩,⟨Z946,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3918⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4137 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1205 u56 56),Z2276,Z3319⟩,⟨(R u74 Z488 74),(R u21 Z1462 21),(R u15 Z2398 15),Z3577⟩,⟨(R (R (R Z697 u10 10) u16 16) u30 30),Z1774,Z2639,Z3783⟩,⟨Z990,(R u37 Z1974 37),(R (R Z3100 u122 122) u123 123),Z3945⟩⟩,⟨⟨⟨Z156,Z4165,Z156,Z156⟩,(R Z1282 u81 81),Z2333,Z3380⟩,⟨(R u74 Z507 74),(R Z1552 u96 96),(R Z2434 u79 79),Z3651⟩,⟨Z821,(R Z1817 u97 97),(R Z2694 u120 120),Z3830⟩,⟨Z1041,Z2029,(R u121 Z3144 121),Z4025⟩⟩,⟨⟨Z184,Z1355,Z2356,Z3488⟩,⟨(R u15 Z531 15),(R (R Z1603 u79 79) u96 96),Z2485,Z3696⟩,⟨Z922,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824,Z3874⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),(R Z3207 u122 122),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4062,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1109 85),(R u121 Z2102 121),(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z270 u5 5),(R Z1367 u59 59),Z2365,Z3501⟩,⟨Z547,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3713⟩,⟨Z928,Z1905,Z2850,Z3880⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4121,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 Z1166 85),(R (R Z2191 u44 44) u59 59),(R Z3262 u123 123)⟩,⟨Z405,Z1429,Z2383,Z3551⟩,⟨(R Z616 u108 108),Z1754,(R Z2593 u122 122),Z3760⟩,⟨Z968,(R u101 Z1940 101),(R u121 Z2943 121),Z3929⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4144 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1242 57),(R u37 Z2291 37),Z3328⟩,⟨(R u74 Z496 74),Z1496,Z2409,Z3615⟩,⟨(R u74 Z715 74),Z1796,(R Z2646 u123 123),Z3791⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1995 101),(R u57 Z3106 57),Z3953⟩⟩,⟨⟨Z161,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2341,Z3408⟩,⟨Z515,(R u32 Z1558 32),(R (R Z2459 u16 16) u64 64),Z3658⟩,⟨Z894,(R (R Z1839 u44 44) u52 52),Z2771,Z3858⟩,⟨(R u85 Z1060 85),Z2046,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2117,(R Z3237 u59 59)⟩,⟨(R Z298 u69 69),Z1373,Z2369,Z3509⟩,⟨(R Z559 u79 79),Z1726,Z2551,Z3719⟩,⟨(R Z932 u81 81),(R u37 Z1909 37),(R (R Z2856 u117 117) u120 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),Z2207,Z3296⟩,⟨(R u74 (R u65 Z437 65) 74),Z1436,Z2388,Z3566⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1760 u97 97),(R (R Z2615 u52 52) u59 59),Z3765⟩,⟨Z980,(R u37 Z1960 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4150 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1254 57),(R u101 Z2313 101),Z3337⟩,⟨(R u74 Z500 74),Z1543,Z2416,Z3620⟩,⟨(R u15 Z743 15),Z1800,Z2681,Z3813⟩,⟨Z1023,(R u101 Z1999 101),(R u57 Z3118 57),Z3959⟩⟩,⟨⟨Z174,(R u74 Z1326 74),Z2345,Z3436⟩,⟨(R u15 Z519 15),(R u32 Z1562 32),Z2469,Z3665⟩,⟨Z899,(R Z1865 u108 108),Z2797,Z3862⟩,⟨Z1076,Z2055,Z3186,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4110 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1140 21),(R (R Z2142 u10 10) u58 58),Z3245⟩,⟨Z360,(R Z1390 u123 123),Z2373,Z3515⟩,⟨(R (R (R Z587 u10 10) u16 16) u44 44),(R Z1734 u33 33),(R (R Z2565 u52 52) u58 58),Z3742⟩,⟨Z943,(R u37 Z1915 37),(R u57 Z2926 57),Z3906⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4132,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1193 32),(R (R Z2220 u108 108) u123 123),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u65 Z449 65),(R Z1446 u96 96),(R u15 Z2392 15),Z3572⟩,⟨(R (R (R Z692 u10 10) u16 16) u30 30),Z1770,Z2626,Z3778⟩,⟨(R Z985 u81 81),(R u37 Z1970 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3939⟩⟩,⟨⟨⟨Z150,(R (R Z4162 u56 56) u120 120),Z150,Z150⟩,(R u121 Z1271 121),Z2329,Z3353⟩,⟨(R u74 Z504 74),(R Z1547 u96 96),(R Z2431 u79 79),Z3641⟩,⟨Z814,Z1811,Z2688,Z3823⟩,⟨Z1038,Z2016,(R u121 Z3137 121),Z4022⟩⟩,⟨⟨Z180,Z1341,Z2349,Z3458⟩,⟨(R u15 Z525 15),Z1592,(R Z2482 u108 108),Z3689⟩,⟨(R Z906 u17 17),(R Z1869 u108 108),(R (R Z2803 u117 117) u120 120),Z3868⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),Z3198,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),(R (R Z2164 u108 108) u122 122),Z3257⟩,⟨Z401,Z1422,Z2377,Z3524⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),Z1750,(R Z2588 u122 122),Z3749⟩,⟨Z954,(R u101 Z1936 101),(R u121 Z2939 121),Z3922⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4138,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1220,(R u37 Z2278 37),Z3321⟩,⟨(R u74 Z489 74),(R u85 Z1475 85),Z2399,Z3578⟩,⟨(R u74 Z698 74),Z1782,(R Z2641 u123 123),Z3784⟩,⟨Z995,(R u101 Z1985 101),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3949⟩⟩,⟨⟨⟨Z157,Z4166,Z157,Z157⟩,Z1288,Z2335,Z3388⟩,⟨(R u74 Z508 74),Z1553,Z2435,Z3652⟩,⟨(R (R Z824 u79 79) u96 96),Z1818,(R Z2695 u120 120),Z3833⟩,⟨(R u21 Z1044 21),(R Z2034 u56 56),(R Z3155 u117 117),Z4026⟩⟩,⟨⟨Z185,(R (R Z1363 u28 28) u59 59),Z2358,Z3491⟩,⟨Z532,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R Z2486 u108 108),Z3707⟩,⟨Z923,(R u101 Z1889 101),Z2825,Z3875⟩,⟨(R u85 Z1105 85),(R u57 Z2083 57),(R Z3209 u122 122),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4063,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1111 85),(R u121 Z2106 121),(R (R Z3233 u59 59) u64 64)⟩,⟨Z284,Z1369,Z2366,Z3505⟩,⟨Z548,Z1712,(R u121 Z2516 121),Z3715⟩,⟨Z929,(R u37 Z1906 37),Z2851,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R (R Z2193 u44 44) u59 59),(R Z3263 u123 123)⟩,⟨(R u1 Z420 1),Z1430,Z2385,Z3560⟩,⟨(R u15 Z619 15),Z1755,Z2594,Z3762⟩,⟨Z969,(R u101 Z1941 101),(R u121 Z2944 121),Z3930⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4145,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1245 57),(R u101 Z2304 101),Z3331⟩,⟨(R u74 Z497 74),Z1532,Z2411,Z3616⟩,⟨Z721,Z1797,Z2675,Z3792⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1996 101),(R u57 Z3111 57),Z3954⟩⟩,⟨⟨Z163,Z1316,Z2342,Z3432⟩,⟨Z516,(R u32 (R u15 Z1559 15) 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3660⟩,⟨Z896,(R (R Z1842 u44 44) u52 52),(R (R Z2776 u53 53) u56 56),Z3859⟩,⟨(R u85 Z1062 85),Z2048,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4105,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1130 21),(R (R Z2138 u44 44) u58 58),Z3239⟩,⟨(R Z323 u5 5),Z1375,Z2370,Z3510⟩,⟨(R Z560 u79 79),Z1727,Z2560,Z3721⟩,⟨Z936,(R u37 Z1910 37),(R u57 Z2923 57),Z3886⟩⟩,⟨⟨⟨Z88,(R (R Z4129 u56 56) u120 120),Z88,Z88⟩,Z1182,Z2211,Z3302⟩,⟨(R u74 (R u65 Z440 65) 74),Z1440,(R u15 Z2389 15),Z3568⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1761 u97 97),(R (R Z2616 u52 52) u59 59),Z3773⟩,⟨Z981,(R u37 Z1961 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z3936 u56 56) u120 120)⟩⟩,⟨⟨⟨Z139,Z4151,Z139,Z139⟩,(R Z1256 u17 17),(R u101 Z2316 101),Z3339⟩,⟨(R u74 Z501 74),Z1544,Z2420,Z3632⟩,⟨(R (R u15 Z747 15) u16 16),Z1801,Z2682,Z3816⟩,⟨Z1025,(R u101 Z2000 101),(R u57 Z3124 57),Z3960⟩⟩,⟨⟨Z175,(R u74 Z1328 74),Z2346,Z3437⟩,⟨Z520,(R u32 (R u15 Z1563 15) 32),Z2470,Z3666⟩,⟨Z901,(R Z1866 u108 108),Z2798,Z3863⟩,⟨(R u21 Z1077 21),(R Z2061 u120 120),Z3187,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4111,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3247⟩,⟨Z365,(R Z1391 u123 123),Z2374,Z3517⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R Z1735 u33 33),(R (R Z2567 u52 52) u58 58),Z3743⟩,⟨Z944,(R u101 Z1932 101),(R u57 Z2927 57),(R (R Z3914 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4133,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1196 32),(R (R Z2221 u108 108) u123 123),Z3317⟩,⟨(R u65 Z450 65),Z1447,Z2394,Z3574⟩,⟨(R (R (R Z694 u10 10) u16 16) u30 30),Z1771,Z2630,Z3780⟩,⟨(R Z988 u81 81),(R u37 Z1971 37),Z3096,Z3943⟩⟩,⟨⟨⟨Z151,(R (R Z4163 u56 56) u120 120),Z151,Z151⟩,(R u121 Z1274 121),Z2330,Z3359⟩,⟨(R u74 Z505 74),(R Z1549 u96 96),(R Z2432 u79 79),Z3644⟩,⟨Z816,(R Z1813 u97 97),Z2689,Z3824⟩,⟨Z1039,Z2020,(R u121 Z3138 121),Z4023⟩⟩,⟨⟨Z181,Z1352,Z2353,Z3460⟩,⟨Z528,Z1597,(R Z2483 u108 108),Z3690⟩,⟨(R Z908 u17 17),(R Z1870 u108 108),Z2806,Z3871⟩,⟨(R u21 Z1086 21),(R u57 Z2074 57),(R Z3205 u122 122),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4115,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1157 85),Z2170,(R Z3258 u123 123)⟩,⟨Z402,Z1423,Z2379,Z3525⟩,⟨(R u74 Z592 74),Z1751,(R Z2589 u122 122),Z3756⟩,⟨(R Z957 u17 17),(R u101 Z1937 101),(R u121 Z2940 121),Z3923⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4139,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1230 u96 96) u120 120),(R u37 Z2284 37),Z3322⟩,⟨(R u74 Z491 74),(R u85 Z1481 85),(R u15 Z2400 15),Z3579⟩,⟨Z700,Z1785,(R Z2642 u123 123),Z3786⟩,⟨(R Z1010 u28 28),(R u101 Z1986 101),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3950⟩⟩,⟨⟨⟨Z158,Z4167,Z158,Z158⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2336,Z3390⟩,⟨(R u74 Z511 74),(R u32 Z1554 32),Z2437,Z3653⟩,⟨(R (R Z826 u79 79) u96 96),Z1822,(R Z2696 u120 120),Z3835⟩,⟨(R u21 Z1046 21),(R Z2035 u56 56),Z3158,Z4027⟩⟩,⟨⟨Z187,(R (R Z1364 u28 28) u59 59),Z2359,Z3495⟩,⟨Z541,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2487 u108 108),Z3708⟩,⟨Z924,(R u101 Z1891 101),(R (R Z2829 u53 53) u56 56),Z3876⟩,⟨(R u85 Z1106 85),(R u121 Z2093 121),(R Z3210 u122 122),Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
